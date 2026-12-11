use std::collections::{BTreeMap, BTreeSet, HashSet};
use std::fmt;
use std::fs;
use std::path::{Path, PathBuf};
use std::rc::Rc;

use crate::nbe::{apply_closure, conv, do_app, do_fst, do_snd, eval, quote, Env, Lvl, Neutral, Value};
use crate::parser::{parse_expr, parse_program, replace_decl_body_in_source};
use crate::syntax::{
    abstract_var_to_binder, alloc_surface_name, core_has_holes, core_to_surface, core_uses_var,
    instantiate_hole, shift_core, surface_has_holes, CoreTerm, HoleId, Ix, SurfaceDecl,
    SurfaceExpr,
};
use crate::typecheck::{
    check, check_is_type, check_program_with_holes, check_with_holes, infer, infer_with_holes,
    Context, Goal, HoleCollector, HypothesisEntry,
};

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TheoremSummary {
    pub name: String,
    pub ty_surface: SurfaceExpr,
    pub has_holes: bool,
}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TacticError(pub String);

impl fmt::Display for TacticError {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "{}", self.0)
    }
}

impl std::error::Error for TacticError {}

#[derive(Debug, Clone, PartialEq, Eq)]
pub struct TacticStepRecord {
    pub depth: usize,
    pub goal_id: HoleId,
    pub goal_name: String,
    pub tactic_text: String,
    pub parent_step: Option<usize>,
}

#[derive(Debug, Clone)]
pub struct ProofSnapshot {
    pub proof_term: CoreTerm,
    pub goals: Vec<Goal>,
    pub active_goal_idx: usize,
    pub next_hole_id: usize,
    pub history: Vec<TacticStepRecord>,
    pub goal_origin: BTreeMap<HoleId, (usize, Option<usize>)>,
}

#[derive(Debug, Clone)]
pub struct ProofSession {
    pub theorem_name: String,
    pub theorem_ty_surface: SurfaceExpr,
    pub theorem_ty_core: CoreTerm,
    pub theorem_ty_val: Rc<Value>,
    pub base_ctx: Context,
    pub state: ProofSnapshot,
    pub undo_stack: Vec<ProofSnapshot>,
    pub redo_stack: Vec<ProofSnapshot>,
    pub source_file: Option<PathBuf>,
}

impl ProofSession {
    pub fn new(
        base_ctx: Context,
        theorem_name: String,
        ty_expr: &SurfaceExpr,
        initial_body: Option<&SurfaceExpr>,
        source_file: Option<PathBuf>,
    ) -> Result<Self, String> {
        let (ty_core, _) = check_is_type(&base_ctx, ty_expr).map_err(|e| e.to_string())?;
        let ty_val = eval(&base_ctx.env, &ty_core);
        let ty_norm_core = quote(base_ctx.depth, &ty_val);
        let theorem_ty_surface = core_to_surface(&ty_norm_core, &base_ctx.names);

        let default_hole = SurfaceExpr::Hole(None);
        let body_expr = initial_body.unwrap_or(&default_hole);
        let mut collector = HoleCollector::new(base_ctx.depth, 0);
        let proof_term = check_with_holes(&base_ctx, body_expr, &ty_val, &mut collector)
            .map_err(|e| e.to_string())?;

        let mut goal_origin = BTreeMap::new();
        for goal in &collector.goals {
            goal_origin.insert(goal.id, (0, None));
        }

        let state = ProofSnapshot {
            proof_term,
            goals: collector.goals,
            active_goal_idx: 0,
            next_hole_id: collector.next_id,
            history: Vec::new(),
            goal_origin,
        };

        Ok(Self {
            theorem_name,
            theorem_ty_surface,
            theorem_ty_core: ty_core,
            theorem_ty_val: ty_val,
            base_ctx,
            state,
            undo_stack: Vec::new(),
            redo_stack: Vec::new(),
            source_file,
        })
    }

    pub fn from_file(path: &Path, target_theorem: Option<&str>) -> Result<Self, String> {
        let source = fs::read_to_string(path)
            .map_err(|e| format!("error reading '{}': {}", path.display(), e))?;
        let decls = parse_program(&source).map_err(|e| e.to_string())?;
        if decls.is_empty() {
            return Err(format!("no declarations found in '{}'", path.display()));
        }

        let target_idx = if let Some(target_name) = target_theorem {
            let Some(idx) = decls.iter().position(|d| d.name() == target_name) else {
                return Err(format!(
                    "theorem '{}' not found in '{}'",
                    target_name,
                    path.display()
                ));
            };
            if !matches!(decls[idx], SurfaceDecl::Def { .. }) {
                return Err(format!(
                    "'{}' is an axiom, not a theorem or def",
                    target_name
                ));
            }
            idx
        } else {
            decls
                .iter()
                .position(|d| match d {
                    SurfaceDecl::Def { body, .. } => surface_has_holes(body),
                    SurfaceDecl::Axiom { .. } => false,
                })
                .ok_or_else(|| {
                    format!(
                        "no theorem with '?' holes found in '{}'; pass a theorem name explicitly",
                        path.display()
                    )
                })?
        };

        let (base_ctx, _) = check_program_with_holes(&decls[..target_idx])
            .map_err(|(name, span, err)| {
                format!("{} (line {}, col {}): {}", name, span.line, span.col, err)
            })?;

        match &decls[target_idx] {
            SurfaceDecl::Def { name, ty, body, .. } => {
                Self::new(
                    base_ctx,
                    name.clone(),
                    ty,
                    Some(body),
                    Some(path.to_path_buf()),
                )
            }
            SurfaceDecl::Axiom { name, .. } => {
                Err(format!("'{}' is an axiom, not a theorem", name))
            }
        }
    }

    pub fn is_complete(&self) -> bool {
        self.state.goals.is_empty()
    }

    pub fn open_goals(&self) -> &[Goal] {
        &self.state.goals
    }

    pub fn active_goal_index(&self) -> usize {
        self.state.active_goal_idx
    }

    pub fn history(&self) -> &[TacticStepRecord] {
        &self.state.history
    }

    pub fn can_undo(&self) -> bool {
        !self.undo_stack.is_empty()
    }

    pub fn can_redo(&self) -> bool {
        !self.redo_stack.is_empty()
    }

    pub fn verification_status(&self) -> Result<(), String> {
        self.verify_completed().map(|_| ())
    }

    pub fn list_theorems_in_file(path: &Path) -> Result<Vec<TheoremSummary>, String> {
        let source = fs::read_to_string(path)
            .map_err(|e| format!("error reading '{}': {}", path.display(), e))?;
        let decls = parse_program(&source).map_err(|e| e.to_string())?;
        let mut out = Vec::new();
        for decl in decls {
            if let SurfaceDecl::Def { name, ty, body, .. } = decl {
                out.push(TheoremSummary {
                    name,
                    ty_surface: ty,
                    has_holes: surface_has_holes(&body),
                });
            }
        }
        Ok(out)
    }

    pub fn active_hypotheses_with_actions(&self) -> Vec<(HypothesisEntry, Vec<String>)> {
        let Some(goal) = self.active_goal() else {
            return Vec::new();
        };
        let goal_val = eval(&goal.ctx.env, &goal.expected_ty);
        let mut out = Vec::with_capacity(goal.hypotheses.len());
        for (offset, hyp) in goal.hypotheses.iter().enumerate() {
            let idx = goal.base_depth + offset;
            let mut actions = Vec::new();
            if idx < goal.ctx.depth {
                let ty_val = &goal.ctx.types[idx];
                if conv(goal.ctx.depth, ty_val, &goal_val) {
                    actions.push("assumption".to_string());
                }
                match ty_val.as_ref() {
                    Value::Nat => {
                        if goal.ctx.entries[idx].val_core.is_none() {
                            actions.push(format!("induction {} as k ih", hyp.name));
                        }
                    }
                    Value::Either(_, _) | Value::Sigma { .. } => {
                        actions.push(format!("destruct {} as a b", hyp.name));
                    }
                    Value::Void => {
                        actions.push(format!("destruct {}", hyp.name));
                    }
                    Value::Eq { .. } => {
                        actions.push(format!("rewrite {}", hyp.name));
                        actions.push(format!("rewrite <- {}", hyp.name));
                    }
                    Value::Pi { .. } => {
                        actions.push(format!("apply {}", hyp.name));
                    }
                    _ => {}
                }
            }
            out.push((hyp.clone(), actions));
        }
        out
    }

    pub fn suggested_goal_tactics(&self) -> Vec<(&'static str, &'static str)> {
        let Some(goal) = self.active_goal() else {
            return Vec::new();
        };
        let goal_val = eval(&goal.ctx.env, &goal.expected_ty);
        let mut out = Vec::new();
        match goal_val.as_ref() {
            Value::Pi { .. } => {
                out.push(("intro", "intro"));
                out.push(("intros", "intros"));
            }
            Value::Sigma { .. } => {
                out.push(("split", "split"));
            }
            Value::Either(_, _) => {
                out.push(("left", "left"));
                out.push(("right", "right"));
            }
            Value::Eq { .. } => {
                out.push(("refl", "refl"));
            }
            _ => {}
        }
        out.push(("assumption", "assumption"));
        out
    }

    pub fn active_goal(&self) -> Option<&Goal> {
        self.state.goals.get(self.state.active_goal_idx)
    }

    pub fn live_proof_surface(&self) -> SurfaceExpr {
        core_to_surface(&self.state.proof_term, &self.base_ctx.names)
    }

    pub fn active_branch_steps(&self) -> HashSet<usize> {
        let mut active = HashSet::new();
        let Some(goal) = self.active_goal() else {
            return active;
        };
        let Some(&(_, mut cursor)) = self.state.goal_origin.get(&goal.id) else {
            return active;
        };
        while let Some(step_idx) = cursor {
            if !active.insert(step_idx) {
                break;
            }
            cursor = self
                .state
                .history
                .get(step_idx)
                .and_then(|s| s.parent_step);
        }
        active
    }

    pub fn undo(&mut self) -> Result<(), TacticError> {
        let Some(prev) = self.undo_stack.pop() else {
            return Err(TacticError("nothing to undo".to_string()));
        };
        let cur = std::mem::replace(&mut self.state, prev);
        self.redo_stack.push(cur);
        Ok(())
    }

    pub fn redo(&mut self) -> Result<(), TacticError> {
        let Some(next) = self.redo_stack.pop() else {
            return Err(TacticError("nothing to redo".to_string()));
        };
        let cur = std::mem::replace(&mut self.state, next);
        self.undo_stack.push(cur);
        Ok(())
    }

    pub fn next_goal(&mut self) -> Result<usize, TacticError> {
        if self.state.goals.is_empty() {
            return Err(TacticError("no open goals".to_string()));
        }
        self.state.active_goal_idx = (self.state.active_goal_idx + 1) % self.state.goals.len();
        Ok(self.state.active_goal_idx)
    }

    pub fn prev_goal(&mut self) -> Result<usize, TacticError> {
        if self.state.goals.is_empty() {
            return Err(TacticError("no open goals".to_string()));
        }
        if self.state.active_goal_idx == 0 {
            self.state.active_goal_idx = self.state.goals.len() - 1;
        } else {
            self.state.active_goal_idx -= 1;
        }
        Ok(self.state.active_goal_idx)
    }

    pub fn focus_goal(&mut self, index_one_based: usize) -> Result<(), TacticError> {
        if self.state.goals.is_empty() {
            return Err(TacticError("no open goals".to_string()));
        }
        if index_one_based == 0 || index_one_based > self.state.goals.len() {
            return Err(TacticError(format!(
                "goal index {} out of range (1..={})",
                index_one_based,
                self.state.goals.len()
            )));
        }
        self.state.active_goal_idx = index_one_based - 1;
        Ok(())
    }

    pub fn verify_completed(&self) -> Result<SurfaceExpr, String> {
        if !self.state.goals.is_empty() {
            return Err(format!(
                "{} unsolved goal(s) remain",
                self.state.goals.len()
            ));
        }
        if core_has_holes(&self.state.proof_term) {
            return Err("proof term still contains unsolved metavariables".to_string());
        }
        let surface = self.live_proof_surface();
        let reparsed = parse_expr(&surface.to_string()).map_err(|e| e.to_string())?;
        check(&self.base_ctx, &reparsed, &self.theorem_ty_val).map_err(|e| e.to_string())?;
        Ok(reparsed)
    }

    pub fn save_to_file(&mut self, override_path: Option<&Path>) -> Result<PathBuf, String> {
        let verified_surface = self.verify_completed()?;
        let proof_str = verified_surface.to_string();

        let target_path = override_path
            .map(|p| p.to_path_buf())
            .or_else(|| self.source_file.clone())
            .unwrap_or_else(|| PathBuf::from(format!("{}.ch", self.theorem_name)));

        let new_contents = if target_path.exists() {
            let existing = fs::read_to_string(&target_path)
                .map_err(|e| format!("failed to read '{}': {}", target_path.display(), e))?;
            match replace_decl_body_in_source(&existing, &self.theorem_name, &proof_str) {
                Ok(updated) => updated,
                Err(_) => {
                    let mut appended = existing;
                    if !appended.is_empty() && !appended.ends_with('\n') {
                        appended.push('\n');
                    }
                    appended.push_str(&format!(
                        "theorem {} : {} = {}\n",
                        self.theorem_name, self.theorem_ty_surface, proof_str
                    ));
                    appended
                }
            }
        } else {
            format!(
                "theorem {} : {} = {}\n",
                self.theorem_name, self.theorem_ty_surface, proof_str
            )
        };

        parse_program(&new_contents)
            .map_err(|e| format!("internal error: saved file failed to reparse: {}", e))?;
        fs::write(&target_path, new_contents)
            .map_err(|e| format!("failed to write '{}': {}", target_path.display(), e))?;
        self.source_file = Some(target_path.clone());
        Ok(target_path)
    }

    pub fn apply_tactic_str(&mut self, input: &str) -> Result<String, TacticError> {
        let trimmed = input.trim();
        if trimmed.is_empty() {
            return Err(TacticError("empty tactic".to_string()));
        }

        let goal = self
            .active_goal()
            .cloned()
            .ok_or_else(|| TacticError("no active goal remaining".to_string()))?;

        let (cmd, rest) = split_first_word(trimmed);
        let mut next_id = self.state.next_hole_id;

        let (refinement, spawned_goals, summary) = match cmd {
            "intro" => self.tactic_intro(&goal, rest, false, &mut next_id)?,
            "intros" => self.tactic_intro(&goal, rest, true, &mut next_id)?,
            "exact" => self.tactic_exact(&goal, rest, &mut next_id)?,
            "apply" => self.tactic_apply(&goal, rest, &mut next_id)?,
            "split" => self.tactic_split(&goal, rest, &mut next_id)?,
            "left" => self.tactic_side(&goal, rest, true, &mut next_id)?,
            "right" => self.tactic_side(&goal, rest, false, &mut next_id)?,
            "destruct" | "cases" => self.tactic_destruct(&goal, rest, &mut next_id)?,
            "induction" => self.tactic_induction(&goal, rest, &mut next_id)?,
            "refl" | "reflexivity" => self.tactic_refl(&goal, rest)?,
            "rewrite" | "rw" => self.tactic_rewrite(&goal, rest, &mut next_id)?,
            "assumption" => self.tactic_assumption(&goal, rest)?,
            other => {
                return Err(TacticError(format!("unknown tactic '{}'", other)));
            }
        };

        let mut next_state = self.state.clone();
        let active_idx = next_state.active_goal_idx;
        let (depth, parent_step) = next_state
            .goal_origin
            .get(&goal.id)
            .copied()
            .unwrap_or((0, None));
        let step_idx = next_state.history.len();

        next_state.proof_term = instantiate_hole(&next_state.proof_term, goal.id, &refinement);
        next_state.goals.remove(active_idx);
        for rem in &mut next_state.goals {
            rem.instantiate(&self.base_ctx, goal.id, &refinement);
        }

        let spawned_count = spawned_goals.len();
        for (offset, ng) in spawned_goals.into_iter().enumerate() {
            next_state
                .goal_origin
                .insert(ng.id, (depth + 1, Some(step_idx)));
            next_state.goals.insert(active_idx + offset, ng);
        }

        next_state.next_hole_id = next_id;
        next_state.history.push(TacticStepRecord {
            depth,
            goal_id: goal.id,
            goal_name: goal.name,
            tactic_text: trimmed.to_string(),
            parent_step,
        });

        if next_state.goals.is_empty() {
            next_state.active_goal_idx = 0;
        } else if spawned_count > 0 {
            next_state.active_goal_idx = active_idx;
        } else {
            next_state.active_goal_idx = active_idx.min(next_state.goals.len() - 1);
        }

        let prev = std::mem::replace(&mut self.state, next_state);
        self.undo_stack.push(prev);
        self.redo_stack.clear();
        Ok(summary)
    }

    fn alloc_goal_pair(
        next_id: &mut usize,
        base_depth: usize,
        ctx: Context,
        expected: &Rc<Value>,
    ) -> (CoreTerm, Goal) {
        let id = HoleId(*next_id);
        *next_id += 1;
        let name = format!("goal_{}", id.0);
        let core = CoreTerm::Hole {
            id,
            name: name.clone(),
            args: ctx.identity_hole_args(),
        };
        let goal = Goal::new(id, name, base_depth, ctx, expected);
        (core, goal)
    }

    fn tactic_intro(
        &self,
        goal: &Goal,
        rest: &str,
        multi_when_empty: bool,
        next_id: &mut usize,
    ) -> Result<(CoreTerm, Vec<Goal>, String), TacticError> {
        let args: Vec<&str> = rest.split_whitespace().collect();
        let mut cur_ctx = goal.ctx.clone();
        let mut cur_ty = eval(&cur_ctx.env, &goal.expected_ty);
        let mut bound_names = Vec::new();

        if args.is_empty() {
            loop {
                match cur_ty.as_ref() {
                    Value::Pi {
                        name,
                        domain,
                        codomain,
                    } => {
                        let chosen = alloc_surface_name(name, &cur_ctx.names);
                        let arg_val = Value::var(Lvl(cur_ctx.depth));
                        cur_ctx = cur_ctx.bind(chosen.clone(), domain.clone());
                        cur_ty = apply_closure(codomain, arg_val);
                        bound_names.push(chosen);
                        if !multi_when_empty {
                            break;
                        }
                    }
                    _ => {
                        if bound_names.is_empty() {
                            return Err(TacticError(format!(
                                "intro requires a Pi/function goal, found {}",
                                goal.target_surface
                            )));
                        }
                        break;
                    }
                }
            }
        } else {
            for requested in args {
                let Value::Pi {
                    name,
                    domain,
                    codomain,
                } = cur_ty.as_ref()
                else {
                    return Err(TacticError(format!(
                        "cannot introduce '{}': goal {} is not a Pi/function type",
                        requested,
                        core_to_surface(&quote(cur_ctx.depth, &cur_ty), &cur_ctx.names)
                    )));
                };
                let seed = if requested == "_" { name } else { requested };
                let chosen = alloc_surface_name(seed, &cur_ctx.names);
                let arg_val = Value::var(Lvl(cur_ctx.depth));
                cur_ctx = cur_ctx.bind(chosen.clone(), domain.clone());
                cur_ty = apply_closure(codomain, arg_val);
                bound_names.push(chosen);
            }
        }

        let (sub_core, sub_goal) =
            Self::alloc_goal_pair(next_id, goal.base_depth, cur_ctx, &cur_ty);
        let mut term = sub_core;
        for name in bound_names.iter().rev() {
            term = CoreTerm::Lam {
                name: name.clone(),
                body: Box::new(term),
            };
        }
        let msg = format!("introduced {}", bound_names.join(", "));
        Ok((term, vec![sub_goal], msg))
    }

    fn tactic_exact(
        &self,
        goal: &Goal,
        rest: &str,
        next_id: &mut usize,
    ) -> Result<(CoreTerm, Vec<Goal>, String), TacticError> {
        if rest.is_empty() {
            return Err(TacticError("exact requires a term expression".to_string()));
        }
        let expr = parse_expr(rest).map_err(|e| TacticError(e.to_string()))?;
        let goal_val = eval(&goal.ctx.env, &goal.expected_ty);
        let mut collector = HoleCollector::new(goal.base_depth, *next_id);
        let core = check_with_holes(&goal.ctx, &expr, &goal_val, &mut collector)
            .map_err(|e| TacticError(e.to_string()))?;
        *next_id = collector.next_id;
        let msg = if collector.goals.is_empty() {
            format!("closed goal with exact term")
        } else {
            format!("refined goal with {} new sub-goal(s)", collector.goals.len())
        };
        Ok((core, collector.goals, msg))
    }

    fn tactic_apply(
        &self,
        goal: &Goal,
        rest: &str,
        next_id: &mut usize,
    ) -> Result<(CoreTerm, Vec<Goal>, String), TacticError> {
        if rest.is_empty() {
            return Err(TacticError("apply requires a function or theorem expression".to_string()));
        }
        let expr = parse_expr(rest).map_err(|e| TacticError(e.to_string()))?;
        let goal_val = eval(&goal.ctx.env, &goal.expected_ty);

        let mut init_collector = HoleCollector::new(goal.base_depth, *next_id);
        let (fn_core, fn_ty) = infer_with_holes(&goal.ctx, &expr, &mut init_collector)
            .map_err(|e| TacticError(e.to_string()))?;

        let mut max_pis = 0usize;
        let mut scan_ty = fn_ty.clone();
        while let Value::Pi { codomain, .. } = scan_ty.as_ref() {
            let dummy_id = HoleId(PROVISIONAL_HOLE_BASE + max_pis);
            let dummy = Rc::new(Value::Neutral(Neutral::Hole {
                id: dummy_id,
                name: format!("p_{}", max_pis),
                args: (0..goal.ctx.depth).map(|l| Value::var(Lvl(l))).collect(),
            }));
            scan_ty = apply_closure(codomain, dummy);
            max_pis += 1;
        }

        for k in 0..=max_pis {
            let mut cur_ty = fn_ty.clone();
            let mut prov_ids = Vec::with_capacity(k);
            let mut prov_set = BTreeSet::new();
            let mut prov_ok = true;

            for i in 0..k {
                let Value::Pi { codomain, .. } = cur_ty.as_ref() else {
                    prov_ok = false;
                    break;
                };
                let p_id = HoleId(PROVISIONAL_HOLE_BASE + i);
                prov_ids.push(p_id);
                prov_set.insert(p_id);
                let p_val = Rc::new(Value::Neutral(Neutral::Hole {
                    id: p_id,
                    name: format!("p_{}", i),
                    args: (0..goal.ctx.depth).map(|l| Value::var(Lvl(l))).collect(),
                }));
                cur_ty = apply_closure(codomain, p_val);
            }
            if !prov_ok {
                continue;
            }

            let mut solved: BTreeMap<HoleId, CoreTerm> = BTreeMap::new();
            if !unify_for_apply(
                goal.ctx.depth,
                goal.ctx.depth,
                &cur_ty,
                &goal_val,
                &prov_set,
                &mut solved,
            ) {
                continue;
            }

            let mut candidate_id = init_collector.next_id;
            let mut acc_term = fn_core.clone();
            let mut acc_ty = fn_ty.clone();
            let mut spawned = init_collector.goals.clone();
            let mut inst_ok = true;

            for p_id in prov_ids {
                let Value::Pi {
                    domain, codomain, ..
                } = acc_ty.as_ref()
                else {
                    inst_ok = false;
                    break;
                };
                let arg_core = if let Some(sol_core) = solved.get(&p_id) {
                    let mut instantiated_sol = sol_core.clone();
                    for (sid, sterm) in &solved {
                        instantiated_sol = instantiate_hole(&instantiated_sol, *sid, sterm);
                    }
                    let sol_surf = core_to_surface(&instantiated_sol, &goal.ctx.names);
                    let mut arg_collector = HoleCollector::new(goal.base_depth, candidate_id);
                    let Ok(checked) =
                        check_with_holes(&goal.ctx, &sol_surf, domain, &mut arg_collector)
                    else {
                        inst_ok = false;
                        break;
                    };
                    candidate_id = arg_collector.next_id;
                    spawned.extend(arg_collector.goals);
                    checked
                } else {
                    let (hole_core, sub_goal) = Self::alloc_goal_pair(
                        &mut candidate_id,
                        goal.base_depth,
                        goal.ctx.clone(),
                        domain,
                    );
                    spawned.push(sub_goal);
                    hole_core
                };
                let arg_val = eval(&goal.ctx.env, &arg_core);
                acc_ty = apply_closure(codomain, arg_val);
                acc_term = CoreTerm::App(Box::new(acc_term), Box::new(arg_core));
            }

            if !inst_ok || !conv(goal.ctx.depth, &acc_ty, &goal_val) {
                continue;
            }

            *next_id = candidate_id;
            let msg = if spawned.is_empty() {
                "applied term and closed goal".to_string()
            } else {
                format!("applied term, {} sub-goal(s) remaining", spawned.len())
            };
            return Ok((acc_term, spawned, msg));
        }

        let fn_ty_surf = core_to_surface(&quote(goal.ctx.depth, &fn_ty), &goal.ctx.names);
        Err(TacticError(format!(
            "cannot apply '{}' of type {} to goal {}",
            expr, fn_ty_surf, goal.target_surface
        )))
    }

    fn tactic_split(
        &self,
        goal: &Goal,
        rest: &str,
        next_id: &mut usize,
    ) -> Result<(CoreTerm, Vec<Goal>, String), TacticError> {
        if !rest.is_empty() {
            return Err(TacticError("split takes no arguments".to_string()));
        }
        let goal_val = eval(&goal.ctx.env, &goal.expected_ty);
        let Value::Sigma {
            domain, codomain, ..
        } = goal_val.as_ref()
        else {
            return Err(TacticError(format!(
                "split requires a Sigma/product goal, found {}",
                goal.target_surface
            )));
        };

        let (left_core, left_goal) =
            Self::alloc_goal_pair(next_id, goal.base_depth, goal.ctx.clone(), domain);
        let left_val = eval(&goal.ctx.env, &left_core);
        let right_ty = apply_closure(codomain, left_val);
        let (right_core, right_goal) =
            Self::alloc_goal_pair(next_id, goal.base_depth, goal.ctx.clone(), &right_ty);

        Ok((
            CoreTerm::Pair(Box::new(left_core), Box::new(right_core)),
            vec![left_goal, right_goal],
            "split pair goal into 2 sub-goals".to_string(),
        ))
    }

    fn tactic_side(
        &self,
        goal: &Goal,
        rest: &str,
        is_left: bool,
        next_id: &mut usize,
    ) -> Result<(CoreTerm, Vec<Goal>, String), TacticError> {
        let side_name = if is_left { "left" } else { "right" };
        if !rest.is_empty() {
            return Err(TacticError(format!("{} takes no arguments", side_name)));
        }
        let goal_val = eval(&goal.ctx.env, &goal.expected_ty);
        let Value::Either(a, b) = goal_val.as_ref() else {
            return Err(TacticError(format!(
                "{} requires an Either/+ goal, found {}",
                side_name, goal.target_surface
            )));
        };
        let branch_ty = if is_left { a } else { b };
        let (sub_core, sub_goal) =
            Self::alloc_goal_pair(next_id, goal.base_depth, goal.ctx.clone(), branch_ty);
        let term = if is_left {
            CoreTerm::Inl(Box::new(sub_core))
        } else {
            CoreTerm::Inr(Box::new(sub_core))
        };
        Ok((
            term,
            vec![sub_goal],
            format!("selected {} branch", side_name),
        ))
    }

    fn tactic_destruct(
        &self,
        goal: &Goal,
        rest: &str,
        next_id: &mut usize,
    ) -> Result<(CoreTerm, Vec<Goal>, String), TacticError> {
        let tokens: Vec<&str> = rest.split_whitespace().collect();
        if tokens.is_empty() {
            return Err(TacticError("destruct requires a hypothesis name".to_string()));
        }
        let hyp_name = tokens[0];
        let (opt_x, opt_y) = parse_as_pair(&tokens[1..])?;

        let (hyp_ix, hyp_ty) = goal
            .ctx
            .lookup(hyp_name)
            .ok_or_else(|| TacticError(format!("unknown hypothesis '{}'", hyp_name)))?;
        let goal_val = eval(&goal.ctx.env, &goal.expected_ty);
        let goal_core = quote(goal.ctx.depth, &goal_val);

        match hyp_ty.as_ref() {
            Value::Void => Ok((
                CoreTerm::Absurd {
                    target_ty: Box::new(goal_core),
                    proof: Box::new(CoreTerm::Var(hyp_ix)),
                },
                Vec::new(),
                format!("eliminated empty hypothesis '{}'", hyp_name),
            )),
            Value::Either(a, b) => {
                let l_name = alloc_surface_name(opt_x.unwrap_or("inl_h"), &goal.ctx.names);
                let r_name = alloc_surface_name(opt_y.unwrap_or("inr_h"), &goal.ctx.names);

                let is_dep = core_uses_var(&goal_core, hyp_ix.0);
                let (mot_core, l_exp, r_exp) = if is_dep {
                    let z_name = alloc_surface_name("z", &goal.ctx.names);
                    let mot_body = abstract_var_to_binder(&goal_core, hyp_ix.0, 0);
                    let mot_ctx = goal.ctx.bind(z_name.clone(), hyp_ty.clone());
                    let mot_surf = core_to_surface(&mot_body, &mot_ctx.names);
                    let (checked_mot_body, _) = check_is_type(&mot_ctx, &mot_surf).map_err(|e| {
                        TacticError(format!(
                            "cannot abstract dependent goal over '{}': {}",
                            hyp_name, e
                        ))
                    })?;
                    let mot_core = CoreTerm::Lam {
                        name: z_name,
                        body: Box::new(checked_mot_body),
                    };
                    let mot_val = eval(&goal.ctx.env, &mot_core);
                    let l_exp =
                        do_app(mot_val.clone(), Rc::new(Value::Inl(Value::var(Lvl(goal.ctx.depth)))));
                    let r_exp =
                        do_app(mot_val, Rc::new(Value::Inr(Value::var(Lvl(goal.ctx.depth)))));
                    (mot_core, l_exp, r_exp)
                } else {
                    let mot_core = CoreTerm::Lam {
                        name: "_".to_string(),
                        body: Box::new(shift_core(&goal_core, 0, 1)),
                    };
                    (mot_core, goal_val.clone(), goal_val)
                };

                let l_ctx = goal.ctx.bind(l_name.clone(), a.clone());
                let (l_core, l_goal) =
                    Self::alloc_goal_pair(next_id, goal.base_depth, l_ctx, &l_exp);
                let r_ctx = goal.ctx.bind(r_name.clone(), b.clone());
                let (r_core, r_goal) =
                    Self::alloc_goal_pair(next_id, goal.base_depth, r_ctx, &r_exp);

                Ok((
                    CoreTerm::Case {
                        scrutinee: Box::new(CoreTerm::Var(hyp_ix)),
                        motive: Box::new(mot_core),
                        left_name: l_name,
                        left_body: Box::new(l_core),
                        right_name: r_name,
                        right_body: Box::new(r_core),
                    },
                    vec![l_goal, r_goal],
                    format!("destructed '{}' into 2 cases", hyp_name),
                ))
            }
            Value::Sigma {
                name,
                domain,
                codomain,
            } => {
                let default_x = if name == "_" { "fst_h" } else { name.as_str() };
                let x_name = alloc_surface_name(opt_x.unwrap_or(default_x), &goal.ctx.names);
                let hyp_val = goal.ctx.env.lookup(hyp_ix);
                let fst_val = do_fst(hyp_val.clone());
                let snd_val = do_snd(hyp_val);
                let c1 = goal.ctx.define(x_name.clone(), domain.clone(), fst_val.clone());
                let y_name = alloc_surface_name(opt_y.unwrap_or("snd_h"), &c1.names);
                let snd_ty = apply_closure(codomain, fst_val);
                let c2 = c1.define(y_name.clone(), snd_ty, snd_val);

                let (sub_core, sub_goal) =
                    Self::alloc_goal_pair(next_id, goal.base_depth, c2, &goal_val);
                let term = CoreTerm::Let {
                    name: x_name.clone(),
                    val: Box::new(CoreTerm::Fst(Box::new(CoreTerm::Var(hyp_ix)))),
                    body: Box::new(CoreTerm::Let {
                        name: y_name.clone(),
                        val: Box::new(CoreTerm::Snd(Box::new(CoreTerm::Var(Ix(hyp_ix.0 + 1))))),
                        body: Box::new(sub_core),
                    }),
                };
                Ok((
                    term,
                    vec![sub_goal],
                    format!("destructed pair '{}' into {}, {}", hyp_name, x_name, y_name),
                ))
            }
            _ => Err(TacticError(format!(
                "cannot destruct '{}' of type {}; expected Either, Sigma/product, or Void",
                hyp_name,
                core_to_surface(&quote(goal.ctx.depth, &hyp_ty), &goal.ctx.names)
            ))),
        }
    }

    fn tactic_induction(
        &self,
        goal: &Goal,
        rest: &str,
        next_id: &mut usize,
    ) -> Result<(CoreTerm, Vec<Goal>, String), TacticError> {
        let tokens: Vec<&str> = rest.split_whitespace().collect();
        if tokens.is_empty() {
            return Err(TacticError("induction requires a Nat hypothesis name".to_string()));
        }
        let hyp_name = tokens[0];
        let (opt_k, opt_ih) = parse_as_pair(&tokens[1..])?;

        let (hyp_ix, hyp_ty) = goal
            .ctx
            .lookup(hyp_name)
            .ok_or_else(|| TacticError(format!("unknown hypothesis '{}'", hyp_name)))?;
        if !matches!(hyp_ty.as_ref(), Value::Nat) {
            return Err(TacticError(format!(
                "induction requires '{}' to have type Nat, found {}",
                hyp_name,
                core_to_surface(&quote(goal.ctx.depth, &hyp_ty), &goal.ctx.names)
            )));
        }
        let hyp_lvl = goal.ctx.depth - 1 - hyp_ix.0;
        if hyp_lvl < goal.base_depth || goal.ctx.entries[hyp_lvl].val_core.is_some() {
            return Err(TacticError(format!(
                "cannot perform induction on defined constant '{}'",
                hyp_name
            )));
        }

        let goal_val = eval(&goal.ctx.env, &goal.expected_ty);
        let goal_core = quote(goal.ctx.depth, &goal_val);

        let k_name = alloc_surface_name(opt_k.unwrap_or("k"), &goal.ctx.names);
        let motive_body = abstract_var_to_binder(&goal_core, hyp_ix.0, 0);
        let mot_ctx = goal.ctx.bind(k_name.clone(), Rc::new(Value::Nat));
        let mot_surf = core_to_surface(&motive_body, &mot_ctx.names);
        let (checked_mot_body, _) = check_is_type(&mot_ctx, &mot_surf).map_err(|e| {
            TacticError(format!(
                "cannot synthesize induction motive over '{}': {}",
                hyp_name, e
            ))
        })?;
        let motive_core = CoreTerm::Lam {
            name: k_name.clone(),
            body: Box::new(checked_mot_body),
        };
        let motive_val = eval(&goal.ctx.env, &motive_core);

        let base_ty = do_app(motive_val.clone(), Rc::new(Value::Zero));
        let (base_core, base_goal) =
            Self::alloc_goal_pair(next_id, goal.base_depth, goal.ctx.clone(), &base_ty);

        let step_ctx1 = goal.ctx.bind(k_name.clone(), Rc::new(Value::Nat));
        let k_var = Value::var(Lvl(goal.ctx.depth));
        let ih_ty = do_app(motive_val.clone(), k_var.clone());
        let ih_name = alloc_surface_name(opt_ih.unwrap_or("ih"), &step_ctx1.names);
        let step_ctx2 = step_ctx1.bind(ih_name.clone(), ih_ty);
        let succ_k_ty = do_app(motive_val, Rc::new(Value::Succ(k_var)));
        let (step_body_core, step_goal) =
            Self::alloc_goal_pair(next_id, goal.base_depth, step_ctx2, &succ_k_ty);

        let term = CoreTerm::NatElim {
            motive: Box::new(motive_core),
            base: Box::new(base_core),
            step: Box::new(CoreTerm::Lam {
                name: k_name,
                body: Box::new(CoreTerm::Lam {
                    name: ih_name,
                    body: Box::new(step_body_core),
                }),
            }),
            target: Box::new(CoreTerm::Var(hyp_ix)),
        };

        Ok((
            term,
            vec![base_goal, step_goal],
            format!("induction on '{}' spawned base and step cases", hyp_name),
        ))
    }

    fn tactic_refl(
        &self,
        goal: &Goal,
        rest: &str,
    ) -> Result<(CoreTerm, Vec<Goal>, String), TacticError> {
        if !rest.is_empty() {
            return Err(TacticError("refl takes no arguments".to_string()));
        }
        let goal_val = eval(&goal.ctx.env, &goal.expected_ty);
        let Value::Eq { lhs, rhs, .. } = goal_val.as_ref() else {
            return Err(TacticError(format!(
                "refl requires an Eq goal, found {}",
                goal.target_surface
            )));
        };
        if conv(goal.ctx.depth, lhs, rhs) {
            Ok((CoreTerm::Refl, Vec::new(), "closed goal by reflexivity".to_string()))
        } else {
            let l_surf = core_to_surface(&quote(goal.ctx.depth, lhs), &goal.ctx.names);
            let r_surf = core_to_surface(&quote(goal.ctx.depth, rhs), &goal.ctx.names);
            Err(TacticError(format!(
                "refl failed: {} is not definitionally equal to {}",
                l_surf, r_surf
            )))
        }
    }

    fn tactic_rewrite(
        &self,
        goal: &Goal,
        rest: &str,
        next_id: &mut usize,
    ) -> Result<(CoreTerm, Vec<Goal>, String), TacticError> {
        let trimmed = rest.trim();
        let (reverse, expr_str) = if let Some(after) = trimmed.strip_prefix("<-") {
            (true, after.trim())
        } else {
            (false, trimmed)
        };
        if expr_str.is_empty() {
            return Err(TacticError(
                "rewrite requires an equality proof expression".to_string(),
            ));
        }

        let eq_expr = parse_expr(expr_str).map_err(|e| TacticError(e.to_string()))?;
        let (eq_core, eq_ty) = infer(&goal.ctx, &eq_expr).map_err(|e| TacticError(e.to_string()))?;
        let Value::Eq {
            ty: eq_a,
            lhs: eq_lhs,
            rhs: eq_rhs,
        } = eq_ty.as_ref()
        else {
            let found = core_to_surface(&quote(goal.ctx.depth, &eq_ty), &goal.ctx.names);
            return Err(TacticError(format!(
                "rewrite requires an Eq proof, found {}",
                found
            )));
        };

        let (from_val, to_val) = if reverse {
            (eq_rhs, eq_lhs)
        } else {
            (eq_lhs, eq_rhs)
        };

        let goal_val = eval(&goal.ctx.env, &goal.expected_ty);
        let goal_core = quote(goal.ctx.depth, &goal_val);
        let mut count = 0usize;
        let phi_body = abstract_value_occurrences(
            &goal_core,
            &goal.ctx.env,
            goal.ctx.depth,
            from_val,
            0,
            &mut count,
        );
        if count == 0 {
            let from_surf = core_to_surface(&quote(goal.ctx.depth, from_val), &goal.ctx.names);
            return Err(TacticError(format!(
                "rewrite found no occurrence of {} in goal",
                from_surf
            )));
        }

        let z_name = alloc_surface_name("z", &goal.ctx.names);
        let phi_ctx = goal.ctx.bind(z_name, eq_a.clone());
        let phi_surf = core_to_surface(&phi_body, &phi_ctx.names);
        let (checked_phi_body, _) = check_is_type(&phi_ctx, &phi_surf).map_err(|e| {
            TacticError(format!("cannot construct rewrite motive: {}", e))
        })?;

        let shifted_phi = shift_core(&checked_phi_body, 1, 3);
        let phi_a = subst_top(&shifted_phi, CoreTerm::Var(Ix(2)));
        let phi_b = subst_top(&shifted_phi, CoreTerm::Var(Ix(1)));

        let a_name = alloc_surface_name("a", &goal.ctx.names);
        let mut names_ab = goal.ctx.names.clone();
        names_ab.push(a_name.clone());
        let b_name = alloc_surface_name("b", &names_ab);
        names_ab.push(b_name.clone());
        let q_name = alloc_surface_name("q", &names_ab);

        let pi_dir = if reverse {
            CoreTerm::Pi {
                name: "_".to_string(),
                domain: Box::new(phi_a),
                codomain: Box::new(shift_core(&phi_b, 0, 1)),
            }
        } else {
            CoreTerm::Pi {
                name: "_".to_string(),
                domain: Box::new(phi_b),
                codomain: Box::new(shift_core(&phi_a, 0, 1)),
            }
        };

        let motive_core = CoreTerm::Lam {
            name: a_name.clone(),
            body: Box::new(CoreTerm::Lam {
                name: b_name,
                body: Box::new(CoreTerm::Lam {
                    name: q_name,
                    body: Box::new(pi_dir),
                }),
            }),
        };

        let refl_case_core = CoreTerm::Lam {
            name: a_name,
            body: Box::new(CoreTerm::Lam {
                name: "h".to_string(),
                body: Box::new(CoreTerm::Var(Ix(0))),
            }),
        };

        let a_core = quote(goal.ctx.depth, eq_a);
        let lhs_core = quote(goal.ctx.depth, eq_lhs);
        let rhs_core = quote(goal.ctx.depth, eq_rhs);

        let phi_lam = CoreTerm::Lam {
            name: "z".to_string(),
            body: Box::new(checked_phi_body),
        };
        let phi_lam_val = eval(&goal.ctx.env, &phi_lam);
        let new_goal_val = do_app(phi_lam_val, to_val.clone());

        let (sub_core, sub_goal) =
            Self::alloc_goal_pair(next_id, goal.base_depth, goal.ctx.clone(), &new_goal_val);

        let j_term = CoreTerm::J {
            ty: Box::new(a_core),
            motive: Box::new(motive_core),
            refl_case: Box::new(refl_case_core),
            lhs: Box::new(lhs_core),
            rhs: Box::new(rhs_core),
            eq_proof: Box::new(eq_core),
        };
        let full_term = CoreTerm::App(Box::new(j_term), Box::new(sub_core));
        let dir = if reverse { "<- " } else { "" };
        Ok((
            full_term,
            vec![sub_goal],
            format!("rewrote {} occurrence(s) using {}{}", count, dir, expr_str),
        ))
    }

    fn tactic_assumption(
        &self,
        goal: &Goal,
        rest: &str,
    ) -> Result<(CoreTerm, Vec<Goal>, String), TacticError> {
        if !rest.is_empty() {
            return Err(TacticError("assumption takes no arguments".to_string()));
        }
        let goal_val = eval(&goal.ctx.env, &goal.expected_ty);
        for idx in (0..goal.ctx.depth).rev() {
            let is_local = idx >= goal.base_depth;
            let is_axiom = goal.ctx.entries[idx].val_core.is_none();
            if !is_local && !is_axiom {
                continue;
            }
            if conv(goal.ctx.depth, &goal.ctx.types[idx], &goal_val) {
                let ix = Ix(goal.ctx.depth - 1 - idx);
                let name = goal.ctx.names[idx].clone();
                return Ok((
                    CoreTerm::Var(ix),
                    Vec::new(),
                    format!("closed goal by assumption '{}'", name),
                ));
            }
        }
        Err(TacticError(format!(
            "no hypothesis in scope matches {}",
            goal.target_surface
        )))
    }
}

pub fn format_expr_display(expr: &SurfaceExpr, unicode: bool) -> String {
    let raw = expr.to_string();
    if !unicode {
        return raw;
    }
    raw.replace(" -> ", " → ")
        .replace(" == ", " ≡ ")
        .replace(" * ", " × ")
        .replace('\\', "λ")
}

const PROVISIONAL_HOLE_BASE: usize = 1_000_000;

fn split_first_word(s: &str) -> (&str, &str) {
    let trimmed = s.trim();
    match trimmed.find(char::is_whitespace) {
        Some(pos) => (&trimmed[..pos], trimmed[pos..].trim_start()),
        None => (trimmed, ""),
    }
}

fn parse_as_pair<'a>(tokens: &[&'a str]) -> Result<(Option<&'a str>, Option<&'a str>), TacticError> {
    if tokens.is_empty() {
        return Ok((None, None));
    }
    if tokens[0] != "as" || tokens.len() < 2 || tokens.len() > 3 {
        return Err(TacticError(
            "expected optional 'as <x> [y]' clause".to_string(),
        ));
    }
    let first = Some(tokens[1]);
    let second = tokens.get(2).copied();
    Ok((first, second))
}

fn core_has_hole_id(term: &CoreTerm, target: HoleId) -> bool {
    match term {
        CoreTerm::Hole { id, args, .. } => {
            *id == target || args.iter().any(|a| core_has_hole_id(a, target))
        }
        CoreTerm::Var(_)
        | CoreTerm::Universe(_)
        | CoreTerm::Nat
        | CoreTerm::Zero
        | CoreTerm::Refl
        | CoreTerm::UnitTy
        | CoreTerm::Unit
        | CoreTerm::Void => false,
        CoreTerm::Ann(a, b)
        | CoreTerm::App(a, b)
        | CoreTerm::Pair(a, b)
        | CoreTerm::Either(a, b)
        | CoreTerm::Absurd {
            target_ty: a,
            proof: b,
        } => core_has_hole_id(a, target) || core_has_hole_id(b, target),
        CoreTerm::Pi {
            domain, codomain, ..
        }
        | CoreTerm::Sigma {
            domain, codomain, ..
        } => core_has_hole_id(domain, target) || core_has_hole_id(codomain, target),
        CoreTerm::Lam { body, .. } => core_has_hole_id(body, target),
        CoreTerm::Fst(e)
        | CoreTerm::Snd(e)
        | CoreTerm::Succ(e)
        | CoreTerm::Inl(e)
        | CoreTerm::Inr(e) => core_has_hole_id(e, target),
        CoreTerm::NatElim {
            motive,
            base,
            step,
            target: t,
        } => {
            core_has_hole_id(motive, target)
                || core_has_hole_id(base, target)
                || core_has_hole_id(step, target)
                || core_has_hole_id(t, target)
        }
        CoreTerm::Eq { ty, lhs, rhs } => {
            core_has_hole_id(ty, target)
                || core_has_hole_id(lhs, target)
                || core_has_hole_id(rhs, target)
        }
        CoreTerm::J {
            ty,
            motive,
            refl_case,
            lhs,
            rhs,
            eq_proof,
        } => {
            core_has_hole_id(ty, target)
                || core_has_hole_id(motive, target)
                || core_has_hole_id(refl_case, target)
                || core_has_hole_id(lhs, target)
                || core_has_hole_id(rhs, target)
                || core_has_hole_id(eq_proof, target)
        }
        CoreTerm::Case {
            scrutinee,
            motive,
            left_body,
            right_body,
            ..
        } => {
            core_has_hole_id(scrutinee, target)
                || core_has_hole_id(motive, target)
                || core_has_hole_id(left_body, target)
                || core_has_hole_id(right_body, target)
        }
        CoreTerm::Let { val, body, .. } => {
            core_has_hole_id(val, target) || core_has_hole_id(body, target)
        }
    }
}

fn unshift_checked(term: &CoreTerm, min_free_ix: usize, amount: usize) -> Option<CoreTerm> {
    if amount == 0 {
        return Some(term.clone());
    }
    match term {
        CoreTerm::Var(Ix(i)) => {
            if *i < min_free_ix {
                Some(CoreTerm::Var(Ix(*i)))
            } else if *i >= min_free_ix + amount {
                Some(CoreTerm::Var(Ix(*i - amount)))
            } else {
                None
            }
        }
        CoreTerm::Hole { id, name, args } => {
            let mut new_args = Vec::with_capacity(args.len());
            for a in args {
                new_args.push(unshift_checked(a, min_free_ix, amount)?);
            }
            Some(CoreTerm::Hole {
                id: *id,
                name: name.clone(),
                args: new_args,
            })
        }
        CoreTerm::Ann(e, t) => Some(CoreTerm::Ann(
            Box::new(unshift_checked(e, min_free_ix, amount)?),
            Box::new(unshift_checked(t, min_free_ix, amount)?),
        )),
        CoreTerm::Universe(u) => Some(CoreTerm::Universe(*u)),
        CoreTerm::Pi {
            name,
            domain,
            codomain,
        } => Some(CoreTerm::Pi {
            name: name.clone(),
            domain: Box::new(unshift_checked(domain, min_free_ix, amount)?),
            codomain: Box::new(unshift_checked(codomain, min_free_ix + 1, amount)?),
        }),
        CoreTerm::Lam { name, body } => Some(CoreTerm::Lam {
            name: name.clone(),
            body: Box::new(unshift_checked(body, min_free_ix + 1, amount)?),
        }),
        CoreTerm::App(f, a) => Some(CoreTerm::App(
            Box::new(unshift_checked(f, min_free_ix, amount)?),
            Box::new(unshift_checked(a, min_free_ix, amount)?),
        )),
        CoreTerm::Sigma {
            name,
            domain,
            codomain,
        } => Some(CoreTerm::Sigma {
            name: name.clone(),
            domain: Box::new(unshift_checked(domain, min_free_ix, amount)?),
            codomain: Box::new(unshift_checked(codomain, min_free_ix + 1, amount)?),
        }),
        CoreTerm::Pair(l, r) => Some(CoreTerm::Pair(
            Box::new(unshift_checked(l, min_free_ix, amount)?),
            Box::new(unshift_checked(r, min_free_ix, amount)?),
        )),
        CoreTerm::Fst(e) => Some(CoreTerm::Fst(Box::new(unshift_checked(
            e,
            min_free_ix,
            amount,
        )?))),
        CoreTerm::Snd(e) => Some(CoreTerm::Snd(Box::new(unshift_checked(
            e,
            min_free_ix,
            amount,
        )?))),
        CoreTerm::Nat => Some(CoreTerm::Nat),
        CoreTerm::Zero => Some(CoreTerm::Zero),
        CoreTerm::Succ(e) => Some(CoreTerm::Succ(Box::new(unshift_checked(
            e,
            min_free_ix,
            amount,
        )?))),
        CoreTerm::NatElim {
            motive,
            base,
            step,
            target,
        } => Some(CoreTerm::NatElim {
            motive: Box::new(unshift_checked(motive, min_free_ix, amount)?),
            base: Box::new(unshift_checked(base, min_free_ix, amount)?),
            step: Box::new(unshift_checked(step, min_free_ix, amount)?),
            target: Box::new(unshift_checked(target, min_free_ix, amount)?),
        }),
        CoreTerm::Eq { ty, lhs, rhs } => Some(CoreTerm::Eq {
            ty: Box::new(unshift_checked(ty, min_free_ix, amount)?),
            lhs: Box::new(unshift_checked(lhs, min_free_ix, amount)?),
            rhs: Box::new(unshift_checked(rhs, min_free_ix, amount)?),
        }),
        CoreTerm::Refl => Some(CoreTerm::Refl),
        CoreTerm::J {
            ty,
            motive,
            refl_case,
            lhs,
            rhs,
            eq_proof,
        } => Some(CoreTerm::J {
            ty: Box::new(unshift_checked(ty, min_free_ix, amount)?),
            motive: Box::new(unshift_checked(motive, min_free_ix, amount)?),
            refl_case: Box::new(unshift_checked(refl_case, min_free_ix, amount)?),
            lhs: Box::new(unshift_checked(lhs, min_free_ix, amount)?),
            rhs: Box::new(unshift_checked(rhs, min_free_ix, amount)?),
            eq_proof: Box::new(unshift_checked(eq_proof, min_free_ix, amount)?),
        }),
        CoreTerm::UnitTy => Some(CoreTerm::UnitTy),
        CoreTerm::Unit => Some(CoreTerm::Unit),
        CoreTerm::Void => Some(CoreTerm::Void),
        CoreTerm::Absurd { target_ty, proof } => Some(CoreTerm::Absurd {
            target_ty: Box::new(unshift_checked(target_ty, min_free_ix, amount)?),
            proof: Box::new(unshift_checked(proof, min_free_ix, amount)?),
        }),
        CoreTerm::Either(l, r) => Some(CoreTerm::Either(
            Box::new(unshift_checked(l, min_free_ix, amount)?),
            Box::new(unshift_checked(r, min_free_ix, amount)?),
        )),
        CoreTerm::Inl(e) => Some(CoreTerm::Inl(Box::new(unshift_checked(
            e,
            min_free_ix,
            amount,
        )?))),
        CoreTerm::Inr(e) => Some(CoreTerm::Inr(Box::new(unshift_checked(
            e,
            min_free_ix,
            amount,
        )?))),
        CoreTerm::Case {
            scrutinee,
            motive,
            left_name,
            left_body,
            right_name,
            right_body,
        } => Some(CoreTerm::Case {
            scrutinee: Box::new(unshift_checked(scrutinee, min_free_ix, amount)?),
            motive: Box::new(unshift_checked(motive, min_free_ix, amount)?),
            left_name: left_name.clone(),
            left_body: Box::new(unshift_checked(left_body, min_free_ix + 1, amount)?),
            right_name: right_name.clone(),
            right_body: Box::new(unshift_checked(right_body, min_free_ix + 1, amount)?),
        }),
        CoreTerm::Let { name, val, body } => Some(CoreTerm::Let {
            name: name.clone(),
            val: Box::new(unshift_checked(val, min_free_ix, amount)?),
            body: Box::new(unshift_checked(body, min_free_ix + 1, amount)?),
        }),
    }
}

fn solve_provisional(
    ctx_depth: usize,
    cur_depth: usize,
    id: HoleId,
    val: &Rc<Value>,
    provisional: &BTreeSet<HoleId>,
    solved: &mut BTreeMap<HoleId, CoreTerm>,
) -> bool {
    if let Value::Neutral(Neutral::Hole { id: other, .. }) = val.as_ref() {
        if *other == id {
            return true;
        }
        if let Some(existing) = solved.get(other).cloned() {
            let extra = cur_depth - ctx_depth;
            if core_has_hole_id(&existing, id) {
                return false;
            }
            if extra == 0 && !provisional.contains(other) {
                solved.insert(id, existing);
                return true;
            }
        }
    }
    let quoted = quote(cur_depth, val);
    if core_has_hole_id(&quoted, id) {
        return false;
    }
    let extra = cur_depth - ctx_depth;
    let Some(unshifted) = unshift_checked(&quoted, 0, extra) else {
        return false;
    };
    let mut resolved = unshifted;
    for (sid, sterm) in solved.iter() {
        resolved = instantiate_hole(&resolved, *sid, sterm);
    }
    if core_has_hole_id(&resolved, id) {
        return false;
    }
    solved.insert(id, resolved);
    true
}

fn unify_neutral_for_apply(
    ctx_depth: usize,
    cur_depth: usize,
    a: &Neutral,
    b: &Neutral,
    provisional: &BTreeSet<HoleId>,
    solved: &mut BTreeMap<HoleId, CoreTerm>,
) -> bool {
    if matches!(a, Neutral::Hole { id, .. } if provisional.contains(id))
        || matches!(b, Neutral::Hole { id, .. } if provisional.contains(id))
    {
        return unify_for_apply(
            ctx_depth,
            cur_depth,
            &Rc::new(Value::Neutral(a.clone())),
            &Rc::new(Value::Neutral(b.clone())),
            provisional,
            solved,
        );
    }
    match (a, b) {
        (Neutral::Var(l1), Neutral::Var(l2)) => l1 == l2,
        (
            Neutral::Hole {
                id: id1, args: a1, ..
            },
            Neutral::Hole {
                id: id2, args: a2, ..
            },
        ) => {
            id1 == id2
                && a1.len() == a2.len()
                && a1.iter().zip(a2.iter()).all(|(x, y)| {
                    unify_for_apply(ctx_depth, cur_depth, x, y, provisional, solved)
                })
        }
        (Neutral::App(f1, a1), Neutral::App(f2, a2)) => {
            unify_neutral_for_apply(ctx_depth, cur_depth, f1, f2, provisional, solved)
                && unify_for_apply(ctx_depth, cur_depth, a1, a2, provisional, solved)
        }
        (Neutral::Fst(n1), Neutral::Fst(n2)) | (Neutral::Snd(n1), Neutral::Snd(n2)) => {
            unify_neutral_for_apply(ctx_depth, cur_depth, n1, n2, provisional, solved)
        }
        (
            Neutral::NatElim {
                motive: m1,
                base: b1,
                step: s1,
                target: t1,
            },
            Neutral::NatElim {
                motive: m2,
                base: b2,
                step: s2,
                target: t2,
            },
        ) => {
            unify_for_apply(ctx_depth, cur_depth, m1, m2, provisional, solved)
                && unify_for_apply(ctx_depth, cur_depth, b1, b2, provisional, solved)
                && unify_for_apply(ctx_depth, cur_depth, s1, s2, provisional, solved)
                && unify_neutral_for_apply(ctx_depth, cur_depth, t1, t2, provisional, solved)
        }
        (
            Neutral::J {
                ty: t1,
                motive: m1,
                refl_case: r1,
                lhs: l1,
                rhs: rh1,
                eq_proof: p1,
            },
            Neutral::J {
                ty: t2,
                motive: m2,
                refl_case: r2,
                lhs: l2,
                rhs: rh2,
                eq_proof: p2,
            },
        ) => {
            unify_for_apply(ctx_depth, cur_depth, t1, t2, provisional, solved)
                && unify_for_apply(ctx_depth, cur_depth, m1, m2, provisional, solved)
                && unify_for_apply(ctx_depth, cur_depth, r1, r2, provisional, solved)
                && unify_for_apply(ctx_depth, cur_depth, l1, l2, provisional, solved)
                && unify_for_apply(ctx_depth, cur_depth, rh1, rh2, provisional, solved)
                && unify_neutral_for_apply(ctx_depth, cur_depth, p1, p2, provisional, solved)
        }
        (
            Neutral::Case {
                scrutinee: s1,
                motive: m1,
                left_clo: lc1,
                right_clo: rc1,
                ..
            },
            Neutral::Case {
                scrutinee: s2,
                motive: m2,
                left_clo: lc2,
                right_clo: rc2,
                ..
            },
        ) => {
            let v = Value::var(Lvl(cur_depth));
            unify_neutral_for_apply(ctx_depth, cur_depth, s1, s2, provisional, solved)
                && unify_for_apply(ctx_depth, cur_depth, m1, m2, provisional, solved)
                && unify_for_apply(
                    ctx_depth,
                    cur_depth + 1,
                    &apply_closure(lc1, v.clone()),
                    &apply_closure(lc2, v.clone()),
                    provisional,
                    solved,
                )
                && unify_for_apply(
                    ctx_depth,
                    cur_depth + 1,
                    &apply_closure(rc1, v.clone()),
                    &apply_closure(rc2, v),
                    provisional,
                    solved,
                )
        }
        (
            Neutral::Absurd {
                target_ty: t1,
                proof: p1,
            },
            Neutral::Absurd {
                target_ty: t2,
                proof: p2,
            },
        ) => {
            unify_for_apply(ctx_depth, cur_depth, t1, t2, provisional, solved)
                && unify_neutral_for_apply(ctx_depth, cur_depth, p1, p2, provisional, solved)
        }
        _ => false,
    }
}

fn unify_for_apply(
    ctx_depth: usize,
    cur_depth: usize,
    a: &Rc<Value>,
    b: &Rc<Value>,
    provisional: &BTreeSet<HoleId>,
    solved: &mut BTreeMap<HoleId, CoreTerm>,
) -> bool {
    if conv(cur_depth, a, b) {
        return true;
    }
    if let Value::Neutral(Neutral::Hole { id, .. }) = a.as_ref() {
        if provisional.contains(id) {
            if let Some(prev_sol) = solved.get(id).cloned() {
                let mut base_env = Env::new();
                for l in 0..ctx_depth {
                    base_env = base_env.extend(Value::var(Lvl(l)));
                }
                let prev_val = eval(&base_env, &prev_sol);
                return unify_for_apply(ctx_depth, cur_depth, &prev_val, b, provisional, solved);
            }
            return solve_provisional(ctx_depth, cur_depth, *id, b, provisional, solved);
        }
    }
    if let Value::Neutral(Neutral::Hole { id, .. }) = b.as_ref() {
        if provisional.contains(id) {
            if let Some(prev_sol) = solved.get(id).cloned() {
                let mut base_env = Env::new();
                for l in 0..ctx_depth {
                    base_env = base_env.extend(Value::var(Lvl(l)));
                }
                let prev_val = eval(&base_env, &prev_sol);
                return unify_for_apply(ctx_depth, cur_depth, a, &prev_val, provisional, solved);
            }
            return solve_provisional(ctx_depth, cur_depth, *id, a, provisional, solved);
        }
    }

    match (a.as_ref(), b.as_ref()) {
        (Value::Universe(u1), Value::Universe(u2)) => u1 == u2,
        (
            Value::Pi {
                domain: d1,
                codomain: c1,
                ..
            },
            Value::Pi {
                domain: d2,
                codomain: c2,
                ..
            },
        )
        | (
            Value::Sigma {
                domain: d1,
                codomain: c1,
                ..
            },
            Value::Sigma {
                domain: d2,
                codomain: c2,
                ..
            },
        ) => {
            let v = Value::var(Lvl(cur_depth));
            unify_for_apply(ctx_depth, cur_depth, d1, d2, provisional, solved)
                && unify_for_apply(
                    ctx_depth,
                    cur_depth + 1,
                    &apply_closure(c1, v.clone()),
                    &apply_closure(c2, v),
                    provisional,
                    solved,
                )
        }
        (Value::Lam { body: b1, .. }, Value::Lam { body: b2, .. }) => {
            let v = Value::var(Lvl(cur_depth));
            unify_for_apply(
                ctx_depth,
                cur_depth + 1,
                &apply_closure(b1, v.clone()),
                &apply_closure(b2, v),
                provisional,
                solved,
            )
        }
        (Value::Lam { body, .. }, Value::Neutral(_)) => {
            let v = Value::var(Lvl(cur_depth));
            unify_for_apply(
                ctx_depth,
                cur_depth + 1,
                &apply_closure(body, v.clone()),
                &do_app(b.clone(), v),
                provisional,
                solved,
            )
        }
        (Value::Neutral(_), Value::Lam { body, .. }) => {
            let v = Value::var(Lvl(cur_depth));
            unify_for_apply(
                ctx_depth,
                cur_depth + 1,
                &do_app(a.clone(), v.clone()),
                &apply_closure(body, v),
                provisional,
                solved,
            )
        }
        (Value::Pair(l1, r1), Value::Pair(l2, r2))
        | (Value::Either(l1, r1), Value::Either(l2, r2)) => {
            unify_for_apply(ctx_depth, cur_depth, l1, l2, provisional, solved)
                && unify_for_apply(ctx_depth, cur_depth, r1, r2, provisional, solved)
        }
        (Value::Nat, Value::Nat)
        | (Value::Zero, Value::Zero)
        | (Value::Refl, Value::Refl)
        | (Value::UnitTy, Value::UnitTy)
        | (Value::Unit, Value::Unit)
        | (Value::Void, Value::Void) => true,
        (Value::Succ(x1), Value::Succ(x2))
        | (Value::Inl(x1), Value::Inl(x2))
        | (Value::Inr(x1), Value::Inr(x2)) => {
            unify_for_apply(ctx_depth, cur_depth, x1, x2, provisional, solved)
        }
        (
            Value::Eq {
                ty: t1,
                lhs: l1,
                rhs: r1,
            },
            Value::Eq {
                ty: t2,
                lhs: l2,
                rhs: r2,
            },
        ) => {
            unify_for_apply(ctx_depth, cur_depth, t1, t2, provisional, solved)
                && unify_for_apply(ctx_depth, cur_depth, l1, l2, provisional, solved)
                && unify_for_apply(ctx_depth, cur_depth, r1, r2, provisional, solved)
        }
        (Value::Neutral(n1), Value::Neutral(n2)) => {
            unify_neutral_for_apply(ctx_depth, cur_depth, n1, n2, provisional, solved)
        }
        _ => false,
    }
}

fn abstract_value_occurrences(
    term: &CoreTerm,
    env: &Env,
    depth: usize,
    target_val: &Rc<Value>,
    inner_binders: usize,
    count: &mut usize,
) -> CoreTerm {
    let cur_val = eval(env, term);
    if conv(depth, &cur_val, target_val) {
        *count += 1;
        return CoreTerm::Var(Ix(inner_binders));
    }
    match term {
        CoreTerm::Var(Ix(i)) => {
            if *i < inner_binders {
                CoreTerm::Var(Ix(*i))
            } else {
                CoreTerm::Var(Ix(*i + 1))
            }
        }
        CoreTerm::Hole { id, name, args } => CoreTerm::Hole {
            id: *id,
            name: name.clone(),
            args: args
                .iter()
                .map(|a| {
                    abstract_value_occurrences(a, env, depth, target_val, inner_binders, count)
                })
                .collect(),
        },
        CoreTerm::Ann(e, t) => CoreTerm::Ann(
            Box::new(abstract_value_occurrences(
                e,
                env,
                depth,
                target_val,
                inner_binders,
                count,
            )),
            Box::new(abstract_value_occurrences(
                t,
                env,
                depth,
                target_val,
                inner_binders,
                count,
            )),
        ),
        CoreTerm::Universe(u) => CoreTerm::Universe(*u),
        CoreTerm::Pi {
            name,
            domain,
            codomain,
        } => {
            let new_dom =
                abstract_value_occurrences(domain, env, depth, target_val, inner_binders, count);
            let ext_env = env.extend(Value::var(Lvl(depth)));
            let new_cod = abstract_value_occurrences(
                codomain,
                &ext_env,
                depth + 1,
                target_val,
                inner_binders + 1,
                count,
            );
            CoreTerm::Pi {
                name: name.clone(),
                domain: Box::new(new_dom),
                codomain: Box::new(new_cod),
            }
        }
        CoreTerm::Lam { name, body } => {
            let ext_env = env.extend(Value::var(Lvl(depth)));
            CoreTerm::Lam {
                name: name.clone(),
                body: Box::new(abstract_value_occurrences(
                    body,
                    &ext_env,
                    depth + 1,
                    target_val,
                    inner_binders + 1,
                    count,
                )),
            }
        }
        CoreTerm::App(f, a) => CoreTerm::App(
            Box::new(abstract_value_occurrences(
                f,
                env,
                depth,
                target_val,
                inner_binders,
                count,
            )),
            Box::new(abstract_value_occurrences(
                a,
                env,
                depth,
                target_val,
                inner_binders,
                count,
            )),
        ),
        CoreTerm::Sigma {
            name,
            domain,
            codomain,
        } => {
            let new_dom =
                abstract_value_occurrences(domain, env, depth, target_val, inner_binders, count);
            let ext_env = env.extend(Value::var(Lvl(depth)));
            let new_cod = abstract_value_occurrences(
                codomain,
                &ext_env,
                depth + 1,
                target_val,
                inner_binders + 1,
                count,
            );
            CoreTerm::Sigma {
                name: name.clone(),
                domain: Box::new(new_dom),
                codomain: Box::new(new_cod),
            }
        }
        CoreTerm::Pair(l, r) => CoreTerm::Pair(
            Box::new(abstract_value_occurrences(
                l,
                env,
                depth,
                target_val,
                inner_binders,
                count,
            )),
            Box::new(abstract_value_occurrences(
                r,
                env,
                depth,
                target_val,
                inner_binders,
                count,
            )),
        ),
        CoreTerm::Fst(e) => CoreTerm::Fst(Box::new(abstract_value_occurrences(
            e,
            env,
            depth,
            target_val,
            inner_binders,
            count,
        ))),
        CoreTerm::Snd(e) => CoreTerm::Snd(Box::new(abstract_value_occurrences(
            e,
            env,
            depth,
            target_val,
            inner_binders,
            count,
        ))),
        CoreTerm::Nat => CoreTerm::Nat,
        CoreTerm::Zero => CoreTerm::Zero,
        CoreTerm::Succ(e) => CoreTerm::Succ(Box::new(abstract_value_occurrences(
            e,
            env,
            depth,
            target_val,
            inner_binders,
            count,
        ))),
        CoreTerm::NatElim {
            motive,
            base,
            step,
            target,
        } => CoreTerm::NatElim {
            motive: Box::new(abstract_value_occurrences(
                motive,
                env,
                depth,
                target_val,
                inner_binders,
                count,
            )),
            base: Box::new(abstract_value_occurrences(
                base,
                env,
                depth,
                target_val,
                inner_binders,
                count,
            )),
            step: Box::new(abstract_value_occurrences(
                step,
                env,
                depth,
                target_val,
                inner_binders,
                count,
            )),
            target: Box::new(abstract_value_occurrences(
                target,
                env,
                depth,
                target_val,
                inner_binders,
                count,
            )),
        },
        CoreTerm::Eq { ty, lhs, rhs } => CoreTerm::Eq {
            ty: Box::new(abstract_value_occurrences(
                ty,
                env,
                depth,
                target_val,
                inner_binders,
                count,
            )),
            lhs: Box::new(abstract_value_occurrences(
                lhs,
                env,
                depth,
                target_val,
                inner_binders,
                count,
            )),
            rhs: Box::new(abstract_value_occurrences(
                rhs,
                env,
                depth,
                target_val,
                inner_binders,
                count,
            )),
        },
        CoreTerm::Refl => CoreTerm::Refl,
        CoreTerm::J {
            ty,
            motive,
            refl_case,
            lhs,
            rhs,
            eq_proof,
        } => CoreTerm::J {
            ty: Box::new(abstract_value_occurrences(
                ty,
                env,
                depth,
                target_val,
                inner_binders,
                count,
            )),
            motive: Box::new(abstract_value_occurrences(
                motive,
                env,
                depth,
                target_val,
                inner_binders,
                count,
            )),
            refl_case: Box::new(abstract_value_occurrences(
                refl_case,
                env,
                depth,
                target_val,
                inner_binders,
                count,
            )),
            lhs: Box::new(abstract_value_occurrences(
                lhs,
                env,
                depth,
                target_val,
                inner_binders,
                count,
            )),
            rhs: Box::new(abstract_value_occurrences(
                rhs,
                env,
                depth,
                target_val,
                inner_binders,
                count,
            )),
            eq_proof: Box::new(abstract_value_occurrences(
                eq_proof,
                env,
                depth,
                target_val,
                inner_binders,
                count,
            )),
        },
        CoreTerm::UnitTy => CoreTerm::UnitTy,
        CoreTerm::Unit => CoreTerm::Unit,
        CoreTerm::Void => CoreTerm::Void,
        CoreTerm::Absurd { target_ty, proof } => CoreTerm::Absurd {
            target_ty: Box::new(abstract_value_occurrences(
                target_ty,
                env,
                depth,
                target_val,
                inner_binders,
                count,
            )),
            proof: Box::new(abstract_value_occurrences(
                proof,
                env,
                depth,
                target_val,
                inner_binders,
                count,
            )),
        },
        CoreTerm::Either(l, r) => CoreTerm::Either(
            Box::new(abstract_value_occurrences(
                l,
                env,
                depth,
                target_val,
                inner_binders,
                count,
            )),
            Box::new(abstract_value_occurrences(
                r,
                env,
                depth,
                target_val,
                inner_binders,
                count,
            )),
        ),
        CoreTerm::Inl(e) => CoreTerm::Inl(Box::new(abstract_value_occurrences(
            e,
            env,
            depth,
            target_val,
            inner_binders,
            count,
        ))),
        CoreTerm::Inr(e) => CoreTerm::Inr(Box::new(abstract_value_occurrences(
            e,
            env,
            depth,
            target_val,
            inner_binders,
            count,
        ))),
        CoreTerm::Case {
            scrutinee,
            motive,
            left_name,
            left_body,
            right_name,
            right_body,
        } => {
            let new_s = abstract_value_occurrences(
                scrutinee,
                env,
                depth,
                target_val,
                inner_binders,
                count,
            );
            let new_m =
                abstract_value_occurrences(motive, env, depth, target_val, inner_binders, count);
            let ext_env = env.extend(Value::var(Lvl(depth)));
            let new_l = abstract_value_occurrences(
                left_body,
                &ext_env,
                depth + 1,
                target_val,
                inner_binders + 1,
                count,
            );
            let new_r = abstract_value_occurrences(
                right_body,
                &ext_env,
                depth + 1,
                target_val,
                inner_binders + 1,
                count,
            );
            CoreTerm::Case {
                scrutinee: Box::new(new_s),
                motive: Box::new(new_m),
                left_name: left_name.clone(),
                left_body: Box::new(new_l),
                right_name: right_name.clone(),
                right_body: Box::new(new_r),
            }
        }
        CoreTerm::Let { name, val, body } => {
            let new_v =
                abstract_value_occurrences(val, env, depth, target_val, inner_binders, count);
            let val_val = eval(env, val);
            let ext_env = env.extend(val_val);
            let new_b = abstract_value_occurrences(
                body,
                &ext_env,
                depth + 1,
                target_val,
                inner_binders + 1,
                count,
            );
            CoreTerm::Let {
                name: name.clone(),
                val: Box::new(new_v),
                body: Box::new(new_b),
            }
        }
    }
}

fn subst_top(body: &CoreTerm, replacement: CoreTerm) -> CoreTerm {
    subst_top_at(body, &replacement, 0)
}

fn subst_top_at(term: &CoreTerm, replacement: &CoreTerm, offset: usize) -> CoreTerm {
    match term {
        CoreTerm::Var(Ix(i)) => {
            if *i == offset {
                shift_core(replacement, 0, offset)
            } else if *i > offset {
                CoreTerm::Var(Ix(*i - 1))
            } else {
                CoreTerm::Var(Ix(*i))
            }
        }
        CoreTerm::Hole { id, name, args } => CoreTerm::Hole {
            id: *id,
            name: name.clone(),
            args: args
                .iter()
                .map(|a| subst_top_at(a, replacement, offset))
                .collect(),
        },
        CoreTerm::Ann(e, t) => CoreTerm::Ann(
            Box::new(subst_top_at(e, replacement, offset)),
            Box::new(subst_top_at(t, replacement, offset)),
        ),
        CoreTerm::Universe(u) => CoreTerm::Universe(*u),
        CoreTerm::Pi {
            name,
            domain,
            codomain,
        } => CoreTerm::Pi {
            name: name.clone(),
            domain: Box::new(subst_top_at(domain, replacement, offset)),
            codomain: Box::new(subst_top_at(codomain, replacement, offset + 1)),
        },
        CoreTerm::Lam { name, body } => CoreTerm::Lam {
            name: name.clone(),
            body: Box::new(subst_top_at(body, replacement, offset + 1)),
        },
        CoreTerm::App(f, a) => CoreTerm::App(
            Box::new(subst_top_at(f, replacement, offset)),
            Box::new(subst_top_at(a, replacement, offset)),
        ),
        CoreTerm::Sigma {
            name,
            domain,
            codomain,
        } => CoreTerm::Sigma {
            name: name.clone(),
            domain: Box::new(subst_top_at(domain, replacement, offset)),
            codomain: Box::new(subst_top_at(codomain, replacement, offset + 1)),
        },
        CoreTerm::Pair(l, r) => CoreTerm::Pair(
            Box::new(subst_top_at(l, replacement, offset)),
            Box::new(subst_top_at(r, replacement, offset)),
        ),
        CoreTerm::Fst(e) => CoreTerm::Fst(Box::new(subst_top_at(e, replacement, offset))),
        CoreTerm::Snd(e) => CoreTerm::Snd(Box::new(subst_top_at(e, replacement, offset))),
        CoreTerm::Nat => CoreTerm::Nat,
        CoreTerm::Zero => CoreTerm::Zero,
        CoreTerm::Succ(e) => CoreTerm::Succ(Box::new(subst_top_at(e, replacement, offset))),
        CoreTerm::NatElim {
            motive,
            base,
            step,
            target,
        } => CoreTerm::NatElim {
            motive: Box::new(subst_top_at(motive, replacement, offset)),
            base: Box::new(subst_top_at(base, replacement, offset)),
            step: Box::new(subst_top_at(step, replacement, offset)),
            target: Box::new(subst_top_at(target, replacement, offset)),
        },
        CoreTerm::Eq { ty, lhs, rhs } => CoreTerm::Eq {
            ty: Box::new(subst_top_at(ty, replacement, offset)),
            lhs: Box::new(subst_top_at(lhs, replacement, offset)),
            rhs: Box::new(subst_top_at(rhs, replacement, offset)),
        },
        CoreTerm::Refl => CoreTerm::Refl,
        CoreTerm::J {
            ty,
            motive,
            refl_case,
            lhs,
            rhs,
            eq_proof,
        } => CoreTerm::J {
            ty: Box::new(subst_top_at(ty, replacement, offset)),
            motive: Box::new(subst_top_at(motive, replacement, offset)),
            refl_case: Box::new(subst_top_at(refl_case, replacement, offset)),
            lhs: Box::new(subst_top_at(lhs, replacement, offset)),
            rhs: Box::new(subst_top_at(rhs, replacement, offset)),
            eq_proof: Box::new(subst_top_at(eq_proof, replacement, offset)),
        },
        CoreTerm::UnitTy => CoreTerm::UnitTy,
        CoreTerm::Unit => CoreTerm::Unit,
        CoreTerm::Void => CoreTerm::Void,
        CoreTerm::Absurd { target_ty, proof } => CoreTerm::Absurd {
            target_ty: Box::new(subst_top_at(target_ty, replacement, offset)),
            proof: Box::new(subst_top_at(proof, replacement, offset)),
        },
        CoreTerm::Either(l, r) => CoreTerm::Either(
            Box::new(subst_top_at(l, replacement, offset)),
            Box::new(subst_top_at(r, replacement, offset)),
        ),
        CoreTerm::Inl(e) => CoreTerm::Inl(Box::new(subst_top_at(e, replacement, offset))),
        CoreTerm::Inr(e) => CoreTerm::Inr(Box::new(subst_top_at(e, replacement, offset))),
        CoreTerm::Case {
            scrutinee,
            motive,
            left_name,
            left_body,
            right_name,
            right_body,
        } => CoreTerm::Case {
            scrutinee: Box::new(subst_top_at(scrutinee, replacement, offset)),
            motive: Box::new(subst_top_at(motive, replacement, offset)),
            left_name: left_name.clone(),
            left_body: Box::new(subst_top_at(left_body, replacement, offset + 1)),
            right_name: right_name.clone(),
            right_body: Box::new(subst_top_at(right_body, replacement, offset + 1)),
        },
        CoreTerm::Let { name, val, body } => CoreTerm::Let {
            name: name.clone(),
            val: Box::new(subst_top_at(val, replacement, offset)),
            body: Box::new(subst_top_at(body, replacement, offset + 1)),
        },
    }
}

#[cfg(test)]
mod tests {
    use super::*;
    use crate::typecheck::check_program;

    fn arith_ctx() -> Context {
        let decls = parse_program(
            "def add : Nat -> Nat -> Nat = \\m n. natElim (\\k. Nat) n (\\k rec. succ rec) m",
        )
        .unwrap();
        check_program(&decls).unwrap().0
    }

    #[test]
    fn tactics_prove_eq_symm_and_arithmetic() {
        let mut ctx = arith_ctx();

        let eq_symm_ty = parse_expr("(A : Type) -> (x y : A) -> Eq A x y -> Eq A y x").unwrap();
        let mut s_sym =
            ProofSession::new(ctx.clone(), "eq_symm".to_string(), &eq_symm_ty, None, None).unwrap();
        s_sym.apply_tactic_str("intro A x y p").unwrap();
        s_sym.apply_tactic_str("rewrite p").unwrap();
        s_sym.apply_tactic_str("refl").unwrap();
        let sym_proof = s_sym.verify_completed().unwrap();
        let sym_core = check(&ctx, &sym_proof, &s_sym.theorem_ty_val).unwrap();
        let sym_val = eval(&ctx.env, &sym_core);
        ctx = ctx.define("eq_symm", s_sym.theorem_ty_val.clone(), sym_val);

        let add_zero_ty = parse_expr("forall (n : Nat), Eq Nat (add n 0) n").unwrap();
        let mut s_zero = ProofSession::new(
            ctx.clone(),
            "add_zero_right".to_string(),
            &add_zero_ty,
            None,
            None,
        )
        .unwrap();
        s_zero.apply_tactic_str("intro n").unwrap();
        s_zero.apply_tactic_str("induction n as k ih").unwrap();
        assert_eq!(s_zero.state.goals.len(), 2);
        s_zero.apply_tactic_str("refl").unwrap();
        s_zero.apply_tactic_str("rewrite ih").unwrap();
        s_zero.apply_tactic_str("refl").unwrap();
        let zero_proof = s_zero.verify_completed().unwrap();
        let zero_core = check(&ctx, &zero_proof, &s_zero.theorem_ty_val).unwrap();
        let zero_val = eval(&ctx.env, &zero_core);
        ctx = ctx.define("add_zero_right", s_zero.theorem_ty_val.clone(), zero_val);

        let add_succ_ty =
            parse_expr("forall (n m : Nat), Eq Nat (add n (succ m)) (succ (add n m))").unwrap();
        let mut s_succ = ProofSession::new(
            ctx.clone(),
            "add_succ_right".to_string(),
            &add_succ_ty,
            None,
            None,
        )
        .unwrap();
        s_succ.apply_tactic_str("intros n m").unwrap();
        s_succ.apply_tactic_str("induction n as k ih").unwrap();
        s_succ.apply_tactic_str("refl").unwrap();
        s_succ.apply_tactic_str("rewrite ih").unwrap();
        s_succ.apply_tactic_str("refl").unwrap();
        let succ_proof = s_succ.verify_completed().unwrap();
        let succ_core = check(&ctx, &succ_proof, &s_succ.theorem_ty_val).unwrap();
        let succ_val = eval(&ctx.env, &succ_core);
        ctx = ctx.define("add_succ_right", s_succ.theorem_ty_val.clone(), succ_val);

        let add_comm_ty = parse_expr("forall (n m : Nat), Eq Nat (add n m) (add m n)").unwrap();
        let mut s_comm =
            ProofSession::new(ctx.clone(), "add_comm".to_string(), &add_comm_ty, None, None)
                .unwrap();
        s_comm.apply_tactic_str("intros n m").unwrap();
        s_comm.apply_tactic_str("induction n as k ih").unwrap();
        s_comm.apply_tactic_str("apply eq_symm").unwrap();
        s_comm.apply_tactic_str("apply add_zero_right").unwrap();
        s_comm.apply_tactic_str("rewrite ih").unwrap();
        s_comm.apply_tactic_str("rewrite <- (add_succ_right m k)").unwrap();
        s_comm.apply_tactic_str("refl").unwrap();
        s_comm.verify_completed().unwrap();
    }

    #[test]
    fn tactics_split_destruct_left_right_apply_assumption_and_undo_redo() {
        let mut prop_ctx = Context::new();
        for atom in ["A", "B", "C"] {
            prop_ctx = prop_ctx.bind(atom, Rc::new(Value::Universe(0)));
        }

        let dep_sigma = parse_expr("(n : Nat) * Eq Nat (add n 0) n").unwrap();
        let mut s_dep =
            ProofSession::new(arith_ctx(), "dep_ex".to_string(), &dep_sigma, None, None).unwrap();
        s_dep.apply_tactic_str("split").unwrap();
        assert_eq!(s_dep.state.goals.len(), 2);
        s_dep.apply_tactic_str("exact 3").unwrap();
        assert_eq!(s_dep.state.goals[0].target_surface.to_string(), "Eq Nat 3 3");
        s_dep.apply_tactic_str("refl").unwrap();
        s_dep.verify_completed().unwrap();

        let sum_comm = parse_expr("Either A B -> Either B A").unwrap();
        let mut s_sum =
            ProofSession::new(prop_ctx.clone(), "swap_sum".to_string(), &sum_comm, None, None)
                .unwrap();
        s_sum.apply_tactic_str("intro s").unwrap();
        s_sum.apply_tactic_str("destruct s as a b").unwrap();
        assert_eq!(s_sum.state.goals.len(), 2);
        s_sum.next_goal().unwrap();
        assert_eq!(s_sum.state.active_goal_idx, 1);
        s_sum.prev_goal().unwrap();
        assert_eq!(s_sum.state.active_goal_idx, 0);
        s_sum.apply_tactic_str("right").unwrap();
        s_sum.apply_tactic_str("assumption").unwrap();
        s_sum.apply_tactic_str("left").unwrap();
        s_sum.apply_tactic_str("assumption").unwrap();
        s_sum.verify_completed().unwrap();

        s_sum.undo().unwrap();
        assert_eq!(s_sum.state.goals.len(), 1);
        s_sum.redo().unwrap();
        assert!(s_sum.is_complete());

        let prod_swap = parse_expr("A * B -> B * A").unwrap();
        let mut s_prod =
            ProofSession::new(prop_ctx.clone(), "swap_prod".to_string(), &prod_swap, None, None)
                .unwrap();
        s_prod.apply_tactic_str("intro p").unwrap();
        s_prod.apply_tactic_str("destruct p as a b").unwrap();
        s_prod.apply_tactic_str("split").unwrap();
        s_prod.apply_tactic_str("assumption").unwrap();
        s_prod.apply_tactic_str("assumption").unwrap();
        s_prod.verify_completed().unwrap();

        let absurd_ty = parse_expr("Bot -> A").unwrap();
        let mut s_abs =
            ProofSession::new(prop_ctx.clone(), "exfalso".to_string(), &absurd_ty, None, None)
                .unwrap();
        s_abs.apply_tactic_str("intro bot").unwrap();
        s_abs.apply_tactic_str("destruct bot").unwrap();
        s_abs.verify_completed().unwrap();

        let mp_ty = parse_expr("(A -> B) -> A -> B").unwrap();
        let mut s_mp =
            ProofSession::new(prop_ctx, "mp".to_string(), &mp_ty, None, None).unwrap();
        s_mp.apply_tactic_str("intros f a").unwrap();
        s_mp.apply_tactic_str("apply f").unwrap();
        s_mp.apply_tactic_str("assumption").unwrap();
        s_mp.verify_completed().unwrap();
    }
}
