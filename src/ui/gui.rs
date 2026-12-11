use std::fs;
use std::path::{Path, PathBuf};

use curry_howard::parser::{parse_goal_spec, parse_program};
use curry_howard::syntax::SurfaceExpr;
use curry_howard::tactics::{format_expr_display, ProofSession, TheoremSummary};
use curry_howard::typecheck::{check_program_with_holes, Context};
use eframe::egui::{self, Color32, FontId, Key, RichText, ScrollArea, TextFormat};

#[derive(Debug, Clone, PartialEq, Eq)]
enum GuiStatus {
    Info(String),
    Success(String),
    Error(String),
}

pub struct GuiApp {
    session: Option<ProofSession>,
    loaded_file: Option<PathBuf>,
    theorems: Vec<TheoremSummary>,
    selected_theorem: String,
    unicode_mode: bool,
    tactic_input: String,
    cmd_history: Vec<String>,
    cmd_history_idx: Option<usize>,
    status: GuiStatus,
    show_open_dialog: bool,
    open_path_input: String,
    show_new_goal_dialog: bool,
    new_goal_spec: String,
    new_goal_ctx_file: String,
    show_ast_tree: bool,
}

impl GuiApp {
    pub fn new(initial_session: Option<ProofSession>) -> Self {
        let mut loaded_file = None;
        let mut theorems = Vec::new();
        let mut selected_theorem = String::new();

        if let Some(ref s) = initial_session {
            selected_theorem = s.theorem_name.clone();
            if let Some(ref path) = s.source_file {
                loaded_file = Some(path.clone());
                if let Ok(list) = ProofSession::list_theorems_in_file(path) {
                    theorems = list;
                }
            }
        }

        let status = match &initial_session {
            Some(s) if s.is_complete() => match s.verification_status() {
                Ok(()) => GuiStatus::Success(
                    "[qed] proof complete and verified by kernel".to_string(),
                ),
                Err(e) => GuiStatus::Error(format!("verification failed: {}", e)),
            },
            Some(_) => GuiStatus::Info(
                "ready: enter a tactic below or click a hypothesis / quick action".to_string(),
            ),
            None => GuiStatus::Info(
                "no active proof: use 'open file' (Ctrl+O) or 'new goal' to begin".to_string(),
            ),
        };

        Self {
            session: initial_session,
            loaded_file,
            theorems,
            selected_theorem,
            unicode_mode: true,
            tactic_input: String::new(),
            cmd_history: Vec::new(),
            cmd_history_idx: None,
            status,
            show_open_dialog: false,
            open_path_input: "examples/interactive.ch".to_string(),
            show_new_goal_dialog: false,
            new_goal_spec: "id : (A : Type) -> A -> A".to_string(),
            new_goal_ctx_file: String::new(),
            show_ast_tree: false,
        }
    }

    fn execute_tactic(&mut self, tactic: &str) {
        let trimmed = tactic.trim();
        if trimmed.is_empty() {
            return;
        }
        let Some(session) = self.session.as_mut() else {
            self.status = GuiStatus::Error("no active proof session".to_string());
            return;
        };
        if self.cmd_history.last().map(String::as_str) != Some(trimmed) {
            self.cmd_history.push(trimmed.to_string());
        }
        self.cmd_history_idx = None;
        match session.apply_tactic_str(trimmed) {
            Ok(summary) => {
                if session.is_complete() {
                    match session.verification_status() {
                        Ok(()) => {
                            self.status = GuiStatus::Success(format!(
                                "{} — [qed] kernel verified! press Ctrl+S to save.",
                                summary
                            ));
                        }
                        Err(e) => {
                            self.status = GuiStatus::Error(format!("kernel check failed: {}", e));
                        }
                    }
                } else {
                    self.status = GuiStatus::Info(format!(
                        "{} ({} goal(s) remaining)",
                        summary,
                        session.open_goals().len()
                    ));
                }
            }
            Err(e) => {
                self.status = GuiStatus::Error(e.to_string());
            }
        }
    }

    fn do_undo(&mut self) {
        let Some(session) = self.session.as_mut() else {
            return;
        };
        match session.undo() {
            Ok(()) => {
                self.status = GuiStatus::Info(format!(
                    "undid tactic ({} goal(s) open)",
                    session.open_goals().len()
                ));
            }
            Err(e) => self.status = GuiStatus::Error(e.to_string()),
        }
    }

    fn do_redo(&mut self) {
        let Some(session) = self.session.as_mut() else {
            return;
        };
        match session.redo() {
            Ok(()) => {
                if session.is_complete() {
                    match session.verification_status() {
                        Ok(()) => {
                            self.status = GuiStatus::Success(
                                "redid tactic — [qed] kernel verified".to_string(),
                            );
                        }
                        Err(e) => self.status = GuiStatus::Error(e),
                    }
                } else {
                    self.status = GuiStatus::Info(format!(
                        "redid tactic ({} goal(s) open)",
                        session.open_goals().len()
                    ));
                }
            }
            Err(e) => self.status = GuiStatus::Error(e.to_string()),
        }
    }

    fn do_save(&mut self) {
        let Some(session) = self.session.as_mut() else {
            self.status = GuiStatus::Error("no active proof session to save".to_string());
            return;
        };
        match session.save_to_file(None) {
            Ok(path) => {
                if let Ok(list) = ProofSession::list_theorems_in_file(&path) {
                    self.theorems = list;
                }
                self.loaded_file = Some(path.clone());
                self.status = GuiStatus::Success(format!(
                    "kernel-verified proof saved to '{}'",
                    path.display()
                ));
            }
            Err(e) => self.status = GuiStatus::Error(format!("save failed: {}", e)),
        }
    }

    fn load_file(&mut self, path: &Path, theorem: Option<&str>) {
        match ProofSession::from_file(path, theorem) {
            Ok(session) => {
                self.selected_theorem = session.theorem_name.clone();
                self.loaded_file = Some(path.to_path_buf());
                self.theorems = ProofSession::list_theorems_in_file(path).unwrap_or_default();
                self.status = GuiStatus::Info(format!(
                    "loaded '{}' from '{}'",
                    session.theorem_name,
                    path.display()
                ));
                self.session = Some(session);
                self.show_open_dialog = false;
            }
            Err(e) => {
                self.status = GuiStatus::Error(e);
            }
        }
    }

    fn create_new_goal(&mut self) {
        let ctx = if self.new_goal_ctx_file.trim().is_empty() {
            Context::new()
        } else {
            let p = PathBuf::from(self.new_goal_ctx_file.trim());
            let source = match fs::read_to_string(&p) {
                Ok(s) => s,
                Err(e) => {
                    self.status = GuiStatus::Error(format!("error reading '{}': {}", p.display(), e));
                    return;
                }
            };
            let decls = match parse_program(&source) {
                Ok(d) => d,
                Err(e) => {
                    self.status = GuiStatus::Error(e.to_string());
                    return;
                }
            };
            match check_program_with_holes(&decls) {
                Ok((c, _)) => c,
                Err((name, span, err)) => {
                    self.status = GuiStatus::Error(format!(
                        "{} (line {}, col {}): {}",
                        name, span.line, span.col, err
                    ));
                    return;
                }
            }
        };

        match parse_goal_spec(self.new_goal_spec.trim()) {
            Ok((name, ty)) => match ProofSession::new(ctx, name.clone(), &ty, None, None) {
                Ok(session) => {
                    self.selected_theorem = name;
                    self.loaded_file = None;
                    self.theorems.clear();
                    self.session = Some(session);
                    self.show_new_goal_dialog = false;
                    self.status = GuiStatus::Info("started new interactive goal".to_string());
                }
                Err(e) => self.status = GuiStatus::Error(e),
            },
            Err(e) => self.status = GuiStatus::Error(format!("invalid goal: {}", e)),
        }
    }

    fn handle_shortcuts(&mut self, ctx: &egui::Context) {
        let wants_kb = ctx.wants_keyboard_input();
        ctx.input(|i| {
            if i.modifiers.command && i.key_pressed(Key::O) {
                self.show_open_dialog = true;
            }
            if i.modifiers.command && i.key_pressed(Key::S) {
                self.do_save();
            }
            if !wants_kb && i.modifiers.command && i.key_pressed(Key::Z) {
                self.do_undo();
            }
            if !wants_kb && i.modifiers.command && i.key_pressed(Key::Y) {
                self.do_redo();
            }
        });
    }

    fn draw_toolbar(&mut self, ctx: &egui::Context) {
        egui::TopBottomPanel::top("toolbar").show(ctx, |ui| {
            ui.horizontal_wrapped(|ui| {
                if ui.button("open file").clicked() {
                    self.show_open_dialog = true;
                }
                if ui.button("new goal").clicked() {
                    self.show_new_goal_dialog = true;
                }
                ui.separator();

                let can_undo = self.session.as_ref().is_some_and(ProofSession::can_undo);
                let can_redo = self.session.as_ref().is_some_and(ProofSession::can_redo);
                let can_save = self.session.as_ref().is_some_and(ProofSession::is_complete);

                if ui.add_enabled(can_undo, egui::Button::new("undo")).clicked() {
                    self.do_undo();
                }
                if ui.add_enabled(can_redo, egui::Button::new("redo")).clicked() {
                    self.do_redo();
                }
                if ui.add_enabled(can_save, egui::Button::new("save")).clicked() {
                    self.do_save();
                }
                ui.separator();

                let sym_label = if self.unicode_mode {
                    "symbols: unicode (λ →)"
                } else {
                    "symbols: ascii (\\ ->)"
                };
                if ui.button(sym_label).clicked() {
                    self.unicode_mode = !self.unicode_mode;
                }

                if !self.theorems.is_empty() {
                    ui.separator();
                    ui.label("theorem:");
                    let mut chosen: Option<String> = None;
                    egui::ComboBox::from_id_salt("theorem_selector")
                        .selected_text(&self.selected_theorem)
                        .show_ui(ui, |ui| {
                            for thm in &self.theorems {
                                let tag = if thm.has_holes { "[?]" } else { "[ok]" };
                                let label = format!("{} {}", tag, thm.name);
                                if ui
                                    .selectable_label(self.selected_theorem == thm.name, label)
                                    .clicked()
                                {
                                    chosen = Some(thm.name.clone());
                                }
                            }
                        });
                    if let Some(name) = chosen {
                        if let Some(path) = self.loaded_file.clone() {
                            self.load_file(&path, Some(&name));
                        }
                    }
                }
            });
        });
    }

    fn draw_status_bar(&self, ctx: &egui::Context) {
        egui::TopBottomPanel::bottom("status_bar").show(ctx, |ui| {
            ui.horizontal(|ui| {
                let (text, color) = match &self.status {
                    GuiStatus::Info(m) => (m.as_str(), Color32::LIGHT_BLUE),
                    GuiStatus::Success(m) => (m.as_str(), Color32::LIGHT_GREEN),
                    GuiStatus::Error(m) => (m.as_str(), Color32::LIGHT_RED),
                };
                ui.label(RichText::new(text).color(color).monospace());
            });
        });
    }

    fn draw_left_pane(&mut self, ctx: &egui::Context) {
        egui::SidePanel::left("tactic_script_pane")
            .resizable(true)
            .default_width(300.0)
            .min_width(220.0)
            .show(ctx, |ui| {
                ui.heading(RichText::new("tactic script & goal tree").size(14.0));
                ui.separator();

                let mut pending_tactic: Option<String> = None;
                let mut pending_focus: Option<usize> = None;

                if let Some(session) = &self.session {
                    let sig = format_expr_display(&session.theorem_ty_surface, self.unicode_mode);
                    ui.label(
                        RichText::new(format!("theorem {} :", session.theorem_name))
                            .strong()
                            .monospace(),
                    );
                    ui.label(RichText::new(format!("  {}", sig)).monospace().small());
                    ui.separator();

                    let active_branch = session.active_branch_steps();
                    ScrollArea::vertical()
                        .id_salt("tactic_history_scroll")
                        .max_height(ui.available_height() * 0.48)
                        .show(ui, |ui| {
                            if session.history().is_empty() {
                                ui.label(
                                    RichText::new("(no tactics applied yet)")
                                        .color(Color32::GRAY)
                                        .monospace(),
                                );
                            } else {
                                for (idx, step) in session.history().iter().enumerate() {
                                    let indent = "  ".repeat(step.depth);
                                    let is_active = active_branch.contains(&idx);
                                    let marker = if is_active { "▸" } else { "├─" };
                                    let color = if is_active {
                                        Color32::LIGHT_BLUE
                                    } else {
                                        Color32::LIGHT_GRAY
                                    };
                                    ui.label(
                                        RichText::new(format!(
                                            "{}{} {} [?{}]",
                                            indent, marker, step.tactic_text, step.goal_name
                                        ))
                                        .color(color)
                                        .monospace(),
                                    );
                                }
                            }
                            if !session.open_goals().is_empty() {
                                ui.add_space(6.0);
                                ui.label(RichText::new("open sub-goals:").small().color(Color32::GRAY));
                                for (i, g) in session.open_goals().iter().enumerate() {
                                    let is_cur = i == session.active_goal_index();
                                    let label = format!(
                                        "{}: ?{} : {}",
                                        i + 1,
                                        g.name,
                                        format_expr_display(&g.target_surface, self.unicode_mode)
                                    );
                                    if ui.selectable_label(is_cur, RichText::new(label).monospace().small()).clicked() {
                                        pending_focus = Some(i + 1);
                                    }
                                }
                            }
                        });

                    ui.separator();
                    ui.label(RichText::new("quick tactics").small().color(Color32::GRAY));
                    let suggested = session.suggested_goal_tactics();
                    ui.horizontal_wrapped(|ui| {
                        for (label, cmd) in suggested {
                            if ui.small_button(label).clicked() {
                                pending_tactic = Some(cmd.to_string());
                            }
                        }
                    });
                } else {
                    ui.label("open a .ch file or create a new goal.");
                }

                ui.separator();
                ui.label(RichText::new("command prompt").small().color(Color32::GRAY));
                ui.horizontal(|ui| {
                    let resp = ui.add(
                        egui::TextEdit::singleline(&mut self.tactic_input)
                            .hint_text("intro n | induction n | rewrite ih | refl")
                            .font(egui::TextStyle::Monospace)
                            .desired_width(ui.available_width() - 48.0),
                    );
                    if resp.has_focus() {
                        if ui.input(|i| i.key_pressed(Key::ArrowUp)) && !self.cmd_history.is_empty() {
                            let next = match self.cmd_history_idx {
                                None => self.cmd_history.len() - 1,
                                Some(0) => 0,
                                Some(k) => k - 1,
                            };
                            self.cmd_history_idx = Some(next);
                            self.tactic_input = self.cmd_history[next].clone();
                        }
                        if ui.input(|i| i.key_pressed(Key::ArrowDown)) {
                            if let Some(cur) = self.cmd_history_idx {
                                if cur + 1 >= self.cmd_history.len() {
                                    self.cmd_history_idx = None;
                                    self.tactic_input.clear();
                                } else {
                                    self.cmd_history_idx = Some(cur + 1);
                                    self.tactic_input = self.cmd_history[cur + 1].clone();
                                }
                            }
                        }
                    }
                    let enter_pressed =
                        resp.lost_focus() && ui.input(|i| i.key_pressed(Key::Enter));
                    if enter_pressed || ui.button("run").clicked() {
                        let cmd = std::mem::take(&mut self.tactic_input);
                        pending_tactic = Some(cmd);
                        resp.request_focus();
                    }
                });

                if let Some(idx) = pending_focus {
                    if let Some(session) = self.session.as_mut() {
                        let _ = session.focus_goal(idx);
                    }
                }
                if let Some(cmd) = pending_tactic {
                    self.execute_tactic(&cmd);
                }
            });
    }

    fn draw_right_pane(&mut self, ctx: &egui::Context) {
        egui::SidePanel::right("live_proof_term_pane")
            .resizable(true)
            .default_width(360.0)
            .min_width(240.0)
            .show(ctx, |ui| {
                ui.horizontal(|ui| {
                    ui.heading(RichText::new("live synthesized proof term").size(14.0));
                    ui.with_layout(egui::Layout::right_to_left(egui::Align::Center), |ui| {
                        if let Some(session) = &self.session {
                            let term_text = format_expr_display(
                                &session.live_proof_surface(),
                                self.unicode_mode,
                            );
                            if ui.small_button("copy term").clicked() {
                                ctx.copy_text(term_text);
                                self.status =
                                    GuiStatus::Info("copied proof term to clipboard".to_string());
                            }
                            ui.toggle_value(&mut self.show_ast_tree, "tree");
                        }
                    });
                });
                ui.separator();

                if let Some(session) = &self.session {
                    let surface = session.live_proof_surface();
                    let active_hole = session.active_goal().map(|g| g.name.as_str());
                    let text = format_expr_display(&surface, self.unicode_mode);

                    ScrollArea::both()
                        .id_salt("proof_term_scroll")
                        .show(ui, |ui| {
                            if self.show_ast_tree {
                                render_collapsible_expr(ui, &surface, self.unicode_mode, 0);
                            } else {
                                let job = highlight_proof_term(&text, active_hole);
                                ui.label(job);
                            }
                        });
                } else {
                    ui.label(RichText::new("(no proof term)").color(Color32::GRAY));
                }
            });
    }

    fn draw_center_pane(&mut self, ctx: &egui::Context) {
        egui::CentralPanel::default().show(ctx, |ui| {
            let mut pending_tactic: Option<String> = None;
            let mut pending_focus: Option<usize> = None;

            if let Some(session) = &self.session {
                let total = session.open_goals().len();
                let header = if let Some(g) = session.active_goal() {
                    format!(
                        "hypotheses & active goal [{}/{}: ?{}]",
                        session.active_goal_index() + 1,
                        total,
                        g.name
                    )
                } else {
                    "hypotheses & active goal [0 remaining — qed]".to_string()
                };
                ui.heading(RichText::new(header).size(14.0));
                ui.separator();

                if !session.open_goals().is_empty() {
                    ui.horizontal_wrapped(|ui| {
                        for (i, g) in session.open_goals().iter().enumerate() {
                            let selected = i == session.active_goal_index();
                            if ui
                                .selectable_label(selected, format!("{}: ?{}", i + 1, g.name))
                                .clicked()
                            {
                                pending_focus = Some(i + 1);
                            }
                        }
                    });
                    ui.separator();
                }

                if let Some(goal) = session.active_goal() {
                    let hyps = session.active_hypotheses_with_actions();
                    ScrollArea::vertical()
                        .id_salt("hypotheses_scroll")
                        .max_height(ui.available_height() * 0.55)
                        .show(ui, |ui| {
                            if hyps.is_empty() {
                                ui.label(
                                    RichText::new("(no local hypotheses)")
                                        .color(Color32::GRAY)
                                        .monospace(),
                                );
                            } else {
                                for (hyp, actions) in &hyps {
                                    let ty_str =
                                        format_expr_display(&hyp.ty_surface, self.unicode_mode);
                                    let tag = if hyp.is_let { " (let)" } else { "" };
                                    ui.horizontal_wrapped(|ui| {
                                        let resp = ui.label(
                                            RichText::new(format!("{}", hyp.name))
                                                .color(Color32::YELLOW)
                                                .strong()
                                                .monospace(),
                                        );
                                        ui.label(
                                            RichText::new(format!(": {}{}", ty_str, tag))
                                                .monospace(),
                                        );
                                        for act in actions {
                                            if ui.small_button(act).clicked() {
                                                pending_tactic = Some(act.clone());
                                            }
                                        }
                                        resp.context_menu(|ui| {
                                            for act in actions {
                                                if ui.button(act).clicked() {
                                                    pending_tactic = Some(act.clone());
                                                    ui.close_menu();
                                                }
                                            }
                                        });
                                    });
                                }
                            }
                        });

                    ui.separator();
                    let target_str = format_expr_display(&goal.target_surface, self.unicode_mode);
                    ui.horizontal_wrapped(|ui| {
                        ui.label(
                            RichText::new("⊢ ")
                                .color(Color32::LIGHT_GREEN)
                                .strong()
                                .size(15.0)
                                .monospace(),
                        );
                        ui.label(
                            RichText::new(target_str)
                                .color(Color32::WHITE)
                                .strong()
                                .size(14.0)
                                .monospace(),
                        );
                    });
                } else {
                    ui.add_space(12.0);
                    match session.verification_status() {
                        Ok(()) => {
                            ui.label(
                                RichText::new("[qed] all goals solved & verified by λΠ nbe kernel")
                                    .color(Color32::LIGHT_GREEN)
                                    .strong()
                                    .size(15.0)
                                    .monospace(),
                            );
                            ui.add_space(6.0);
                            ui.label("click 'save' (or press Ctrl+S) to export the pure v0.3 proof term.");
                        }
                        Err(e) => {
                            ui.label(
                                RichText::new(format!("kernel verification error: {}", e))
                                    .color(Color32::LIGHT_RED)
                                    .monospace(),
                            );
                        }
                    }
                }
            } else {
                ui.heading(RichText::new("hypotheses & active goal").size(14.0));
                ui.separator();
                ui.label("select 'open file' or 'new goal' from the top toolbar.");
            }

            if let Some(idx) = pending_focus {
                if let Some(session) = self.session.as_mut() {
                    let _ = session.focus_goal(idx);
                }
            }
            if let Some(cmd) = pending_tactic {
                self.execute_tactic(&cmd);
            }
        });
    }

    fn draw_dialogs(&mut self, ctx: &egui::Context) {
        if self.show_open_dialog {
            let mut open = self.show_open_dialog;
            let mut to_load: Option<PathBuf> = None;
            egui::Window::new("open .ch file")
                .open(&mut open)
                .resizable(false)
                .show(ctx, |ui| {
                    ui.label("file path:");
                    ui.text_edit_singleline(&mut self.open_path_input);
                    ui.horizontal(|ui| {
                        if ui.button("load").clicked() {
                            to_load = Some(PathBuf::from(self.open_path_input.trim()));
                        }
                        if ui.button("examples/interactive.ch").clicked() {
                            to_load = Some(PathBuf::from("examples/interactive.ch"));
                        }
                        if ui.button("examples/dependent.ch").clicked() {
                            to_load = Some(PathBuf::from("examples/dependent.ch"));
                        }
                    });
                });
            self.show_open_dialog = open;
            if let Some(path) = to_load {
                self.load_file(&path, None);
            }
        }

        if self.show_new_goal_dialog {
            let mut open = self.show_new_goal_dialog;
            let mut trigger = false;
            egui::Window::new("new goal")
                .open(&mut open)
                .resizable(false)
                .show(ctx, |ui| {
                    ui.label("goal specification (<name> : <type>):");
                    ui.text_edit_singleline(&mut self.new_goal_spec);
                    ui.label("optional context .ch file:");
                    ui.text_edit_singleline(&mut self.new_goal_ctx_file);
                    if ui.button("start session").clicked() {
                        trigger = true;
                    }
                });
            self.show_new_goal_dialog = open;
            if trigger {
                self.create_new_goal();
            }
        }
    }
}

impl eframe::App for GuiApp {
    fn update(&mut self, ctx: &egui::Context, _frame: &mut eframe::Frame) {
        self.handle_shortcuts(ctx);
        self.draw_toolbar(ctx);
        self.draw_status_bar(ctx);
        self.draw_left_pane(ctx);
        self.draw_right_pane(ctx);
        self.draw_center_pane(ctx);
        self.draw_dialogs(ctx);
    }
}

fn highlight_proof_term(text: &str, active_hole: Option<&str>) -> egui::text::LayoutJob {
    let mut job = egui::text::LayoutJob::default();
    let font = FontId::monospace(13.0);
    let mut i = 0usize;
    let bytes = text.as_bytes();

    while i < bytes.len() {
        let ch = text[i..].chars().next().unwrap();
        if ch == '?' {
            let start = i;
            i += 1;
            while i < bytes.len()
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'\'')
            {
                i += 1;
            }
            let tok = &text[start..i];
            let hole_name = &text[start + 1..i];
            let color = if active_hole == Some(hole_name) {
                Color32::from_rgb(80, 220, 255)
            } else {
                Color32::YELLOW
            };
            job.append(
                tok,
                0.0,
                TextFormat {
                    font_id: font.clone(),
                    color,
                    ..Default::default()
                },
            );
        } else if ch.is_ascii_alphabetic() || ch == '_' {
            let start = i;
            while i < bytes.len()
                && (bytes[i].is_ascii_alphanumeric() || bytes[i] == b'_' || bytes[i] == b'\'')
            {
                i += 1;
            }
            let word = &text[start..i];
            let color = match word {
                "natElim" | "J" | "case" | "of" | "as" | "return" | "let" | "in" | "absurd" => {
                    Color32::from_rgb(210, 140, 255)
                }
                "refl" | "zero" | "succ" | "inl" | "inr" | "fst" | "snd" => {
                    Color32::from_rgb(130, 220, 150)
                }
                "Nat" | "Eq" | "Type" | "Either" | "Top" | "Bot" | "Void" => {
                    Color32::from_rgb(130, 190, 255)
                }
                _ => Color32::LIGHT_GRAY,
            };
            job.append(
                word,
                0.0,
                TextFormat {
                    font_id: font.clone(),
                    color,
                    ..Default::default()
                },
            );
        } else {
            let len = ch.len_utf8();
            let tok = &text[i..i + len];
            let color = if matches!(ch, '\\' | 'λ' | '→' | '≡' | '×') {
                Color32::from_rgb(255, 180, 100)
            } else {
                Color32::GRAY
            };
            job.append(
                tok,
                0.0,
                TextFormat {
                    font_id: font.clone(),
                    color,
                    ..Default::default()
                },
            );
            i += len;
        }
    }
    job
}

fn render_collapsible_expr(ui: &mut egui::Ui, expr: &SurfaceExpr, unicode: bool, depth: usize) {
    match expr {
        SurfaceExpr::Lam { param, body, .. } => {
            let lam = if unicode { "λ" } else { "\\" };
            egui::CollapsingHeader::new(RichText::new(format!("{}{}.", lam, param)).monospace())
                .id_salt(("lam", depth, param))
                .default_open(depth < 3)
                .show(ui, |ui| {
                    render_collapsible_expr(ui, body, unicode, depth + 1);
                });
        }
        SurfaceExpr::NatElim {
            motive,
            base,
            step,
            target,
        } => {
            egui::CollapsingHeader::new(RichText::new("natElim").monospace())
                .id_salt(("natElim", depth))
                .default_open(depth < 3)
                .show(ui, |ui| {
                    ui.label(
                        RichText::new(format!("motive: {}", format_expr_display(motive, unicode)))
                            .monospace(),
                    );
                    egui::CollapsingHeader::new(RichText::new("base").monospace())
                        .id_salt(("natElim_base", depth))
                        .default_open(true)
                        .show(ui, |ui| render_collapsible_expr(ui, base, unicode, depth + 1));
                    egui::CollapsingHeader::new(RichText::new("step").monospace())
                        .id_salt(("natElim_step", depth))
                        .default_open(true)
                        .show(ui, |ui| render_collapsible_expr(ui, step, unicode, depth + 1));
                    ui.label(
                        RichText::new(format!("target: {}", format_expr_display(target, unicode)))
                            .monospace(),
                    );
                });
        }
        SurfaceExpr::J {
            ty,
            motive,
            refl_case,
            lhs,
            rhs,
            eq_proof,
        } => {
            egui::CollapsingHeader::new(RichText::new("J").monospace())
                .id_salt(("J", depth))
                .default_open(depth < 2)
                .show(ui, |ui| {
                    ui.label(
                        RichText::new(format!("type: {}", format_expr_display(ty, unicode)))
                            .monospace(),
                    );
                    ui.label(
                        RichText::new(format!("motive: {}", format_expr_display(motive, unicode)))
                            .monospace(),
                    );
                    ui.label(
                        RichText::new(format!(
                            "refl: {}",
                            format_expr_display(refl_case, unicode)
                        ))
                        .monospace(),
                    );
                    ui.label(
                        RichText::new(format!(
                            "lhs/rhs: {} , {}",
                            format_expr_display(lhs, unicode),
                            format_expr_display(rhs, unicode)
                        ))
                        .monospace(),
                    );
                    ui.label(
                        RichText::new(format!("proof: {}", format_expr_display(eq_proof, unicode)))
                            .monospace(),
                    );
                });
        }
        SurfaceExpr::Pair(l, r) => {
            egui::CollapsingHeader::new(RichText::new("pair").monospace())
                .id_salt(("pair", depth))
                .default_open(true)
                .show(ui, |ui| {
                    render_collapsible_expr(ui, l, unicode, depth + 1);
                    render_collapsible_expr(ui, r, unicode, depth + 1);
                });
        }
        _ => {
            ui.label(RichText::new(format_expr_display(expr, unicode)).monospace());
        }
    }
}

pub fn run_gui(initial_session: Option<ProofSession>) -> Result<(), String> {
    let options = eframe::NativeOptions {
        viewport: egui::ViewportBuilder::default()
            .with_inner_size([1180.0, 740.0])
            .with_min_inner_size([800.0, 520.0])
            .with_title("curry-howard v0.4.1"),
        ..Default::default()
    };
    eframe::run_native(
        "curry-howard",
        options,
        Box::new(move |_cc| Ok(Box::new(GuiApp::new(initial_session)))),
    )
    .map_err(|e| e.to_string())
}
