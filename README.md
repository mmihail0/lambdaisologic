The theory behind lambda calculus (and what prompted me to make this) is fully covered in this paper: <br>
https://www.mathstat.dal.ca/~selinger/papers/lambdanotes.pdf <br>
Everything else related to this repo is covered below. lambdaisologic is the repo's name and curry-howard is what the project itself goes by.
# `lambdaisologic`

**An interactive, dependently typed proof assistant and theorem prover in Rust** — built from first principles around the λΠ-calculus, Normalization by Evaluation (NbE), typed holes, backward tactics, a Terminal UI (`ratatui`), and a native desktop GUI (`egui`).

> **Overview:** Under the Curry–Howard correspondence, mathematical propositions are types and proofs are programs. `curry-howard` lets you state and prove properties about data (such as natural numbers and equality) using dependent types, either by writing raw λΠ terms or by working backward from typed holes (`?`) with interactive tactics while watching the underlying proof term take shape in real time. Every completed proof is re-verified by the strict, hole-free kernel before it is accepted or saved.

---

## 1. Introduction: Lambda Calculus & Propositions as Types

### 1.1 A Brief Primer on the Lambda Calculus

Every proof in `curry-howard` is a program written in a typed *lambda calculus*. Only four ideas are needed:

- **Abstraction (anonymous functions):** `\x. e` (written λx. e in textbooks) denotes the function taking an input `x` and returning `e`. For example, `\x. succ x` adds one to its argument.
- **Application and left-associativity:** Calling a function `f` on `a` is written by juxtaposition: `f a`. Multiple arguments associate to the left, so `add 2 3` means `(add 2) 3`.
- **Currying and right-associative arrows:** Multi-argument functions are nested one-argument functions: `\x y. e` is shorthand for `\x. (\y. e)`, and `A -> B -> C` means `A -> (B -> C)`.
- **Computation (β-reduction) and equivalence (α, η):** Applying a lambda substitutes its argument into its body: `(\x. succ x) 4` β-reduces to `succ 4` (`5`). Renaming bound variables does not change meaning (α-equivalence: `\x. x` and `\y. y` are identical), and functions/pairs satisfy η-equivalence (`f ≡ \x. f x` and `p ≡ (fst p, snd p)`). Internally, `curry-howard` decides these equivalences using *Normalization by Evaluation (NbE)* with De Bruijn indices, avoiding variable-capture bugs during substitution.

### 1.2 The Curry–Howard Correspondence

Under the *Curry–Howard correspondence*, a type is read as a logical proposition, and a program that type-checks against a type `P` is a machine-verified proof of `P`:

- **Implication (`A -> B`):** a function `\x. ...` transforming a proof of `A` into a proof of `B`.
- **Conjunction (`A * B`):** a pair `(a, b)` containing both a proof of `A` and a proof of `B`.
- **Disjunction (`Either A B` or `A + B`):** a tagged value, either `inl a` (left) or `inr b` (right).
- **Truth (`Top`) and Falsehood (`Void`):** `Top` is inhabited by `()`, while `Void` has no constructors; negation `~A` is shorthand for `A -> Void`.

### 1.3 From Simple Types to Dependent Types

Simple propositional logic can prove tautologies like `A * B -> B * A`, but cannot express statements about specific values—such as "adding zero on the right leaves any natural number unchanged." In `curry-howard`, terms and types share a single language based on the *λΠ-calculus* (Martin-Löf dependent type theory). Types are first-class values belonging to a universe `Type`, and types may mention values:

- **Dependent functions (Π-types):** `(n : Nat) -> Eq Nat (add n 0) n` (also written `forall (n : Nat), Eq Nat (add n 0) n`). The return type depends on the argument `n`.
- **Dependent pairs (Σ-types):** `(n : Nat) * Eq Nat (add n 0) n` ("there exists a natural number `n` together with a proof that `add n 0 == n`").

### 1.4 Why Interactive Tactics? (The LCF Architecture)

Writing dependent proofs directly as raw λΠ terms—with nested `natElim` and `J` eliminators—quickly becomes tedious. `curry-howard` provides **typed holes** (`?`) and a **backward tactic engine** inside both a Terminal UI and a native Desktop GUI. Instead of writing the whole proof term at once, you start from a hole `?` and apply one small logical step at a time.

> **LCF Soundness Guarantee:** Tactics are *untrusted* helper procedures that only assemble a candidate λΠ term behind the scenes. Whenever zero open goals remain, `curry-howard` pretty-prints the synthesized term, re-parses it, and runs it through the strict, hole-free bidirectional type checker and NbE kernel. A proof is never marked `[QED]` or written to disk unless the kernel itself accepts it.

---

## 2. Getting Started: CLI & Source Files

### 2.1 Command-Line Interface

Run `curry-howard` via `cargo run -- <command>`:

| Command | What it does |
| --- | --- |
| `check <file.ch>` | Type-check every declaration in a file. Prints `[OK]` + normal form for complete definitions, `[AXIOM]` for axioms, and `[HOLE]` for incomplete skeletons. Alias: `--check`. |
| `eval [-f <file.ch>] "<expr>"` | Infer the type of an expression and print `normal-form : type`, optionally with file definitions in scope. Aliases: `--eval`, `--file`. |
| `prove "<prop>" [-d <n>]` | Automatic intuitionistic proof search for purely propositional goals (default depth `32`). Aliases: `--prove`, `--depth`. |
| `tui <file.ch> [theorem]` | Open the interactive TUI with all prior declarations in scope, targeting `theorem` (or the first theorem containing a `?` hole). Aliases: `--tui`, `interactive`. |
| `tui --goal "<name> : <type>" [-f <file.ch>]` | Start a standalone interactive TUI proof session from a CLI proposition (optional `-f` loads definitions). Short flag: `-g`. |
| `gui [file.ch] [theorem]` | Launch the native desktop GUI (`egui`/`eframe`), optionally loading a `.ch` file and targeting a theorem. Alias: `--gui`. |
| `gui --goal "<name> : <type>" [-f <file.ch>]` | Launch the native desktop GUI directly on a standalone proposition. |
| `-h`, `--help`, `help` | Display usage summary and exit `0`. |

### 2.2 Anatomy of a `.ch` File and Typed Holes

A `.ch` file is a sequence of top-to-bottom declarations. Every free name must be declared before use (either via `axiom` or bound in a Π-type). Definitions (`def`, `theorem`, and `lemma` are synonyms) are *transparent*: their bodies unfold during type checking so computation happens automatically. Axioms are opaque.

```text
def add : Nat -> Nat -> Nat =
  \m n. natElim (\k. Nat) n (\k rec. succ rec) m

theorem try_add_zero_right : forall (n : Nat), Eq Nat (add n 0) n = ?
```

A **typed hole** (`?` or `?name`) is a valid placeholder wherever the checker knows the expected type. Running `cargo run -- check examples/interactive.ch` does *not* crash on a hole; instead it prints `[HOLE] try_add_zero_right : ... (1 unsolved goal(s))` along with the hole's expected type. To solve it interactively:

```bash
cargo run -- tui examples/interactive.ch try_add_zero_right
# or in the native desktop GUI:
cargo run -- gui examples/interactive.ch try_add_zero_right
```

---

## 3. Interactive Workspace (TUI & Desktop GUI)

### 3.1 The Three-Pane Layout

Both the Terminal UI (`tui`) and Native Desktop GUI (`gui`) share the same headless `ProofSession` and divide the workspace into three synchronized panes:

1. **Tactic Script & History (left):** Displays the theorem signature followed by the indented tree of executed tactics, highlighting the active branch and listing open sub-goals.
2. **Hypotheses & Current Goal (center / top-right):** Shows the local proof state for the focused hole. Above the divider are your *hypotheses* (local variables and their normalized types in scope). Below the divider is the turnstile `⊢` followed by the normalized *target type*. When zero goals remain, a green `[QED]` kernel-verification banner is displayed.
3. **Live Synthesized Proof Term (right / bottom-right):** Renders the real-time λΠ proof term being constructed behind the scenes (lambdas, `natElim`, `J`, `case`), with remaining `?goal_n` holes highlighted.

### 3.2 Navigating, Undoing, and Saving

Every tactic creates a snapshot so you can experiment freely and undo mistakes at any time. When zero goals remain, `save` (`Ctrl+S`) verifies the completed proof through the strict kernel and splices *only* that theorem's body back into the `.ch` file, leaving all comments and other theorems untouched.

| Prompt Command | Keybinding | Action |
| --- | --- | --- |
| `undo` \| `:u` | `Ctrl+Z` | Undo the last tactic step. |
| `redo` \| `:r` | `Ctrl+Y` | Redo an undone tactic step. |
| `next` \| `prev` \| `goal <n>` | `Tab` \| `Shift+Tab` | Cycle between open sub-goals, or jump to 1-based goal `n`. |
| `save [file.ch]` \| `:w` | `Ctrl+S` | Kernel-verify the completed proof and write it to disk. |
| `help` \| `?` | `Up` / `Down` | Show inline tactic help / browse previous prompt commands. |
| `quit` \| `exit` \| `:q` | `Esc` / `Ctrl+C` / `Ctrl+Q` | Leave the TUI and cleanly restore the terminal. |
| *(scroll proof term)* | `PgUp` / `PgDn` | Scroll the proof term pane vertically when terms grow long. |

---

## 4. Backward Reasoning: A Guided Tour of Every Tactic

In backward reasoning, you look at the goal below the `⊢` line (and the hypotheses above it) and apply a tactic that breaks the goal into simpler pieces.

### 4.1 Functions & Universal Quantification (Π-types)

- `intro [x ...]` / `intros [x ...]`: Moves leading binders from `A -> B` or `(x : A) -> B` into your hypotheses and updates the goal to `B` (wrapping the hole in `\x. ?sub`). Use `intros` with no arguments to introduce all leading binders at once.
- `assumption`: Closes the goal immediately if a local hypothesis (or axiom) matches the goal type up to NbE definitional equality.
- `exact <term>`: Checks `<term>` against the goal and closes it (you may include `?` inside `<term>` to leave partial sub-goals).
- `apply <term>`: Matches the return type of a function/lemma `f : A -> B -> C` against the goal `C` and spawns sub-goals for its remaining arguments. For polymorphic lemmas like `eq_symm` or `add_zero_right`, `apply` automatically unifies determined dependent arguments from the goal.

### 4.2 Pairs & Existential Witnesses (Σ-types)

- `split`: Splits a pair `A * B` or dependent pair `(x : A) * B` into two sub-goals. For a dependent pair like `(n : Nat) * Eq Nat (add n 0) n`, solving the first sub-goal with `exact 2` automatically substitutes `2` into the second sub-goal and simplifies it to `Eq Nat 2 2`.
- `destruct <h> [as x y]` (alias `cases`): Extracts both components of a pair hypothesis `h : A * B` into local transparent definitions `a = fst h : A` and `b = snd h : B`.

### 4.3 Disjunctions & Falsehood (`Either` & `Void`)

- `left` / `right`: For an `Either A B` (or `A + B`) goal, wraps the hole in `inl ?` (goal `A`) or `inr ?` (goal `B`).
- `destruct <h> [as x y]`: Performs case analysis on `h : Either A B` (synthesizing a `case` expression, including dependent motives when the goal mentions `h`) and spawns two sub-goals. If `h : Void`, closes any goal immediately via `absurd`.

### 4.4 Natural Numbers & Structural Induction (`Nat`)

To prove a property `P n` for an arbitrary `n : Nat`, run `induction n as k ih`. The tactic abstracts the goal over `n` to synthesize the motive `\k. P k`, emits a `natElim` term, and spawns two sub-goals:

1. **Base case:** prove `P 0` (already simplified by NbE).
2. **Inductive step:** given `k : Nat` and `ih : P k`, prove `P (succ k)`.

### 4.5 Equality: Definitional vs. Propositional (`refl` & `rewrite`)

> **Definitional vs. Propositional Equality:** Two expressions are *definitionally equal* if NbE reduces them to the same normal form—for example, `add 0 n` reduces to `n` because `add` recurses on its first argument, so it is proved instantly by `refl`. By contrast, `add n 0` is stuck on the unknown variable `n`, so `add n 0` and `n` are only *propositionally equal* and require `induction` and `rewrite`.

- `refl` (alias `reflexivity`): Closes an `Eq A x y` goal whenever `x` and `y` are definitionally equal under NbE.
- `rewrite <eq>` / `rewrite <- <eq>` (alias `rw`): Given any term `eq : Eq A x y` (a local hypothesis like `ih` or an applied lemma like `add_succ_right m k`), `rewrite eq` replaces occurrences of `x` in the goal with `y`, while `rewrite <- eq` replaces `y` with `x` (synthesizing a `J`-eliminator application).

### Tactic Summary

| Tactic | Synthesized λΠ Term | Sub-goals & Purpose |
| --- | --- | --- |
| `intro [x ...]` / `intros` | `\x. ... ?sub` | Move Π-binders from goal into hypotheses. |
| `exact <term>` | `<term>` | Provide exact proof term (or partial term with `?`). |
| `apply <term>` | `f a1 ... ?g1 ...` | Match return type against goal; unify dependent args; spawn rest. |
| `split` | `(?g1, ?g2)` | Split Σ / `*` goal into two sub-goals (dependent-aware). |
| `left` \| `right` | `inl ?g` \| `inr ?g` | Choose left or right branch of an `Either` / `+` goal. |
| `destruct <h> [as x y]` | `case` / `let` / `absurd` | Eliminate `Either`, `Sigma`/`*`, or `Void` hypothesis. |
| `induction <h> [as k ih]` | `natElim P ?b (\k ih. ?s) h` | Structural induction on `h : Nat` (base + step). |
| `refl` \| `reflexivity` | `refl` | Close `Eq A x y` when `x ≡ y` under NbE. |
| `rewrite [<-] <eq>` | `J A P (\a h. h) x y eq ?sub` | Rewrite `x` to `y` (or `y` to `x` with `<-`) in goal. |
| `assumption` | `h` | Close goal with a matching hypothesis/axiom in scope. |

---

## 5. Worked Interactive Examples

All examples below exist as ready-to-solve skeleton theorems in `examples/interactive.ch`.

### Example 1: Swapping a Pair (`try_pair_swap`)

Goal: `(A : Type) -> (B : Type) -> A * B -> B * A`

```text
tactic> intros A B p        -- Hypotheses: A : Type, B : Type, p : A * B  |  Goal: B * A
tactic> destruct p as a b   -- Adds: a : A (let), b : B (let)              |  Goal: B * A
tactic> split               -- Spawns Goal 1: B,  Goal 2: A
tactic> assumption          -- Closes Goal 1 using b; focus moves to Goal 2: A
tactic> assumption          -- Closes Goal 2 using a  =>  [QED] Kernel verified!
```

### Example 2: Right Identity of Addition (`try_add_zero_right`)

Goal: `forall (n : Nat), Eq Nat (add n 0) n`

```text
tactic> intro n                 -- Goal: Eq Nat (add n 0) n   (refl fails here: n is unknown)
tactic> induction n as k ih     -- Base: Eq Nat 0 0  (add 0 0 reduced to 0!)
                                -- Step: k : Nat, ih : Eq Nat (add k 0) k
                                --       ⊢ Eq Nat (succ (add k 0)) (succ k)
tactic> refl                    -- Closes Base! Focus moves automatically to Step.
tactic> rewrite ih              -- Replaces (add k 0) with k => Goal: Eq Nat (succ k) (succ k)
tactic> refl                    -- Closes Step! => [QED] Kernel verified!
```

### Example 3: Commutativity of Addition (`try_add_comm`)

Goal: `forall (n m : Nat), Eq Nat (add n m) (add m n)` (with `eq_symm`, `add_zero_right`, and `add_succ_right` in scope)

```text
tactic> intros n m                      -- Goal: Eq Nat (add n m) (add m n)
tactic> induction n as k ih             -- Base: Eq Nat m (add m 0)
                                        -- Step: Eq Nat (succ (add k m)) (add m (succ k))
tactic> apply eq_symm                   -- Flips Base to: Eq Nat (add m 0) m
tactic> apply add_zero_right            -- Unifies n := m and closes Base!
tactic> rewrite ih                      -- Step becomes: Eq Nat (succ (add m k)) (add m (succ k))
tactic> rewrite <- (add_succ_right m k) -- Step becomes: Eq Nat (add m (succ k)) (add m (succ k))
tactic> refl                            -- [QED] Type 'save' (or Ctrl+S) to write to disk!
```

---

## 6. Syntax & Tactic Cheat Sheet

### Types and Type Formers

| Construct | Accepted Spellings | Notes |
| --- | --- | --- |
| Universe | `Type`, `Set`, `Type 1`, `Type 2` … | `Type : Type 1 : Type 2`. Non-cumulative. |
| Dependent function | `(x : A) -> B`, `(x y : A) -> B`, `forall (x : A), B`, `forall x : A. B` | `B` may mention `x`. Grouped binders desugar to nested Π. |
| Function | `A -> B`, `A → B` | Non-dependent Π. Right-associative. |
| Dependent pair | `(x : A) * B`, `(x : A) /\ B` | Σ-type ("exists `x : A` with `B`"). Right-associative. |
| Product (and) | `A * B`, `A /\ B`, `A & B`, `A ∧ B` | Non-dependent Σ. Left-associative. |
| Sum (or) | `A + B`, `A \/ B`, `A ∨ B`, `Either A B`, `Either<A, B>` | Bare `Either` args must be atomic or parenthesised. |
| Equality | `Eq A x y`, `x == y`, `x = y` | `==` infers `A`; bare `=` only inside terms/parens. |
| Negation & bases | `~A`, `!A`, `¬A`, `not A` \| `Nat` \| `Top`/`Unit`/`True` \| `Void`/`Bot`/`False` | `~A` is sugar for `A -> Void`. |

### Terms, Eliminators, Annotations, and Typed Holes

| Form | Syntax | Meaning |
| --- | --- | --- |
| Lambda / App | `\x. e`, `λx. e`, `fn x => e`, `\(x : A). e` \| `f a` | Function abstraction & left-associative application. |
| Pair / Proj | `(a, b)` \| `fst p`, `snd p` | Dependent pair constructor and projections. |
| Nat / Elim | `zero`, `succ n`, `0 1 2 …` \| `natElim P base step n` | Numerals and dependent induction over `Nat`. |
| Eq / J | `refl` \| `J A P r x y p` | Reflexivity and path induction eliminator. |
| Sum / Case | `inl a`, `inr b` \| `case s [as z return P] of inl x => e1 \| inr y => e2` | Sum injections and non-dependent or dependent case split. |
| Top / Void | `()`, `unit` \| `absurd e`, `absurd[T] e` | Unit value and ex-falso eliminator. |
| Ascription / Let | `(e : T)` \| `let x [: T] = v in e` | Type annotation and transparent local definition. |
| Typed Hole | `?`, `?name` | Check-only placeholder recording an open `Goal`. |

**Precedence (lowest to highest):** λ / `let` / `forall` / `case`; then `->`; `==`; `+`; `*`; `~`; application. Prefix forms (`fst`, `snd`, `inl`, `inr`, `succ`, `absurd`, `Eq`, `natElim`, `J`, `Either`) take atomic arguments.  
**Comments:** `-- …`, `// …`, `/* … */`.

### Standard Tactic Scripts

| Theorem Statement | Tactic Script |
| --- | --- |
| `(A : Type) -> (x y : A) -> Eq A x y -> Eq A y x` | `intro A x y p ; rewrite p ; refl` |
| `(A B : Type) -> A * B -> B * A` | `intros A B p ; destruct p as a b ; split ; assumption ; assumption` |
| `(A B : Type) -> Either A B -> Either B A` | `intros A B s ; destruct s as a b ; right ; assumption ; left ; assumption` |
| `forall (n : Nat), Eq Nat (add n 0) n` | `intro n ; induction n as k ih ; refl ; rewrite ih ; refl` |
| `forall (n m : Nat), Eq Nat (add n (succ m)) (succ (add n m))` | `intros n m ; induction n as k ih ; refl ; rewrite ih ; refl` |
| `(n : Nat) * Eq Nat (add n 0) n` | `split ; exact 2 ; refl` |
