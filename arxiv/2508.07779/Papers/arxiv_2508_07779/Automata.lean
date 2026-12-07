module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Deepalakshmi D, Lisa Mathew, "Hexagonal
   Picture Scanning Automata", arXiv:2508.07779v1, https://arxiv.org/abs/2508.07779. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Computability.NFA
import Mathlib.Logic.Relation
public import Papers.arxiv_2508_07779.Scanning
import Mathlib.Data.Fintype.Sum
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.Powerset

/-!
# General Hexagonal Boustrophedon and Returning Finite Automata

This module formalizes Section 3 (General Hexagonal Boustrophedon Finite Automata, GHBFA and
GHBDFA) and Section 4 (General Hexagonal Returning Finite Automata, GHRFA) of Deepalakshmi D and
Lisa Mathew, *Hexagonal Picture Scanning Automata* (`arXiv:2508.07779v1`), together with the core
automaton constructions establishing Theorems 3 and 4, Lemma 1, and Corollary 2.

## Main definitions

* `GHBFA α Q`: 8-tuple General Hexagonal Boustrophedon Finite Automaton with forward/backward
  state partition `forwardStates` (`Q_f` / `Q_b`), transitions `trans` (`R_f`, `R_b`, `R_#`),
  initial state `start ∈ Q_f`, final states `accept`, and scanning direction `dir : ScanDir`.
* `GHBFA.IsDeterministic`: determinism predicate (`GHBDFA`, `main.tex` line 511).
* `GHBFA.Config`, `GHBFA.Step` (`⊢_M`), `GHBFA.Steps` (`⊢*_M`), `GHBFA.Accepts`, `GHBFA.language`:
  erasing-configuration semantics (`main.tex` lines 339–349).
* `GHRFA α Q`, `GHRFA.Config`, `GHRFA.Step`, `GHRFA.Steps`, `GHRFA.Accepts`, `GHRFA.language`:
  General Hexagonal Returning Finite Automaton and its erasing-configuration semantics.
* `ghbfaFamily`, `ghbdfaFamily`, `ghbfaTotalFamily`, `ghrfaFamily`: picture language families
  `L_d(GHBFA)`, `L_d(GHBDFA)`, `L(GHBFA)`, and `L_d(GHRFA)`.

## Main results

* `GHBFA.mem_language_iff_nfa` & `GHRFA.mem_language_iff_nfa`: exact equivalence between the
  erasing-configuration semantics `⊢*_M` and `Mathlib.Computability.NFA` acceptance on the 1D
  boustrophedon and returning scan words.
* `GHBFA.language_withDir` & `GHRFA.language_withDir`: direction-reduction identity (`main.tex`
  line 504).
* `theorem_3`: `L_d(GHBFA) = L_d(GHBDFA)` via the polarity-preserving subset construction
  (`main.tex` lines 604–609).
* `theorem_4`: `L(HBFA) = L(HRFA)` via even-block reversal (`main.tex` lines 670–687).
* `ghrfaFamily_dHRFA_eq_opr0` & `ghrfaFamily_dHRFA_eq_opR3`: closure of `L_{d_{HRFA}}(GHRFA)`
  under `r_0` (all-block reversal) and `R_3` (whole-word reversal).
-/

namespace Papers.arxiv_2508_07779

public section

/-! ### General Hexagonal Boustrophedon Finite Automata (GHBFA) -/

/-- A General Hexagonal Boustrophedon Finite Automaton `M = (Q, Σ, R, s, F, #, □, d)`
(Section 3, `main.tex` line 290). Symbols in `Σ` are represented by `some a : Option α`, the
border marker `#` is `none : Option α`, and the state set `Q` is partitioned into forward states
`Q_f = forwardStates` and backward states `Q_b = {q | q ∉ forwardStates}`. -/
structure GHBFA (α Q : Type*) where
  /-- Set of forward states `Q_f ⊆ Q` (backward states are `Q_b = Q \ Q_f`). -/
  forwardStates : Set Q
  /-- Transition relation `R ⊆ Q × (Σ ∪ {#}) × Q`, given as successor sets `trans q x ⊆ Q`. -/
  trans : Q → Option α → Set Q
  /-- Initial state `s ∈ Q_f`. -/
  start : Q
  /-- Set of accepting (final) states `F ⊆ Q`. -/
  accept : Set Q
  /-- Scanning direction mode `d ∈ D`. -/
  dir : ScanDir
  /-- The initial state belongs to `Q_f`. -/
  start_forward : start ∈ forwardStates
  /-- Forward symbol transitions (`R_f`) stay in `Q_f`. -/
  trans_sym_forward :
    ∀ {q p : Q} {a : α}, q ∈ forwardStates → p ∈ trans q (some a) → p ∈ forwardStates
  /-- Backward symbol transitions (`R_b`) stay in `Q_b`. -/
  trans_sym_backward :
    ∀ {q p : Q} {a : α}, q ∉ forwardStates → p ∈ trans q (some a) → p ∉ forwardStates
  /-- Border transitions (`R_#`) strictly alternate between `Q_f` and `Q_b`. -/
  trans_border : ∀ {q p : Q}, p ∈ trans q none → (q ∈ forwardStates ↔ p ∉ forwardStates)

/-- Determinism for a GHBFA (`GHBDFA`, `main.tex` line 511): for every state `p` and input
`x ∈ Σ ∪ {#}`, there is at most one successor state `q` with `p x → q ∈ R`. -/
@[expose]
def GHBFA.IsDeterministic {α Q : Type*} (M : GHBFA α Q) : Prop :=
  ∀ (p : Q) (x : Option α) (q₁ q₂ : Q), q₁ ∈ M.trans p x → q₂ ∈ M.trans p x → q₁ = q₂

/-- Replace the scanning direction mode of a GHBFA while keeping all other components identical
(`main.tex` line 504). -/
@[expose]
def GHBFA.withDir {α Q : Type*} (M : GHBFA α Q) (d : ScanDir) : GHBFA α Q :=
  { M with dir := d }

/-- Underlying Mathlib `NFA` over `Option α` associated to a `GHBFA`. -/
@[expose]
def GHBFA.toNFA {α Q : Type*} (M : GHBFA α Q) : NFA (Option α) Q where
  step := M.trans
  start := { M.start }
  accept := M.accept

/-- Transition relation of `M.toNFA`. -/
@[simp] theorem GHBFA.mem_toNFA_step {α Q : Type*} (M : GHBFA α Q) (q : Q) (x : Option α)
    (p : Q) : p ∈ M.toNFA.step q x ↔ p ∈ M.trans q x := by rfl

/-- Start state set of `M.toNFA`. -/
@[simp] theorem GHBFA.toNFA_start {α Q : Type*} (M : GHBFA α Q) :
    M.toNFA.start = { M.start } := rfl

/-- Accepting state set of `M.toNFA`. -/
@[simp] theorem GHBFA.toNFA_accept {α Q : Type*} (M : GHBFA α Q) :
    M.toNFA.accept = M.accept := rfl

/-- Reindex the state space of a `GHBFA` along an equivalence `e : Q ≃ Q'`. -/
@[expose]
def GHBFA.reindex {α Q Q' : Type*} (M : GHBFA α Q) (e : Q ≃ Q') : GHBFA α Q' where
  forwardStates := e.symm ⁻¹' M.forwardStates
  trans q' x := e.symm ⁻¹' M.trans (e.symm q') x
  start := e M.start
  accept := e.symm ⁻¹' M.accept
  dir := M.dir
  start_forward := by simpa using M.start_forward
  trans_sym_forward hq ht := M.trans_sym_forward hq ht
  trans_sym_backward hq ht := M.trans_sym_backward hq ht
  trans_border ht := M.trans_border ht

/-- An erasing configuration `(q, A, dir)` of a GHBFA scanning a picture `P` (`main.tex` lines
339–349). Cells already read are overwritten with `none` (`□`); `remaining` tracks the remaining
cells and border markers in the deterministic scan order of `M.dir`. -/
structure GHBFA.Config {α Q : Type*} (M : GHBFA α Q) (P : HexPicture α) where
  /-- Current control state. -/
  state : Q
  /-- Partially erased picture grid (`some a` = unread symbol, `none` = erased `□`). -/
  grid : HexCell P.l P.m P.n → Option α
  /-- Current line phase (`true` = forward `f`, `false` = backward `b`). -/
  forward : Bool
  /-- Remaining scan trace of cells and `#` borders. -/
  remaining : List (Option (HexCell P.l P.m P.n))

/-- Initial configuration `c_{init}(P)` of a GHBFA on input picture `P`. -/
@[expose]
def GHBFA.initConfig {α Q : Type*} (M : GHBFA α Q) (P : HexPicture α) : M.Config P where
  state := M.start
  grid := fun c ↦ some (P.val c)
  forward := true
  remaining := scanBoustrophedonCells M.dir P.l P.m P.n P.hl P.hm P.hn

/-- Single erasing transition step `⊢_M` of a GHBFA (`main.tex` lines 340–345). -/
inductive GHBFA.Step {α Q : Type*} (M : GHBFA α Q) (P : HexPicture α) :
    M.Config P → M.Config P → Prop
  /-- Forward symbol transition (`R_f`): erase the next cell to `□` and stay in phase `f`. -/
  | symForward {p q : Q} {grid : HexCell P.l P.m P.n → Option α}
      {pos : HexCell P.l P.m P.n} {rest : List (Option (HexCell P.l P.m P.n))} {a : α}
      (hf : p ∈ M.forwardStates) (hcell : grid pos = some a) (ht : q ∈ M.trans p (some a)) :
      GHBFA.Step M P
        ⟨p, grid, true, some pos :: rest⟩
        ⟨q, Function.update grid pos none, true, rest⟩
  /-- Backward symbol transition (`R_b`): erase the next cell to `□` and stay in phase `b`. -/
  | symBackward {p q : Q} {grid : HexCell P.l P.m P.n → Option α}
      {pos : HexCell P.l P.m P.n} {rest : List (Option (HexCell P.l P.m P.n))} {a : α}
      (hb : p ∉ M.forwardStates) (hcell : grid pos = some a) (ht : q ∈ M.trans p (some a)) :
      GHBFA.Step M P
        ⟨p, grid, false, some pos :: rest⟩
        ⟨q, Function.update grid pos none, false, rest⟩
  /-- Border transition (`R_#`): leave the grid unchanged and flip the phase `f ↔ b`. -/
  | border {p q : Q} {grid : HexCell P.l P.m P.n → Option α} {fwd : Bool}
      {rest : List (Option (HexCell P.l P.m P.n))} (ht : q ∈ M.trans p none) :
      GHBFA.Step M P
        ⟨p, grid, fwd, none :: rest⟩
        ⟨q, grid, !fwd, rest⟩

/-- Reflexive transitive closure `⊢*_M` of `GHBFA.Step` (`main.tex` line 346). -/
def GHBFA.Steps {α Q : Type*} (M : GHBFA α Q) (P : HexPicture α) :
    M.Config P → M.Config P → Prop :=
  Relation.ReflTransGen (M.Step P)

/-- Reflexivity of `GHBFA.Steps`. -/
theorem GHBFA.steps_refl {α Q : Type*} (M : GHBFA α Q) (P : HexPicture α) (c : M.Config P) :
    M.Steps P c c :=
  @Relation.ReflTransGen.refl _ (M.Step P) c

/-- Transitivity step of `GHBFA.Steps`. -/
theorem GHBFA.steps_step {α Q : Type*} {M : GHBFA α Q} {P : HexPicture α}
    {c₁ c₂ c₃ : M.Config P} (h₁ : M.Steps P c₁ c₂) (h₂ : M.Step P c₂ c₃) :
    M.Steps P c₁ c₃ :=
  Relation.ReflTransGen.tail h₁ h₂

/-- Final configuration predicate: traversal is complete, every cell has been erased to `□`,
and the automaton is in a final state `q ∈ F` (`main.tex` lines 339, 349). -/
def GHBFA.IsFinalConfig {α Q : Type*} (M : GHBFA α Q) (P : HexPicture α) (c : M.Config P) : Prop :=
  c.remaining = [] ∧ (∀ pos, c.grid pos = none) ∧ c.state ∈ M.accept

/-- Unfolding lemma for `GHBFA.IsFinalConfig`. -/
theorem GHBFA.isFinalConfig_iff {α Q : Type*} (M : GHBFA α Q) (P : HexPicture α)
    (c : M.Config P) :
    M.IsFinalConfig P c ↔
      c.remaining = [] ∧ (∀ pos, c.grid pos = none) ∧ c.state ∈ M.accept := by rfl

/-- Acceptance of a non-empty hexagonal picture `P` by a GHBFA `M` (`main.tex` lines 346–349). -/
def GHBFA.Accepts {α Q : Type*} (M : GHBFA α Q) (P : HexPicture α) : Prop :=
  ∃ c, M.Steps P (M.initConfig P) c ∧ M.IsFinalConfig P c

/-- Unfolding lemma for `GHBFA.Accepts`. -/
theorem GHBFA.accepts_iff {α Q : Type*} (M : GHBFA α Q) (P : HexPicture α) :
    M.Accepts P ↔ ∃ c, M.Steps P (M.initConfig P) c ∧ M.IsFinalConfig P c := by rfl

/-- Hexagonal picture language accepted by a GHBFA `M`. -/
def GHBFA.language {α Q : Type*} (M : GHBFA α Q) : HexPictureLanguage α :=
  { P | M.Accepts P }

/-! ### General Hexagonal Returning Finite Automata (GHRFA) -/

/-- A General Hexagonal Returning Finite Automaton `M = (Q, Σ, R, s, F, #, □, d)`
(Section 4, `main.tex` lines 610–687). Every line is scanned in the same orientation, with `#`
transitions separating consecutive lines. -/
structure GHRFA (α Q : Type*) where
  /-- Transition relation `R ⊆ Q × (Σ ∪ {#}) × Q`, given as successor sets `trans q x ⊆ Q`. -/
  trans : Q → Option α → Set Q
  /-- Initial state `s ∈ Q`. -/
  start : Q
  /-- Set of accepting (final) states `F ⊆ Q`. -/
  accept : Set Q
  /-- Scanning direction mode `d ∈ D'`. -/
  dir : ScanDir

/-- Replace the scanning direction mode of a GHRFA while keeping all other components identical. -/
@[expose]
def GHRFA.withDir {α Q : Type*} (M : GHRFA α Q) (d : ScanDir) : GHRFA α Q :=
  { M with dir := d }

/-- Underlying Mathlib `NFA` over `Option α` associated to a `GHRFA`. -/
@[expose]
def GHRFA.toNFA {α Q : Type*} (M : GHRFA α Q) : NFA (Option α) Q where
  step := M.trans
  start := { M.start }
  accept := M.accept

/-- Transition relation of `M.toNFA` for a `GHRFA`. -/
@[simp] theorem GHRFA.mem_toNFA_step {α Q : Type*} (M : GHRFA α Q) (q : Q) (x : Option α)
    (p : Q) : p ∈ M.toNFA.step q x ↔ p ∈ M.trans q x := by rfl

/-- Forget the forward/backward partition of a `GHBFA` to obtain a `GHRFA` with the same
transitions. -/
@[expose]
def GHBFA.toGHRFA {α Q : Type*} (M : GHBFA α Q) (d : ScanDir) : GHRFA α Q where
  trans := M.trans
  start := M.start
  accept := M.accept
  dir := d

/-- Reindex the state space of a `GHRFA` along an equivalence `e : Q ≃ Q'`. -/
@[expose]
def GHRFA.reindex {α Q Q' : Type*} (M : GHRFA α Q) (e : Q ≃ Q') : GHRFA α Q' where
  trans q' x := e.symm ⁻¹' M.trans (e.symm q') x
  start := e M.start
  accept := e.symm ⁻¹' M.accept
  dir := M.dir

/-- An erasing configuration of a GHRFA scanning a picture `P`. -/
structure GHRFA.Config {α Q : Type*} (M : GHRFA α Q) (P : HexPicture α) where
  /-- Current control state. -/
  state : Q
  /-- Partially erased picture grid (`some a` = unread symbol, `none` = erased `□`). -/
  grid : HexCell P.l P.m P.n → Option α
  /-- Remaining returning scan trace of cells and `#` borders. -/
  remaining : List (Option (HexCell P.l P.m P.n))

/-- Initial configuration of a GHRFA on input picture `P`. -/
@[expose]
def GHRFA.initConfig {α Q : Type*} (M : GHRFA α Q) (P : HexPicture α) : M.Config P where
  state := M.start
  grid := fun c ↦ some (P.val c)
  remaining := scanReturningCells M.dir P.l P.m P.n P.hl P.hm P.hn

/-- Single erasing transition step `⊢_M` of a GHRFA. -/
inductive GHRFA.Step {α Q : Type*} (M : GHRFA α Q) (P : HexPicture α) :
    M.Config P → M.Config P → Prop
  /-- Symbol transition: erase the next cell to `□`. -/
  | sym {p q : Q} {grid : HexCell P.l P.m P.n → Option α}
      {pos : HexCell P.l P.m P.n} {rest : List (Option (HexCell P.l P.m P.n))} {a : α}
      (hcell : grid pos = some a) (ht : q ∈ M.trans p (some a)) :
      GHRFA.Step M P
        ⟨p, grid, some pos :: rest⟩
        ⟨q, Function.update grid pos none, rest⟩
  /-- Border transition (`#`): move to the start of the next line leaving the grid unchanged. -/
  | border {p q : Q} {grid : HexCell P.l P.m P.n → Option α}
      {rest : List (Option (HexCell P.l P.m P.n))} (ht : q ∈ M.trans p none) :
      GHRFA.Step M P
        ⟨p, grid, none :: rest⟩
        ⟨q, grid, rest⟩

/-- Reflexive transitive closure `⊢*_M` of `GHRFA.Step`. -/
def GHRFA.Steps {α Q : Type*} (M : GHRFA α Q) (P : HexPicture α) :
    M.Config P → M.Config P → Prop :=
  Relation.ReflTransGen (M.Step P)

/-- Reflexivity of `GHRFA.Steps`. -/
theorem GHRFA.steps_refl {α Q : Type*} (M : GHRFA α Q) (P : HexPicture α) (c : M.Config P) :
    M.Steps P c c :=
  @Relation.ReflTransGen.refl _ (M.Step P) c

/-- Transitivity step of `GHRFA.Steps`. -/
theorem GHRFA.steps_step {α Q : Type*} {M : GHRFA α Q} {P : HexPicture α}
    {c₁ c₂ c₃ : M.Config P} (h₁ : M.Steps P c₁ c₂) (h₂ : M.Step P c₂ c₃) :
    M.Steps P c₁ c₃ :=
  Relation.ReflTransGen.tail h₁ h₂

/-- Final configuration predicate for a GHRFA. -/
def GHRFA.IsFinalConfig {α Q : Type*} (M : GHRFA α Q) (P : HexPicture α) (c : M.Config P) : Prop :=
  c.remaining = [] ∧ (∀ pos, c.grid pos = none) ∧ c.state ∈ M.accept

/-- Unfolding lemma for `GHRFA.IsFinalConfig`. -/
theorem GHRFA.isFinalConfig_iff {α Q : Type*} (M : GHRFA α Q) (P : HexPicture α)
    (c : M.Config P) :
    M.IsFinalConfig P c ↔
      c.remaining = [] ∧ (∀ pos, c.grid pos = none) ∧ c.state ∈ M.accept := by rfl

/-- Acceptance of a non-empty hexagonal picture `P` by a GHRFA `M`. -/
def GHRFA.Accepts {α Q : Type*} (M : GHRFA α Q) (P : HexPicture α) : Prop :=
  ∃ c, M.Steps P (M.initConfig P) c ∧ M.IsFinalConfig P c

/-- Unfolding lemma for `GHRFA.Accepts`. -/
theorem GHRFA.accepts_iff {α Q : Type*} (M : GHRFA α Q) (P : HexPicture α) :
    M.Accepts P ↔ ∃ c, M.Steps P (M.initConfig P) c ∧ M.IsFinalConfig P c := by rfl

/-- Hexagonal picture language accepted by a GHRFA `M`. -/
def GHRFA.language {α Q : Type*} (M : GHRFA α Q) : HexPictureLanguage α :=
  { P | M.Accepts P }

/-! ### Equivalence of erasing-configuration semantics with `NFA` acceptance -/

private def GridInvariant {α : Type*} (P : HexPicture α)
    (grid : HexCell P.l P.m P.n → Option α)
    (rem : List (Option (HexCell P.l P.m P.n))) : Prop :=
  (rem.filterMap id).Nodup ∧
  ∀ pos : HexCell P.l P.m P.n,
    (some pos ∈ rem → grid pos = some (P.val pos)) ∧
    (some pos ∉ rem → grid pos = none)

private theorem gridInvariant_cons_some {α : Type*} {P : HexPicture α}
    {grid : HexCell P.l P.m P.n → Option α}
    {pos : HexCell P.l P.m P.n} {rest : List (Option (HexCell P.l P.m P.n))}
    (hinv : GridInvariant P grid (some pos :: rest)) :
    GridInvariant P (Function.update grid pos none) rest := by
  rcases hinv with ⟨hnodup, hcells⟩
  simp only [List.filterMap_cons, id_eq, List.nodup_cons] at hnodup
  rcases hnodup with ⟨hnotmem, hnodup_rest⟩
  have hpos_not_in_rest : some pos ∉ rest := by
    intro hmem
    exact hnotmem (List.mem_filterMap.mpr ⟨some pos, hmem, rfl⟩)
  refine ⟨hnodup_rest, fun pos' ↦ ⟨?_, ?_⟩⟩
  · intro hmem
    have hne : pos' ≠ pos := by
      rintro rfl
      exact hpos_not_in_rest hmem
    rw [Function.update_of_ne hne]
    exact (hcells pos').1 (List.mem_cons_of_mem _ hmem)
  · intro hnot
    by_cases heq : pos' = pos
    · subst heq
      simp
    · rw [Function.update_of_ne heq]
      refine (hcells pos').2 ?_
      simp [heq, hnot]

private theorem gridInvariant_cons_none {α : Type*} {P : HexPicture α}
    {grid : HexCell P.l P.m P.n → Option α}
    {rest : List (Option (HexCell P.l P.m P.n))}
    (hinv : GridInvariant P grid (none :: rest)) :
    GridInvariant P grid rest := by
  rcases hinv with ⟨hnodup, hcells⟩
  simp only [List.filterMap_cons, id_eq] at hnodup
  refine ⟨hnodup, fun pos ↦ ⟨?_, ?_⟩⟩
  · intro hmem
    exact (hcells pos).1 (List.mem_cons_of_mem _ hmem)
  · intro hnot
    refine (hcells pos).2 ?_
    simp [hnot]

private theorem ghbfa_steps_iff_nfa {α Q : Type*} (M : GHBFA α Q) (P : HexPicture α)
    (rem : List (Option (HexCell P.l P.m P.n))) :
    ∀ (q : Q) (grid : HexCell P.l P.m P.n → Option α) (fwd : Bool),
      GridInvariant P grid rem →
      (fwd = true ↔ q ∈ M.forwardStates) →
      ((∃ c, M.Steps P ⟨q, grid, fwd, rem⟩ c ∧ M.IsFinalConfig P c) ↔
        rem.map (Option.map P.val) ∈ M.toNFA.acceptsFrom {q}) := by
  induction rem with
  | nil =>
    intro q grid fwd hinv _
    constructor
    · rintro ⟨c, hsteps, _, _, hacc⟩
      cases Relation.ReflTransGen.cases_head hsteps with
      | inl heq =>
        subst heq
        simpa [NFA.nil_mem_acceptsFrom, GHBFA.toNFA] using hacc
      | inr h =>
        rcases h with ⟨_, hstep, _⟩
        cases hstep
    · intro hmem
      simp only [List.map_nil, NFA.nil_mem_acceptsFrom, Set.mem_singleton_iff,
        exists_eq_left, GHBFA.toNFA] at hmem
      refine ⟨⟨q, grid, fwd, []⟩, Relation.ReflTransGen.refl, rfl, ?_, hmem⟩
      intro pos
      exact (hinv.2 pos).2 (by simp)
  | cons hd rest ih =>
    intro q grid fwd hinv hphase
    cases hd with
    | some pos =>
      have hcell : grid pos = some (P.val pos) := (hinv.2 pos).1 (by simp)
      have hinv' := gridInvariant_cons_some hinv
      constructor
      · rintro ⟨c, hsteps, hfin⟩
        cases Relation.ReflTransGen.cases_head hsteps with
        | inl heq =>
          subst heq
          cases hfin.1
        | inr h =>
          rcases h with ⟨c₁, hstep, hrest⟩
          cases hstep with
          | symForward hf hcell' ht =>
            have ha : _ = P.val pos := Option.some.inj (hcell'.symm.trans hcell)
            subst ha
            have hrec :=
              (ih _ _ true hinv' (by simp [M.trans_sym_forward hf ht])).mp ⟨c, hrest, hfin⟩
            rw [List.map_cons, Option.map_some, NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton,
              NFA.mem_acceptsFrom]
            rw [NFA.mem_acceptsFrom] at hrec
            rcases hrec with ⟨s, hs, hseval⟩
            exact ⟨s, hs, NFA.mem_evalFrom_iff_exists.mpr ⟨_, ht, hseval⟩⟩
          | symBackward hb hcell' ht =>
            have ha : _ = P.val pos := Option.some.inj (hcell'.symm.trans hcell)
            subst ha
            have hrec :=
              (ih _ _ false hinv' (by simp [M.trans_sym_backward hb ht])).mp ⟨c, hrest, hfin⟩
            rw [List.map_cons, Option.map_some, NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton,
              NFA.mem_acceptsFrom]
            rw [NFA.mem_acceptsFrom] at hrec
            rcases hrec with ⟨s, hs, hseval⟩
            exact ⟨s, hs, NFA.mem_evalFrom_iff_exists.mpr ⟨_, ht, hseval⟩⟩
      · intro hmem
        rw [List.map_cons, Option.map_some, NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton,
          NFA.mem_acceptsFrom] at hmem
        rcases hmem with ⟨s, hs, hseval⟩
        rcases NFA.mem_evalFrom_iff_exists.mp hseval with ⟨q₁, hq₁, hs₁⟩
        have hmem' : rest.map (Option.map P.val) ∈ M.toNFA.acceptsFrom {q₁} :=
          NFA.mem_acceptsFrom.mpr ⟨s, hs, hs₁⟩
        cases fwd with
        | true =>
          have hf : q ∈ M.forwardStates := hphase.mp rfl
          have hphase' : true = true ↔ q₁ ∈ M.forwardStates := by
            simp [M.trans_sym_forward hf hq₁]
          rcases (ih q₁ (Function.update grid pos none) true hinv' hphase').mpr hmem' with
            ⟨c, hrest, hfin⟩
          exact ⟨c, Relation.ReflTransGen.head (GHBFA.Step.symForward hf hcell hq₁) hrest, hfin⟩
        | false =>
          have hb : q ∉ M.forwardStates := by
            intro h
            have := hphase.mpr h
            cases this
          have hphase' : false = true ↔ q₁ ∈ M.forwardStates := by
            simp [M.trans_sym_backward hb hq₁]
          rcases (ih q₁ (Function.update grid pos none) false hinv' hphase').mpr hmem' with
            ⟨c, hrest, hfin⟩
          exact ⟨c, Relation.ReflTransGen.head (GHBFA.Step.symBackward hb hcell hq₁) hrest, hfin⟩
    | none =>
      have hinv' := gridInvariant_cons_none hinv
      constructor
      · rintro ⟨c, hsteps, hfin⟩
        cases Relation.ReflTransGen.cases_head hsteps with
        | inl heq =>
          subst heq
          cases hfin.1
        | inr h =>
          rcases h with ⟨c₁, hstep, hrest⟩
          cases hstep with
          | border ht =>
            have hrec := (ih _ grid (!fwd) hinv' (by
              have hb := M.trans_border ht
              cases fwd <;> simp_all)).mp ⟨c, hrest, hfin⟩
            rw [List.map_cons, Option.map_none, NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton,
              NFA.mem_acceptsFrom]
            rw [NFA.mem_acceptsFrom] at hrec
            rcases hrec with ⟨s, hs, hseval⟩
            exact ⟨s, hs, NFA.mem_evalFrom_iff_exists.mpr ⟨_, ht, hseval⟩⟩
      · intro hmem
        rw [List.map_cons, Option.map_none, NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton,
          NFA.mem_acceptsFrom] at hmem
        rcases hmem with ⟨s, hs, hseval⟩
        rcases NFA.mem_evalFrom_iff_exists.mp hseval with ⟨q₁, hq₁, hs₁⟩
        have hmem' : rest.map (Option.map P.val) ∈ M.toNFA.acceptsFrom {q₁} :=
          NFA.mem_acceptsFrom.mpr ⟨s, hs, hs₁⟩
        have hphase' : (!fwd) = true ↔ q₁ ∈ M.forwardStates := by
          have hb := M.trans_border hq₁
          cases fwd <;> simp_all
        rcases (ih q₁ grid (!fwd) hinv' hphase').mpr hmem' with ⟨c, hrest, hfin⟩
        exact ⟨c, Relation.ReflTransGen.head (GHBFA.Step.border hq₁) hrest, hfin⟩

/-- Exact equivalence between GHBFA erasing-configuration acceptance and `Mathlib.Computability.NFA`
acceptance on the boustrophedon scan word `scanBoustrophedon M.dir P`. -/
theorem GHBFA.mem_language_iff_nfa {α Q : Type*} (M : GHBFA α Q) (P : HexPicture α) :
    P ∈ M.language ↔ scanBoustrophedon M.dir P ∈ M.toNFA.accepts := by
  have hinv : GridInvariant P (fun c ↦ some (P.val c))
      (scanBoustrophedonCells M.dir P.l P.m P.n P.hl P.hm P.hn) := by
    refine ⟨scanBoustrophedonCells_filterMap_nodup M.dir P.l P.m P.n P.hl P.hm P.hn, fun pos ↦ ?_⟩
    exact ⟨fun _ ↦ rfl, fun hnot ↦ absurd (mem_scanBoustrophedonCells M.dir P.l P.m P.n
      P.hl P.hm P.hn pos) hnot⟩
  have hphase : true = true ↔ M.start ∈ M.forwardStates := by simp [M.start_forward]
  have h := ghbfa_steps_iff_nfa M P (scanBoustrophedonCells M.dir P.l P.m P.n P.hl P.hm P.hn)
    M.start (fun c ↦ some (P.val c)) true hinv hphase
  rw [scanBoustrophedon_eq_map_cells, NFA.accepts_eq_acceptsFrom_start]
  exact h

private theorem ghrfa_steps_iff_nfa {α Q : Type*} (M : GHRFA α Q) (P : HexPicture α)
    (rem : List (Option (HexCell P.l P.m P.n))) :
    ∀ (q : Q) (grid : HexCell P.l P.m P.n → Option α),
      GridInvariant P grid rem →
      ((∃ c, M.Steps P ⟨q, grid, rem⟩ c ∧ M.IsFinalConfig P c) ↔
        rem.map (Option.map P.val) ∈ M.toNFA.acceptsFrom {q}) := by
  induction rem with
  | nil =>
    intro q grid hinv
    constructor
    · rintro ⟨c, hsteps, _, _, hacc⟩
      cases Relation.ReflTransGen.cases_head hsteps with
      | inl heq =>
        subst heq
        simpa [NFA.nil_mem_acceptsFrom, GHRFA.toNFA] using hacc
      | inr h => rcases h with ⟨_, hstep, _⟩; cases hstep
    · intro hmem
      simp only [List.map_nil, NFA.nil_mem_acceptsFrom, Set.mem_singleton_iff,
        exists_eq_left, GHRFA.toNFA] at hmem
      refine ⟨⟨q, grid, []⟩, Relation.ReflTransGen.refl, rfl, ?_, hmem⟩
      intro pos
      exact (hinv.2 pos).2 (by simp)
  | cons hd rest ih =>
    intro q grid hinv
    cases hd with
    | some pos =>
      have hcell : grid pos = some (P.val pos) := (hinv.2 pos).1 (by simp)
      have hinv' := gridInvariant_cons_some hinv
      constructor
      · rintro ⟨c, hsteps, hfin⟩
        cases Relation.ReflTransGen.cases_head hsteps with
        | inl heq => subst heq; cases hfin.1
        | inr h =>
          rcases h with ⟨c₁, hstep, hrest⟩
          cases hstep with
          | sym hcell' ht =>
            have ha : _ = P.val pos := Option.some.inj (hcell'.symm.trans hcell)
            subst ha
            have hrec := (ih _ _ hinv').mp ⟨c, hrest, hfin⟩
            rw [List.map_cons, Option.map_some, NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton,
              NFA.mem_acceptsFrom]
            rw [NFA.mem_acceptsFrom] at hrec
            rcases hrec with ⟨s, hs, hseval⟩
            exact ⟨s, hs, NFA.mem_evalFrom_iff_exists.mpr ⟨_, ht, hseval⟩⟩
      · intro hmem
        rw [List.map_cons, Option.map_some, NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton,
          NFA.mem_acceptsFrom] at hmem
        rcases hmem with ⟨s, hs, hseval⟩
        rcases NFA.mem_evalFrom_iff_exists.mp hseval with ⟨q₁, hq₁, hs₁⟩
        have hmem' : rest.map (Option.map P.val) ∈ M.toNFA.acceptsFrom {q₁} :=
          NFA.mem_acceptsFrom.mpr ⟨s, hs, hs₁⟩
        rcases (ih q₁ (Function.update grid pos none) hinv').mpr hmem' with ⟨c, hrest, hfin⟩
        exact ⟨c, Relation.ReflTransGen.head (GHRFA.Step.sym hcell hq₁) hrest, hfin⟩
    | none =>
      have hinv' := gridInvariant_cons_none hinv
      constructor
      · rintro ⟨c, hsteps, hfin⟩
        cases Relation.ReflTransGen.cases_head hsteps with
        | inl heq => subst heq; cases hfin.1
        | inr h =>
          rcases h with ⟨c₁, hstep, hrest⟩
          cases hstep with
          | border ht =>
            have hrec := (ih _ grid hinv').mp ⟨c, hrest, hfin⟩
            rw [List.map_cons, Option.map_none, NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton,
              NFA.mem_acceptsFrom]
            rw [NFA.mem_acceptsFrom] at hrec
            rcases hrec with ⟨s, hs, hseval⟩
            exact ⟨s, hs, NFA.mem_evalFrom_iff_exists.mpr ⟨_, ht, hseval⟩⟩
      · intro hmem
        rw [List.map_cons, Option.map_none, NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton,
          NFA.mem_acceptsFrom] at hmem
        rcases hmem with ⟨s, hs, hseval⟩
        rcases NFA.mem_evalFrom_iff_exists.mp hseval with ⟨q₁, hq₁, hs₁⟩
        have hmem' : rest.map (Option.map P.val) ∈ M.toNFA.acceptsFrom {q₁} :=
          NFA.mem_acceptsFrom.mpr ⟨s, hs, hs₁⟩
        rcases (ih q₁ grid hinv').mpr hmem' with ⟨c, hrest, hfin⟩
        exact ⟨c, Relation.ReflTransGen.head (GHRFA.Step.border hq₁) hrest, hfin⟩

/-- Exact equivalence between GHRFA erasing-configuration acceptance and `Mathlib.Computability.NFA`
acceptance on the returning scan word `scanReturning M.dir P`. -/
theorem GHRFA.mem_language_iff_nfa {α Q : Type*} (M : GHRFA α Q) (P : HexPicture α) :
    P ∈ M.language ↔ scanReturning M.dir P ∈ M.toNFA.accepts := by
  have hinv : GridInvariant P (fun c ↦ some (P.val c))
      (scanReturningCells M.dir P.l P.m P.n P.hl P.hm P.hn) := by
    refine ⟨scanReturningCells_filterMap_nodup M.dir P.l P.m P.n P.hl P.hm P.hn, fun pos ↦ ?_⟩
    exact ⟨fun _ ↦ rfl, fun hnot ↦ absurd (mem_scanReturningCells M.dir P.l P.m P.n
      P.hl P.hm P.hn pos) hnot⟩
  have h := ghrfa_steps_iff_nfa M P (scanReturningCells M.dir P.l P.m P.n P.hl P.hm P.hn)
    M.start (fun c ↦ some (P.val c)) hinv
  rw [scanReturning_eq_map_cells, NFA.accepts_eq_acceptsFrom_start]
  exact h

/-! ### Direction reduction (`main.tex` line 504) and language families -/

/-- Fundamental direction-reduction property (`main.tex` line 504): a picture `P` is accepted by
a GHBFA `M` in direction `M.dir` iff `dirOp M.dir • P` is accepted by `M.withDir dHBFA`. -/
theorem GHBFA.mem_language_iff_withDir_dHBFA {α Q : Type*} (M : GHBFA α Q) (P : HexPicture α) :
    P ∈ M.language ↔ (dirOp M.dir • P) ∈ (M.withDir dHBFA).language := by
  rw [GHBFA.mem_language_iff_nfa, GHBFA.mem_language_iff_nfa]
  change scanBoustrophedon M.dir P ∈ M.toNFA.accepts ↔
    scanBoustrophedon dHBFA (dirOp M.dir • P) ∈ M.toNFA.accepts
  rw [scanBoustrophedon_eq_dHBFA_smul]

/-- Direction-reduction language identity for GHBFA:
`(M.withDir dHBFA).language = applyLang (dirOp M.dir) M.language`. -/
theorem GHBFA.language_withDir_dHBFA {α Q : Type*} (M : GHBFA α Q) :
    (M.withDir dHBFA).language = applyLang (dirOp M.dir) M.language := by
  ext P
  rw [mem_applyLang_iff, GHBFA.mem_language_iff_withDir_dHBFA M ((dirOp M.dir)⁻¹ • P),
    smul_inv_smul]

/-- Direction-reduction property for GHRFA. -/
theorem GHRFA.mem_language_iff_withDir_dHRFA {α Q : Type*} (M : GHRFA α Q) (P : HexPicture α) :
    P ∈ M.language ↔ (dirOp M.dir • P) ∈ (M.withDir dHRFA).language := by
  rw [GHRFA.mem_language_iff_nfa, GHRFA.mem_language_iff_nfa]
  change scanReturning M.dir P ∈ M.toNFA.accepts ↔
    scanReturning dHRFA (dirOp M.dir • P) ∈ M.toNFA.accepts
  rw [scanReturning_eq_dHRFA_smul]

/-- Direction-reduction language identity for GHRFA:
`(M.withDir dHRFA).language = applyLang (dirOp M.dir) M.language`. -/
theorem GHRFA.language_withDir_dHRFA {α Q : Type*} (M : GHRFA α Q) :
    (M.withDir dHRFA).language = applyLang (dirOp M.dir) M.language := by
  ext P
  rw [mem_applyLang_iff, GHRFA.mem_language_iff_withDir_dHRFA M ((dirOp M.dir)⁻¹ • P),
    smul_inv_smul]

/-- The family `L_d(GHBFA)` of hexagonal picture languages accepted by finite-state GHBFAs
operating in direction `d` (`main.tex` line 511). -/
@[expose]
def ghbfaFamily (α : Type*) (d : ScanDir) : HexPictureLanguageFamily α :=
  { L | ∃ (Q : Type) (_ : Fintype Q) (M : GHBFA α Q), M.dir = d ∧ M.language = L }

/-- The family `L_d(GHBDFA)` of hexagonal picture languages accepted by deterministic finite-state
GHBFAs operating in direction `d` (`main.tex` line 511). -/
@[expose]
def ghbdfaFamily (α : Type*) (d : ScanDir) : HexPictureLanguageFamily α :=
  { L | ∃ (Q : Type) (_ : Fintype Q) (M : GHBFA α Q),
      M.IsDeterministic ∧ M.dir = d ∧ M.language = L }

/-- The total GHBFA picture language family `L(GHBFA) = ⋃_{d ∈ D} L_d(GHBFA)` (`main.tex`
line 512). -/
@[expose]
def ghbfaTotalFamily (α : Type*) : HexPictureLanguageFamily α :=
  ⋃ d : ScanDir, ghbfaFamily α d

/-- Express `ghbfaTotalFamily` as the indexed union over all twelve scanning directions. -/
theorem ghbfaTotalFamily_eq_iUnion (α : Type*) :
    ghbfaTotalFamily α = ⋃ d : ScanDir, ghbfaFamily α d := rfl

/-- Membership characterization for `ghbfaTotalFamily`. -/
theorem mem_ghbfaTotalFamily_iff (α : Type*) (L : HexPictureLanguage α) :
    L ∈ ghbfaTotalFamily α ↔ ∃ d : ScanDir, L ∈ ghbfaFamily α d := Set.mem_iUnion

/-- The family `L_d(GHRFA)` of hexagonal picture languages accepted by finite-state GHRFAs
operating in direction `d` (`main.tex` line 642). -/
@[expose]
def ghrfaFamily (α : Type*) (d : ScanDir) : HexPictureLanguageFamily α :=
  { L | ∃ (Q : Type) (_ : Fintype Q) (M : GHRFA α Q), M.dir = d ∧ M.language = L }

private def nfaReindex {γ Q Q' : Type*} (A : NFA γ Q) (e : Q ≃ Q') : NFA γ Q' where
  step q' x := { p' | e.symm p' ∈ A.step (e.symm q') x }
  start := e.symm ⁻¹' A.start
  accept := e.symm ⁻¹' A.accept

private theorem nfa_evalFrom_reindex {γ Q Q' : Type*} (A : NFA γ Q) (e : Q ≃ Q')
    (S : Set Q) (w : List γ) :
    (nfaReindex A e).evalFrom (e.symm ⁻¹' S) w = e.symm ⁻¹' (A.evalFrom S w) := by
  induction w generalizing S with
  | nil => simp [NFA.evalFrom_nil]
  | cons a rest ih =>
    simp only [NFA.evalFrom_cons]
    have hstep : (nfaReindex A e).stepSet (e.symm ⁻¹' S) a = e.symm ⁻¹' (A.stepSet S a) := by
      ext q'
      simp only [nfaReindex, NFA.mem_stepSet, Set.mem_preimage, Set.mem_ofPred_eq]
      constructor
      · rintro ⟨t', ht', hstep'⟩
        exact ⟨e.symm t', ht', hstep'⟩
      · rintro ⟨t, ht, hstep'⟩
        exact ⟨e t, by simpa using ht, by simpa using hstep'⟩
    rw [hstep, ih]

/-- Reindexing states along an equivalence preserves the accepted GHBFA language. -/
theorem GHBFA.language_reindex {α Q Q' : Type*} (M : GHBFA α Q) (e : Q ≃ Q') :
    (M.reindex e).language = M.language := by
  ext P
  rw [GHBFA.mem_language_iff_nfa, GHBFA.mem_language_iff_nfa]
  simp only [NFA.mem_accepts]
  have hstart : (M.reindex e).toNFA.start = e.symm ⁻¹' M.toNFA.start := by
    ext q'
    simp [GHBFA.reindex, GHBFA.toNFA, Equiv.symm_apply_eq]
  have heval := nfa_evalFrom_reindex M.toNFA e M.toNFA.start (scanBoustrophedon M.dir P)
  change (∃ s ∈ e.symm ⁻¹' M.accept,
      s ∈ (nfaReindex M.toNFA e).evalFrom (M.reindex e).toNFA.start (scanBoustrophedon M.dir P)) ↔ _
  rw [hstart, heval]
  constructor
  · rintro ⟨s', hs', hev⟩
    exact ⟨e.symm s', hs', hev⟩
  · rintro ⟨s, hs, hev⟩
    exact ⟨e s, by simpa [GHBFA.toNFA] using hs, by simpa using hev⟩

/-- Reindexing states along an equivalence preserves the accepted GHRFA language. -/
theorem GHRFA.language_reindex {α Q Q' : Type*} (M : GHRFA α Q) (e : Q ≃ Q') :
    (M.reindex e).language = M.language := by
  ext P
  rw [GHRFA.mem_language_iff_nfa, GHRFA.mem_language_iff_nfa]
  simp only [NFA.mem_accepts]
  have hstart : (M.reindex e).toNFA.start = e.symm ⁻¹' M.toNFA.start := by
    ext q'
    simp [GHRFA.reindex, GHRFA.toNFA, Equiv.symm_apply_eq]
  have heval := nfa_evalFrom_reindex M.toNFA e M.toNFA.start (scanReturning M.dir P)
  change (∃ s ∈ e.symm ⁻¹' M.accept,
      s ∈ (nfaReindex M.toNFA e).evalFrom (M.reindex e).toNFA.start (scanReturning M.dir P)) ↔ _
  rw [hstart, heval]
  constructor
  · rintro ⟨s', hs', hev⟩
    exact ⟨e.symm s', hs', hev⟩
  · rintro ⟨s, hs, hev⟩
    exact ⟨e s, by simpa [GHRFA.toNFA] using hs, by simpa using hev⟩

/-- Any `GHBFA` over a finite state space in any universe belongs to `ghbfaFamily`. -/
theorem GHBFA.mem_ghbfaFamily {α Q : Type*} [Finite Q] (M : GHBFA α Q) :
    M.language ∈ ghbfaFamily α M.dir := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  exact ⟨Fin n, inferInstance, M.reindex e, rfl, M.language_reindex e⟩

/-- Any `GHRFA` over a finite state space in any universe belongs to `ghrfaFamily`. -/
theorem GHRFA.mem_ghrfaFamily {α Q : Type*} [Finite Q] (M : GHRFA α Q) :
    M.language ∈ ghrfaFamily α M.dir := by
  obtain ⟨n, ⟨e⟩⟩ := Finite.exists_equiv_fin Q
  exact ⟨Fin n, inferInstance, M.reindex e, rfl, M.language_reindex e⟩

/-! ### Theorem 3: Determinization of GHBFA (`L_d(GHBFA) = L_d(GHBDFA)`) -/

/-- Polarity-preserving subset construction turning any `GHBFA α Q` into an equivalent
deterministic `GHBFA α (Set Q ⊕ Set Q)`. Forward subsets live in `Sum.inl`, backward subsets live
in `Sum.inr`. -/
@[expose]
def GHBFA.toGHBDFA {α Q : Type*} (M : GHBFA α Q) : GHBFA α (Set Q ⊕ Set Q) where
  forwardStates := { x | x.isLeft = true }
  trans q x := { p | match q, x, p with
    | Sum.inl S, some a, Sum.inl T => T = M.toNFA.stepSet S (some a)
    | Sum.inr S, some a, Sum.inr T => T = M.toNFA.stepSet S (some a)
    | Sum.inl S, none, Sum.inr T => T = M.toNFA.stepSet S none
    | Sum.inr S, none, Sum.inl T => T = M.toNFA.stepSet S none
    | _, _, _ => False }
  start := Sum.inl {M.start}
  accept := { x | match x with
    | Sum.inl S => (S ∩ M.accept).Nonempty
    | Sum.inr S => (S ∩ M.accept).Nonempty }
  dir := M.dir
  start_forward := rfl
  trans_sym_forward := by
    intro q p a hq ht
    cases q <;> cases p <;> simp_all
  trans_sym_backward := by
    intro q p a hq ht
    cases q <;> cases p <;> simp_all
  trans_border := by
    intro q p ht
    cases q <;> cases p <;> simp_all

/-- The subset-construction automaton `M.toGHBDFA` is deterministic. -/
theorem GHBFA.toGHBDFA_isDeterministic {α Q : Type*} (M : GHBFA α Q) :
    M.toGHBDFA.IsDeterministic := by
  intro p x q₁ q₂ h₁ h₂
  change q₁ ∈ M.toGHBDFA.trans p x at h₁
  change q₂ ∈ M.toGHBDFA.trans p x at h₂
  cases p <;> cases x <;> cases q₁ <;> cases q₂ <;> simp_all [GHBFA.toGHBDFA]

private theorem toGHBDFA_evalFrom {α Q : Type*} (M : GHBFA α Q) (w : List (Option α)) :
    ∀ (b : Bool) (S : Set Q),
      (M.toGHBDFA.toNFA.evalFrom {if b then Sum.inl S else Sum.inr S} w) =
        {if b.xor (w.countP Option.isNone % 2 == 1) then
          Sum.inl (M.toNFA.evalFrom S w)
        else
          Sum.inr (M.toNFA.evalFrom S w)} := by
  induction w with
  | nil =>
    intro b S
    simp [NFA.evalFrom_nil]
  | cons x xs ih =>
    intro b S
    rw [NFA.evalFrom_cons, NFA.evalFrom_cons]
    cases x with
    | some a =>
      have hstep : M.toGHBDFA.toNFA.stepSet {if b then Sum.inl S else Sum.inr S} (some a) =
          {if b then Sum.inl (M.toNFA.stepSet S (some a))
           else Sum.inr (M.toNFA.stepSet S (some a))} := by
        cases b <;> ext y <;> cases y <;> simp [GHBFA.toGHBDFA, GHBFA.toNFA, NFA.stepSet_singleton]
      rw [hstep, ih b (M.toNFA.stepSet S (some a))]
      simp
    | none =>
      have hstep : M.toGHBDFA.toNFA.stepSet {if b then Sum.inl S else Sum.inr S} none =
          {if !b then Sum.inl (M.toNFA.stepSet S none)
           else Sum.inr (M.toNFA.stepSet S none)} := by
        cases b <;> ext y <;> cases y <;> simp [GHBFA.toGHBDFA, GHBFA.toNFA, NFA.stepSet_singleton]
      rw [hstep, ih (!b) (M.toNFA.stepSet S none)]
      have hpar : ((!b).xor (xs.countP Option.isNone % 2 == 1)) =
          (b.xor ((xs.countP Option.isNone + 1) % 2 == 1)) := by
        rcases Nat.mod_two_eq_zero_or_one (xs.countP Option.isNone) with h | h <;>
          cases b <;> simp [h, Nat.add_mod]
      simp [hpar]

/-- The subset-construction automaton `M.toGHBDFA` accepts the same hexagonal picture language
as `M`. -/
theorem GHBFA.toGHBDFA_language {α Q : Type*} (M : GHBFA α Q) :
    M.toGHBDFA.language = M.language := by
  ext P
  rw [GHBFA.mem_language_iff_nfa, GHBFA.mem_language_iff_nfa]
  simp only [NFA.mem_accepts]
  have hstart : M.toGHBDFA.toNFA.start = {if true then Sum.inl {M.start} else Sum.inr {M.start}} :=
    rfl
  change (∃ s ∈ M.toGHBDFA.accept,
      s ∈ M.toGHBDFA.toNFA.evalFrom M.toGHBDFA.toNFA.start (scanBoustrophedon M.dir P)) ↔ _
  rw [hstart, toGHBDFA_evalFrom]
  cases true.xor ((scanBoustrophedon M.dir P).countP Option.isNone % 2 == 1) <;>
    simp [GHBFA.toGHBDFA, GHBFA.toNFA, Set.Nonempty, and_comm]

/-- **Theorem 3** (`main.tex` lines 604–609): For every scanning direction mode `d`,
`L_d(GHBFA) = L_d(GHBDFA)`. -/
theorem theorem_3 (α : Type*) (d : ScanDir) :
    ghbfaFamily α d = ghbdfaFamily α d := by
  classical
  ext L
  constructor
  · rintro ⟨Q, hfin, M, hdir, rfl⟩
    refine ⟨Set Q ⊕ Set Q, inferInstance, M.toGHBDFA, M.toGHBDFA_isDeterministic, hdir,
      M.toGHBDFA_language⟩
  · rintro ⟨Q, hfin, M, _, hdir, hlang⟩
    exact ⟨Q, hfin, M, hdir, hlang⟩

/-! ### Theorem 4: Equivalence of HBFA and HRFA (`L(HBFA) = L(HRFA)`) -/

/-- Even-block reversal automaton over `Q ⊕ (Q × Q × Q)` constructed from an arbitrary single-start
`NFA (Option α) Q`. On odd-indexed lines (forward states `Sum.inl p`), it simulates `A` directly;
on even-indexed lines (backward states `Sum.inr (c, q_entry, q_exit)`), it guesses the exit state
`q_exit` at the `#` boundary and runs `A` backwards from `q_exit` down to `q_entry`. -/
@[expose]
def revEvenGHBFA {α Q : Type*} (A : NFA (Option α) Q) (s : Q) (d : ScanDir) :
    GHBFA α (Q ⊕ (Q × Q × Q)) where
  forwardStates := { x | x.isLeft = true }
  trans q x := { p | match q, x, p with
    | Sum.inl p, some a, Sum.inl q => q ∈ A.step p (some a)
    | Sum.inl p, none, Sum.inr (c, q_entry, q_exit) =>
        c = q_exit ∧ q_entry ∈ A.step p none
    | Sum.inr (c, q_entry, q_exit), some a, Sum.inr (c', q_entry', q_exit') =>
        q_entry' = q_entry ∧ q_exit' = q_exit ∧ c ∈ A.step c' (some a)
    | Sum.inr (c, q_entry, q_exit), none, Sum.inl q_next =>
        c = q_entry ∧ q_next ∈ A.step q_exit none
    | _, _, _ => False }
  start := Sum.inl s
  accept := { x | match x with
    | Sum.inl p => p ∈ A.accept
    | Sum.inr (c, q_entry, q_exit) => c = q_entry ∧ q_exit ∈ A.accept }
  dir := d
  start_forward := rfl
  trans_sym_forward := by
    intro q p a hq ht
    cases q <;> cases p <;> simp_all
  trans_sym_backward := by
    intro q p a hq ht
    cases q <;> cases p <;> simp_all
  trans_border := by
    intro q p ht
    cases q <;> cases p <;> simp_all

private theorem revEven_eval_forward_word {α Q : Type*} (A : NFA (Option α) Q) (s : Q)
    (d : ScanDir) (w : List α) :
    ∀ (p : Q) (x : Q ⊕ (Q × Q × Q)),
      x ∈ (revEvenGHBFA A s d).toNFA.evalFrom {Sum.inl p} (w.map some) ↔
        ∃ q, x = Sum.inl q ∧ q ∈ A.evalFrom {p} (w.map some) := by
  induction w with
  | nil =>
    intro p x
    simp [NFA.evalFrom_nil]
  | cons a rest ih =>
    intro p x
    simp only [List.map_cons, NFA.evalFrom_cons, NFA.stepSet_singleton]
    rw [NFA.mem_evalFrom_iff_exists]
    constructor
    · rintro ⟨t, ht, hx⟩
      cases t with
      | inr _ => exact False.elim ht
      | inl p₁ =>
        obtain ⟨q, rfl, hq⟩ := (ih p₁ x).mp hx
        exact ⟨q, rfl, NFA.mem_evalFrom_iff_exists.mpr ⟨p₁, ht, hq⟩⟩
    · rintro ⟨q, rfl, hq⟩
      rcases NFA.mem_evalFrom_iff_exists.mp hq with ⟨p₁, hp₁, hq₁⟩
      exact ⟨Sum.inl p₁, hp₁, (ih p₁ (Sum.inl q)).mpr ⟨q, rfl, hq₁⟩⟩

private theorem revEven_eval_backward_word {α Q : Type*} (A : NFA (Option α) Q) (s : Q)
    (d : ScanDir) (w : List α) :
    ∀ (c q_entry q_exit : Q) (x : Q ⊕ (Q × Q × Q)),
      x ∈ (revEvenGHBFA A s d).toNFA.evalFrom {Sum.inr (c, q_entry, q_exit)} (w.reverse.map some) ↔
        ∃ c', x = Sum.inr (c', q_entry, q_exit) ∧ c ∈ A.evalFrom {c'} (w.map some) := by
  induction w with
  | nil =>
    intro c q_entry q_exit x
    simp [NFA.evalFrom_nil]
  | cons a rest ih =>
    intro c q_entry q_exit x
    rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, NFA.evalFrom_append,
      NFA.evalFrom_singleton, NFA.mem_stepSet]
    simp only [List.map_cons, NFA.evalFrom_cons, NFA.stepSet_singleton]
    constructor
    · rintro ⟨t, ht, hx⟩
      obtain ⟨c₁, rfl, hc₁⟩ := (ih c q_entry q_exit t).mp ht
      cases x with
      | inl _ => exact False.elim hx
      | inr x' =>
        rcases x' with ⟨c', qe', qx'⟩
        rcases hx with ⟨rfl, rfl, hstep⟩
        exact ⟨c', rfl, NFA.mem_evalFrom_iff_exists.mpr ⟨c₁, hstep, hc₁⟩⟩
    · rintro ⟨c', rfl, hc⟩
      rcases NFA.mem_evalFrom_iff_exists.mp hc with ⟨c₁, hstep, hc₁⟩
      exact ⟨Sum.inr (c₁, q_entry, q_exit), (ih c q_entry q_exit _).mpr ⟨c₁, rfl, hc₁⟩,
        ⟨rfl, rfl, hstep⟩⟩

private theorem revEven_accepts_blocks {α Q : Type*} (A : NFA (Option α) Q) (s : Q) (d : ScanDir)
    (ls : List (List α)) :
    (∀ p : Q,
      intercalateBorder (boustrophedonLinesAux false ls) ∈
        (revEvenGHBFA A s d).toNFA.acceptsFrom {Sum.inl p} ↔
      intercalateBorder ls ∈ A.acceptsFrom {p}) ∧
    (∀ q_entry : Q,
      (∃ q_exit : Q,
        intercalateBorder (boustrophedonLinesAux true ls) ∈
          (revEvenGHBFA A s d).toNFA.acceptsFrom {Sum.inr (q_exit, q_entry, q_exit)}) ↔
      intercalateBorder ls ∈ A.acceptsFrom {q_entry}) := by
  induction ls with
  | nil =>
    constructor
    · intro p
      simp [boustrophedonLinesAux_nil, intercalateBorder_nil, NFA.nil_mem_acceptsFrom,
        revEvenGHBFA]
    · intro q_entry
      simp [boustrophedonLinesAux_nil, intercalateBorder_nil, NFA.nil_mem_acceptsFrom,
        revEvenGHBFA]
  | cons w rest ih =>
    cases rest with
    | nil =>
      constructor
      · intro p
        simp only [boustrophedonLinesAux_false_cons, boustrophedonLinesAux_nil,
          intercalateBorder_singleton, NFA.mem_acceptsFrom]
        constructor
        · rintro ⟨x, hxacc, hxeval⟩
          obtain ⟨q, rfl, hq⟩ := (revEven_eval_forward_word A s d w p x).mp hxeval
          exact ⟨q, hxacc, hq⟩
        · rintro ⟨q, hqacc, hqeval⟩
          exact ⟨Sum.inl q, hqacc, (revEven_eval_forward_word A s d w p _).mpr ⟨q, rfl, hqeval⟩⟩
      · intro q_entry
        simp only [boustrophedonLinesAux_true_cons, boustrophedonLinesAux_nil,
          intercalateBorder_singleton, NFA.mem_acceptsFrom]
        constructor
        · rintro ⟨q_exit, x, hxacc, hxeval⟩
          obtain ⟨c', rfl, hc'⟩ := (revEven_eval_backward_word A s d w q_exit q_entry q_exit x).mp
            hxeval
          rcases hxacc with ⟨heq, hacc⟩
          rw [heq] at hc'
          exact ⟨q_exit, hacc, hc'⟩
        · rintro ⟨q_exit, hacc, heval⟩
          refine ⟨q_exit, Sum.inr (q_entry, q_entry, q_exit), ⟨rfl, hacc⟩, ?_⟩
          exact (revEven_eval_backward_word A s d w q_exit q_entry q_exit _).mpr
            ⟨q_entry, rfl, heval⟩
    | cons w₂ rest₂ =>
      constructor
      · intro p
        simp only [boustrophedonLinesAux_false_cons, boustrophedonLinesAux_true_cons,
          intercalateBorder_cons_cons, List.append_assoc,
          List.singleton_append, NFA.append_mem_acceptsFrom, NFA.cons_mem_acceptsFrom]
        rw [NFA.mem_acceptsFrom, NFA.mem_acceptsFrom]
        constructor
        · rintro ⟨x, hxacc, hxeval⟩
          rcases NFA.mem_evalFrom_iff_exists.mp hxeval with ⟨y, hy, hxy⟩
          rcases NFA.mem_stepSet.mp hy with ⟨z, hz, hzy⟩
          obtain ⟨q₁, rfl, hq₁⟩ := (revEven_eval_forward_word A s d w p z).mp hz
          cases y with
          | inl _ => exact False.elim hzy
          | inr y' =>
            rcases y' with ⟨c, q_entry, q_exit⟩
            rcases hzy with ⟨hc, hborder⟩
            rw [hc] at hxy
            have hsub : intercalateBorder (boustrophedonLinesAux true (w₂ :: rest₂)) ∈
                (revEvenGHBFA A s d).toNFA.acceptsFrom {Sum.inr (q_exit, q_entry, q_exit)} :=
              NFA.mem_acceptsFrom.mpr ⟨x, hxacc, hxy⟩
            have hmain := (ih.2 q_entry).mp ⟨q_exit, hsub⟩
            rcases NFA.mem_acceptsFrom.mp hmain with ⟨f, hfacc, hfeval⟩
            refine ⟨f, hfacc, NFA.mem_evalFrom_iff_exists.mpr ⟨q_entry, ?_, hfeval⟩⟩
            exact NFA.mem_stepSet.mpr ⟨q₁, hq₁, hborder⟩
        · rintro ⟨f, hfacc, hfeval⟩
          rcases NFA.mem_evalFrom_iff_exists.mp hfeval with ⟨q_entry, hq_entry, hfq⟩
          rcases NFA.mem_stepSet.mp hq_entry with ⟨q₁, hq₁, hborder⟩
          have hsub : intercalateBorder (w₂ :: rest₂) ∈ A.acceptsFrom {q_entry} :=
            NFA.mem_acceptsFrom.mpr ⟨f, hfacc, hfq⟩
          obtain ⟨q_exit, hrec⟩ := (ih.2 q_entry).mpr hsub
          rcases NFA.mem_acceptsFrom.mp hrec with ⟨x, hxacc, hxeval⟩
          refine ⟨x, hxacc, NFA.mem_evalFrom_iff_exists.mpr
            ⟨Sum.inr (q_exit, q_entry, q_exit), ?_, hxeval⟩⟩
          refine NFA.mem_stepSet.mpr ⟨Sum.inl q₁,
            (revEven_eval_forward_word A s d w p _).mpr ⟨q₁, rfl, hq₁⟩, ⟨rfl, hborder⟩⟩
      · intro q_entry
        simp only [boustrophedonLinesAux_true_cons, boustrophedonLinesAux_false_cons,
          intercalateBorder_cons_cons, List.append_assoc,
          List.singleton_append, NFA.append_mem_acceptsFrom, NFA.cons_mem_acceptsFrom]
        constructor
        · rintro ⟨q_exit, hmem⟩
          rcases NFA.mem_acceptsFrom.mp hmem with ⟨x, hxacc, hxeval⟩
          rcases NFA.mem_evalFrom_iff_exists.mp hxeval with ⟨y, hy, hxy⟩
          rcases NFA.mem_stepSet.mp hy with ⟨z, hz, hzy⟩
          obtain ⟨c', rfl, hc'⟩ :=
            (revEven_eval_backward_word A s d w q_exit q_entry q_exit z).mp hz
          cases y with
          | inr _ => exact False.elim hzy
          | inl q_next =>
            rcases hzy with ⟨heq, hborder⟩
            rw [heq] at hc'
            have hsub : intercalateBorder (boustrophedonLinesAux false (w₂ :: rest₂)) ∈
                (revEvenGHBFA A s d).toNFA.acceptsFrom {Sum.inl q_next} :=
              NFA.mem_acceptsFrom.mpr ⟨x, hxacc, hxy⟩
            have hmain := (ih.1 q_next).mp hsub
            rcases NFA.mem_acceptsFrom.mp hmain with ⟨f, hfacc, hfeval⟩
            refine NFA.mem_acceptsFrom.mpr ⟨f, hfacc,
              NFA.mem_evalFrom_iff_exists.mpr ⟨q_next, ?_, hfeval⟩⟩
            exact NFA.mem_stepSet.mpr ⟨q_exit, hc', hborder⟩
        · intro hmem
          rcases NFA.mem_acceptsFrom.mp hmem with ⟨f, hfacc, hfeval⟩
          rcases NFA.mem_evalFrom_iff_exists.mp hfeval with ⟨q_next, hq_next, hfq⟩
          rcases NFA.mem_stepSet.mp hq_next with ⟨q_exit, hq_exit, hborder⟩
          have hsub : intercalateBorder (w₂ :: rest₂) ∈ A.acceptsFrom {q_next} :=
            NFA.mem_acceptsFrom.mpr ⟨f, hfacc, hfq⟩
          have hrec := (ih.1 q_next).mpr hsub
          rcases NFA.mem_acceptsFrom.mp hrec with ⟨x, hxacc, hxeval⟩
          refine ⟨q_exit, NFA.mem_acceptsFrom.mpr ⟨x, hxacc,
            NFA.mem_evalFrom_iff_exists.mpr ⟨Sum.inl q_next, ?_, hxeval⟩⟩⟩
          refine NFA.mem_stepSet.mpr ⟨Sum.inr (q_entry, q_entry, q_exit),
            (revEven_eval_backward_word A s d w q_exit q_entry q_exit _).mpr
              ⟨q_entry, rfl, hq_exit⟩, ⟨rfl, hborder⟩⟩

/-- **Theorem 4** (`main.tex` lines 670–687): `L(HBFA) = L(HRFA)`, i.e.
`L_{d_{HBFA}}(GHBFA) = L_{d_{HRFA}}(GHRFA)`. -/
theorem theorem_4 (α : Type*) :
    ghbfaFamily α dHBFA = ghrfaFamily α dHRFA := by
  ext L
  constructor
  · rintro ⟨Q, hfin, M, hdir, rfl⟩
    let M' : GHRFA α (Q ⊕ (Q × Q × Q)) := (revEvenGHBFA M.toNFA M.start dHRFA).toGHRFA dHRFA
    refine ⟨Q ⊕ (Q × Q × Q), inferInstance, M', rfl, ?_⟩
    ext P
    rw [GHRFA.mem_language_iff_nfa, GHBFA.mem_language_iff_nfa, hdir]
    change scanReturning dHRFA P ∈ (revEvenGHBFA M.toNFA M.start dHRFA).toNFA.acceptsFrom
      {Sum.inl M.start} ↔ scanBoustrophedon dHBFA P ∈ M.toNFA.acceptsFrom {M.start}
    have hinv : P.lines dHRFA = boustrophedonLines (boustrophedonLines (P.lines dHBFA)) := by
      rw [boustrophedonLines_involutive, dHRFA_eq_dHBFA]
    rw [scanReturning_eq_intercalate, scanBoustrophedon_eq_intercalate, hinv]
    exact (revEven_accepts_blocks M.toNFA M.start dHRFA (boustrophedonLines (P.lines dHBFA))).1
      M.start
  · rintro ⟨Q, hfin, M, hdir, rfl⟩
    let M' : GHBFA α (Q ⊕ (Q × Q × Q)) := revEvenGHBFA M.toNFA M.start dHBFA
    refine ⟨Q ⊕ (Q × Q × Q), inferInstance, M', rfl, ?_⟩
    ext P
    rw [GHBFA.mem_language_iff_nfa, GHRFA.mem_language_iff_nfa, hdir]
    change scanBoustrophedon dHBFA P ∈ M'.toNFA.acceptsFrom {Sum.inl M.start} ↔
      scanReturning dHRFA P ∈ M.toNFA.acceptsFrom {M.start}
    rw [scanBoustrophedon_eq_intercalate, scanReturning_eq_intercalate, dHRFA_eq_dHBFA]
    exact (revEven_accepts_blocks M.toNFA M.start dHBFA (P.lines dHBFA)).1 M.start

/-! ### Lemma 1 & Corollary 2 base constructions (`r_0` and `R_3` closure of `GHRFA`) -/

/-- All-block reversal GHRFA (`main.tex` lines 763–769, Lemma 1): reverses every `#`-delimited
non-empty line using triples `(q_entry, curr, q_exit)` plus a single initial state `none`. -/
@[expose]
def revAllGHRFA {α Q : Type*} (M : GHRFA α Q) : GHRFA α (Option (Q × Q × Q)) where
  trans q x := { p | match q, x, p with
    | none, some a, some (q_entry, c, q_exit) =>
        q_entry = M.start ∧ q_exit ∈ M.trans c (some a)
    | some (q_entry, c, q_exit), some a, some (q_entry', c', q_exit') =>
        q_entry' = q_entry ∧ q_exit' = q_exit ∧ c ∈ M.trans c' (some a)
    | some (q_entry, c, q_exit), none, some (q_next, c', q_exit') =>
        c = q_entry ∧ c' = q_exit' ∧ q_next ∈ M.trans q_exit none
    | _, _, _ => False }
  start := none
  accept := { x | match x with
    | none => False
    | some (q_entry, c, q_exit) => c = q_entry ∧ q_exit ∈ M.accept }
  dir := M.dir

private theorem revAll_eval_word {α Q : Type*} (M : GHRFA α Q) (w : List α) :
    ∀ (c q_entry q_exit : Q) (x : Option (Q × Q × Q)),
      x ∈ (revAllGHRFA M).toNFA.evalFrom {some (q_entry, c, q_exit)} (w.reverse.map some) ↔
        ∃ c', x = some (q_entry, c', q_exit) ∧ c ∈ M.toNFA.evalFrom {c'} (w.map some) := by
  induction w with
  | nil =>
    intro c q_entry q_exit x
    simp [NFA.evalFrom_nil]
  | cons a rest ih =>
    intro c q_entry q_exit x
    rw [List.reverse_cons, List.map_append, List.map_cons, List.map_nil, NFA.evalFrom_append,
      NFA.evalFrom_singleton, NFA.mem_stepSet]
    simp only [List.map_cons, NFA.evalFrom_cons, NFA.stepSet_singleton]
    constructor
    · rintro ⟨t, ht, hx⟩
      obtain ⟨c₁, rfl, hc₁⟩ := (ih c q_entry q_exit t).mp ht
      cases x with
      | none => exact False.elim hx
      | some x' =>
        rcases x' with ⟨qe', c', qx'⟩
        rcases hx with ⟨rfl, rfl, hstep⟩
        exact ⟨c', rfl, NFA.mem_evalFrom_iff_exists.mpr ⟨c₁, hstep, hc₁⟩⟩
    · rintro ⟨c', rfl, hc⟩
      rcases NFA.mem_evalFrom_iff_exists.mp hc with ⟨c₁, hstep, hc₁⟩
      exact ⟨some (q_entry, c₁, q_exit), (ih c q_entry q_exit _).mpr ⟨c₁, rfl, hc₁⟩,
        ⟨rfl, rfl, hstep⟩⟩

private theorem revAll_accepts_blocks {α Q : Type*} (M : GHRFA α Q) (ls : List (List α)) :
    ∀ q_entry : Q,
      (∃ q_exit : Q,
        intercalateBorder (ls.map List.reverse) ∈
          (revAllGHRFA M).toNFA.acceptsFrom {some (q_entry, q_exit, q_exit)}) ↔
      intercalateBorder ls ∈ M.toNFA.acceptsFrom {q_entry} := by
  induction ls with
  | nil =>
    intro q_entry
    simp [intercalateBorder_nil, NFA.nil_mem_acceptsFrom, revAllGHRFA, GHRFA.toNFA]
  | cons w rest ih =>
    cases rest with
    | nil =>
      intro q_entry
      simp only [List.map_cons, List.map_nil, intercalateBorder_singleton, NFA.mem_acceptsFrom]
      constructor
      · rintro ⟨q_exit, x, hxacc, hxeval⟩
        obtain ⟨c', rfl, hc'⟩ := (revAll_eval_word M w q_exit q_entry q_exit x).mp hxeval
        rcases hxacc with ⟨heq, hacc⟩
        rw [heq] at hc'
        exact ⟨q_exit, hacc, hc'⟩
      · rintro ⟨q_exit, hacc, heval⟩
        refine ⟨q_exit, some (q_entry, q_entry, q_exit), ⟨rfl, hacc⟩, ?_⟩
        exact (revAll_eval_word M w q_exit q_entry q_exit _).mpr ⟨q_entry, rfl, heval⟩
    | cons w₂ rest₂ =>
      intro q_entry
      simp only [List.map_cons, intercalateBorder_cons_cons, List.append_assoc,
        List.singleton_append, NFA.append_mem_acceptsFrom, NFA.cons_mem_acceptsFrom]
      constructor
      · rintro ⟨q_exit, hmem⟩
        rcases NFA.mem_acceptsFrom.mp hmem with ⟨x, hxacc, hxeval⟩
        rcases NFA.mem_evalFrom_iff_exists.mp hxeval with ⟨y, hy, hxy⟩
        rcases NFA.mem_stepSet.mp hy with ⟨z, hz, hzy⟩
        obtain ⟨c', rfl, hc'⟩ := (revAll_eval_word M w q_exit q_entry q_exit z).mp hz
        cases y with
        | none => exact False.elim hzy
        | some y' =>
          rcases y' with ⟨q_next, c₂, q_exit₂⟩
          rcases hzy with ⟨heq₁, heq₂, hborder⟩
          rw [heq₁] at hc'
          rw [heq₂] at hxy
          have hsub : intercalateBorder ((w₂ :: rest₂).map List.reverse) ∈
              (revAllGHRFA M).toNFA.acceptsFrom {some (q_next, q_exit₂, q_exit₂)} :=
            NFA.mem_acceptsFrom.mpr ⟨x, hxacc, hxy⟩
          have hmain := (ih q_next).mp ⟨q_exit₂, hsub⟩
          rcases NFA.mem_acceptsFrom.mp hmain with ⟨f, hfacc, hfeval⟩
          refine NFA.mem_acceptsFrom.mpr ⟨f, hfacc,
            NFA.mem_evalFrom_iff_exists.mpr ⟨q_next, ?_, hfeval⟩⟩
          exact NFA.mem_stepSet.mpr ⟨q_exit, hc', hborder⟩
      · intro hmem
        rcases NFA.mem_acceptsFrom.mp hmem with ⟨f, hfacc, hfeval⟩
        rcases NFA.mem_evalFrom_iff_exists.mp hfeval with ⟨q_next, hq_next, hfq⟩
        rcases NFA.mem_stepSet.mp hq_next with ⟨q_exit, hq_exit, hborder⟩
        have hsub : intercalateBorder (w₂ :: rest₂) ∈ M.toNFA.acceptsFrom {q_next} :=
          NFA.mem_acceptsFrom.mpr ⟨f, hfacc, hfq⟩
        obtain ⟨q_exit₂, hrec⟩ := (ih q_next).mpr hsub
        rcases NFA.mem_acceptsFrom.mp hrec with ⟨x, hxacc, hxeval⟩
        refine ⟨q_exit, NFA.mem_acceptsFrom.mpr ⟨x, hxacc,
          NFA.mem_evalFrom_iff_exists.mpr ⟨some (q_next, q_exit₂, q_exit₂), ?_, hxeval⟩⟩⟩
        refine NFA.mem_stepSet.mpr ⟨some (q_entry, q_entry, q_exit),
          (revAll_eval_word M w q_exit q_entry q_exit _).mpr ⟨q_entry, rfl, hq_exit⟩,
          ⟨rfl, rfl, hborder⟩⟩

private theorem revAll_accepts_nonempty {α Q : Type*} (M : GHRFA α Q)
    (ls : List (List α)) (hne : ls ≠ []) (hw : ∀ w ∈ ls, w ≠ []) :
    intercalateBorder (ls.map List.reverse) ∈ (revAllGHRFA M).toNFA.accepts ↔
      intercalateBorder ls ∈ M.toNFA.accepts := by
  cases ls with
  | nil => exact absurd rfl hne
  | cons w rest =>
    have hw0 : w ≠ [] := hw w (by simp)
    have hrev : ∃ a u, w.reverse = a :: u := by
      cases hr : w.reverse with
      | nil =>
        have : w = [] := List.reverse_eq_nil_iff.mp hr
        exact absurd this hw0
      | cons a u => exact ⟨a, u, rfl⟩
    rcases hrev with ⟨a, u, hrev⟩
    have hsplit : ∃ tail, intercalateBorder ((w :: rest).map List.reverse) =
        some a :: tail := by
      cases rest with
      | nil => exact ⟨u.map some, by simp [intercalateBorder_singleton, hrev]⟩
      | cons w₂ rest₂ =>
        exact ⟨u.map some ++ [none] ++ intercalateBorder ((w₂ :: rest₂).map List.reverse),
          by simp [intercalateBorder_cons_cons, hrev]⟩
    rcases hsplit with ⟨tail, htail⟩
    rw [NFA.accepts_eq_acceptsFrom_start, NFA.accepts_eq_acceptsFrom_start]
    change intercalateBorder ((w :: rest).map List.reverse) ∈
        (revAllGHRFA M).toNFA.acceptsFrom {none} ↔
      intercalateBorder (w :: rest) ∈ M.toNFA.acceptsFrom {M.start}
    rw [← revAll_accepts_blocks M (w :: rest) M.start, htail]
    simp only [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton]
    simp only [NFA.mem_acceptsFrom]
    constructor
    · rintro ⟨x, hxacc, hxeval⟩
      rcases NFA.mem_evalFrom_iff_exists.mp hxeval with ⟨y, hy, hxy⟩
      cases y with
      | none => exact False.elim hy
      | some y' =>
        rcases y' with ⟨qe, c, qx⟩
        rcases hy with ⟨hqe, hstep⟩
        rw [hqe] at hxy
        refine ⟨qx, x, hxacc, NFA.mem_evalFrom_iff_exists.mpr ⟨some (M.start, c, qx), ?_, hxy⟩⟩
        exact ⟨rfl, rfl, hstep⟩
    · rintro ⟨qx, x, hxacc, hxeval⟩
      rcases NFA.mem_evalFrom_iff_exists.mp hxeval with ⟨y, hy, hxy⟩
      cases y with
      | none => exact False.elim hy
      | some y' =>
        rcases y' with ⟨qe, c, qx'⟩
        rcases hy with ⟨hqe, hqx, hstep⟩
        rw [hqe, hqx] at hxy
        exact ⟨x, hxacc, NFA.mem_evalFrom_iff_exists.mpr
          ⟨some (M.start, c, qx), ⟨rfl, hstep⟩, hxy⟩⟩

/-- Closure of `L_{d_{HRFA}}(GHRFA)` under horizontal reflection `r_0` (core of Lemma 1). -/
theorem ghrfaFamily_dHRFA_eq_opr0 (α : Type*) :
    ghrfaFamily α dHRFA = applyFamily opr0 (ghrfaFamily α dHRFA) := by
  have hsub : ∀ L ∈ ghrfaFamily α dHRFA, applyLang opr0 L ∈ ghrfaFamily α dHRFA := by
    rintro L ⟨Q, hfin, M, hdir, rfl⟩
    refine ⟨Option (Q × Q × Q), inferInstance, revAllGHRFA M, hdir, ?_⟩
    ext P
    rw [GHRFA.mem_language_iff_nfa, mem_applyLang_iff, GHRFA.mem_language_iff_nfa]
    have hinv : opr0⁻¹ = opr0 := by decide
    rw [hinv]
    change scanReturning M.dir P ∈ (revAllGHRFA M).toNFA.accepts ↔
      scanReturning M.dir (opr0 • P) ∈ M.toNFA.accepts
    rw [hdir, scanReturning_eq_intercalate, scanReturning_eq_intercalate]
    have hlines : (opr0 • P).lines dHRFA = (P.lines dHRFA).map List.reverse := by
      simpa [dHRFA_eq_dHBFA] using lines_dHBFA_smul_opr0 P
    have hdouble : P.lines dHRFA = ((opr0 • P).lines dHRFA).map List.reverse := by
      rw [hlines, List.map_map]
      simp
    rw [hdouble]
    exact revAll_accepts_nonempty M ((opr0 • P).lines dHRFA) (lines_ne_nil dHRFA _)
      (fun w hw ↦ lines_mem_ne_nil dHRFA _ hw)
  ext L
  constructor
  · intro hL
    have h1 := hsub L hL
    have hinv : opr0⁻¹ = opr0 := by decide
    rw [mem_applyFamily_iff, hinv]
    exact h1
  · intro hL
    rw [mem_applyFamily_iff] at hL
    have hinv : opr0⁻¹ = opr0 := by decide
    rw [hinv] at hL
    have h2 := hsub _ hL
    rwa [← applyLang_mul, show opr0 * opr0 = 1 by decide, applyLang_one] at h2

/-- Whole-word reversal GHRFA over `Option Q`: reverses every non-empty word accepted by `M`. -/
@[expose]
def revWordGHRFA {α Q : Type*} (M : GHRFA α Q) : GHRFA α (Option Q) where
  trans q x := { p | match q, x, p with
    | none, x, some q => ∃ f ∈ M.accept, f ∈ M.trans q x
    | some q, x, some p => q ∈ M.trans p x
    | _, _, _ => False }
  start := none
  accept := { some M.start }
  dir := M.dir

private theorem revWord_eval_some {α Q : Type*} (M : GHRFA α Q) (w : List (Option α)) :
    ∀ (q : Q) (x : Option Q),
      x ∈ (revWordGHRFA M).toNFA.evalFrom {some q} w ↔
        ∃ p, x = some p ∧ q ∈ M.toNFA.evalFrom {p} w.reverse := by
  induction w with
  | nil =>
    intro q x
    simp [NFA.evalFrom_nil]
  | cons a rest ih =>
    intro q x
    rw [NFA.evalFrom_cons, NFA.stepSet_singleton, NFA.mem_evalFrom_iff_exists]
    simp only [List.reverse_cons, NFA.evalFrom_append, NFA.evalFrom_singleton]
    constructor
    · rintro ⟨t, ht, hx⟩
      cases t with
      | none => exact False.elim ht
      | some q₁ =>
        obtain ⟨p, rfl, hp⟩ := (ih q₁ x).mp hx
        exact ⟨p, rfl, NFA.mem_stepSet.mpr ⟨q₁, hp, ht⟩⟩
    · rintro ⟨p, rfl, hp⟩
      rcases NFA.mem_stepSet.mp hp with ⟨q₁, hq₁, hstep⟩
      exact ⟨some q₁, hstep, (ih q₁ (some p)).mpr ⟨p, rfl, hq₁⟩⟩

private theorem revWord_accepts_nonempty {α Q : Type*} (M : GHRFA α Q) (w : List (Option α))
    (hw : w ≠ []) :
    w ∈ (revWordGHRFA M).toNFA.accepts ↔ w.reverse ∈ M.toNFA.accepts := by
  cases w with
  | nil => exact absurd rfl hw
  | cons a rest =>
    rw [NFA.accepts_eq_acceptsFrom_start, NFA.accepts_eq_acceptsFrom_start]
    change a :: rest ∈ (revWordGHRFA M).toNFA.acceptsFrom {none} ↔
      (a :: rest).reverse ∈ M.toNFA.acceptsFrom {M.start}
    rw [NFA.cons_mem_acceptsFrom, NFA.stepSet_singleton, List.reverse_cons,
      NFA.append_mem_acceptsFrom, NFA.mem_acceptsFrom, NFA.mem_acceptsFrom,
      NFA.evalFrom_singleton]
    constructor
    · rintro ⟨x, hxacc, hxeval⟩
      rcases NFA.mem_evalFrom_iff_exists.mp hxeval with ⟨y, hy, hxy⟩
      cases y with
      | none => exact False.elim hy
      | some q =>
        rcases hy with ⟨f, hfacc, hstep⟩
        obtain ⟨p, rfl, hp⟩ := (revWord_eval_some M rest q x).mp hxy
        simp only [revWordGHRFA, GHRFA.toNFA, Set.mem_singleton_iff, Option.some.injEq] at hxacc
        subst hxacc
        exact ⟨f, hfacc, NFA.mem_stepSet.mpr ⟨q, hp, hstep⟩⟩
    · rintro ⟨f, hfacc, hfeval⟩
      rcases NFA.mem_stepSet.mp hfeval with ⟨q, hq, hstep⟩
      refine ⟨some M.start, rfl, NFA.mem_evalFrom_iff_exists.mpr ⟨some q, ⟨f, hfacc, hstep⟩, ?_⟩⟩
      exact (revWord_eval_some M rest q (some M.start)).mpr ⟨M.start, rfl, hq⟩

/-- Closure of `L_{d_{HRFA}}(GHRFA)` under `180°` rotation `R_3`. -/
theorem ghrfaFamily_dHRFA_eq_opR3 (α : Type*) :
    ghrfaFamily α dHRFA = applyFamily opR3 (ghrfaFamily α dHRFA) := by
  have hsub : ∀ L ∈ ghrfaFamily α dHRFA, applyLang opR3 L ∈ ghrfaFamily α dHRFA := by
    rintro L ⟨Q, hfin, M, hdir, rfl⟩
    refine ⟨Option Q, inferInstance, revWordGHRFA M, hdir, ?_⟩
    ext P
    rw [GHRFA.mem_language_iff_nfa, mem_applyLang_iff, GHRFA.mem_language_iff_nfa]
    have hinv : opR3⁻¹ = opR3 := by decide
    rw [hinv]
    change scanReturning M.dir P ∈ (revWordGHRFA M).toNFA.accepts ↔
      scanReturning M.dir (opR3 • P) ∈ M.toNFA.accepts
    rw [hdir, scanReturning_dHRFA_smul_opR3]
    exact revWord_accepts_nonempty M (scanReturning dHRFA P) (scanReturning_ne_nil dHRFA P)
  ext L
  constructor
  · intro hL
    have h1 := hsub L hL
    have hinv : opR3⁻¹ = opR3 := by decide
    rw [mem_applyFamily_iff, hinv]
    exact h1
  · intro hL
    rw [mem_applyFamily_iff] at hL
    have hinv : opR3⁻¹ = opR3 := by decide
    rw [hinv] at hL
    have h2 := hsub _ hL
    rwa [← applyLang_mul, show opR3 * opR3 = 1 by decide, applyLang_one] at h2

end

end Papers.arxiv_2508_07779
