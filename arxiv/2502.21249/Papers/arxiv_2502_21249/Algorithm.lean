module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Bruno Machado Pacheco, Pedro Marcolin
   Antunes, Eduardo Camponogara, Laio Oriel Seman, Vinícius Ramos Rosa, Bruno Ferreira Vieira,
   Cesar Longhi, "A relax-fix-and-exclude algorithm for an MINLP problem with multilinear
   interpolations", arXiv:2502.21249 (v2), https://arxiv.org/abs/2502.21249, DOI:
   https://doi.org/10.1007/s10898-026-01603-y. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_21249.Defs
public import Papers.arxiv_2502_21249.FixExclude
public import Papers.arxiv_2502_21249.OilProduction
public import Papers.arxiv_2502_21249.Relaxation

import Mathlib.Data.Set.Card
import Mathlib.Tactic.Linarith

/-!
# Relax-Fix-and-Exclude Algorithm and Global Convergence (`arXiv:2502.21249v2`, Sections 3.4 & 4)

Formalizes the Relax-Fix-and-Exclude (RFE) algorithm, its universal solver-independent trace
invariants and finite termination bound, standalone Weierstrass execution under closed continuous
domains, the direct ceiling-set / strict-cut exclusion variant, and end-to-end global optimization
of the offshore oil production model under standard Lean axioms.

## Main declarations

- **State machine & invariants**: `RfeState`, `RfeState.init`, `RfeState.toOutcome`,
  `outcomeVal_toOutcome`, `IsRfeTerminal`, `IsValidRfeStep`, `IsRfeInvariant`,
  `isRfeInvariant_init`, `IsValidRfeStep.preserve_invariant`.
- **Finite convergence & standalone execution**: `maxRfeIters`,
  `IsRfeInvariant.cuts_length_le_maxRfeIters`, `rfeTrace_steps_le_maxRfeIters`,
  `not_exists_infinite_rfeTrace`, `rfeTerminal_infeasible_iff`, `rfeTerminal_optimal_isMinOn`,
  `rfeStep`, `rfeRunAux`, `rfeFinalState`, `rfeResult`, `isRfeInvariant_rfeFinalState`,
  `isRfeTerminal_rfeFinalState`, `rfeResult_terminates_and_optimal`, `rfeResult_trichotomy`,
  `exists_rfeTerminal_of_attainment`, `not_exists_validRfeStep_open_interval`,
  `rfeResult_fig1GapMINLP`.
- **Direct exclusion & oil production**: `IsDirectExcludeTerminal`,
  `mem_excludedMilpSet_iff_noGoodCutExpr_pos`, `IsDirectExcludeStep`,
  `IsDirectExcludeStep.preserve_invariant`, `directExcludeTrace_steps_le_maxRfeIters`,
  `directExcludeTerminal_optimal_isMinOn`, `solveOilProductionRfe`, `solveOilProductionRfe_spec`,
  `solveOilProductionRfe_sample`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2502.21249v2`):
- Section 3.4: Algorithm 1, Theorem 1, Figure 3, and the three termination outcomes
  (`infeasible`, `optimal`, `unbounded`), together with comparison to the strict combinatorial cut
  Eq. (24).
- Section 4: end-to-end RFE global maximization of the steady-state offshore oil production model
  (Eqs. (31a)–(31v)).

## Formalization Notes

In `arXiv:2502.21249v2`, Algorithm 1 Line 9 parameterizes Eq. (25) by
`(\lceil \overline{\bm{\xi}} \rceil, \overline{\bm{y}})` rather than the extended-`MILP` selector
`(\overline{\bm{\zeta}}, \overline{\bm{y}})`. Fixing and excluding
by `(\overline{\bm{\zeta}}, \overline{\bm{y}})` (`IsValidRfeStep`) restores strict non-repetition
at interior breakpoints, while direct exclusion on `excludedMilpSet` (`IsDirectExcludeStep`) uses
`(\lceil \overline{\bm{\xi}} \rceil, \overline{\bm{y}})` (`README.md#formalization-notes`,
`Papers.arxiv_2502_21249.CutParameterization`).
- `exists_rfeTerminal_of_attainment` proves Theorem 1 without `IsClosed P.X` under explicit global
  solver attainment hypotheses, whereas `not_exists_validRfeStep_open_interval` shows that
  standalone attainment (`rfeResult`) cannot omit `IsClosed P.X`.
-/

public section

namespace Papers.arxiv_2502_21249

open Optimization Optimization.MultilinearInterp

/-! ### 1. RFE state machine, universal step relation, and loop invariant -/

/-- Iteration state of the Relax-Fix-and-Exclude algorithm storing the optional best-known
`MINLP`-feasible incumbent `(ξ^\star, y^\star)` and the list of excluded `(ζ, y)` selectors. -/
@[ext]
structure RfeState (n : ℕ) (dims : Fin n → ℕ) (p : ℕ) where
  /-- Current best feasible `MINLP` candidate (`none` corresponds to incumbent cost `+\infty`). -/
  incumbent : Option ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))
  /-- Accumulated list of excluded binary `SOS2`-selector and binary-decision pairs `(ζ, y)`. -/
  cuts : List ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))

section StateAndStep

variable {n m p : ℕ} {dims : Fin n → ℕ}

/-- Initial RFE state with no incumbent (`none`, cost `⊤`) and empty cut list `[]`. -/
def RfeState.init : RfeState n dims p := ⟨none, []⟩
/-- Definitional equality for `RfeState.init`. -/
lemma RfeState.init_def : (RfeState.init : RfeState n dims p) = ⟨none, []⟩ := by rfl
@[simp, grind =] lemma RfeState.init_incumbent :
    (RfeState.init : RfeState n dims p).incumbent = none := by rfl
@[simp, grind =] lemma RfeState.init_cuts :
    (RfeState.init : RfeState n dims p).cuts = [] := by rfl

/-- Converts an `RfeState` into the final `RfeOutcome` (`none ↦ .infeasible`,
`some q ↦ .optimal q.1 q.2`). -/
def RfeState.toOutcome (st : RfeState n dims p) : RfeOutcome n dims p :=
  match st.incumbent with | none => .infeasible | some q => .optimal q.1 q.2
/-- Definitional equality for `RfeState.toOutcome`. -/
lemma RfeState.toOutcome_def (st : RfeState n dims p) :
    st.toOutcome = match st.incumbent with | none => .infeasible | some q => .optimal q.1 q.2 :=
  by rfl
@[simp, grind =] lemma RfeState.toOutcome_mk_none
    (cuts : List ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))) :
    (RfeState.mk none cuts).toOutcome = .infeasible := by rfl
@[simp, grind =] lemma RfeState.toOutcome_mk_some
    (q : (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))
    (cuts : List ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))) :
    (RfeState.mk (some q) cuts).toOutcome = .optimal q.1 q.2 := by rfl
@[simp, grind =] lemma RfeState.toOutcome_init :
    (RfeState.init : RfeState n dims p).toOutcome = .infeasible := by rfl

/-- `st.toOutcome = .infeasible` if and only if `st.incumbent = none`. -/
@[simp, grind =] theorem RfeState.toOutcome_eq_infeasible_iff {st : RfeState n dims p} :
    st.toOutcome = .infeasible ↔ st.incumbent = none := by
  cases st with | mk inc _ => cases inc <;> simp

/-- `st.toOutcome = .optimal ξ y` if and only if `st.incumbent = some (ξ, y)`. -/
@[simp, grind =] theorem RfeState.toOutcome_eq_optimal_iff {st : RfeState n dims p}
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y : Fin p → ℝ} :
    st.toOutcome = .optimal ξ y ↔ st.incumbent = some (ξ, y) := by
  cases st with | mk inc _ => cases inc with | none => simp | some q => rcases q with ⟨_, _⟩; simp

/-- `st.toOutcome` is never `.unbounded`. -/
theorem RfeState.toOutcome_ne_unbounded (st : RfeState n dims p) : st.toOutcome ≠ .unbounded := by
  cases st with | mk inc _ => cases inc <;> simp

/-- Extended-real objective agreement between `P.outcomeVal st.toOutcome` and
`P.incumbentVal st.incumbent`. -/
@[simp, grind =] theorem outcomeVal_toOutcome (P : MultilinearMINLP n dims m p)
    (st : RfeState n dims p) : P.outcomeVal st.toOutcome = P.incumbentVal st.incumbent := by
  cases st with | mk inc _ => cases inc <;> simp

/-- Stopping predicate for the RFE loop asserting that the current incumbent objective value is at
most the infimal value of the cut-restricted extended `MILP` relaxation. -/
def IsRfeTerminal (P : MultilinearMINLP n dims m p) (st : RfeState n dims p) : Prop :=
  P.incumbentVal st.incumbent ≤
    erealInf (P.excludedExtMilpSet st.cuts) (fun q ↦ P.interpObj q.2.1 q.2.2.2)

/-- Definitional equality for `IsRfeTerminal`. -/
lemma isRfeTerminal_def (P : MultilinearMINLP n dims m p) (st : RfeState n dims p) :
    IsRfeTerminal P st = (P.incumbentVal st.incumbent ≤
      erealInf (P.excludedExtMilpSet st.cuts) (fun q ↦ P.interpObj q.2.1 q.2.2.2)) := by rfl

@[simp, grind =] lemma isRfeTerminal_iff {P : MultilinearMINLP n dims m p}
    {st : RfeState n dims p} : IsRfeTerminal P st ↔ P.incumbentVal st.incumbent ≤
      erealInf (P.excludedExtMilpSet st.cuts) (fun q ↦ P.interpObj q.2.1 q.2.2.2) := by rfl

/-- Universal solver-independent RFE step relation: selects any global minimizer
`(ξ_bar, lam_bar, ζ_bar, y_bar)` of `excludedExtMilpSet st.cuts` with objective strictly below
`P.incumbentVal st.incumbent`, solves `P.fixedMinlpSet ζ_bar y_bar` to global optimality to update
the incumbent when strictly improving, and prepends `(ζ_bar, y_bar)` to `st.cuts`. -/
def IsValidRfeStep (P : MultilinearMINLP n dims m p) (st st' : RfeState n dims p) : Prop :=
  ∃ ξ_bar lam_bar ζ_bar y_bar,
    (ξ_bar, lam_bar, ζ_bar, y_bar) ∈ P.excludedExtMilpSet st.cuts ∧
    IsMinOn (fun q ↦ P.interpObj q.2.1 q.2.2.2) (P.excludedExtMilpSet st.cuts)
      (ξ_bar, lam_bar, ζ_bar, y_bar) ∧
    (P.interpObj lam_bar y_bar : EReal) < P.incumbentVal st.incumbent ∧
    st'.cuts = (ζ_bar, y_bar) :: st.cuts ∧
    ((P.fixedMinlpSet ζ_bar y_bar = ∅ ∧ st'.incumbent = st.incumbent) ∨
      ∃ ξ_tilde y_tilde, (ξ_tilde, y_tilde) ∈ P.fixedMinlpSet ζ_bar y_bar ∧
        IsMinOn (fun q ↦ P.interpObj (prodWeights q.1) q.2) (P.fixedMinlpSet ζ_bar y_bar)
          (ξ_tilde, y_tilde) ∧
        st'.incumbent = if (P.interpObj (prodWeights ξ_tilde) y_tilde : EReal) <
            P.incumbentVal st.incumbent then some (ξ_tilde, y_tilde) else st.incumbent)

/-- Definitional equality for `IsValidRfeStep`. -/
lemma isValidRfeStep_def (P : MultilinearMINLP n dims m p) (st st' : RfeState n dims p) :
    IsValidRfeStep P st st' = ∃ ξ_bar lam_bar ζ_bar y_bar,
      (ξ_bar, lam_bar, ζ_bar, y_bar) ∈ P.excludedExtMilpSet st.cuts ∧
      IsMinOn (fun q ↦ P.interpObj q.2.1 q.2.2.2) (P.excludedExtMilpSet st.cuts)
        (ξ_bar, lam_bar, ζ_bar, y_bar) ∧
      (P.interpObj lam_bar y_bar : EReal) < P.incumbentVal st.incumbent ∧
      st'.cuts = (ζ_bar, y_bar) :: st.cuts ∧
      ((P.fixedMinlpSet ζ_bar y_bar = ∅ ∧ st'.incumbent = st.incumbent) ∨
        ∃ ξ_tilde y_tilde, (ξ_tilde, y_tilde) ∈ P.fixedMinlpSet ζ_bar y_bar ∧
          IsMinOn (fun q ↦ P.interpObj (prodWeights q.1) q.2) (P.fixedMinlpSet ζ_bar y_bar)
            (ξ_tilde, y_tilde) ∧ st'.incumbent =
            if (P.interpObj (prodWeights ξ_tilde) y_tilde : EReal) < P.incumbentVal st.incumbent
            then some (ξ_tilde, y_tilde) else st.incumbent) := by rfl

@[simp, grind =] lemma isValidRfeStep_iff {P : MultilinearMINLP n dims m p}
    {st st' : RfeState n dims p} : IsValidRfeStep P st st' ↔ ∃ ξ_bar lam_bar ζ_bar y_bar,
      (ξ_bar, lam_bar, ζ_bar, y_bar) ∈ P.excludedExtMilpSet st.cuts ∧
      IsMinOn (fun q ↦ P.interpObj q.2.1 q.2.2.2) (P.excludedExtMilpSet st.cuts)
        (ξ_bar, lam_bar, ζ_bar, y_bar) ∧
      (P.interpObj lam_bar y_bar : EReal) < P.incumbentVal st.incumbent ∧
      st'.cuts = (ζ_bar, y_bar) :: st.cuts ∧
      ((P.fixedMinlpSet ζ_bar y_bar = ∅ ∧ st'.incumbent = st.incumbent) ∨
        ∃ ξ_tilde y_tilde, (ξ_tilde, y_tilde) ∈ P.fixedMinlpSet ζ_bar y_bar ∧
          IsMinOn (fun q ↦ P.interpObj (prodWeights q.1) q.2) (P.fixedMinlpSet ζ_bar y_bar)
            (ξ_tilde, y_tilde) ∧ st'.incumbent =
            if (P.interpObj (prodWeights ξ_tilde) y_tilde : EReal) < P.incumbentVal st.incumbent
            then some (ξ_tilde, y_tilde) else st.incumbent) := by rfl

/-- Any state admitting a valid RFE step is non-terminal. -/
theorem IsValidRfeStep.not_isRfeTerminal {P : MultilinearMINLP n dims m p}
    {st st' : RfeState n dims p} (hstep : IsValidRfeStep P st st') : ¬ IsRfeTerminal P st := by
  rcases hstep with ⟨ξ_bar, lam_bar, ζ_bar, y_bar, hmem, _, hlt, _, _⟩
  exact not_le.mpr (lt_of_le_of_lt (erealInf_le hmem) (by simpa [isRfeTerminal_iff] using hlt))

/-- Loop invariant for an RFE state `st`: every recorded cut is a valid `(IsSOS2Selector,
IsBinaryVec)` pair, `st.cuts` has no duplicates, and `st.incumbent` either certifies emptiness of
all recorded fixed subproblems or stores a `MINLP`-feasible solution dominating them. -/
def IsRfeInvariant (P : MultilinearMINLP n dims m p) (st : RfeState n dims p) : Prop :=
  (∀ c ∈ st.cuts, IsSOS2Selector c.1 ∧ IsBinaryVec c.2) ∧ st.cuts.Nodup ∧
    match st.incumbent with
    | none => ∀ c ∈ st.cuts, P.fixedMinlpSet c.1 c.2 = ∅
    | some q_star => q_star ∈ P.minlpFeasibleSet ∧
        ∀ c ∈ st.cuts, ∀ q ∈ P.fixedMinlpSet c.1 c.2,
          P.interpObj (prodWeights q_star.1) q_star.2 ≤ P.interpObj (prodWeights q.1) q.2

/-- Definitional equality for `IsRfeInvariant`. -/
lemma isRfeInvariant_def (P : MultilinearMINLP n dims m p) (st : RfeState n dims p) :
    IsRfeInvariant P st = ((∀ c ∈ st.cuts, IsSOS2Selector c.1 ∧ IsBinaryVec c.2) ∧ st.cuts.Nodup ∧
      match st.incumbent with
      | none => ∀ c ∈ st.cuts, P.fixedMinlpSet c.1 c.2 = ∅
      | some q_star => q_star ∈ P.minlpFeasibleSet ∧
          ∀ c ∈ st.cuts, ∀ q ∈ P.fixedMinlpSet c.1 c.2,
            P.interpObj (prodWeights q_star.1) q_star.2 ≤ P.interpObj (prodWeights q.1) q.2) :=
  by rfl

@[simp, grind =] lemma isRfeInvariant_iff {P : MultilinearMINLP n dims m p}
    {st : RfeState n dims p} : IsRfeInvariant P st ↔
      (∀ c ∈ st.cuts, IsSOS2Selector c.1 ∧ IsBinaryVec c.2) ∧ st.cuts.Nodup ∧
        match st.incumbent with
        | none => ∀ c ∈ st.cuts, P.fixedMinlpSet c.1 c.2 = ∅
        | some q_star => q_star ∈ P.minlpFeasibleSet ∧
            ∀ c ∈ st.cuts, ∀ q ∈ P.fixedMinlpSet c.1 c.2,
              P.interpObj (prodWeights q_star.1) q_star.2 ≤ P.interpObj (prodWeights q.1) q.2 :=
  by rfl

/-- The initial state `RfeState.init` satisfies `IsRfeInvariant`. -/
theorem isRfeInvariant_init (P : MultilinearMINLP n dims m p) :
    IsRfeInvariant P RfeState.init := by
  rw [isRfeInvariant_iff (P := P)]
  simp

private lemma incumbent_invariant_update {P : MultilinearMINLP n dims m p}
    {st st' : RfeState n dims p} {ζ₀ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y₀ : Fin p → ℝ}
    (hcuts : st'.cuts = (ζ₀, y₀) :: st.cuts)
    (hinc_old : match st.incumbent with
      | none => ∀ c ∈ st.cuts, P.fixedMinlpSet c.1 c.2 = ∅
      | some q_star => q_star ∈ P.minlpFeasibleSet ∧
          ∀ c ∈ st.cuts, ∀ q ∈ P.fixedMinlpSet c.1 c.2,
            P.interpObj (prodWeights q_star.1) q_star.2 ≤ P.interpObj (prodWeights q.1) q.2)
    (hfix : (P.fixedMinlpSet ζ₀ y₀ = ∅ ∧ st'.incumbent = st.incumbent) ∨
      ∃ ξ_tilde y_tilde, (ξ_tilde, y_tilde) ∈ P.fixedMinlpSet ζ₀ y₀ ∧
        IsMinOn (fun q ↦ P.interpObj (prodWeights q.1) q.2) (P.fixedMinlpSet ζ₀ y₀)
          (ξ_tilde, y_tilde) ∧
        st'.incumbent = if (P.interpObj (prodWeights ξ_tilde) y_tilde : EReal) <
            P.incumbentVal st.incumbent then some (ξ_tilde, y_tilde) else st.incumbent) :
    match st'.incumbent with
    | none => ∀ c ∈ st'.cuts, P.fixedMinlpSet c.1 c.2 = ∅
    | some q_star => q_star ∈ P.minlpFeasibleSet ∧
        ∀ c ∈ st'.cuts, ∀ q ∈ P.fixedMinlpSet c.1 c.2,
          P.interpObj (prodWeights q_star.1) q_star.2 ≤ P.interpObj (prodWeights q.1) q.2 := by
  rcases hfix with ⟨hempty, hinc_eq⟩ | ⟨ξ_tilde, y_tilde, hmem_tilde, hmin_tilde, hinc_eq⟩
  · rw [hinc_eq, hcuts]
    cases hinc : st.incumbent with
    | none =>
      rw [hinc] at hinc_old; intro c hc
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hempty
      · exact hinc_old c hc
    | some q_star =>
      rw [hinc] at hinc_old
      refine ⟨hinc_old.1, fun c hc q hq ↦ ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · rw [hempty] at hq; exact False.elim hq
      · exact hinc_old.2 c hc q hq
  · have hfeas_tilde : (ξ_tilde, y_tilde) ∈ P.minlpFeasibleSet :=
      P.fixedMinlpSet_subset ζ₀ y₀ hmem_tilde
    rw [hinc_eq, hcuts]
    split_ifs with hlt
    · refine ⟨hfeas_tilde, fun c hc q hq ↦ ?_⟩
      rcases List.mem_cons.mp hc with rfl | hc
      · exact hmin_tilde hq
      · cases hinc : st.incumbent with
        | none =>
          rw [hinc] at hinc_old; rw [hinc_old c hc] at hq; exact False.elim hq
        | some q_star =>
          rw [hinc, P.incumbentVal_some, EReal.coe_lt_coe_iff] at hlt
          rw [hinc] at hinc_old
          exact le_trans (le_of_lt hlt) (hinc_old.2 c hc q hq)
    · cases hinc : st.incumbent with
      | none =>
        rw [hinc, P.incumbentVal_none] at hlt
        exact False.elim (hlt (EReal.coe_lt_top _))
      | some q_star =>
        rw [hinc, P.incumbentVal_some, not_lt, EReal.coe_le_coe_iff] at hlt
        rw [hinc] at hinc_old
        refine ⟨hinc_old.1, fun c hc q hq ↦ ?_⟩
        rcases List.mem_cons.mp hc with rfl | hc
        · exact le_trans hlt (hmin_tilde hq)
        · exact hinc_old.2 c hc q hq

/-- Every valid RFE step preserves `IsRfeInvariant` and strictly increases `cuts.length` by `1`
because the added `(ζ_bar, y_bar)` cut cannot already appear in `st.cuts`. -/
theorem IsValidRfeStep.preserve_invariant {P : MultilinearMINLP n dims m p}
    {st st' : RfeState n dims p} (hinv : IsRfeInvariant P st) (hstep : IsValidRfeStep P st st') :
    IsRfeInvariant P st' ∧ st'.cuts.length = st.cuts.length + 1 := by
  rcases isRfeInvariant_iff.mp hinv with ⟨hcuts_sel, hnodup, hinc_inv⟩
  rcases hstep with ⟨ξ_bar, lam_bar, ζ_bar, y_bar, hmem_ext, _, _, hcuts_eq, hfix⟩
  rcases P.mem_excludedExtMilpSet_iff.mp hmem_ext with ⟨hext_mem, hcut_ge⟩
  have hext : P.ExtMilpFeasible ξ_bar lam_bar ζ_bar y_bar :=
    P.mem_extMilpFeasibleSet_iff.mp hext_mem
  have hζ_bar : IsSOS2Selector ζ_bar := (P.extMilpFeasible_iff.mp hext).2.1
  have hy_bar : IsBinaryVec y_bar := (P.extMilpFeasible_iff.mp hext).2.2.2.2.2.2.1
  have hnot_mem : (ζ_bar, y_bar) ∉ st.cuts := fun hmem_in ↦
    ne_of_one_le_noGoodCutExpr (fun j ↦ hζ_bar.isBinaryVec j) hy_bar
      (hcut_ge (ζ_bar, y_bar) hmem_in) rfl
  refine ⟨isRfeInvariant_iff.mpr ⟨fun c hc ↦ ?_, ?_,
    incumbent_invariant_update hcuts_eq hinc_inv hfix⟩, by simp [hcuts_eq]⟩
  · rw [hcuts_eq] at hc
    rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨hζ_bar, hy_bar⟩
    · exact hcuts_sel c hc
  · rw [hcuts_eq, List.nodup_cons]; exact ⟨hnot_mem, hnodup⟩

end StateAndStep

/-! ### 2. Finite termination, terminal optimality, and standalone execution -/

/-- Explicit finite upper bound on the number of RFE iterations given by the cardinality of all
`(IsSOS2Selector, IsBinaryVec)` pairs over `dims` and `p`. -/
noncomputable def maxRfeIters {n : ℕ} (dims : Fin n → ℕ) (p : ℕ) : ℕ :=
  Set.ncard {c : (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ) |
    IsSOS2Selector c.1 ∧ IsBinaryVec c.2}

/-- Definitional equality for `maxRfeIters`. -/
lemma maxRfeIters_def {n : ℕ} (dims : Fin n → ℕ) (p : ℕ) :
    maxRfeIters dims p = Set.ncard {c : (∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ) |
      IsSOS2Selector c.1 ∧ IsBinaryVec c.2} := by rfl

section ConvergenceAndRunner

variable {n m p : ℕ} {dims : Fin n → ℕ}

/-- In any state satisfying `IsRfeInvariant`, the number of accumulated cuts is at most
`maxRfeIters dims p`. -/
theorem IsRfeInvariant.cuts_length_le_maxRfeIters {P : MultilinearMINLP n dims m p}
    {st : RfeState n dims p} (hinv : IsRfeInvariant P st) :
    st.cuts.length ≤ maxRfeIters dims p := by
  classical
  rcases isRfeInvariant_iff.mp hinv with ⟨hcuts_sel, hnodup, _⟩
  let F : Finset ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ)) := st.cuts.toFinset
  have hcard : F.card = st.cuts.length := List.toFinset_card_of_nodup hnodup
  have hsub : (F : Set ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))) ⊆
      {c | IsSOS2Selector c.1 ∧ IsBinaryVec c.2} :=
    fun c hc ↦ hcuts_sel c (List.mem_toFinset.mp (Finset.mem_coe.mp hc))
  calc
    st.cuts.length = F.card := hcard.symm
    _ = (F : Set ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))).ncard :=
        (Set.ncard_coe_finset F).symm
    _ ≤ maxRfeIters dims p := by
        rw [maxRfeIters_def]
        exact Set.ncard_le_ncard hsub (finite_sos2Selector_prod_binary dims p)

private lemma trace_steps_le_maxRfeIters_of_preserve {P : MultilinearMINLP n dims m p}
    {Step : RfeState n dims p → RfeState n dims p → Prop}
    (hpres : ∀ {s s'}, IsRfeInvariant P s → Step s s' →
      IsRfeInvariant P s' ∧ s'.cuts.length = s.cuts.length + 1)
    {trace : ℕ → RfeState n dims p} {K : ℕ} (h0 : IsRfeInvariant P (trace 0))
    (hsteps : ∀ k < K, Step (trace k) (trace (k + 1))) : K ≤ maxRfeIters dims p := by
  have hchain : ∀ k ≤ K, IsRfeInvariant P (trace k) ∧
      (trace k).cuts.length = (trace 0).cuts.length + k := fun k hk ↦ by
    induction k with
    | zero => exact ⟨h0, by simp⟩
    | succ k ih =>
      rcases ih (Nat.le_of_succ_le hk) with ⟨hinv_k, hlen_k⟩
      rcases hpres hinv_k (hsteps k (Nat.lt_of_succ_le hk)) with ⟨hinv_s, hlen_s⟩
      exact ⟨hinv_s, by omega⟩
  rcases hchain K le_rfl with ⟨hinv_K, hlen_K⟩
  have hle := hinv_K.cuts_length_le_maxRfeIters
  omega

/-- **Universal solver-independent finite termination bound**: any chain of `K` valid RFE steps
starting from an `IsRfeInvariant` state satisfies `K ≤ maxRfeIters dims p`. -/
theorem rfeTrace_steps_le_maxRfeIters {P : MultilinearMINLP n dims m p}
    {trace : ℕ → RfeState n dims p} {K : ℕ} (h0 : IsRfeInvariant P (trace 0))
    (hsteps : ∀ k < K, IsValidRfeStep P (trace k) (trace (k + 1))) : K ≤ maxRfeIters dims p :=
  trace_steps_le_maxRfeIters_of_preserve (fun hinv hs ↦ hs.preserve_invariant hinv) h0 hsteps

/-- No infinite sequence of valid RFE steps can exist from `RfeState.init`. -/
theorem not_exists_infinite_rfeTrace (P : MultilinearMINLP n dims m p) :
    ¬ ∃ trace : ℕ → RfeState n dims p,
      trace 0 = RfeState.init ∧ ∀ t, IsValidRfeStep P (trace t) (trace (t + 1)) := by
  rintro ⟨trace, h0, hsteps⟩
  have hbound : maxRfeIters dims p + 1 ≤ maxRfeIters dims p :=
    rfeTrace_steps_le_maxRfeIters (h0 ▸ isRfeInvariant_init P) (fun k _ ↦ hsteps k)
  omega

private lemma outcome_spec_of_incumbentVal_le {P : MultilinearMINLP n dims m p}
    {st : RfeState n dims p} (hinv : IsRfeInvariant P st)
    (hdom : ∀ {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y : Fin p → ℝ},
      (ξ, y) ∈ P.minlpFeasibleSet →
      P.incumbentVal st.incumbent ≤ (P.interpObj (prodWeights ξ) y : EReal)) :
    (st.toOutcome = .infeasible ↔ P.minlpFeasibleSet = ∅) ∧
      (∀ ξ y, st.toOutcome = .optimal ξ y → P.MinlpFeasible ξ y ∧
        IsMinOn (fun q ↦ P.interpObj (prodWeights q.1) q.2) P.minlpFeasibleSet (ξ, y) ∧
        (P.interpObj (prodWeights ξ) y : EReal) = P.erealMinlpOpt) := by
  refine ⟨?_, fun ξ y hopt ↦ ?_⟩
  · rw [RfeState.toOutcome_eq_infeasible_iff]
    refine ⟨fun hnone ↦ Set.eq_empty_iff_forall_notMem.mpr fun ⟨ξ, y⟩ hfeas ↦ ?_, fun hempty ↦ ?_⟩
    · have hle := hdom hfeas
      rw [hnone, P.incumbentVal_none, top_le_iff] at hle
      exact EReal.coe_ne_top _ hle
    · cases hinc : st.incumbent with
      | none => rfl
      | some q_star =>
        have hinc_inv := (isRfeInvariant_iff.mp hinv).2.2
        rw [hinc, hempty] at hinc_inv; exact False.elim hinc_inv.1
  · have hinc : st.incumbent = some (ξ, y) := RfeState.toOutcome_eq_optimal_iff.mp hopt
    have hinc_inv := (isRfeInvariant_iff.mp hinv).2.2
    rw [hinc] at hinc_inv
    have hfeas_mem : (ξ, y) ∈ P.minlpFeasibleSet := hinc_inv.1
    have hmin : IsMinOn (fun q ↦ P.interpObj (prodWeights q.1) q.2)
        P.minlpFeasibleSet (ξ, y) := by
      rintro ⟨ξ', y'⟩ hmem'
      have hle := hdom hmem'
      rwa [hinc, P.incumbentVal_some, EReal.coe_le_coe_iff] at hle
    exact ⟨P.mem_minlpFeasibleSet_iff.mp hfeas_mem, hmin,
      (P.erealMinlpOpt_def ▸ erealInf_eq_coe_of_isMinOn hfeas_mem hmin).symm⟩

/-- At any terminal RFE state satisfying `IsRfeInvariant`, `P.incumbentVal st.incumbent` is a
global lower bound on the `MINLP` objective across `P.minlpFeasibleSet`. -/
theorem rfeTerminal_incumbentVal_le_of_mem {P : MultilinearMINLP n dims m p}
    {st : RfeState n dims p} (hinv : IsRfeInvariant P st) (hterm : IsRfeTerminal P st)
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y : Fin p → ℝ}
    (hfeas : (ξ, y) ∈ P.minlpFeasibleSet) :
    P.incumbentVal st.incumbent ≤ (P.interpObj (prodWeights ξ) y : EReal) := by
  rcases isRfeInvariant_iff.mp hinv with ⟨hcuts_sel, _, hinc_inv⟩
  by_cases hex : ∃ c ∈ st.cuts, (ξ, y) ∈ P.fixedMinlpSet c.1 c.2
  · rcases hex with ⟨c, hc, hmem_fix⟩
    cases hinc : st.incumbent with
    | none =>
      rw [hinc] at hinc_inv; rw [hinc_inv c hc] at hmem_fix; exact False.elim hmem_fix
    | some q_star =>
      rw [hinc] at hinc_inv; rw [P.incumbentVal_some]
      exact EReal.coe_le_coe_iff.mpr (hinc_inv.2 c hc (ξ, y) hmem_fix)
  · push Not at hex
    have hext_mem : (ξ, prodWeights ξ, (fun j ↦ ceilVec (ξ j)), y) ∈
        P.excludedExtMilpSet st.cuts :=
      P.mem_excludedExtMilpSet_of_not_mem_fixedMinlpSet hfeas fun c hc ↦
        ⟨fun j ↦ (hcuts_sel c hc).1.isBinaryVec j, (hcuts_sel c hc).2, hex c hc⟩
    exact le_trans (isRfeTerminal_iff.mp hterm) (erealInf_le hext_mem)

/-- **Universal terminal infeasibility certificate**: at any terminal `IsRfeInvariant` state,
`st.toOutcome = .infeasible` iff `P.minlpFeasibleSet = ∅` (and `P.erealMinlpOpt = ⊤`). -/
theorem rfeTerminal_infeasible_iff {P : MultilinearMINLP n dims m p} {st : RfeState n dims p}
    (hinv : IsRfeInvariant P st) (hterm : IsRfeTerminal P st) :
    (st.toOutcome = .infeasible ↔ P.minlpFeasibleSet = ∅) ∧
      (st.toOutcome = .infeasible ↔ P.erealMinlpOpt = ⊤) := by
  have hempty_iff :=
    (outcome_spec_of_incumbentVal_le hinv (rfeTerminal_incumbentVal_le_of_mem hinv hterm)).1
  exact ⟨hempty_iff, hempty_iff.trans (P.erealMinlpOpt_def ▸ erealInf_eq_top_iff).symm⟩

/-- **Universal terminal boundedness**: at any state `st`, `st.toOutcome ≠ .unbounded` and
`P.erealMinlpOpt ≠ ⊥`. -/
theorem rfeTerminal_ne_unbounded (P : MultilinearMINLP n dims m p) (st : RfeState n dims p) :
    st.toOutcome ≠ .unbounded ∧ P.erealMinlpOpt ≠ ⊥ :=
  ⟨st.toOutcome_ne_unbounded, P.erealMinlpOpt_ne_bot⟩

/-- **Universal terminal optimality certificate**: whenever `IsRfeInvariant P st`,
`IsRfeTerminal P st`, and `st.toOutcome = .optimal ξ y`, `(ξ, y)` is `MINLP`-feasible and globally
minimizes `P.interpObj (prodWeights ·) ·` over `P.minlpFeasibleSet` with objective equal to
`P.erealMinlpOpt`. -/
theorem rfeTerminal_optimal_isMinOn {P : MultilinearMINLP n dims m p} {st : RfeState n dims p}
    (hinv : IsRfeInvariant P st) (hterm : IsRfeTerminal P st)
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y : Fin p → ℝ}
    (hopt : st.toOutcome = .optimal ξ y) :
    P.MinlpFeasible ξ y ∧
      IsMinOn (fun q ↦ P.interpObj (prodWeights q.1) q.2) P.minlpFeasibleSet (ξ, y) ∧
      (P.interpObj (prodWeights ξ) y : EReal) = P.erealMinlpOpt :=
  (outcome_spec_of_incumbentVal_le hinv
    (rfeTerminal_incumbentVal_le_of_mem hinv hterm)).2 ξ y hopt

/-- Under `IsClosed P.X`, every non-terminal RFE state `st` admits a concrete next state `st'`
satisfying `IsValidRfeStep P st st'` by Weierstrass compactness attainment on
`excludedExtMilpSet` and `fixedMinlpSet`. -/
theorem exists_validRfeStep_of_not_isRfeTerminal (P : MultilinearMINLP n dims m p)
    (hX : IsClosed P.X) {st : RfeState n dims p} (hnot : ¬ IsRfeTerminal P st) :
    ∃ st' : RfeState n dims p, IsValidRfeStep P st st' := by
  rw [isRfeTerminal_iff, not_le] at hnot
  have hne_ext : (P.excludedExtMilpSet st.cuts).Nonempty :=
    Set.nonempty_iff_ne_empty.mpr fun hempty ↦
      ne_top_of_lt hnot (erealInf_eq_top_iff.mpr hempty)
  rcases P.exists_isMinOn_excludedExtMilpSet hX hne_ext with
    ⟨⟨ξ_bar, lam_bar, ζ_bar, y_bar⟩, hmem_bar, hmin_bar⟩
  have hlt_bar : (P.interpObj lam_bar y_bar : EReal) < P.incumbentVal st.incumbent :=
    (erealInf_eq_coe_of_isMinOn hmem_bar hmin_bar) ▸ hnot
  by_cases hne_fix : (P.fixedMinlpSet ζ_bar y_bar).Nonempty
  · rcases P.exists_isMinOn_fixedMinlpSet hX hne_fix with ⟨⟨ξ_tilde, y_tilde⟩, hmem_t, hmin_t⟩
    let inc' :=
      if (P.interpObj (prodWeights ξ_tilde) y_tilde : EReal) < P.incumbentVal st.incumbent then
        some (ξ_tilde, y_tilde) else st.incumbent
    exact ⟨⟨inc', (ζ_bar, y_bar) :: st.cuts⟩, ξ_bar, lam_bar, ζ_bar, y_bar, hmem_bar, hmin_bar,
      hlt_bar, rfl, Or.inr ⟨ξ_tilde, y_tilde, hmem_t, hmin_t, rfl⟩⟩
  · exact ⟨⟨st.incumbent, (ζ_bar, y_bar) :: st.cuts⟩, ξ_bar, lam_bar, ζ_bar, y_bar, hmem_bar,
      hmin_bar, hlt_bar, rfl, Or.inl ⟨Set.not_nonempty_iff_eq_empty.mp hne_fix, rfl⟩⟩

/-- Concrete single-step RFE transition function under `IsClosed P.X`: returns `none` if `st` is
terminal, and `some st'` satisfying `IsValidRfeStep P st st'` otherwise. -/
noncomputable def rfeStep (P : MultilinearMINLP n dims m p) (hX : IsClosed P.X)
    (st : RfeState n dims p) : Option (RfeState n dims p) :=
  @dite _ (IsRfeTerminal P st) (Classical.propDecidable _) (fun _ ↦ none)
    (fun h ↦ some (Classical.choose (exists_validRfeStep_of_not_isRfeTerminal P hX h)))

/-- Definitional equality for `rfeStep`. -/
lemma rfeStep_def (P : MultilinearMINLP n dims m p) (hX : IsClosed P.X) (st : RfeState n dims p) :
    rfeStep P hX st = @dite _ (IsRfeTerminal P st) (Classical.propDecidable _) (fun _ ↦ none)
      (fun h ↦ some (Classical.choose (exists_validRfeStep_of_not_isRfeTerminal P hX h))) :=
  by rfl

/-- `rfeStep P hX st = none` if and only if `IsRfeTerminal P st`. -/
@[simp, grind =] theorem rfeStep_eq_none_iff (P : MultilinearMINLP n dims m p) (hX : IsClosed P.X)
    {st : RfeState n dims p} : rfeStep P hX st = none ↔ IsRfeTerminal P st := by
  rw [rfeStep_def]; split_ifs with h
  · exact ⟨fun _ ↦ h, fun _ ↦ rfl⟩
  · exact ⟨False.elim, fun ht ↦ False.elim (h ht)⟩

/-- Whenever `rfeStep P hX st = some st'`, `IsValidRfeStep P st st'` holds. -/
theorem isValidRfeStep_of_rfeStep_eq_some {P : MultilinearMINLP n dims m p} {hX : IsClosed P.X}
    {st st' : RfeState n dims p} (hstep : rfeStep P hX st = some st') :
    IsValidRfeStep P st st' := by
  rw [rfeStep_def] at hstep; split_ifs at hstep with h
  injection hstep with hchoose; rw [← hchoose]
  exact Classical.choose_spec (exists_validRfeStep_of_not_isRfeTerminal P hX h)

/-- Bounded-fuel RFE loop runner iterating `rfeStep P hX` until termination or fuel exhaustion. -/
noncomputable def rfeRunAux (P : MultilinearMINLP n dims m p) (hX : IsClosed P.X) :
    ℕ → RfeState n dims p → RfeState n dims p
  | 0, st => st
  | fuel + 1, st =>
      match rfeStep P hX st with | none => st | some st' => rfeRunAux P hX fuel st'

@[simp, grind =] lemma rfeRunAux_zero (P : MultilinearMINLP n dims m p) (hX : IsClosed P.X)
    (st : RfeState n dims p) : rfeRunAux P hX 0 st = st := by rfl

@[simp, grind =] lemma rfeRunAux_succ (P : MultilinearMINLP n dims m p) (hX : IsClosed P.X)
    (fuel : ℕ) (st : RfeState n dims p) : rfeRunAux P hX (fuel + 1) st =
      match rfeStep P hX st with | none => st | some st' => rfeRunAux P hX fuel st' := by rfl

/-- Final RFE state reached from `RfeState.init` within `maxRfeIters dims p` steps. -/
noncomputable def rfeFinalState (P : MultilinearMINLP n dims m p) (hX : IsClosed P.X) :
    RfeState n dims p := rfeRunAux P hX (maxRfeIters dims p) RfeState.init

/-- Definitional equality for `rfeFinalState`. -/
lemma rfeFinalState_def (P : MultilinearMINLP n dims m p) (hX : IsClosed P.X) :
    rfeFinalState P hX = rfeRunAux P hX (maxRfeIters dims p) RfeState.init := by rfl

/-- Standalone RFE outcome returned for `MultilinearMINLP` under `IsClosed P.X`. -/
noncomputable def rfeResult (P : MultilinearMINLP n dims m p) (hX : IsClosed P.X) :
    RfeOutcome n dims p := (rfeFinalState P hX).toOutcome

/-- Definitional equality for `rfeResult`. -/
lemma rfeResult_def (P : MultilinearMINLP n dims m p) (hX : IsClosed P.X) :
    rfeResult P hX = (rfeFinalState P hX).toOutcome := by rfl

private lemma isRfeInvariant_rfeRunAux (P : MultilinearMINLP n dims m p) (hX : IsClosed P.X) :
    ∀ (fuel : ℕ) {st : RfeState n dims p},
      IsRfeInvariant P st → IsRfeInvariant P (rfeRunAux P hX fuel st)
  | 0, _, hinv => hinv
  | fuel + 1, st, hinv => by
      rw [rfeRunAux_succ]
      cases hstep : rfeStep P hX st with
      | none => exact hinv
      | some st' =>
          exact isRfeInvariant_rfeRunAux P hX fuel
            ((isValidRfeStep_of_rfeStep_eq_some hstep).preserve_invariant hinv).1

private lemma isRfeTerminal_rfeRunAux (P : MultilinearMINLP n dims m p) (hX : IsClosed P.X) :
    ∀ (fuel : ℕ) {st : RfeState n dims p},
      IsRfeInvariant P st → maxRfeIters dims p ≤ st.cuts.length + fuel →
      IsRfeTerminal P (rfeRunAux P hX fuel st)
  | 0, st, hinv, hfuel => by
      rw [rfeRunAux_zero]; by_contra hnot
      rcases exists_validRfeStep_of_not_isRfeTerminal P hX hnot with ⟨st', hstep⟩
      rcases hstep.preserve_invariant hinv with ⟨hinv', hlen'⟩
      have hmax := hinv'.cuts_length_le_maxRfeIters; omega
  | fuel + 1, st, hinv, hfuel => by
      rw [rfeRunAux_succ]
      cases hstep : rfeStep P hX st with
      | none => exact (rfeStep_eq_none_iff P hX).mp hstep
      | some st' =>
          rcases (isValidRfeStep_of_rfeStep_eq_some hstep).preserve_invariant hinv with ⟨hinv', _⟩
          exact isRfeTerminal_rfeRunAux P hX fuel hinv' (by omega)

/-- `rfeFinalState P hX` satisfies the loop invariant `IsRfeInvariant`. -/
theorem isRfeInvariant_rfeFinalState (P : MultilinearMINLP n dims m p) (hX : IsClosed P.X) :
    IsRfeInvariant P (rfeFinalState P hX) :=
  isRfeInvariant_rfeRunAux P hX (maxRfeIters dims p) (isRfeInvariant_init P)

/-- `rfeFinalState P hX` reaches termination (`IsRfeTerminal`) within `maxRfeIters dims p`
iterations. -/
theorem isRfeTerminal_rfeFinalState (P : MultilinearMINLP n dims m p) (hX : IsClosed P.X) :
    IsRfeTerminal P (rfeFinalState P hX) :=
  isRfeTerminal_rfeRunAux P hX (maxRfeIters dims p) (isRfeInvariant_init P) (by simp)

/-- **Standalone RFE global convergence theorem**: for every `MultilinearMINLP` with closed
continuous domain `IsClosed P.X`, `rfeResult P hX` terminates in at most `maxRfeIters dims p`
iterations, never returns `.unbounded`, returns `.infeasible` if and only if
`P.minlpFeasibleSet = ∅`, and whenever it returns `.optimal ξ y`, `(ξ, y)` is a globally optimal
`MINLP` solution attaining `P.erealMinlpOpt`. -/
theorem rfeResult_terminates_and_optimal (P : MultilinearMINLP n dims m p) (hX : IsClosed P.X) :
    (rfeResult P hX = .infeasible ↔ P.minlpFeasibleSet = ∅) ∧ rfeResult P hX ≠ .unbounded ∧
      (∀ ξ y, rfeResult P hX = .optimal ξ y → P.MinlpFeasible ξ y ∧
        IsMinOn (fun q ↦ P.interpObj (prodWeights q.1) q.2) P.minlpFeasibleSet (ξ, y) ∧
        (P.interpObj (prodWeights ξ) y : EReal) = P.erealMinlpOpt) := by
  have hinv := isRfeInvariant_rfeFinalState P hX
  have hterm := isRfeTerminal_rfeFinalState P hX
  rw [rfeResult_def]
  exact ⟨(rfeTerminal_infeasible_iff hinv hterm).1, (rfeFinalState P hX).toOutcome_ne_unbounded,
    fun _ _ hopt ↦ rfeTerminal_optimal_isMinOn hinv hterm hopt⟩

/-- **Tri-state outcome classification of `rfeResult`**: for any `MultilinearMINLP` with
`IsClosed P.X`, `rfeResult P hX` satisfies one of the three exact global optimality or
infeasibility/unboundedness outcomes. -/
theorem rfeResult_trichotomy (P : MultilinearMINLP n dims m p) (hX : IsClosed P.X) :
    (rfeResult P hX = .infeasible ∧ P.minlpFeasibleSet = ∅) ∨
      (rfeResult P hX = .unbounded ∧ P.erealMinlpOpt = ⊥) ∨
      ∃ ξ y, rfeResult P hX = .optimal ξ y ∧ P.MinlpFeasible ξ y ∧
        IsMinOn (fun q ↦ P.interpObj (prodWeights q.1) q.2) P.minlpFeasibleSet (ξ, y) := by
  rcases rfeResult_terminates_and_optimal P hX with ⟨hinf, hne_unb, hopt⟩
  cases hout : rfeResult P hX with
  | infeasible => exact Or.inl ⟨rfl, hinf.mp hout⟩
  | unbounded => exact False.elim (hne_unb hout)
  | optimal ξ y =>
      rcases hopt ξ y hout with ⟨hfeas, hmin, _⟩
      exact Or.inr (Or.inr ⟨ξ, y, rfl, hfeas, hmin⟩)

private lemma exists_rfeTerminal_from_of_attainment {P : MultilinearMINLP n dims m p}
    (hMilp : ∀ cuts, (P.excludedExtMilpSet cuts).Nonempty →
      ∃ q ∈ P.excludedExtMilpSet cuts,
        IsMinOn (fun r ↦ P.interpObj r.2.1 r.2.2.2) (P.excludedExtMilpSet cuts) q)
    (hFix : ∀ ζ₀ y₀, (P.fixedMinlpSet ζ₀ y₀).Nonempty →
      ∃ q ∈ P.fixedMinlpSet ζ₀ y₀,
        IsMinOn (fun r ↦ P.interpObj (prodWeights r.1) r.2) (P.fixedMinlpSet ζ₀ y₀) q) :
    ∀ (fuel : ℕ) (st : RfeState n dims p),
      IsRfeInvariant P st → maxRfeIters dims p ≤ st.cuts.length + fuel →
      ∃ st' : RfeState n dims p, IsRfeInvariant P st' ∧ IsRfeTerminal P st' ∧
        st'.cuts.length ≤ maxRfeIters dims p
  | 0, st, hinv, hfuel => by
    by_cases hterm : IsRfeTerminal P st
    · exact ⟨st, hinv, hterm, hinv.cuts_length_le_maxRfeIters⟩
    · exfalso
      rw [isRfeTerminal_iff, not_le] at hterm
      have hne_ext : (P.excludedExtMilpSet st.cuts).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr fun hempty ↦
          ne_top_of_lt hterm (erealInf_eq_top_iff.mpr hempty)
      rcases hMilp st.cuts hne_ext with ⟨⟨ξ_bar, lam_bar, ζ_bar, y_bar⟩, hmem_bar, hmin_bar⟩
      have hlt_bar : (P.interpObj lam_bar y_bar : EReal) < P.incumbentVal st.incumbent :=
        (erealInf_eq_coe_of_isMinOn hmem_bar hmin_bar) ▸ hterm
      have hstep : ∃ st', IsValidRfeStep P st st' := by
        by_cases hne_fix : (P.fixedMinlpSet ζ_bar y_bar).Nonempty
        · rcases hFix ζ_bar y_bar hne_fix with ⟨⟨ξ_tilde, y_tilde⟩, hmem_t, hmin_t⟩
          exact ⟨⟨_, (ζ_bar, y_bar) :: st.cuts⟩, ξ_bar, lam_bar, ζ_bar, y_bar, hmem_bar,
            hmin_bar, hlt_bar, rfl, Or.inr ⟨ξ_tilde, y_tilde, hmem_t, hmin_t, rfl⟩⟩
        · exact ⟨⟨st.incumbent, (ζ_bar, y_bar) :: st.cuts⟩, ξ_bar, lam_bar, ζ_bar, y_bar,
            hmem_bar, hmin_bar, hlt_bar, rfl,
            Or.inl ⟨Set.not_nonempty_iff_eq_empty.mp hne_fix, rfl⟩⟩
      rcases hstep with ⟨st', hst'⟩
      rcases hst'.preserve_invariant hinv with ⟨hinv', hlen'⟩
      have hmax := hinv'.cuts_length_le_maxRfeIters
      omega
  | fuel + 1, st, hinv, hfuel => by
    by_cases hterm : IsRfeTerminal P st
    · exact ⟨st, hinv, hterm, hinv.cuts_length_le_maxRfeIters⟩
    · rw [isRfeTerminal_iff, not_le] at hterm
      have hne_ext : (P.excludedExtMilpSet st.cuts).Nonempty :=
        Set.nonempty_iff_ne_empty.mpr fun hempty ↦
          ne_top_of_lt hterm (erealInf_eq_top_iff.mpr hempty)
      rcases hMilp st.cuts hne_ext with ⟨⟨ξ_bar, lam_bar, ζ_bar, y_bar⟩, hmem_bar, hmin_bar⟩
      have hlt_bar : (P.interpObj lam_bar y_bar : EReal) < P.incumbentVal st.incumbent :=
        (erealInf_eq_coe_of_isMinOn hmem_bar hmin_bar) ▸ hterm
      have hstep : ∃ st', IsValidRfeStep P st st' := by
        by_cases hne_fix : (P.fixedMinlpSet ζ_bar y_bar).Nonempty
        · rcases hFix ζ_bar y_bar hne_fix with ⟨⟨ξ_tilde, y_tilde⟩, hmem_t, hmin_t⟩
          exact ⟨⟨_, (ζ_bar, y_bar) :: st.cuts⟩, ξ_bar, lam_bar, ζ_bar, y_bar, hmem_bar,
            hmin_bar, hlt_bar, rfl, Or.inr ⟨ξ_tilde, y_tilde, hmem_t, hmin_t, rfl⟩⟩
        · exact ⟨⟨st.incumbent, (ζ_bar, y_bar) :: st.cuts⟩, ξ_bar, lam_bar, ζ_bar, y_bar,
            hmem_bar, hmin_bar, hlt_bar, rfl,
            Or.inl ⟨Set.not_nonempty_iff_eq_empty.mp hne_fix, rfl⟩⟩
      rcases hstep with ⟨st', hst'⟩
      rcases hst'.preserve_invariant hinv with ⟨hinv', hlen'⟩
      exact exists_rfeTerminal_from_of_attainment hMilp hFix fuel st' hinv' (by omega)

/-- **Solver-existence Theorem 1 without `IsClosed P.X`**: assuming global `MILP` and fixed-`NLP`
minimizers exist whenever their feasible sets are nonempty (the solver assumption of Algorithm 1),
there exists a terminal invariant state within `maxRfeIters dims p` cuts satisfying global
optimality or infeasibility certification. -/
theorem exists_rfeTerminal_of_attainment (P : MultilinearMINLP n dims m p)
    (hMilp : ∀ cuts, (P.excludedExtMilpSet cuts).Nonempty →
      ∃ q ∈ P.excludedExtMilpSet cuts,
        IsMinOn (fun r ↦ P.interpObj r.2.1 r.2.2.2) (P.excludedExtMilpSet cuts) q)
    (hFix : ∀ ζ₀ y₀, (P.fixedMinlpSet ζ₀ y₀).Nonempty →
      ∃ q ∈ P.fixedMinlpSet ζ₀ y₀,
        IsMinOn (fun r ↦ P.interpObj (prodWeights r.1) r.2) (P.fixedMinlpSet ζ₀ y₀) q) :
    ∃ st : RfeState n dims p, IsRfeInvariant P st ∧ IsRfeTerminal P st ∧
      st.cuts.length ≤ maxRfeIters dims p ∧
      (st.toOutcome = .infeasible ↔ P.minlpFeasibleSet = ∅) ∧
      st.toOutcome ≠ .unbounded ∧
      (∀ ξ y, st.toOutcome = .optimal ξ y → P.MinlpFeasible ξ y ∧
        IsMinOn (fun q ↦ P.interpObj (prodWeights q.1) q.2) P.minlpFeasibleSet (ξ, y) ∧
        (P.interpObj (prodWeights ξ) y : EReal) = P.erealMinlpOpt) := by
  rcases exists_rfeTerminal_from_of_attainment hMilp hFix (maxRfeIters dims p) RfeState.init
      (isRfeInvariant_init P) (by simp) with ⟨st, hinv, hterm, hlen⟩
  exact ⟨st, hinv, hterm, hlen, (rfeTerminal_infeasible_iff hinv hterm).1,
    st.toOutcome_ne_unbounded, fun _ _ hopt ↦ rfeTerminal_optimal_isMinOn hinv hterm hopt⟩

private def openDomAxis : BreakpointGrid 1 where
  point := ![0, 1]
  strictMono a b hab := by fin_cases a <;> fin_cases b <;> simp at hab ⊢

/-- Minimal 1D instance with open continuous domain `X = {x | 0 < x 0}`, witnessing the necessity
of `IsClosed P.X` for standalone execution without explicit attainment hypotheses. -/
noncomputable def openDomMINLP : MultilinearMINLP 1 (fun _ ↦ 1) 0 0 where
  grid := ⟨fun _ ↦ openDomAxis⟩
  X := {x | 0 < x 0}
  objFunc x := x 0
  objBin := Fin.elim0
  constrFunc := Fin.elim0
  constrBin := Fin.elim0
  rhs := Fin.elim0

private lemma openDom_extMilp_mem {t : ℝ} (ht0 : 0 < t) (ht1 : t ≤ 1) :
    let ξ : ∀ _ : Fin 1, Fin 2 → ℝ := fun _ ↦ ![1 - t, t]
    (ξ, prodWeights ξ, (fun _ ↦ ![1, 1]), Fin.elim0) ∈ openDomMINLP.excludedExtMilpSet [] ∧
      openDomMINLP.interpObj (prodWeights ξ) Fin.elim0 = t := by
  dsimp only
  let ξ : ∀ _ : Fin 1, Fin 2 → ℝ := fun _ ↦ ![1 - t, t]
  have hsum : ∀ j : Fin 1, ∑ i : Fin 2, ξ j i = 1 := fun j ↦ by
    rw [Fin.sum_univ_two]; dsimp [ξ]; ring
  have hζ : IsSOS2Selector (fun _ : Fin 1 ↦ (![1, 1] : Fin 2 → ℝ)) := by
    rw [isSOS2Selector_iff]
    refine fun j ↦ ⟨fun i ↦ ?_, isSOS2_iff.mpr fun _ _ _ _ ↦ by omega⟩
    fin_cases i
    · exact isBinary_one
    · exact isBinary_one
  have hpw_le : ∀ k : MultiIdx (fun _ : Fin 1 ↦ 1), prodWeights ξ k ∈ Set.Icc (0 : ℝ) 1 :=
    fun k ↦ by
      rw [prodWeights_apply, Fin.prod_univ_one]
      have hk : k 0 = 0 ∨ k 0 = 1 := by
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]; omega
      rcases hk with hk | hk <;> rw [hk] <;> dsimp [ξ] <;> constructor <;> linarith
  have hcoord : openDomMINLP.coordOfWeights ξ 0 = t := by
    rw [MultilinearMINLP.coordOfWeights_apply, Fin.sum_univ_two]
    change (1 - t) * openDomAxis.point 0 + t * openDomAxis.point 1 = t
    simp [openDomAxis]
  have hext : openDomMINLP.ExtMilpFeasible ξ (prodWeights ξ) (fun _ ↦ ![1, 1]) Fin.elim0 := by
    rw [MultilinearMINLP.extMilpFeasible_iff]
    refine ⟨hsum, hζ, fun j i ↦ ?_, hpw_le, isMarginalConstraints_prodWeights hsum,
      by change 0 < openDomMINLP.coordOfWeights ξ 0; rw [hcoord]; exact ht0,
      isBinaryVec_iff.mpr fun i ↦ Fin.elim0 i, fun i ↦ Fin.elim0 i⟩
    fin_cases i <;> dsimp [ξ] <;> linarith
  have hobj : openDomMINLP.interpObj (prodWeights ξ) Fin.elim0 = t := by
    rw [MultilinearMINLP.interpObj_apply, multilinearEval_apply, Fin.sum_univ_zero, add_zero]
    let k0 : MultiIdx (fun _ : Fin 1 ↦ 1) := ![0]
    let k1 : MultiIdx (fun _ : Fin 1 ↦ 1) := ![1]
    have hne : k0 ≠ k1 := fun h ↦ Fin.zero_ne_one (congrFun h 0)
    have huniv : (Finset.univ : Finset (MultiIdx (fun _ : Fin 1 ↦ 1))) = {k0, k1} := by
      ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hk : k 0 = 0 ∨ k 0 = 1 := by
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]; omega
      rcases hk with h | h
      · left; ext j; fin_cases j; simp [k0, h]
      · right; ext j; fin_cases j; simp [k1, h]
    rw [huniv, Finset.sum_pair hne, prodWeights_apply, prodWeights_apply,
      Fin.prod_univ_one, Fin.prod_univ_one]
    simp [openDomMINLP, RectGrid.vertex_apply, openDomAxis, ξ, k0, k1]
  refine ⟨openDomMINLP.mem_excludedExtMilpSet_iff.mpr
    ⟨openDomMINLP.mem_extMilpFeasibleSet_iff.mpr hext, fun _ hc ↦ by simp at hc⟩, hobj⟩

/-- **Necessity of `IsClosed P.X` for standalone execution**: on `openDomMINLP` (with open
continuous domain `X = {x | 0 < x 0}`), `RfeState.init` is non-terminal yet admits no valid RFE
step because no global `MILP` minimizer is attained. -/
theorem not_exists_validRfeStep_open_interval :
    ¬ IsClosed openDomMINLP.X ∧
      ¬ IsRfeTerminal openDomMINLP RfeState.init ∧
      ¬ ∃ st' : RfeState 1 (fun _ ↦ 1) 0, IsValidRfeStep openDomMINLP RfeState.init st' := by
  refine ⟨fun hcl ↦ ?_, fun hterm ↦ ?_, ?_⟩
  · have hlim : (0 : Fin 1 → ℝ) ∈ closure openDomMINLP.X := by
      rw [Metric.mem_closure_iff]
      intro ε hε
      refine ⟨![min (ε / 2) 1], show 0 < min (ε / 2) 1 by positivity, ?_⟩
      rw [dist_pi_lt_iff hε]
      intro j; fin_cases j
      simpa [Real.dist_eq, abs_of_pos (show 0 < min (ε / 2) 1 by positivity)] using
        lt_of_le_of_lt (min_le_left _ _) (half_lt_self hε)
    rw [hcl.closure_eq] at hlim
    exact lt_irrefl (0 : ℝ) hlim
  · rw [isRfeTerminal_iff, RfeState.init_incumbent, openDomMINLP.incumbentVal_none,
      RfeState.init_cuts] at hterm
    have ⟨hmem, hobj⟩ := openDom_extMilp_mem (t := 1 / 2) (by norm_num) (by norm_num)
    have hle := le_trans hterm (erealInf_le (obj := fun q ↦ openDomMINLP.interpObj q.2.1 q.2.2.2)
      hmem)
    rw [hobj] at hle
    exact top_le_iff.mp hle |> EReal.coe_ne_top _
  · rintro ⟨st', ξ_bar, lam_bar, ζ_bar, y_bar, hmem, hmin, _⟩
    have hext := openDomMINLP.mem_extMilpFeasibleSet_iff.mp
      (openDomMINLP.mem_excludedExtMilpSet_iff.mp hmem).1
    have hmilp := hext.milpFeasible
    have ht0 : 0 < openDomMINLP.coordOfWeights ξ_bar 0 :=
      (openDomMINLP.extMilpFeasible_iff.mp hext).2.2.2.2.2.1
    have hbox := hmilp.coordOfWeights_mem_box
    rw [RectGrid.mem_box_iff] at hbox
    have ht1 : openDomMINLP.coordOfWeights ξ_bar 0 ≤ 1 := by
      have h := (hbox 0).2
      simpa [openDomMINLP, BreakpointGrid.maxPoint_def, Fin.last, openDomAxis] using h
    have ht_eq : openDomMINLP.coordOfWeights ξ_bar 0 = ξ_bar 0 1 := by
      rw [MultilinearMINLP.coordOfWeights_apply, Fin.sum_univ_two]
      change ξ_bar 0 0 * openDomAxis.point 0 + ξ_bar 0 1 * openDomAxis.point 1 = ξ_bar 0 1
      simp [openDomAxis]
    have hmarg := (openDomMINLP.milpFeasible_iff.mp hmilp).2.2.1
    dsimp only at hmarg
    let k0 : MultiIdx (fun _ : Fin 1 ↦ 1) := ![0]
    let k1 : MultiIdx (fun _ : Fin 1 ↦ 1) := ![1]
    have hne : k0 ≠ k1 := fun h ↦ Fin.zero_ne_one (congrFun h 0)
    have huniv : (Finset.univ : Finset (MultiIdx (fun _ : Fin 1 ↦ 1))) = {k0, k1} := by
      ext k; simp only [Finset.mem_univ, Finset.mem_insert, Finset.mem_singleton, true_iff]
      have hk : k 0 = 0 ∨ k 0 = 1 := by
        simp only [Fin.ext_iff, Fin.val_zero, Fin.val_one]; omega
      rcases hk with h | h
      · left; ext j; fin_cases j; simp [k0, h]
      · right; ext j; fin_cases j; simp [k1, h]
    have hlam1 : ξ_bar 0 1 = lam_bar k1 := by
      rw [(isMarginalConstraints_iff.mp hmarg) 0 1]
      have hfilt : Finset.univ.filter (fun k : MultiIdx (fun _ : Fin 1 ↦ 1) ↦ k 0 = 1) = {k1} := by
        ext k; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
        exact ⟨fun h ↦ by ext j; fin_cases j; simp [k1, h], fun h ↦ by subst h; rfl⟩
      rw [hfilt, Finset.sum_singleton]
    have hobj_bar : openDomMINLP.interpObj lam_bar y_bar =
        openDomMINLP.coordOfWeights ξ_bar 0 := by
      rw [MultilinearMINLP.interpObj_apply, multilinearEval_apply, Fin.sum_univ_zero, add_zero,
        huniv, Finset.sum_pair hne]
      simp [openDomMINLP, RectGrid.vertex_apply, openDomAxis, k0, k1, hlam1]
    have ⟨hmem', hobj'⟩ := openDom_extMilp_mem
      (t := openDomMINLP.coordOfWeights ξ_bar 0 / 2) (by linarith) (by linarith)
    have hle := hmin hmem'
    change openDomMINLP.interpObj lam_bar y_bar ≤
      openDomMINLP.interpObj (prodWeights _) Fin.elim0 at hle
    rw [hobj_bar, hobj'] at hle
    linarith

end ConvergenceAndRunner

/-- Concrete instantiation of `rfeResult` on the strict-relaxation-gap instance `fig1GapMINLP`,
recovering a globally optimal `MINLP` solution with exact objective value `7 / 6` despite the
initial `MILP` relaxation lower bound `1 / 2 < 7 / 6`. -/
theorem rfeResult_fig1GapMINLP :
    ∃ ξ y, rfeResult fig1GapMINLP isClosed_fig1GapMINLP_X = .optimal ξ y ∧
      fig1GapMINLP.MinlpFeasible ξ y ∧
      IsMinOn (fun q ↦ fig1GapMINLP.interpObj (prodWeights q.1) q.2)
        fig1GapMINLP.minlpFeasibleSet (ξ, y) ∧
      fig1GapMINLP.interpObj (prodWeights ξ) y = 7 / 6 ∧
      (fig1GapMINLP.interpObj (prodWeights ξ) y : EReal) = ((7 / 6 : ℝ) : EReal) ∧
      (fig1GapMINLP.interpObj (prodWeights ξ) y : EReal) = fig1GapMINLP.erealMinlpOpt := by
  rcases rfeResult_trichotomy fig1GapMINLP isClosed_fig1GapMINLP_X with
    ⟨_, hempty⟩ | ⟨_, hbot⟩ | ⟨ξ, y, hout, hfeas, hmin⟩
  · exact False.elim (fig1GapMINLP_minlpFeasibleSet_nonempty.ne_empty hempty)
  · exact False.elim (fig1GapMINLP.erealMinlpOpt_ne_bot hbot)
  · have hopt_val :=
      ((rfeResult_terminates_and_optimal fig1GapMINLP isClosed_fig1GapMINLP_X).2.2 ξ y hout).2.2
    have h76 : (fig1GapMINLP.interpObj (prodWeights ξ) y : EReal) = ((7 / 6 : ℝ) : EReal) :=
      hopt_val.trans fig1GapMINLP_erealMinlpOpt
    exact ⟨ξ, y, hout, hfeas, hmin, EReal.coe_eq_coe_iff.mp h76, h76, hopt_val⟩

/-! ### 3. Direct ceiling-set / strict-cut exclusion variant (`excludedMilpSet`) -/

section DirectExclusion

variable {n m p : ℕ} {dims : Fin n → ℕ}

/-- Stopping predicate for the direct ceiling-set exclusion variant over `P.excludedMilpSet`. -/
def IsDirectExcludeTerminal (P : MultilinearMINLP n dims m p) (st : RfeState n dims p) : Prop :=
  P.incumbentVal st.incumbent ≤
    erealInf (P.excludedMilpSet st.cuts) (fun q ↦ P.interpObj q.2.1 q.2.2)

/-- Definitional equality for `IsDirectExcludeTerminal`. -/
lemma isDirectExcludeTerminal_def (P : MultilinearMINLP n dims m p) (st : RfeState n dims p) :
    IsDirectExcludeTerminal P st = (P.incumbentVal st.incumbent ≤
      erealInf (P.excludedMilpSet st.cuts) (fun q ↦ P.interpObj q.2.1 q.2.2)) := by rfl

@[simp, grind =] lemma isDirectExcludeTerminal_iff {P : MultilinearMINLP n dims m p}
    {st : RfeState n dims p} : IsDirectExcludeTerminal P st ↔ P.incumbentVal st.incumbent ≤
      erealInf (P.excludedMilpSet st.cuts) (fun q ↦ P.interpObj q.2.1 q.2.2) := by rfl

/-- Under `IsRfeInvariant P st`, membership in `P.excludedMilpSet st.cuts` is equivalent to
`MILP` feasibility together with the strict combinatorial cut `0 < noGoodCutExpr c.1 c.2 ξ y` for
all `c ∈ st.cuts`. -/
theorem mem_excludedMilpSet_iff_noGoodCutExpr_pos {P : MultilinearMINLP n dims m p}
    {st : RfeState n dims p} (hinv : IsRfeInvariant P st)
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam : MultiIdx dims → ℝ} {y : Fin p → ℝ} :
    (ξ, lam, y) ∈ P.excludedMilpSet st.cuts ↔
      (ξ, lam, y) ∈ P.milpFeasibleSet ∧ ∀ c ∈ st.cuts, 0 < noGoodCutExpr c.1 c.2 ξ y := by
  have hcuts_sel := (isRfeInvariant_iff.mp hinv).1
  rw [P.mem_excludedMilpSet_iff]
  refine ⟨fun ⟨hmilp, hnot⟩ ↦ ⟨hmilp, fun c hc ↦
    (P.noGoodCutExpr_pos_iff_not_mem_fixedMilpSet hmilp
      (fun j ↦ (hcuts_sel c hc).1.isBinaryVec j) (hcuts_sel c hc).2).mpr (hnot c hc)⟩,
    fun ⟨hmilp, hpos⟩ ↦ ⟨hmilp, fun c hc ↦
      (P.noGoodCutExpr_pos_iff_not_mem_fixedMilpSet hmilp
        (fun j ↦ (hcuts_sel c hc).1.isBinaryVec j) (hcuts_sel c hc).2).mp (hpos c hc)⟩⟩

/-- Direct set-exclusion / strict-cut step relation: minimizes `P.interpObj` over
`P.excludedMilpSet st.cuts`, solves the rounded fixed subproblem
`P.fixedMinlpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar`, and excludes
`(fun j ↦ ceilVec (ξ_bar j), y_bar)` directly from `P.excludedMilpSet`. -/
def IsDirectExcludeStep (P : MultilinearMINLP n dims m p) (st st' : RfeState n dims p) : Prop :=
  ∃ ξ_bar lam_bar y_bar,
    (ξ_bar, lam_bar, y_bar) ∈ P.excludedMilpSet st.cuts ∧
    IsMinOn (fun q ↦ P.interpObj q.2.1 q.2.2) (P.excludedMilpSet st.cuts)
      (ξ_bar, lam_bar, y_bar) ∧
    (P.interpObj lam_bar y_bar : EReal) < P.incumbentVal st.incumbent ∧
    st'.cuts = (fun j ↦ ceilVec (ξ_bar j), y_bar) :: st.cuts ∧
    ((P.fixedMinlpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar = ∅ ∧ st'.incumbent = st.incumbent) ∨
      ∃ ξ_tilde y_tilde,
        (ξ_tilde, y_tilde) ∈ P.fixedMinlpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar ∧
        IsMinOn (fun q ↦ P.interpObj (prodWeights q.1) q.2)
          (P.fixedMinlpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar) (ξ_tilde, y_tilde) ∧
        st'.incumbent = if (P.interpObj (prodWeights ξ_tilde) y_tilde : EReal) <
            P.incumbentVal st.incumbent then some (ξ_tilde, y_tilde) else st.incumbent)

/-- Definitional equality for `IsDirectExcludeStep`. -/
lemma isDirectExcludeStep_def (P : MultilinearMINLP n dims m p) (st st' : RfeState n dims p) :
    IsDirectExcludeStep P st st' = ∃ ξ_bar lam_bar y_bar,
      (ξ_bar, lam_bar, y_bar) ∈ P.excludedMilpSet st.cuts ∧
      IsMinOn (fun q ↦ P.interpObj q.2.1 q.2.2) (P.excludedMilpSet st.cuts)
        (ξ_bar, lam_bar, y_bar) ∧
      (P.interpObj lam_bar y_bar : EReal) < P.incumbentVal st.incumbent ∧
      st'.cuts = (fun j ↦ ceilVec (ξ_bar j), y_bar) :: st.cuts ∧
      ((P.fixedMinlpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar = ∅ ∧ st'.incumbent = st.incumbent) ∨
        ∃ ξ_tilde y_tilde,
          (ξ_tilde, y_tilde) ∈ P.fixedMinlpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar ∧
          IsMinOn (fun q ↦ P.interpObj (prodWeights q.1) q.2)
            (P.fixedMinlpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar) (ξ_tilde, y_tilde) ∧
          st'.incumbent =
            if (P.interpObj (prodWeights ξ_tilde) y_tilde : EReal) < P.incumbentVal st.incumbent
            then some (ξ_tilde, y_tilde) else st.incumbent) := by rfl

@[simp, grind =] lemma isDirectExcludeStep_iff {P : MultilinearMINLP n dims m p}
    {st st' : RfeState n dims p} : IsDirectExcludeStep P st st' ↔ ∃ ξ_bar lam_bar y_bar,
      (ξ_bar, lam_bar, y_bar) ∈ P.excludedMilpSet st.cuts ∧
      IsMinOn (fun q ↦ P.interpObj q.2.1 q.2.2) (P.excludedMilpSet st.cuts)
        (ξ_bar, lam_bar, y_bar) ∧
      (P.interpObj lam_bar y_bar : EReal) < P.incumbentVal st.incumbent ∧
      st'.cuts = (fun j ↦ ceilVec (ξ_bar j), y_bar) :: st.cuts ∧
      ((P.fixedMinlpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar = ∅ ∧ st'.incumbent = st.incumbent) ∨
        ∃ ξ_tilde y_tilde,
          (ξ_tilde, y_tilde) ∈ P.fixedMinlpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar ∧
          IsMinOn (fun q ↦ P.interpObj (prodWeights q.1) q.2)
            (P.fixedMinlpSet (fun j ↦ ceilVec (ξ_bar j)) y_bar) (ξ_tilde, y_tilde) ∧
          st'.incumbent =
            if (P.interpObj (prodWeights ξ_tilde) y_tilde : EReal) < P.incumbentVal st.incumbent
            then some (ξ_tilde, y_tilde) else st.incumbent) := by rfl

/-- Any triple `(ξ_bar, lam_bar, y_bar) ∈ P.excludedMilpSet cuts` produces a fresh rounded pair
`(fun j ↦ ceilVec (ξ_bar j), y_bar) ∉ cuts`. -/
theorem ceilVec_pair_notMem_of_mem_excludedMilpSet {P : MultilinearMINLP n dims m p}
    {cuts : List ((∀ j : Fin n, Fin (dims j + 1) → ℝ) × (Fin p → ℝ))}
    {ξ_bar : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {lam_bar : MultiIdx dims → ℝ}
    {y_bar : Fin p → ℝ} (hmem : (ξ_bar, lam_bar, y_bar) ∈ P.excludedMilpSet cuts) :
    ((fun j ↦ ceilVec (ξ_bar j)), y_bar) ∉ cuts := by
  rcases P.mem_excludedMilpSet_iff.mp hmem with ⟨hmilp, hnot⟩
  exact fun hin ↦ hnot ((fun j ↦ ceilVec (ξ_bar j)), y_bar) hin (P.mem_fixedMilpSet_ceilVec hmilp)

/-- Every direct-exclusion step preserves `IsRfeInvariant` and increments `cuts.length` by `1`. -/
theorem IsDirectExcludeStep.preserve_invariant {P : MultilinearMINLP n dims m p}
    {st st' : RfeState n dims p} (hinv : IsRfeInvariant P st)
    (hstep : IsDirectExcludeStep P st st') :
    IsRfeInvariant P st' ∧ st'.cuts.length = st.cuts.length + 1 := by
  rcases isRfeInvariant_iff.mp hinv with ⟨hcuts_sel, hnodup, hinc_inv⟩
  rcases hstep with ⟨ξ_bar, lam_bar, y_bar, hmem_excl, _, _, hcuts_eq, hfix⟩
  have hfeas : P.MilpFeasible ξ_bar lam_bar y_bar :=
    P.mem_milpFeasibleSet_iff.mp (P.mem_excludedMilpSet_iff.mp hmem_excl).1
  have hζ_ceil : IsSOS2Selector (fun j ↦ ceilVec (ξ_bar j)) :=
    isSOS2Selector_ceilVec hfeas.isUnitIntervalVec_xi
      fun j ↦ ((P.milpFeasible_iff.mp hfeas).1 j).2
  have hy_bar : IsBinaryVec y_bar := (P.milpFeasible_iff.mp hfeas).2.2.2.2.1
  refine ⟨isRfeInvariant_iff.mpr ⟨fun c hc ↦ ?_, ?_,
    incumbent_invariant_update hcuts_eq hinc_inv hfix⟩, by simp [hcuts_eq]⟩
  · rw [hcuts_eq] at hc; rcases List.mem_cons.mp hc with rfl | hc
    · exact ⟨hζ_ceil, hy_bar⟩
    · exact hcuts_sel c hc
  · rw [hcuts_eq, List.nodup_cons]
    exact ⟨ceilVec_pair_notMem_of_mem_excludedMilpSet hmem_excl, hnodup⟩

/-- Every chain of `K` direct-exclusion steps from an `IsRfeInvariant` state satisfies
`K ≤ maxRfeIters dims p`. -/
theorem directExcludeTrace_steps_le_maxRfeIters {P : MultilinearMINLP n dims m p}
    {trace : ℕ → RfeState n dims p} {K : ℕ} (h0 : IsRfeInvariant P (trace 0))
    (hsteps : ∀ k < K, IsDirectExcludeStep P (trace k) (trace (k + 1))) :
    K ≤ maxRfeIters dims p :=
  trace_steps_le_maxRfeIters_of_preserve (fun hinv hs ↦ hs.preserve_invariant hinv) h0 hsteps

/-- No infinite sequence of direct-exclusion steps can exist from `RfeState.init`. -/
theorem not_exists_infinite_directExcludeTrace (P : MultilinearMINLP n dims m p) :
    ¬ ∃ trace : ℕ → RfeState n dims p,
      trace 0 = RfeState.init ∧ ∀ t, IsDirectExcludeStep P (trace t) (trace (t + 1)) := by
  rintro ⟨trace, h0, hsteps⟩
  have hbound : maxRfeIters dims p + 1 ≤ maxRfeIters dims p :=
    directExcludeTrace_steps_le_maxRfeIters (h0 ▸ isRfeInvariant_init P) (fun k _ ↦ hsteps k)
  omega

private lemma directExcludeTerminal_incumbentVal_le_of_mem {P : MultilinearMINLP n dims m p}
    {st : RfeState n dims p} (hinv : IsRfeInvariant P st) (hterm : IsDirectExcludeTerminal P st)
    {ξ : ∀ j : Fin n, Fin (dims j + 1) → ℝ} {y : Fin p → ℝ}
    (hfeas : (ξ, y) ∈ P.minlpFeasibleSet) :
    P.incumbentVal st.incumbent ≤ (P.interpObj (prodWeights ξ) y : EReal) := by
  have hinc_inv := (isRfeInvariant_iff.mp hinv).2.2
  by_cases hex : ∃ c ∈ st.cuts, (ξ, y) ∈ P.fixedMinlpSet c.1 c.2
  · rcases hex with ⟨c, hc, hmem_fix⟩
    cases hinc : st.incumbent with
    | none =>
      rw [hinc] at hinc_inv; rw [hinc_inv c hc] at hmem_fix; exact False.elim hmem_fix
    | some q_star =>
      rw [hinc] at hinc_inv; rw [P.incumbentVal_some]
      exact EReal.coe_le_coe_iff.mpr (hinc_inv.2 c hc (ξ, y) hmem_fix)
  · push Not at hex
    have hexcl : (ξ, prodWeights ξ, y) ∈ P.excludedMilpSet st.cuts :=
      P.mem_excludedMilpSet_prodWeights_of_not_mem_fixedMinlpSet hfeas hex
    exact le_trans (isDirectExcludeTerminal_iff.mp hterm) (erealInf_le hexcl)

/-- Terminal infeasibility and global optimality guarantees for the direct ceiling-set exclusion
variant. -/
theorem directExcludeTerminal_optimal_isMinOn {P : MultilinearMINLP n dims m p}
    {st : RfeState n dims p} (hinv : IsRfeInvariant P st) (hterm : IsDirectExcludeTerminal P st) :
    (st.toOutcome = .infeasible ↔ P.minlpFeasibleSet = ∅) ∧ st.toOutcome ≠ .unbounded ∧
      (∀ ξ y, st.toOutcome = .optimal ξ y → P.MinlpFeasible ξ y ∧
        IsMinOn (fun q ↦ P.interpObj (prodWeights q.1) q.2) P.minlpFeasibleSet (ξ, y) ∧
        (P.interpObj (prodWeights ξ) y : EReal) = P.erealMinlpOpt) := by
  rcases outcome_spec_of_incumbentVal_le hinv
    (directExcludeTerminal_incumbentVal_le_of_mem hinv hterm) with ⟨hinf, hopt⟩
  exact ⟨hinf, st.toOutcome_ne_unbounded, hopt⟩

end DirectExclusion

/-! ### 4. End-to-end RFE global maximization for offshore oil production -/

/-- Solves the multilinearly interpolated offshore oil production model globally via `rfeResult`
applied to `net.toMultilinearMINLP grids`, decoding an optimal solution into `OilState nW nM`. -/
noncomputable def solveOilProductionRfe {nW nM : ℕ} {dimsField : Fin 11 → OilComp nW nM → ℕ}
    (net : OilNetwork nW nM) (grids : OilGrid nW nM dimsField) : Option (OilState nW nM) :=
  match rfeResult (net.toMultilinearMINLP grids) (net.isClosed_X_toMultilinearMINLP grids) with
  | .infeasible | .unbounded => none
  | .optimal ξ y => some (decodeOilState ((net.toMultilinearMINLP grids).coordOfWeights ξ) y)

/-- Definitional equality for `solveOilProductionRfe`. -/
lemma solveOilProductionRfe_def {nW nM : ℕ} {dimsField : Fin 11 → OilComp nW nM → ℕ}
    (net : OilNetwork nW nM) (grids : OilGrid nW nM dimsField) : solveOilProductionRfe net grids =
      match rfeResult (net.toMultilinearMINLP grids)
        (net.isClosed_X_toMultilinearMINLP grids) with
      | .infeasible | .unbounded => none
      | .optimal ξ y =>
          some (decodeOilState ((net.toMultilinearMINLP grids).coordOfWeights ξ) y) := by rfl

/-- **Global maximization specification for `solveOilProductionRfe`**: returns `none` if and only
if no `OilState` satisfies `OilInterpFeasible net grids`, and whenever it returns `some s_star`,
`s_star` satisfies `OilInterpFeasible net grids s_star` and maximizes `totalOilProd` over all
interpolated-VLP feasible network states. -/
theorem solveOilProductionRfe_spec {nW nM : ℕ} {dimsField : Fin 11 → OilComp nW nM → ℕ}
    (net : OilNetwork nW nM) (grids : OilGrid nW nM dimsField) :
    (solveOilProductionRfe net grids = none ↔
      {s : OilState nW nM | OilInterpFeasible net grids s} = ∅) ∧
      ∀ s_star : OilState nW nM, solveOilProductionRfe net grids = some s_star →
        OilInterpFeasible net grids s_star ∧ ∀ s : OilState nW nM,
          OilInterpFeasible net grids s → totalOilProd s ≤ totalOilProd s_star := by
  let P := net.toMultilinearMINLP grids
  let hX := net.isClosed_X_toMultilinearMINLP grids
  rcases rfeResult_terminates_and_optimal P hX with ⟨hinf, hne_unb, hopt⟩
  have decode_roundtrip (x : Fin (11 * (nW + nM)) → ℝ) (y : Fin ((nW + nM) + nW) → ℝ) :
      (encodeCont (decodeOilState x y), encodeBin (decodeOilState x y)) = (x, y) := by
    simpa only [oilStateEquiv_apply, oilStateEquiv_symm_apply] using
      (oilStateEquiv nW nM).apply_symm_apply (x, y)
  refine ⟨?_, fun s_star hsome ↦ ?_⟩
  · rw [solveOilProductionRfe_def]
    change (match rfeResult P hX with
      | .infeasible | .unbounded => (none : Option (OilState nW nM))
      | .optimal ξ y => some (decodeOilState (P.coordOfWeights ξ) y)) = none ↔
      {s : OilState nW nM | OilInterpFeasible net grids s} = ∅
    have hnone_iff : (match rfeResult P hX with
          | .infeasible | .unbounded => (none : Option (OilState nW nM))
          | .optimal ξ y => some (decodeOilState (P.coordOfWeights ξ) y)) = none ↔
          rfeResult P hX = .infeasible := by
      cases hout : rfeResult P hX with
      | infeasible => simp
      | unbounded => exact False.elim (hne_unb hout)
      | optimal ξ y => simp
    rw [hnone_iff, hinf]
    refine ⟨fun hempty ↦ Set.eq_empty_iff_forall_notMem.mpr fun s hs ↦ ?_,
      fun hempty ↦ Set.eq_empty_iff_forall_notMem.mpr fun ⟨ξ, y⟩ hminlp ↦ ?_⟩
    · have horig := P.mem_origBoxFeasibleSet_iff.mp
        ((net.oilInterpFeasible_iff_mem_origBoxFeasibleSet grids s).mp hs)
      have hmem_w : (P.weightsOfCoord (encodeCont s), encodeBin s) ∈ P.minlpFeasibleSet :=
        (P.mem_minlpFeasibleSet_iff (q := (P.weightsOfCoord (encodeCont s), encodeBin s))).mpr
          (horig.2.minlpFeasible_weightsOfCoord horig.1).1
      rw [hempty] at hmem_w; exact hmem_w
    · have hmem_orig : (P.coordOfWeights ξ, y) ∈ P.origBoxFeasibleSet :=
        P.mem_origBoxFeasibleSet_iff.mpr
          (P.mem_minlpFeasibleSet_iff.mp hminlp).origFeasible_coordOfWeights
      rw [← decode_roundtrip (P.coordOfWeights ξ) y] at hmem_orig
      have hs : decodeOilState (P.coordOfWeights ξ) y ∈
          {s : OilState nW nM | OilInterpFeasible net grids s} :=
        (net.oilInterpFeasible_iff_mem_origBoxFeasibleSet grids _).mpr hmem_orig
      rw [hempty] at hs; exact hs
  · rw [solveOilProductionRfe_def] at hsome
    change (match rfeResult P hX with
      | .infeasible | .unbounded => (none : Option (OilState nW nM))
      | .optimal ξ y => some (decodeOilState (P.coordOfWeights ξ) y)) = some s_star at hsome
    cases hout : rfeResult P hX with
    | infeasible => rw [hout] at hsome; cases hsome
    | unbounded => exact False.elim (hne_unb hout)
    | optimal ξ y =>
      rw [hout] at hsome; injection hsome with hs_eq; subst hs_eq
      rcases hopt ξ y hout with ⟨hminlp, hmin, _⟩
      have hmem_orig : (P.coordOfWeights ξ, y) ∈ P.origBoxFeasibleSet :=
        P.mem_origBoxFeasibleSet_iff.mpr hminlp.origFeasible_coordOfWeights
      have hrt := decode_roundtrip (P.coordOfWeights ξ) y
      have hfeas_star : OilInterpFeasible net grids (decodeOilState (P.coordOfWeights ξ) y) :=
        (net.oilInterpFeasible_iff_mem_origBoxFeasibleSet grids _).mpr (hrt.symm ▸ hmem_orig)
      have hobj_star : P.interpObj (prodWeights ξ) y =
          -totalOilProd (decodeOilState (P.coordOfWeights ξ) y) := by
        have h1 := hminlp.interpObj_eq_origObj
        have h2 := net.origObj_encode_eq_neg_totalOilProd grids hfeas_star
        rcases Prod.mk.inj hrt with ⟨hx, hy⟩; rw [hx, hy] at h2; exact h1.trans h2
      refine ⟨hfeas_star, fun s hs ↦ ?_⟩
      have horig_s := P.mem_origBoxFeasibleSet_iff.mp
        ((net.oilInterpFeasible_iff_mem_origBoxFeasibleSet grids s).mp hs)
      rcases horig_s.2.minlpFeasible_weightsOfCoord horig_s.1 with ⟨hminlp_s, hobj_s⟩
      have hle := hmin ((P.mem_minlpFeasibleSet_iff
        (q := (P.weightsOfCoord (encodeCont s), encodeBin s))).mpr hminlp_s)
      change P.interpObj (prodWeights ξ) y ≤
        P.interpObj (prodWeights (P.weightsOfCoord (encodeCont s))) (encodeBin s) at hle
      rw [hobj_star, hobj_s, net.origObj_encode_eq_neg_totalOilProd grids hs] at hle
      linarith

/-- Non-degenerate instantiation of `solveOilProductionRfe` on the two-well, one-manifold offshore
platform `sampleOilNetwork` / `sampleOilGrid`, certifying global oil production maximization with
optimal total oil rate at least `24`. -/
theorem solveOilProductionRfe_sample :
    ∃ s_star : OilState 2 1,
      solveOilProductionRfe sampleOilNetwork sampleOilGrid = some s_star ∧
      OilInterpFeasible sampleOilNetwork sampleOilGrid s_star ∧ 24 ≤ totalOilProd s_star ∧
      ∀ s : OilState 2 1, OilInterpFeasible sampleOilNetwork sampleOilGrid s →
        totalOilProd s ≤ totalOilProd s_star := by
  rcases sampleOilState_feasible with ⟨_, hfeas_sample, hprod_sample, _⟩
  rcases solveOilProductionRfe_spec sampleOilNetwork sampleOilGrid with ⟨hnone_iff, hsome_spec⟩
  cases hres : solveOilProductionRfe sampleOilNetwork sampleOilGrid with
  | none =>
    have hempty := hnone_iff.mp hres
    have hmem : sampleOilState ∈
        {s : OilState 2 1 | OilInterpFeasible sampleOilNetwork sampleOilGrid s} := hfeas_sample
    rw [hempty] at hmem; exact False.elim hmem
  | some s_star =>
    rcases hsome_spec s_star hres with ⟨hfeas_star, hmax_star⟩
    exact ⟨s_star, rfl, hfeas_star,
      by linarith [hmax_star sampleOilState hfeas_sample], hmax_star⟩

attribute [nolint defsWithUnderscore]
  RfeState.incumbent RfeState.cuts RfeState.init RfeState.toOutcome IsRfeTerminal
  IsValidRfeStep IsRfeInvariant maxRfeIters rfeStep rfeRunAux rfeFinalState rfeResult
  openDomMINLP IsDirectExcludeTerminal IsDirectExcludeStep solveOilProductionRfe

end Papers.arxiv_2502_21249
