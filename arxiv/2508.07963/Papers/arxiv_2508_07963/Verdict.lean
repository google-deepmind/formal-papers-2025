module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Javier Esparza, Vincent Fischer, "Runtime
   Verification for LTL in Stochastic Systems", arXiv:2508.07963,
   https://arxiv.org/abs/2508.07963. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_07963.MaxLikelihood
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FinCases

/-!
# Qualitative Verdict and Zero-One Law (Theorem 3)

This module formalizes Section 3.2 of Esparza and Fischer, *Runtime Verification for LTL in
Stochastic Systems* (`arXiv:2508.07963`):

- The conditional satisfaction probability `condSatProb M φ interp π := Pr_M(L(φ) | Cone(π))`
  (`Definition 5`).
- **Theorem 3 (`thm_vermax`)**: For every closed valid product trace `π`, `condSatProb M_π φ π`
  is either `0` or `1` (`1` iff the unique BSCC of `G_π` is good), and equals `condSatProb M φ π`
  for every Markov chain `M` with maximum likelihood of generating `π`.
- The monitor verdict `verdict` (`Definition 6`: `tt`, `ff`, `inconclusive`), together with the
  finiteness of `inconclusive` verdicts along every run of a finite-state Markov chain
  (`main.tex:778`).

## Main definitions

- `Papers.arxiv_2508_07963.satEvent`, `Papers.arxiv_2508_07963.condSatProb`
- `Papers.arxiv_2508_07963.Verdict`, `Papers.arxiv_2508_07963.verdict`

## Main results

- `Papers.arxiv_2508_07963.condSatProb_eq_ite_of_unique_bscc`
- `Papers.arxiv_2508_07963.thm_vermax_induced`, `thm_vermax_eq_of_max_likelihood`, `thm_vermax`
- `Papers.arxiv_2508_07963.eventually_verdict_ne_inconclusive`

## References

- J. Esparza, V. Fischer, *Runtime Verification for LTL in Stochastic Systems*,
  `arXiv:2508.07963`, Section 3.2, Theorem 3.
-/

public section

open Filter MeasureTheory

namespace Papers.arxiv_2508_07963

section CondSatProb

variable {Q AP S : Type*}

/-- The event of infinite product runs `ρ : ℕ → Q × S` whose state projection satisfies `φ`. -/
def satEvent (φ : LTLFormula AP) (interp : AP → Set S) : Set (ℕ → Q × S) :=
  { ρ | φ.Sat interp (fun k => (ρ k).2) }

/-- Conditional satisfaction probability `Pr_M(L(φ) | Cone(π))` (`main.tex:716`). -/
noncomputable def condSatProb (M : FinMarkovChain (Q × S)) (φ : LTLFormula AP)
    (interp : AP → Set S) (π : FinTrace (Q × S)) : ℝ :=
  M.condProb (satEvent φ interp) π

/-- When `A` recognizes `φ.language interp`, `satEvent φ interp` coincides with DRA acceptance. -/
theorem satEvent_eq_acceptsTrace {A : DRA Q (Set AP)} {φ : LTLFormula AP}
    {interp : AP → Set S} (hlang : A.traceLanguage interp = φ.language interp) :
    (satEvent (Q := Q) φ interp) = {ρ : ℕ → Q × S | A.AcceptsTrace interp (fun k => (ρ k).2)} := by
  ext ρ
  have hmem := Set.ext_iff.mp hlang (fun k => (ρ k).2)
  simpa [satEvent] using hmem.symm

/-- Measurability of `satEvent φ interp` whenever `φ` is recognized by a finite-state DRA `A`. -/
theorem measurableSet_satEvent [Finite Q] {A : DRA Q (Set AP)} {φ : LTLFormula AP}
    {interp : AP → Set S} (hlang : A.traceLanguage interp = φ.language interp) :
    MeasurableSet[pathMeasurableSpace (Q × S)] (satEvent (Q := Q) φ interp) := by
  rw [satEvent_eq_acceptsTrace hlang]
  exact A.measurableSet_acceptsTrace interp

/-- On `π.cone` for a valid product trace `π`, `satEvent φ interp` depends only on the shifted
suffix via `A.withStart π.last.1`. -/
theorem mem_satEvent_iff_shift_of_mem_cone {A : DRA Q (Set AP)} {φ : LTLFormula AP}
    {interp : AP → Set S} (hlang : A.traceLanguage interp = φ.language interp)
    {π : FinTrace (Q × S)} (hprod : A.IsProductTrace interp π)
    {ρ : ℕ → Q × S} (hρ : ρ ∈ π.cone) :
    ρ ∈ satEvent φ interp ↔
      (A.withStart π.last.1).AcceptsTrace interp (fun k => (ρ (π.len + k)).2) := by
  rw [satEvent_eq_acceptsTrace hlang]
  change A.AcceptsTrace interp (fun k => (ρ k).2) ↔ _
  rw [DRA.acceptsTrace_iff, DRA.acceptsTrace_iff,
    A.accepts_drop_iff (LTLFormula.traceWord interp (fun k => (ρ k).2)) π.len,
    A.run_eq_last_of_mem_cone hprod hρ, LTLFormula.traceWord_drop]
  have hshift : (fun i => (ρ (i + π.len)).2) = (fun k => (ρ (π.len + k)).2) := by
    funext k; rw [Nat.add_comm]
  rw [hshift]

/-- Expressing `condSatProb` as a future acceptance probability from `π.last` when
`L(M | π) > 0`. -/
theorem condSatProb_eq_pathMeasureFrom [Finite Q]
    {A : DRA Q (Set AP)} {φ : LTLFormula AP} {interp : AP → Set S}
    (hlang : A.traceLanguage interp = φ.language interp)
    {M : FinMarkovChain (Q × S)} {π : FinTrace (Q × S)}
    (hprod : A.IsProductTrace interp π) (hpos : 0 < M.likelihood π) :
    condSatProb M φ interp π =
      (M.pathMeasureFrom π.last
        ((M.states_subset_of_likelihood_pos hpos).1 π.last_mem_states)
        {ρ' | (A.withStart π.last.1).AcceptsTrace interp (fun k => (ρ' k).2)}).toReal :=
  M.condProb_eq_pathMeasureFrom π
    (measurableSet_satEvent hlang)
    ((A.withStart π.last.1).measurableSet_acceptsTrace interp)
    (fun _ hρ => mem_satEvent_iff_shift_of_mem_cone hlang hprod hρ)
    hpos

/-- If `M` is product-compatible, `L(M | π) > 0`, and `B` is the unique BSCC of `M` reachable
from `π.last`, then `condSatProb M φ interp π` is `1` if `B` is good and `0` otherwise. -/
theorem condSatProb_eq_ite_of_unique_bscc [Finite Q]
    {A : DRA Q (Set AP)} {φ : LTLFormula AP} {interp : AP → Set S}
    (hlang : A.traceLanguage interp = φ.language interp)
    {M : FinMarkovChain (Q × S)} (hcompat : A.IsProductCompatible interp M)
    {π : FinTrace (Q × S)} (hprod : A.IsProductTrace interp π) (hpos : 0 < M.likelihood π)
    {B : Set (Q × S)} [Decidable (A.IsGoodSCC B)]
    (huniq : ∀ B', M.IsBSCC B' → (∃ r ∈ B', DigraphReaches M.supportDigraph π.last r) → B' = B) :
    condSatProb M φ interp π = if A.IsGoodSCC B then 1 else 0 := by
  rw [condSatProb_eq_pathMeasureFrom hlang hprod hpos]
  rw [A.pathMeasureFrom_acceptsTrace_eq_ite hcompat _ huniq]
  split_ifs <;> simp

/-- If `M` is product-compatible, `L(M | π) > 0`, and `π.uniqueBSCC` is also a BSCC of `M`,
then `condSatProb M φ interp π` equals `1` if `π.uniqueBSCC` is good and `0` otherwise. -/
theorem condSatProb_eq_ite_of_bscc [Finite Q]
    {A : DRA Q (Set AP)} {φ : LTLFormula AP} {interp : AP → Set S}
    (hlang : A.traceLanguage interp = φ.language interp)
    {M : FinMarkovChain (Q × S)} (hcompat : A.IsProductCompatible interp M)
    {π : FinTrace (Q × S)} (hprod : A.IsProductTrace interp π) (hpos : 0 < M.likelihood π)
    (hB : M.IsBSCC π.uniqueBSCC) [Decidable (A.IsGoodSCC π.uniqueBSCC)] :
    condSatProb M φ interp π = if A.IsGoodSCC π.uniqueBSCC then 1 else 0 := by
  refine condSatProb_eq_ite_of_unique_bscc hlang hcompat hprod hpos fun B' hB' hreach => ?_
  obtain ⟨r, hrB', hr⟩ := hreach
  have hB1 := (FinMarkovChain.isBSCC_iff M _).mp hB |>.1
  have hB'1 := (FinMarkovChain.isBSCC_iff M _).mp hB' |>.1
  have hB'scc := (digraphIsBSCC_iff.mp hB'1).1
  exact (digraphIsBSCC_eq_of_sccLE hB1 hB'scc
    (digraphSccLE_iff.mpr ⟨π.last, π.last_mem_uniqueBSCC, r, hrB', hr⟩)).symm

/-- **Theorem 3, Part 1 (`thm:vermax`)**: For every closed valid product trace `π`,
`condSatProb M_π φ π` equals `1` if `π.uniqueBSCC` is good and `0` otherwise. -/
theorem thm_vermax_induced [Finite Q]
    {A : DRA Q (Set AP)} {φ : LTLFormula AP} {interp : AP → Set S}
    (hlang : A.traceLanguage interp = φ.language interp)
    {π : FinTrace (Q × S)} (hclosed : π.IsClosed) (hprod : A.IsProductTrace interp π)
    [Decidable (A.IsGoodSCC π.uniqueBSCC)] :
    condSatProb (inducedChain π hclosed) φ interp π =
      if A.IsGoodSCC π.uniqueBSCC then 1 else 0 := by
  have hB : (inducedChain π hclosed).IsBSCC π.uniqueBSCC := by
    rw [FinMarkovChain.isBSCC_iff]
    refine ⟨?_, ?_⟩
    · rw [inducedChain_supportDigraph]
      exact π.lem_onebscc_unique.1.isBSCC
    · rw [inducedChain_states]
      intro r hr
      exact π.mem_states_of_mem_uniqueBSCC hr
  exact condSatProb_eq_ite_of_bscc hlang (inducedChain_isProductCompatible hclosed hprod) hprod
    (inducedChain_likelihood_pos π hclosed) hB

/-- **Theorem 3, Part 2 (`thm:vermax`)**: Every finite-state Markov chain `M` with maximum
likelihood of generating a closed valid product trace `π` has the same conditional satisfaction
probability `condSatProb M φ π = condSatProb M_π φ π`. -/
theorem thm_vermax_eq_of_max_likelihood [Finite Q]
    {A : DRA Q (Set AP)} {φ : LTLFormula AP} {interp : AP → Set S}
    (hlang : A.traceLanguage interp = φ.language interp)
    {π : FinTrace (Q × S)} (hclosed : π.IsClosed) (hprod : A.IsProductTrace interp π)
    {M : FinMarkovChain (Q × S)}
    (hmax : ∀ M' : FinMarkovChain (Q × S), M'.likelihood π ≤ M.likelihood π) :
    condSatProb (inducedChain π hclosed) φ interp π = condSatProb M φ interp π := by
  obtain ⟨hinit, hrest⟩ := (thm_mlk π hclosed M).mp hmax
  have hpos_ind := inducedChain_likelihood_pos π hclosed
  have hpos_M : 0 < M.likelihood π := lt_of_lt_of_le hpos_ind (hmax (inducedChain π hclosed))
  rw [condSatProb_eq_pathMeasureFrom hlang hprod hpos_ind,
    condSatProb_eq_pathMeasureFrom hlang hprod hpos_M]
  have hreach_last : DigraphReaches M.supportDigraph π.first π.last := by
    have hmem : π.last ∈ (M.restrictReachable π.first hinit).states := by
      rw [hrest, inducedChain_states]; exact π.last_mem_states
    exact (M.mem_restrictReachable_states_iff hinit).mp hmem
  have hmeas_eq := M.pathMeasureFrom_restrictReachable_eq hinit hreach_last
  have hrest_meas : ∀ (M₁ M₂ : FinMarkovChain (Q × S)) (hM : M₁ = M₂)
      (hs₁ : π.last ∈ M₁.states) (hs₂ : π.last ∈ M₂.states),
      M₁.pathMeasureFrom π.last hs₁ = M₂.pathMeasureFrom π.last hs₂ := by
    rintro M₁ _ rfl _ _; rfl
  congr 1
  symm
  rw [hmeas_eq, hrest_meas _ _ hrest]

/-- **Theorem 3 (`thm:vermax`, `main.tex:741-752`)**: For every finite closed valid product trace
`π`, `condSatProb M_π φ π` is either `0` or `1`, and equals `condSatProb M φ π` for every
finite-state Markov chain `M` with maximum likelihood of generating `π`. -/
theorem thm_vermax [Finite Q]
    {A : DRA Q (Set AP)} {φ : LTLFormula AP} {interp : AP → Set S}
    (hlang : A.traceLanguage interp = φ.language interp)
    {π : FinTrace (Q × S)} (hclosed : π.IsClosed) (hprod : A.IsProductTrace interp π) :
    (condSatProb (inducedChain π hclosed) φ interp π = 0 ∨
      condSatProb (inducedChain π hclosed) φ interp π = 1) ∧
    (∀ M : FinMarkovChain (Q × S),
      (∀ M' : FinMarkovChain (Q × S), M'.likelihood π ≤ M.likelihood π) →
        condSatProb (inducedChain π hclosed) φ interp π = condSatProb M φ interp π) := by
  classical
  refine ⟨?_, fun M hmax => thm_vermax_eq_of_max_likelihood hlang hclosed hprod hmax⟩
  rw [thm_vermax_induced hlang hclosed hprod]
  split_ifs <;> simp

end CondSatProb

/-! ### Monitor Verdicts (Definition `def:verdict`) -/

/-- The three-valued verdict emitted by the monitor (`Definition 6`, `main.tex:763`). -/
inductive Verdict : Type
  | tt
  | ff
  | inconclusive
  deriving DecidableEq, Repr

section MonitorVerdict

variable {Q AP S : Type*}

/-- A state cannot be both universal and empty when the state universe `S` is nonempty. -/
theorem not_isUniversalState_and_isEmptyState [Nonempty S]
    (A : DRA Q (Set AP)) (interp : AP → Set S) (q : Q) :
    ¬ (A.IsUniversalState interp q ∧ A.IsEmptyState interp q) := by
  rintro ⟨huniv, hempty⟩
  obtain ⟨s₀⟩ := ‹Nonempty S›
  exact A.not_acceptsTrace_of_isEmptyState hempty (fun _ : ℕ => s₀)
    (A.acceptsTrace_of_isUniversalState huniv (fun _ : ℕ => s₀))

/-- The monitor's qualitative verdict `ν(π) ∈ {tt, ff, inconclusive}` (`Definition 6`,
`main.tex:761-776`). -/
noncomputable def verdict (A : DRA Q (Set AP)) (φ : LTLFormula AP)
    (interp : AP → Set S) (π : FinTrace (Q × S)) : Verdict := by
  classical
  exact
    if A.IsUniversalState interp π.last.1 then .tt
    else if A.IsEmptyState interp π.last.1 then .ff
    else if hclosed : π.IsClosed then
      if condSatProb (inducedChain π hclosed) φ interp π = 1 then .tt else .ff
    else .inconclusive

/-- Verdict is `tt` when `π` ends in a universal DRA state. -/
theorem verdict_eq_tt_of_universal (A : DRA Q (Set AP)) (φ : LTLFormula AP)
    (interp : AP → Set S) {π : FinTrace (Q × S)}
    (huniv : A.IsUniversalState interp π.last.1) :
    verdict A φ interp π = .tt := by
  classical
  simp [verdict, huniv]

/-- Verdict is `ff` when `π` ends in an empty DRA state. -/
theorem verdict_eq_ff_of_empty (A : DRA Q (Set AP)) (φ : LTLFormula AP)
    (interp : AP → Set S) {π : FinTrace (Q × S)}
    (hempty : A.IsEmptyState interp π.last.1) :
    verdict A φ interp π = .ff := by
  classical
  have _ : Nonempty S := ⟨π.last.2⟩
  have hnu : ¬ A.IsUniversalState interp π.last.1 :=
    fun hu => not_isUniversalState_and_isEmptyState A interp π.last.1 ⟨hu, hempty⟩
  simp [verdict, hnu, hempty]

/-- Verdict is `inconclusive` when `π` is open and ends in a neither universal nor empty state. -/
theorem verdict_eq_inconclusive_of_open (A : DRA Q (Set AP)) (φ : LTLFormula AP)
    (interp : AP → Set S) {π : FinTrace (Q × S)}
    (hnu : ¬ A.IsUniversalState interp π.last.1)
    (hne : ¬ A.IsEmptyState interp π.last.1)
    (hopen : π.IsOpen) :
    verdict A φ interp π = .inconclusive := by
  classical
  have hnc : ¬ π.IsClosed := FinTrace.isOpen_iff.mp hopen
  simp [verdict, hnu, hne, hnc]

/-- For a closed valid product trace ending in a neither universal nor empty state, `verdict` is
`tt` iff the unique BSCC of `G_π` is good, and `ff` otherwise. -/
theorem verdict_closed_eq_ite [Finite Q]
    {A : DRA Q (Set AP)} {φ : LTLFormula AP} {interp : AP → Set S}
    (hlang : A.traceLanguage interp = φ.language interp)
    {π : FinTrace (Q × S)} (hclosed : π.IsClosed) (hprod : A.IsProductTrace interp π)
    (hnu : ¬ A.IsUniversalState interp π.last.1)
    (hne : ¬ A.IsEmptyState interp π.last.1)
    [Decidable (A.IsGoodSCC π.uniqueBSCC)] :
    verdict A φ interp π = if A.IsGoodSCC π.uniqueBSCC then .tt else .ff := by
  classical
  simp only [verdict, hnu, hne, hclosed, ↓reduceIte, ↓reduceDIte]
  rw [thm_vermax_induced hlang hclosed hprod]
  by_cases hgood : A.IsGoodSCC π.uniqueBSCC <;> simp [hgood]

/-- For every closed trace, the verdict is never `inconclusive`. -/
theorem verdict_ne_inconclusive_of_closed (A : DRA Q (Set AP)) (φ : LTLFormula AP)
    (interp : AP → Set S) {π : FinTrace (Q × S)} (hclosed : π.IsClosed) :
    verdict A φ interp π ≠ .inconclusive := by
  classical
  simp only [verdict]
  split_ifs <;> simp

/-- Along any infinite run staying inside a finite state set `F`, only finitely many prefixes
receive the verdict `inconclusive` (`main.tex:778`). -/
theorem eventually_verdict_ne_inconclusive (A : DRA Q (Set AP)) (φ : LTLFormula AP)
    (interp : AP → Set S) {ρ : ℕ → Q × S} {F : Finset (Q × S)} (hF : ∀ k, ρ k ∈ F) :
    ∀ᶠ n in atTop, verdict A φ interp (FinTrace.prefixOf ρ n) ≠ .inconclusive := by
  filter_upwards [FinTrace.eventually_isClosed_prefixOf hF] with n hclosed
  exact verdict_ne_inconclusive_of_closed A φ interp hclosed

end MonitorVerdict

/-! ### Counterexample to Literal Product-Restricted Version of Theorem 3 Part 2 -/

section Theorem3Counterexample

/-- **Counterexample to literal `ℳ`-restricted Theorem 3 Part 2 (`thm:vermax`,
`main.tex:741-752`)**: Using the 2-state DRA `A` for `F G P` from Figure 1 and base space
`Fin 3` (`P = {0, 1}`), there exist a closed valid product trace `π` and a product chain
`M_wit.product A interp` with `HasMinProb (1 / 2)` generating `π` with positive likelihood, such
that `condSatProb M_π φ interp π = 1`, yet EVERY product chain `M = M_base.product A interp`
with `M_base.HasMinProb (1 / 2)` maximizing `M.likelihood π` over `ℳ` satisfies
`condSatProb M φ interp π = 0 ≠ 1`. -/
theorem vermax_counterexample_product :
    let φ : LTLFormula Unit := LTLFormula.eventually () (LTLFormula.always () (LTLFormula.atom ()))
    let A : DRA Bool (Set Unit) :=
      { start := false
        tr := fun _ l => @decide (() ∈ l) (Classical.propDecidable _)
        accept := {({true}, {false})} }
    let interp : Unit → Set (Fin 3) := fun _ => {0, 1}
    ∃ (π : FinTrace (Bool × Fin 3)) (hclosed : π.IsClosed),
      A.traceLanguage interp = φ.language interp ∧
      A.IsProductTrace interp π ∧
      condSatProb (inducedChain π hclosed) φ interp π = 1 ∧
      (∃ M_wit : FinMarkovChain (Fin 3),
        M_wit.HasMinProb (1 / 2 : ℝ) ∧ 0 < (M_wit.product A interp).likelihood π) ∧
      (∀ M_base : FinMarkovChain (Fin 3),
        M_base.HasMinProb (1 / 2 : ℝ) →
        (∀ M_base' : FinMarkovChain (Fin 3), M_base'.HasMinProb (1 / 2 : ℝ) →
          (M_base'.product A interp).likelihood π ≤ (M_base.product A interp).likelihood π) →
        condSatProb (M_base.product A interp) φ interp π = 0) := by
  classical
  intro φ A interp
  let seq : Fin 6 → Bool × Fin 3 :=
    ![(false, 0), (true, 2), (false, 1), (true, 0), (true, 1), (true, 0)]
  let π : FinTrace (Bool × Fin 3) := ⟨5, seq⟩
  have hclosed : π.IsClosed := FinTrace.isClosed_iff.mpr ⟨⟨3, by simp [π]⟩, rfl⟩
  have hprod : A.IsProductTrace interp π := by
    rw [DRA.isProductTrace_iff]
    refine ⟨rfl, fun i => ?_⟩
    fin_cases i <;> simp [π, seq, A, interp, LTLFormula.mem_labelOf]
  have hlang : A.traceLanguage interp = φ.language interp := by
    ext ρ
    simp only [DRA.mem_traceLanguage, LTLFormula.mem_language]
    rw [DRA.acceptsTrace_iff, DRA.accepts_iff, LTLFormula.sat_eventually]
    have hacc : A.accept = {({true}, {false})} := rfl
    have hrun_succ : ∀ n, A.run (LTLFormula.traceWord interp ρ) (n + 1) = true ↔
        ρ n ∈ interp () := by
      intro n
      rw [A.run_succ, LTLFormula.traceWord_apply]
      change decide (() ∈ LTLFormula.labelOf interp (ρ n)) = true ↔ _
      rw [decide_eq_true_iff, LTLFormula.mem_labelOf]
    simp only [hacc, Set.mem_singleton_iff, exists_eq_left, Filter.frequently_atTop,
      Filter.eventually_atTop, LTLFormula.sat_always, LTLFormula.sat_atom, zero_add]
    constructor
    · rintro ⟨_, N, hN⟩
      refine ⟨N, fun k => ?_⟩
      have hne : A.run (LTLFormula.traceWord interp ρ) (k + N + 1) ≠ false :=
        hN (k + N + 1) (by omega)
      have htrue : A.run (LTLFormula.traceWord interp ρ) (k + N + 1) = true := by
        cases hv : A.run (LTLFormula.traceWord interp ρ) (k + N + 1)
        · exact absurd hv hne
        · rfl
      exact (hrun_succ (k + N)).mp htrue
    · rintro ⟨N, hN⟩
      refine ⟨fun M => ⟨max M (N + 1), le_max_left _ _, ?_⟩, N + 1, fun m hm => ?_⟩
      · have hmem : ρ (max M (N + 1) - 1) ∈ interp () := by
          have := hN (max M (N + 1) - 1 - N)
          rwa [show max M (N + 1) - 1 - N + N = max M (N + 1) - 1 by omega] at this
        have hr := (hrun_succ (max M (N + 1) - 1)).mpr hmem
        rwa [show max M (N + 1) - 1 + 1 = max M (N + 1) by omega] at hr
      · have hmem : ρ (m - 1) ∈ interp () := by
          have := hN (m - 1 - N)
          rwa [show m - 1 - N + N = m - 1 by omega] at this
        have hr := (hrun_succ (m - 1)).mpr hmem
        rw [show m - 1 + 1 = m by omega] at hr
        rw [hr]
        decide
  have hB_pi : π.uniqueBSCC = {(true, (0 : Fin 3)), (true, 1)} := by
    ext r
    rw [FinTrace.mem_uniqueBSCC_iff]
    have h01 : π.traceDigraph.Adj (true, (0 : Fin 3)) (true, 1) :=
      FinTrace.traceDigraph_adj_iff.mpr ⟨⟨3, by simp [π]⟩, rfl, rfl⟩
    have h10 : π.traceDigraph.Adj (true, (1 : Fin 3)) (true, 0) :=
      FinTrace.traceDigraph_adj_iff.mpr ⟨⟨4, by simp [π]⟩, rfl, rfl⟩
    have hlast : π.last = (true, (0 : Fin 3)) := rfl
    rw [hlast]
    constructor
    · rintro ⟨hr, _⟩
      have hcl : ∀ u ∈ ({(true, (0 : Fin 3)), (true, 1)} : Set _),
          ∀ v, π.traceDigraph.Adj u v → v ∈ ({(true, (0 : Fin 3)), (true, 1)} : Set _) := by
        intro u hu v hadj
        rw [FinTrace.traceDigraph_adj_iff] at hadj
        obtain ⟨i, hi1, hi2⟩ := hadj
        rcases hu with rfl | rfl <;> fin_cases i <;> simp [π, seq] at hi1 <;> simp [← hi2, π, seq]
      exact digraphReaches_induction (by simp) (fun _ hadj ih => hcl _ ih _ hadj) hr
    · intro hr
      rcases hr with rfl | rfl
      · exact ⟨digraphReaches_refl _ _, digraphReaches_refl _ _⟩
      · exact ⟨digraphReaches_single h01, digraphReaches_single h10⟩
  have hcond_pi : condSatProb (inducedChain π hclosed) φ interp π = 1 := by
    rw [thm_vermax_induced hlang hclosed hprod]
    have hgood : A.IsGoodSCC π.uniqueBSCC := by
      rw [DRA.isGoodSCC_iff, hB_pi]
      refine ⟨({true}, {false}), Set.mem_singleton _, ⟨(true, 0), by simp, rfl⟩, fun r hr => ?_⟩
      rcases hr with rfl | rfl <;> simp
    simp [hgood]
  let M_wit : FinMarkovChain (Fin 3) :=
    { states := Finset.univ
      trans := fun s t => match s, t with
        | 0, 1 => 1 / 2 | 0, 2 => 1 / 2
        | 1, 0 => 1
        | 2, 1 => 1
        | _, _ => 0
      init := fun s => if s = 0 then 1 else 0
      trans_nonneg := fun s t => by fin_cases s <;> fin_cases t <;> norm_num
      trans_eq_zero_of_not_mem := fun _ _ h => by simp at h
      trans_sum_eq_one := fun s _ => by
        simp only [Fin.sum_univ_three]
        fin_cases s <;> norm_num
      init_nonneg := fun s => by fin_cases s <;> norm_num
      init_eq_zero_of_not_mem := fun _ h => by simp at h
      init_sum_eq_one := by simp }
  have hwit_min : M_wit.HasMinProb (1 / 2 : ℝ) := by
    rw [FinMarkovChain.hasMinProb_iff]
    intro s t hpos
    fin_cases s <;> fin_cases t <;> simp [M_wit] at hpos ⊢ <;> norm_num
  have hlik_eq : ∀ M_base : FinMarkovChain (Fin 3),
      (M_base.product A interp).likelihood π =
        M_base.init 0 * M_base.trans 0 2 * M_base.trans 2 1 *
          M_base.trans 1 0 * M_base.trans 0 1 * M_base.trans 1 0 := by
    intro M_base
    rw [FinMarkovChain.likelihood_eq, FinMarkovChain.product_init]
    simp only [Fin.prod_univ_five, FinMarkovChain.product_trans, FinTrace.first_mk, π, seq, A,
      interp, LTLFormula.mem_labelOf]
    simp; ring
  have hwit_lik : (M_wit.product A interp).likelihood π = 1 / 4 := by
    rw [hlik_eq]
    simp [M_wit]
    norm_num
  have hrow_sum : ∀ (M_base : FinMarkovChain (Fin 3)) (s : Fin 3),
      M_base.trans s 0 + M_base.trans s 1 + M_base.trans s 2 ≤ 1 := by
    intro M_base s
    by_cases hs : s ∈ M_base.states
    · have hsub : M_base.states ⊆ Finset.univ := Finset.subset_univ _
      have hsum : ∑ t ∈ M_base.states, M_base.trans s t = ∑ t : Fin 3, M_base.trans s t :=
        Finset.sum_subset hsub fun t _ ht => M_base.trans_eq_zero_of_not_mem s t (Or.inr ht)
      rw [M_base.trans_sum_eq_one s hs] at hsum
      have hfin : ∑ t : Fin 3, M_base.trans s t =
          M_base.trans s 0 + M_base.trans s 1 + M_base.trans s 2 := by
        simp [Fin.sum_univ_three, add_assoc]
      linarith
    · have hz : ∀ t, M_base.trans s t = 0 :=
        fun t => M_base.trans_eq_zero_of_not_mem s t (Or.inl hs)
      simp [hz]
  refine ⟨π, hclosed, hlang, hprod, hcond_pi, ⟨M_wit, hwit_min, by rw [hwit_lik]; norm_num⟩, ?_⟩
  intro M_base _ hmax
  have hge : 1 / 4 ≤ (M_base.product A interp).likelihood π := by
    simpa [hwit_lik] using hmax M_wit hwit_min
  have hlik_pos : 0 < (M_base.product A interp).likelihood π := by linarith
  have htrans_eq :
      M_base.trans 0 1 = 1 / 2 ∧ M_base.trans 0 2 = 1 / 2 ∧ M_base.trans 0 0 = 0 ∧
      M_base.trans 1 0 = 1 ∧ M_base.trans 1 1 = 0 ∧ M_base.trans 1 2 = 0 ∧
      M_base.trans 2 1 = 1 ∧ M_base.trans 2 0 = 0 ∧ M_base.trans 2 2 = 0 := by
    rw [hlik_eq] at hge
    have hi0 : 0 ≤ M_base.init 0 := M_base.init_nonneg 0
    have hi1 : M_base.init 0 ≤ 1 := M_base.init_le_one 0
    have h00_nn : 0 ≤ M_base.trans 0 0 := M_base.trans_nonneg 0 0
    have h01_nn : 0 ≤ M_base.trans 0 1 := M_base.trans_nonneg 0 1
    have h02_nn : 0 ≤ M_base.trans 0 2 := M_base.trans_nonneg 0 2
    have h10_nn : 0 ≤ M_base.trans 1 0 := M_base.trans_nonneg 1 0
    have h11_nn : 0 ≤ M_base.trans 1 1 := M_base.trans_nonneg 1 1
    have h12_nn : 0 ≤ M_base.trans 1 2 := M_base.trans_nonneg 1 2
    have h20_nn : 0 ≤ M_base.trans 2 0 := M_base.trans_nonneg 2 0
    have h21_nn : 0 ≤ M_base.trans 2 1 := M_base.trans_nonneg 2 1
    have h22_nn : 0 ≤ M_base.trans 2 2 := M_base.trans_nonneg 2 2
    have h10_le : M_base.trans 1 0 ≤ 1 := M_base.trans_le_one 1 0
    have h21_le : M_base.trans 2 1 ≤ 1 := M_base.trans_le_one 2 1
    have hsum0 := hrow_sum M_base 0
    have hsum1 := hrow_sum M_base 1
    have hsum2 := hrow_sum M_base 2
    have hsum01 : M_base.trans 0 1 + M_base.trans 0 2 ≤ 1 := by linarith
    have h0_21 : M_base.init 0 * M_base.trans 2 1 ≤ 1 :=
      (mul_le_mul_of_nonneg_left h21_le hi0).trans (by linarith)
    have h0_21_nn : 0 ≤ M_base.init 0 * M_base.trans 2 1 := mul_nonneg hi0 h21_nn
    have h123 : M_base.init 0 * M_base.trans 2 1 * M_base.trans 1 0 ≤ 1 :=
      (mul_le_mul_of_nonneg_left h10_le h0_21_nn).trans (by linarith)
    have h123_nn : 0 ≤ M_base.init 0 * M_base.trans 2 1 * M_base.trans 1 0 :=
      mul_nonneg h0_21_nn h10_nn
    have h12_le : M_base.init 0 * M_base.trans 2 1 * M_base.trans 1 0 * M_base.trans 1 0 ≤ 1 :=
      (mul_le_mul_of_nonneg_left h10_le h123_nn).trans (by linarith)
    have hrearr : M_base.init 0 * M_base.trans 0 2 * M_base.trans 2 1 *
        M_base.trans 1 0 * M_base.trans 0 1 * M_base.trans 1 0 =
        (M_base.init 0 * M_base.trans 2 1 * M_base.trans 1 0 * M_base.trans 1 0) *
        (M_base.trans 0 1 * M_base.trans 0 2) := by ring
    have hprod0_ge : 1 / 4 ≤ M_base.trans 0 1 * M_base.trans 0 2 := by
      by_contra hlt
      push Not at hlt
      have hmul : (M_base.init 0 * M_base.trans 2 1 * M_base.trans 1 0 * M_base.trans 1 0) *
          (M_base.trans 0 1 * M_base.trans 0 2) ≤ 1 * (M_base.trans 0 1 * M_base.trans 0 2) :=
        mul_le_mul_of_nonneg_right h12_le (mul_nonneg h01_nn h02_nn)
      rw [hrearr] at hge
      linarith
    have hsq0 : (M_base.trans 0 1 - M_base.trans 0 2) ^ 2 ≤ 0 := by
      have hsq1 : (M_base.trans 0 1 + M_base.trans 0 2) ^ 2 ≤ 1 ^ 2 :=
        pow_le_pow_left₀ (by linarith) hsum01 2
      linarith [show (M_base.trans 0 1 - M_base.trans 0 2) ^ 2 =
        (M_base.trans 0 1 + M_base.trans 0 2) ^ 2 -
          4 * (M_base.trans 0 1 * M_base.trans 0 2) by ring]
    have h01_eq_02 : M_base.trans 0 1 = M_base.trans 0 2 :=
      sub_eq_zero.mp (sq_eq_zero_iff.mp (le_antisymm hsq0 (sq_nonneg _)))
    have h01_val : M_base.trans 0 1 = 1 / 2 := by
      have hle_half : M_base.trans 0 1 ≤ 1 / 2 := by linarith
      have hge_half : 1 / 2 ≤ M_base.trans 0 1 := by
        by_contra hlt
        push Not at hlt
        have hlt_sq : M_base.trans 0 1 * M_base.trans 0 1 < (1 / 2) * (1 / 2) :=
          mul_lt_mul' (le_of_lt hlt) hlt h01_nn (by norm_num)
        rw [← h01_eq_02] at hprod0_ge
        linarith
      linarith
    have h02_val : M_base.trans 0 2 = 1 / 2 := by linarith
    have h00_val : M_base.trans 0 0 = 0 := by linarith
    have h12_eq1 : M_base.init 0 * M_base.trans 2 1 * M_base.trans 1 0 * M_base.trans 1 0 = 1 := by
      have hle1 : (M_base.init 0 * M_base.trans 2 1 * M_base.trans 1 0 * M_base.trans 1 0) *
          (1 / 4) ≥ 1 / 4 := by
        rw [hrearr, h01_val, h02_val] at hge
        norm_num at hge ⊢
        exact hge
      linarith
    have h10_val : M_base.trans 1 0 = 1 := by
      have hmul : (M_base.init 0 * M_base.trans 2 1 * M_base.trans 1 0) * M_base.trans 1 0 ≤
          1 * M_base.trans 1 0 := mul_le_mul_of_nonneg_right h123 h10_nn
      linarith
    have h21_val : M_base.trans 2 1 = 1 := by
      rw [h10_val, mul_one, mul_one] at h12_eq1
      have hmul : M_base.init 0 * M_base.trans 2 1 ≤ 1 * M_base.trans 2 1 :=
        mul_le_mul_of_nonneg_right hi1 h21_nn
      linarith
    refine ⟨h01_val, h02_val, h00_val, h10_val, by linarith, by linarith,
      h21_val, by linarith, by linarith⟩
  obtain ⟨h01, h02, h00, h10, h11, h12, h21, h20, h22⟩ := htrans_eq
  set M := M_base.product A interp
  set B : Set (Bool × Fin 3) := {(true, 0), (true, 1), (true, 2), (false, 1)}
  have hmem_states : ∀ s : Fin 3, s ∈ M_base.states := by
    intro s
    fin_cases s
    · by_contra hm; have := M_base.trans_eq_zero_of_not_mem 0 1 (Or.inl hm); linarith
    · by_contra hm; have := M_base.trans_eq_zero_of_not_mem 1 0 (Or.inl hm); linarith
    · by_contra hm; have := M_base.trans_eq_zero_of_not_mem 2 1 (Or.inl hm); linarith
  have hB_bscc : M.IsBSCC B := by
    rw [FinMarkovChain.isBSCC_iff]
    refine ⟨digraphIsBSCC_iff.mpr ⟨?_, ?_⟩, fun r _ => ?_⟩
    · rw [digraphIsSCC_iff]
      have e01 : M.supportDigraph.Adj (true, (0 : Fin 3)) (true, 1) := by
        rw [FinMarkovChain.supportDigraph_adj_iff, FinMarkovChain.product_trans]
        simp [A, interp, LTLFormula.mem_labelOf, h01]
      have e10 : M.supportDigraph.Adj (true, (1 : Fin 3)) (true, 0) := by
        rw [FinMarkovChain.supportDigraph_adj_iff, FinMarkovChain.product_trans]
        simp [A, interp, LTLFormula.mem_labelOf, h10]
      have e02 : M.supportDigraph.Adj (true, (0 : Fin 3)) (true, 2) := by
        rw [FinMarkovChain.supportDigraph_adj_iff, FinMarkovChain.product_trans]
        simp [A, interp, LTLFormula.mem_labelOf, h02]
      have e21 : M.supportDigraph.Adj (true, (2 : Fin 3)) (false, 1) := by
        rw [FinMarkovChain.supportDigraph_adj_iff, FinMarkovChain.product_trans]
        simp [A, interp, LTLFormula.mem_labelOf, h21]
      have ef10 : M.supportDigraph.Adj (false, (1 : Fin 3)) (true, 0) := by
        rw [FinMarkovChain.supportDigraph_adj_iff, FinMarkovChain.product_trans]
        simp [A, interp, LTLFormula.mem_labelOf, h10]
      have hclosed_B : ∀ u ∈ B, ∀ v, M.supportDigraph.Adj u v → v ∈ B := by
        intro u hu v hadj
        rw [FinMarkovChain.supportDigraph_adj_iff, FinMarkovChain.product_trans] at hadj
        rcases hu with rfl | rfl | rfl | rfl <;>
          rcases v with ⟨qv, sv⟩ <;> cases qv <;> fin_cases sv <;>
          simp [B, A, interp, LTLFormula.mem_labelOf, h00, h01, h02, h10, h11, h12, h20, h21, h22]
            at hadj ⊢
      refine ⟨⟨(true, 0), by simp [B]⟩, fun u hu v hv => ?_, fun u hu v huv _ => ?_⟩
      · have hto0 : ∀ x ∈ B, DigraphReaches M.supportDigraph x (true, (0 : Fin 3)) := by
          intro x hx
          rcases hx with rfl | rfl | rfl | rfl
          · exact digraphReaches_refl _ _
          · exact digraphReaches_single e10
          · exact digraphReaches_trans (digraphReaches_single e21) (digraphReaches_single ef10)
          · exact digraphReaches_single ef10
        have hfrom0 : ∀ y ∈ B, DigraphReaches M.supportDigraph (true, (0 : Fin 3)) y := by
          intro y hy
          rcases hy with rfl | rfl | rfl | rfl
          · exact digraphReaches_refl _ _
          · exact digraphReaches_single e01
          · exact digraphReaches_single e02
          · exact digraphReaches_trans (digraphReaches_single e02) (digraphReaches_single e21)
        exact digraphReaches_trans (hto0 u hu) (hfrom0 v hv)
      · exact digraphReaches_induction hu (fun _ hadj ih => hclosed_B _ ih _ hadj) huv
    · intro u hu v hadj
      rw [FinMarkovChain.supportDigraph_adj_iff, FinMarkovChain.product_trans] at hadj
      rcases hu with rfl | rfl | rfl | rfl <;>
        rcases v with ⟨qv, sv⟩ <;> cases qv <;> fin_cases sv <;>
        simp [B, A, interp, LTLFormula.mem_labelOf, h00, h01, h02, h10, h11, h12, h20, h21, h22]
          at hadj ⊢
    · rw [FinMarkovChain.product_states]
      exact Finset.mem_product.mpr ⟨Finset.mem_univ _, hmem_states r.2⟩
  have huniq : ∀ B', M.IsBSCC B' →
      (∃ r ∈ B', DigraphReaches M.supportDigraph π.last r) → B' = B := by
    intro B' hB' ⟨r, hrB', hreach⟩
    have hlast_in_B : π.last ∈ B := by simp [FinTrace.last_mk, π, seq, B]
    have hlast_in_B' : DigraphReaches M.supportDigraph (true, (0 : Fin 3)) r := hreach
    have hB1 := ((FinMarkovChain.isBSCC_iff M B).mp hB_bscc).1
    have hB'1 := ((FinMarkovChain.isBSCC_iff M B').mp hB').1
    have hr_in_B : r ∈ B := by
      have hcl : ∀ u ∈ B, ∀ v, M.supportDigraph.Adj u v → v ∈ B := (digraphIsBSCC_iff.mp hB1).2
      exact digraphReaches_induction hlast_in_B (fun _ hadj ih => hcl _ ih _ hadj) hlast_in_B'
    have hle : DigraphSccLE M.supportDigraph B B' :=
      digraphSccLE_iff.mpr ⟨r, hr_in_B, r, hrB', digraphReaches_refl _ _⟩
    exact (digraphIsBSCC_eq_of_sccLE hB1 (digraphIsBSCC_iff.mp hB'1).1 hle).symm
  rw [condSatProb_eq_ite_of_unique_bscc hlang (A.isProductCompatible_product interp M_base)
    hprod hlik_pos huniq]
  have hbad : ¬ A.IsGoodSCC B := by
    rw [DRA.isGoodSCC_iff]
    rintro ⟨FG, hFG, _, hG⟩
    have hFG_eq : FG = ({true}, {false}) := Set.mem_singleton_iff.mp hFG
    subst hFG_eq
    exact hG (false, 1) (by simp [B]) rfl
  simp [hbad]

end Theorem3Counterexample

end Papers.arxiv_2508_07963
