module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Carolyn Mayer, Anand Ganti, Uzoma Onunkwo,
   Tzvetan Metodi, Benjamin Anker, Jacek Skryzalin, "Rare Event Simulation of Quantum
   Error-Correcting Circuits", arXiv:2509.13678 (v4), https://arxiv.org/abs/2509.13678, DOI:
   https://doi.org/10.22331/q-2026-10-15-2237. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import PaperLib.Probability.MarkovChain.FiniteMixing
public import PaperLib.Probability.MarkovChain.Unichain
public import Papers.arxiv_2509_13678.BennettRatio
public import Papers.arxiv_2509_13678.SplittingMethod

/-!
# Phenomenological Metropolis Markov Chain

Formalizes Section 2.3 (`splitting.tex:124-143`) of Mayer et al.,
*Rare Event Simulation of Quantum Error-Correcting Circuits* (`arXiv:2509.13678v4`): the
single-gate symmetric-difference Metropolis chain `phenomMatrix` on failing gate subsets `ℱ`,
stochasticity, detailed balance (`isReversibleMeasure_phenomMatrix`,
`phenomMatrix_detailedBalance_ratio`), kernel reversibility (`isReversible_phenomKernel`),
irreducibility under step connectivity (`isIrreducible_phenomMatrix_of_stepConnected`) and upward
closure (`isIrreducible_phenomMatrix_of_upwardClosed`), positive holding probability and
aperiodicity when `∅ ∉ ℱ` (`exists_pos_self_phenomMatrix_of_notMem_empty`,
`isAperiodic_phenomMatrix_of_pos_self`, `isAperiodic_phenomMatrix_of_notMem_empty`), and total
variation convergence (`tendsto_maxTvDist_phenomMatrix_of_pos_self`,
`tendsto_maxTvDist_phenomMatrix_of_upwardClosed`,
`tendsto_maxTvDist_phenomMatrix_of_notMem_empty`), together with the non-monotone counterexample
`not_isIrreducible_phenomMatrix_two`.
-/

public section

open scoped BigOperators Topology
open Filter Finset MeasureTheory ProbabilityTheory

namespace Papers.arxiv_2509_13678

section PhenomenologicalChain

variable {U : Type*} [DecidableEq U]

/-- Applying `phenomStep` twice at the same gate `e` returns the original subset `E`. -/
theorem phenomStep_involutive (E : Finset U) (e : U) :
    phenomStep (phenomStep E e) e = E := by
  simp only [phenomStep_def, symmDiff_symmDiff_cancel_right]

/-- `phenomStep E e` always differs from `E`. -/
theorem phenomStep_ne_self (E : Finset U) (e : U) : phenomStep E e ≠ E := by
  intro h
  have hmem : (e ∈ phenomStep E e) = (e ∈ E) := by rw [h]
  by_cases he : e ∈ E
  · simp [phenomStep_def, Finset.mem_symmDiff, he] at hmem
  · simp [phenomStep_def, Finset.mem_symmDiff, he] at hmem

/-- `phenomStep E` is injective in the flipped gate `e`. -/
theorem phenomStep_injective (E : Finset U) : Function.Injective (phenomStep E) := by
  intro e₁ e₂ h
  have hs : symmDiff (phenomStep E e₁) E = symmDiff (phenomStep E e₂) E :=
    congrArg (symmDiff · E) h
  have h1 : symmDiff (symmDiff E {e₁}) E = ({e₁} : Finset U) := by
    rw [symmDiff_comm E {e₁}, symmDiff_symmDiff_cancel_right]
  have h2 : symmDiff (symmDiff E {e₂}) E = ({e₂} : Finset U) := by
    rw [symmDiff_comm E {e₂}, symmDiff_symmDiff_cancel_right]
  simp only [phenomStep_def] at hs
  rw [h1, h2] at hs
  exact Finset.singleton_injective hs

private lemma phenomStep_eq_iff (E E' : Finset U) (e : U) :
    phenomStep E e = E' ↔ phenomStep E' e = E := by
  constructor <;> rintro rfl <;> exact phenomStep_involutive _ _

private lemma exists_phenomStep_comm (E E' : Finset U) :
    (∃ e, phenomStep E e = E') ↔ (∃ e, phenomStep E' e = E) := by
  simp only [phenomStep_eq_iff]

variable [Fintype U]

/-- Phenomenological Metropolis transition matrix on `↥ℱ` (`splitting.tex:128-135`). -/
noncomputable def phenomMatrix (ℱ : Finset (Finset U)) (π : Finset U → ℝ) : Matrix ℱ ℱ ℝ :=
  fun E E' ↦
    if E = E' then
      1 - (Fintype.card U : ℝ)⁻¹ *
        ∑ e : U, if phenomStep E.1 e ∈ ℱ then min 1 (π (phenomStep E.1 e) / π E.1) else 0
    else if (∃ e : U, phenomStep E.1 e = E'.1) then
      (Fintype.card U : ℝ)⁻¹ * min 1 (π E'.1 / π E.1)
    else 0

/-- Diagonal holding probability of `phenomMatrix ℱ π`. -/
theorem phenomMatrix_apply_self (ℱ : Finset (Finset U)) (π : Finset U → ℝ) (E : ℱ) :
    phenomMatrix ℱ π E E = 1 - (Fintype.card U : ℝ)⁻¹ *
      ∑ e : U, if phenomStep E.1 e ∈ ℱ then min 1 (π (phenomStep E.1 e) / π E.1) else 0 := by
  simp [phenomMatrix]

/-- Off-diagonal transition probability of `phenomMatrix ℱ π`. -/
theorem phenomMatrix_apply_of_ne (ℱ : Finset (Finset U)) (π : Finset U → ℝ) {E E' : ℱ}
    (hne : E ≠ E') :
    phenomMatrix ℱ π E E' =
      if (∃ e : U, phenomStep E.1 e = E'.1) then
        (Fintype.card U : ℝ)⁻¹ * min 1 (π E'.1 / π E.1)
      else 0 := by
  simp [phenomMatrix, hne]

/-- `phenomMatrix ℱ π` is a row-stochastic transition matrix whenever `U` is nonempty and
`π > 0` on `ℱ`. -/
theorem isStochasticMatrix_phenomMatrix [Nonempty U] (ℱ : Finset (Finset U)) (π : Finset U → ℝ)
    (hπ : ∀ E ∈ ℱ, 0 < π E) :
    IsStochasticMatrix (phenomMatrix ℱ π) := by
  classical
  have hUpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hterm (E : ℱ) (e : U) :
      0 ≤ (if phenomStep E.1 e ∈ ℱ then min 1 (π (phenomStep E.1 e) / π E.1) else 0) ∧
      (if phenomStep E.1 e ∈ ℱ then min 1 (π (phenomStep E.1 e) / π E.1) else 0) ≤ 1 := by
    split_ifs with hmem
    · exact ⟨le_min zero_le_one (div_nonneg (hπ _ hmem).le (hπ _ E.2).le), min_le_left _ _⟩
    · exact ⟨le_rfl, zero_le_one⟩
  have hsum_off (E : ℱ) :
      ∑ E' ∈ Finset.univ.erase E, phenomMatrix ℱ π E E' =
        (Fintype.card U : ℝ)⁻¹ *
          ∑ e : U, if phenomStep E.1 e ∈ ℱ then min 1 (π (phenomStep E.1 e) / π E.1) else 0 := by
    have hLHS : ∑ E' ∈ Finset.univ.erase E, phenomMatrix ℱ π E E' =
        ∑ E' ∈ (Finset.univ.filter fun E' : ℱ ↦ ∃ e : U, phenomStep E.1 e = E'.1),
          (Fintype.card U : ℝ)⁻¹ * min 1 (π E'.1 / π E.1) := by
      rw [← Finset.sum_filter_add_sum_filter_not (Finset.univ.erase E)
        (fun E' : ℱ ↦ ∃ e : U, phenomStep E.1 e = E'.1)]
      have hzero : ∑ E' ∈ (Finset.univ.erase E).filter
          (fun E' : ℱ ↦ ¬ ∃ e : U, phenomStep E.1 e = E'.1), phenomMatrix ℱ π E E' = 0 := by
        refine Finset.sum_eq_zero fun E' hE' ↦ ?_
        have hmem := Finset.mem_filter.mp hE'
        have hne : E ≠ E' := (Finset.ne_of_mem_erase hmem.1).symm
        simp [phenomMatrix_apply_of_ne ℱ π hne, hmem.2]
      rw [hzero, add_zero]
      have hfilt : (Finset.univ.erase E).filter
          (fun E' : ℱ ↦ ∃ e : U, phenomStep E.1 e = E'.1) =
          Finset.univ.filter (fun E' : ℱ ↦ ∃ e : U, phenomStep E.1 e = E'.1) := by
        ext E'
        simp only [Finset.mem_filter, Finset.mem_erase, Finset.mem_univ, and_true, true_and]
        refine ⟨fun h ↦ h.2, fun ⟨e, he⟩ ↦ ⟨?_, ⟨e, he⟩⟩⟩
        intro hEq
        exact phenomStep_ne_self E.1 e (by simpa [hEq] using he)
      rw [hfilt]
      refine Finset.sum_congr rfl fun E' hE' ↦ ?_
      have hne : E ≠ E' := by
        obtain ⟨e, he⟩ := (Finset.mem_filter.mp hE').2
        intro hEq
        exact phenomStep_ne_self E.1 e (by simpa [hEq] using he)
      simp [phenomMatrix_apply_of_ne ℱ π hne, (Finset.mem_filter.mp hE').2]
    rw [hLHS, Finset.mul_sum]
    have hRHS :
        ∑ e : U, (Fintype.card U : ℝ)⁻¹ *
            (if phenomStep E.1 e ∈ ℱ then min 1 (π (phenomStep E.1 e) / π E.1) else 0) =
          ∑ e ∈ Finset.univ.filter (fun e : U ↦ phenomStep E.1 e ∈ ℱ),
            (Fintype.card U : ℝ)⁻¹ * min 1 (π (phenomStep E.1 e) / π E.1) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ
        (fun e : U ↦ phenomStep E.1 e ∈ ℱ)]
      have hzero : ∑ e ∈ Finset.univ.filter (fun e : U ↦ phenomStep E.1 e ∉ ℱ),
          (Fintype.card U : ℝ)⁻¹ *
            (if phenomStep E.1 e ∈ ℱ then min 1 (π (phenomStep E.1 e) / π E.1) else 0) = 0 := by
        refine Finset.sum_eq_zero fun e he ↦ ?_
        simp [(Finset.mem_filter.mp he).2]
      rw [hzero, add_zero]
      refine Finset.sum_congr rfl fun e he ↦ ?_
      simp [(Finset.mem_filter.mp he).2]
    rw [hRHS]
    symm
    refine Finset.sum_bij (fun e he ↦ (⟨phenomStep E.1 e, (Finset.mem_filter.mp he).2⟩ : ℱ))
      (fun e _ ↦ Finset.mem_filter.mpr ⟨Finset.mem_univ _, ⟨e, rfl⟩⟩)
      (fun e₁ _ e₂ _ h ↦ phenomStep_injective E.1 (congrArg Subtype.val h))
      (fun E' hE' ↦ ?_) (fun e _ ↦ rfl)
    obtain ⟨e, he⟩ := (Finset.mem_filter.mp hE').2
    exact ⟨e, Finset.mem_filter.mpr ⟨Finset.mem_univ _, he ▸ E'.2⟩, Subtype.ext he⟩
  refine ⟨fun E E' ↦ ?_, fun E ↦ ?_⟩
  · by_cases hEq : E = E'
    · subst hEq
      rw [phenomMatrix_apply_self]
      have hle : ∑ e : U, (if phenomStep E.1 e ∈ ℱ then
          min 1 (π (phenomStep E.1 e) / π E.1) else 0) ≤ (Fintype.card U : ℝ) := by
        calc
          _ ≤ ∑ _e : U, (1 : ℝ) := Finset.sum_le_sum fun e _ ↦ (hterm E e).2
          _ = Fintype.card U := by simp
      have hmul : (Fintype.card U : ℝ)⁻¹ * ∑ e : U,
          (if phenomStep E.1 e ∈ ℱ then min 1 (π (phenomStep E.1 e) / π E.1) else 0) ≤ 1 := by
        calc
          _ ≤ (Fintype.card U : ℝ)⁻¹ * (Fintype.card U : ℝ) :=
            mul_le_mul_of_nonneg_left hle (inv_nonneg.mpr hUpos.le)
          _ = 1 := inv_mul_cancel₀ hUpos.ne'
      linarith
    · rw [phenomMatrix_apply_of_ne ℱ π hEq]
      split_ifs
      · exact mul_nonneg (inv_nonneg.mpr hUpos.le)
          (le_min zero_le_one (div_nonneg (hπ _ E'.2).le (hπ _ E.2).le))
      · exact le_rfl
  · rw [← Finset.add_sum_erase Finset.univ (phenomMatrix ℱ π E) (Finset.mem_univ E),
      phenomMatrix_apply_self, hsum_off]
    ring

/-- Detailed balance (`splitting.tex:136`): `phenomMatrix ℱ π` is reversible with respect to
`condSubDist ℱ π`. -/
theorem isReversibleMeasure_phenomMatrix (ℱ : Finset (Finset U)) (π : Finset U → ℝ)
    (hπ : ∀ E ∈ ℱ, 0 < π E) :
    IsReversibleMeasure (phenomMatrix ℱ π) (condSubDist ℱ π) := by
  intro E E'
  by_cases hEq : E = E'
  · subst hEq; rfl
  · rw [phenomMatrix_apply_of_ne ℱ π hEq, phenomMatrix_apply_of_ne ℱ π (Ne.symm hEq)]
    by_cases hex : ∃ e : U, phenomStep E.1 e = E'.1
    · have hex' : ∃ e : U, phenomStep E'.1 e = E.1 := (exists_phenomStep_comm E.1 E'.1).mp hex
      simp only [hex, hex', ↓reduceIte, condSubDist_apply]
      have h1 : 0 < π E.1 := hπ E.1 E.2
      have h2 : 0 < π E'.1 := hπ E'.1 E'.2
      have hbal : π E.1 * min 1 (π E'.1 / π E.1) = π E'.1 * min 1 (π E.1 / π E'.1) := by
        rcases le_total (π E'.1) (π E.1) with hle | hle
        · have hdiv1 : π E'.1 / π E.1 ≤ 1 := (div_le_one h1).mpr hle
          have hdiv2 : 1 ≤ π E.1 / π E'.1 := (one_le_div h2).mpr hle
          rw [min_eq_right hdiv1, min_eq_left hdiv2]
          field_simp [h1.ne']
        · have hdiv1 : 1 ≤ π E'.1 / π E.1 := (one_le_div h1).mpr hle
          have hdiv2 : π E.1 / π E'.1 ≤ 1 := (div_le_one h2).mpr hle
          rw [min_eq_left hdiv1, min_eq_right hdiv2]
          field_simp [h2.ne']
      calc
        (π E.1 / ∑ E'' ∈ ℱ, π E'') * ((Fintype.card U : ℝ)⁻¹ * min 1 (π E'.1 / π E.1))
          = (Fintype.card U : ℝ)⁻¹ * (π E.1 * min 1 (π E'.1 / π E.1)) / ∑ E'' ∈ ℱ, π E'' := by
            ring
        _ = (Fintype.card U : ℝ)⁻¹ * (π E'.1 * min 1 (π E.1 / π E'.1)) / ∑ E'' ∈ ℱ, π E'' := by
            rw [hbal]
        _ = (π E'.1 / ∑ E'' ∈ ℱ, π E'') * ((Fintype.card U : ℝ)⁻¹ * min 1 (π E.1 / π E'.1)) := by
            ring
    · have hex' : ¬ ∃ e : U, phenomStep E'.1 e = E.1 := by
        rwa [← exists_phenomStep_comm E.1 E'.1]
      simp [hex, hex']

/-- Explicit detailed-balance transition ratio `\Pr(E') / \Pr(E) = \Pr(E'|E) / \Pr(E|E')`
(`splitting.tex:136`). -/
theorem phenomMatrix_detailedBalance_ratio (ℱ : Finset (Finset U)) (π : Finset U → ℝ)
    (hπ : ∀ E ∈ ℱ, 0 < π E) {E E' : ℱ} (hne : E ≠ E')
    (hex : ∃ e : U, phenomStep E.1 e = E'.1) :
    π E'.1 / π E.1 = phenomMatrix ℱ π E E' / phenomMatrix ℱ π E' E := by
  have hex' : ∃ e : U, phenomStep E'.1 e = E.1 := (exists_phenomStep_comm E.1 E'.1).mp hex
  have ⟨e₀, _⟩ := hex
  have hUpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr (Fintype.card_pos_iff.mpr ⟨e₀⟩)
  rw [phenomMatrix_apply_of_ne ℱ π hne, phenomMatrix_apply_of_ne ℱ π hne.symm]
  simp only [hex, hex', ↓reduceIte]
  have h1 : 0 < π E.1 := hπ E.1 E.2
  have h2 : 0 < π E'.1 := hπ E'.1 E'.2
  rw [mul_div_mul_left _ _ (inv_ne_zero hUpos.ne')]
  rcases le_total (π E'.1) (π E.1) with hle | hle
  · rw [min_eq_right ((div_le_one h1).mpr hle), min_eq_left ((one_le_div h2).mpr hle), div_one]
  · rw [min_eq_left ((one_le_div h1).mpr hle), min_eq_right ((div_le_one h2).mpr hle),
      one_div, inv_div]

/-- Stationarity (`splitting.tex:125, 137`): `condSubDist ℱ π` is stationary for
`phenomMatrix ℱ π`. -/
theorem isStationaryMeasure_phenomMatrix [Nonempty U] (ℱ : Finset (Finset U)) (π : Finset U → ℝ)
    (hπ : ∀ E ∈ ℱ, 0 < π E) :
    IsStationaryMeasure (phenomMatrix ℱ π) (condSubDist ℱ π) :=
  (isReversibleMeasure_phenomMatrix ℱ π hπ).isStationaryMeasure
    (isStochasticMatrix_phenomMatrix ℱ π hπ)

/-- Kernel reversibility and invariance for `phenomMatrix ℱ π` (`splitting.tex:125, 136`). -/
theorem isReversible_phenomKernel [Nonempty U] (ℱ : Finset (Finset U)) (π : Finset U → ℝ)
    (hπ : ∀ E ∈ ℱ, 0 < π E) (hℱ : ℱ.Nonempty) :
    let hS := isStochasticMatrix_phenomMatrix ℱ π hπ
    let hsum : 0 < ∑ E ∈ ℱ, π E := Finset.sum_pos (fun E hE ↦ hπ E hE) hℱ
    let μ := (isProbDist_condSubDist (fun E hE ↦ (hπ E hE).le) hsum).toPMF.toMeasure
    (Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hS)).IsReversible μ ∧
      (Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hS)).Invariant μ := by
  intro hS hsum μ
  have hrev :
      (Matrix.rowStochastic.toKernel (IsStochasticMatrix.toRowStochastic hS)).IsReversible μ := by
    rw [Matrix.rowStochastic.isReversible_toKernel_iff_isSymm_diagonal_mul,
      ← isReversibleMeasure_iff_isSymm_diagonal_mul]
    intro E E'
    have h1 := isReversibleMeasure_phenomMatrix ℱ π hπ E E'
    have hnn : ∀ X ∈ ℱ, 0 ≤ π X := fun X hX ↦ (hπ X hX).le
    have hprob := isProbDist_condSubDist hnn hsum
    have hval (X : ℱ) :
        ((μ {X}).toNNReal : ℝ) = condSubDist ℱ π X := by
      simp only [μ, PMF.toMeasure_apply_singleton _ _ (measurableSet_singleton _),
        IsProbDist.toPMF_apply]
      have hreal : (ENNReal.ofReal (condSubDist ℱ π X)).toNNReal =
          Real.toNNReal (condSubDist ℱ π X) := rfl
      rw [hreal, Real.coe_toNNReal _ (hprob.nonneg X)]
    apply NNReal.coe_injective
    simp only [NNReal.coe_mul, IsStochasticMatrix.coe_toRowStochastic_apply, hval]
    exact h1
  exact ⟨hrev, hrev.invariant⟩

/-- If `ℱ` is connected under single-gate `phenomStep` transitions, then `phenomMatrix ℱ π` is
irreducible (`splitting.tex:137-143`). -/
theorem isIrreducible_phenomMatrix_of_stepConnected [Nonempty U] (ℱ : Finset (Finset U))
    (π : Finset U → ℝ) (hπ : ∀ E ∈ ℱ, 0 < π E)
    (hconn : ∀ A B : ℱ,
      Relation.ReflTransGen (fun X Y : ℱ ↦ ∃ e : U, phenomStep X.1 e = Y.1) A B) :
    (phenomMatrix ℱ π).IsIrreducible := by
  have hS := isStochasticMatrix_phenomMatrix ℱ π hπ
  rw [Matrix.isIrreducible_iff_exists_pow_pos hS.nonneg]
  have hUpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hstep_pos {A B : ℱ} (e : U) (he : phenomStep A.1 e = B.1) :
      0 < phenomMatrix ℱ π A B := by
    have hne : A ≠ B := fun h ↦ phenomStep_ne_self A.1 e (by simpa [h] using he)
    simp only [phenomMatrix_apply_of_ne ℱ π hne]
    rw [ite_eq_left_iff.mpr (fun hn ↦ absurd ⟨e, he⟩ hn)]
    exact mul_pos (inv_pos.mpr hUpos) (lt_min zero_lt_one (div_pos (hπ B.1 B.2) (hπ A.1 A.2)))
  have hreach : ∀ {A B : ℱ},
      Relation.ReflTransGen (fun X Y : ℱ ↦ ∃ e : U, phenomStep X.1 e = Y.1) A B →
      ∃ k : ℕ, 0 < (phenomMatrix ℱ π ^ k) A B := by
    intro A B h
    induction h with
    | refl => exact ⟨0, by simp⟩
    | @tail b c _ hstep ih =>
      obtain ⟨k, hk⟩ := ih
      obtain ⟨e, he⟩ := hstep
      refine ⟨k + 1, ?_⟩
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos' (fun D _ ↦ mul_nonneg ((hS.pow k).nonneg A D) (hS.nonneg D c))
        ⟨b, Finset.mem_univ b, mul_pos hk (hstep_pos e he)⟩
  intro A B
  by_cases hAB : A = B
  · subst hAB
    by_cases hstep_in : ∃ e : U, phenomStep A.1 e ∈ ℱ
    · obtain ⟨e, he⟩ := hstep_in
      let C : ℱ := ⟨phenomStep A.1 e, he⟩
      have h1 : 0 < phenomMatrix ℱ π A C := hstep_pos e rfl
      have h2 : 0 < phenomMatrix ℱ π C A := hstep_pos e (phenomStep_involutive A.1 e)
      refine ⟨2, by omega, ?_⟩
      rw [pow_two, Matrix.mul_apply]
      exact Finset.sum_pos' (fun D _ ↦ mul_nonneg (hS.nonneg A D) (hS.nonneg D A))
        ⟨C, Finset.mem_univ C, mul_pos h1 h2⟩
    · have hself : phenomMatrix ℱ π A A = 1 := by
        rw [phenomMatrix_apply_self]
        have hzero : ∑ e : U, (if phenomStep A.1 e ∈ ℱ then
            min 1 (π (phenomStep A.1 e) / π A.1) else 0) = 0 := by
          refine Finset.sum_eq_zero fun e _ ↦ ?_
          have hnot : phenomStep A.1 e ∉ ℱ := fun hm ↦ hstep_in ⟨e, hm⟩
          simp [hnot]
        rw [hzero, mul_zero, sub_zero]
      exact ⟨1, by omega, by rw [pow_one, hself]; exact zero_lt_one⟩
  · obtain ⟨k, hk⟩ := hreach (hconn A B)
    rcases k with _ | k
    · rw [pow_zero, Matrix.one_apply_ne hAB] at hk
      exact absurd hk (lt_irrefl 0)
    · exact ⟨k + 1, Nat.succ_pos k, hk⟩

/-- If `ℱ` is upward-closed (`E ∈ ℱ → E ⊆ E' → E' ∈ ℱ`), then `phenomMatrix ℱ π` is
irreducible (`splitting.tex:137-143` under monotonicity). -/
theorem isIrreducible_phenomMatrix_of_upwardClosed [Nonempty U] (ℱ : Finset (Finset U))
    (π : Finset U → ℝ) (hπ : ∀ E ∈ ℱ, 0 < π E)
    (hup : ∀ E ∈ ℱ, ∀ E' : Finset U, E ⊆ E' → E' ∈ ℱ) :
    (phenomMatrix ℱ π).IsIrreducible := by
  refine isIrreducible_phenomMatrix_of_stepConnected ℱ π hπ fun A B ↦ ?_
  let r : ℱ → ℱ → Prop := fun X Y ↦ ∃ e : U, phenomStep X.1 e = Y.1
  have hsub : ∀ {A B : ℱ}, A.1 ⊆ B.1 → Relation.ReflTransGen r A B := by
    intro A B hAB
    have hcard : ∀ n : ℕ, ∀ A B : ℱ, A.1 ⊆ B.1 → (B.1 \ A.1).card = n →
        Relation.ReflTransGen r A B := by
      intro n
      induction n with
      | zero =>
        intro A B hAB h0
        have heq : A = B := Subtype.ext (Finset.Subset.antisymm hAB
          (Finset.sdiff_eq_empty_iff_subset.mp (Finset.card_eq_zero.mp h0)))
        subst heq
        exact Relation.ReflTransGen.refl
      | succ n ih =>
        intro A B hAB hcard_sdiff
        obtain ⟨e, he⟩ := Finset.card_pos.mp (by omega : 0 < (B.1 \ A.1).card)
        have heB : e ∈ B.1 := (Finset.mem_sdiff.mp he).1
        have heA : e ∉ A.1 := (Finset.mem_sdiff.mp he).2
        let C : ℱ := ⟨insert e A.1, hup A.1 A.2 _ (Finset.subset_insert e A.1)⟩
        have hstep : phenomStep A.1 e = C.1 := by
          ext x
          by_cases hx : x = e
          · subst hx; simp [phenomStep_def, Finset.mem_symmDiff, C, heA]
          · simp [phenomStep_def, Finset.mem_symmDiff, C, hx]
        have hCB : C.1 ⊆ B.1 := Finset.insert_subset_iff.mpr ⟨heB, hAB⟩
        have hdiff_eq : B.1 \ C.1 = (B.1 \ A.1).erase e := by
          ext x
          simp only [Finset.mem_sdiff, Finset.mem_erase, C, Finset.mem_insert]
          tauto
        have hC_card : (B.1 \ C.1).card = n := by
          rw [hdiff_eq, Finset.card_erase_of_mem he, hcard_sdiff]
          omega
        exact Relation.ReflTransGen.head ⟨e, hstep⟩ (ih C B hCB hC_card)
    exact hcard _ A B hAB rfl
  have hrev : ∀ {X Y : ℱ}, Relation.ReflTransGen r X Y → Relation.ReflTransGen r Y X := by
    intro X Y h
    induction h with
    | refl => exact Relation.ReflTransGen.refl
    | tail _ hbc ih =>
      obtain ⟨e, he⟩ := hbc
      exact Relation.ReflTransGen.head ⟨e, (phenomStep_eq_iff _ _ _).mp he⟩ ih
  let M : ℱ := ⟨A.1 ∪ B.1, hup A.1 A.2 _ Finset.subset_union_left⟩
  exact (hsub (A := A) (B := M) Finset.subset_union_left).trans
    (hrev (hsub (A := B) (B := M) Finset.subset_union_right))

/-- **Positive QEC holding probability** (`splitting.tex:137-143`): if `ℱ` is nonempty and
`∅ ∉ ℱ`, then a minimum-cardinality failing subset `E₀ ∈ ℱ` has positive holding probability
`0 < phenomMatrix ℱ π E₀ E₀`. -/
theorem exists_pos_self_phenomMatrix_of_notMem_empty [Nonempty U] (ℱ : Finset (Finset U))
    (π : Finset U → ℝ) (hℱ : ℱ.Nonempty) (hnot : ∅ ∉ ℱ) :
    ∃ E₀ : ℱ, 0 < phenomMatrix ℱ π E₀ E₀ := by
  obtain ⟨E₀_val, hE₀_mem, hE₀_min⟩ := Finset.exists_min_image ℱ Finset.card hℱ
  let E₀ : ℱ := ⟨E₀_val, hE₀_mem⟩
  have hne : E₀_val.Nonempty := Finset.nonempty_iff_ne_empty.mpr fun h ↦ hnot (h ▸ hE₀_mem)
  obtain ⟨e₀, he₀⟩ := hne
  have hstep_eq : phenomStep E₀_val e₀ = E₀_val.erase e₀ := by
    ext x
    simp only [phenomStep_def, Finset.mem_symmDiff, Finset.mem_singleton, Finset.mem_erase]
    by_cases hx : x = e₀
    · subst hx; simp [he₀]
    · simp [hx]
  have hlt : (phenomStep E₀.1 e₀).card < E₀_val.card := by
    change (phenomStep E₀_val e₀).card < E₀_val.card
    rw [hstep_eq]
    exact Finset.card_erase_lt_of_mem he₀
  have hnot_mem : phenomStep E₀.1 e₀ ∉ ℱ := by
    intro hmem
    have hle : E₀_val.card ≤ (phenomStep E₀.1 e₀).card := hE₀_min _ hmem
    exact Nat.not_lt.mpr hle hlt
  refine ⟨E₀, ?_⟩
  rw [phenomMatrix_apply_self]
  set S : ℝ :=
    ∑ e : U, if phenomStep E₀.1 e ∈ ℱ then min 1 (π (phenomStep E₀.1 e) / π E₀.1) else 0
  have hUpos : (0 : ℝ) < Fintype.card U := Nat.cast_pos.mpr Fintype.card_pos
  have hle_sum : S ≤ ∑ _e ∈ Finset.univ.erase e₀, (1 : ℝ) := by
    dsimp only [S]
    rw [← Finset.add_sum_erase Finset.univ
      (fun e : U ↦ if phenomStep E₀.1 e ∈ ℱ then min 1 (π (phenomStep E₀.1 e) / π E₀.1) else 0)
      (Finset.mem_univ e₀)]
    have hzero :
        (if phenomStep E₀.1 e₀ ∈ ℱ then min 1 (π (phenomStep E₀.1 e₀) / π E₀.1) else 0) = 0 :=
      ite_eq_right_iff.mpr fun hm ↦ absurd hm hnot_mem
    rw [hzero, zero_add]
    refine Finset.sum_le_sum fun _ _ ↦ ?_
    split_ifs
    · exact min_le_left _ _
    · exact zero_le_one
  have hcard_lt : ((Finset.univ.erase e₀ : Finset U).card : ℝ) < (Fintype.card U : ℝ) := by
    rw [Finset.card_erase_of_mem (Finset.mem_univ e₀), Finset.card_univ]
    exact_mod_cast Nat.sub_lt Fintype.card_pos zero_lt_one
  have hlt_sum : S < (Fintype.card U : ℝ) := by
    calc
      S ≤ ∑ _e ∈ Finset.univ.erase e₀, (1 : ℝ) := hle_sum
      _ = ((Finset.univ.erase e₀ : Finset U).card : ℝ) := by
        rw [Finset.sum_const, nsmul_eq_mul, mul_one]
      _ < (Fintype.card U : ℝ) := hcard_lt
  have hmul : (Fintype.card U : ℝ)⁻¹ * S < 1 := by
    calc
      (Fintype.card U : ℝ)⁻¹ * S < (Fintype.card U : ℝ)⁻¹ * (Fintype.card U : ℝ) :=
        mul_lt_mul_of_pos_left hlt_sum (inv_pos.mpr hUpos)
      _ = 1 := inv_mul_cancel₀ hUpos.ne'
  linarith

/-- **Aperiodicity and primitivity for the phenomenological chain**: if `phenomMatrix ℱ π` is
irreducible and some state `E₀ : ℱ` has positive holding probability `0 < P E₀ E₀`, then `P` is
aperiodic and primitive. -/
theorem isAperiodic_phenomMatrix_of_pos_self [Nonempty U] (ℱ : Finset (Finset U))
    (π : Finset U → ℝ) (hπ : ∀ E ∈ ℱ, 0 < π E)
    (hirr : (phenomMatrix ℱ π).IsIrreducible)
    (E₀ : ℱ) (hself : 0 < phenomMatrix ℱ π E₀ E₀) :
    (phenomMatrix ℱ π).IsAperiodic ∧ (phenomMatrix ℱ π).IsPrimitive := by
  let P := phenomMatrix ℱ π
  have hS := isStochasticMatrix_phenomMatrix ℱ π hπ
  have hdiag : ∀ k : ℕ, 0 < (P ^ k) E₀ E₀ := by
    intro k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [pow_succ, Matrix.mul_apply]
      exact Finset.sum_pos' (fun D _ ↦ mul_nonneg ((hS.pow k).nonneg E₀ D) (hS.nonneg D E₀))
        ⟨E₀, Finset.mem_univ E₀, mul_pos ih hself⟩
  have hap : P.IsAperiodic := by
    rw [Matrix.isAperiodic_iff]
    intro E
    obtain ⟨m, _, hm⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hS.nonneg).mp hirr E E₀
    obtain ⟨n, _, hn⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hS.nonneg).mp hirr E₀ E
    refine ⟨m + n, fun k hk ↦ ?_⟩
    have hsplit : k = m + (k - m - n + n) := by omega
    rw [hsplit, pow_add, Matrix.mul_apply]
    refine Finset.sum_pos' (fun D _ ↦
        mul_nonneg ((hS.pow m).nonneg E D) ((hS.pow (k - m - n + n)).nonneg D E))
      ⟨E₀, Finset.mem_univ E₀, mul_pos hm ?_⟩
    rw [pow_add, Matrix.mul_apply]
    exact Finset.sum_pos' (fun D _ ↦
        mul_nonneg ((hS.pow (k - m - n)).nonneg E₀ D) ((hS.pow n).nonneg D E))
      ⟨E₀, Finset.mem_univ E₀, mul_pos (hdiag (k - m - n)) hn⟩
  exact ⟨hap, (Matrix.isPrimitive_iff_isIrreducible_and_isAperiodic P).mpr ⟨hirr, hap⟩⟩

/-- **Aperiodicity and primitivity for QEC failing sets** (`splitting.tex:137-143`): if
`phenomMatrix ℱ π` is irreducible, `ℱ` is nonempty, and `∅ ∉ ℱ`, then `phenomMatrix ℱ π` is
aperiodic and primitive. -/
theorem isAperiodic_phenomMatrix_of_notMem_empty [Nonempty U] (ℱ : Finset (Finset U))
    (π : Finset U → ℝ) (hπ : ∀ E ∈ ℱ, 0 < π E)
    (hirr : (phenomMatrix ℱ π).IsIrreducible) (hℱ : ℱ.Nonempty) (hnot : ∅ ∉ ℱ) :
    (phenomMatrix ℱ π).IsAperiodic ∧ (phenomMatrix ℱ π).IsPrimitive := by
  obtain ⟨E₀, hself⟩ := exists_pos_self_phenomMatrix_of_notMem_empty ℱ π hℱ hnot
  exact isAperiodic_phenomMatrix_of_pos_self ℱ π hπ hirr E₀ hself

/-- **Convergence of the phenomenological Metropolis chain** (`splitting.tex:137-143`): if
`phenomMatrix ℱ π` is irreducible and some state `E₀ : ℱ` has positive holding probability, then
`phenomMatrix ℱ π` converges in total variation distance to `condSubDist ℱ π`. -/
theorem tendsto_maxTvDist_phenomMatrix_of_pos_self [Nonempty U] (ℱ : Finset (Finset U))
    (π : Finset U → ℝ) (hπ : ∀ E ∈ ℱ, 0 < π E)
    (hirr : (phenomMatrix ℱ π).IsIrreducible)
    (E₀ : ℱ) (hself : 0 < phenomMatrix ℱ π E₀ E₀) :
    Tendsto ((phenomMatrix ℱ π).maxTvDist (condSubDist ℱ π)) atTop (𝓝 0) := by
  have hS := isStochasticMatrix_phenomMatrix ℱ π hπ
  have hprim := (isAperiodic_phenomMatrix_of_pos_self ℱ π hπ hirr E₀ hself).2
  have hstat := isStationaryMeasure_phenomMatrix ℱ π hπ
  have hsum : 0 < ∑ E ∈ ℱ, π E := Finset.sum_pos (fun E hE ↦ hπ E hE) ⟨E₀.1, E₀.2⟩
  have hprob := isProbDist_condSubDist (fun E hE ↦ (hπ E hE).le) hsum
  exact hprim.tendsto_maxTvDist hS hstat hprob

/-- **Convergence of the phenomenological Metropolis chain under upward closure**
(`splitting.tex:137-143`): if `ℱ` is upward-closed and some state `E₀ : ℱ` has positive holding
probability, then `phenomMatrix ℱ π` converges in total variation distance to `condSubDist ℱ π`. -/
theorem tendsto_maxTvDist_phenomMatrix_of_upwardClosed [Nonempty U] (ℱ : Finset (Finset U))
    (π : Finset U → ℝ) (hπ : ∀ E ∈ ℱ, 0 < π E)
    (hup : ∀ E ∈ ℱ, ∀ E' : Finset U, E ⊆ E' → E' ∈ ℱ)
    (E₀ : ℱ) (hself : 0 < phenomMatrix ℱ π E₀ E₀) :
    Tendsto ((phenomMatrix ℱ π).maxTvDist (condSubDist ℱ π)) atTop (𝓝 0) :=
  tendsto_maxTvDist_phenomMatrix_of_pos_self ℱ π hπ
    (isIrreducible_phenomMatrix_of_upwardClosed ℱ π hπ hup) E₀ hself

/-- **Convergence of the phenomenological Metropolis chain for QEC failing sets**
(`splitting.tex:137-143`): if `phenomMatrix ℱ π` is irreducible, `ℱ` is nonempty, and `∅ ∉ ℱ`,
then `phenomMatrix ℱ π` converges in total variation distance to `condSubDist ℱ π`. -/
theorem tendsto_maxTvDist_phenomMatrix_of_notMem_empty [Nonempty U] (ℱ : Finset (Finset U))
    (π : Finset U → ℝ) (hπ : ∀ E ∈ ℱ, 0 < π E)
    (hirr : (phenomMatrix ℱ π).IsIrreducible) (hℱ : ℱ.Nonempty) (hnot : ∅ ∉ ℱ) :
    Tendsto ((phenomMatrix ℱ π).maxTvDist (condSubDist ℱ π)) atTop (𝓝 0) := by
  obtain ⟨E₀, hself⟩ := exists_pos_self_phenomMatrix_of_notMem_empty ℱ π hℱ hnot
  exact tendsto_maxTvDist_phenomMatrix_of_pos_self ℱ π hπ hirr E₀ hself

/-- **Formalization note (`splitting.tex:143`, `arXiv:2509.13678v4`)**: for the non-monotone
failing set `ℱ = {{0}, {1}}` on `U = Fin 2` and any gate-fault rate `0 < p < 1` under
`π = iidFaultProb (Fin 2) p`, the phenomenological Metropolis chain is stochastic and
reversible, yet not irreducible. -/
theorem not_isIrreducible_phenomMatrix_two {p : ℝ} (hp0 : 0 < p) (hp1 : p < 1) :
    let ℱ : Finset (Finset (Fin 2)) := {{0}, {1}}
    let π : Finset (Fin 2) → ℝ := iidFaultProb (Fin 2) p
    let P := phenomMatrix ℱ π
    IsStochasticMatrix P ∧
      IsReversibleMeasure P (condSubDist ℱ π) ∧
      ¬ P.IsIrreducible := by
  intro ℱ π P
  have hπ : ∀ E ∈ ℱ, 0 < π E := fun E _ ↦
    mul_pos (pow_pos hp0 _) (pow_pos (sub_pos.mpr hp1) _)
  have hS := isStochasticMatrix_phenomMatrix ℱ π hπ
  have hrev := isReversibleMeasure_phenomMatrix ℱ π hπ
  let E₀ : ℱ := ⟨{0}, by simp [ℱ]⟩
  let E₁ : ℱ := ⟨{1}, by simp [ℱ]⟩
  have hne01 : E₀ ≠ E₁ := by
    intro h
    have hval := congrArg Subtype.val h
    have hmem := (Finset.ext_iff.mp hval) (0 : Fin 2)
    simp [E₀, E₁] at hmem
  have hoff0 : ∀ X Y : ℱ, X ≠ Y → P X Y = 0 := by
    intro X Y hne
    dsimp only [P]
    rw [phenomMatrix_apply_of_ne ℱ π hne]
    simp only [ite_eq_right_iff]
    intro ⟨e, he⟩
    exfalso
    have hX := X.2
    have hY := Y.2
    simp only [ℱ, Finset.mem_insert, Finset.mem_singleton] at hX hY
    fin_cases e <;> rcases hX with hX | hX <;> rcases hY with hY | hY
    · exact hne (Subtype.ext (hX.trans hY.symm))
    · dsimp at he; rw [hX, hY] at he; revert he; decide
    · dsimp at he; rw [hX, hY] at he; revert he; decide
    · exact hne (Subtype.ext (hX.trans hY.symm))
    · exact hne (Subtype.ext (hX.trans hY.symm))
    · dsimp at he; rw [hX, hY] at he; revert he; decide
    · dsimp at he; rw [hX, hY] at he; revert he; decide
    · exact hne (Subtype.ext (hX.trans hY.symm))
  have hpow0 : ∀ k : ℕ, P ^ k = 1 := by
    intro k
    have hP1 : P = 1 := by
      ext X Y
      by_cases hXY : X = Y
      · subst hXY
        have hrow := hS.row_sum X
        rw [← Finset.add_sum_erase Finset.univ (P X) (Finset.mem_univ X)] at hrow
        have hzero : ∑ Y ∈ Finset.univ.erase X, P X Y = 0 :=
          Finset.sum_eq_zero fun Y hY ↦ hoff0 X Y (Finset.ne_of_mem_erase hY).symm
        rw [hzero, add_zero] at hrow
        simpa [Matrix.one_apply] using hrow
      · rw [hoff0 X Y hXY, Matrix.one_apply_ne hXY]
    rw [hP1, one_pow]
  refine ⟨hS, hrev, fun hirr ↦ ?_⟩
  obtain ⟨k, _, hk⟩ := (Matrix.isIrreducible_iff_exists_pow_pos hS.nonneg).mp hirr E₀ E₁
  rw [hpow0 k, Matrix.one_apply_ne hne01] at hk
  exact lt_irrefl 0 hk

end PhenomenologicalChain

attribute [nolint defsWithUnderscore] phenomMatrix

end Papers.arxiv_2509_13678
