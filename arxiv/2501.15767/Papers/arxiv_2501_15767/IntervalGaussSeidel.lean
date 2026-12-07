module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Muhammad Maaz, Timothy C. Y. Chan, "Formal
   Verification of Markov Processes with Learned Parameters", arXiv:2501.15767 (v2),
   https://arxiv.org/abs/2501.15767v2. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_15767.BoundPropagation

import TauCeti.LinearAlgebra.Matrix.PerronFrobenius.Nonnegative

/-!
# Interval Gauss-Seidel Method, Interval M-Matrices, and Global Optimality Preservation

This module formalizes the paper-specific interval Bellman specializations, Theorem 4.4,
Corollary D.4, Case-2 boundary counterexamples at the singular spectral-radius threshold, exact
hull attainment and Gauss-Seidel convergence on discounted and substochastic Bellman systems, the
worked two-state Example 4.5 (including the printed-bounds discrepancy), and the global optimality
and extended-real window feasibility preservation of Algorithm 1 and Appendix D.2 from Maaz and
Chan, *Formal Verification of Markov Processes with Learned Parameters* (`arXiv:2501.15767v2`),
under standard Lean axioms. All interval linear system, interval M-matrix, and interval
Gauss-Seidel foundations come directly from `PaperLib`.
-/

public section

open scoped Matrix Topology

namespace Papers.arxiv_2501_15767

noncomputable section

/-! ### 1. Interval Bellman Specializations, Theorem 4.4, Corollary D.4, and Hull Convergence -/

section IntervalBellman

/-- Closed probability interval `[0, 1]` used to clamp transition probability entries. -/
def probabilityInterval : NumericalAnalysis.RealInterval := ⟨0, 1, zero_le_one⟩

/-- Lower endpoint of `probabilityInterval`. -/
@[simp, grind =] theorem probabilityInterval_lo : probabilityInterval.lo = 0 := by rfl

/-- Upper endpoint of `probabilityInterval`. -/
@[simp, grind =] theorem probabilityInterval_hi : probabilityInterval.hi = 1 := by rfl

/-- Membership characterization for `probabilityInterval`. -/
@[simp] theorem mem_probabilityInterval_iff (x : ℝ) :
    probabilityInterval.mem x ↔ 0 ≤ x ∧ x ≤ 1 := by
  rw [NumericalAnalysis.RealInterval.mem_def, probabilityInterval_lo, probabilityInterval_hi]

/-- Closed substochastic entry interval `[0, max 0 α]` used to clamp `Q` entries under a uniform
row-sum bound `∑ j, Q i j ≤ α`. -/
def substochasticEntryInterval (α : ℝ) : NumericalAnalysis.RealInterval :=
  ⟨0, Max.max 0 α, le_max_left 0 α⟩

/-- Lower endpoint of `substochasticEntryInterval α`. -/
@[simp, grind =] theorem substochasticEntryInterval_lo (α : ℝ) :
    (substochasticEntryInterval α).lo = 0 := by rfl

/-- Upper endpoint of `substochasticEntryInterval α`. -/
@[simp, grind =] theorem substochasticEntryInterval_hi (α : ℝ) :
    (substochasticEntryInterval α).hi = Max.max 0 α := by rfl

/-- When `α < 1`, the upper endpoint of `substochasticEntryInterval α` is strictly less than `1`. -/
theorem substochasticEntryInterval_hi_lt_one {α : ℝ} (hα : α < 1) :
    (substochasticEntryInterval α).hi < 1 := by
  rw [substochasticEntryInterval_hi]; exact max_lt zero_lt_one hα

/-- Any entry `q` with `0 ≤ q ≤ α` belongs to `substochasticEntryInterval α`. -/
theorem mem_substochasticEntryInterval {α q : ℝ} (hq0 : 0 ≤ q) (hqα : q ≤ α) :
    (substochasticEntryInterval α).mem q :=
  ⟨hq0, hqα.trans (le_max_right 0 α)⟩

/-- Entrywise clamping of an interval matrix `A` against a bounding interval `bound`. -/
def clampIntervalMatrix {ι κ : Type*} (bound : NumericalAnalysis.RealInterval)
    (A : NumericalAnalysis.IntervalMatrix ι κ) : NumericalAnalysis.IntervalMatrix ι κ :=
  NumericalAnalysis.IntervalMatrix.ofEntry fun i j ↦
    NumericalAnalysis.IntervalMatrix.clampInterval bound (A.entry i j)

/-- Entry evaluation of `clampIntervalMatrix`. -/
@[simp, grind =] theorem clampIntervalMatrix_entry {ι κ : Type*}
    (bound : NumericalAnalysis.RealInterval) (A : NumericalAnalysis.IntervalMatrix ι κ)
    (i : ι) (j : κ) :
    (clampIntervalMatrix bound A).entry i j =
      NumericalAnalysis.IntervalMatrix.clampInterval bound (A.entry i j) := by
  rw [clampIntervalMatrix, NumericalAnalysis.IntervalMatrix.entry_ofEntry]

/-- Every upper endpoint of `clampIntervalMatrix bound A` is at most `bound.hi`. -/
theorem clampIntervalMatrix_hi_le_bound_hi {ι κ : Type*}
    (bound : NumericalAnalysis.RealInterval) (A : NumericalAnalysis.IntervalMatrix ι κ)
    (i : ι) (j : κ) :
    (clampIntervalMatrix bound A).hi i j ≤ bound.hi := by
  rw [← NumericalAnalysis.IntervalMatrix.entry_hi, clampIntervalMatrix_entry]
  exact NumericalAnalysis.IntervalMatrix.clampInterval_hi_le_hi bound (A.entry i j)

/-- Clamping preserves membership of any matrix `M ∈ A` whose entries lie in `bound`. -/
theorem mem_clampIntervalMatrix {ι κ : Type*} {bound : NumericalAnalysis.RealInterval}
    {A : NumericalAnalysis.IntervalMatrix ι κ} {M : Matrix ι κ ℝ}
    (hbound : ∀ i j, bound.mem (M i j)) (hM : A.mem M) :
    (clampIntervalMatrix bound A).mem M := by
  rw [NumericalAnalysis.IntervalMatrix.mem_iff_forall_mem_entry]
  intro i j; rw [clampIntervalMatrix_entry]
  exact NumericalAnalysis.IntervalMatrix.mem_clampInterval (hbound i j)
    ((NumericalAnalysis.IntervalMatrix.mem_iff_forall_mem_entry A M).mp hM i j)

section ZeroDivisionFreedom

variable {ι τ : Type*}

/-- Zero-division freedom for `oneSub (smulIntervalMatrix lam _ PBox)` (`main.tex:656`). -/
theorem diag_lo_pos_oneSub_smul [DecidableEq ι] {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    {PBox : NumericalAnalysis.IntervalMatrix ι ι} {i : ι} (hPii : PBox.hi i i ≤ 1) :
    0 < 1 - lam ∧
      1 - lam ≤ (NumericalAnalysis.IntervalMatrix.oneSub
        (smulIntervalMatrix lam hlam.1.le PBox)).lo i i ∧
      0 < (NumericalAnalysis.IntervalMatrix.oneSub
        (smulIntervalMatrix lam hlam.1.le PBox)).lo i i ∧
      ¬ ((NumericalAnalysis.IntervalMatrix.oneSub
        (smulIntervalMatrix lam hlam.1.le PBox)).entry i i).mem 0 := by
  have h1 : 0 < 1 - lam := sub_pos.mpr hlam.2
  have h2 : 1 - lam ≤ (NumericalAnalysis.IntervalMatrix.oneSub
      (smulIntervalMatrix lam hlam.1.le PBox)).lo i i := by
    rw [NumericalAnalysis.IntervalMatrix.oneSub_lo, Matrix.sub_apply, Matrix.one_apply_eq,
      smulIntervalMatrix_hi, Matrix.smul_apply, smul_eq_mul]
    linarith [mul_le_mul_of_nonneg_left hPii hlam.1.le]
  refine ⟨h1, h2, h1.trans_le h2, fun h0 ↦ ?_⟩
  rw [NumericalAnalysis.RealInterval.mem_def, NumericalAnalysis.IntervalMatrix.entry_lo] at h0
  linarith [h0.1]

/-- Zero-division freedom for `oneSub (clampIntervalMatrix (substochasticEntryInterval α) QBox)`
(`main.tex:711`) directly from `α < 1`. -/
theorem diag_lo_pos_oneSub_clamped [DecidableEq τ] {α : ℝ} (hα : α < 1)
    (QBox : NumericalAnalysis.IntervalMatrix τ τ) (i : τ) :
    0 < 1 - Max.max 0 α ∧
      1 - Max.max 0 α ≤ (NumericalAnalysis.IntervalMatrix.oneSub
        (clampIntervalMatrix (substochasticEntryInterval α) QBox)).lo i i ∧
      0 < (NumericalAnalysis.IntervalMatrix.oneSub
        (clampIntervalMatrix (substochasticEntryInterval α) QBox)).lo i i ∧
      ¬ ((NumericalAnalysis.IntervalMatrix.oneSub
        (clampIntervalMatrix (substochasticEntryInterval α) QBox)).entry i i).mem 0 := by
  have h1 : 0 < 1 - Max.max 0 α := sub_pos.mpr (max_lt zero_lt_one hα)
  have hhi : (clampIntervalMatrix (substochasticEntryInterval α) QBox).hi i i ≤ Max.max 0 α := by
    simpa [substochasticEntryInterval_hi] using
      clampIntervalMatrix_hi_le_bound_hi (substochasticEntryInterval α) QBox i i
  have h2 : 1 - Max.max 0 α ≤ (NumericalAnalysis.IntervalMatrix.oneSub
      (clampIntervalMatrix (substochasticEntryInterval α) QBox)).lo i i := by
    rw [NumericalAnalysis.IntervalMatrix.oneSub_lo, Matrix.sub_apply, Matrix.one_apply_eq]; linarith
  refine ⟨h1, h2, h1.trans_le h2, fun h0 ↦ ?_⟩
  rw [NumericalAnalysis.RealInterval.mem_def, NumericalAnalysis.IntervalMatrix.entry_lo] at h0
  linarith [h0.1]

end ZeroDivisionFreedom

section SpectralCharacterizations

variable {ι τ : Type*} [Fintype ι] [DecidableEq ι] [Fintype τ] [DecidableEq τ]

/-- Weak interval M-matrix characterization for `oneSub (smulIntervalMatrix lam _ PBox)`:
`(oneSub (smulIntervalMatrix lam _ PBox)).IsWeakIntervalMMatrix ↔ PBox.hi.perronRoot ≤ 1 / lam`. -/
theorem isWeakIntervalMMatrix_oneSub_smul_iff
    {PBox : NumericalAnalysis.IntervalMatrix ι ι} (hP_nonneg : ∀ i j, 0 ≤ PBox.lo i j)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    (NumericalAnalysis.IntervalMatrix.oneSub
      (smulIntervalMatrix lam hlam.1.le PBox)).IsWeakIntervalMMatrix ↔
      PBox.hi.perronRoot ≤ 1 / lam := by
  have hN_nonneg : ∀ i j, 0 ≤ (smulIntervalMatrix lam hlam.1.le PBox).lo i j :=
    fun i j ↦ mul_nonneg hlam.1.le (hP_nonneg i j)
  have hP_hi : ∀ i j, 0 ≤ PBox.hi i j := fun i j ↦ (hP_nonneg i j).trans (PBox.le i j)
  rw [NumericalAnalysis.IntervalMatrix.isWeakIntervalMMatrix_oneSub_iff hN_nonneg,
    smulIntervalMatrix_hi,
    NumericalAnalysis.IntervalMatrix.perronRoot_smul_of_nonneg hlam.1.le hP_hi,
    le_div_iff₀' hlam.1]

/-- Nonsingular interval M-matrix characterization (Theorem 4.4, `main.tex:304-307`) for
`oneSub (smulIntervalMatrix lam _ PBox)`. -/
theorem isIntervalMMatrix_oneSub_smul_iff
    {PBox : NumericalAnalysis.IntervalMatrix ι ι} (hP_nonneg : ∀ i j, 0 ≤ PBox.lo i j)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) :
    (NumericalAnalysis.IntervalMatrix.oneSub
      (smulIntervalMatrix lam hlam.1.le PBox)).IsIntervalMMatrix ↔
      PBox.hi.perronRoot < 1 / lam := by
  have hN_nonneg : ∀ i j, 0 ≤ (smulIntervalMatrix lam hlam.1.le PBox).lo i j :=
    fun i j ↦ mul_nonneg hlam.1.le (hP_nonneg i j)
  have hP_hi : ∀ i j, 0 ≤ PBox.hi i j := fun i j ↦ (hP_nonneg i j).trans (PBox.le i j)
  rw [NumericalAnalysis.IntervalMatrix.isIntervalMMatrix_oneSub_iff hN_nonneg,
    smulIntervalMatrix_hi,
    NumericalAnalysis.IntervalMatrix.perronRoot_smul_of_nonneg hlam.1.le hP_hi,
    lt_div_iff₀' hlam.1]

/-- Sufficient spectral condition (`main.tex:309`): if `PBox.hi.perronRoot ≤ 1` and
`lam ∈ (0, 1)`, then `oneSub (smulIntervalMatrix lam _ PBox)` is a nonsingular interval M-matrix. -/
theorem isIntervalMMatrix_oneSub_smul_of_perronRoot_le_one
    {PBox : NumericalAnalysis.IntervalMatrix ι ι} (hP_nonneg : ∀ i j, 0 ≤ PBox.lo i j)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hρ : PBox.hi.perronRoot ≤ 1) :
    (NumericalAnalysis.IntervalMatrix.oneSub
      (smulIntervalMatrix lam hlam.1.le PBox)).IsIntervalMMatrix :=
  (isIntervalMMatrix_oneSub_smul_iff hP_nonneg hlam).mpr
    (hρ.trans_lt ((one_lt_div hlam.1).mpr hlam.2))

/-- Sufficient row-sum condition (`main.tex:309`): if every row sum of `PBox.hi` is at most `1`
and `lam ∈ (0, 1)`, then `oneSub (smulIntervalMatrix lam _ PBox)` is a nonsingular interval
M-matrix. -/
theorem isIntervalMMatrix_oneSub_smul_of_rowSum_le_one
    {PBox : NumericalAnalysis.IntervalMatrix ι ι} (hP_nonneg : ∀ i j, 0 ≤ PBox.lo i j)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hrow : ∀ i, ∑ j, PBox.hi i j ≤ 1) :
    (NumericalAnalysis.IntervalMatrix.oneSub
      (smulIntervalMatrix lam hlam.1.le PBox)).IsIntervalMMatrix := by
  refine isIntervalMMatrix_oneSub_smul_of_perronRoot_le_one hP_nonneg hlam ?_
  rcases isEmpty_or_nonempty ι with _ | _
  · rw [Matrix.perronRoot_eq_zero_of_isEmpty]; exact zero_le_one
  · exact perronRoot_le_of_rowSum_le (fun i j ↦ (hP_nonneg i j).trans (PBox.le i j)) hrow

/-- Weak interval M-matrix characterization for `oneSub QBox` (Corollary D.4, `main.tex:715-720`).
-/
theorem isWeakIntervalMMatrix_oneSub_iff
    {QBox : NumericalAnalysis.IntervalMatrix τ τ} (hQ_nonneg : ∀ i j, 0 ≤ QBox.lo i j) :
    (NumericalAnalysis.IntervalMatrix.oneSub QBox).IsWeakIntervalMMatrix ↔
      QBox.hi.perronRoot ≤ 1 :=
  NumericalAnalysis.IntervalMatrix.isWeakIntervalMMatrix_oneSub_iff hQ_nonneg

/-- Nonsingular interval M-matrix characterization for `oneSub QBox` (Corollary D.4,
`main.tex:715-720`). -/
theorem isIntervalMMatrix_oneSub_iff
    {QBox : NumericalAnalysis.IntervalMatrix τ τ} (hQ_nonneg : ∀ i j, 0 ≤ QBox.lo i j) :
    (NumericalAnalysis.IntervalMatrix.oneSub QBox).IsIntervalMMatrix ↔
      QBox.hi.perronRoot < 1 :=
  NumericalAnalysis.IntervalMatrix.isIntervalMMatrix_oneSub_iff hQ_nonneg

end SpectralCharacterizations

section BoundaryCounterexamples

/-- Case-2 boundary counterexample on `Fin 2` at `PBox.hi.perronRoot = 1 / λ`
(`main.tex:302-307`). -/
theorem exists_rowStochastic_perronRoot_eq_inv_lam_not_isIntervalMMatrix :
    ∃ (lam : ℝ) (P : Matrix (Fin 2) (Fin 2) ℝ)
      (PBox : NumericalAnalysis.IntervalMatrix (Fin 2) (Fin 2))
      (hlam : lam ∈ Set.Ioo (0 : ℝ) 1),
      P ∈ Matrix.rowStochastic ℝ (Fin 2) ∧ PBox.mem P ∧
      (∀ i j, 0 ≤ PBox.lo i j ∧ PBox.hi i j ≤ 1) ∧ PBox.hi.perronRoot = 1 / lam ∧
      (NumericalAnalysis.IntervalMatrix.oneSub
        (smulIntervalMatrix lam hlam.1.le PBox)).IsWeakIntervalMMatrix ∧
      (NumericalAnalysis.IntervalMatrix.oneSub
        (smulIntervalMatrix lam hlam.1.le PBox)).lo.det = 0 ∧
      ¬ IsUnit (NumericalAnalysis.IntervalMatrix.oneSub
        (smulIntervalMatrix lam hlam.1.le PBox)).lo ∧
      ¬ (NumericalAnalysis.IntervalMatrix.oneSub
        (smulIntervalMatrix lam hlam.1.le PBox)).IsIntervalMMatrix := by
  let lam : ℝ := 1 / 2
  let P : Matrix (Fin 2) (Fin 2) ℝ := Matrix.completeConsensus (Fin 2)
  let PMax : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 : ℝ), 1], ![1, 1]]
  let PBox : NumericalAnalysis.IntervalMatrix (Fin 2) (Fin 2) :=
    ⟨P, PMax, fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [P, PMax, Matrix.completeConsensus_apply]⟩
  have hlam : lam ∈ Set.Ioo (0 : ℝ) 1 := by norm_num [lam]
  have hPMin_nn : ∀ i j, 0 ≤ PBox.lo i j := fun i j ↦ by simp [PBox, P]
  have hρ : PBox.hi.perronRoot = 1 / lam := by
    have h1 : PBox.hi.perronRoot = 2 :=
      perronRoot_eq_of_rowSum_eq
        (fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [PBox, PMax]) (by norm_num)
        (fun i ↦ by fin_cases i <;> norm_num [PBox, PMax, Fin.sum_univ_two])
    rw [h1]; norm_num [lam]
  have hdet : (NumericalAnalysis.IntervalMatrix.oneSub
      (smulIntervalMatrix lam hlam.1.le PBox)).lo.det = 0 := by
    rw [NumericalAnalysis.IntervalMatrix.oneSub_lo, smulIntervalMatrix_hi, Matrix.det_fin_two]
    norm_num [lam, PBox, PMax]
  refine ⟨lam, P, PBox, hlam, Matrix.completeConsensus_mem_rowStochastic, PBox.mem_lo, ?_, hρ,
    (isWeakIntervalMMatrix_oneSub_smul_iff hPMin_nn hlam).mpr hρ.le, hdet, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;>
      norm_num [PBox, P, PMax, Matrix.completeConsensus_apply]
  · rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact not_isUnit_zero
  · rw [isIntervalMMatrix_oneSub_smul_iff hPMin_nn hlam, hρ]; exact lt_irrefl _

/-- Case-2 boundary counterexample on `Fin 2` at `QBox.hi.perronRoot = 1`
(`main.tex:715-720`). -/
theorem exists_strictlyRowSubstochastic_perronRoot_eq_one_not_isIntervalMMatrix :
    ∃ (Q : Matrix (Fin 2) (Fin 2) ℝ)
      (QBox : NumericalAnalysis.IntervalMatrix (Fin 2) (Fin 2)),
      IsUniformStrictlyRowSubstochastic Q ∧ QBox.mem Q ∧
      (∀ i j, 0 ≤ QBox.lo i j ∧ QBox.hi i j < 1) ∧ QBox.hi.perronRoot = 1 ∧
      (NumericalAnalysis.IntervalMatrix.oneSub QBox).IsWeakIntervalMMatrix ∧
      (NumericalAnalysis.IntervalMatrix.oneSub QBox).lo.det = 0 ∧
      ¬ IsUnit (NumericalAnalysis.IntervalMatrix.oneSub QBox).lo ∧
      ¬ (NumericalAnalysis.IntervalMatrix.oneSub QBox).IsIntervalMMatrix := by
  let Q : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 4 : ℝ), 1 / 4], ![1 / 4, 1 / 4]]
  let QMax : Matrix (Fin 2) (Fin 2) ℝ := Matrix.completeConsensus (Fin 2)
  let QBox : NumericalAnalysis.IntervalMatrix (Fin 2) (Fin 2) :=
    ⟨Q, QMax, fun i j ↦ by
      fin_cases i <;> fin_cases j <;> norm_num [Q, QMax, Matrix.completeConsensus_apply]⟩
  have hQ : IsUniformStrictlyRowSubstochastic Q := isUniformStrictlyRowSubstochastic_iff.mpr
    ⟨fun i j ↦ by fin_cases i <;> fin_cases j <;> norm_num [Q],
      fun i ↦ by fin_cases i <;> norm_num [Q, Fin.sum_univ_two]⟩
  have hQ_nn : ∀ i j, 0 ≤ QBox.lo i j := hQ.nonneg
  have hρ : QBox.hi.perronRoot = 1 :=
    Matrix.perronRoot_eq_one_of_mem_rowStochastic Matrix.completeConsensus_mem_rowStochastic
  have hdet : (NumericalAnalysis.IntervalMatrix.oneSub QBox).lo.det = 0 := by
    rw [NumericalAnalysis.IntervalMatrix.oneSub_lo, Matrix.det_fin_two]
    norm_num [QBox, QMax, Matrix.completeConsensus_apply]
  refine ⟨Q, QBox, hQ, QBox.mem_lo, ?_, hρ,
    (isWeakIntervalMMatrix_oneSub_iff hQ_nn).mpr hρ.le, hdet, ?_, ?_⟩
  · intro i j; fin_cases i <;> fin_cases j <;>
      norm_num [QBox, Q, QMax, Matrix.completeConsensus_apply]
  · rw [Matrix.isUnit_iff_isUnit_det, hdet]; exact not_isUnit_zero
  · rw [isIntervalMMatrix_oneSub_iff hQ_nn, hρ]; exact lt_irrefl 1

end BoundaryCounterexamples

section HullAndConvergence

variable {ι τ σ : Type*}

/-- Nonnegativity of `(smulIntervalMatrix lam hlam PBox).lo` when `0 ≤ PBox.lo`. -/
theorem smul_lo_nonneg {lam : ℝ} (hlam : 0 ≤ lam)
    {PBox : NumericalAnalysis.IntervalMatrix ι ι} (hP_nonneg : ∀ i j, 0 ≤ PBox.lo i j) :
    ∀ i j, 0 ≤ (smulIntervalMatrix lam hlam PBox).lo i j :=
  fun i j ↦ mul_nonneg hlam (hP_nonneg i j)

/-- `(smulIntervalMatrix lam _ PBox).hi.perronRoot < 1` when `PBox.hi.perronRoot < 1 / lam`. -/
theorem smul_perronRoot_lt_one [Fintype ι] {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    {PBox : NumericalAnalysis.IntervalMatrix ι ι} (hP_nonneg : ∀ i j, 0 ≤ PBox.lo i j)
    (hρ : PBox.hi.perronRoot < 1 / lam) :
    (smulIntervalMatrix lam hlam.1.le PBox).hi.perronRoot < 1 := by
  have hP_hi : ∀ i j, 0 ≤ PBox.hi i j := fun i j ↦ (hP_nonneg i j).trans (PBox.le i j)
  rw [smulIntervalMatrix_hi,
    NumericalAnalysis.IntervalMatrix.perronRoot_smul_of_nonneg hlam.1.le hP_hi]
  exact (lt_div_iff₀' hlam.1).mp hρ

/-- Exact solution hull for `(I - λ [P]) v = [r]` when `0 ≤ PBox.lo`, `lam ∈ (0, 1)`,
`PBox.hi.perronRoot < 1 / lam`, and `0 ≤ rBox.lo`. -/
theorem isSolutionHull_oneSub_smul [Fintype ι] [DecidableEq ι]
    (PBox : NumericalAnalysis.IntervalMatrix ι ι)
    (hP_nonneg : ∀ i j, 0 ≤ PBox.lo i j) {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1)
    (hρ : PBox.hi.perronRoot < 1 / lam) (rBox : ι → NumericalAnalysis.RealInterval)
    (hr_nonneg : ∀ i, 0 ≤ (rBox i).lo) :
    NumericalAnalysis.IntervalMatrix.IsSolutionHull
      (NumericalAnalysis.IntervalMatrix.oneSub (smulIntervalMatrix lam hlam.1.le PBox)) rBox
      (NumericalAnalysis.IntervalMatrix.intervalMMatrixHullBox
        (smulIntervalMatrix lam hlam.1.le PBox) (smul_lo_nonneg hlam.1.le hP_nonneg)
        (smul_perronRoot_lt_one hlam hP_nonneg hρ) rBox hr_nonneg) :=
  NumericalAnalysis.IntervalMatrix.isSolutionHull_oneSub
    (smulIntervalMatrix lam hlam.1.le PBox) (smul_lo_nonneg hlam.1.le hP_nonneg)
    (smul_perronRoot_lt_one hlam hP_nonneg hρ) rBox hr_nonneg

/-- Monotone convergence of Gauss-Seidel lower endpoints to the discounted hull lower endpoints.
-/
theorem tendsto_gaussSeidelIter_lo_oneSub_smul [Fintype ι] [LinearOrder ι]
    (PBox : NumericalAnalysis.IntervalMatrix ι ι) (hP_nonneg : ∀ i j, 0 ≤ PBox.lo i j)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hρ : PBox.hi.perronRoot < 1 / lam)
    (rBox : ι → NumericalAnalysis.RealInterval) (hr_nonneg : ∀ i, 0 ≤ (rBox i).lo)
    (xBox : ι → NumericalAnalysis.RealInterval)
    (henc : NumericalAnalysis.IntervalMatrix.IsSolutionEnclosure
      (NumericalAnalysis.IntervalMatrix.oneSub (smulIntervalMatrix lam hlam.1.le PBox)) rBox xBox)
    (hx_nonneg : ∀ i, 0 ≤ (xBox i).lo) (i : ι) :
    Filter.Tendsto
      (fun k ↦ (NumericalAnalysis.IntervalMatrix.gaussSeidelIter
        (NumericalAnalysis.IntervalMatrix.oneSub (smulIntervalMatrix lam hlam.1.le PBox))
        (NumericalAnalysis.IntervalMatrix.diag_lo_pos_oneSub_of_perronRoot_lt_one
          (smul_lo_nonneg hlam.1.le hP_nonneg) (smul_perronRoot_lt_one hlam hP_nonneg hρ))
        rBox k xBox i).lo)
      Filter.atTop
      (nhds ((NumericalAnalysis.IntervalMatrix.intervalMMatrixHullBox
        (smulIntervalMatrix lam hlam.1.le PBox) (smul_lo_nonneg hlam.1.le hP_nonneg)
        (smul_perronRoot_lt_one hlam hP_nonneg hρ) rBox hr_nonneg i).lo)) :=
  NumericalAnalysis.IntervalMatrix.tendsto_gaussSeidelIter_lo_intervalMMatrixHullBox
    (smulIntervalMatrix lam hlam.1.le PBox) (smul_lo_nonneg hlam.1.le hP_nonneg)
    (smul_perronRoot_lt_one hlam hP_nonneg hρ) rBox hr_nonneg xBox henc hx_nonneg i

/-- Antitone convergence of Gauss-Seidel upper endpoints to the discounted hull upper endpoints. -/
theorem tendsto_gaussSeidelIter_hi_oneSub_smul [Fintype ι] [LinearOrder ι]
    (PBox : NumericalAnalysis.IntervalMatrix ι ι) (hP_nonneg : ∀ i j, 0 ≤ PBox.lo i j)
    {lam : ℝ} (hlam : lam ∈ Set.Ioo (0 : ℝ) 1) (hρ : PBox.hi.perronRoot < 1 / lam)
    (rBox : ι → NumericalAnalysis.RealInterval) (hr_nonneg : ∀ i, 0 ≤ (rBox i).lo)
    (xBox : ι → NumericalAnalysis.RealInterval)
    (henc : NumericalAnalysis.IntervalMatrix.IsSolutionEnclosure
      (NumericalAnalysis.IntervalMatrix.oneSub (smulIntervalMatrix lam hlam.1.le PBox)) rBox xBox)
    (hx_nonneg : ∀ i, 0 ≤ (xBox i).lo) (i : ι) :
    Filter.Tendsto
      (fun k ↦ (NumericalAnalysis.IntervalMatrix.gaussSeidelIter
        (NumericalAnalysis.IntervalMatrix.oneSub (smulIntervalMatrix lam hlam.1.le PBox))
        (NumericalAnalysis.IntervalMatrix.diag_lo_pos_oneSub_of_perronRoot_lt_one
          (smul_lo_nonneg hlam.1.le hP_nonneg) (smul_perronRoot_lt_one hlam hP_nonneg hρ))
        rBox k xBox i).hi)
      Filter.atTop
      (nhds ((NumericalAnalysis.IntervalMatrix.intervalMMatrixHullBox
        (smulIntervalMatrix lam hlam.1.le PBox) (smul_lo_nonneg hlam.1.le hP_nonneg)
        (smul_perronRoot_lt_one hlam hP_nonneg hρ) rBox hr_nonneg i).hi)) :=
  NumericalAnalysis.IntervalMatrix.tendsto_gaussSeidelIter_hi_intervalMMatrixHullBox
    (smulIntervalMatrix lam hlam.1.le PBox) (smul_lo_nonneg hlam.1.le hP_nonneg)
    (smul_perronRoot_lt_one hlam hP_nonneg hρ) rBox hr_nonneg xBox henc hx_nonneg i

/-- Lower endpoint nonnegativity for the summed reachability right-hand side `intervalSum`. -/
theorem reachabilityRHS_lo_nonneg [Fintype σ] (RBox : NumericalAnalysis.IntervalMatrix τ σ)
    (hR_nonneg : ∀ i k, 0 ≤ RBox.lo i k) (i : τ) :
    0 ≤ (NumericalAnalysis.IntervalMatrix.intervalSum Finset.univ
      (fun k ↦ RBox.entry i k)).lo := by
  rw [NumericalAnalysis.IntervalMatrix.intervalSum_lo]
  exact Finset.sum_nonneg fun k _ ↦ by simpa using hR_nonneg i k

/-- Exact solution hull for the substochastic reachability system `(I - [Q]) v = [R] 1`. -/
theorem isSolutionHull_oneSub_reachability [Fintype τ] [DecidableEq τ] [Fintype σ]
    (QBox : NumericalAnalysis.IntervalMatrix τ τ)
    (hQ_nonneg : ∀ i j, 0 ≤ QBox.lo i j) (hρ : QBox.hi.perronRoot < 1)
    (RBox : NumericalAnalysis.IntervalMatrix τ σ) (hR_nonneg : ∀ i k, 0 ≤ RBox.lo i k) :
    let bBox := fun i ↦ NumericalAnalysis.IntervalMatrix.intervalSum Finset.univ
      (fun k ↦ RBox.entry i k)
    NumericalAnalysis.IntervalMatrix.IsSolutionHull
      (NumericalAnalysis.IntervalMatrix.oneSub QBox) bBox
      (NumericalAnalysis.IntervalMatrix.intervalMMatrixHullBox QBox hQ_nonneg hρ bBox
        (reachabilityRHS_lo_nonneg RBox hR_nonneg)) :=
  NumericalAnalysis.IntervalMatrix.isSolutionHull_oneSub QBox hQ_nonneg hρ _
    (reachabilityRHS_lo_nonneg RBox hR_nonneg)

/-- Monotone convergence of Gauss-Seidel lower endpoints to the reachability hull lower endpoints.
-/
theorem tendsto_gaussSeidelIter_lo_oneSub_reachability [Fintype τ] [LinearOrder τ] [Fintype σ]
    (QBox : NumericalAnalysis.IntervalMatrix τ τ) (hQ_nonneg : ∀ i j, 0 ≤ QBox.lo i j)
    (hρ : QBox.hi.perronRoot < 1) (RBox : NumericalAnalysis.IntervalMatrix τ σ)
    (hR_nonneg : ∀ i k, 0 ≤ RBox.lo i k) (xBox : τ → NumericalAnalysis.RealInterval)
    (henc : NumericalAnalysis.IntervalMatrix.IsSolutionEnclosure
      (NumericalAnalysis.IntervalMatrix.oneSub QBox)
      (fun i ↦ NumericalAnalysis.IntervalMatrix.intervalSum Finset.univ (fun k ↦ RBox.entry i k))
      xBox)
    (hx_nonneg : ∀ i, 0 ≤ (xBox i).lo) (i : τ) :
    let bBox := fun i ↦ NumericalAnalysis.IntervalMatrix.intervalSum Finset.univ
      (fun k ↦ RBox.entry i k)
    Filter.Tendsto
      (fun k ↦ (NumericalAnalysis.IntervalMatrix.gaussSeidelIter
        (NumericalAnalysis.IntervalMatrix.oneSub QBox)
        (NumericalAnalysis.IntervalMatrix.diag_lo_pos_oneSub_of_perronRoot_lt_one hQ_nonneg hρ)
        bBox k xBox i).lo)
      Filter.atTop
      (nhds ((NumericalAnalysis.IntervalMatrix.intervalMMatrixHullBox QBox hQ_nonneg hρ bBox
        (reachabilityRHS_lo_nonneg RBox hR_nonneg) i).lo)) :=
  NumericalAnalysis.IntervalMatrix.tendsto_gaussSeidelIter_lo_intervalMMatrixHullBox
    QBox hQ_nonneg hρ _ (reachabilityRHS_lo_nonneg RBox hR_nonneg) xBox henc hx_nonneg i

/-- Antitone convergence of Gauss-Seidel upper endpoints to the reachability hull upper endpoints.
-/
theorem tendsto_gaussSeidelIter_hi_oneSub_reachability [Fintype τ] [LinearOrder τ] [Fintype σ]
    (QBox : NumericalAnalysis.IntervalMatrix τ τ) (hQ_nonneg : ∀ i j, 0 ≤ QBox.lo i j)
    (hρ : QBox.hi.perronRoot < 1) (RBox : NumericalAnalysis.IntervalMatrix τ σ)
    (hR_nonneg : ∀ i k, 0 ≤ RBox.lo i k) (xBox : τ → NumericalAnalysis.RealInterval)
    (henc : NumericalAnalysis.IntervalMatrix.IsSolutionEnclosure
      (NumericalAnalysis.IntervalMatrix.oneSub QBox)
      (fun i ↦ NumericalAnalysis.IntervalMatrix.intervalSum Finset.univ (fun k ↦ RBox.entry i k))
      xBox)
    (hx_nonneg : ∀ i, 0 ≤ (xBox i).lo) (i : τ) :
    let bBox := fun i ↦ NumericalAnalysis.IntervalMatrix.intervalSum Finset.univ
      (fun k ↦ RBox.entry i k)
    Filter.Tendsto
      (fun k ↦ (NumericalAnalysis.IntervalMatrix.gaussSeidelIter
        (NumericalAnalysis.IntervalMatrix.oneSub QBox)
        (NumericalAnalysis.IntervalMatrix.diag_lo_pos_oneSub_of_perronRoot_lt_one hQ_nonneg hρ)
        bBox k xBox i).hi)
      Filter.atTop
      (nhds ((NumericalAnalysis.IntervalMatrix.intervalMMatrixHullBox QBox hQ_nonneg hρ bBox
        (reachabilityRHS_lo_nonneg RBox hR_nonneg) i).hi)) :=
  NumericalAnalysis.IntervalMatrix.tendsto_gaussSeidelIter_hi_intervalMMatrixHullBox
    QBox hQ_nonneg hρ _ (reachabilityRHS_lo_nonneg RBox hR_nonneg) xBox henc hx_nonneg i

/-- Nonnegativity of the lower endpoint of the singleton interval `1`. -/
theorem singleton_one_lo_nonneg (_ : τ) :
    0 ≤ (NumericalAnalysis.RealInterval.singleton (1 : ℝ)).lo := by
  rw [NumericalAnalysis.RealInterval.singleton_lo]; exact zero_le_one

/-- Exact solution hull for the substochastic expected hitting-time system `(I - [Q]) v = 1`. -/
theorem isSolutionHull_oneSub_hittingTime [Fintype τ] [DecidableEq τ]
    (QBox : NumericalAnalysis.IntervalMatrix τ τ)
    (hQ_nonneg : ∀ i j, 0 ≤ QBox.lo i j) (hρ : QBox.hi.perronRoot < 1) :
    let oneBox : τ → NumericalAnalysis.RealInterval :=
      fun _ ↦ NumericalAnalysis.RealInterval.singleton 1
    NumericalAnalysis.IntervalMatrix.IsSolutionHull
      (NumericalAnalysis.IntervalMatrix.oneSub QBox) oneBox
      (NumericalAnalysis.IntervalMatrix.intervalMMatrixHullBox QBox hQ_nonneg hρ oneBox
        singleton_one_lo_nonneg) :=
  NumericalAnalysis.IntervalMatrix.isSolutionHull_oneSub QBox hQ_nonneg hρ _
    singleton_one_lo_nonneg

/-- Monotone convergence of Gauss-Seidel lower endpoints to the hitting-time hull lower endpoints.
-/
theorem tendsto_gaussSeidelIter_lo_oneSub_hittingTime [Fintype τ] [LinearOrder τ]
    (QBox : NumericalAnalysis.IntervalMatrix τ τ) (hQ_nonneg : ∀ i j, 0 ≤ QBox.lo i j)
    (hρ : QBox.hi.perronRoot < 1) (xBox : τ → NumericalAnalysis.RealInterval)
    (henc : NumericalAnalysis.IntervalMatrix.IsSolutionEnclosure
      (NumericalAnalysis.IntervalMatrix.oneSub QBox)
      (fun _ ↦ NumericalAnalysis.RealInterval.singleton 1) xBox)
    (hx_nonneg : ∀ i, 0 ≤ (xBox i).lo) (i : τ) :
    let oneBox : τ → NumericalAnalysis.RealInterval :=
      fun _ ↦ NumericalAnalysis.RealInterval.singleton 1
    Filter.Tendsto
      (fun k ↦ (NumericalAnalysis.IntervalMatrix.gaussSeidelIter
        (NumericalAnalysis.IntervalMatrix.oneSub QBox)
        (NumericalAnalysis.IntervalMatrix.diag_lo_pos_oneSub_of_perronRoot_lt_one hQ_nonneg hρ)
        oneBox k xBox i).lo)
      Filter.atTop
      (nhds ((NumericalAnalysis.IntervalMatrix.intervalMMatrixHullBox QBox hQ_nonneg hρ oneBox
        singleton_one_lo_nonneg i).lo)) :=
  NumericalAnalysis.IntervalMatrix.tendsto_gaussSeidelIter_lo_intervalMMatrixHullBox
    QBox hQ_nonneg hρ _ singleton_one_lo_nonneg xBox henc hx_nonneg i

/-- Antitone convergence of Gauss-Seidel upper endpoints to the hitting-time hull upper endpoints.
-/
theorem tendsto_gaussSeidelIter_hi_oneSub_hittingTime [Fintype τ] [LinearOrder τ]
    (QBox : NumericalAnalysis.IntervalMatrix τ τ) (hQ_nonneg : ∀ i j, 0 ≤ QBox.lo i j)
    (hρ : QBox.hi.perronRoot < 1) (xBox : τ → NumericalAnalysis.RealInterval)
    (henc : NumericalAnalysis.IntervalMatrix.IsSolutionEnclosure
      (NumericalAnalysis.IntervalMatrix.oneSub QBox)
      (fun _ ↦ NumericalAnalysis.RealInterval.singleton 1) xBox)
    (hx_nonneg : ∀ i, 0 ≤ (xBox i).lo) (i : τ) :
    let oneBox : τ → NumericalAnalysis.RealInterval :=
      fun _ ↦ NumericalAnalysis.RealInterval.singleton 1
    Filter.Tendsto
      (fun k ↦ (NumericalAnalysis.IntervalMatrix.gaussSeidelIter
        (NumericalAnalysis.IntervalMatrix.oneSub QBox)
        (NumericalAnalysis.IntervalMatrix.diag_lo_pos_oneSub_of_perronRoot_lt_one hQ_nonneg hρ)
        oneBox k xBox i).hi)
      Filter.atTop
      (nhds ((NumericalAnalysis.IntervalMatrix.intervalMMatrixHullBox QBox hQ_nonneg hρ oneBox
        singleton_one_lo_nonneg i).hi)) :=
  NumericalAnalysis.IntervalMatrix.tendsto_gaussSeidelIter_hi_intervalMMatrixHullBox
    QBox hQ_nonneg hρ _ singleton_one_lo_nonneg xBox henc hx_nonneg i

end HullAndConvergence

end IntervalBellman

/-! ### 2. Worked Two-State Example 4.5 (`main.tex:311-358`) -/

section Example45

/-- Discount factor `λ = 0.97 = 97 / 100` for Example 4.5. -/
def example45Lam : ℝ := 97 / 100
/-- Definitional expansion of `example45Lam`. -/
theorem example45Lam_def : example45Lam = 97 / 100 := by rfl
/-- `example45Lam ∈ (0, 1)`. -/
theorem example45Lam_mem_Ioo : example45Lam ∈ Set.Ioo (0 : ℝ) 1 := by
  rw [example45Lam_def]; norm_num
/-- Elementwise lower-bound matrix `PMin = [[0.5, 0.2], [0.1, 0.5]]` for Example 4.5. -/
def example45PMin : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(1 / 2 : ℝ), 1 / 5], ![1 / 10, 1 / 2]]
/-- Definitional expansion of `example45PMin`. -/
theorem example45PMin_def :
    example45PMin = Matrix.of ![![(1 / 2 : ℝ), 1 / 5], ![1 / 10, 1 / 2]] := by rfl
/-- First upper-bound matrix `PMax1 = [[0.6, 0.5], [0.4, 0.6]]` for Example 4.5. -/
def example45PMax1 : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of ![![(3 / 5 : ℝ), 1 / 2], ![2 / 5, 3 / 5]]
/-- Definitional expansion of `example45PMax1`. -/
theorem example45PMax1_def :
    example45PMax1 = Matrix.of ![![(3 / 5 : ℝ), 1 / 2], ![2 / 5, 3 / 5]] := by rfl
/-- Tightened upper-bound matrix `PMax2 = [[0.6, 0.5], [0.3, 0.6]]` for Example 4.5. -/
def example45PMax2 : Matrix (Fin 2) (Fin 2) ℝ :=
    Matrix.of ![![(3 / 5 : ℝ), 1 / 2], ![3 / 10, 3 / 5]]
/-- Definitional expansion of `example45PMax2`. -/
theorem example45PMax2_def :
    example45PMax2 = Matrix.of ![![(3 / 5 : ℝ), 1 / 2], ![3 / 10, 3 / 5]] := by rfl
/-- First transition interval matrix `[PMin, PMax1]` in Example 4.5. -/
def example45PBox1 : NumericalAnalysis.IntervalMatrix (Fin 2) (Fin 2) where
  lo := example45PMin; hi := example45PMax1
  le i j := by fin_cases i <;> fin_cases j <;> norm_num [example45PMin_def, example45PMax1_def]
/-- Lower endpoint matrix of `example45PBox1`. -/
@[simp, grind =] theorem example45PBox1_lo : example45PBox1.lo = example45PMin := by rfl
/-- Upper endpoint matrix of `example45PBox1`. -/
@[simp, grind =] theorem example45PBox1_hi : example45PBox1.hi = example45PMax1 := by rfl
/-- Second (tightened) transition interval matrix `[PMin, PMax2]` in Example 4.5. -/
def example45PBox2 : NumericalAnalysis.IntervalMatrix (Fin 2) (Fin 2) where
  lo := example45PMin; hi := example45PMax2
  le i j := by fin_cases i <;> fin_cases j <;> norm_num [example45PMin_def, example45PMax2_def]
/-- Lower endpoint matrix of `example45PBox2`. -/
@[simp, grind =] theorem example45PBox2_lo : example45PBox2.lo = example45PMin := by rfl
/-- Upper endpoint matrix of `example45PBox2`. -/
@[simp, grind =] theorem example45PBox2_hi : example45PBox2.hi = example45PMax2 := by rfl
/-- Reward interval vector `r ∈ [[0, 100], [0, 100]]` in Example 4.5. -/
def example45RBox : Fin 2 → NumericalAnalysis.RealInterval := fun _ ↦ ⟨0, 100, by norm_num⟩
/-- Lower endpoint of `example45RBox i`. -/
@[simp, grind =] theorem example45RBox_lo (i : Fin 2) : (example45RBox i).lo = 0 := by rfl
/-- Upper endpoint of `example45RBox i`. -/
@[simp, grind =] theorem example45RBox_hi (i : Fin 2) : (example45RBox i).hi = 100 := by rfl
/-- Lemma 4.3 initial enclosure `[0, 10000 / 3]^2` for `λ = 97 / 100` and `r ∈ [0, 100]^2`. -/
def example45InitialVBox : Fin 2 → NumericalAnalysis.RealInterval :=
  fun _ ↦ ⟨0, 10000 / 3, by norm_num⟩
/-- Lower endpoint of `example45InitialVBox i`. -/
@[simp, grind =] theorem example45InitialVBox_lo (i : Fin 2) :
    (example45InitialVBox i).lo = 0 := by rfl
/-- Upper endpoint of `example45InitialVBox i`. -/
@[simp, grind =] theorem example45InitialVBox_hi (i : Fin 2) :
    (example45InitialVBox i).hi = 10000 / 3 := by rfl

private lemma example45PMin_nonneg : ∀ i j : Fin 2, 0 ≤ example45PMin i j := fun i j ↦ by
  fin_cases i <;> fin_cases j <;> norm_num [example45PMin_def]

private lemma example45PMax2_perronRoot_le : example45PMax2.perronRoot ≤ 99 / 100 := by
  have hP2_nn : ∀ i j, 0 ≤ example45PMax2 i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [example45PMax2_def]
  obtain ⟨r, hr0, hspec, v, hv0, hvne, hPv⟩ := Matrix.exists_mulVec_eq_smul_of_nonneg hP2_nn
  have hρ : example45PMax2.perronRoot = r := by
    rw [Matrix.perronRoot_def, hspec, ENNReal.toReal_ofReal hr0]
  have hv0_ge : 0 ≤ v 0 := hv0 0
  have hv1_ge : 0 ≤ v 1 := hv0 1
  have hv_pos : 0 < 24 * v 0 + 31 * v 1 := by
    by_contra hle; push Not at hle; refine hvne ?_
    ext i; fin_cases i <;> { simp only [Fin.zero_eta, Fin.mk_one, Pi.zero_apply]; linarith }
  have h0 : (3 / 5 : ℝ) * v 0 + (1 / 2 : ℝ) * v 1 = r * v 0 := by
    simpa [example45PMax2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hPv 0
  have h1 : (3 / 10 : ℝ) * v 0 + (3 / 5 : ℝ) * v 1 = r * v 1 := by
    simpa [example45PMax2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hPv 1
  have hcomb : r * (24 * v 0 + 31 * v 1) ≤ (99 / 100) * (24 * v 0 + 31 * v 1) := by linarith
  exact hρ ▸ le_of_mul_le_mul_right hcomb hv_pos

/-- First case of Example 4.5 (`main.tex:311-340`): `1 / λ < PMax1.perronRoot`, so
`oneSub (smulIntervalMatrix example45Lam _ example45PBox1)` is neither a weak interval M-matrix
nor a nonsingular interval M-matrix. -/
theorem example45_first_case_not_isIntervalMMatrix :
    1 / example45Lam < example45PMax1.perronRoot ∧
      ¬ (NumericalAnalysis.IntervalMatrix.oneSub
          (smulIntervalMatrix example45Lam example45Lam_mem_Ioo.1.le
            example45PBox1)).IsWeakIntervalMMatrix ∧
      ¬ (NumericalAnalysis.IntervalMatrix.oneSub
          (smulIntervalMatrix example45Lam example45Lam_mem_Ioo.1.le
            example45PBox1)).IsIntervalMMatrix := by
  have hP1_nn : ∀ i j, 0 ≤ example45PMax1 i j := fun i j ↦ by
    fin_cases i <;> fin_cases j <;> norm_num [example45PMax1_def]
  let y : Fin 2 → ℝ := ![10, 9]
  have hy0 : 0 ≤ y := fun i ↦ by fin_cases i <;> norm_num [y]
  have hyne : y ≠ 0 := fun h ↦ by have h0 := congrFun h 0; norm_num [y] at h0
  have hcw : ((104 / 100 : ℝ) • y) ≤ example45PMax1 *ᵥ y := fun i ↦ by
    fin_cases i <;>
      norm_num [example45PMax1_def, y, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hspec := Matrix.ofReal_le_spectralRadius_of_smul_le_mulVec hP1_nn hy0 hyne hcw
  rw [← Matrix.spectralRadius_map_ofReal_eq_ofReal_perronRoot example45PMax1] at hspec
  have h104 : (104 / 100 : ℝ) ≤ example45PMax1.perronRoot :=
    (ENNReal.ofReal_le_ofReal_iff (Matrix.perronRoot_nonneg example45PMax1)).mp hspec
  have hlt : 1 / example45Lam < example45PMax1.perronRoot :=
    (show 1 / example45Lam < 104 / 100 by norm_num [example45Lam_def]).trans_le h104
  have hnot_weak :
      ¬ (NumericalAnalysis.IntervalMatrix.oneSub
          (smulIntervalMatrix example45Lam example45Lam_mem_Ioo.1.le
            example45PBox1)).IsWeakIntervalMMatrix := by
    rw [isWeakIntervalMMatrix_oneSub_smul_iff example45PMin_nonneg example45Lam_mem_Ioo,
      example45PBox1_hi]
    exact not_le_of_gt hlt
  exact ⟨hlt, hnot_weak, fun h ↦ hnot_weak h.isWeakIntervalMMatrix⟩

/-- Second case of Example 4.5 (`main.tex:342-357`): `PMax2.perronRoot ≤ 99 / 100 < 1 < 1 / λ`,
`oneSub (smulIntervalMatrix example45Lam _ example45PBox2)` is a nonsingular interval M-matrix,
`intervalMMatrixHullBox` is the exact solution hull `[[0, 90300000/33589], [0, 70900000/33589]]`,
and interval Gauss-Seidel iteration from `example45InitialVBox = [0, 10000 / 3]^2` converges
monotonically to that hull. -/
theorem example45_second_case_isIntervalMMatrix_and_hull :
    let NBox := smulIntervalMatrix example45Lam example45Lam_mem_Ioo.1.le example45PBox2
    ∃ (hN_nonneg : ∀ i j, 0 ≤ NBox.lo i j) (hρ : NBox.hi.perronRoot < 1)
      (hr_nonneg : ∀ i, 0 ≤ (example45RBox i).lo)
      (hA : ∀ i, 0 < (NumericalAnalysis.IntervalMatrix.oneSub NBox).lo i i),
      let hull := NumericalAnalysis.IntervalMatrix.intervalMMatrixHullBox
        NBox hN_nonneg hρ example45RBox hr_nonneg
      example45PMax2.perronRoot ≤ 99 / 100 ∧ example45PMax2.perronRoot < 1 ∧
        1 < 1 / example45Lam ∧ example45PMax2.perronRoot < 1 / example45Lam ∧
        (NumericalAnalysis.IntervalMatrix.oneSub NBox).IsIntervalMMatrix ∧
        NumericalAnalysis.IntervalMatrix.IsSolutionHull
          (NumericalAnalysis.IntervalMatrix.oneSub NBox) example45RBox hull ∧
        hull 0 = ⟨0, 90300000 / 33589, by norm_num⟩ ∧
        hull 1 = ⟨0, 70900000 / 33589, by norm_num⟩ ∧
        NumericalAnalysis.IntervalMatrix.IsSolutionEnclosure
          (NumericalAnalysis.IntervalMatrix.oneSub NBox) example45RBox example45InitialVBox ∧
        (∀ i, Filter.Tendsto
          (fun k ↦ (NumericalAnalysis.IntervalMatrix.gaussSeidelIter
            (NumericalAnalysis.IntervalMatrix.oneSub NBox) hA example45RBox k
            example45InitialVBox i).lo)
          Filter.atTop (nhds (hull i).lo)) ∧
        (∀ i, Filter.Tendsto
          (fun k ↦ (NumericalAnalysis.IntervalMatrix.gaussSeidelIter
            (NumericalAnalysis.IntervalMatrix.oneSub NBox) hA example45RBox k
            example45InitialVBox i).hi)
          Filter.atTop (nhds (hull i).hi)) := by
  dsimp only
  let NBox := smulIntervalMatrix example45Lam example45Lam_mem_Ioo.1.le example45PBox2
  have hN_nonneg : ∀ i j, 0 ≤ NBox.lo i j :=
    smul_lo_nonneg example45Lam_mem_Ioo.1.le example45PMin_nonneg
  have hρ_lt1 : example45PMax2.perronRoot < 1 :=
    example45PMax2_perronRoot_le.trans_lt (by norm_num)
  have h1_lt : 1 < 1 / example45Lam := by norm_num [example45Lam_def]
  have hρ_lt_lam : example45PMax2.perronRoot < 1 / example45Lam := hρ_lt1.trans h1_lt
  have hρ : NBox.hi.perronRoot < 1 :=
    smul_perronRoot_lt_one example45Lam_mem_Ioo example45PMin_nonneg hρ_lt_lam
  have hr_nonneg : ∀ i, 0 ≤ (example45RBox i).lo := fun _ ↦ le_rfl
  have hA : ∀ i, 0 < (NumericalAnalysis.IntervalMatrix.oneSub NBox).lo i i :=
    NumericalAnalysis.IntervalMatrix.diag_lo_pos_oneSub_of_perronRoot_lt_one hN_nonneg hρ
  let hull := NumericalAnalysis.IntervalMatrix.intervalMMatrixHullBox
    NBox hN_nonneg hρ example45RBox hr_nonneg
  have hHull : NumericalAnalysis.IntervalMatrix.IsSolutionHull
      (NumericalAnalysis.IntervalMatrix.oneSub NBox) example45RBox hull :=
    NumericalAnalysis.IntervalMatrix.isSolutionHull_oneSub NBox hN_nonneg hρ example45RBox
      hr_nonneg
  have hloVec : NumericalAnalysis.IntervalMatrix.loVec example45RBox = 0 := by
    ext i; rw [NumericalAnalysis.IntervalMatrix.loVec_apply, example45RBox_lo, Pi.zero_apply]
  have hhiVec : NumericalAnalysis.IntervalMatrix.hiVec example45RBox = ![100, 100] := by
    ext i; fin_cases i <;> simp [NumericalAnalysis.IntervalMatrix.hiVec_apply, example45RBox_hi]
  have hhull_lo : ∀ i, (hull i).lo = 0 := fun i ↦ by
    rw [NumericalAnalysis.IntervalMatrix.intervalMMatrixHullBox_lo, hloVec, Matrix.mulVec_zero,
      Pi.zero_apply]
  have hdetHi : IsUnit ((1 : Matrix (Fin 2) (Fin 2) ℝ) - NBox.hi).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (Matrix.isUnit_one_sub_of_perronRoot_lt_one hρ)
  have hmulHi : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - NBox.hi) *ᵥ
      (![90300000 / 33589, 70900000 / 33589] : Fin 2 → ℝ) =
      NumericalAnalysis.IntervalMatrix.hiVec example45RBox := by
    rw [hhiVec]; ext i
    fin_cases i <;> norm_num [NBox, smulIntervalMatrix_hi, example45Lam_def, example45PBox2_hi,
      example45PMax2_def, Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  have hinvHi : ((1 : Matrix (Fin 2) (Fin 2) ℝ) - NBox.hi)⁻¹ *ᵥ
      NumericalAnalysis.IntervalMatrix.hiVec example45RBox =
      ![90300000 / 33589, 70900000 / 33589] := by
    rw [← hmulHi, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdetHi, Matrix.one_mulVec]
  have hhull0 : hull 0 = ⟨0, 90300000 / 33589, by norm_num⟩ := by
    ext
    · exact hhull_lo 0
    · rw [NumericalAnalysis.IntervalMatrix.intervalMMatrixHullBox_hi]; exact congrFun hinvHi 0
  have hhull1 : hull 1 = ⟨0, 70900000 / 33589, by norm_num⟩ := by
    ext
    · exact hhull_lo 1
    · rw [NumericalAnalysis.IntervalMatrix.intervalMMatrixHullBox_hi]; exact congrFun hinvHi 1
  have hsub : NumericalAnalysis.IntervalMatrix.Subbox hull example45InitialVBox := by
    rw [NumericalAnalysis.IntervalMatrix.subbox_def]
    intro i; fin_cases i
    · change (example45InitialVBox 0).lo ≤ (hull 0).lo ∧
        (hull 0).hi ≤ (example45InitialVBox 0).hi
      rw [hhull0]; norm_num [example45InitialVBox_lo, example45InitialVBox_hi]
    · change (example45InitialVBox 1).lo ≤ (hull 1).lo ∧
        (hull 1).hi ≤ (example45InitialVBox 1).hi
      rw [hhull1]; norm_num [example45InitialVBox_lo, example45InitialVBox_hi]
  have hEnc : NumericalAnalysis.IntervalMatrix.IsSolutionEnclosure
      (NumericalAnalysis.IntervalMatrix.oneSub NBox) example45RBox example45InitialVBox := by
    rw [NumericalAnalysis.IntervalMatrix.isSolutionEnclosure_def]
    intro x hx
    exact hsub.vecMem_of_subbox
      ((NumericalAnalysis.IntervalMatrix.isSolutionEnclosure_def _ _ _).mp
        ((NumericalAnalysis.IntervalMatrix.isSolutionHull_def _ _ _).mp hHull).1 x hx)
  have hx_nn : ∀ i, 0 ≤ (example45InitialVBox i).lo := fun i ↦ by
    rw [example45InitialVBox_lo]
  refine ⟨hN_nonneg, hρ, hr_nonneg, hA, example45PMax2_perronRoot_le, hρ_lt1, h1_lt, hρ_lt_lam,
    (isIntervalMMatrix_oneSub_smul_iff example45PMin_nonneg example45Lam_mem_Ioo).mpr hρ_lt_lam,
    hHull, hhull0, hhull1, hEnc, ?_, ?_⟩
  · intro i
    exact NumericalAnalysis.IntervalMatrix.tendsto_gaussSeidelIter_lo_intervalMMatrixHullBox
      NBox hN_nonneg hρ example45RBox hr_nonneg example45InitialVBox hEnc hx_nn i
  · intro i
    exact NumericalAnalysis.IntervalMatrix.tendsto_gaussSeidelIter_hi_intervalMMatrixHullBox
      NBox hN_nonneg hρ example45RBox hr_nonneg example45InitialVBox hEnc hx_nn i

/-- Printed-bounds discrepancy in Example 4.5 (`main.tex:329-354`): for `r ∈ [[0, 100], [0, 100]]`
and `λ = 97 / 100`, Lemma 4.3 yields `[0, 10000 / 3]` (not `[0, 6666.67]`), and
`0 ∈ linearSolutionSet` for both `example45PBox1` and `example45PBox2` (taking `r = 0`), so every
solution enclosure must have lower bound `≤ 0` and the true hull lower bound is `0` (not the
printed `39.36`, `39.37`, or `104.50`). -/
theorem example45_printed_bounds_discrepancy :
    let γ : ℝ := 1 / (1 - example45Lam)
    let NBox1 := smulIntervalMatrix example45Lam example45Lam_mem_Ioo.1.le example45PBox1
    let NBox2 := smulIntervalMatrix example45Lam example45Lam_mem_Ioo.1.le example45PBox2
    γ * minVecEntry (NumericalAnalysis.IntervalMatrix.loVec example45RBox) = 0 ∧
      γ * maxVecEntry (NumericalAnalysis.IntervalMatrix.hiVec example45RBox) = 10000 / 3 ∧
      (10000 / 3 : ℝ) ≠ 6666.67 ∧
      (0 : Fin 2 → ℝ) ∈ NumericalAnalysis.IntervalMatrix.linearSolutionSet
        (NumericalAnalysis.IntervalMatrix.oneSub NBox1) example45RBox ∧
      (0 : Fin 2 → ℝ) ∈ NumericalAnalysis.IntervalMatrix.linearSolutionSet
        (NumericalAnalysis.IntervalMatrix.oneSub NBox2) example45RBox ∧
      (∀ xBox, NumericalAnalysis.IntervalMatrix.IsSolutionEnclosure
        (NumericalAnalysis.IntervalMatrix.oneSub NBox1) example45RBox xBox →
        ∀ i, (xBox i).lo ≤ 0) ∧
      (∀ xBox, NumericalAnalysis.IntervalMatrix.IsSolutionEnclosure
        (NumericalAnalysis.IntervalMatrix.oneSub NBox2) example45RBox xBox →
        ∀ i, (xBox i).lo ≤ 0) ∧
      (0 : ℝ) < 39.36 ∧ (0 : ℝ) < 39.37 ∧ (0 : ℝ) < 104.50 := by
  dsimp only
  have hloVec : NumericalAnalysis.IntervalMatrix.loVec example45RBox = fun _ ↦ (0 : ℝ) := by
    ext i; rw [NumericalAnalysis.IntervalMatrix.loVec_apply, example45RBox_lo]
  have hhiVec : NumericalAnalysis.IntervalMatrix.hiVec example45RBox = fun _ ↦ (100 : ℝ) := by
    ext i; rw [NumericalAnalysis.IntervalMatrix.hiVec_apply, example45RBox_hi]
  have h0_mem : NumericalAnalysis.IntervalMatrix.vecMem example45RBox (0 : Fin 2 → ℝ) := by
    rw [NumericalAnalysis.IntervalMatrix.vecMem_iff]
    intro _; rw [NumericalAnalysis.RealInterval.mem_def]
    norm_num [example45RBox_lo, example45RBox_hi]
  have hsol1 : (0 : Fin 2 → ℝ) ∈ NumericalAnalysis.IntervalMatrix.linearSolutionSet
      (NumericalAnalysis.IntervalMatrix.oneSub
        (smulIntervalMatrix example45Lam example45Lam_mem_Ioo.1.le example45PBox1))
      example45RBox := by
    rw [NumericalAnalysis.IntervalMatrix.mem_linearSolutionSet_iff]
    exact ⟨_, NumericalAnalysis.IntervalMatrix.mem_oneSub
      (smulIntervalMatrix example45Lam example45Lam_mem_Ioo.1.le example45PBox1).mem_lo,
      0, h0_mem, Matrix.mulVec_zero _⟩
  have hsol2 : (0 : Fin 2 → ℝ) ∈ NumericalAnalysis.IntervalMatrix.linearSolutionSet
      (NumericalAnalysis.IntervalMatrix.oneSub
        (smulIntervalMatrix example45Lam example45Lam_mem_Ioo.1.le example45PBox2))
      example45RBox := by
    rw [NumericalAnalysis.IntervalMatrix.mem_linearSolutionSet_iff]
    exact ⟨_, NumericalAnalysis.IntervalMatrix.mem_oneSub
      (smulIntervalMatrix example45Lam example45Lam_mem_Ioo.1.le example45PBox2).mem_lo,
      0, h0_mem, Matrix.mulVec_zero _⟩
  refine ⟨?_, ?_, by norm_num, hsol1, hsol2,
    fun xBox henc i ↦ ((NumericalAnalysis.IntervalMatrix.vecMem_iff _ _).mp
      ((NumericalAnalysis.IntervalMatrix.isSolutionEnclosure_def _ _ _).mp henc 0 hsol1) i).1,
    fun xBox henc i ↦ ((NumericalAnalysis.IntervalMatrix.vecMem_iff _ _).mp
      ((NumericalAnalysis.IntervalMatrix.isSolutionEnclosure_def _ _ _).mp henc 0 hsol2) i).1,
    by norm_num, by norm_num, by norm_num⟩
  · rw [hloVec, minVecEntry_const, mul_zero]
  · rw [hhiVec, maxVecEntry_const]; norm_num [example45Lam_def]

end Example45

/-! ### 3. Algorithm 1 and Appendix D.2 Optimality Preservation -/

section AlgorithmOptimality

private lemma eq_inv_one_sub_mulVec_of_strictlyRowSubstochastic {τ : Type*} [Fintype τ]
    [DecidableEq τ] {Q : Matrix τ τ ℝ} (hQ : IsUniformStrictlyRowSubstochastic Q)
    {v b : τ → ℝ} (hv : v = Q *ᵥ v + b) : v = ((1 : Matrix τ τ ℝ) - Q)⁻¹ *ᵥ b := by
  have hdet : IsUnit ((1 : Matrix τ τ ℝ) - Q).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hQ.isUnit_one_sub
  have hsub : ((1 : Matrix τ τ ℝ) - Q) *ᵥ v = b := by
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add, add_comm b]; exact hv
  rw [← hsub, Matrix.mulVec_mulVec, Matrix.nonsing_inv_mul _ hdet, Matrix.one_mulVec]

variable {ι τ σ μ ιf κπ κP κr κQ κQR : Type*} {ℓ : ιf → Type*}
  [Fintype ιf] [∀ i, Fintype (ℓ i)]

section DiscountedAlgorithm

/-- Propagated interval vector for initial state distribution `π = Aπ *ᵥ θ + bπ`. -/
def propagatedPiBox (prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) : ι → NumericalAnalysis.RealInterval :=
  affineIntervalBound prog.Aπ prog.bπ θBox

/-- Propagated interval matrix for transition probabilities `vec(P) = AP *ᵥ θ + bP`. -/
def propagatedPBox (prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) :
    NumericalAnalysis.IntervalMatrix ι ι :=
  NumericalAnalysis.IntervalMatrix.ofEntry fun i j ↦
    affineIntervalBound prog.AP prog.bP θBox (i, j)

/-- Propagated interval matrix for `P` clamped entrywise to `probabilityInterval = [0, 1]`. -/
def clampedPBox (prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) :
    NumericalAnalysis.IntervalMatrix ι ι :=
  clampIntervalMatrix probabilityInterval (propagatedPBox prog θBox)

/-- Propagated interval vector for state rewards `r = Ar *ᵥ θ + br`. -/
def propagatedRBox (prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) : ι → NumericalAnalysis.RealInterval :=
  affineIntervalBound prog.Ar prog.br θBox

/-- Every diagonal interval of `oneSub (smulIntervalMatrix prog.lam _ (clampedPBox prog θBox))`
has strictly positive lower endpoint when `prog.lam ∈ (0, 1)`. -/
theorem diag_lo_pos_oneSub_smul_clampedPBox [DecidableEq ι]
    (prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr)
    (hlam : prog.lam ∈ Set.Ioo (0 : ℝ) 1)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) (i : ι) :
    0 < (NumericalAnalysis.IntervalMatrix.oneSub
      (smulIntervalMatrix prog.lam hlam.1.le (clampedPBox prog θBox))).lo i i := by
  have hhi : (clampedPBox prog θBox).hi i i ≤ 1 := by
    rw [clampedPBox]
    simpa [probabilityInterval_hi] using
      clampIntervalMatrix_hi_le_bound_hi probabilityInterval (propagatedPBox prog θBox) i i
  exact (diag_lo_pos_oneSub_smul hlam hhi).2.2.1

section InitialAndTightenedDiscounted

variable [Fintype ι] [Nonempty ι]

/-- Initial interval enclosure of the discounted value vector `v` from Lemma 4.3. -/
def initialDiscountedVBox (prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr)
    (hlam : prog.lam ∈ Set.Ioo (0 : ℝ) 1)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) : ι → NumericalAnalysis.RealInterval :=
  let rBox := propagatedRBox prog θBox
  have hγ : 0 ≤ 1 / (1 - prog.lam) := one_div_nonneg.mpr (sub_pos.mpr hlam.2).le
  fun _ ↦
    ⟨(1 / (1 - prog.lam)) * minVecEntry (NumericalAnalysis.IntervalMatrix.loVec rBox),
      (1 / (1 - prog.lam)) * maxVecEntry (NumericalAnalysis.IntervalMatrix.hiVec rBox),
      mul_le_mul_of_nonneg_left (minVecEntry_le_maxVecEntry fun j ↦ by
        rw [NumericalAnalysis.IntervalMatrix.loVec_apply,
          NumericalAnalysis.IntervalMatrix.hiVec_apply]
        exact (rBox j).le) hγ⟩

/-- Lower endpoint of `initialDiscountedVBox`. -/
@[simp, grind =] theorem initialDiscountedVBox_lo
    (prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr)
    (hlam : prog.lam ∈ Set.Ioo (0 : ℝ) 1)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) (i : ι) :
    (initialDiscountedVBox prog hlam θBox i).lo =
      (1 / (1 - prog.lam)) *
        minVecEntry (NumericalAnalysis.IntervalMatrix.loVec (propagatedRBox prog θBox)) := by rfl

/-- Upper endpoint of `initialDiscountedVBox`. -/
@[simp, grind =] theorem initialDiscountedVBox_hi
    (prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr)
    (hlam : prog.lam ∈ Set.Ioo (0 : ℝ) 1)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) (i : ι) :
    (initialDiscountedVBox prog hlam θBox i).hi =
      (1 / (1 - prog.lam)) *
        maxVecEntry (NumericalAnalysis.IntervalMatrix.hiVec (propagatedRBox prog θBox)) := by rfl

variable [LinearOrder ι]

/-- Tightened interval enclosure of the discounted value vector `v` after `k` Gauss-Seidel sweeps.
-/
def tightenedDiscountedVBox (prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr)
    (hlam : prog.lam ∈ Set.Ioo (0 : ℝ) 1)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) (k : ℕ) :
    ι → NumericalAnalysis.RealInterval :=
  NumericalAnalysis.IntervalMatrix.gaussSeidelIter
    (NumericalAnalysis.IntervalMatrix.oneSub
      (smulIntervalMatrix prog.lam hlam.1.le (clampedPBox prog θBox)))
    (diag_lo_pos_oneSub_smul_clampedPBox prog hlam θBox)
    (propagatedRBox prog θBox) k (initialDiscountedVBox prog hlam θBox)

/-- Propagated feasibility predicate for the discounted reward bilinear program with `k`-step
interval Gauss-Seidel tightening. -/
def IsPropagatedDiscountedRewardFeasible (prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr)
    (hlam : prog.lam ∈ Set.Ioo (0 : ℝ) 1)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) (k : ℕ)
    (a : DiscountedRewardAssignment ι μ ιf ℓ) : Prop :=
  IsDiscountedRewardFeasible prog a ∧
    NumericalAnalysis.IntervalMatrix.vecMem θBox a.θ ∧
    NumericalAnalysis.IntervalMatrix.vecMem (propagatedPiBox prog θBox) a.π ∧
    (clampedPBox prog θBox).mem a.P ∧
    NumericalAnalysis.IntervalMatrix.vecMem (propagatedRBox prog θBox) a.r ∧
    NumericalAnalysis.IntervalMatrix.vecMem (initialDiscountedVBox prog hlam θBox) a.v ∧
    NumericalAnalysis.IntervalMatrix.vecMem (tightenedDiscountedVBox prog hlam θBox k) a.v

/-- Extended-real window feasibility predicate for the propagated discounted reward program. -/
def IsPropagatedDiscountedRewardWindowFeasible
    (prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr)
    (hlam : prog.lam ∈ Set.Ioo (0 : ℝ) 1)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) (k : ℕ)
    (Wmin Wmax : EReal) (a : DiscountedRewardAssignment ι μ ιf ℓ) : Prop :=
  IsPropagatedDiscountedRewardFeasible prog hlam θBox k a ∧
    Wmin ≤ ((a.π ⬝ᵥ a.v : ℝ) : EReal) ∧ ((a.π ⬝ᵥ a.v : ℝ) : EReal) ≤ Wmax

/-- Algorithm 1 (`main.tex:363-376`) preserves exact feasibility for `DiscountedRewardProgram`. -/
theorem isPropagatedDiscountedRewardFeasible_iff
    (prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr)
    (hlam : prog.lam ∈ Set.Ioo (0 : ℝ) 1)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval)
    (hθBox : ∀ x ∈ prog.X, ∀ (i : ιf) (j : ℓ i), (θBox ⟨i, j⟩).mem (prog.f i x j))
    (k : ℕ) (a : DiscountedRewardAssignment ι μ ιf ℓ) :
    IsPropagatedDiscountedRewardFeasible prog hlam θBox k a ↔
      IsDiscountedRewardFeasible prog a := by
  refine ⟨fun h ↦ h.1, fun ha ↦ ?_⟩
  obtain ⟨hθ_mem, hπ_mem, hP_raw, hr_mem⟩ := discountedRewardProgram_affine_bounds ha hθBox
  have hPsto : a.P ∈ Matrix.rowStochastic ℝ ι :=
    (isDiscountedRewardFeasible_iff.mp ha).2.2.2.2.2.2.2.2.1
  have hPsub := Matrix.IsRowSubstochastic.of_mem_rowStochastic hPsto
  have hP_clamped : (clampedPBox prog θBox).mem a.P :=
    mem_clampIntervalMatrix (fun i j ↦ ⟨hPsub.nonneg i j, hPsub.le_one i j⟩) hP_raw
  have hloR : NumericalAnalysis.IntervalMatrix.loVec (propagatedRBox prog θBox) =
      fun j ↦ (affineIntervalBound prog.Ar prog.br θBox j).lo := by
    ext j; rw [NumericalAnalysis.IntervalMatrix.loVec_apply, propagatedRBox]
  have hhiR : NumericalAnalysis.IntervalMatrix.hiVec (propagatedRBox prog θBox) =
      fun j ↦ (affineIntervalBound prog.Ar prog.br θBox j).hi := by
    ext j; rw [NumericalAnalysis.IntervalMatrix.hiVec_apply, propagatedRBox]
  have hv_init :
      NumericalAnalysis.IntervalMatrix.vecMem (initialDiscountedVBox prog hlam θBox) a.v := by
    rw [NumericalAnalysis.IntervalMatrix.vecMem_iff]
    intro i; rw [NumericalAnalysis.RealInterval.mem_def, initialDiscountedVBox_lo,
      initialDiscountedVBox_hi, hloR, hhiR]
    exact discountedRewardProgram_v_bounds hlam ha hθBox i
  have hv_sol : a.v ∈ NumericalAnalysis.IntervalMatrix.linearSolutionSet
      (NumericalAnalysis.IntervalMatrix.oneSub
        (smulIntervalMatrix prog.lam hlam.1.le (clampedPBox prog θBox)))
      (propagatedRBox prog θBox) := by
    rw [NumericalAnalysis.IntervalMatrix.mem_linearSolutionSet_iff]
    refine ⟨(1 : Matrix ι ι ℝ) - prog.lam • a.P,
      NumericalAnalysis.IntervalMatrix.mem_oneSub (mem_smulIntervalMatrix hlam.1.le hP_clamped),
      a.r, (NumericalAnalysis.IntervalMatrix.vecMem_iff _ _).mpr hr_mem, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, sub_eq_iff_eq_add, add_comm a.r]
    exact (isDiscountedRewardFeasible_iff.mp ha).1
  have hv_tight :
      NumericalAnalysis.IntervalMatrix.vecMem (tightenedDiscountedVBox prog hlam θBox k) a.v :=
    NumericalAnalysis.IntervalMatrix.mem_gaussSeidelIter
      (diag_lo_pos_oneSub_smul_clampedPBox prog hlam θBox) hv_sol hv_init k
  exact ⟨ha, (NumericalAnalysis.IntervalMatrix.vecMem_iff _ _).mpr hθ_mem,
    (NumericalAnalysis.IntervalMatrix.vecMem_iff _ _).mpr hπ_mem, hP_clamped,
    (NumericalAnalysis.IntervalMatrix.vecMem_iff _ _).mpr hr_mem, hv_init, hv_tight⟩

/-- Algorithm 1 preserves extended-real window feasibility `Wmin ≤ a.π ⬝ᵥ a.v ≤ Wmax` for
`DiscountedRewardProgram`. -/
theorem isPropagatedDiscountedRewardWindowFeasible_iff
    (prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr)
    (hlam : prog.lam ∈ Set.Ioo (0 : ℝ) 1)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval)
    (hθBox : ∀ x ∈ prog.X, ∀ (i : ιf) (j : ℓ i), (θBox ⟨i, j⟩).mem (prog.f i x j))
    (k : ℕ) (Wmin Wmax : EReal) (a : DiscountedRewardAssignment ι μ ιf ℓ) :
    IsPropagatedDiscountedRewardWindowFeasible prog hlam θBox k Wmin Wmax a ↔
      IsDiscountedRewardWindowFeasible prog Wmin Wmax a := by
  rw [IsPropagatedDiscountedRewardWindowFeasible, isDiscountedRewardWindowFeasible_iff,
    isPropagatedDiscountedRewardFeasible_iff prog hlam θBox hθBox k a]

/-- Algorithm 1 preserves the exact set of achievable discounted reward objective values. -/
theorem propagatedDiscountedReward_objectiveSet_eq
    (prog : DiscountedRewardProgram ι μ ιf ℓ κπ κP κr)
    (hlam : prog.lam ∈ Set.Ioo (0 : ℝ) 1)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval)
    (hθBox : ∀ x ∈ prog.X, ∀ (i : ιf) (j : ℓ i), (θBox ⟨i, j⟩).mem (prog.f i x j))
    (k : ℕ) :
    { val : ℝ | ∃ a, IsPropagatedDiscountedRewardFeasible prog hlam θBox k a ∧
        val = a.π ⬝ᵥ a.v } =
      { val : ℝ | ∃ a, IsDiscountedRewardFeasible prog a ∧ val = a.π ⬝ᵥ a.v } := by
  ext val; simp [isPropagatedDiscountedRewardFeasible_iff prog hlam θBox hθBox k]

end InitialAndTightenedDiscounted

end DiscountedAlgorithm

section ReachabilityAlgorithm

/-- Propagated interval vector for initial transient distribution `πT` in a reachability program. -/
def propagatedReachPiBox (prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) : τ → NumericalAnalysis.RealInterval :=
  affineIntervalBound prog.Aπ prog.bπ θBox

/-- Propagated interval matrix for transient submatrix `Q` in a reachability program. -/
def propagatedReachQBox (prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) :
    NumericalAnalysis.IntervalMatrix τ τ :=
  NumericalAnalysis.IntervalMatrix.ofEntry fun i j ↦
    affineIntervalBound prog.AQ prog.bQ θBox (i, j)

/-- Propagated reachability matrix `Q` clamped entrywise to `substochasticEntryInterval α`. -/
def clampedReachQBox (prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) (α : ℝ) :
    NumericalAnalysis.IntervalMatrix τ τ :=
  clampIntervalMatrix (substochasticEntryInterval α) (propagatedReachQBox prog θBox)

/-- Propagated interval matrix for target transition matrix `R` in a reachability program. -/
def propagatedReachRBox (prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) :
    NumericalAnalysis.IntervalMatrix τ σ :=
  NumericalAnalysis.IntervalMatrix.ofEntry fun i k ↦
    affineIntervalBound prog.AR prog.bR θBox (i, k)

/-- Propagated right-hand side interval vector `R 1` for the reachability system `(I - Q) v = R 1`.
-/
def propagatedReachRHSBox [Fintype σ] (prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) : τ → NumericalAnalysis.RealInterval :=
  fun i ↦ NumericalAnalysis.IntervalMatrix.intervalSum Finset.univ
    (fun k ↦ (propagatedReachRBox prog θBox).entry i k)

/-- Every diagonal interval of `oneSub (clampedReachQBox prog θBox α)` has strictly positive
lower endpoint directly from `hα : α < 1`. -/
theorem diag_lo_pos_oneSub_clampedReachQBox [DecidableEq τ]
    (prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) {α : ℝ} (hα : α < 1) (i : τ) :
    0 < (NumericalAnalysis.IntervalMatrix.oneSub (clampedReachQBox prog θBox α)).lo i i :=
  (diag_lo_pos_oneSub_clamped hα (propagatedReachQBox prog θBox) i).2.2.1

section InitialAndTightenedReachability

variable [Fintype τ] [Nonempty τ] [Fintype σ]

/-- Initial interval enclosure of `v = (1 - Q)⁻¹ R 1` under `∑ j, Q i j ≤ α < 1`. -/
def initialReachabilityVBox (prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) (α : ℝ) :
    τ → NumericalAnalysis.RealInterval :=
  let RBox := propagatedReachRBox prog θBox
  let M : ℝ := Max.max 0 ((1 / (1 - α)) * maxVecEntry fun j ↦ ∑ k : σ, RBox.hi j k)
  fun _ ↦ ⟨0, M, le_max_left _ _⟩

/-- Lower endpoint of `initialReachabilityVBox`. -/
@[simp, grind =] theorem initialReachabilityVBox_lo
    (prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) (α : ℝ) (i : τ) :
    (initialReachabilityVBox prog θBox α i).lo = 0 := by rfl

/-- Upper endpoint of `initialReachabilityVBox`. -/
@[simp, grind =] theorem initialReachabilityVBox_hi
    (prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) (α : ℝ) (i : τ) :
    (initialReachabilityVBox prog θBox α i).hi =
      Max.max 0 ((1 / (1 - α)) *
        maxVecEntry fun j ↦ ∑ k : σ, (propagatedReachRBox prog θBox).hi j k) := by rfl

variable [LinearOrder τ]

/-- Tightened interval enclosure of the reachability value vector `v` after `k` Gauss-Seidel sweeps.
-/
def tightenedReachabilityVBox (prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) (α : ℝ) (hα : α < 1) (k : ℕ) :
    τ → NumericalAnalysis.RealInterval :=
  NumericalAnalysis.IntervalMatrix.gaussSeidelIter
    (NumericalAnalysis.IntervalMatrix.oneSub (clampedReachQBox prog θBox α))
    (diag_lo_pos_oneSub_clampedReachQBox prog θBox hα)
    (propagatedReachRHSBox prog θBox) k (initialReachabilityVBox prog θBox α)

/-- Propagated feasibility predicate for the reachability bilinear program with clamped `Q`
and `k`-step interval Gauss-Seidel tightening under uniform row-sum bound `α < 1`. -/
def IsPropagatedReachabilityFeasible (prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) (α : ℝ) (hα : α < 1) (k : ℕ)
    (a : ReachabilityAssignment τ σ μ ιf ℓ) : Prop :=
  IsReachabilityFeasible prog a ∧
    NumericalAnalysis.IntervalMatrix.vecMem θBox a.θ ∧
    NumericalAnalysis.IntervalMatrix.vecMem (propagatedReachPiBox prog θBox) a.πT ∧
    (clampedReachQBox prog θBox α).mem a.Q ∧
    (propagatedReachRBox prog θBox).mem a.R ∧
    NumericalAnalysis.IntervalMatrix.vecMem (propagatedReachRHSBox prog θBox)
      (a.R *ᵥ (1 : σ → ℝ)) ∧
    NumericalAnalysis.IntervalMatrix.vecMem (initialReachabilityVBox prog θBox α) a.v ∧
    NumericalAnalysis.IntervalMatrix.vecMem (tightenedReachabilityVBox prog θBox α hα k) a.v

/-- Extended-real window feasibility predicate for the propagated reachability program. -/
def IsPropagatedReachabilityWindowFeasible (prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) (α : ℝ) (hα : α < 1) (k : ℕ)
    (Wmin Wmax : EReal) (a : ReachabilityAssignment τ σ μ ιf ℓ) : Prop :=
  IsPropagatedReachabilityFeasible prog θBox α hα k a ∧
    Wmin ≤ ((a.πT ⬝ᵥ a.v : ℝ) : EReal) ∧ ((a.πT ⬝ᵥ a.v : ℝ) : EReal) ≤ Wmax

/-- Appendix D.2 (`main.tex:722-726`) preserves reachability feasibility for every assignment with
`∀ i, ∑ j, a.Q i j ≤ α < 1`. -/
theorem isPropagatedReachabilityFeasible_iff (prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval)
    (hθBox : ∀ x ∈ prog.X, ∀ (i : ιf) (j : ℓ i), (θBox ⟨i, j⟩).mem (prog.f i x j))
    (α : ℝ) (hα : α < 1) (k : ℕ) (a : ReachabilityAssignment τ σ μ ιf ℓ)
    (hQ_α : ∀ i, ∑ j, a.Q i j ≤ α) :
    IsPropagatedReachabilityFeasible prog θBox α hα k a ↔
      IsReachabilityFeasible prog a := by
  refine ⟨fun h ↦ h.1, fun ha ↦ ?_⟩
  obtain ⟨hθ_mem, hπ_mem, hQ_mem, hR_mem⟩ := reachabilityProgram_affine_bounds ha hθBox
  rcases isReachabilityFeasible_iff.mp ha with ⟨hbell, _, _, _, _, _, _, hQsub, hRsub, _, _⟩
  have hQ_clamped : (clampedReachQBox prog θBox α).mem a.Q :=
    mem_clampIntervalMatrix (fun i j ↦ mem_substochasticEntryInterval (hQsub.nonneg i j)
      ((Finset.single_le_sum (fun l _ ↦ hQsub.nonneg i l) (Finset.mem_univ j)).trans (hQ_α i)))
      hQ_mem
  have hRHS_mem : NumericalAnalysis.IntervalMatrix.vecMem (propagatedReachRHSBox prog θBox)
      (a.R *ᵥ (1 : σ → ℝ)) := by
    rw [NumericalAnalysis.IntervalMatrix.vecMem_iff]
    intro i; rw [mulVec_one_apply, propagatedReachRHSBox]
    exact NumericalAnalysis.IntervalMatrix.mem_intervalSum Finset.univ _ fun l _ ↦ by
      rw [propagatedReachRBox, NumericalAnalysis.IntervalMatrix.entry_ofEntry]; exact hR_mem i l
  have hv_eq : a.v = ((1 : Matrix τ τ ℝ) - a.Q)⁻¹ *ᵥ (a.R *ᵥ (1 : σ → ℝ)) :=
    eq_inv_one_sub_mulVec_of_strictlyRowSubstochastic hQsub hbell
  have hv_init :
      NumericalAnalysis.IntervalMatrix.vecMem (initialReachabilityVBox prog θBox α) a.v := by
    rw [NumericalAnalysis.IntervalMatrix.vecMem_iff]
    intro i; rw [hv_eq, NumericalAnalysis.RealInterval.mem_def, initialReachabilityVBox_lo,
      initialReachabilityVBox_hi]
    have hb := reachability_v_bounds_uniform hQsub.nonneg hQ_α hα hRsub.nonneg
      (fun j l ↦ by
        simpa [propagatedReachRBox, NumericalAnalysis.IntervalMatrix.ofEntry_hi] using
          (hR_mem j l).2) i
    exact ⟨hb.1, hb.2.trans (le_max_right _ _)⟩
  have hv_sol : a.v ∈ NumericalAnalysis.IntervalMatrix.linearSolutionSet
      (NumericalAnalysis.IntervalMatrix.oneSub (clampedReachQBox prog θBox α))
      (propagatedReachRHSBox prog θBox) := by
    rw [NumericalAnalysis.IntervalMatrix.mem_linearSolutionSet_iff]
    refine ⟨(1 : Matrix τ τ ℝ) - a.Q, NumericalAnalysis.IntervalMatrix.mem_oneSub hQ_clamped,
      a.R *ᵥ (1 : σ → ℝ), hRHS_mem, ?_⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add, add_comm (a.R *ᵥ (1 : σ → ℝ))]
    exact hbell
  have hv_tight : NumericalAnalysis.IntervalMatrix.vecMem
      (tightenedReachabilityVBox prog θBox α hα k) a.v :=
    NumericalAnalysis.IntervalMatrix.mem_gaussSeidelIter
      (diag_lo_pos_oneSub_clampedReachQBox prog θBox hα) hv_sol hv_init k
  exact ⟨ha, (NumericalAnalysis.IntervalMatrix.vecMem_iff _ _).mpr hθ_mem,
    (NumericalAnalysis.IntervalMatrix.vecMem_iff _ _).mpr hπ_mem,
    hQ_clamped, hR_mem, hRHS_mem, hv_init, hv_tight⟩

/-- Appendix D.2 preserves extended-real window feasibility `Wmin ≤ a.πT ⬝ᵥ a.v ≤ Wmax` for
`ReachabilityProgram` whenever `∀ i, ∑ j, a.Q i j ≤ α < 1`. -/
theorem isPropagatedReachabilityWindowFeasible_iff
    (prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval)
    (hθBox : ∀ x ∈ prog.X, ∀ (i : ιf) (j : ℓ i), (θBox ⟨i, j⟩).mem (prog.f i x j))
    (α : ℝ) (hα : α < 1) (k : ℕ) (Wmin Wmax : EReal)
    (a : ReachabilityAssignment τ σ μ ιf ℓ) (hQ_α : ∀ i, ∑ j, a.Q i j ≤ α) :
    IsPropagatedReachabilityWindowFeasible prog θBox α hα k Wmin Wmax a ↔
      IsReachabilityWindowFeasible prog Wmin Wmax a := by
  rw [IsPropagatedReachabilityWindowFeasible, isReachabilityWindowFeasible_iff,
    isPropagatedReachabilityFeasible_iff prog θBox hθBox α hα k a hQ_α]

/-- Under uniform `∑ j, a.Q i j ≤ α < 1`, Appendix D.2 bound propagation and `k`-step
Gauss-Seidel tightening preserve the exact set of achievable reachability objective values. -/
theorem propagatedReachability_objectiveSet_eq
    (prog : ReachabilityProgram τ σ μ ιf ℓ κπ κQR)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval)
    (hθBox : ∀ x ∈ prog.X, ∀ (i : ιf) (j : ℓ i), (θBox ⟨i, j⟩).mem (prog.f i x j))
    (α : ℝ) (hα : α < 1) (k : ℕ)
    (hQ_α : ∀ a, IsReachabilityFeasible prog a → ∀ i, ∑ j, a.Q i j ≤ α) :
    { val : ℝ | ∃ a, IsPropagatedReachabilityFeasible prog θBox α hα k a ∧
        val = a.πT ⬝ᵥ a.v } =
      { val : ℝ | ∃ a, IsReachabilityFeasible prog a ∧ val = a.πT ⬝ᵥ a.v } := by
  ext val; constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha.1, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, (isPropagatedReachabilityFeasible_iff prog θBox hθBox α hα k a (hQ_α a ha)).mpr ha,
      rfl⟩

end InitialAndTightenedReachability
end ReachabilityAlgorithm

section HittingTimeAlgorithm

/-- Propagated interval vector for initial transient distribution `πT` in a hitting-time
program. -/
def propagatedHitPiBox (prog : HittingTimeProgram τ μ ιf ℓ κπ κQ)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) : τ → NumericalAnalysis.RealInterval :=
  affineIntervalBound prog.Aπ prog.bπ θBox

/-- Propagated interval matrix for transient submatrix `Q` in a hitting-time program. -/
def propagatedHitQBox (prog : HittingTimeProgram τ μ ιf ℓ κπ κQ)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) :
    NumericalAnalysis.IntervalMatrix τ τ :=
  NumericalAnalysis.IntervalMatrix.ofEntry fun i j ↦
    affineIntervalBound prog.AQ prog.bQ θBox (i, j)

/-- Propagated hitting-time matrix `Q` clamped entrywise to `substochasticEntryInterval α`. -/
def clampedHitQBox (prog : HittingTimeProgram τ μ ιf ℓ κπ κQ)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) (α : ℝ) :
    NumericalAnalysis.IntervalMatrix τ τ :=
  clampIntervalMatrix (substochasticEntryInterval α) (propagatedHitQBox prog θBox)

/-- Every diagonal interval of `oneSub (clampedHitQBox prog θBox α)` has strictly positive lower
endpoint directly from `hα : α < 1`. -/
theorem diag_lo_pos_oneSub_clampedHitQBox [DecidableEq τ]
    (prog : HittingTimeProgram τ μ ιf ℓ κπ κQ)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) {α : ℝ} (hα : α < 1) (i : τ) :
    0 < (NumericalAnalysis.IntervalMatrix.oneSub (clampedHitQBox prog θBox α)).lo i i :=
  (diag_lo_pos_oneSub_clamped hα (propagatedHitQBox prog θBox) i).2.2.1

/-- Initial interval enclosure `[0, 1 / (1 - α)]` of `v = (1 - Q)⁻¹ 1` under `∑ j, Q i j ≤ α < 1`.
-/
def initialHittingTimeVBox (α : ℝ) (hα : α < 1) : τ → NumericalAnalysis.RealInterval :=
  fun _ ↦ ⟨0, 1 / (1 - α), one_div_nonneg.mpr (sub_pos.mpr hα).le⟩
/-- Lower endpoint of `initialHittingTimeVBox`. -/
@[simp, grind =] theorem initialHittingTimeVBox_lo (α : ℝ) (hα : α < 1) (i : τ) :
    (initialHittingTimeVBox α hα i).lo = 0 := by rfl
/-- Upper endpoint of `initialHittingTimeVBox`. -/
@[simp, grind =] theorem initialHittingTimeVBox_hi (α : ℝ) (hα : α < 1) (i : τ) :
    (initialHittingTimeVBox α hα i).hi = 1 / (1 - α) := by rfl

variable [Fintype τ] [LinearOrder τ] [Nonempty τ]

/-- Tightened interval enclosure of the hitting-time value vector `v` after `k` Gauss-Seidel sweeps.
-/
def tightenedHittingTimeVBox (prog : HittingTimeProgram τ μ ιf ℓ κπ κQ)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) (α : ℝ) (hα : α < 1) (k : ℕ) :
    τ → NumericalAnalysis.RealInterval :=
  NumericalAnalysis.IntervalMatrix.gaussSeidelIter
    (NumericalAnalysis.IntervalMatrix.oneSub (clampedHitQBox prog θBox α))
    (diag_lo_pos_oneSub_clampedHitQBox prog θBox hα)
    (fun _ ↦ NumericalAnalysis.RealInterval.singleton 1) k (initialHittingTimeVBox α hα)

/-- Propagated feasibility predicate for the hitting-time bilinear program with clamped `Q`
and `k`-step interval Gauss-Seidel tightening under uniform row-sum bound `α < 1`. -/
def IsPropagatedHittingTimeFeasible (prog : HittingTimeProgram τ μ ιf ℓ κπ κQ)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) (α : ℝ) (hα : α < 1) (k : ℕ)
    (a : HittingTimeAssignment τ μ ιf ℓ) : Prop :=
  IsHittingTimeFeasible prog a ∧
    NumericalAnalysis.IntervalMatrix.vecMem θBox a.θ ∧
    NumericalAnalysis.IntervalMatrix.vecMem (propagatedHitPiBox prog θBox) a.πT ∧
    (clampedHitQBox prog θBox α).mem a.Q ∧
    NumericalAnalysis.IntervalMatrix.vecMem (initialHittingTimeVBox α hα) a.v ∧
    NumericalAnalysis.IntervalMatrix.vecMem (tightenedHittingTimeVBox prog θBox α hα k) a.v

/-- Extended-real window feasibility predicate for the propagated hitting-time program. -/
def IsPropagatedHittingTimeWindowFeasible (prog : HittingTimeProgram τ μ ιf ℓ κπ κQ)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval) (α : ℝ) (hα : α < 1) (k : ℕ)
    (Wmin Wmax : EReal) (a : HittingTimeAssignment τ μ ιf ℓ) : Prop :=
  IsPropagatedHittingTimeFeasible prog θBox α hα k a ∧
    Wmin ≤ ((a.πT ⬝ᵥ a.v : ℝ) : EReal) ∧ ((a.πT ⬝ᵥ a.v : ℝ) : EReal) ≤ Wmax

/-- Appendix D.2 (`main.tex:722-726`) preserves hitting-time feasibility for every assignment with
`∀ i, ∑ j, a.Q i j ≤ α < 1`. -/
theorem isPropagatedHittingTimeFeasible_iff (prog : HittingTimeProgram τ μ ιf ℓ κπ κQ)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval)
    (hθBox : ∀ x ∈ prog.X, ∀ (i : ιf) (j : ℓ i), (θBox ⟨i, j⟩).mem (prog.f i x j))
    (α : ℝ) (hα : α < 1) (k : ℕ) (a : HittingTimeAssignment τ μ ιf ℓ)
    (hQ_α : ∀ i, ∑ j, a.Q i j ≤ α) :
    IsPropagatedHittingTimeFeasible prog θBox α hα k a ↔
      IsHittingTimeFeasible prog a := by
  refine ⟨fun h ↦ h.1, fun ha ↦ ?_⟩
  obtain ⟨hθ_mem, hπ_mem, hQ_mem⟩ := hittingTimeProgram_affine_bounds ha hθBox
  rcases isHittingTimeFeasible_iff.mp ha with ⟨hbell, _, _, _, _, _, hQsub, _, _⟩
  have hQ_clamped : (clampedHitQBox prog θBox α).mem a.Q :=
    mem_clampIntervalMatrix (fun i j ↦ mem_substochasticEntryInterval (hQsub.nonneg i j)
      ((Finset.single_le_sum (fun l _ ↦ hQsub.nonneg i l) (Finset.mem_univ j)).trans (hQ_α i)))
      hQ_mem
  have hv_eq : a.v = ((1 : Matrix τ τ ℝ) - a.Q)⁻¹ *ᵥ (1 : τ → ℝ) :=
    eq_inv_one_sub_mulVec_of_strictlyRowSubstochastic hQsub hbell
  have hv_init : NumericalAnalysis.IntervalMatrix.vecMem (initialHittingTimeVBox α hα) a.v := by
    rw [NumericalAnalysis.IntervalMatrix.vecMem_iff]
    intro i; rw [hv_eq, NumericalAnalysis.RealInterval.mem_def, initialHittingTimeVBox_lo,
      initialHittingTimeVBox_hi]
    exact hittingTime_v_bounds_uniform hQsub.nonneg hQ_α hα i
  have hv_sol : a.v ∈ NumericalAnalysis.IntervalMatrix.linearSolutionSet
      (NumericalAnalysis.IntervalMatrix.oneSub (clampedHitQBox prog θBox α))
      (fun _ ↦ NumericalAnalysis.RealInterval.singleton 1) := by
    rw [NumericalAnalysis.IntervalMatrix.mem_linearSolutionSet_iff]
    refine ⟨(1 : Matrix τ τ ℝ) - a.Q, NumericalAnalysis.IntervalMatrix.mem_oneSub hQ_clamped,
      (1 : τ → ℝ), (NumericalAnalysis.IntervalMatrix.vecMem_iff _ _).mpr
        (fun _ ↦ (NumericalAnalysis.RealInterval.mem_singleton 1 1).mpr rfl), ?_⟩
    rw [Matrix.sub_mulVec, Matrix.one_mulVec, sub_eq_iff_eq_add, add_comm (1 : τ → ℝ)]
    exact hbell
  have hv_tight : NumericalAnalysis.IntervalMatrix.vecMem
      (tightenedHittingTimeVBox prog θBox α hα k) a.v :=
    NumericalAnalysis.IntervalMatrix.mem_gaussSeidelIter
      (diag_lo_pos_oneSub_clampedHitQBox prog θBox hα) hv_sol hv_init k
  exact ⟨ha, (NumericalAnalysis.IntervalMatrix.vecMem_iff _ _).mpr hθ_mem,
    (NumericalAnalysis.IntervalMatrix.vecMem_iff _ _).mpr hπ_mem,
    hQ_clamped, hv_init, hv_tight⟩

/-- Appendix D.2 preserves extended-real window feasibility `Wmin ≤ a.πT ⬝ᵥ a.v ≤ Wmax` for
`HittingTimeProgram` whenever `∀ i, ∑ j, a.Q i j ≤ α < 1`. -/
theorem isPropagatedHittingTimeWindowFeasible_iff
    (prog : HittingTimeProgram τ μ ιf ℓ κπ κQ)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval)
    (hθBox : ∀ x ∈ prog.X, ∀ (i : ιf) (j : ℓ i), (θBox ⟨i, j⟩).mem (prog.f i x j))
    (α : ℝ) (hα : α < 1) (k : ℕ) (Wmin Wmax : EReal)
    (a : HittingTimeAssignment τ μ ιf ℓ) (hQ_α : ∀ i, ∑ j, a.Q i j ≤ α) :
    IsPropagatedHittingTimeWindowFeasible prog θBox α hα k Wmin Wmax a ↔
      IsHittingTimeWindowFeasible prog Wmin Wmax a := by
  rw [IsPropagatedHittingTimeWindowFeasible, isHittingTimeWindowFeasible_iff,
    isPropagatedHittingTimeFeasible_iff prog θBox hθBox α hα k a hQ_α]

/-- Under uniform `∑ j, a.Q i j ≤ α < 1`, Appendix D.2 bound propagation and `k`-step
Gauss-Seidel tightening preserve the exact set of achievable hitting-time objective values. -/
theorem propagatedHittingTime_objectiveSet_eq
    (prog : HittingTimeProgram τ μ ιf ℓ κπ κQ)
    (θBox : (Σ i, ℓ i) → NumericalAnalysis.RealInterval)
    (hθBox : ∀ x ∈ prog.X, ∀ (i : ιf) (j : ℓ i), (θBox ⟨i, j⟩).mem (prog.f i x j))
    (α : ℝ) (hα : α < 1) (k : ℕ)
    (hQ_α : ∀ a, IsHittingTimeFeasible prog a → ∀ i, ∑ j, a.Q i j ≤ α) :
    { val : ℝ | ∃ a, IsPropagatedHittingTimeFeasible prog θBox α hα k a ∧
        val = a.πT ⬝ᵥ a.v } =
      { val : ℝ | ∃ a, IsHittingTimeFeasible prog a ∧ val = a.πT ⬝ᵥ a.v } := by
  ext val; constructor
  · rintro ⟨a, ha, rfl⟩; exact ⟨a, ha.1, rfl⟩
  · rintro ⟨a, ha, rfl⟩
    exact ⟨a, (isPropagatedHittingTimeFeasible_iff prog θBox hθBox α hα k a (hQ_α a ha)).mpr ha,
      rfl⟩

end HittingTimeAlgorithm

end AlgorithmOptimality

end

end Papers.arxiv_2501_15767
