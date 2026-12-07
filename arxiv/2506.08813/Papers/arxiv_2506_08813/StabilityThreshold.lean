module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Kevin Schäfers, Jacob Finkenrath, Michael
   Günther, Francesco Knechtli, "Numerical stability of force-gradient integrators and their
   Hessian-free variants in lattice QCD simulations", arXiv:2506.08813 (v2),
   https://arxiv.org/abs/2506.08813v2, DOI: https://doi.org/10.1016/j.cpc.2026.110034. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_08813.HarmonicTransfer
public import Mathlib.Data.List.TFAE

import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.Algebra.Polynomial.Div
import Mathlib.Algebra.Polynomial.Eval.SMul
import Mathlib.Algebra.Polynomial.RingDivision
import Mathlib.Data.Finset.Sort
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Topology.Algebra.Polynomial

/-!
# Linear Stability Thresholds of Self-Adjoint Force-Gradient Integrators

This module formalizes the spectral stability characterization, polynomial stability bound,
root-multiplicity determination of the linear stability threshold, and optimal `BACAB`/`BADAB`
threshold from Section 3 of Schäfers, Finkenrath, Günther, and Knechtli, *Numerical stability of
force-gradient integrators and their Hessian-free variants in lattice QCD simulations*
(`arXiv:2506.08813v2`), under standard Lean axioms.

## Main declarations

- `IsStableStabilityMatrix`, `oscStabilityThreshold`, `oscStabilityInterval`,
  `oscStabilityThreshold_eq_sSup_Ioo`, `isGreatest_oscStabilityThreshold`.
- `oscPhaseAngle`, `oscRotationMatrix`, `oscStability_tfae`,
  `isStableStabilityMatrix_iff_isDiagModulusOneComplex`,
  `isStableStabilityMatrix_iff_isSimilarToRotationArccos`.
- `oscPolyStabilityBound`, `HasUnitModulusEigenvalues`,
  `oscStabilityThreshold_le_oscPolyStabilityBound`,
  `Icc_subset_neg_oscPolyStabilityBound_of_hasUnitModulusEigenvalues`,
  `preconnected_subset_neg_oscPolyStabilityBound_of_hasUnitModulusEigenvalues`.
- `oscPolyStabilityBound_isSmallestPosOddRoot`, `exists_enum_even_roots_oscStabilityPoly`,
  `oscStabilityThreshold_eq_oscPolyStabilityBound_of_forall_even_root_zero`,
  `oscStabilityThreshold_eq_min_violating_even_root`, `oscStabilityThreshold_eq_of_even_roots_enum`.
- `bacabStages_even_real_roots_eq_singleton_zero`, `oscPolyStabilityBound_bacabStages`,
  `oscStabilityThreshold_bacabStages`, `bacabStages_optimal_stabilityThreshold`.

## Source correspondence

- `linear_stability_analysis.tex` (`arXiv:2506.08813v2`, Section 3):
  - Lines 149–152, Definition 1: `IsStableStabilityMatrix`,
    `isPowerBoundedMatrix_iff_bounded_ge_one`, `isStableStabilityMatrix_iff_opNorm_bounded_ge_one`,
    `oscStabilityThreshold`, `oscStabilityInterval`, `oscStabilityThreshold_eq_sSup_Ioo`,
    `isGreatest_oscStabilityThreshold`.
  - Lines 157–169, Proposition 1: `oscPhaseAngle`, `oscRotationMatrix`, `oscStability_tfae`,
    `isStableStabilityMatrix_iff_isDiagModulusOneComplex`,
    `isStableStabilityMatrix_iff_isSimilarToRotationArccos`.
  - Line 173, Definition 2: `oscPolyStabilityBound`, `oscPolyStabilityBound_eq_sSup_Icc`,
    `isGreatest_oscPolyStabilityBound`.
  - Lines 176–178, Remark 2: `HasUnitModulusEigenvalues`,
    `oscStabilityThreshold_le_oscPolyStabilityBound`,
    `hasUnitModulusEigenvalues_oscStabilityMatrix_of_mem_Icc`,
    `Icc_subset_neg_oscPolyStabilityBound_of_hasUnitModulusEigenvalues`,
    `preconnected_subset_neg_oscPolyStabilityBound_of_hasUnitModulusEigenvalues`.
  - Lines 182–198, Proposition 2 & Eq. (20):
    `oscPolyStabilityBound_isSmallestPosOddRoot`, `oscViolatingEvenRoots`,
    `exists_enum_even_roots_oscStabilityPoly`,
    `oscStabilityThreshold_eq_oscPolyStabilityBound_of_forall_even_root_zero`,
    `oscStabilityThreshold_eq_min_violating_even_root`,
    `oscStabilityThreshold_eq_of_even_roots_enum`.
  - Lines 200–203, Example 2: `bacabStages_even_real_roots_eq_singleton_zero`,
    `bacabStages_even_roots_Icc_eq_singleton_zero`, `oscPolyStabilityBound_bacabStages`,
    `oscStabilityThreshold_bacabStages`, `bacabStages_optimal_stabilityThreshold`.

## Formalization Notes

None.
-/

@[expose] public section
open scoped Topology Matrix
namespace Papers.arxiv_2506_08813
open NumericalAnalysis

private lemma vec2_ext {α : Type*} {u v : Fin 2 → α} (h0 : u 0 = v 0) (h1 : u 1 = v 1) :
    u = v := funext (Fin.forall_fin_two.mpr ⟨h0, h1⟩)
private lemma mat2_ext {α : Type*} {A B : Matrix (Fin 2) (Fin 2) α}
    (h00 : A 0 0 = B 0 0) (h01 : A 0 1 = B 0 1) (h10 : A 1 0 = B 1 0) (h11 : A 1 1 = B 1 1) :
    A = B := Matrix.ext (Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨h00, h01⟩, Fin.forall_fin_two.mpr ⟨h10, h11⟩⟩)

/-! ### 1. Stability of $\mathbf{K}(z)$, Stability Threshold $z_*$, and Stability Interval -/

section StabilityInterval

/-- Stability of $\mathbf{K}(z)$: powers $\mathbf{K}(z)^i$ remain uniformly bounded. -/
def IsStableStabilityMatrix (stages : List ForceGradientStage) (z : ℝ) : Prop :=
  IsPowerBoundedMatrix (oscStabilityMatrix stages z)
lemma isStableStabilityMatrix_def (stages : List ForceGradientStage) (z : ℝ) :
    IsStableStabilityMatrix stages z = IsPowerBoundedMatrix (oscStabilityMatrix stages z) := rfl
@[simp, grind =] lemma isStableStabilityMatrix_iff {stages : List ForceGradientStage} {z : ℝ} :
    IsStableStabilityMatrix stages z ↔ IsPowerBoundedMatrix (oscStabilityMatrix stages z) :=
  Iff.rfl

/-- Equivalence between `IsPowerBoundedMatrix` and entrywise boundedness of `A ^ i` for `i ≥ 1`. -/
theorem isPowerBoundedMatrix_iff_bounded_ge_one (A : Matrix (Fin 2) (Fin 2) ℝ) :
    IsPowerBoundedMatrix A ↔ ∃ C : ℝ, ∀ i : ℕ, 1 ≤ i → ∀ r c : Fin 2, |(A ^ i) r c| ≤ C := by
  rw [isPowerBoundedMatrix_iff]
  refine ⟨fun ⟨C, _, hC⟩ ↦ ⟨C, fun i _ r c ↦ hC i r c⟩, fun ⟨C, hC⟩ ↦ ?_⟩
  refine ⟨max C 1, le_trans zero_le_one (le_max_right C 1), fun n ↦ ?_⟩
  rcases n with _ | n
  · rw [pow_zero]; exact Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨by simp, by simp⟩, Fin.forall_fin_two.mpr ⟨by simp, by simp⟩⟩
  · exact fun r c ↦ (hC (n + 1) (Nat.succ_pos n) r c).trans (le_max_left C 1)

open scoped Matrix.Norms.Operator in
/-- Operator-norm characterization of `IsStableStabilityMatrix` over all step counts `i ≥ 1`. -/
theorem isStableStabilityMatrix_iff_opNorm_bounded_ge_one
    (stages : List ForceGradientStage) (z : ℝ) : IsStableStabilityMatrix stages z ↔
      ∃ C : ℝ, ∀ i : ℕ, 1 ≤ i → ‖oscStabilityMatrix stages z ^ i‖ ≤ C := by
  rw [isStableStabilityMatrix_iff, isPowerBoundedMatrix_iff_opNorm_le]
  refine ⟨fun ⟨C, _, hC⟩ ↦ ⟨C, fun i _ ↦ hC i⟩, fun ⟨C, hC⟩ ↦ ?_⟩
  refine ⟨max C ‖(1 : Matrix (Fin 2) (Fin 2) ℝ)‖,
    le_trans (norm_nonneg _) (le_max_right _ _), fun n ↦ ?_⟩
  rcases n with _ | n
  · rw [pow_zero]; exact le_max_right _ _
  · exact (hC (n + 1) (Nat.succ_pos n)).trans (le_max_left _ _)

/-- Symmetry of stability under sign reversal $z \mapsto -z$. -/
theorem isStableStabilityMatrix_neg_iff (stages : List ForceGradientStage) (z : ℝ) :
    IsStableStabilityMatrix stages (-z) ↔ IsStableStabilityMatrix stages z := by
  rw [isStableStabilityMatrix_iff, isStableStabilityMatrix_iff]
  have hrefl2 : reflectSignMatrix * reflectSignMatrix = 1 :=
    mat2_ext (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
      (by simp [Matrix.mul_apply, Fin.sum_univ_two])
  have hpow : ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (n : ℕ),
      (reflectSignMatrix * A * reflectSignMatrix) ^ n =
        reflectSignMatrix * A ^ n * reflectSignMatrix := fun A n ↦ by
    induction n with
    | zero => simpa using hrefl2.symm
    | succ n ih =>
      rw [pow_succ, pow_succ, ih]
      calc reflectSignMatrix * A ^ n * reflectSignMatrix *
            (reflectSignMatrix * A * reflectSignMatrix)
          = reflectSignMatrix * A ^ n * (reflectSignMatrix * reflectSignMatrix) * A *
              reflectSignMatrix := by simp only [mul_assoc]
        _ = reflectSignMatrix * (A ^ n * A) * reflectSignMatrix := by
            rw [hrefl2, mul_one]; simp only [mul_assoc]
  have hentry : ∀ (A : Matrix (Fin 2) (Fin 2) ℝ) (r c : Fin 2),
      |(reflectSignMatrix * A * reflectSignMatrix) r c| = |A r c| := fun A ↦
    Fin.forall_fin_two.mpr
      ⟨Fin.forall_fin_two.mpr ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two],
          by simp [Matrix.mul_apply, Fin.sum_univ_two]⟩,
       Fin.forall_fin_two.mpr ⟨by simp [Matrix.mul_apply, Fin.sum_univ_two],
          by simp [Matrix.mul_apply, Fin.sum_univ_two]⟩⟩
  refine ⟨fun ⟨C, hC0, hC⟩ ↦ ⟨C, hC0, fun n r c ↦ ?_⟩,
    fun ⟨C, hC0, hC⟩ ↦ ⟨C, hC0, fun n r c ↦ ?_⟩⟩
  · rw [← hentry (oscStabilityMatrix stages z ^ n) r c, ← hpow, conj_oscStabilityMatrix_neg]
    exact hC n r c
  · rw [← conj_oscStabilityMatrix_neg, hpow, hentry]; exact hC n r c

/-- Linear stability threshold $z_*$ of a force-gradient stage list. -/
noncomputable def oscStabilityThreshold (stages : List ForceGradientStage) : ℝ :=
  stabilityThreshold (oscStabilityMatrix stages)
lemma oscStabilityThreshold_def (stages : List ForceGradientStage) :
    oscStabilityThreshold stages = stabilityThreshold (oscStabilityMatrix stages) := rfl

/-- Open symmetric stability interval $(-z_*, z_*)$ of `oscStabilityMatrix stages`. -/
noncomputable def oscStabilityInterval (stages : List ForceGradientStage) : Set ℝ :=
  Set.Ioo (-oscStabilityThreshold stages) (oscStabilityThreshold stages)
lemma oscStabilityInterval_def (stages : List ForceGradientStage) :
    oscStabilityInterval stages =
      Set.Ioo (-oscStabilityThreshold stages) (oscStabilityThreshold stages) := rfl
@[simp, grind =] lemma mem_oscStabilityInterval_iff {stages : List ForceGradientStage} {z : ℝ} :
    z ∈ oscStabilityInterval stages ↔
      -oscStabilityThreshold stages < z ∧ z < oscStabilityThreshold stages := Iff.rfl

/-- Symmetric-interval supremum characterization of $z_*$. -/
theorem oscStabilityThreshold_eq_sSup_Ioo (stages : List ForceGradientStage) :
    oscStabilityThreshold stages =
      sSup { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Ioo (-z₀) z₀, IsStableStabilityMatrix stages z } := by
  rw [oscStabilityThreshold_def, stabilityThreshold_def]; congr 1; ext z₀
  change (0 ≤ z₀ ∧ ∀ z ∈ Set.Ico 0 z₀, IsPowerBoundedMatrix (oscStabilityMatrix stages z)) ↔
    (0 ≤ z₀ ∧ ∀ z ∈ Set.Ioo (-z₀) z₀, IsStableStabilityMatrix stages z)
  refine and_congr_right fun _ ↦ ⟨fun h z ⟨hz_gt, hz_lt⟩ ↦ ?_,
    fun h z ⟨hz_nonneg, hz_lt⟩ ↦ h z ⟨by linarith, hz_lt⟩⟩
  rcases le_or_gt 0 z with hz_nonneg | hz_neg
  · exact h z ⟨hz_nonneg, hz_lt⟩
  · exact (isStableStabilityMatrix_neg_iff stages z).mp (h (-z) ⟨by linarith, by linarith⟩)

/-- Nonnegativity of `oscStabilityThreshold`. -/
theorem oscStabilityThreshold_nonneg (stages : List ForceGradientStage) :
    0 ≤ oscStabilityThreshold stages := by
  rw [oscStabilityThreshold_def, stabilityThreshold_def]
  by_cases hbdd : BddAbove
      { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Ico 0 z₀, IsPowerBoundedMatrix (oscStabilityMatrix stages z) }
  · exact le_csSup hbdd ⟨le_refl 0, by simp⟩
  · rw [Real.sSup_of_not_bddAbove hbdd]

/-- Every point inside $(-z_*, z_*)$ yields a stable matrix $\mathbf{K}(z)$. -/
theorem isStableStabilityMatrix_of_mem_Ioo {stages : List ForceGradientStage} {z : ℝ}
    (hz : z ∈ oscStabilityInterval stages) : IsStableStabilityMatrix stages z := by
  rw [oscStabilityInterval_def, oscStabilityThreshold_eq_sSup_Ioo] at hz
  obtain ⟨z₀, hz₀_mem, hz₀_gt⟩ := exists_lt_of_lt_csSup
    (s := { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ w ∈ Set.Ioo (-z₀) z₀, IsStableStabilityMatrix stages w })
    ⟨0, le_refl 0, by simp⟩ (abs_lt.mpr hz)
  exact hz₀_mem.2 z (abs_lt.mp hz₀_gt)

end StabilityInterval

/-! ### 2. Spectral Characterization of Stability -/

section SpectralCharacterization

/-- Stability phase angle $\Psi(z) = \arccos \mathfrak{p}(z)$ of `stages` at $z$. -/
noncomputable def oscPhaseAngle (stages : List ForceGradientStage) (z : ℝ) : ℝ :=
  Real.arccos ((oscStabilityPoly stages).eval z)
lemma oscPhaseAngle_def (stages : List ForceGradientStage) (z : ℝ) :
    oscPhaseAngle stages z = Real.arccos ((oscStabilityPoly stages).eval z) := rfl

/-- Planar rotation matrix $\mathbf{S}(z)$ at angle $\Psi(z) = \arccos \mathfrak{p}(z)$. -/
noncomputable def oscRotationMatrix (stages : List ForceGradientStage) (z : ℝ) :
    Matrix (Fin 2) (Fin 2) ℝ := rotationMatrix2 (oscPhaseAngle stages z)
lemma oscRotationMatrix_def (stages : List ForceGradientStage) (z : ℝ) :
    oscRotationMatrix stages z = rotationMatrix2 (oscPhaseAngle stages z) := rfl

private lemma half_trace_oscStabilityMatrix (stages : List ForceGradientStage) (z : ℝ) :
    (oscStabilityMatrix stages z 0 0 + oscStabilityMatrix stages z 1 1) / 2 =
      (oscStabilityPoly stages).eval z := by
  rw [oscStabilityPoly_eval_eq_half_trace]
  simp only [Matrix.trace, Matrix.diag_apply, Fin.sum_univ_two]; ring

/-- Equivalence between stability of $\mathbf{K}(z)$ and complex diagonalizability with
eigenvalues of modulus $1$. -/
theorem isStableStabilityMatrix_iff_isDiagModulusOneComplex
    (stages : List ForceGradientStage) (z : ℝ) :
    IsStableStabilityMatrix stages z ↔ IsDiagModulusOneComplex (oscStabilityMatrix stages z) := by
  rw [isStableStabilityMatrix_iff]
  exact isPowerBoundedMatrix_iff_isDiagModulusOneComplex (det_oscStabilityMatrix stages z)

/-- Equivalence between stability of $\mathbf{K}(z)$ and $|\mathfrak{p}(z)| \le 1$ together with
real similarity to $\mathbf{S}(z)$. -/
theorem isStableStabilityMatrix_iff_isSimilarToRotationArccos
    (stages : List ForceGradientStage) (z : ℝ) : IsStableStabilityMatrix stages z ↔
      |(oscStabilityPoly stages).eval z| ≤ 1 ∧
        ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.det ≠ 0 ∧
          P⁻¹ * oscStabilityMatrix stages z * P = oscRotationMatrix stages z := by
  rw [isStableStabilityMatrix_iff,
    isPowerBoundedMatrix_iff_isSimilarToRotationArccos (det_oscStabilityMatrix stages z),
    isSimilarToRotationArccos_def, oscRotationMatrix_def, oscPhaseAngle_def,
    half_trace_oscStabilityMatrix]

/-- Three-way spectral equivalence for a self-adjoint force-gradient integrator. -/
theorem oscStability_tfae {stages : List ForceGradientStage}
    (hsym : IsSelfAdjointStages stages) (z : ℝ) :
    List.TFAE [IsStableStabilityMatrix stages z,
      IsDiagModulusOneComplex (oscStabilityMatrix stages z),
      |(oscStabilityPoly stages).eval z| ≤ 1 ∧ ∃ P : Matrix (Fin 2) (Fin 2) ℝ, P.det ≠ 0 ∧
        P⁻¹ * oscStabilityMatrix stages z * P = oscRotationMatrix stages z] := by
  obtain ⟨h00, h11⟩ := oscStabilityMatrix_diag_eq hsym z
  have htr : (oscStabilityMatrix stages z 0 0 + oscStabilityMatrix stages z 1 1) / 2 =
      (oscStabilityPoly stages).eval z := by rw [h00, h11]; ring
  tfae_have 1 ↔ 2 := isStableStabilityMatrix_iff_isDiagModulusOneComplex stages z
  tfae_have 1 ↔ 3 := by
    rw [isStableStabilityMatrix_iff,
      isPowerBoundedMatrix_iff_isSimilarToRotationArccos (det_oscStabilityMatrix stages z),
      isSimilarToRotationArccos_def, oscRotationMatrix_def, oscPhaseAngle_def, htr]
  tfae_finish

end SpectralCharacterization

/-! ### 3. Polynomial Stability Bound $z^*$ and Unit-Modulus Eigenvalue Interval -/

section PolyBoundAndUnitModulus

/-- Polynomial stability bound $z^*$ of `stages`. -/
noncomputable def oscPolyStabilityBound (stages : List ForceGradientStage) : ℝ :=
  polyStabilityBound (oscStabilityPoly stages)
lemma oscPolyStabilityBound_def (stages : List ForceGradientStage) :
    oscPolyStabilityBound stages = polyStabilityBound (oscStabilityPoly stages) := rfl

private lemma poly_sq_low_coeffs (p : Polynomial ℝ) :
    (p ^ 2).coeff 0 = p.coeff 0 ^ 2 ∧ (p ^ 2).coeff 1 = 2 * p.coeff 0 * p.coeff 1 ∧
      (p ^ 2).coeff 2 = 2 * p.coeff 0 * p.coeff 2 + p.coeff 1 ^ 2 := by
  simp only [pow_two, Polynomial.coeff_mul]
  rw [show Finset.antidiagonal 0 = {(0, 0)} by decide,
    show Finset.antidiagonal 1 = {(0, 1), (1, 0)} by decide,
    show Finset.antidiagonal 2 = {(0, 2), (1, 1), (2, 0)} by decide,
    Finset.sum_singleton, Finset.sum_pair (by decide), Finset.sum_insert (by decide),
    Finset.sum_pair (by decide)]
  exact ⟨by ring, by ring, by ring⟩

private lemma consistent_poly_props {stages : List ForceGradientStage}
    (hcons : IsConsistentStages stages) :
    0 < oscPolyStabilityBound stages ∧
      BddAbove { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Ico 0 z₀, |(oscStabilityPoly stages).eval z| ≤ 1 } ∧
      (oscStabilityPoly stages) ^ 2 - 1 ≠ 0 ∧
      ∀ z ∈ Set.Icc 0 (oscPolyStabilityBound stages), |(oscStabilityPoly stages).eval z| ≤ 1 := by
  set p : Polynomial ℝ := oscStabilityPoly stages
  obtain ⟨hp0, hp1, hp2, _, _⟩ := oscStabilityPoly_consistent_low_coeffs hcons
  obtain ⟨_, _, hsq2⟩ := poly_sq_low_coeffs p
  have hdeg_pos : 0 < p.natDegree := Nat.lt_of_lt_of_le (by decide : 0 < 2)
    (Polynomial.le_natDegree_of_ne_zero (by rw [hp2]; norm_num))
  have hbdd : BddAbove { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Ico 0 z₀, |p.eval z| ≤ 1 } := by
    have htend := p.tendsto_norm_atTop (Polynomial.natDegree_pos_iff_degree_pos.mp hdeg_pos)
      tendsto_norm_atTop_atTop
    obtain ⟨M, hM⟩ := Filter.eventually_atTop.mp
      ((htend.eventually (Filter.eventually_gt_atTop 1)).mono fun x hx ↦ by
        simpa [Real.norm_eq_abs] using hx)
    refine ⟨max M 0, fun z₀ hz₀ ↦ ?_⟩
    by_contra hlt; push Not at hlt
    linarith [hz₀.2 (max M 0) ⟨le_max_right M 0, hlt⟩, hM (max M 0) (le_max_left M 0)]
  have hf_ne : p ^ 2 - 1 ≠ 0 := fun hzero ↦ by
    have hc2 := congrArg (fun q : Polynomial ℝ ↦ q.coeff 2) hzero
    rw [Polynomial.coeff_sub, hsq2, hp0, hp1, hp2, Polynomial.coeff_one] at hc2; norm_num at hc2
  have hpos_bound : 0 < oscPolyStabilityBound stages := by
    rw [oscPolyStabilityBound_def, polyStabilityBound_def]
    obtain ⟨δ, hδ_pos, hδ⟩ :=
      Metric.mem_nhds_iff.mp (eventually_oscStabilityPoly_sq_sub_one_nonpos hcons)
    refine lt_of_lt_of_le (half_pos hδ_pos) (le_csSup hbdd ⟨le_of_lt (half_pos hδ_pos), ?_⟩)
    intro z ⟨hz0, hz_lt⟩
    have hsq : p.eval z ^ 2 - 1 ≤ 0 := hδ (by
      rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hz0]; linarith)
    exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
  have hIcc : ∀ z ∈ Set.Icc 0 (oscPolyStabilityBound stages), |p.eval z| ≤ 1 := by
    rw [oscPolyStabilityBound_def, polyStabilityBound_def] at hpos_bound ⊢
    intro z ⟨hz0, hz_le⟩
    rcases eq_or_lt_of_le hz_le with rfl | hz_lt
    · by_contra hgt; push Not at hgt
      set Z := sSup { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Ico 0 z₀, |p.eval z| ≤ 1 }
      obtain ⟨ε, hε_pos, hε⟩ := Metric.mem_nhds_iff.mp
        ((p.continuous.norm.tendsto Z).eventually (Ioi_mem_nhds hgt))
      let w : ℝ := max 0 (Z - ε / 2)
      have hw_lt : w < Z := max_lt hpos_bound (by linarith)
      obtain ⟨z₁, hz₁_mem, hw_lt_z₁⟩ := exists_lt_of_lt_csSup
        (s := { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Ico 0 z₀, |p.eval z| ≤ 1 })
        ⟨0, le_refl 0, by simp⟩ hw_lt
      have hw_gt1 : 1 < |p.eval w| := hε (by
        rw [Metric.mem_ball, Real.dist_eq, abs_lt]
        exact ⟨by linarith [le_max_right 0 (Z - ε / 2)], by linarith⟩)
      linarith [hz₁_mem.2 w ⟨le_max_left _ _, hw_lt_z₁⟩]
    · obtain ⟨z₁, hz₁_mem, hz_lt_z₁⟩ := exists_lt_of_lt_csSup
        (s := { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Ico 0 z₀, |p.eval z| ≤ 1 })
        ⟨0, le_refl 0, by simp⟩ hz_lt
      exact hz₁_mem.2 z ⟨hz0, hz_lt_z₁⟩
  exact ⟨hpos_bound, hbdd, hf_ne, hIcc⟩

/-- Positivity $z^* > 0$ for any consistent force-gradient integrator. -/
theorem oscPolyStabilityBound_pos_of_consistent {stages : List ForceGradientStage}
    (hcons : IsConsistentStages stages) : 0 < oscPolyStabilityBound stages :=
  (consistent_poly_props hcons).1

/-- Attainment $|\mathfrak{p}(z)| \le 1$ on $[0, z^*]$ for any consistent integrator. -/
theorem abs_oscStabilityPoly_le_one_of_mem_Icc {stages : List ForceGradientStage}
    (hcons : IsConsistentStages stages) {z : ℝ}
    (hz : z ∈ Set.Icc 0 (oscPolyStabilityBound stages)) :
    |(oscStabilityPoly stages).eval z| ≤ 1 := (consistent_poly_props hcons).2.2.2 z hz

/-- Closed-interval supremum characterization of $z^*$. -/
theorem oscPolyStabilityBound_eq_sSup_Icc {stages : List ForceGradientStage}
    (hcons : IsConsistentStages stages) : oscPolyStabilityBound stages =
      sSup { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Icc 0 z₀, |(oscStabilityPoly stages).eval z| ≤ 1 } := by
  obtain ⟨hpos, hbdd, _, hIcc⟩ := consistent_poly_props hcons
  have hsub : { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Icc 0 z₀, |(oscStabilityPoly stages).eval z| ≤ 1 } ⊆
      { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Ico 0 z₀, |(oscStabilityPoly stages).eval z| ≤ 1 } :=
    fun z₀ hz₀ ↦ ⟨hz₀.1, fun z hz ↦ hz₀.2 z ⟨hz.1, le_of_lt hz.2⟩⟩
  refine le_antisymm (le_csSup (hbdd.mono hsub) ⟨le_of_lt hpos, fun z hz ↦ hIcc z hz⟩) ?_
  rw [oscPolyStabilityBound_def, polyStabilityBound_def]
  exact csSup_le ⟨0, le_refl 0, fun z hz ↦ hIcc z ⟨hz.1, le_trans hz.2 (le_of_lt hpos)⟩⟩
    fun _ hz₀ ↦ le_csSup hbdd (hsub hz₀)

/-- Maximality of $z^*$ among bounds $z_0 \ge 0$ with $|\mathfrak{p}(z)| \le 1$ on $[0, z_0]$. -/
theorem le_oscPolyStabilityBound_of_forall_Icc {stages : List ForceGradientStage}
    (hcons : IsConsistentStages stages) {z₀ : ℝ} (hz₀ : 0 ≤ z₀)
    (h : ∀ z ∈ Set.Icc 0 z₀, |(oscStabilityPoly stages).eval z| ≤ 1) :
    z₀ ≤ oscPolyStabilityBound stages := by
  rw [oscPolyStabilityBound_def, polyStabilityBound_def]
  exact le_csSup (consistent_poly_props hcons).2.1 ⟨hz₀, fun z hz ↦ h z ⟨hz.1, le_of_lt hz.2⟩⟩

/-- Attainment of $z^*$ as the greatest $z_0 \ge 0$ with $|\mathfrak{p}(z)| \le 1$ on $[0, z_0]$. -/
theorem isGreatest_oscPolyStabilityBound {stages : List ForceGradientStage}
    (hcons : IsConsistentStages stages) :
    IsGreatest { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Icc 0 z₀, |(oscStabilityPoly stages).eval z| ≤ 1 }
      (oscPolyStabilityBound stages) :=
  ⟨⟨le_of_lt (oscPolyStabilityBound_pos_of_consistent hcons),
    fun _ hz ↦ abs_oscStabilityPoly_le_one_of_mem_Icc hcons hz⟩,
   fun _ hz₀ ↦ le_oscPolyStabilityBound_of_forall_Icc hcons hz₀.1 hz₀.2⟩

/-- Every complex eigenvalue $\lambda$ of a $2 \times 2$ real matrix $A$ has $\|\lambda\| = 1$. -/
def HasUnitModulusEigenvalues (A : Matrix (Fin 2) (Fin 2) ℝ) : Prop :=
  ∀ l : ℂ, (A.map Complex.ofReal - l • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 → ‖l‖ = 1
lemma hasUnitModulusEigenvalues_def (A : Matrix (Fin 2) (Fin 2) ℝ) :
    HasUnitModulusEigenvalues A =
      (∀ l : ℂ, (A.map Complex.ofReal - l • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 → ‖l‖ = 1) :=
  rfl

/-- Characterization of `HasUnitModulusEigenvalues` via nonzero complex eigenvectors. -/
theorem hasUnitModulusEigenvalues_iff_eigvec (A : Matrix (Fin 2) (Fin 2) ℝ) :
    HasUnitModulusEigenvalues A ↔
      ∀ (l : ℂ) (v : Fin 2 → ℂ), v ≠ 0 → A.map Complex.ofReal *ᵥ v = l • v → ‖l‖ = 1 := by
  have hsub_mulVec : ∀ (l : ℂ) (v : Fin 2 → ℂ),
      (A.map Complex.ofReal - l • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ v =
        A.map Complex.ofReal *ᵥ v - l • v := fun l v ↦
    vec2_ext (by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply_eq,
        Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1), Pi.sub_apply, Pi.smul_apply,
        smul_eq_mul]; ring)
      (by simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue, Matrix.sub_apply,
        Matrix.smul_apply, Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0),
        Pi.sub_apply, Pi.smul_apply, smul_eq_mul]; ring)
  constructor
  · intro h l v hv hmul; apply h l; by_contra hdet
    let M : Matrix (Fin 2) (Fin 2) ℂ := A.map Complex.ofReal - l • 1
    have hker : M *ᵥ v = 0 := by
      change (A.map Complex.ofReal - l • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ v = 0
      rw [hsub_mulVec, hmul, sub_self]
    have h0 : M 0 0 * v 0 + M 0 1 * v 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hker 0
    have h1 : M 1 0 * v 0 + M 1 1 * v 1 = 0 := by
      simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun hker 1
    have hv0 : v 0 = 0 := (mul_eq_zero.mp (show M.det * v 0 = 0 by
      rw [Matrix.det_fin_two]; linear_combination M 1 1 * h0 - M 0 1 * h1)).resolve_left hdet
    have hv1 : v 1 = 0 := (mul_eq_zero.mp (show M.det * v 1 = 0 by
      rw [Matrix.det_fin_two]; linear_combination -M 1 0 * h0 + M 0 0 * h1)).resolve_left hdet
    exact hv (vec2_ext hv0 hv1)
  · intro h l hdet
    let M : Matrix (Fin 2) (Fin 2) ℂ := A.map Complex.ofReal - l • 1
    have hM_det : M.det = 0 := hdet
    have hex : ∃ v : Fin 2 → ℂ, v ≠ 0 ∧ M *ᵥ v = 0 := by
      by_cases hrow0 : M 0 0 = 0 ∧ M 0 1 = 0
      · by_cases h10 : M 1 0 = 0
        · refine ⟨![1, 0], fun hz ↦ one_ne_zero (congrFun hz 0), vec2_ext ?_ ?_⟩ <;>
            simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrow0.1, h10]
        · refine ⟨![M 1 1, -M 1 0], fun hz ↦ h10 (neg_eq_zero.mp (congrFun hz 1)), vec2_ext ?_ ?_⟩
          · simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, hrow0.1, hrow0.2]
          · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
              Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]; ring
      · refine ⟨![M 0 1, -M 0 0], fun hz ↦ hrow0 ⟨neg_eq_zero.mp (congrFun hz 1), congrFun hz 0⟩,
          vec2_ext ?_ ?_⟩
        · simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]; ring
        · rw [Matrix.det_fin_two] at hM_det
          simp only [Matrix.mulVec, dotProduct, Fin.sum_univ_two, Fin.isValue,
            Matrix.cons_val_zero, Matrix.cons_val_one, Pi.zero_apply]
          linear_combination -hM_det
    rcases hex with ⟨v, hv, hMv⟩
    change (A.map Complex.ofReal - l • (1 : Matrix (Fin 2) (Fin 2) ℂ)) *ᵥ v = 0 at hMv
    rw [hsub_mulVec, sub_eq_zero] at hMv; exact h l v hv hMv

/-- On $\mathrm{SL}_2(\mathbb{R})$, all eigenvalues have modulus $1$ iff
$|\mathrm{tr}(A)/2| \le 1$. -/
theorem hasUnitModulusEigenvalues_iff_abs_half_trace_le_one {A : Matrix (Fin 2) (Fin 2) ℝ}
    (hdet : A.det = 1) : HasUnitModulusEigenvalues A ↔ |(A 0 0 + A 1 1) / 2| ≤ 1 := by
  set p : ℝ := (A 0 0 + A 1 1) / 2
  have hchar : ∀ l : ℂ, (A.map Complex.ofReal - l • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det =
      l ^ 2 - 2 * (p : ℂ) * l + 1 := fun l ↦ by
    rw [Matrix.det_fin_two]
    have hdetC : (A 0 0 : ℂ) * A 1 1 - A 0 1 * A 1 0 = 1 := by
      exact_mod_cast (by simpa [Matrix.det_fin_two] using hdet)
    have hpC : (A 0 0 : ℂ) + A 1 1 = 2 * (p : ℂ) := by
      exact_mod_cast (show A 0 0 + A 1 1 = 2 * p by dsimp [p]; ring)
    simp only [Matrix.sub_apply, Matrix.map_apply, Matrix.smul_apply, smul_eq_mul,
      Matrix.one_apply_eq, Matrix.one_apply_ne (by decide : (0 : Fin 2) ≠ 1),
      Matrix.one_apply_ne (by decide : (1 : Fin 2) ≠ 0), mul_zero, sub_zero, mul_one]
    linear_combination hdetC - l * hpC
  constructor
  · intro h; by_contra hgt; push Not at hgt
    have hp2 : 0 < p ^ 2 - 1 := by
      have : 1 < p ^ 2 := by nlinarith [sq_abs p, abs_nonneg p]
      linarith
    let s : ℝ := if 0 ≤ p then Real.sqrt (p ^ 2 - 1) else -Real.sqrt (p ^ 2 - 1)
    let x : ℝ := p + s
    have hs2 : s ^ 2 = p ^ 2 - 1 := by
      dsimp [s]; split_ifs <;> [exact Real.sq_sqrt hp2.le; rw [neg_sq, Real.sq_sqrt hp2.le]]
    have hx_root : (A.map Complex.ofReal - (x : ℂ) • (1 : Matrix (Fin 2) (Fin 2) ℂ)).det = 0 := by
      rw [hchar]
      exact_mod_cast (show x ^ 2 - 2 * p * x + 1 = 0 by dsimp [x]; linear_combination hs2)
    have hx_norm : |x| = 1 := by simpa [Complex.norm_real] using h (x : ℂ) hx_root
    have hsqrt_pos : 0 < Real.sqrt (p ^ 2 - 1) := Real.sqrt_pos.mpr hp2
    rcases le_or_gt 0 p with hp0 | hp0
    · have hp1 : 1 < p := by rwa [abs_of_nonneg hp0] at hgt
      have hx_gt : 1 < x := by
        dsimp [x, s]; rw [ite_eq_left_iff.mpr fun hnp ↦ absurd hp0 hnp]; linarith
      linarith [le_abs_self x]
    · have hp1 : p < -1 := by rw [abs_of_neg hp0] at hgt; linarith
      have hx_lt : x < -1 := by
        dsimp [x, s]; rw [ite_eq_right_iff.mpr fun hnn ↦ absurd hnn (not_le.mpr hp0)]; linarith
      linarith [neg_le_abs x]
  · intro hp_le l hdet_l
    rw [hchar, show (2 : ℂ) * (p : ℂ) * l = ((2 * p : ℝ) : ℂ) * l by push_cast; ring] at hdet_l
    have hre : l.re ^ 2 - l.im ^ 2 - 2 * p * l.re + 1 = 0 := by
      have h := congrArg Complex.re hdet_l
      simp only [pow_two, Complex.sub_re, Complex.add_re, Complex.mul_re, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_re, Complex.zero_re] at h; linarith
    have him : 2 * l.im * (l.re - p) = 0 := by
      have h := congrArg Complex.im hdet_l
      simp only [pow_two, Complex.sub_im, Complex.add_im, Complex.mul_im, Complex.ofReal_re,
        Complex.ofReal_im, Complex.one_im, Complex.zero_im] at h; linarith
    have hnormSq : Complex.normSq l = 1 := by
      rw [Complex.normSq_apply]
      rcases mul_eq_zero.mp him with hb2 | hap
      · have hb : l.im = 0 := by linarith
        have hap_sq : (l.re - p) ^ 2 = p ^ 2 - 1 := by rw [hb] at hre; linarith
        have hp2_le : p ^ 2 ≤ 1 := by nlinarith [sq_abs p, abs_nonneg p]
        have ha : l.re = p :=
          sub_eq_zero.mp (sq_eq_zero_iff.mp (by nlinarith [sq_nonneg (l.re - p)]))
        rw [ha, hb] at hre ⊢; linarith
      · have ha : l.re = p := sub_eq_zero.mp hap
        rw [ha] at hre ⊢; linarith
    rw [Complex.norm_def, hnormSq, Real.sqrt_one]

/-- Universal bound $z_* \le z^*$ for every self-adjoint force-gradient integrator. -/
theorem oscStabilityThreshold_le_oscPolyStabilityBound {stages : List ForceGradientStage}
    (hsym : IsSelfAdjointStages stages) :
    oscStabilityThreshold stages ≤ oscPolyStabilityBound stages := by
  cases stages with
  | nil =>
    have hp1 : oscStabilityPoly [] = 1 := by
      rw [oscStabilityPoly_def, List.map_nil, stabilityPoly_def, stabilityMatrixPoly_nil]
      simp only [Matrix.one_apply_eq]; rw [← two_smul ℝ (1 : Polynomial ℝ), smul_smul]; norm_num
    have hK1 : ∀ z : ℝ, oscStabilityMatrix [] z = 1 := fun z ↦ by
      rw [oscStabilityMatrix_def, List.map_nil, stabilityMatrix_def, stabilityMatrixPoly_nil]
      exact mat2_ext (by simp) (by simp) (by simp) (by simp)
    rw [oscStabilityThreshold_def, stabilityThreshold_def, oscPolyStabilityBound_def,
      polyStabilityBound_def]
    refine le_of_eq (congrArg sSup (Set.ext fun z₀ ↦ and_congr_right fun _ ↦ ?_))
    exact ⟨fun _ _ _ ↦ by rw [hp1, Polynomial.eval_one]; norm_num, fun _ z _ ↦ by
      rw [hK1 z]
      exact (isPowerBoundedMatrix_iff_abs_lt_one_or (by simp)).mpr (Or.inr (Or.inl rfl))⟩
  | cons _ _ =>
    exact stabilityThreshold_le_polyStabilityBound
      ((isSelfAdjointStages_iff_triples (by simp)).mp hsym)

/-- Upper-bound property of `oscStabilityThreshold` for consistent schemes. -/
theorem le_oscStabilityThreshold_of_forall_Ioo {stages : List ForceGradientStage}
    (hcons : IsConsistentStages stages) {z₀ : ℝ} (hz₀ : 0 ≤ z₀)
    (h : ∀ z ∈ Set.Ioo (-z₀) z₀, IsStableStabilityMatrix stages z) :
    z₀ ≤ oscStabilityThreshold stages := by
  have hsub : { r : ℝ | 0 ≤ r ∧ ∀ z ∈ Set.Ioo (-r) r, IsStableStabilityMatrix stages z } ⊆
      { r : ℝ | 0 ≤ r ∧ ∀ z ∈ Set.Ico 0 r, |(oscStabilityPoly stages).eval z| ≤ 1 } := by
    intro r ⟨hr0, hr⟩; refine ⟨hr0, fun z ⟨hz_nn, hz_lt⟩ ↦ ?_⟩
    rw [← half_trace_oscStabilityMatrix]
    rcases (isPowerBoundedMatrix_iff_abs_lt_one_or (det_oscStabilityMatrix stages z)).mp
      (hr z ⟨by linarith, hz_lt⟩) with hlt | heq | heq
    · exact le_of_lt hlt
    · rw [heq]; norm_num
    · rw [heq]; norm_num
  rw [oscStabilityThreshold_eq_sSup_Ioo]
  exact le_csSup ((consistent_poly_props hcons).2.1.mono hsub) ⟨hz₀, h⟩

/-- Attainment of $z_*$ as the greatest $z_0 \ge 0$ with $\mathbf{K}(z)$ stable on $(-z_0, z_0)$. -/
theorem isGreatest_oscStabilityThreshold {stages : List ForceGradientStage}
    (hcons : IsConsistentStages stages) :
    IsGreatest { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Ioo (-z₀) z₀, IsStableStabilityMatrix stages z }
      (oscStabilityThreshold stages) :=
  ⟨⟨oscStabilityThreshold_nonneg stages, fun _ hz ↦ isStableStabilityMatrix_of_mem_Ioo hz⟩,
   fun _ hz₀ ↦ le_oscStabilityThreshold_of_forall_Ioo hcons hz₀.1 hz₀.2⟩

/-- Every $z \in [-z^*, z^*]$ yields eigenvalues of modulus $1$ for consistent self-adjoint
schemes. -/
theorem hasUnitModulusEigenvalues_oscStabilityMatrix_of_mem_Icc
    {stages : List ForceGradientStage} (hcons : IsConsistentStages stages)
    (hsym : IsSelfAdjointStages stages) {z : ℝ}
    (hz : z ∈ Set.Icc (-oscPolyStabilityBound stages) (oscPolyStabilityBound stages)) :
    HasUnitModulusEigenvalues (oscStabilityMatrix stages z) := by
  rw [hasUnitModulusEigenvalues_iff_abs_half_trace_le_one (det_oscStabilityMatrix stages z),
    half_trace_oscStabilityMatrix]
  rcases le_or_gt 0 z with hz0 | hz0
  · exact abs_oscStabilityPoly_le_one_of_mem_Icc hcons ⟨hz0, hz.2⟩
  · rw [← oscStabilityPoly_eval_neg hsym]
    exact abs_oscStabilityPoly_le_one_of_mem_Icc hcons ⟨by linarith, by linarith [hz.1]⟩

/-- $[-z^*, z^*]$ is the largest closed interval containing $0$ on which $\mathbf{K}(z)$ has
eigenvalues of modulus $1$. -/
theorem Icc_subset_neg_oscPolyStabilityBound_of_hasUnitModulusEigenvalues
    {stages : List ForceGradientStage} (hcons : IsConsistentStages stages)
    (hsym : IsSelfAdjointStages stages) {a b : ℝ} (ha : a ≤ 0) (hb : 0 ≤ b)
    (h : ∀ z ∈ Set.Icc a b, HasUnitModulusEigenvalues (oscStabilityMatrix stages z)) :
    Set.Icc a b ⊆ Set.Icc (-oscPolyStabilityBound stages) (oscPolyStabilityBound stages) := by
  have hle_b : b ≤ oscPolyStabilityBound stages :=
    le_oscPolyStabilityBound_of_forall_Icc hcons hb fun z hz ↦ by
      have hz_u := h z ⟨le_trans ha hz.1, hz.2⟩
      rwa [hasUnitModulusEigenvalues_iff_abs_half_trace_le_one (det_oscStabilityMatrix stages z),
        half_trace_oscStabilityMatrix] at hz_u
  have hle_neg_a : -a ≤ oscPolyStabilityBound stages :=
    le_oscPolyStabilityBound_of_forall_Icc hcons (by linarith) fun z hz ↦ by
      have hz_u := h (-z) ⟨by linarith [hz.2], by linarith [hz.1]⟩
      rwa [hasUnitModulusEigenvalues_iff_abs_half_trace_le_one
          (det_oscStabilityMatrix stages (-z)),
        half_trace_oscStabilityMatrix, oscStabilityPoly_eval_neg hsym] at hz_u
  exact fun _ hz ↦ ⟨by linarith [hz.1], by linarith [hz.2]⟩

/-- Any preconnected set $I \subseteq \mathbb{R}$ containing $0$ on which $\mathbf{K}(z)$ has
eigenvalues of modulus $1$ is contained in $[-z^*, z^*]$. -/
theorem preconnected_subset_neg_oscPolyStabilityBound_of_hasUnitModulusEigenvalues
    {stages : List ForceGradientStage} (hcons : IsConsistentStages stages)
    (hsym : IsSelfAdjointStages stages) {I : Set ℝ} (h0 : (0 : ℝ) ∈ I)
    (hconn : IsPreconnected I)
    (h : ∀ z ∈ I, HasUnitModulusEigenvalues (oscStabilityMatrix stages z)) :
    I ⊆ Set.Icc (-oscPolyStabilityBound stages) (oscPolyStabilityBound stages) := by
  intro z hz; rcases le_or_gt 0 z with hz0 | hz0
  · exact Icc_subset_neg_oscPolyStabilityBound_of_hasUnitModulusEigenvalues hcons hsym
      (le_refl 0) hz0 (fun w hw ↦ h w (hconn.Icc_subset h0 hz hw)) ⟨hz0, le_refl z⟩
  · exact Icc_subset_neg_oscPolyStabilityBound_of_hasUnitModulusEigenvalues hcons hsym
      (le_of_lt hz0) (le_refl 0) (fun w hw ↦ h w (hconn.Icc_subset hz h0 hw))
      ⟨le_refl z, le_of_lt hz0⟩

end PolyBoundAndUnitModulus

/-! ### 4. Root-Multiplicity Characterization of $z^*$ and $z_*$ -/

section RootMultiplicityCharacterization

private lemma even_rootMultiplicity_of_nonpos_nhds {f : Polynomial ℝ} (hf : f ≠ 0) {z : ℝ}
    (hnonpos : ∀ᶠ w in 𝓝 z, f.eval w ≤ 0) : Even (f.rootMultiplicity z) := by
  by_contra hodd_not
  have hodd : Odd (f.rootMultiplicity z) := Nat.not_even_iff_odd.mp hodd_not
  set m : ℕ := f.rootMultiplicity z
  set g : Polynomial ℝ := f /ₘ (Polynomial.X - Polynomial.C z) ^ m
  have hfac : ∀ w : ℝ, f.eval w = (w - z) ^ m * g.eval w := fun w ↦ by
    have h := congrArg (Polynomial.eval w) (f.pow_mul_divByMonic_rootMultiplicity_eq z)
    simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
      Polynomial.eval_C] using h.symm
  have hg_ne : g.eval z ≠ 0 := Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero z hf
  rcases lt_trichotomy (g.eval z) 0 with hg_neg | hg_eq | hg_pos
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
      (hnonpos.and ((g.continuous.tendsto z).eventually (Iio_mem_nhds hg_neg)))
    obtain ⟨hf_le, hg_lt⟩ := hδ (show z - δ / 2 ∈ Metric.ball z δ by
      rw [Metric.mem_ball, Real.dist_eq, sub_sub_cancel_left, abs_neg,
        abs_of_pos (half_pos hδ_pos)]; linarith)
    have hval := hfac (z - δ / 2); rw [sub_sub_cancel_left, hodd.neg_pow] at hval
    linarith [mul_pos_of_neg_of_neg (neg_lt_zero.mpr (pow_pos (half_pos hδ_pos) m)) hg_lt]
  · exact hg_ne hg_eq
  · obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
      (hnonpos.and ((g.continuous.tendsto z).eventually (Ioi_mem_nhds hg_pos)))
    obtain ⟨hf_le, hg_gt⟩ := hδ (show z + δ / 2 ∈ Metric.ball z δ by
      rw [Metric.mem_ball, Real.dist_eq, add_sub_cancel_left, abs_of_pos (half_pos hδ_pos)]
      linarith)
    have hval := hfac (z + δ / 2); rw [add_sub_cancel_left] at hval
    linarith [mul_pos (pow_pos (half_pos hδ_pos) m) hg_gt]

/-- Root-multiplicity characterization of $z^*$ as the smallest positive odd-multiplicity zero of
$\mathfrak{p}(z)^2 - 1$. -/
theorem oscPolyStabilityBound_isSmallestPosOddRoot {stages : List ForceGradientStage}
    (hcons : IsConsistentStages stages) :
    let f := oscStabilityPoly stages ^ 2 - 1
    let zStar := oscPolyStabilityBound stages
    f ≠ 0 ∧ f.rootMultiplicity 0 = 2 ∧ f.IsRoot zStar ∧ Odd (f.rootMultiplicity zStar) ∧
      (∀ z ∈ Set.Ioo 0 zStar, f.IsRoot z → Even (f.rootMultiplicity z)) ∧
      (∀ z : ℝ, 0 < z → f.IsRoot z → Odd (f.rootMultiplicity z) → zStar ≤ z) := by
  intro f zStar
  obtain ⟨hpos, _, hf_ne, hIcc⟩ := consistent_poly_props hcons
  obtain ⟨hp0, hp1, hp2, _, _⟩ := oscStabilityPoly_consistent_low_coeffs hcons
  obtain ⟨hsq0, hsq1, hsq2⟩ := poly_sq_low_coeffs (oscStabilityPoly stages)
  have hf_root0 : f.rootMultiplicity 0 = 2 := by
    have hdvd : Polynomial.X ^ 2 ∣ f := by
      rw [Polynomial.X_pow_dvd_iff]; intro d hd
      simp only [f, Polynomial.coeff_sub, Polynomial.coeff_one]
      interval_cases d <;> [rw [hsq0, hp0]; rw [hsq1, hp0, hp1]] <;> norm_num
    rcases hdvd with ⟨g, hg⟩
    have hg0 : g.eval 0 = -1 := by
      rw [← Polynomial.coeff_zero_eq_eval_zero]
      have hfc2 := congrArg (fun q : Polynomial ℝ ↦ q.coeff 2) hg
      rw [Polynomial.coeff_X_pow_mul'] at hfc2
      simp only [f, Polynomial.coeff_sub, hsq2, hp0, hp1, hp2, Polynomial.coeff_one] at hfc2
      norm_num at hfc2; exact hfc2.symm
    rw [hg, mul_comm, ← show (Polynomial.X - Polynomial.C (0 : ℝ)) ^ 2 = Polynomial.X ^ 2 by simp,
      Polynomial.rootMultiplicity_mul_X_sub_C_pow (fun h ↦ by simp [h] at hg0),
      Polynomial.rootMultiplicity_eq_zero (by rw [Polynomial.IsRoot.def, hg0]; norm_num), zero_add]
  have hf_nonpos : ∀ z ∈ Set.Icc 0 zStar, f.eval z ≤ 0 := fun z hz ↦ by
    have := hIcc z hz; simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one]
    nlinarith [sq_abs ((oscStabilityPoly stages).eval z),
      abs_nonneg ((oscStabilityPoly stages).eval z)]
  have hroot_zStar : f.IsRoot zStar := by
    rw [Polynomial.IsRoot.def, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one]
    by_contra hne
    have hlt1 : |(oscStabilityPoly stages).eval zStar| < 1 :=
      lt_of_le_of_ne (hIcc zStar ⟨le_of_lt hpos, le_refl zStar⟩) fun heq ↦ hne (by
        rw [← sq_abs, heq, one_pow, sub_self])
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
      (((oscStabilityPoly stages).continuous.norm.tendsto zStar).eventually (Iio_mem_nhds hlt1))
    have hcsup : zStar + δ / 2 ≤ zStar :=
      le_oscPolyStabilityBound_of_forall_Icc hcons (by linarith) fun z ⟨hz0, hz_le⟩ ↦ by
        rcases le_or_gt z zStar with hle | hz_gt
        · exact hIcc z ⟨hz0, hle⟩
        · exact le_of_lt (hδ (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith))
    linarith
  have hodd_zStar : Odd (f.rootMultiplicity zStar) := by
    rw [← Nat.not_even_iff_odd]; intro heven
    set m : ℕ := f.rootMultiplicity zStar
    set g : Polynomial ℝ := f /ₘ (Polynomial.X - Polynomial.C zStar) ^ m
    have hfac : ∀ w : ℝ, f.eval w = (w - zStar) ^ m * g.eval w := fun w ↦ by
      have h := congrArg (Polynomial.eval w) (f.pow_mul_divByMonic_rootMultiplicity_eq zStar)
      simpa [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub, Polynomial.eval_X,
        Polynomial.eval_C] using h.symm
    have hg_ne : g.eval zStar ≠ 0 :=
      Polynomial.eval_divByMonic_pow_rootMultiplicity_ne_zero zStar hf_ne
    have hg_lt_ev : g.eval zStar < 0 := by
      rcases lt_or_gt_of_ne hg_ne with hg_neg | hg_pos
      · exact hg_neg
      · exfalso
        obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
          ((g.continuous.tendsto zStar).eventually (Ioi_mem_nhds hg_pos))
        let δ' := min δ zStar; let w : ℝ := zStar - δ' / 2
        have hw_g : 0 < g.eval w := hδ (by
          rw [Metric.mem_ball, Real.dist_eq, abs_lt]
          dsimp [w]; constructor <;> linarith [min_le_left δ zStar, lt_min hδ_pos hpos])
        have hfw := hfac w
        rw [show w - zStar = -(δ' / 2) by dsimp [w]; ring, heven.neg_pow] at hfw
        linarith [hf_nonpos w ⟨by dsimp [w]; linarith [min_le_right δ zStar],
          by dsimp [w]; linarith [lt_min hδ_pos hpos]⟩,
          mul_pos (pow_pos (half_pos (lt_min hδ_pos hpos)) m) hw_g]
    obtain ⟨δ, hδ_pos, hδ⟩ := Metric.mem_nhds_iff.mp
      ((g.continuous.tendsto zStar).eventually (Iio_mem_nhds hg_lt_ev))
    have hcsup : zStar + δ / 2 ≤ zStar :=
      le_oscPolyStabilityBound_of_forall_Icc hcons (by linarith) fun z ⟨hz0, hz_le⟩ ↦ by
        rcases le_or_gt z zStar with hle | hz_gt
        · exact hIcc z ⟨hz0, hle⟩
        · have hgz : g.eval z < 0 := hδ (by
            rw [Metric.mem_ball, Real.dist_eq, abs_lt]; constructor <;> linarith)
          have hfz_nonpos : f.eval z ≤ 0 :=
            (hfac z) ▸ mul_nonpos_of_nonneg_of_nonpos (pow_nonneg (by linarith) m) hgz.le
          simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one] at hfz_nonpos
          exact abs_le.mpr ⟨by nlinarith, by nlinarith⟩
    linarith
  have heven_Ioo : ∀ z ∈ Set.Ioo 0 zStar, f.IsRoot z → Even (f.rootMultiplicity z) :=
    fun z hz _ ↦ even_rootMultiplicity_of_nonpos_nhds hf_ne (by
      filter_upwards [Ioo_mem_nhds hz.1 hz.2] with w hw
      exact hf_nonpos w ⟨le_of_lt hw.1, le_of_lt hw.2⟩)
  refine ⟨hf_ne, hf_root0, hroot_zStar, hodd_zStar, heven_Ioo, fun z hz_pos hroot_z hodd_z ↦ ?_⟩
  by_contra hlt; push Not at hlt
  exact (Nat.not_even_iff_odd.mpr hodd_z) (heven_Ioo z ⟨hz_pos, hlt⟩ hroot_z)

/-- Interior even-multiplicity roots of $\mathfrak{p}(z)^2 - 1$ in $(0, z^*)$ violating
$K_{0,1}(z) = K_{1,0}(z) = 0$. -/
noncomputable def oscViolatingEvenRoots (stages : List ForceGradientStage) : Set ℝ :=
  violatingEvenRoots (stages.map ForceGradientStage.toTriple)
lemma oscViolatingEvenRoots_def (stages : List ForceGradientStage) :
    oscViolatingEvenRoots stages = violatingEvenRoots (stages.map ForceGradientStage.toTriple) :=
  rfl
private lemma mem_oscViolatingEvenRoots_iff {stages : List ForceGradientStage} {z : ℝ} :
    z ∈ oscViolatingEvenRoots stages ↔ z ∈ Set.Ioo 0 (oscPolyStabilityBound stages) ∧
      ((oscStabilityPoly stages) ^ 2 - 1).IsRoot z ∧
      Even (((oscStabilityPoly stages) ^ 2 - 1).rootMultiplicity z) ∧
      (oscStabilityMatrix stages z 0 1 ≠ 0 ∨ oscStabilityMatrix stages z 1 0 ≠ 0) :=
  mem_violatingEvenRoots_iff

/-- If $K_{1,0}(z) = K_{0,1}(z) = 0$ at all interior even-multiplicity zeros, then $z_* = z^*$. -/
theorem oscStabilityThreshold_eq_oscPolyStabilityBound_of_forall_even_root_zero
    {stages : List ForceGradientStage} (hcons : IsConsistentStages stages)
    (hsym : IsSelfAdjointStages stages)
    (hzero : ∀ z ∈ Set.Ioo 0 (oscPolyStabilityBound stages),
      ((oscStabilityPoly stages) ^ 2 - 1).IsRoot z →
      Even (((oscStabilityPoly stages) ^ 2 - 1).rootMultiplicity z) →
      oscStabilityMatrix stages z 1 0 = 0 ∧ oscStabilityMatrix stages z 0 1 = 0) :
    oscStabilityThreshold stages = oscPolyStabilityBound stages :=
  stabilityThreshold_eq_polyStabilityBound_of_forall_even_root_zero
    (isConsistentStages_iff_triples.mp hcons)
    ((isSelfAdjointStages_iff_triples (stages_length_pos_of_consistent hcons)).mp hsym)
    fun z hz hroot heven ↦ (hzero z hz hroot heven).symm

/-- If `oscViolatingEvenRoots` is nonempty, $z_*$ equals its minimum element. -/
theorem oscStabilityThreshold_eq_min_violating_even_root
    {stages : List ForceGradientStage} (hcons : IsConsistentStages stages)
    (hsym : IsSelfAdjointStages stages) (hne : (oscViolatingEvenRoots stages).Nonempty) :
    ∃ z₁ ∈ oscViolatingEvenRoots stages, (∀ z ∈ oscViolatingEvenRoots stages, z₁ ≤ z) ∧
      oscStabilityThreshold stages = z₁ :=
  stabilityThreshold_eq_min_violating_even_root (isConsistentStages_iff_triples.mp hcons)
    ((isSelfAdjointStages_iff_triples (stages_length_pos_of_consistent hcons)).mp hsym) hne

/-- Strictly increasing enumeration $0 = z_0 < z_1 < \dots < z_m$ of even-multiplicity zeros of
$\mathfrak{p}(z)^2 - 1$ in $[0, z^*]$. -/
theorem exists_enum_even_roots_oscStabilityPoly {stages : List ForceGradientStage}
    (hcons : IsConsistentStages stages) :
    let f := oscStabilityPoly stages ^ 2 - 1
    let E := { z : ℝ | z ∈ Set.Icc 0 (oscPolyStabilityBound stages) ∧
      f.IsRoot z ∧ Even (f.rootMultiplicity z) }
    ∃ (m : ℕ) (z : Fin (m + 1) → ℝ), StrictMono z ∧ z 0 = 0 ∧ Set.range z = E := by
  intro f E
  obtain ⟨hf_ne, hf_root0, _, _, _, _⟩ := oscPolyStabilityBound_isSmallestPosOddRoot hcons
  have hE_fin : E.Finite := (Finset.finite_toSet f.roots.toFinset).subset fun x hx ↦ by
    simp only [Finset.mem_coe, Multiset.mem_toFinset]; exact (Polynomial.mem_roots hf_ne).mpr hx.2.1
  let S : Finset ℝ := hE_fin.toFinset
  have h0_mem : (0 : ℝ) ∈ S := hE_fin.mem_toFinset.mpr
    ⟨⟨le_refl 0, le_of_lt (oscPolyStabilityBound_pos_of_consistent hcons)⟩,
     (Polynomial.rootMultiplicity_pos hf_ne).mp (by rw [hf_root0]; norm_num),
     by rw [hf_root0]; exact ⟨1, rfl⟩⟩
  let m : ℕ := S.card - 1
  have hm : S.card = m + 1 := (Nat.succ_pred_eq_of_pos (Finset.card_pos.mpr ⟨0, h0_mem⟩)).symm
  let emb := S.orderEmbOfFin hm
  refine ⟨m, emb, emb.strictMono, ?_, (Finset.range_orderEmbOfFin S hm).trans hE_fin.coe_toFinset⟩
  have hmem0 : emb 0 ∈ E := hE_fin.mem_toFinset.mp (Finset.orderEmbOfFin_mem S hm 0)
  obtain ⟨i0, hi0⟩ : (0 : ℝ) ∈ Set.range emb := by rwa [Finset.range_orderEmbOfFin]
  exact le_antisymm (hi0 ▸ emb.strictMono.monotone (Fin.zero_le i0)) hmem0.1.1

/-- Enumerated root-multiplicity determination of $z_*$ over $0 = z_0 < z_1 < \dots < z_m$. -/
theorem oscStabilityThreshold_eq_of_even_roots_enum {stages : List ForceGradientStage}
    (hcons : IsConsistentStages stages) (hsym : IsSelfAdjointStages stages)
    {m : ℕ} {z : Fin (m + 1) → ℝ} (hmono : StrictMono z) (hz0 : z 0 = 0)
    (hrange : Set.range z = { x : ℝ | x ∈ Set.Icc 0 (oscPolyStabilityBound stages) ∧
      ((oscStabilityPoly stages) ^ 2 - 1).IsRoot x ∧
      Even (((oscStabilityPoly stages) ^ 2 - 1).rootMultiplicity x) }) :
    ((∀ l : Fin (m + 1), 0 < l.1 →
        oscStabilityMatrix stages (z l) 1 0 = 0 ∧ oscStabilityMatrix stages (z l) 0 1 = 0) →
      oscStabilityThreshold stages = oscPolyStabilityBound stages) ∧
    (∀ l₀ : Fin (m + 1), 0 < l₀.1 →
      ¬ (oscStabilityMatrix stages (z l₀) 1 0 = 0 ∧ oscStabilityMatrix stages (z l₀) 0 1 = 0) →
      (∀ l : Fin (m + 1), 0 < l.1 → l < l₀ →
        oscStabilityMatrix stages (z l) 1 0 = 0 ∧ oscStabilityMatrix stages (z l) 0 1 = 0) →
      oscStabilityThreshold stages = z l₀) := by
  obtain ⟨_, _, _, hodd_zStar, _, _⟩ := oscPolyStabilityBound_isSmallestPosOddRoot hcons
  have hmem_Ioo : ∀ l : Fin (m + 1), 0 < l.1 → z l ∈ Set.Ioo 0 (oscPolyStabilityBound stages) := by
    intro l hl; have hl_mem : z l ∈ Set.range z := Set.mem_range_self l; rw [hrange] at hl_mem
    exact ⟨hz0 ▸ hmono (Fin.mk_lt_mk.mpr hl), lt_of_le_of_ne hl_mem.1.2 fun heq ↦
      (Nat.not_even_iff_odd.mpr hodd_zStar) (heq ▸ hl_mem.2.2)⟩
  constructor
  · intro hall
    refine oscStabilityThreshold_eq_oscPolyStabilityBound_of_forall_even_root_zero hcons hsym
      fun x hx hroot heven ↦ ?_
    obtain ⟨l, rfl⟩ : x ∈ Set.range z := by
      rw [hrange]; exact ⟨⟨le_of_lt hx.1, le_of_lt hx.2⟩, hroot, heven⟩
    exact hall l (Nat.pos_of_ne_zero fun hl0 ↦ by
      have hl_eq : l = 0 := Fin.ext hl0; linarith [hx.1, hl_eq ▸ hz0])
  · intro l₀ hl₀ hviol hmin
    have hz_viol : z l₀ ∈ oscViolatingEvenRoots stages := by
      have hl_mem : z l₀ ∈ Set.range z := Set.mem_range_self l₀
      rw [hrange] at hl_mem; rw [mem_oscViolatingEvenRoots_iff]
      refine ⟨hmem_Ioo l₀ hl₀, hl_mem.2.1, hl_mem.2.2, ?_⟩
      by_cases h01 : oscStabilityMatrix stages (z l₀) 0 1 = 0
      · exact Or.inr fun h10 ↦ hviol ⟨h10, h01⟩
      · exact Or.inl h01
    obtain ⟨z₁, hz₁_mem, hz₁_min, hthresh⟩ :=
      oscStabilityThreshold_eq_min_violating_even_root hcons hsym ⟨z l₀, hz_viol⟩
    rw [mem_oscViolatingEvenRoots_iff] at hz₁_mem
    obtain ⟨l₁, hl₁_eq⟩ : z₁ ∈ Set.range z := by
      rw [hrange]; exact ⟨⟨le_of_lt hz₁_mem.1.1, le_of_lt hz₁_mem.1.2⟩, hz₁_mem.2.1, hz₁_mem.2.2.1⟩
    have hl₁_pos : 0 < l₁.1 := Nat.pos_of_ne_zero fun hl0 ↦ by
      have hl_eq : l₁ = 0 := Fin.ext hl0; linarith [hz₁_mem.1.1, hl_eq ▸ hz0, hl₁_eq]
    have hle1 : z l₁ ≤ z l₀ := hl₁_eq.symm ▸ hz₁_min (z l₀) hz_viol
    have hl₁_le : l₁ ≤ l₀ := by by_contra hgt; push Not at hgt; linarith [hmono hgt]
    rcases lt_or_eq_of_le hl₁_le with hl₁_lt | rfl
    · exfalso; obtain ⟨h10, h01⟩ := hmin l₁ hl₁_pos hl₁_lt
      rw [hl₁_eq] at h10 h01; exact hz₁_mem.2.2.2.elim (fun h ↦ h h01) (fun h ↦ h h10)
    · exact hthresh.trans hl₁_eq.symm

end RootMultiplicityCharacterization

/-! ### 5. Optimal Stability Threshold of `BACAB` and `BADAB` -/

section BacabOptimalThreshold

/-- Factorization $\mathfrak{p}(z) + 1 = -\frac{(z^2 - 12)^3}{864}$ for `BACAB`/`BADAB`. -/
theorem oscStabilityPoly_bacabStages_add_one (z : ℝ) :
    (oscStabilityPoly bacabStages).eval z + 1 = -((z ^ 2 - 12) ^ 3 / 864) := by
  rw [oscStabilityPoly_bacabStages]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul]; ring

/-- Factorization $\mathfrak{p}(z) - 1 = -\frac{z^2 ((z^2 - 18)^2 + 108)}{864}$ for
`BACAB`/`BADAB`. -/
theorem oscStabilityPoly_bacabStages_sub_one (z : ℝ) :
    (oscStabilityPoly bacabStages).eval z - 1 = -(z ^ 2 * ((z ^ 2 - 18) ^ 2 + 108) / 864) := by
  rw [oscStabilityPoly_bacabStages]
  simp only [Polynomial.eval_sub, Polynomial.eval_add, Polynomial.eval_one,
    Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.eval_X, smul_eq_mul]; ring

/-- Exact bound $|\mathfrak{p}(z)| \le 1 \iff |z| \le 2\sqrt{3}$ for `BACAB`/`BADAB`. -/
theorem abs_oscStabilityPoly_bacabStages_le_one_iff (z : ℝ) :
    |(oscStabilityPoly bacabStages).eval z| ≤ 1 ↔ |z| ≤ 2 * Real.sqrt 3 := by
  have h12 : (2 * Real.sqrt 3) ^ 2 = 12 := by rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hsq_le : |z| ≤ 2 * Real.sqrt 3 ↔ z ^ 2 ≤ 12 := by
    rw [← sq_abs z, ← h12]
    exact ⟨fun h ↦ by nlinarith [abs_nonneg z],
      fun h ↦ by nlinarith [Real.sqrt_nonneg 3, abs_nonneg z]⟩
  rw [hsq_le, abs_le]
  have hadd := oscStabilityPoly_bacabStages_add_one z
  have hsub := oscStabilityPoly_bacabStages_sub_one z
  have hnonneg : 0 ≤ z ^ 2 * ((z ^ 2 - 18) ^ 2 + 108) / 864 := by positivity
  refine ⟨fun ⟨hlo, _⟩ ↦ ?_, fun hz2 ↦ ?_⟩
  · by_contra hgt; push Not at hgt; linarith [pow_pos (show 0 < z ^ 2 - 12 by linarith) 3]
  · have hpow : (z ^ 2 - 12) ^ 3 ≤ 0 := Odd.pow_nonpos (by decide : Odd 3) (by linarith)
    constructor <;> linarith

/-- Polynomial stability bound $z^* = 2\sqrt{3}$ for `BACAB` and `BADAB`. -/
theorem oscPolyStabilityBound_bacabStages :
    oscPolyStabilityBound bacabStages = 2 * Real.sqrt 3 := by
  rw [oscPolyStabilityBound_eq_sSup_Icc bacabStages_consistent]
  set R : ℝ := 2 * Real.sqrt 3
  have hR_nonneg : 0 ≤ R := by positivity
  have hmem : R ∈ { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Icc 0 z₀,
      |(oscStabilityPoly bacabStages).eval z| ≤ 1 } :=
    ⟨hR_nonneg, fun z hz ↦ by
      rw [abs_oscStabilityPoly_bacabStages_le_one_iff, abs_of_nonneg hz.1]; exact hz.2⟩
  have hub : ∀ z₀ ∈ { z₀ : ℝ | 0 ≤ z₀ ∧ ∀ z ∈ Set.Icc 0 z₀,
      |(oscStabilityPoly bacabStages).eval z| ≤ 1 }, z₀ ≤ R := fun z₀ hz₀ ↦ by
    have hle := hz₀.2 z₀ ⟨hz₀.1, le_refl z₀⟩
    rwa [abs_oscStabilityPoly_bacabStages_le_one_iff, abs_of_nonneg hz₀.1] at hle
  exact le_antisymm (csSup_le ⟨0, le_refl 0, fun z hz ↦ by
    rw [le_antisymm hz.2 hz.1, abs_oscStabilityPoly_bacabStages_le_one_iff, abs_zero]
    exact hR_nonneg⟩ hub) (le_csSup ⟨R, hub⟩ hmem)

/-- On $\mathbb{R}$, $\mathfrak{p}(z)^2 - 1$ for `BACAB`/`BADAB` has no real zero of even
multiplicity except $z_0 = 0$. -/
theorem bacabStages_even_real_roots_eq_singleton_zero :
    { z : ℝ | ((oscStabilityPoly bacabStages) ^ 2 - 1).IsRoot z ∧
      Even (((oscStabilityPoly bacabStages) ^ 2 - 1).rootMultiplicity z) } = {0} := by
  set f : Polynomial ℝ := oscStabilityPoly bacabStages ^ 2 - 1
  set r : ℝ := 2 * Real.sqrt 3
  have hr2 : r ^ 2 = 12 := by dsimp [r]; rw [mul_pow, Real.sq_sqrt (by norm_num)]; norm_num
  have hr_pos : 0 < r := by dsimp [r]; positivity
  have hf_pos_fac : f =
      (Polynomial.C ((1 / 864 ^ 2 : ℝ)) * Polynomial.X ^ 2 *
        ((Polynomial.X ^ 2 - Polynomial.C 18) ^ 2 + Polynomial.C 108) *
        (Polynomial.X + Polynomial.C r) ^ 3) * (Polynomial.X - Polynomial.C r) ^ 3 := by
    refine Polynomial.funext fun x ↦ ?_
    have h1 : f.eval x = ((oscStabilityPoly bacabStages).eval x - 1) *
        ((oscStabilityPoly bacabStages).eval x + 1) := by
      simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one]; ring
    have hxr : (x + r) ^ 3 * (x - r) ^ 3 = (x ^ 2 - 12) ^ 3 := by
      rw [← mul_pow, show (x + r) * (x - r) = x ^ 2 - 12 by linear_combination -hr2]
    rw [h1, oscStabilityPoly_bacabStages_sub_one, oscStabilityPoly_bacabStages_add_one]
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X]
    linear_combination -(x ^ 2 * ((x ^ 2 - 18) ^ 2 + 108) / 864 ^ 2) * hxr
  have hf_neg_fac : f =
      (Polynomial.C ((1 / 864 ^ 2 : ℝ)) * Polynomial.X ^ 2 *
        ((Polynomial.X ^ 2 - Polynomial.C 18) ^ 2 + Polynomial.C 108) *
        (Polynomial.X - Polynomial.C r) ^ 3) * (Polynomial.X - Polynomial.C (-r)) ^ 3 := by
    rw [map_neg, sub_neg_eq_add]; linear_combination hf_pos_fac
  have hmult3 : ∀ {c : ℝ} {g : Polynomial ℝ}, f = g * (Polynomial.X - Polynomial.C c) ^ 3 →
      g.eval c ≠ 0 → f.rootMultiplicity c = 3 := fun hfac hgc ↦ by
    rw [hfac, Polynomial.rootMultiplicity_mul_X_sub_C_pow (fun h0 ↦ hgc (by simp [h0])),
      Polynomial.rootMultiplicity_eq_zero hgc, zero_add]
  have hmult_pos : f.rootMultiplicity r = 3 := hmult3 hf_pos_fac (by
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, hr2]; positivity)
  have hmult_neg : f.rootMultiplicity (-r) = 3 := hmult3 hf_neg_fac (by
    simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub, Polynomial.eval_pow,
      Polynomial.eval_C, Polynomial.eval_X, neg_sq, hr2]
    exact ne_of_lt (mul_neg_of_pos_of_neg
      (show 0 < (1 / 864 ^ 2 : ℝ) * 12 * ((12 - 18) ^ 2 + 108) by norm_num)
      (Odd.pow_neg (by decide : Odd 3) (by linarith))))
  ext z; change (f.IsRoot z ∧ Even (f.rootMultiplicity z)) ↔ z = 0
  refine ⟨fun ⟨hroot, heven⟩ ↦ ?_, fun h0 ↦ ?_⟩
  · rw [Polynomial.IsRoot.def] at hroot
    have hprod : ((oscStabilityPoly bacabStages).eval z - 1) *
        ((oscStabilityPoly bacabStages).eval z + 1) = 0 := by
      simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one] at hroot
      linarith
    rw [oscStabilityPoly_bacabStages_sub_one, oscStabilityPoly_bacabStages_add_one] at hprod
    rcases mul_eq_zero.mp hprod with h1 | h2
    · rcases mul_eq_zero.mp (show z ^ 2 * ((z ^ 2 - 18) ^ 2 + 108) = 0 by linarith) with hz2 | hp
      · exact sq_eq_zero_iff.mp hz2
      · linarith [show 0 < (z ^ 2 - 18) ^ 2 + 108 by positivity]
    · exfalso
      have hpow0 : (z ^ 2 - 12) ^ 3 = 0 := by linarith
      have hsub0 : z ^ 2 - 12 = 0 := by by_contra hne; exact pow_ne_zero 3 hne hpow0
      have hz2 : z ^ 2 = r ^ 2 := by rw [hr2]; linarith
      rcases sq_eq_sq_iff_eq_or_eq_neg.mp hz2 with rfl | rfl <;>
        [rw [hmult_pos] at heven; rw [hmult_neg] at heven] <;> exact (by decide : ¬ Even 3) heven
  · subst h0
    obtain ⟨_, hf0, _, _, _, _⟩ := oscPolyStabilityBound_isSmallestPosOddRoot bacabStages_consistent
    refine ⟨?_, by rw [hf0]; exact ⟨1, rfl⟩⟩
    rw [Polynomial.IsRoot.def]
    simp only [f, Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_one,
      oscStabilityPoly_bacabStages, Polynomial.eval_add, Polynomial.eval_smul,
      Polynomial.eval_X, smul_eq_mul]; norm_num

/-- In $[0, z^*]$, the only real zero of $\mathfrak{p}(z)^2 - 1$ for `BACAB`/`BADAB` with even
multiplicity is $z_0 = 0$. -/
theorem bacabStages_even_roots_Icc_eq_singleton_zero :
    { z : ℝ | z ∈ Set.Icc 0 (oscPolyStabilityBound bacabStages) ∧
      ((oscStabilityPoly bacabStages) ^ 2 - 1).IsRoot z ∧
      Even (((oscStabilityPoly bacabStages) ^ 2 - 1).rootMultiplicity z) } = {0} := by
  ext z
  have hmem0 : (0 : ℝ) ∈ Set.Icc 0 (oscPolyStabilityBound bacabStages) :=
    ⟨le_refl 0, le_of_lt (oscPolyStabilityBound_pos_of_consistent bacabStages_consistent)⟩
  have hiff := Set.ext_iff.mp bacabStages_even_real_roots_eq_singleton_zero z
  change (z ∈ Set.Icc 0 (oscPolyStabilityBound bacabStages) ∧
      ((oscStabilityPoly bacabStages ^ 2 - 1).IsRoot z ∧
        Even ((oscStabilityPoly bacabStages ^ 2 - 1).rootMultiplicity z))) ↔ z = 0
  change ((oscStabilityPoly bacabStages ^ 2 - 1).IsRoot z ∧
      Even ((oscStabilityPoly bacabStages ^ 2 - 1).rootMultiplicity z)) ↔ z = 0 at hiff
  rw [hiff]; exact ⟨fun h ↦ h.2, fun h ↦ ⟨h ▸ hmem0, h⟩⟩

/-- No interior roots in $(0, z^*)$ violate the stability condition for `BACAB`/`BADAB`. -/
theorem oscViolatingEvenRoots_bacabStages : oscViolatingEvenRoots bacabStages = ∅ := by
  ext z; rw [mem_oscViolatingEvenRoots_iff]
  simp only [Set.mem_empty_iff_false, iff_false, not_and]; intro hz hroot heven _
  have hmem : z ∈ ({0} : Set ℝ) := by
    rw [← bacabStages_even_real_roots_eq_singleton_zero]; exact ⟨hroot, heven⟩
  linarith [hz.1, Set.mem_singleton_iff.mp hmem]

/-- Linear stability threshold $z_* = 2\sqrt{3}$ for `BACAB` and `BADAB`. -/
theorem oscStabilityThreshold_bacabStages :
    oscStabilityThreshold bacabStages = 2 * Real.sqrt 3 := by
  rw [oscStabilityThreshold_eq_oscPolyStabilityBound_of_forall_even_root_zero
      bacabStages_consistent bacabStages_selfAdjoint, oscPolyStabilityBound_bacabStages]
  intro z hz hroot heven
  have hmem : z ∈ ({0} : Set ℝ) := by
    rw [← bacabStages_even_real_roots_eq_singleton_zero]; exact ⟨hroot, heven⟩
  linarith [hz.1, Set.mem_singleton_iff.mp hmem]

/-- `BACAB` and `BADAB` achieve the optimal stability threshold $z_* = z^* = 2\sqrt{3}$. -/
theorem bacabStages_optimal_stabilityThreshold :
    oscStabilityThreshold bacabStages = oscPolyStabilityBound bacabStages ∧
      oscPolyStabilityBound bacabStages = 2 * Real.sqrt 3 :=
  ⟨oscStabilityThreshold_bacabStages.trans oscPolyStabilityBound_bacabStages.symm,
   oscPolyStabilityBound_bacabStages⟩

end BacabOptimalThreshold

end Papers.arxiv_2506_08813
