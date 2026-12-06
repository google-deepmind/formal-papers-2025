module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Giuseppe Gaeta, Sebastian Walcher, "On
   gauge transforms of autonomous ordinary differential equations", arXiv:2506.07189,
   https://arxiv.org/abs/2506.07189, DOI: https://doi.org/10.1007/s12346-025-01416-6. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Analysis.Analytic.IteratedFDeriv
public import Papers.arxiv_2506_07189.Basic

import Mathlib.Analysis.Analytic.Uniqueness
import Mathlib.Analysis.Calculus.Deriv.Prod
import TauCeti.Analysis.Normed.Algebra.Exponential

/-!
# Identifying Gauge Transforms of Autonomous Ordinary Differential Equations

This module formalizes Section 4.1 and the opening criteria of Section 4.2 of Giuseppe Gaeta and
Sebastian Walcher, *On gauge transforms of autonomous ordinary differential equations*
(`arXiv:2506.07189`), covering homogeneous Taylor expansions and analytic uniqueness on `ι → ℝ`,
the repaired linear-part removal via left Dyson fundamental matrices with planar counterexamples to
the unscaled formula, degree-by-degree identification, `A' = C A - A B` and initial-value
normalization, elimination of `f`, the matrix-exponential criterion for vanishing linear part, and
spatially constant gauge transforms.

## Main declarations

* `homogTerm`, `linearPartMatrix`, `hasFPowerSeriesOnBall_homogTerm_eq`,
  `exists_eball_hasSum_homogTerm_of_analyticAt`,
  `exists_eball_decomp_homogTerm_of_analyticAt`,
  `eventuallyEq_nhds_zero_iff_forall_homogTerm_eq`,
  `eq_iff_forall_homogTerm_eq_of_analyticOnNhd`: homogeneous Taylor parts, Jacobian matrix,
  convergent ball expansions, and local/global analytic identity principles.
* `analyticAt_gaugeTransform_zero`, `analyticOnNhd_gaugeTransform_univ`,
  `gaugeTransform_apply_zero`, `linearPartMatrix_gaugeTransform`,
  `homogTerm_gaugeTransform_of_two_le`: analyticity and Taylor parts of `gaugeTransform`.
* `removeLinearPart`, `isGaugeCurve_dysonSeriesLeft`,
  `existsUnique_hasDerivAt_matrix_mul`, `hasDerivAt_inv_mulVec_removeLinearPart`,
  `forall_mem_hasDerivAt_removeLinearPart_iff`, `isGaugeTransform_iff_removeLinearPart`,
  `isLocalGaugeTransformAtZero_iff_removeLinearPart`: repaired linear-part removal, fundamental
  matrix existence/uniqueness, solution correspondence, and gauge-transform invariance.
* `gaugeTransform_eq_iff_homogTerm`, `gaugeTransform_eventuallyEq_iff_homogTerm`:
  degree-by-degree global and local gauge-transform criteria.
* `linearPart_cond_iff_hasDerivAt`, `existsUnique_hasDerivAt_mul_sub_mul`,
  `exists_isGaugeCurve_linearPart_cond`, `exists_isGaugeCurve_linear_eq_gaugeTransform`,
  `deriv_zero_eq_sub_iff`, `eq_of_hasDerivAt_mul_sub_mul_of_eq_zero`,
  `gaugeTransform_mul_inv_zero`: solvability of `A' = C A - A B`, linear gauge equivalence, and
  normalization `A_*(t) = A(t) A(0)⁻¹`.
* `deriv_zero_and_homogTerm_of_eventuallyEq_gaugeTransform`,
  `deriv_zero_and_homogTerm_of_eq_gaugeTransform`, `isGaugeTransform_iff_exists_matrix`,
  `isGaugeTransform_iff_exists_matrix_of_analyticOnNhd`,
  `isLocalGaugeTransformAtZero_iff_exists_matrix`: determination of `f` and intrinsic criteria.
* `exists_eq_gaugeTransform_iff_of_linearPartMatrix_eq_zero`,
  `isGaugeTransform_iff_of_linearPartMatrix_eq_zero`,
  `isLocalGaugeTransformAtZero_iff_of_linearPartMatrix_eq_zero`,
  `isGaugeTransform_const_space_iff`, `not_isGaugeTransform_exp_sq`: vanishing linear part
  and spatially constant systems `x' = c(t)`.
* `removeLinearPartDisplayed`, `linRemoveCounterexampleQ`, `linRemoveCounterexampleT`,
  `linRemoveCounterexampleU`, `not_hasDerivAt_mulVec_removeLinearPartDisplayed`,
  `not_hasDerivAt_inv_mulVec_removeLinearPartDisplayed`,
  `not_isGaugeTransform_removeLinearPartDisplayed`,
  `not_isLocalGaugeTransformAtZero_removeLinearPartDisplayed`: planar counterexamples to the
  unscaled linear-part removal formula.

## Source correspondence

* Section 4.1, `\eqref{gennonauto}`, `\eqref{nonautops}`, `\eqref{autops}`: `homogTerm`,
  `linearPartMatrix`, `hasFPowerSeriesOnBall_homogTerm_eq`,
  `exists_eball_hasSum_homogTerm_of_analyticAt`,
  `exists_eball_decomp_homogTerm_of_analyticAt`,
  `eventuallyEq_nhds_zero_iff_forall_homogTerm_eq`,
  `eq_iff_forall_homogTerm_eq_of_analyticOnNhd`.
* Section 4.1, `\label{linremove}`, `\eqref{nongennonauto}`, Proposition 2 (lines 308–323):
  `removeLinearPart`, `linearPartMatrix_removeLinearPart`,
  `homogTerm_removeLinearPart_of_two_le`, `exists_eball_removeLinearPart_eq_add_tsum`,
  `hasDerivAt_inv_mulVec_removeLinearPart`, `forall_mem_hasDerivAt_removeLinearPart_iff`,
  `isGaugeTransform_iff_removeLinearPart`,
  `isLocalGaugeTransformAtZero_iff_removeLinearPart`.
* Section 4.1, `\label{degbydeg}`, `\eqref{recconds}` (Proposition 3):
  `gaugeTransform_eq_iff_homogTerm`, `gaugeTransform_eventuallyEq_iff_homogTerm`.
* Section 4.1, `\label{cruclin}`, `\eqref{Alindeq}` (Lemma 2), Remark 4 (lines 339–347):
  `linearPart_cond_iff_hasDerivAt`, `existsUnique_hasDerivAt_mul_sub_mul`,
  `exists_isGaugeCurve_linearPart_cond`, `exists_isGaugeCurve_linear_eq_gaugeTransform`.
* Section 4.1, `\label{pararem}` (Remark 5, lines 349–371): `deriv_zero_eq_sub_iff`,
  `eq_of_hasDerivAt_mul_sub_mul_of_eq_zero`, `hasDerivAt_mul_inv_zero`,
  `deriv_mul_inv_zero_at_zero`, `gaugeTransform_mul_inv_zero`,
  `isGaugeTransform_iff_exists_norm_zero`,
  `isLocalGaugeTransformAtZero_iff_exists_norm_zero`.
* Section 4.1, `\label{wgtlem}`, `\eqref{wgtcond}` (Lemma 3), `\label{wgtprop}` (Proposition 4):
  `deriv_zero_and_homogTerm_of_eventuallyEq_gaugeTransform`,
  `deriv_zero_and_homogTerm_of_eq_gaugeTransform`, `isGaugeTransform_iff_exists_matrix`,
  `isGaugeTransform_iff_exists_matrix_of_analyticOnNhd`,
  `isLocalGaugeTransformAtZero_iff_exists_matrix`.
* Section 4.2, `\label{nolincor}` (Corollary 3), Example 2 (lines 402–420):
  `exists_eq_gaugeTransform_iff_of_linearPartMatrix_eq_zero`,
  `exists_eventuallyEq_gaugeTransform_iff_of_linearPartMatrix_eq_zero`,
  `isGaugeTransform_iff_of_linearPartMatrix_eq_zero`,
  `isLocalGaugeTransformAtZero_iff_of_linearPartMatrix_eq_zero`,
  `isGaugeTransform_const_space_iff`, `isLocalGaugeTransformAtZero_const_space_iff`,
  `not_isGaugeTransform_exp_sq`, `not_isLocalGaugeTransformAtZero_exp_sq`.

## Source discrepancies

* Section 4.1, Lemma 1 (`\label{linremove}`, `\eqref{nongennonauto}`) and Proposition 2
  (lines 308–323): for `T' = C T`, `T(0) = I` and `u' = q(t, u)`, removing `C(t)` requires setting
  `v(t) = T(t)⁻¹ u(t)` (rather than `T(t) u(t)`) and multiplying `c(t)` by `T(t)⁻¹`, giving
  `q̃(t, y) = T(t)⁻¹ (q(t, T(t) y) - C(t) T(t) y)` (`removeLinearPart`,
  `hasDerivAt_inv_mulVec_removeLinearPart`, `isGaugeTransform_iff_removeLinearPart`). Under
  the unscaled expression `c(t) + ∑_{j ≥ 2} T(t)⁻¹ q_j(t, T(t) y)`
  (`removeLinearPartDisplayed`), the real-analytic gauge transform
  `q(t, x) = (exp(t²), 0) + 2 t x` (`linRemoveCounterexampleQ`) with `T(t) = exp(t²) I` and
  solution `u(t) = (t exp(t²), 0)` satisfies neither `v = T u` nor `v = T⁻¹ u` at `t = 1`
  (`not_hasDerivAt_mulVec_removeLinearPartDisplayed`,
  `not_hasDerivAt_inv_mulVec_removeLinearPartDisplayed`), and the displayed field
  `(exp(t²), 0)` is neither a global nor a local gauge transform
  (`not_isGaugeTransform_removeLinearPartDisplayed`,
  `not_isLocalGaugeTransformAtZero_removeLinearPartDisplayed`).
-/

@[expose] public section

open Set Filter
open scoped Matrix Matrix.Norms.Operator Topology ContDiff ENNReal

namespace Papers.arxiv_2506_07189

section PrivateHelpers

private noncomputable def mulVecCLM {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    (ι → ℝ) →L[ℝ] (ι → ℝ) :=
  LinearMap.mkContinuous (Matrix.mulVecLin M) ‖M‖ fun x ↦ Matrix.linfty_opNorm_mulVec M x

@[simp]
private theorem mulVecCLM_apply {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    mulVecCLM M x = M *ᵥ x := rfl

private theorem fderiv_mulVec {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    fderiv ℝ (fun y ↦ M *ᵥ y) x = mulVecCLM M := (mulVecCLM M).hasFDerivAt.fderiv

private theorem tendsto_mulVec_zero {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) :
    Tendsto (fun y ↦ M *ᵥ y) (𝓝 0) (𝓝 0) := (mulVecCLM M).continuous.tendsto' 0 0 (map_zero _)

private theorem deriv_of_hasDerivAt_tvs {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousAdd F] [ContinuousSMul ℝ F] [T2Space F]
    {g : ℝ → F} {g' : F} {t : ℝ} (hg : HasDerivAt g g' t) : deriv g t = g' := by
  rw [deriv, hg.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]

private theorem hasDerivAt_of_differentiableAt_tvs {F : Type*} [AddCommGroup F] [Module ℝ F]
    [TopologicalSpace F] [ContinuousSMul ℝ F] {g : ℝ → F} {t : ℝ}
    (hg : DifferentiableAt ℝ g t) : HasDerivAt g (deriv g t) t := hg.hasFDerivAt.hasDerivAt

private theorem hasDerivAt_matrix_normed_iff {ι : Type*} [Fintype ι]
    {A : ℝ → Matrix ι ι ℝ} {A' : Matrix ι ι ℝ} {t : ℝ} :
    @HasDerivAt ℝ _ (Matrix ι ι ℝ)
        Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
        (Matrix.linftyOpTopologicalSpace ι ι ℝ) _ A A' t ↔ HasDerivAt A A' t := by convert! Iff.rfl

private theorem mul_inv_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M) : M * M⁻¹ = 1 :=
  Matrix.mul_nonsing_inv M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private theorem inv_mul_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M) : M⁻¹ * M = 1 :=
  Matrix.nonsing_inv_mul M ((Matrix.isUnit_iff_isUnit_det M).mp hM)

private theorem mulVec_inv_mulVec_of_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    {M : Matrix ι ι ℝ} (hM : IsUnit M) (y : ι → ℝ) : M *ᵥ (M⁻¹ *ᵥ y) = y := by
  rw [Matrix.mulVec_mulVec, mul_inv_of_isUnit hM, Matrix.one_mulVec]

private theorem matrix_inv_one {ι : Type*} [Fintype ι] [DecidableEq ι] :
    (1 : Matrix ι ι ℝ)⁻¹ = 1 := Matrix.inv_eq_right_inv (Matrix.mul_one 1)

private theorem matrix_eq_of_forall_mulVec_eq {ι : Type*} [Fintype ι]
    {M N : Matrix ι ι ℝ} (h : ∀ x, M *ᵥ x = N *ᵥ x) : M = N := by
  classical
  ext i j
  simpa only [Matrix.mulVec, dotProduct, Pi.single_apply, mul_ite, mul_one, mul_zero,
    Finset.sum_ite_eq', Finset.mem_univ, ite_true] using congrFun (h (Pi.single j 1)) i

private theorem exp_smul_mul_exp_neg_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ) (B : Matrix ι ι ℝ) : NormedSpace.exp (t • B) * NormedSpace.exp (-t • B) = 1 := by
  have h : NormedSpace.exp (t • B + -t • B) = NormedSpace.exp (t • B) * NormedSpace.exp (-t • B) :=
    NormedSpace.exp_add_of_commute (((Commute.refl B).smul_left t).smul_right (-t))
  rw [← h, ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]

private theorem exp_neg_smul_mul_exp_smul {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ) (B : Matrix ι ι ℝ) : NormedSpace.exp (-t • B) * NormedSpace.exp (t • B) = 1 := by
  simpa only [neg_neg] using exp_smul_mul_exp_neg_smul (-t) B

private theorem isUnit_exp_smul_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ) (B : Matrix ι ι ℝ) : IsUnit (NormedSpace.exp (t • B)) :=
  ⟨⟨_, _, exp_smul_mul_exp_neg_smul t B, exp_neg_smul_mul_exp_smul t B⟩, rfl⟩

private theorem matrix_exp_neg_smul_inv {ι : Type*} [Fintype ι] [DecidableEq ι]
    (t : ℝ) (B : Matrix ι ι ℝ) : (NormedSpace.exp (-t • B))⁻¹ = NormedSpace.exp (t • B) :=
  Matrix.inv_eq_right_inv (exp_neg_smul_mul_exp_smul t B)

private theorem hasDerivAt_exp_neg_smul_matrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (B : Matrix ι ι ℝ) (t : ℝ) :
    HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (-s • B)) (-(NormedSpace.exp (-t • B) * B)) t := by
  have h0 : HasDerivAt (fun s : ℝ ↦ NormedSpace.exp (s • (-B)))
      (NormedSpace.exp (t • (-B)) * (-B)) t :=
    hasDerivAt_matrix_normed_iff.1 (hasDerivAt_exp_smul_const (𝕂 := ℝ) (-B) t)
  simpa only [smul_neg, ← neg_smul, mul_neg] using h0

end PrivateHelpers

/-! ### Section 4.1: Homogeneous Taylor Parts and Real-Analytic Power Series -/

section HomogTermAndSeries

/-- The degree-`j` **homogeneous Taylor part** at `0` of `g : (ι → ℝ) → (ι → ℝ)`. -/
noncomputable def homogTerm {ι : Type*} [Fintype ι] (g : (ι → ℝ) → (ι → ℝ))
    (j : ℕ) (x : ι → ℝ) : ι → ℝ :=
  ((j.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ j g 0 (fun _ : Fin j ↦ x)

/-- Explicit definition of `homogTerm` via `iteratedFDeriv` at `0`. -/
theorem homogTerm_def {ι : Type*} [Fintype ι] (g : (ι → ℝ) → (ι → ℝ)) (j : ℕ) (x : ι → ℝ) :
    homogTerm g j x = ((j.factorial : ℝ)⁻¹) • iteratedFDeriv ℝ j g 0 (fun _ : Fin j ↦ x) := rfl

/-- At degree `0`, `homogTerm g 0 x` evaluates to `g 0`. -/
@[simp, grind =]
theorem homogTerm_zero {ι : Type*} [Fintype ι] (g : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    homogTerm g 0 x = g 0 := by simp [homogTerm_def]

/-- At degree `1`, `homogTerm g 1 x` evaluates to `fderiv ℝ g 0 x`. -/
theorem homogTerm_one {ι : Type*} [Fintype ι] (g : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) :
    homogTerm g 1 x = fderiv ℝ g 0 x := by simp [homogTerm_def, iteratedFDeriv_one_apply]

/-- Degree-`j` homogeneity under scalar multiplication: `homogTerm g j (c • x) = c ^ j • ...`. -/
theorem homogTerm_smul {ι : Type*} [Fintype ι] (g : (ι → ℝ) → (ι → ℝ))
    (j : ℕ) (c : ℝ) (x : ι → ℝ) :
    homogTerm g j (c • x) = (c ^ j) • homogTerm g j x := by
  rw [homogTerm_def, homogTerm_def, ContinuousMultilinearMap.map_smul_univ, Finset.prod_const,
    Finset.card_fin, smul_comm]

/-- Positive-degree homogeneous Taylor parts vanish at `0`. -/
@[simp]
theorem homogTerm_apply_zero_of_pos {ι : Type*} [Fintype ι] (g : (ι → ℝ) → (ι → ℝ))
    {j : ℕ} (hj : 0 < j) : homogTerm g j 0 = 0 := by
  rw [homogTerm_def, (iteratedFDeriv ℝ j g 0).map_coord_zero (⟨0, hj⟩ : Fin j) rfl, smul_zero]

/-- If `g` has power series `p` on a ball around `0`, then `homogTerm g j x = p j (fun _ ↦ x)`. -/
theorem hasFPowerSeriesOnBall_homogTerm_eq {ι : Type*} [Fintype ι]
    {g : (ι → ℝ) → (ι → ℝ)} {p : FormalMultilinearSeries ℝ (ι → ℝ) (ι → ℝ)} {r : ℝ≥0∞}
    (hg : HasFPowerSeriesOnBall g p 0 r) (j : ℕ) (x : ι → ℝ) :
    homogTerm g j x = p j (fun _ ↦ x) := by
  rw [homogTerm_def, hg.iteratedFDeriv_eq_sum_of_completeSpace]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_perm, Fintype.card_fin,
    ← Nat.cast_smul_eq_nsmul ℝ]
  rw [smul_smul, inv_mul_cancel₀ (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero j)), one_smul]

private theorem homogTerm_const_of_pos {ι : Type*} [Fintype ι] (v : ι → ℝ) {j : ℕ} (hj : 0 < j)
    (x : ι → ℝ) : homogTerm (fun _ ↦ v) j x = 0 := by
  have hp : HasFPowerSeriesOnBall (fun _ : ι → ℝ ↦ v)
      (constFormalMultilinearSeries ℝ (ι → ℝ) v) 0 ∞ := hasFPowerSeriesOnBall_const
  obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero hj.ne'
  simp [hasFPowerSeriesOnBall_homogTerm_eq hp, constFormalMultilinearSeries]

/-- Degree-`0` homogeneous part of `y ↦ M *ᵥ y`. -/
theorem homogTerm_linear_zero {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    homogTerm (fun y ↦ M *ᵥ y) 0 x = 0 := by simp

/-- Degree-`1` homogeneous part of `y ↦ M *ᵥ y`. -/
@[simp]
theorem homogTerm_linear_one {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (x : ι → ℝ) :
    homogTerm (fun y ↦ M *ᵥ y) 1 x = M *ᵥ x := by
  rw [homogTerm_one, fderiv_mulVec, mulVecCLM_apply]

/-- Higher-degree (`2 ≤ j`) homogeneous parts of `y ↦ M *ᵥ y` vanish. -/
theorem homogTerm_linear_of_two_le {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ)
    {j : ℕ} (hj : 2 ≤ j) (x : ι → ℝ) : homogTerm (fun y ↦ M *ᵥ y) j x = 0 := by
  have h := hasFPowerSeriesOnBall_homogTerm_eq ((mulVecCLM M).hasFPowerSeriesOnBall 0) j x
  change homogTerm (fun y ↦ M *ᵥ y) j x = _ at h
  rw [h]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp [ContinuousLinearMap.fpowerSeries]

/-- Homogeneous Taylor parts of `y ↦ M *ᵥ y` across all degrees `j : ℕ`. -/
theorem homogTerm_linear {ι : Type*} [Fintype ι] (M : Matrix ι ι ℝ) (j : ℕ) (x : ι → ℝ) :
    homogTerm (fun y ↦ M *ᵥ y) j x = if j = 1 then M *ᵥ x else 0 := by
  rcases j with _ | _ | k
  · simp
  · simp
  · rw [ite_eq_right (by omega), homogTerm_linear_of_two_le M (by omega) x]

/-- The **linear-part matrix** `Dg(0)` of `g : (ι → ℝ) → (ι → ℝ)` in the standard basis. -/
noncomputable def linearPartMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → (ι → ℝ)) : Matrix ι ι ℝ :=
  LinearMap.toMatrix' (fderiv ℝ g 0).toLinearMap

/-- Explicit definition of `linearPartMatrix`. -/
theorem linearPartMatrix_def {ι : Type*} [Fintype ι] [DecidableEq ι] (g : (ι → ℝ) → (ι → ℝ)) :
    linearPartMatrix g = LinearMap.toMatrix' (fderiv ℝ g 0).toLinearMap := rfl

/-- Action of `linearPartMatrix g` on a vector `x`. -/
@[simp, grind =]
theorem linearPartMatrix_mulVec {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : linearPartMatrix g *ᵥ x = fderiv ℝ g 0 x := by
  rw [linearPartMatrix_def, LinearMap.toMatrix'_mulVec]; rfl

/-- Compatibility between `homogTerm g 1` and `linearPartMatrix g`. -/
theorem homogTerm_one_eq_linearPartMatrix {ι : Type*} [Fintype ι] [DecidableEq ι]
    (g : (ι → ℝ) → (ι → ℝ)) (x : ι → ℝ) : homogTerm g 1 x = linearPartMatrix g *ᵥ x := by
  rw [homogTerm_one, linearPartMatrix_mulVec]

/-- The linear-part matrix of `x ↦ M *ᵥ x` is `M`. -/
@[simp]
theorem linearPartMatrix_mulVec_self {ι : Type*} [Fintype ι] [DecidableEq ι] (M : Matrix ι ι ℝ) :
    linearPartMatrix (fun x ↦ M *ᵥ x) = M :=
  matrix_eq_of_forall_mulVec_eq fun x ↦ by rw [linearPartMatrix_mulVec, fderiv_mulVec]; rfl

/-- The linear-part matrix of a constant vector field is `0`. -/
@[simp]
theorem linearPartMatrix_const {ι : Type*} [Fintype ι] [DecidableEq ι] (c : ι → ℝ) :
    linearPartMatrix (fun _ ↦ c) = 0 :=
  matrix_eq_of_forall_mulVec_eq fun _ ↦ by simp [linearPartMatrix_mulVec]

private theorem add_mulVec_taylor_spec {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → ℝ) → (ι → ℝ)} (hg : AnalyticAt ℝ g 0) (D : Matrix ι ι ℝ) :
    let f : (ι → ℝ) → (ι → ℝ) := fun x ↦ g x + D *ᵥ x
    AnalyticAt ℝ f 0 ∧ f 0 = g 0 ∧ linearPartMatrix f = linearPartMatrix g + D ∧
      ∀ j ≥ 2, ∀ z, homogTerm f j z = homogTerm g j z := by
  intro f
  have hflin : linearPartMatrix f = linearPartMatrix g + D :=
    matrix_eq_of_forall_mulVec_eq fun x ↦ by
      have hdf : HasFDerivAt f (fderiv ℝ g 0 + mulVecCLM D) 0 :=
        hg.differentiableAt.hasFDerivAt.add (mulVecCLM D).hasFDerivAt
      rw [linearPartMatrix_mulVec, hdf.fderiv]
      simp [← linearPartMatrix_mulVec, Matrix.add_mulVec]
  refine ⟨hg.add ((mulVecCLM D).analyticAt 0), by simp [f], hflin, fun j hj z ↦ ?_⟩
  rcases hg with ⟨p, r, hp⟩
  have hpD := ((mulVecCLM D).hasFPowerSeriesOnBall 0).mono hp.r_pos le_top
  have hpf : HasFPowerSeriesOnBall f (p + (mulVecCLM D).fpowerSeries 0) 0 r := hp.add hpD
  rw [hasFPowerSeriesOnBall_homogTerm_eq hpf, hasFPowerSeriesOnBall_homogTerm_eq hp]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp [ContinuousLinearMap.fpowerSeries]

/-- **Convergent homogeneous Taylor expansion.** If `AnalyticAt ℝ g 0`, then on some `eball 0 r`
(`r > 0`) the homogeneous parts `homogTerm g j x` sum to `g x`. -/
theorem exists_eball_hasSum_homogTerm_of_analyticAt {ι : Type*} [Fintype ι]
    {g : (ι → ℝ) → (ι → ℝ)} (hg : AnalyticAt ℝ g 0) :
    ∃ r : ℝ≥0∞, 0 < r ∧ ∀ x ∈ Metric.eball (0 : ι → ℝ) r, HasSum (fun j ↦ homogTerm g j x) (g x) :=
  let ⟨p, r, hp⟩ := hg; ⟨r, hp.r_pos, fun x hx ↦ by
    have hsum : HasSum (fun j ↦ p j fun _ ↦ x) (g x) := by simpa only [zero_add] using hp.hasSum hx
    simpa only [← hasFPowerSeriesOnBall_homogTerm_eq hp] using hsum⟩

/-- Constant-linear-nonlinear splitting of a convergent homogeneous Taylor series. -/
theorem eq_add_linearPartMatrix_add_tsum_of_hasSum {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → ℝ) → (ι → ℝ)} {x : ι → ℝ} (h : HasSum (fun j ↦ homogTerm g j x) (g x)) :
    Summable (fun j ↦ homogTerm g (j + 2) x) ∧
      g x = g 0 + linearPartMatrix g *ᵥ x + ∑' j : ℕ, homogTerm g (j + 2) x := by
  have htail := (hasSum_nat_add_iff' 2).2 h
  refine ⟨htail.summable, ?_⟩
  rw [htail.tsum_eq, Finset.sum_range_succ, Finset.sum_range_one, homogTerm_zero,
    homogTerm_one_eq_linearPartMatrix]; abel

/-- **Convergent constant-linear-nonlinear decomposition** on a ball around `0`. -/
theorem exists_eball_decomp_homogTerm_of_analyticAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {g : (ι → ℝ) → (ι → ℝ)} (hg : AnalyticAt ℝ g 0) :
    ∃ r : ℝ≥0∞, 0 < r ∧ ∀ x ∈ Metric.eball (0 : ι → ℝ) r,
      HasSum (fun j ↦ homogTerm g j x) (g x) ∧ Summable (fun j ↦ homogTerm g (j + 2) x) ∧
        g x = g 0 + linearPartMatrix g *ᵥ x + ∑' j : ℕ, homogTerm g (j + 2) x :=
  let ⟨r, hr, hsum⟩ := exists_eball_hasSum_homogTerm_of_analyticAt hg
  ⟨r, hr, fun x hx ↦ ⟨hsum x hx, eq_add_linearPartMatrix_add_tsum_of_hasSum (hsum x hx)⟩⟩

/-- **Germ uniqueness via homogeneous Taylor parts** for vector fields real-analytic at `0`. -/
theorem eventuallyEq_nhds_zero_iff_forall_homogTerm_eq {ι : Type*} [Fintype ι]
    {g₁ g₂ : (ι → ℝ) → (ι → ℝ)} (hg₁ : AnalyticAt ℝ g₁ 0) (hg₂ : AnalyticAt ℝ g₂ 0) :
    g₁ =ᶠ[𝓝 0] g₂ ↔ ∀ j x, homogTerm g₁ j x = homogTerm g₂ j x := by
  refine ⟨fun h j x ↦ by rw [homogTerm_def, homogTerm_def, (h.iteratedFDeriv ℝ j).eq_of_nhds],
    fun h ↦ ?_⟩
  obtain ⟨r₁, hr₁, hs₁⟩ := exists_eball_hasSum_homogTerm_of_analyticAt hg₁
  obtain ⟨r₂, hr₂, hs₂⟩ := exists_eball_hasSum_homogTerm_of_analyticAt hg₂
  filter_upwards [Metric.eball_mem_nhds (0 : ι → ℝ) (lt_min hr₁ hr₂)] with x hx
  exact ((hs₁ x (Metric.eball_subset_eball (min_le_left r₁ r₂) hx)).congr_fun
    fun j ↦ (h j x).symm).unique (hs₂ x (Metric.eball_subset_eball (min_le_right r₁ r₂) hx))

/-- **Global uniqueness via homogeneous Taylor parts** for entire real-analytic vector fields. -/
theorem eq_iff_forall_homogTerm_eq_of_analyticOnNhd {ι : Type*} [Fintype ι]
    {g₁ g₂ : (ι → ℝ) → (ι → ℝ)}
    (hg₁ : AnalyticOnNhd ℝ g₁ Set.univ) (hg₂ : AnalyticOnNhd ℝ g₂ Set.univ) :
    g₁ = g₂ ↔ ∀ j x, homogTerm g₁ j x = homogTerm g₂ j x := by
  refine ⟨fun h ↦ by subst h; exact fun _ _ ↦ rfl, fun h ↦ funext fun x ↦ ?_⟩
  have hev := (eventuallyEq_nhds_zero_iff_forall_homogTerm_eq
    (hg₁ 0 (mem_univ 0)) (hg₂ 0 (mem_univ 0))).2 h
  exact hg₁.eqOn_of_preconnected_of_eventuallyEq hg₂ isPreconnected_univ (mem_univ 0) hev
    (mem_univ x)

end HomogTermAndSeries

/-! ### Analyticity and Homogeneous Taylor Parts of `gaugeTransform` -/

section GaugeTransformHomog

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem hasFPowerSeriesOnBall_gaugeTransform_zero (A : ℝ → Matrix ι ι ℝ)
    {f : (ι → ℝ) → (ι → ℝ)} {p : FormalMultilinearSeries ℝ (ι → ℝ) (ι → ℝ)} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall f p 0 r) (t : ℝ) :
    HasFPowerSeriesOnBall (gaugeTransform A f t)
      ((mulVecCLM (deriv A t * (A t)⁻¹)).fpowerSeries 0 +
        (mulVecCLM (A t)).compFormalMultilinearSeries
          (p.compContinuousLinearMap (mulVecCLM (A t)⁻¹)))
      0 (r / ‖mulVecCLM (A t)⁻¹‖ₑ) := by
  have hp0 : HasFPowerSeriesOnBall f p (mulVecCLM (A t)⁻¹ 0) r := by simpa only [map_zero] using hp
  have hp_conj := (mulVecCLM (A t)).comp_hasFPowerSeriesOnBall hp0.compContinuousLinearMap
  exact (((mulVecCLM (deriv A t * (A t)⁻¹)).hasFPowerSeriesOnBall 0).mono hp_conj.r_pos le_top).add
    hp_conj

/-- Real-analyticity of `f` at `0` implies real-analyticity of `gaugeTransform A f t` at `0`. -/
theorem analyticAt_gaugeTransform_zero (A : ℝ → Matrix ι ι ℝ) {f : (ι → ℝ) → (ι → ℝ)}
    (hf : AnalyticAt ℝ f 0) (t : ℝ) : AnalyticAt ℝ (gaugeTransform A f t) 0 := by
  rcases hf with ⟨p, r, hp⟩
  exact (hasFPowerSeriesOnBall_gaugeTransform_zero A hp t).analyticAt

/-- Global real-analyticity of `f` implies global real-analyticity of `gaugeTransform A f t`. -/
theorem analyticOnNhd_gaugeTransform_univ (A : ℝ → Matrix ι ι ℝ) {f : (ι → ℝ) → (ι → ℝ)}
    (hf : AnalyticOnNhd ℝ f Set.univ) (t : ℝ) :
    AnalyticOnNhd ℝ (gaugeTransform A f t) Set.univ := by
  have h1 : AnalyticOnNhd ℝ (f ∘ mulVecCLM (A t)⁻¹) Set.univ := hf.compContinuousLinearMap
  exact ((mulVecCLM (deriv A t * (A t)⁻¹)).analyticOnNhd Set.univ).add
    ((mulVecCLM (A t)).comp_analyticOnNhd h1)

/-- At `0`, `gaugeTransform A f t 0` equals `A t *ᵥ f 0`. -/
theorem gaugeTransform_apply_zero (A : ℝ → Matrix ι ι ℝ) (f : (ι → ℝ) → (ι → ℝ)) (t : ℝ) :
    gaugeTransform A f t 0 = A t *ᵥ f 0 := by simp [gaugeTransform_apply]

/-- **Jacobian matrix of `gaugeTransform` at `0` (differentiable version).** -/
theorem linearPartMatrix_gaugeTransform_of_differentiableAt (A : ℝ → Matrix ι ι ℝ)
    {f : (ι → ℝ) → (ι → ℝ)} (hf : DifferentiableAt ℝ f 0) (t : ℝ) :
    linearPartMatrix (gaugeTransform A f t) =
      deriv A t * (A t)⁻¹ + A t * linearPartMatrix f * (A t)⁻¹ := by
  have hf0 : HasFDerivAt f (fderiv ℝ f 0) (mulVecCLM (A t)⁻¹ 0) := by
    simpa only [map_zero] using hf.hasFDerivAt
  have hgt : HasFDerivAt (gaugeTransform A f t)
      (mulVecCLM (deriv A t * (A t)⁻¹) +
        (mulVecCLM (A t)).comp ((fderiv ℝ f 0).comp (mulVecCLM (A t)⁻¹))) 0 :=
    (mulVecCLM _).hasFDerivAt.add
      ((mulVecCLM (A t)).hasFDerivAt.comp 0 (hf0.comp 0 (mulVecCLM (A t)⁻¹).hasFDerivAt))
  refine matrix_eq_of_forall_mulVec_eq fun x ↦ ?_
  rw [linearPartMatrix_mulVec, hgt.fderiv]
  simp only [add_apply, ContinuousLinearMap.comp_apply, mulVecCLM_apply, ← linearPartMatrix_mulVec,
    Matrix.add_mulVec, Matrix.mulVec_mulVec, Matrix.mul_assoc]

/-- **Jacobian matrix of `gaugeTransform` at `0`** for `AnalyticAt ℝ f 0`. -/
theorem linearPartMatrix_gaugeTransform (A : ℝ → Matrix ι ι ℝ) {f : (ι → ℝ) → (ι → ℝ)}
    (hf : AnalyticAt ℝ f 0) (t : ℝ) :
    linearPartMatrix (gaugeTransform A f t) =
      deriv A t * (A t)⁻¹ + A t * linearPartMatrix f * (A t)⁻¹ :=
  linearPartMatrix_gaugeTransform_of_differentiableAt A hf.differentiableAt t

/-- **Higher-degree (`2 ≤ j`) homogeneous terms of `gaugeTransform`.** -/
theorem homogTerm_gaugeTransform_of_two_le (A : ℝ → Matrix ι ι ℝ) {f : (ι → ℝ) → (ι → ℝ)}
    (hf : AnalyticAt ℝ f 0) {j : ℕ} (hj : 2 ≤ j) (t : ℝ) (x : ι → ℝ) :
    homogTerm (gaugeTransform A f t) j x = A t *ᵥ homogTerm f j ((A t)⁻¹ *ᵥ x) := by
  rcases hf with ⟨p, r, hp⟩
  rw [hasFPowerSeriesOnBall_homogTerm_eq (hasFPowerSeriesOnBall_gaugeTransform_zero A hp t),
    hasFPowerSeriesOnBall_homogTerm_eq hp]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp [ContinuousLinearMap.fpowerSeries, FormalMultilinearSeries.compContinuousLinearMap]

end GaugeTransformHomog

/-! ### Removing the Linear Part: Repaired Theory -/

section RemoveLinearPart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The **repaired linear-part-removed vector field**
`(T t)⁻¹ *ᵥ (q t (T t *ᵥ y) - linearPartMatrix (q t) *ᵥ (T t *ᵥ y))`. -/
noncomputable def removeLinearPart (T : ℝ → Matrix ι ι ℝ) (q : ℝ → (ι → ℝ) → (ι → ℝ))
    (t : ℝ) (y : ι → ℝ) : ι → ℝ :=
  (T t)⁻¹ *ᵥ (q t (T t *ᵥ y) - linearPartMatrix (q t) *ᵥ (T t *ᵥ y))

/-- Function-level unfolding of `removeLinearPart`. -/
theorem removeLinearPart_def (T : ℝ → Matrix ι ι ℝ) (q : ℝ → (ι → ℝ) → (ι → ℝ)) :
    removeLinearPart T q =
      fun t y ↦ (T t)⁻¹ *ᵥ (q t (T t *ᵥ y) - linearPartMatrix (q t) *ᵥ (T t *ᵥ y)) := rfl

/-- Pointwise evaluation of `removeLinearPart`. -/
@[simp, grind =]
theorem removeLinearPart_apply (T : ℝ → Matrix ι ι ℝ) (q : ℝ → (ι → ℝ) → (ι → ℝ))
    (t : ℝ) (y : ι → ℝ) :
    removeLinearPart T q t y =
      (T t)⁻¹ *ᵥ (q t (T t *ᵥ y) - linearPartMatrix (q t) *ᵥ (T t *ᵥ y)) := rfl

/-- At `y = 0`, `removeLinearPart T q t 0` equals `(T t)⁻¹ *ᵥ q t 0`. -/
theorem removeLinearPart_zero (T : ℝ → Matrix ι ι ℝ) (q : ℝ → (ι → ℝ) → (ι → ℝ)) (t : ℝ) :
    removeLinearPart T q t 0 = (T t)⁻¹ *ᵥ q t 0 := by simp [removeLinearPart_apply]

private theorem hasFPowerSeriesOnBall_removeLinearPart_zero (T : ℝ → Matrix ι ι ℝ)
    {q : ℝ → (ι → ℝ) → (ι → ℝ)} {t : ℝ} {p : FormalMultilinearSeries ℝ (ι → ℝ) (ι → ℝ)} {r : ℝ≥0∞}
    (hp : HasFPowerSeriesOnBall (q t) p 0 r) :
    HasFPowerSeriesOnBall (removeLinearPart T q t)
      ((mulVecCLM (T t)⁻¹).compFormalMultilinearSeries
        (p.compContinuousLinearMap (mulVecCLM (T t)) -
          (mulVecCLM (linearPartMatrix (q t) * T t)).fpowerSeries 0))
      0 (r / ‖mulVecCLM (T t)‖ₑ) := by
  have hp0 : HasFPowerSeriesOnBall (q t) p (mulVecCLM (T t) 0) r := by
    simpa only [map_zero] using hp
  have hp_q := hp0.compContinuousLinearMap
  have hp_lin :=
    ((mulVecCLM (linearPartMatrix (q t) * T t)).hasFPowerSeriesOnBall 0).mono hp_q.r_pos le_top
  refine ((mulVecCLM (T t)⁻¹).comp_hasFPowerSeriesOnBall (hp_q.sub hp_lin)).congr fun y _ ↦ ?_
  simp [removeLinearPart_apply, Matrix.mulVec_mulVec]

/-- Real-analyticity at `0` is preserved by `removeLinearPart`. -/
theorem analyticAt_removeLinearPart_zero (T : ℝ → Matrix ι ι ℝ) {q : ℝ → (ι → ℝ) → (ι → ℝ)}
    {t : ℝ} (hq : AnalyticAt ℝ (q t) 0) : AnalyticAt ℝ (removeLinearPart T q t) 0 :=
  let ⟨_, _, hp⟩ := hq; (hasFPowerSeriesOnBall_removeLinearPart_zero T hp).analyticAt

/-- Global real-analyticity on `Set.univ` is preserved by `removeLinearPart`. -/
theorem analyticOnNhd_removeLinearPart_univ (T : ℝ → Matrix ι ι ℝ) {q : ℝ → (ι → ℝ) → (ι → ℝ)}
    {t : ℝ} (hq : AnalyticOnNhd ℝ (q t) Set.univ) :
    AnalyticOnNhd ℝ (removeLinearPart T q t) Set.univ := by
  have hqT : AnalyticOnNhd ℝ (q t ∘ mulVecCLM (T t)) Set.univ := hq.compContinuousLinearMap
  have hsub := hqT.sub ((mulVecCLM (linearPartMatrix (q t) * T t)).analyticOnNhd univ)
  exact ((mulVecCLM (T t)⁻¹).comp_analyticOnNhd hsub).congr isOpen_univ fun y _ ↦ by
    simp [removeLinearPart_apply, Matrix.mulVec_mulVec]

/-- **Vanishing linear part of `removeLinearPart`** whenever `DifferentiableAt ℝ (q t) 0`. -/
theorem linearPartMatrix_removeLinearPart (T : ℝ → Matrix ι ι ℝ) {q : ℝ → (ι → ℝ) → (ι → ℝ)}
    {t : ℝ} (hq : DifferentiableAt ℝ (q t) 0) : linearPartMatrix (removeLinearPart T q t) = 0 := by
  have hq0 : HasFDerivAt (q t) (fderiv ℝ (q t) 0) (mulVecCLM (T t) 0) := by
    simpa only [map_zero] using hq.hasFDerivAt
  have h1 := hq0.comp 0 (mulVecCLM (T t)).hasFDerivAt
  have h2 := (mulVecCLM (linearPartMatrix (q t))).hasFDerivAt.comp 0 (mulVecCLM (T t)).hasFDerivAt
  have h3 : HasFDerivAt (removeLinearPart T q t) ((mulVecCLM (T t)⁻¹).comp
      (((fderiv ℝ (q t) 0).comp (mulVecCLM (T t))) -
        ((mulVecCLM (linearPartMatrix (q t))).comp (mulVecCLM (T t))))) 0 :=
    (mulVecCLM (T t)⁻¹).hasFDerivAt.comp 0 (h1.sub h2)
  refine matrix_eq_of_forall_mulVec_eq fun x ↦ ?_
  rw [linearPartMatrix_mulVec, h3.fderiv]; simp [mulVecCLM_apply, ← linearPartMatrix_mulVec]

/-- **Higher-degree (`2 ≤ j`) homogeneous parts of `removeLinearPart`.** -/
theorem homogTerm_removeLinearPart_of_two_le (T : ℝ → Matrix ι ι ℝ) {q : ℝ → (ι → ℝ) → (ι → ℝ)}
    {t : ℝ} (hq : AnalyticAt ℝ (q t) 0) {j : ℕ} (hj : 2 ≤ j) (y : ι → ℝ) :
    homogTerm (removeLinearPart T q t) j y = (T t)⁻¹ *ᵥ homogTerm (q t) j (T t *ᵥ y) := by
  rcases hq with ⟨p, r, hp⟩
  rw [hasFPowerSeriesOnBall_homogTerm_eq (hasFPowerSeriesOnBall_removeLinearPart_zero T hp),
    hasFPowerSeriesOnBall_homogTerm_eq hp]
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hj
  simp [ContinuousLinearMap.fpowerSeries, FormalMultilinearSeries.compContinuousLinearMap]

/-- **Convergent ball expansion of `removeLinearPart`.** -/
theorem exists_eball_removeLinearPart_eq_add_tsum (T : ℝ → Matrix ι ι ℝ)
    {q : ℝ → (ι → ℝ) → (ι → ℝ)} {t : ℝ} (hq : AnalyticAt ℝ (q t) 0) :
    ∃ r : ℝ≥0∞, 0 < r ∧ ∀ y ∈ Metric.eball (0 : ι → ℝ) r,
      Summable (fun j : ℕ ↦ (T t)⁻¹ *ᵥ homogTerm (q t) (j + 2) (T t *ᵥ y)) ∧
        removeLinearPart T q t y =
          (T t)⁻¹ *ᵥ q t 0 + ∑' j : ℕ, (T t)⁻¹ *ᵥ homogTerm (q t) (j + 2) (T t *ᵥ y) := by
  obtain ⟨r, hr, hdecomp⟩ :=
    exists_eball_decomp_homogTerm_of_analyticAt (analyticAt_removeLinearPart_zero T hq)
  refine ⟨r, hr, fun y hy ↦ ?_⟩
  obtain ⟨_, hsum, heq⟩ := hdecomp y hy
  have hterm := funext fun j ↦ homogTerm_removeLinearPart_of_two_le T hq (by omega : 2 ≤ j + 2) y
  rw [removeLinearPart_zero, linearPartMatrix_removeLinearPart T hq.differentiableAt,
    Matrix.zero_mulVec, add_zero, hterm] at heq
  exact ⟨hterm ▸ hsum, heq⟩

/-- **Left Dyson fundamental matrix is a gauge curve** whenever `Continuous C`. -/
theorem isGaugeCurve_dysonSeriesLeft {C : ℝ → Matrix ι ι ℝ} (hC : Continuous C) :
    IsGaugeCurve (TauCeti.dysonSeriesLeft C) :=
  ⟨fun t ↦
      (hasDerivAt_matrix_normed_iff.1 (TauCeti.hasDerivAt_dysonSeriesLeft hC t)).differentiableAt,
    fun t ↦ TauCeti.isUnit_dysonSeriesLeft hC t⟩

/-- Uniqueness of `T' = C T`, `T 0 = 1`: every global solution is `TauCeti.dysonSeriesLeft C`. -/
theorem eq_dysonSeriesLeft_of_hasDerivAt_mul {C T : ℝ → Matrix ι ι ℝ} (hC : Continuous C)
    (hT0 : T 0 = 1) (hT : ∀ t, HasDerivAt T (C t * T t) t) : T = TauCeti.dysonSeriesLeft C :=
  funext fun t ↦ by simpa only [hT0, mul_one] using
    TauCeti.eq_dysonSeriesLeft_mul hC (fun s ↦ hasDerivAt_matrix_normed_iff.2 (hT s)) t

/-- **Fundamental matrix existence and uniqueness** for `T' = C T`, `T 0 = 1`. -/
theorem existsUnique_hasDerivAt_matrix_mul {C : ℝ → Matrix ι ι ℝ} (hC : Continuous C) :
    ∃! T : ℝ → Matrix ι ι ℝ, T 0 = 1 ∧ ∀ t, HasDerivAt T (C t * T t) t :=
  ⟨TauCeti.dysonSeriesLeft C, ⟨TauCeti.dysonSeriesLeft_zero C,
    fun t ↦ hasDerivAt_matrix_normed_iff.1 (TauCeti.hasDerivAt_dysonSeriesLeft hC t)⟩,
    fun _ ⟨h0, hd⟩ ↦ eq_dysonSeriesLeft_of_hasDerivAt_mul hC h0 hd⟩

/-- **Repaired linear-part removal for solutions (forward):** `v = T⁻¹ u` solves
`removeLinearPart T q`. -/
theorem hasDerivAt_inv_mulVec_removeLinearPart {T : ℝ → Matrix ι ι ℝ}
    {q : ℝ → (ι → ℝ) → (ι → ℝ)} {u : ℝ → ι → ℝ} {t : ℝ}
    (hT : HasDerivAt T (linearPartMatrix (q t) * T t) t) (hTt : IsUnit (T t))
    (hu : HasDerivAt u (q t (u t)) t) :
    HasDerivAt (fun s ↦ (T s)⁻¹ *ᵥ u s) (removeLinearPart T q t ((T t)⁻¹ *ᵥ u t)) t := by
  refine (hasDerivAt_mulVec (hasDerivAt_matrix_inv hT hTt) hu).congr_deriv ?_
  have hu_eq : u t = T t *ᵥ ((T t)⁻¹ *ᵥ u t) := (mulVec_inv_mulVec_of_isUnit hTt (u t)).symm
  nth_rw 1 [hu_eq]; nth_rw 2 [hu_eq]
  have hmat : (-(T t)⁻¹ * (linearPartMatrix (q t) * T t) * (T t)⁻¹) *ᵥ
      (T t *ᵥ ((T t)⁻¹ *ᵥ u t)) =
      -((T t)⁻¹ *ᵥ (linearPartMatrix (q t) *ᵥ (T t *ᵥ ((T t)⁻¹ *ᵥ u t)))) := by
    simp only [Matrix.mulVec_mulVec, ← Matrix.neg_mulVec]; congr 1
    calc -(T t)⁻¹ * (linearPartMatrix (q t) * T t) * (T t)⁻¹ * (T t * (T t)⁻¹)
        = -(T t)⁻¹ * linearPartMatrix (q t) * (T t * (T t)⁻¹) * (T t * (T t)⁻¹) := by noncomm_ring
      _ = -((T t)⁻¹ * (linearPartMatrix (q t) * (T t * (T t)⁻¹))) := by
          rw [mul_inv_of_isUnit hTt]; noncomm_ring
  rw [removeLinearPart_apply, Matrix.mulVec_sub, hmat]; abel

/-- **Repaired linear-part removal for solutions (converse):** `u = T v` solves `u' = q(t, u)`. -/
theorem hasDerivAt_mulVec_of_removeLinearPart {T : ℝ → Matrix ι ι ℝ}
    {q : ℝ → (ι → ℝ) → (ι → ℝ)} {v : ℝ → ι → ℝ} {t : ℝ}
    (hT : HasDerivAt T (linearPartMatrix (q t) * T t) t) (hTt : IsUnit (T t))
    (hv : HasDerivAt v (removeLinearPart T q t (v t)) t) :
    HasDerivAt (fun s ↦ T s *ᵥ v s) (q t (T t *ᵥ v t)) t :=
  (hasDerivAt_mulVec hT hv).congr_deriv <| by
    rw [removeLinearPart_apply, mulVec_inv_mulVec_of_isUnit hTt, Matrix.mulVec_mulVec]; abel

/-- Pointwise equivalence between `u' = q(t, u)` and `(T⁻¹ u)' = removeLinearPart T q t (T⁻¹ u)`. -/
theorem hasDerivAt_inv_mulVec_removeLinearPart_iff {T : ℝ → Matrix ι ι ℝ}
    {q : ℝ → (ι → ℝ) → (ι → ℝ)} {u : ℝ → ι → ℝ} {t : ℝ}
    (hT : HasDerivAt T (linearPartMatrix (q t) * T t) t) (hTt : IsUnit (T t)) :
    HasDerivAt (fun s ↦ (T s)⁻¹ *ᵥ u s) (removeLinearPart T q t ((T t)⁻¹ *ᵥ u t)) t ↔
      HasDerivAt u (q t (u t)) t := by
  refine ⟨fun hv ↦ ?_, hasDerivAt_inv_mulVec_removeLinearPart hT hTt⟩
  have hu' := hasDerivAt_mulVec_of_removeLinearPart hT hTt hv
  rw [mulVec_inv_mulVec_of_isUnit hTt] at hu'
  exact hu'.congr_of_eventuallyEq ((hT.continuousAt.eventually (Units.isOpen.mem_nhds hTt)).mono
    fun s hs ↦ (mulVec_inv_mulVec_of_isUnit hs (u s)).symm)

/-- **Bidirectional solution equivalence on `I ⊆ ℝ`** for `removeLinearPart`. -/
theorem forall_mem_hasDerivAt_removeLinearPart_iff {T : ℝ → Matrix ι ι ℝ}
    {q : ℝ → (ι → ℝ) → (ι → ℝ)} {u : ℝ → ι → ℝ} {I : Set ℝ}
    (hT : ∀ t ∈ I, HasDerivAt T (linearPartMatrix (q t) * T t) t)
    (hUnit : ∀ t ∈ I, IsUnit (T t)) :
    (∀ t ∈ I, HasDerivAt u (q t (u t)) t) ↔ ∀ t ∈ I, HasDerivAt (fun s ↦ (T s)⁻¹ *ᵥ u s)
      (removeLinearPart T q t ((T t)⁻¹ *ᵥ u t)) t :=
  forall₂_congr fun t ht ↦ (hasDerivAt_inv_mulVec_removeLinearPart_iff (hT t ht) (hUnit t ht)).symm

/-- **Exact algebraic identity between `gaugeTransform` and linear-part removal.** -/
theorem gaugeTransform_inv_mul_eq_of_hasDerivAt {M : Matrix ι ι ℝ} {T A : ℝ → Matrix ι ι ℝ}
    (f : (ι → ℝ) → (ι → ℝ)) {t : ℝ}
    (hT : HasDerivAt T (M * T t) t) (hTt : IsUnit (T t)) (hA : IsGaugeCurve A) (y : ι → ℝ) :
    gaugeTransform (fun s ↦ (T s)⁻¹ * A s) f t y =
      (T t)⁻¹ *ᵥ (gaugeTransform A f t (T t *ᵥ y) - M *ᵥ (T t *ᵥ y)) := by
  have hAt : IsUnit (A t) := hA.isUnit t
  have hprod : HasDerivAt (fun s ↦ (T s)⁻¹ * A s)
      ((-(T t)⁻¹ * (M * T t) * (T t)⁻¹) * A t + (T t)⁻¹ * deriv A t) t :=
    (hasDerivAt_matrix_inv hT hTt).mul (hasDerivAt_of_differentiableAt_tvs (hA.differentiable t))
  have hinv : ((T t)⁻¹ * A t)⁻¹ = (A t)⁻¹ * T t := Matrix.inv_eq_right_inv <| by
    calc ((T t)⁻¹ * A t) * ((A t)⁻¹ * T t) = (T t)⁻¹ * (A t * (A t)⁻¹) * T t := by noncomm_ring
      _ = 1 := by rw [mul_inv_of_isUnit hAt, Matrix.mul_one, inv_mul_of_isUnit hTt]
  rw [gaugeTransform_eq_of_hasDerivAt f hprod y, hinv, gaugeTransform_apply]
  have hlin : (((-(T t)⁻¹ * (M * T t) * (T t)⁻¹) * A t + (T t)⁻¹ * deriv A t) * ((A t)⁻¹ * T t)) =
      (T t)⁻¹ * (deriv A t * (A t)⁻¹) * T t - (T t)⁻¹ * M * T t := by
    calc (((-(T t)⁻¹ * (M * T t) * (T t)⁻¹) * A t + (T t)⁻¹ * deriv A t) * ((A t)⁻¹ * T t))
        = -(T t)⁻¹ * M * (T t * (T t)⁻¹) * (A t * (A t)⁻¹) * T t +
            (T t)⁻¹ * (deriv A t * (A t)⁻¹) * T t := by noncomm_ring
      _ = (T t)⁻¹ * (deriv A t * (A t)⁻¹) * T t - (T t)⁻¹ * M * T t := by
          rw [mul_inv_of_isUnit hTt, mul_inv_of_isUnit hAt]; noncomm_ring
  rw [hlin, Matrix.sub_mulVec, Matrix.mulVec_sub, Matrix.mulVec_add]
  simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]; abel

/-- **Repaired global gauge-transform invariance of `removeLinearPart`.** -/
theorem isGaugeTransform_iff_removeLinearPart {T : ℝ → Matrix ι ι ℝ} {q : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hT : ∀ t, HasDerivAt T (linearPartMatrix (q t) * T t) t) (hUnit : ∀ t, IsUnit (T t)) :
    IsGaugeTransform q ↔ IsGaugeTransform (removeLinearPart T q) := by
  have hT_gc : IsGaugeCurve T := ⟨fun t ↦ (hT t).differentiableAt, hUnit⟩
  refine ⟨fun ⟨A, f, hA, hq_eq⟩ ↦ ⟨fun t ↦ (T t)⁻¹ * A t, f, hT_gc.inv.mul hA,
    funext fun t ↦ funext fun y ↦ by rw [removeLinearPart_apply, congrFun (congrFun hq_eq t) _,
      ← gaugeTransform_inv_mul_eq_of_hasDerivAt f (hT t) (hUnit t) hA y]⟩,
    fun ⟨B_curve, f, hB, hrem_eq⟩ ↦ ?_⟩
  have hA : IsGaugeCurve fun t ↦ T t * B_curve t := hT_gc.mul hB
  have hBA : (fun s ↦ (T s)⁻¹ * (T s * B_curve s)) = B_curve := funext fun s ↦ by
    rw [← Matrix.mul_assoc, inv_mul_of_isUnit (hUnit s), Matrix.one_mul]
  refine ⟨_, f, hA, funext fun t ↦ funext fun x ↦ ?_⟩
  have h1 := hBA.symm ▸ congrFun (congrFun hrem_eq t) ((T t)⁻¹ *ᵥ x)
  rw [gaugeTransform_inv_mul_eq_of_hasDerivAt f (hT t) (hUnit t) hA ((T t)⁻¹ *ᵥ x),
    removeLinearPart_apply, mulVec_inv_mulVec_of_isUnit (hUnit t)] at h1
  have hmul := congrArg (T t *ᵥ ·) h1
  rw [mulVec_inv_mulVec_of_isUnit (hUnit t), mulVec_inv_mulVec_of_isUnit (hUnit t)] at hmul
  exact sub_left_inj.mp hmul

/-- **Repaired local gauge-transform invariance of `removeLinearPart`.** -/
theorem isLocalGaugeTransformAtZero_iff_removeLinearPart {T : ℝ → Matrix ι ι ℝ}
    {q : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hT : ∀ t, HasDerivAt T (linearPartMatrix (q t) * T t) t) (hUnit : ∀ t, IsUnit (T t)) :
    IsLocalGaugeTransformAtZero q ↔ IsLocalGaugeTransformAtZero (removeLinearPart T q) := by
  have hT_gc : IsGaugeCurve T := ⟨fun t ↦ (hT t).differentiableAt, hUnit⟩
  refine ⟨fun ⟨A, f, hA, hf, hq_ev⟩ ↦ ⟨fun t ↦ (T t)⁻¹ * A t, f, hT_gc.inv.mul hA, hf, fun t ↦ ?_⟩,
    fun ⟨B_curve, f, hB, hf, hrem_ev⟩ ↦ ?_⟩
  · filter_upwards [(hq_ev t).comp_tendsto (tendsto_mulVec_zero (T t))] with y hy
    change q t (T t *ᵥ y) = gaugeTransform A f t (T t *ᵥ y) at hy
    rw [removeLinearPart_apply, hy,
      ← gaugeTransform_inv_mul_eq_of_hasDerivAt f (hT t) (hUnit t) hA y]
  · have hA : IsGaugeCurve fun t ↦ T t * B_curve t := hT_gc.mul hB
    have hBA : (fun s ↦ (T s)⁻¹ * (T s * B_curve s)) = B_curve := funext fun s ↦ by
      rw [← Matrix.mul_assoc, inv_mul_of_isUnit (hUnit s), Matrix.one_mul]
    refine ⟨_, f, hA, hf, fun t ↦ ?_⟩
    filter_upwards [(hrem_ev t).comp_tendsto (tendsto_mulVec_zero (T t)⁻¹)] with x hx
    change removeLinearPart T q t ((T t)⁻¹ *ᵥ x) = gaugeTransform B_curve f t ((T t)⁻¹ *ᵥ x) at hx
    rw [← hBA, gaugeTransform_inv_mul_eq_of_hasDerivAt f (hT t) (hUnit t) hA,
      removeLinearPart_apply, mulVec_inv_mulVec_of_isUnit (hUnit t)] at hx
    have hmul := congrArg (T t *ᵥ ·) hx
    rw [mulVec_inv_mulVec_of_isUnit (hUnit t), mulVec_inv_mulVec_of_isUnit (hUnit t)] at hmul
    exact sub_left_inj.mp hmul

/-- Specialization of `isGaugeTransform_iff_removeLinearPart` to `TauCeti.dysonSeriesLeft`. -/
theorem isGaugeTransform_iff_removeLinearPart_dysonSeriesLeft {q : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hC : Continuous fun t ↦ linearPartMatrix (q t)) :
    IsGaugeTransform q ↔ IsGaugeTransform
      (removeLinearPart (TauCeti.dysonSeriesLeft fun t ↦ linearPartMatrix (q t)) q) :=
  isGaugeTransform_iff_removeLinearPart
    (fun t ↦ hasDerivAt_matrix_normed_iff.1 (TauCeti.hasDerivAt_dysonSeriesLeft hC t))
    (fun t ↦ TauCeti.isUnit_dysonSeriesLeft hC t)

/-- Specialization of `isLocalGaugeTransformAtZero_iff_removeLinearPart` to
`TauCeti.dysonSeriesLeft`. -/
theorem isLocalGaugeTransformAtZero_iff_removeLinearPart_dysonSeriesLeft
    {q : ℝ → (ι → ℝ) → (ι → ℝ)} (hC : Continuous fun t ↦ linearPartMatrix (q t)) :
    IsLocalGaugeTransformAtZero q ↔ IsLocalGaugeTransformAtZero
      (removeLinearPart (TauCeti.dysonSeriesLeft fun t ↦ linearPartMatrix (q t)) q) :=
  isLocalGaugeTransformAtZero_iff_removeLinearPart
    (fun t ↦ hasDerivAt_matrix_normed_iff.1 (TauCeti.hasDerivAt_dysonSeriesLeft hC t))
    (fun t ↦ TauCeti.isUnit_dysonSeriesLeft hC t)

end RemoveLinearPart

/-! ### Degree-by-Degree Identification of Gauge Transforms -/

section DegreeByDegree

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Local germ degree-by-degree gauge-transform criterion.** -/
theorem gaugeTransform_eventuallyEq_iff_homogTerm {A : ℝ → Matrix ι ι ℝ}
    {f : (ι → ℝ) → (ι → ℝ)} {q : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hf : AnalyticAt ℝ f 0) (hq : ∀ t, AnalyticAt ℝ (q t) 0) :
    (∀ t, q t =ᶠ[𝓝 0] gaugeTransform A f t) ↔
      (∀ t, q t 0 = A t *ᵥ f 0) ∧
      (∀ t, linearPartMatrix (q t) = deriv A t * (A t)⁻¹ + A t * linearPartMatrix f * (A t)⁻¹) ∧
      (∀ j ≥ 2, ∀ t x, homogTerm (q t) j x = A t *ᵥ homogTerm f j ((A t)⁻¹ *ᵥ x)) := by
  have hall (t : ℝ) :=
    eventuallyEq_nhds_zero_iff_forall_homogTerm_eq (hq t) (analyticAt_gaugeTransform_zero A hf t)
  simp_rw [hall]
  refine ⟨fun h ↦ ⟨fun t ↦ by simpa only [homogTerm_zero, gaugeTransform_apply_zero] using h t 0 0,
    fun t ↦ matrix_eq_of_forall_mulVec_eq fun x ↦ by
      rw [← homogTerm_one_eq_linearPartMatrix, h t 1 x, homogTerm_one_eq_linearPartMatrix,
        linearPartMatrix_gaugeTransform A hf t],
    fun j hj t x ↦ by rw [h t j x, homogTerm_gaugeTransform_of_two_le A hf hj t x]⟩,
    fun ⟨h0, h1, h2⟩ t j x ↦ ?_⟩
  rcases j with _ | _ | k
  · simp only [homogTerm_zero, gaugeTransform_apply_zero, h0 t]
  · rw [homogTerm_one_eq_linearPartMatrix, homogTerm_one_eq_linearPartMatrix,
      linearPartMatrix_gaugeTransform A hf t, h1 t]
  · rw [homogTerm_gaugeTransform_of_two_le A hf (by omega) t x, h2 (k + 2) (by omega) t x]

/-- **Global degree-by-degree gauge-transform criterion.** -/
theorem gaugeTransform_eq_iff_homogTerm {A : ℝ → Matrix ι ι ℝ}
    {f : (ι → ℝ) → (ι → ℝ)} {q : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hf : AnalyticOnNhd ℝ f Set.univ) (hq : ∀ t, AnalyticOnNhd ℝ (q t) Set.univ) :
    q = gaugeTransform A f ↔
      (∀ t, q t 0 = A t *ᵥ f 0) ∧
      (∀ t, linearPartMatrix (q t) = deriv A t * (A t)⁻¹ + A t * linearPartMatrix f * (A t)⁻¹) ∧
      (∀ j ≥ 2, ∀ t x, homogTerm (q t) j x = A t *ᵥ homogTerm f j ((A t)⁻¹ *ᵥ x)) := by
  rw [← gaugeTransform_eventuallyEq_iff_homogTerm (hf 0 (mem_univ 0)) fun t ↦ hq t 0 (mem_univ 0)]
  exact ⟨fun h t ↦ by rw [h], fun h ↦ funext fun t ↦
    (hq t).eq_of_eventuallyEq (analyticOnNhd_gaugeTransform_univ A hf t) (h t)⟩

end DegreeByDegree

/-! ### Linear-Part Differential Equation and Initial-Value Normalization -/

section LinearPartODE

/-- Explicit Dyson-exponential solution of `A' = C A - A B`. -/
theorem hasDerivAt_dysonSeriesLeft_mul_exp {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C : ℝ → Matrix ι ι ℝ} (hC : Continuous C) (A₀ B : Matrix ι ι ℝ) (t : ℝ) :
    let A := fun s ↦ TauCeti.dysonSeriesLeft C s * A₀ * NormedSpace.exp (-s • B)
    HasDerivAt A (C t * A t - A t * B) t := by
  intro A
  have h1 := (hasDerivAt_matrix_normed_iff.1 (TauCeti.hasDerivAt_dysonSeriesLeft hC t)).mul_const A₀
  exact (h1.mul (hasDerivAt_exp_neg_smul_matrix B t)).congr_deriv (by dsimp only [A]; noncomm_ring)

/-- Uniqueness formula `A t = dysonSeriesLeft C t * A 0 * exp (-t • B)` for `A' = C A - A B`. -/
theorem eq_dysonSeriesLeft_mul_exp_of_hasDerivAt {ι : Type*} [Fintype ι] [DecidableEq ι]
    {C A : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ}
    (hC : Continuous C) (hA : ∀ t, HasDerivAt A (C t * A t - A t * B) t) (t : ℝ) :
    A t = TauCeti.dysonSeriesLeft C t * A 0 * NormedSpace.exp (-t • B) := by
  let W : ℝ → Matrix ι ι ℝ := fun s ↦ A s * NormedSpace.exp (s • B)
  have hexp (s : ℝ) : HasDerivAt (fun τ ↦ NormedSpace.exp (τ • B))
      (B * NormedSpace.exp (s • B)) s :=
    hasDerivAt_matrix_normed_iff.1 (hasDerivAt_exp_smul_const' (𝕂 := ℝ) B s)
  have hW (s : ℝ) : @HasDerivAt ℝ _ (Matrix ι ι ℝ)
      Matrix.linftyOpNormedAddCommGroup.toAddCommGroup Matrix.linftyOpNormedSpace.toModule
      (Matrix.linftyOpTopologicalSpace ι ι ℝ) _ W (C s * W s) s :=
    hasDerivAt_matrix_normed_iff.2
      (((hA s).mul (hexp s)).congr_deriv (by dsimp only [W]; noncomm_ring))
  have hW_eq : W t = TauCeti.dysonSeriesLeft C t * A 0 := by
    simpa [W] using TauCeti.eq_dysonSeriesLeft_mul hC hW t
  calc A t = A t * (NormedSpace.exp (t • B) * NormedSpace.exp (-t • B)) := by
          rw [exp_smul_mul_exp_neg_smul, Matrix.mul_one]
    _ = W t * NormedSpace.exp (-t • B) := by dsimp only [W]; noncomm_ring
    _ = TauCeti.dysonSeriesLeft C t * A 0 * NormedSpace.exp (-t • B) := by rw [hW_eq]

/-- **Existence and uniqueness for `A' = C A - A B`, `A 0 = A₀`.** -/
theorem existsUnique_hasDerivAt_mul_sub_mul {ι : Type*} [Fintype ι]
    {C : ℝ → Matrix ι ι ℝ} (hC : Continuous C) (B A₀ : Matrix ι ι ℝ) :
    ∃! A : ℝ → Matrix ι ι ℝ, A 0 = A₀ ∧ ∀ t, HasDerivAt A (C t * A t - A t * B) t := by
  classical
  refine ⟨fun t ↦ TauCeti.dysonSeriesLeft C t * A₀ * NormedSpace.exp (-t • B),
    ⟨by simp, hasDerivAt_dysonSeriesLeft_mul_exp hC A₀ B⟩, fun A ⟨h0, hd⟩ ↦ funext fun t ↦ ?_⟩
  rw [eq_dysonSeriesLeft_mul_exp_of_hasDerivAt hC hd t, h0]

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- **Matrix ODE reformulation of the degree-one gauge condition** along a gauge curve `A`. -/
theorem linearPart_cond_iff_hasDerivAt {A C : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ}
    (hA : IsGaugeCurve A) :
    (∀ t, C t = deriv A t * (A t)⁻¹ + A t * B * (A t)⁻¹) ↔
      ∀ t, HasDerivAt A (C t * A t - A t * B) t := by
  refine ⟨fun h t ↦ ?_, fun h t ↦ ?_⟩
  · have hd := hasDerivAt_of_differentiableAt_tvs (hA.differentiable t)
    have hCA : C t * A t = deriv A t + A t * B := by
      calc C t * A t = (deriv A t * (A t)⁻¹ + A t * B * (A t)⁻¹) * A t := by rw [h t]
        _ = deriv A t * ((A t)⁻¹ * A t) + A t * B * ((A t)⁻¹ * A t) := by noncomm_ring
        _ = deriv A t + A t * B := by rw [inv_mul_of_isUnit (hA.isUnit t)]; noncomm_ring
    exact (eq_sub_of_add_eq hCA.symm) ▸ hd
  · rw [deriv_of_hasDerivAt_tvs (h t)]
    calc C t = C t * (A t * (A t)⁻¹) := by rw [mul_inv_of_isUnit (hA.isUnit t), Matrix.mul_one]
      _ = (C t * A t - A t * B) * (A t)⁻¹ + A t * B * (A t)⁻¹ := by noncomm_ring

/-- Every solution of `A' = C A - A B` (`Continuous C`) with `IsUnit (A 0)` is a gauge curve. -/
theorem isGaugeCurve_of_hasDerivAt_mul_sub_mul {C A : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ}
    (hC : Continuous C) (hA₀ : IsUnit (A 0))
    (hA : ∀ t, HasDerivAt A (C t * A t - A t * B) t) : IsGaugeCurve A :=
  ⟨fun t ↦ (hA t).differentiableAt, fun t ↦ by
    rw [eq_dysonSeriesLeft_mul_exp_of_hasDerivAt hC hA t]
    exact ((TauCeti.isUnit_dysonSeriesLeft hC t).mul hA₀).mul (isUnit_exp_smul_matrix (-t) B)⟩

/-- **Existence of a normalized gauge curve realizing any constant linear part `B`.** -/
theorem exists_isGaugeCurve_linearPart_cond {C : ℝ → Matrix ι ι ℝ} (hC : Continuous C)
    (B : Matrix ι ι ℝ) :
    ∃ A : ℝ → Matrix ι ι ℝ, IsGaugeCurve A ∧ A 0 = 1 ∧
      ∀ t, C t = deriv A t * (A t)⁻¹ + A t * B * (A t)⁻¹ := by
  let A : ℝ → Matrix ι ι ℝ := fun t ↦ TauCeti.dysonSeriesLeft C t * 1 * NormedSpace.exp (-t • B)
  have hA0 : A 0 = 1 := by simp [A]
  have hd := hasDerivAt_dysonSeriesLeft_mul_exp hC 1 B
  have hGC := isGaugeCurve_of_hasDerivAt_mul_sub_mul hC (by simp) hd
  exact ⟨A, hGC, hA0, (linearPart_cond_iff_hasDerivAt hGC).2 hd⟩

/-- **Universal gauge equivalence of homogeneous linear ODEs:** `x' = C(t) x` is a gauge transform
of `x' = B x` for every continuous `C` and constant `B`. -/
theorem exists_isGaugeCurve_linear_eq_gaugeTransform {C : ℝ → Matrix ι ι ℝ} (hC : Continuous C)
    (B : Matrix ι ι ℝ) :
    ∃ A : ℝ → Matrix ι ι ℝ, IsGaugeCurve A ∧
      (fun t x ↦ C t *ᵥ x) = gaugeTransform A (fun x ↦ B *ᵥ x) := by
  obtain ⟨A, hA, _, hcond⟩ := exists_isGaugeCurve_linearPart_cond hC B
  refine ⟨A, hA, funext fun t ↦ funext fun x ↦ ?_⟩
  rw [gaugeTransform_apply, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec, ← Matrix.add_mulVec]
  congr 1; exact (hcond t).trans (by noncomm_ring)

/-- **Initial-derivative determination of `B`** when `IsUnit (A 0)`. -/
theorem deriv_zero_eq_sub_iff {A C : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ} (hA₀ : IsUnit (A 0)) :
    deriv A 0 = C 0 * A 0 - A 0 * B ↔ B = (A 0)⁻¹ * C 0 * A 0 - (A 0)⁻¹ * deriv A 0 := by
  refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
  · calc B = ((A 0)⁻¹ * A 0) * B := by rw [inv_mul_of_isUnit hA₀, Matrix.one_mul]
      _ = (A 0)⁻¹ * C 0 * A 0 - (A 0)⁻¹ * (C 0 * A 0 - A 0 * B) := by noncomm_ring
      _ = (A 0)⁻¹ * C 0 * A 0 - (A 0)⁻¹ * deriv A 0 := by rw [h]
  · calc deriv A 0 = (A 0 * (A 0)⁻¹) * deriv A 0 := by rw [mul_inv_of_isUnit hA₀, Matrix.one_mul]
      _ = (A 0 * (A 0)⁻¹) * C 0 * A 0 -
            A 0 * ((A 0)⁻¹ * C 0 * A 0 - (A 0)⁻¹ * deriv A 0) := by noncomm_ring
      _ = C 0 * A 0 - A 0 * B := by rw [mul_inv_of_isUnit hA₀, Matrix.one_mul, ← h]

/-- **Joint determination of `B` and `A` from `(C, A 0, deriv A 0)`.** -/
theorem eq_of_hasDerivAt_mul_sub_mul_of_eq_zero {C A₁ A₂ : ℝ → Matrix ι ι ℝ}
    {B₁ B₂ : Matrix ι ι ℝ} (hC : Continuous C) (hA₁₀ : IsUnit (A₁ 0))
    (h₁ : ∀ t, HasDerivAt A₁ (C t * A₁ t - A₁ t * B₁) t)
    (h₂ : ∀ t, HasDerivAt A₂ (C t * A₂ t - A₂ t * B₂) t)
    (h0 : A₁ 0 = A₂ 0) (hd0 : deriv A₁ 0 = deriv A₂ 0) : B₁ = B₂ ∧ A₁ = A₂ := by
  have hB₁ := (deriv_zero_eq_sub_iff hA₁₀).1 (deriv_of_hasDerivAt_tvs (h₁ 0))
  have hB₂ := (deriv_zero_eq_sub_iff (h0 ▸ hA₁₀)).1 (deriv_of_hasDerivAt_tvs (h₂ 0))
  have hBeq : B₁ = B₂ := by rw [hB₁, hB₂, h0, hd0]
  exact ⟨hBeq, funext fun t ↦ by rw [eq_dysonSeriesLeft_mul_exp_of_hasDerivAt hC h₁ t,
    eq_dysonSeriesLeft_mul_exp_of_hasDerivAt hC h₂ t, h0, hBeq]⟩

/-- **Initial-value normalization `A_*(s) = A s * (A 0)⁻¹`** of `A' = C A - A B`. -/
theorem hasDerivAt_mul_inv_zero {C A : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ} {t : ℝ}
    (hA₀ : IsUnit (A 0)) (hd : HasDerivAt A (C t * A t - A t * B) t) :
    A 0 * (A 0)⁻¹ = 1 ∧ HasDerivAt (fun s ↦ A s * (A 0)⁻¹)
      (C t * (A t * (A 0)⁻¹) - (A t * (A 0)⁻¹) * (A 0 * B * (A 0)⁻¹)) t :=
  ⟨mul_inv_of_isUnit hA₀, (hd.mul_const (A 0)⁻¹).congr_deriv <| by
    calc (C t * A t - A t * B) * (A 0)⁻¹
        = C t * (A t * (A 0)⁻¹) - A t * ((A 0)⁻¹ * A 0) * B * (A 0)⁻¹ := by
            rw [inv_mul_of_isUnit hA₀]; noncomm_ring
      _ = C t * (A t * (A 0)⁻¹) - (A t * (A 0)⁻¹) * (A 0 * B * (A 0)⁻¹) := by noncomm_ring⟩

/-- Initial derivative `deriv (fun s ↦ A s * (A 0)⁻¹) 0 = C 0 - A 0 * B * (A 0)⁻¹`. -/
theorem deriv_mul_inv_zero_at_zero {C A : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ}
    (hA₀ : IsUnit (A 0)) (hd₀ : HasDerivAt A (C 0 * A 0 - A 0 * B) 0) :
    deriv (fun s ↦ A s * (A 0)⁻¹) 0 = C 0 - A 0 * B * (A 0)⁻¹ := by
  obtain ⟨h1, hd⟩ := hasDerivAt_mul_inv_zero hA₀ hd₀
  rw [deriv_of_hasDerivAt_tvs hd, h1, mul_one, one_mul]

/-- **Gauge-transform invariance under initial-value normalization `A_*(t) = A t * (A 0)⁻¹`.** -/
theorem gaugeTransform_mul_inv_zero {A : ℝ → Matrix ι ι ℝ} (hA : IsGaugeCurve A)
    (f : (ι → ℝ) → (ι → ℝ)) :
    gaugeTransform A f =
      gaugeTransform (fun t ↦ A t * (A 0)⁻¹) (fun x ↦ A 0 *ᵥ f ((A 0)⁻¹ *ᵥ x)) := by
  have hA₀ : IsUnit (A 0) := hA.isUnit 0
  ext t y i
  have hAt : IsUnit (A t) := hA.isUnit t
  have hd := (hasDerivAt_of_differentiableAt_tvs (hA.differentiable t)).mul_const (A 0)⁻¹
  have hinv : (A t * (A 0)⁻¹)⁻¹ = A 0 * (A t)⁻¹ := Matrix.inv_eq_right_inv <| by
    calc (A t * (A 0)⁻¹) * (A 0 * (A t)⁻¹) = A t * ((A 0)⁻¹ * A 0) * (A t)⁻¹ := by noncomm_ring
      _ = 1 := by rw [inv_mul_of_isUnit hA₀, Matrix.mul_one, mul_inv_of_isUnit hAt]
  rw [gaugeTransform_eq_of_hasDerivAt _ hd y, hinv, gaugeTransform_apply]
  have hlin : (deriv A t * (A 0)⁻¹) * (A 0 * (A t)⁻¹) = deriv A t * (A t)⁻¹ := by
    calc (deriv A t * (A 0)⁻¹) * (A 0 * (A t)⁻¹)
        = deriv A t * ((A 0)⁻¹ * A 0) * (A t)⁻¹ := by noncomm_ring
      _ = deriv A t * (A t)⁻¹ := by rw [inv_mul_of_isUnit hA₀, Matrix.mul_one]
  have hvec : (A t * (A 0)⁻¹) *ᵥ (A 0 *ᵥ f ((A 0)⁻¹ *ᵥ ((A 0 * (A t)⁻¹) *ᵥ y))) =
      A t *ᵥ f ((A t)⁻¹ *ᵥ y) := by
    simp only [Matrix.mulVec_mulVec]; rw [Matrix.mul_assoc (A t), inv_mul_of_isUnit hA₀,
      Matrix.mul_one, ← Matrix.mul_assoc (A 0)⁻¹, inv_mul_of_isUnit hA₀, Matrix.one_mul]
  rw [hlin, hvec]

/-- Normalization of `IsGaugeTransform` to gauge curves satisfying `A 0 = 1`. -/
theorem isGaugeTransform_iff_exists_norm_zero {q : ℝ → (ι → ℝ) → (ι → ℝ)} :
    IsGaugeTransform q ↔ ∃ (A : ℝ → Matrix ι ι ℝ) (f : (ι → ℝ) → (ι → ℝ)),
      IsGaugeCurve A ∧ A 0 = 1 ∧ q = gaugeTransform A f := by
  refine ⟨fun ⟨A, f, hA, hq⟩ ↦ ?_, fun ⟨A, f, hA, _, hq⟩ ↦ ⟨A, f, hA, hq⟩⟩
  subst hq
  exact ⟨fun t ↦ A t * (A 0)⁻¹, fun x ↦ A 0 *ᵥ f ((A 0)⁻¹ *ᵥ x),
    hA.mul ⟨differentiable_const _, fun _ ↦ Matrix.isUnit_nonsing_inv_iff.2 (hA.isUnit 0)⟩,
    mul_inv_of_isUnit (hA.isUnit 0), gaugeTransform_mul_inv_zero hA f⟩

/-- Normalization of `IsLocalGaugeTransformAtZero` to gauge curves satisfying `A 0 = 1`. -/
theorem isLocalGaugeTransformAtZero_iff_exists_norm_zero {q : ℝ → (ι → ℝ) → (ι → ℝ)} :
    IsLocalGaugeTransformAtZero q ↔ ∃ (A : ℝ → Matrix ι ι ℝ) (f : (ι → ℝ) → (ι → ℝ)),
      IsGaugeCurve A ∧ A 0 = 1 ∧ AnalyticAt ℝ f 0 ∧ ∀ t, q t =ᶠ[𝓝 0] gaugeTransform A f t := by
  refine ⟨fun ⟨A, f, hA, hf, hq⟩ ↦ ?_, fun ⟨A, f, hA, _, hf, hq⟩ ↦ ⟨A, f, hA, hf, hq⟩⟩
  have hf0 : AnalyticAt ℝ f (mulVecCLM (A 0)⁻¹ 0) := by simpa only [map_zero] using hf
  refine ⟨fun t ↦ A t * (A 0)⁻¹, fun x ↦ A 0 *ᵥ f ((A 0)⁻¹ *ᵥ x),
    hA.mul ⟨differentiable_const _, fun _ ↦ Matrix.isUnit_nonsing_inv_iff.2 (hA.isUnit 0)⟩,
    mul_inv_of_isUnit (hA.isUnit 0),
    (mulVecCLM (A 0)).analyticAt _ |>.comp hf0.compContinuousLinearMap, fun t ↦ ?_⟩
  rw [← gaugeTransform_mul_inv_zero hA f]; exact hq t

end LinearPartODE

/-! ### Determining the Target Field `f` and Intrinsic Gauge-Transform Criteria -/

section IntrinsicCriteria

/-- **Spatial slice analyticity** from joint analyticity of `Function.uncurry q`. -/
theorem analyticOnNhd_apply_of_uncurry {ι : Type*} [Fintype ι] {q : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hq : AnalyticOnNhd ℝ (Function.uncurry q) Set.univ) (t : ℝ) :
    AnalyticOnNhd ℝ (q t) Set.univ :=
  fun x _ ↦ (hq (t, x) (mem_univ _)).comp (analyticAt_const.prod analyticAt_id)

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem analyticOnNhd_of_eq_gaugeTransform_zero
    {A : ℝ → Matrix ι ι ℝ} {f : (ι → ℝ) → (ι → ℝ)} {q : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hA0 : A 0 = 1) (hq0 : AnalyticOnNhd ℝ (q 0) Set.univ) (hq_eq : q = gaugeTransform A f) :
    AnalyticOnNhd ℝ f Set.univ := by
  have hf_eq : f = fun x ↦ q 0 x - deriv A 0 *ᵥ x := funext fun x ↦ by
    have hx := congrFun (congrFun hq_eq 0) x
    rw [gaugeTransform_apply, hA0, matrix_inv_one, Matrix.mul_one, Matrix.one_mulVec,
      Matrix.one_mulVec] at hx
    rw [hx]; abel
  rw [hf_eq]; exact hq0.sub ((mulVecCLM (deriv A 0)).analyticOnNhd Set.univ)

/-- **Evaluation of `f` and `deriv A 0` at `t = 0` (local germ version).** -/
theorem deriv_zero_and_homogTerm_of_eventuallyEq_gaugeTransform
    {A : ℝ → Matrix ι ι ℝ} {f : (ι → ℝ) → (ι → ℝ)} {q : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hA0 : A 0 = 1) (hf : AnalyticAt ℝ f 0) (hq0 : q 0 =ᶠ[𝓝 0] gaugeTransform A f 0) :
    deriv A 0 = linearPartMatrix (q 0) - linearPartMatrix f ∧ q 0 0 = f 0 ∧
      ∀ j ≥ 2, ∀ x, homogTerm (q 0) j x = homogTerm f j x := by
  have hhom (j : ℕ) (x : ι → ℝ) :
      homogTerm (q 0) j x = homogTerm (gaugeTransform A f 0) j x := by
    rw [homogTerm_def, homogTerm_def, (hq0.iteratedFDeriv ℝ j).eq_of_nhds]
  have hq00 : q 0 0 = f 0 := by
    simpa only [homogTerm_zero, gaugeTransform_apply_zero, hA0, Matrix.one_mulVec] using hhom 0 0
  have hlin : linearPartMatrix (q 0) = deriv A 0 + linearPartMatrix f :=
    matrix_eq_of_forall_mulVec_eq fun x ↦ by
      have h1 := hhom 1 x
      rw [homogTerm_one_eq_linearPartMatrix, homogTerm_one_eq_linearPartMatrix,
        linearPartMatrix_gaugeTransform A hf 0, hA0, matrix_inv_one, Matrix.mul_one,
        Matrix.mul_one, Matrix.one_mul] at h1
      exact h1
  refine ⟨eq_sub_of_add_eq hlin.symm, hq00, fun j hj x ↦ ?_⟩
  rw [hhom j x, homogTerm_gaugeTransform_of_two_le A hf hj 0 x, hA0, matrix_inv_one,
    Matrix.one_mulVec, Matrix.one_mulVec]

/-- **Evaluation of `f` and `deriv A 0` at `t = 0` (global version).** -/
theorem deriv_zero_and_homogTerm_of_eq_gaugeTransform
    {A : ℝ → Matrix ι ι ℝ} {f : (ι → ℝ) → (ι → ℝ)} {q : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hA0 : A 0 = 1) (hf : AnalyticAt ℝ f 0) (hq : q = gaugeTransform A f) :
    deriv A 0 = linearPartMatrix (q 0) - linearPartMatrix f ∧ q 0 0 = f 0 ∧
      ∀ j ≥ 2, ∀ x, homogTerm (q 0) j x = homogTerm f j x :=
  deriv_zero_and_homogTerm_of_eventuallyEq_gaugeTransform hA0 hf (by rw [hq])

/-- **Intrinsic global gauge-transform characterization without `f`.** -/
theorem isGaugeTransform_iff_exists_matrix {q : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hC : Continuous fun t ↦ linearPartMatrix (q t)) (hq : ∀ t, AnalyticOnNhd ℝ (q t) Set.univ) :
    IsGaugeTransform q ↔ ∃ (B : Matrix ι ι ℝ) (A : ℝ → Matrix ι ι ℝ),
      (∀ t, HasDerivAt A (linearPartMatrix (q t) * A t - A t * B) t) ∧ A 0 = 1 ∧
      (∀ t, q t 0 = A t *ᵥ q 0 0) ∧
      (∀ j ≥ 2, ∀ t x, homogTerm (q t) j x = A t *ᵥ homogTerm (q 0) j ((A t)⁻¹ *ᵥ x)) := by
  refine ⟨fun hgt ↦ ?_, fun ⟨B, A, hderiv, hA0, hc, hhom⟩ ↦ ?_⟩
  · obtain ⟨A, f, hA, hA0, hq_eq⟩ := isGaugeTransform_iff_exists_norm_zero.1 hgt
    have hf := analyticOnNhd_of_eq_gaugeTransform_zero hA0 (hq 0) hq_eq
    obtain ⟨hc_all, hlin_all, hhom_all⟩ := (gaugeTransform_eq_iff_homogTerm hf hq).1 hq_eq
    obtain ⟨_, hq00, hhom0⟩ :=
      deriv_zero_and_homogTerm_of_eq_gaugeTransform hA0 (hf 0 (mem_univ 0)) hq_eq
    exact ⟨linearPartMatrix f, A, (linearPart_cond_iff_hasDerivAt hA).1 hlin_all, hA0,
      fun t ↦ by rw [hc_all t, hq00], fun j hj t x ↦ by rw [hhom_all j hj t x, hhom0 j hj]⟩
  · have hA := isGaugeCurve_of_hasDerivAt_mul_sub_mul hC (hA0 ▸ isUnit_one) hderiv
    let D : Matrix ι ι ℝ := B - linearPartMatrix (q 0)
    obtain ⟨_, _, hflin, hfhom⟩ := add_mulVec_taylor_spec (hq 0 0 (mem_univ 0)) D
    have hf : AnalyticOnNhd ℝ (fun x ↦ q 0 x + D *ᵥ x) Set.univ :=
      (hq 0).add ((mulVecCLM D).analyticOnNhd Set.univ)
    exact ⟨A, _, hA, (gaugeTransform_eq_iff_homogTerm hf hq).2
      ⟨fun t ↦ by simp only [Matrix.mulVec_zero, add_zero, hc t],
        fun t ↦ by rw [hflin, add_sub_cancel]; exact (linearPart_cond_iff_hasDerivAt hA).2 hderiv t,
        fun j hj t x ↦ by rw [hfhom j hj, hhom j hj t x]⟩⟩

/-- Equivalence of `isGaugeTransform_iff_exists_matrix` with explicit `∀ t, IsUnit (A t)`. -/
theorem isGaugeTransform_iff_exists_matrix_isUnit {q : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hC : Continuous fun t ↦ linearPartMatrix (q t)) (hq : ∀ t, AnalyticOnNhd ℝ (q t) Set.univ) :
    IsGaugeTransform q ↔ ∃ (B : Matrix ι ι ℝ) (A : ℝ → Matrix ι ι ℝ),
      (∀ t, HasDerivAt A (linearPartMatrix (q t) * A t - A t * B) t) ∧ A 0 = 1 ∧
      (∀ t, IsUnit (A t)) ∧ (∀ t, q t 0 = A t *ᵥ q 0 0) ∧
      (∀ j ≥ 2, ∀ t x, homogTerm (q t) j x = A t *ᵥ homogTerm (q 0) j ((A t)⁻¹ *ᵥ x)) := by
  rw [isGaugeTransform_iff_exists_matrix hC hq]
  exact ⟨fun ⟨B, A, hd, h0, hc, hhom⟩ ↦
    ⟨B, A, hd, h0, (isGaugeCurve_of_hasDerivAt_mul_sub_mul hC (h0 ▸ isUnit_one) hd).isUnit,
      hc, hhom⟩, fun ⟨B, A, hd, h0, _, hc, hhom⟩ ↦ ⟨B, A, hd, h0, hc, hhom⟩⟩

/-- **Continuity of `t ↦ linearPartMatrix (q t)`** from joint real-analyticity of `q`. -/
theorem continuous_linearPartMatrix_of_analyticOnNhd {q : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hq : AnalyticOnNhd ℝ (Function.uncurry q) Set.univ) :
    Continuous fun t ↦ linearPartMatrix (q t) := by
  have hc1 : ContDiff ℝ 1 (Function.uncurry q) := hq.contDiff
  have hcont_fd : Continuous fun t : ℝ ↦ fderiv ℝ (Function.uncurry q) (t, 0) :=
    (hc1.continuous_fderiv one_ne_zero).comp (continuous_id.prodMk continuous_const)
  refine continuous_matrix fun i k ↦ ?_
  have hentry : (fun t ↦ linearPartMatrix (q t) i k) =
      fun t ↦ fderiv ℝ (Function.uncurry q) (t, 0) (0, Pi.single k 1) i := funext fun t ↦ by
    have hin : HasFDerivAt (fun x : ι → ℝ ↦ (t, x)) (ContinuousLinearMap.inr ℝ ℝ (ι → ℝ)) 0 :=
      (hasFDerivAt_const (t : ℝ) (0 : ι → ℝ)).prodMk (hasFDerivAt_id (0 : ι → ℝ))
    have hqt : HasFDerivAt (q t)
        ((fderiv ℝ (Function.uncurry q) (t, 0)).comp (ContinuousLinearMap.inr ℝ ℝ (ι → ℝ))) 0 :=
      (hq (t, 0) (mem_univ _)).differentiableAt.hasFDerivAt.comp 0 hin
    have hmul : linearPartMatrix (q t) i k = (linearPartMatrix (q t) *ᵥ Pi.single k 1) i := by
      simp [Matrix.mulVec_single]
    rw [hmul, linearPartMatrix_mulVec, hqt.fderiv]
    simp [ContinuousLinearMap.comp_apply, ContinuousLinearMap.inr_apply]
  rw [hentry]; exact (continuous_apply i).comp (hcont_fd.clm_apply continuous_const)

/-- **One-binder joint-analyticity version of `isGaugeTransform_iff_exists_matrix`.** -/
theorem isGaugeTransform_iff_exists_matrix_of_analyticOnNhd {q : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hq : AnalyticOnNhd ℝ (Function.uncurry q) Set.univ) :
    IsGaugeTransform q ↔ ∃ (B : Matrix ι ι ℝ) (A : ℝ → Matrix ι ι ℝ),
      (∀ t, HasDerivAt A (linearPartMatrix (q t) * A t - A t * B) t) ∧ A 0 = 1 ∧
      (∀ t, q t 0 = A t *ᵥ q 0 0) ∧
      (∀ j ≥ 2, ∀ t x, homogTerm (q t) j x = A t *ᵥ homogTerm (q 0) j ((A t)⁻¹ *ᵥ x)) :=
  isGaugeTransform_iff_exists_matrix
    (continuous_linearPartMatrix_of_analyticOnNhd hq) (analyticOnNhd_apply_of_uncurry hq)

/-- **Intrinsic local gauge-transform characterization at `0` without `f`.** -/
theorem isLocalGaugeTransformAtZero_iff_exists_matrix {q : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hC : Continuous fun t ↦ linearPartMatrix (q t)) (hq : ∀ t, AnalyticAt ℝ (q t) 0) :
    IsLocalGaugeTransformAtZero q ↔ ∃ (B : Matrix ι ι ℝ) (A : ℝ → Matrix ι ι ℝ),
      (∀ t, HasDerivAt A (linearPartMatrix (q t) * A t - A t * B) t) ∧ A 0 = 1 ∧
      (∀ t, q t 0 = A t *ᵥ q 0 0) ∧
      (∀ j ≥ 2, ∀ t x, homogTerm (q t) j x = A t *ᵥ homogTerm (q 0) j ((A t)⁻¹ *ᵥ x)) := by
  refine ⟨fun hloc ↦ ?_, fun ⟨B, A, hderiv, hA0, hc, hhom⟩ ↦ ?_⟩
  · obtain ⟨A, f, hA, hA0, hf, hq_ev⟩ := isLocalGaugeTransformAtZero_iff_exists_norm_zero.1 hloc
    obtain ⟨hc_all, hlin_all, hhom_all⟩ :=
      (gaugeTransform_eventuallyEq_iff_homogTerm hf hq).1 hq_ev
    obtain ⟨_, hq00, hhom0⟩ :=
      deriv_zero_and_homogTerm_of_eventuallyEq_gaugeTransform hA0 hf (hq_ev 0)
    exact ⟨linearPartMatrix f, A, (linearPart_cond_iff_hasDerivAt hA).1 hlin_all, hA0,
      fun t ↦ by rw [hc_all t, hq00], fun j hj t x ↦ by rw [hhom_all j hj t x, hhom0 j hj]⟩
  · have hA := isGaugeCurve_of_hasDerivAt_mul_sub_mul hC (hA0 ▸ isUnit_one) hderiv
    obtain ⟨hf, _, hflin, hfhom⟩ := add_mulVec_taylor_spec (hq 0) (B - linearPartMatrix (q 0))
    exact ⟨A, _, hA, hf, (gaugeTransform_eventuallyEq_iff_homogTerm hf hq).2
      ⟨fun t ↦ by simp only [Matrix.mulVec_zero, add_zero, hc t],
        fun t ↦ by rw [hflin, add_sub_cancel]; exact (linearPart_cond_iff_hasDerivAt hA).2 hderiv t,
        fun j hj t x ↦ by rw [hfhom j hj, hhom j hj t x]⟩⟩

end IntrinsicCriteria

/-! ### Section 4.2 Opening: Vanishing Linear Part and Spatially Constant Systems -/

section VanishingLinearPart

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

private theorem eq_exp_neg_smul_of_hasDerivAt_zero_linear {A : ℝ → Matrix ι ι ℝ} {B : Matrix ι ι ℝ}
    (hA0 : A 0 = 1) (hd : ∀ t, HasDerivAt A (0 * A t - A t * B) t) (t : ℝ) :
    A t = NormedSpace.exp (-t • B) := by
  simpa only [TauCeti.dysonSeriesLeft_const, smul_zero, NormedSpace.exp_zero, hA0, one_mul] using
    eq_dysonSeriesLeft_mul_exp_of_hasDerivAt (C := fun _ ↦ 0) continuous_const hd t

/-- **Normalized local germ gauge-transform criterion for systems with vanishing linear part.** -/
theorem exists_eventuallyEq_gaugeTransform_iff_of_linearPartMatrix_eq_zero
    {A : ℝ → Matrix ι ι ℝ} {q : ℝ → (ι → ℝ) → (ι → ℝ)} (hA : IsGaugeCurve A) (hA0 : A 0 = 1)
    (hC : ∀ t, linearPartMatrix (q t) = 0) (hq : ∀ t, AnalyticAt ℝ (q t) 0) :
    (∃ f, AnalyticAt ℝ f 0 ∧ ∀ t, q t =ᶠ[𝓝 0] gaugeTransform A f t) ↔
      ∃ B : Matrix ι ι ℝ, (∀ t, A t = NormedSpace.exp (-t • B)) ∧
        (∀ t, q t 0 = NormedSpace.exp (-t • B) *ᵥ q 0 0) ∧
        (∀ j ≥ 2, ∀ t x, homogTerm (q t) j x =
          NormedSpace.exp (-t • B) *ᵥ homogTerm (q 0) j (NormedSpace.exp (t • B) *ᵥ x)) := by
  refine ⟨fun ⟨f, hf, hq_ev⟩ ↦ ?_, fun ⟨B, hA_exp, hc, hhom⟩ ↦ ?_⟩
  · obtain ⟨hc_all, hlin_all, hhom_all⟩ :=
      (gaugeTransform_eventuallyEq_iff_homogTerm hf hq).1 hq_ev
    obtain ⟨_, hq00, hhom0⟩ :=
      deriv_zero_and_homogTerm_of_eventuallyEq_gaugeTransform hA0 hf (hq_ev 0)
    have hd := by simpa only [hC] using (linearPart_cond_iff_hasDerivAt hA).1 hlin_all
    have hA_exp := eq_exp_neg_smul_of_hasDerivAt_zero_linear hA0 hd
    exact ⟨linearPartMatrix f, hA_exp, fun t ↦ by rw [hc_all t, hA_exp t, hq00],
      fun j hj t x ↦ by rw [hhom_all j hj t x, hA_exp t, matrix_exp_neg_smul_inv, hhom0 j hj]⟩
  · obtain ⟨hf, _, hflin, hfhom⟩ := add_mulVec_taylor_spec (hq 0) B
    have hdA (t : ℝ) : HasDerivAt A (linearPartMatrix (q t) * A t - A t * B) t := by
      rw [funext hA_exp, hC t, zero_mul, zero_sub]; exact hasDerivAt_exp_neg_smul_matrix B t
    exact ⟨_, hf, (gaugeTransform_eventuallyEq_iff_homogTerm hf hq).2
      ⟨fun t ↦ by simp only [Matrix.mulVec_zero, add_zero, hA_exp t, hc t],
        fun t ↦ by rw [hflin, hC 0, zero_add]; exact (linearPart_cond_iff_hasDerivAt hA).2 hdA t,
        fun j hj t x ↦ by rw [hfhom j hj, hA_exp t, matrix_exp_neg_smul_inv, hhom j hj t x]⟩⟩

/-- **Normalized global gauge-transform criterion for systems with vanishing linear part.** -/
theorem exists_eq_gaugeTransform_iff_of_linearPartMatrix_eq_zero
    {A : ℝ → Matrix ι ι ℝ} {q : ℝ → (ι → ℝ) → (ι → ℝ)} (hA : IsGaugeCurve A) (hA0 : A 0 = 1)
    (hC : ∀ t, linearPartMatrix (q t) = 0) (hq : ∀ t, AnalyticOnNhd ℝ (q t) Set.univ) :
    (∃ f, q = gaugeTransform A f) ↔
      ∃ B : Matrix ι ι ℝ, (∀ t, A t = NormedSpace.exp (-t • B)) ∧
        (∀ t, q t 0 = NormedSpace.exp (-t • B) *ᵥ q 0 0) ∧
        (∀ j ≥ 2, ∀ t x, homogTerm (q t) j x =
          NormedSpace.exp (-t • B) *ᵥ homogTerm (q 0) j (NormedSpace.exp (t • B) *ᵥ x)) := by
  rw [← exists_eventuallyEq_gaugeTransform_iff_of_linearPartMatrix_eq_zero hA hA0 hC
    fun t ↦ hq t 0 (mem_univ 0)]
  refine ⟨fun ⟨f, hq_eq⟩ ↦ ⟨f,
      analyticOnNhd_of_eq_gaugeTransform_zero hA0 (hq 0) hq_eq 0 (mem_univ 0),
      fun t ↦ by rw [hq_eq]⟩, fun ⟨f, hf0, hq_ev⟩ ↦ ?_⟩
  obtain ⟨B, hA_exp, hc, hhom⟩ :=
    (exists_eventuallyEq_gaugeTransform_iff_of_linearPartMatrix_eq_zero hA hA0 hC
      fun t ↦ hq t 0 (mem_univ 0)).1 ⟨f, hf0, hq_ev⟩
  obtain ⟨_, _, hflin, hfhom⟩ := add_mulVec_taylor_spec (hq 0 0 (mem_univ 0)) B
  have hf : AnalyticOnNhd ℝ (fun x ↦ q 0 x + B *ᵥ x) Set.univ :=
    (hq 0).add ((mulVecCLM B).analyticOnNhd Set.univ)
  have hdA (t : ℝ) : HasDerivAt A (linearPartMatrix (q t) * A t - A t * B) t := by
    rw [funext hA_exp, hC t, zero_mul, zero_sub]; exact hasDerivAt_exp_neg_smul_matrix B t
  exact ⟨_, (gaugeTransform_eq_iff_homogTerm hf hq).2
    ⟨fun t ↦ by simp only [Matrix.mulVec_zero, add_zero, hA_exp t, hc t],
      fun t ↦ by rw [hflin, hC 0, zero_add]; exact (linearPart_cond_iff_hasDerivAt hA).2 hdA t,
      fun j hj t x ↦ by rw [hfhom j hj, hA_exp t, matrix_exp_neg_smul_inv, hhom j hj t x]⟩⟩

private theorem exists_matrix_zero_linear_iff {q : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hC : ∀ t, linearPartMatrix (q t) = 0) :
    (∃ (B : Matrix ι ι ℝ) (A : ℝ → Matrix ι ι ℝ),
        (∀ t, HasDerivAt A (linearPartMatrix (q t) * A t - A t * B) t) ∧ A 0 = 1 ∧
        (∀ t, q t 0 = A t *ᵥ q 0 0) ∧
        (∀ j ≥ 2, ∀ t x, homogTerm (q t) j x = A t *ᵥ homogTerm (q 0) j ((A t)⁻¹ *ᵥ x))) ↔
      ∃ B : Matrix ι ι ℝ, (∀ t, q t 0 = NormedSpace.exp (-t • B) *ᵥ q 0 0) ∧
        (∀ j ≥ 2, ∀ t x, homogTerm (q t) j x =
          NormedSpace.exp (-t • B) *ᵥ homogTerm (q 0) j (NormedSpace.exp (t • B) *ᵥ x)) := by
  refine ⟨fun ⟨B, A, hd, hA0, hc, hhom⟩ ↦ ?_, fun ⟨B, hc, hhom⟩ ↦ ?_⟩
  · have hA_exp := eq_exp_neg_smul_of_hasDerivAt_zero_linear hA0 (by simpa only [hC] using hd)
    exact ⟨B, fun t ↦ by rw [hc t, hA_exp t],
      fun j hj t x ↦ by rw [hhom j hj t x, hA_exp t, matrix_exp_neg_smul_inv]⟩
  · refine ⟨B, fun t ↦ NormedSpace.exp (-t • B), fun t ↦ ?_, by simp, hc,
      fun j hj t x ↦ by rw [matrix_exp_neg_smul_inv, hhom j hj t x]⟩
    rw [hC t, zero_mul, zero_sub]; exact hasDerivAt_exp_neg_smul_matrix B t

/-- **Unnormalized global gauge-transform criterion for systems with vanishing linear part.** -/
theorem isGaugeTransform_iff_of_linearPartMatrix_eq_zero {q : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hC : ∀ t, linearPartMatrix (q t) = 0) (hq : ∀ t, AnalyticOnNhd ℝ (q t) Set.univ) :
    IsGaugeTransform q ↔ ∃ B : Matrix ι ι ℝ, (∀ t, q t 0 = NormedSpace.exp (-t • B) *ᵥ q 0 0) ∧
      (∀ j ≥ 2, ∀ t x, homogTerm (q t) j x =
        NormedSpace.exp (-t • B) *ᵥ homogTerm (q 0) j (NormedSpace.exp (t • B) *ᵥ x)) :=
  (isGaugeTransform_iff_exists_matrix (by simpa only [funext hC] using continuous_const) hq).trans
    (exists_matrix_zero_linear_iff hC)

/-- **Unnormalized local gauge-transform criterion for systems with vanishing linear part.** -/
theorem isLocalGaugeTransformAtZero_iff_of_linearPartMatrix_eq_zero {q : ℝ → (ι → ℝ) → (ι → ℝ)}
    (hC : ∀ t, linearPartMatrix (q t) = 0) (hq : ∀ t, AnalyticAt ℝ (q t) 0) :
    IsLocalGaugeTransformAtZero q ↔ ∃ B : Matrix ι ι ℝ,
      (∀ t, q t 0 = NormedSpace.exp (-t • B) *ᵥ q 0 0) ∧
      (∀ j ≥ 2, ∀ t x, homogTerm (q t) j x =
        NormedSpace.exp (-t • B) *ᵥ homogTerm (q 0) j (NormedSpace.exp (t • B) *ᵥ x)) :=
  (isLocalGaugeTransformAtZero_iff_exists_matrix
    (by simpa only [funext hC] using continuous_const) hq).trans (exists_matrix_zero_linear_iff hC)

/-- **Characterization of spatially constant global gauge transforms** (zero regularity needed). -/
theorem isGaugeTransform_const_space_iff (c : ℝ → ι → ℝ) :
    IsGaugeTransform (fun t _ ↦ c t) ↔
      ∃ (B : Matrix ι ι ℝ) (b : ι → ℝ), ∀ t, c t = NormedSpace.exp (-t • B) *ᵥ b := by
  rw [isGaugeTransform_iff_of_linearPartMatrix_eq_zero
    (fun t ↦ linearPartMatrix_const (c t)) (fun _ _ _ ↦ analyticAt_const)]
  exact ⟨fun ⟨B, hc, _⟩ ↦ ⟨B, c 0, hc⟩, fun ⟨B, b, hc⟩ ↦
    ⟨B, fun t ↦ by rw [show c 0 = b by simpa using hc 0, hc t],
      fun j _ _ _ ↦ by simp [homogTerm_const_of_pos _ (by omega : 0 < j)]⟩⟩

/-- **Characterization of spatially constant local gauge transforms at zero.** -/
theorem isLocalGaugeTransformAtZero_const_space_iff (c : ℝ → ι → ℝ) :
    IsLocalGaugeTransformAtZero (fun t _ ↦ c t) ↔
      ∃ (B : Matrix ι ι ℝ) (b : ι → ℝ), ∀ t, c t = NormedSpace.exp (-t • B) *ᵥ b := by
  rw [isLocalGaugeTransformAtZero_iff_of_linearPartMatrix_eq_zero
    (fun t ↦ linearPartMatrix_const (c t)) (fun _ ↦ analyticAt_const)]
  exact ⟨fun ⟨B, hc, _⟩ ↦ ⟨B, c 0, hc⟩, fun ⟨B, b, hc⟩ ↦
    ⟨B, fun t ↦ by rw [show c 0 = b by simpa using hc 0, hc t],
      fun j _ _ _ ↦ by simp [homogTerm_const_of_pos _ (by omega : 0 < j)]⟩⟩

private theorem not_exists_exp_smul_eq_exp_sq :
    ¬ ∃ (B : Matrix (Fin 2) (Fin 2) ℝ) (b : Fin 2 → ℝ),
        ∀ t : ℝ, ![(Real.exp (t ^ 2) : ℝ), 0] = NormedSpace.exp (-t • B) *ᵥ b := by
  rintro ⟨B, b, hc⟩; have hb : b = ![1, 0] := by simpa using (hc 0).symm
  subst hb; set t : ℝ := ‖B‖ + 1
  have ht_pos : 0 < t := by positivity
  have h0 : Real.exp (t ^ 2) = (NormedSpace.exp (-t • B)) 0 0 := by
    simpa [Matrix.mulVec, dotProduct, Fin.sum_univ_two] using congrFun (hc t) 0
  have hexp_le : Real.exp (t ^ 2) ≤ Real.exp (‖B‖ * t) := by
    calc Real.exp (t ^ 2) = |(NormedSpace.exp (-t • B)) 0 0| := by
            rw [← h0, abs_of_pos (Real.exp_pos _)]
      _ ≤ ‖NormedSpace.exp (-t • B)‖ :=
          Matrix.norm_apply_le_linfty_opNorm (NormedSpace.exp (-t • B)) 0 0
      _ ≤ Real.exp (‖B‖ * ‖-t‖) := TauCeti.norm_exp_smul_le (by simp) B (-t)
      _ = Real.exp (‖B‖ * t) := by rw [norm_neg, Real.norm_of_nonneg ht_pos.le]
  nlinarith [Real.exp_le_exp.mp hexp_le, norm_nonneg B]

/-- **Explicit non-gauge-transform spatially constant system:** `x' = (exp (t ^ 2), 0)`. -/
theorem not_isGaugeTransform_exp_sq :
    ¬ IsGaugeTransform (fun t (_ : Fin 2 → ℝ) ↦ ![Real.exp (t ^ 2), 0]) :=
  isGaugeTransform_const_space_iff _ |>.not.mpr not_exists_exp_smul_eq_exp_sq

/-- The planar system `x' = (exp (t ^ 2), 0)` is not even a local gauge transform at zero. -/
theorem not_isLocalGaugeTransformAtZero_exp_sq :
    ¬ IsLocalGaugeTransformAtZero (fun t (_ : Fin 2 → ℝ) ↦ ![Real.exp (t ^ 2), 0]) :=
  isLocalGaugeTransformAtZero_const_space_iff _ |>.not.mpr not_exists_exp_smul_eq_exp_sq

end VanishingLinearPart

/-! ### Source Discrepancy Counterexamples for Unscaled Linear-Part Removal -/

section LinearPartRemovalDiscrepancy

/-- The unscaled linear-part-removed vector field printed on line 310 of `arXiv:2506.07189`. -/
noncomputable def removeLinearPartDisplayed {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ℝ → Matrix ι ι ℝ) (q : ℝ → (ι → ℝ) → (ι → ℝ)) (t : ℝ) (y : ι → ℝ) : ι → ℝ :=
  q t 0 + (T t)⁻¹ *ᵥ (q t (T t *ᵥ y) - q t 0 - linearPartMatrix (q t) *ᵥ (T t *ᵥ y))

/-- Function-level unfolding of `removeLinearPartDisplayed`. -/
theorem removeLinearPartDisplayed_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ℝ → Matrix ι ι ℝ) (q : ℝ → (ι → ℝ) → (ι → ℝ)) :
    removeLinearPartDisplayed T q = fun t y ↦
      q t 0 + (T t)⁻¹ *ᵥ (q t (T t *ᵥ y) - q t 0 - linearPartMatrix (q t) *ᵥ (T t *ᵥ y)) := rfl

/-- Pointwise evaluation of `removeLinearPartDisplayed`. -/
@[simp, grind =]
theorem removeLinearPartDisplayed_apply {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ℝ → Matrix ι ι ℝ) (q : ℝ → (ι → ℝ) → (ι → ℝ)) (t : ℝ) (y : ι → ℝ) :
    removeLinearPartDisplayed T q t y =
      q t 0 + (T t)⁻¹ *ᵥ (q t (T t *ᵥ y) - q t 0 - linearPartMatrix (q t) *ᵥ (T t *ᵥ y)) := rfl

/-- Ball expansion `q t 0 + ∑' j, (T t)⁻¹ *ᵥ homogTerm (q t) (j + 2) (T t *ᵥ y)` of
`removeLinearPartDisplayed`. -/
theorem exists_eball_removeLinearPartDisplayed_eq_add_tsum {ι : Type*} [Fintype ι] [DecidableEq ι]
    (T : ℝ → Matrix ι ι ℝ) {q : ℝ → (ι → ℝ) → (ι → ℝ)} {t : ℝ} (hq : AnalyticAt ℝ (q t) 0) :
    ∃ r : ℝ≥0∞, 0 < r ∧ ∀ y ∈ Metric.eball (0 : ι → ℝ) r,
      Summable (fun j : ℕ ↦ (T t)⁻¹ *ᵥ homogTerm (q t) (j + 2) (T t *ᵥ y)) ∧
        removeLinearPartDisplayed T q t y =
          q t 0 + ∑' j : ℕ, (T t)⁻¹ *ᵥ homogTerm (q t) (j + 2) (T t *ᵥ y) := by
  obtain ⟨r, hr, hball⟩ := exists_eball_removeLinearPart_eq_add_tsum T hq
  refine ⟨r, hr, fun y hy ↦ ⟨(hball y hy).1, ?_⟩⟩
  have hrel : removeLinearPartDisplayed T q t y =
      q t 0 + (removeLinearPart T q t y - (T t)⁻¹ *ᵥ q t 0) := by
    simp only [removeLinearPartDisplayed_apply, removeLinearPart_apply, Matrix.mulVec_sub]; abel
  rw [hrel, (hball y hy).2, add_sub_cancel_left]

/-- Globally real-analytic planar counterexample `q(t, x) = ![exp (t ^ 2), 0] + (2 * t) • x`. -/
noncomputable def linRemoveCounterexampleQ (t : ℝ) (x : Fin 2 → ℝ) : Fin 2 → ℝ :=
  ![Real.exp (t ^ 2), 0] + (2 * t) • x

/-- Function-level unfolding of `linRemoveCounterexampleQ`. -/
theorem linRemoveCounterexampleQ_def :
    linRemoveCounterexampleQ = fun t x ↦ ![Real.exp (t ^ 2), 0] + (2 * t) • x := rfl

/-- Pointwise evaluation of `linRemoveCounterexampleQ`. -/
@[simp, grind =] theorem linRemoveCounterexampleQ_apply (t : ℝ) (x : Fin 2 → ℝ) :
    linRemoveCounterexampleQ t x = ![Real.exp (t ^ 2), 0] + (2 * t) • x := rfl

/-- Fundamental matrix `T(t) = exp (t ^ 2) • 1` for `linRemoveCounterexampleQ`. -/
noncomputable def linRemoveCounterexampleT (t : ℝ) : Matrix (Fin 2) (Fin 2) ℝ :=
  Real.exp (t ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ)

/-- Function-level unfolding of `linRemoveCounterexampleT`. -/
theorem linRemoveCounterexampleT_def :
    linRemoveCounterexampleT = fun t ↦ Real.exp (t ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Pointwise evaluation of `linRemoveCounterexampleT`. -/
@[simp, grind =] theorem linRemoveCounterexampleT_apply (t : ℝ) :
    linRemoveCounterexampleT t = Real.exp (t ^ 2) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := rfl

/-- Global trajectory `u(t) = ![t * exp (t ^ 2), 0]` solving `u' = linRemoveCounterexampleQ t u`. -/
noncomputable def linRemoveCounterexampleU (t : ℝ) : Fin 2 → ℝ := ![t * Real.exp (t ^ 2), 0]

/-- Function-level unfolding of `linRemoveCounterexampleU`. -/
theorem linRemoveCounterexampleU_def :
    linRemoveCounterexampleU = fun t ↦ ![t * Real.exp (t ^ 2), 0] := rfl

/-- Pointwise evaluation of `linRemoveCounterexampleU`. -/
@[simp, grind =] theorem linRemoveCounterexampleU_apply (t : ℝ) :
    linRemoveCounterexampleU t = ![t * Real.exp (t ^ 2), 0] := rfl

/-- The linear-part matrix of `linRemoveCounterexampleQ t` is `(2 * t) • 1`. -/
@[simp] theorem linearPartMatrix_linRemoveCounterexampleQ (t : ℝ) :
    linearPartMatrix (linRemoveCounterexampleQ t) = (2 * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  have heq : linRemoveCounterexampleQ t = (fun _ : Fin 2 → ℝ ↦ ![Real.exp (t ^ 2), 0]) +
      ⇑(mulVecCLM ((2 * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ))) := by
    ext x i; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]
  rw [heq]; refine matrix_eq_of_forall_mulVec_eq fun x ↦ ?_
  have hd := (hasFDerivAt_const (![Real.exp (t ^ 2), 0] : Fin 2 → ℝ) (0 : Fin 2 → ℝ)).add
    (mulVecCLM ((2 * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ))).hasFDerivAt
  rw [linearPartMatrix_mulVec, hd.fderiv]; simp

private theorem hasDerivAt_linRemoveCounterexampleT (t : ℝ) : HasDerivAt linRemoveCounterexampleT
    ((2 * t * Real.exp (t ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) t :=
  have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
  (hasDerivAt_matrix_normed_iff.1
    (hsq.exp.smul_const (1 : Matrix (Fin 2) (Fin 2) ℝ))).congr_deriv (by rw [mul_comm])

private theorem linRemoveCounterexampleT_inv (t : ℝ) :
    (linRemoveCounterexampleT t)⁻¹ = Real.exp (-(t ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ) :=
  Matrix.inv_eq_right_inv <| by
    rw [linRemoveCounterexampleT_apply, smul_mul_smul_comm, mul_one, ← Real.exp_add]; simp

/-- `linRemoveCounterexampleQ` is the gauge transform of `_ ↦ ![1, 0]` by
`linRemoveCounterexampleT`. -/
theorem linRemoveCounterexampleQ_eq_gaugeTransform :
    linRemoveCounterexampleQ = gaugeTransform linRemoveCounterexampleT (fun _ ↦ ![1, 0]) := by
  ext t x i
  rw [gaugeTransform_eq_of_hasDerivAt _ (hasDerivAt_linRemoveCounterexampleT t) x,
    linRemoveCounterexampleT_inv, linRemoveCounterexampleT_apply, linRemoveCounterexampleQ_apply]
  have hprod : ((2 * t * Real.exp (t ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *
      (Real.exp (-(t ^ 2)) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) = (2 * t) • 1 := by
    rw [smul_mul_smul_comm, mul_one, mul_assoc, ← Real.exp_add, add_neg_cancel, Real.exp_zero,
      mul_one]
  rw [hprod]; fin_cases i <;> simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two, add_comm]

/-- **Standing-assumption verification for `linRemoveCounterexampleQ`.** -/
theorem linRemoveCounterexample_assumptions :
    AnalyticOnNhd ℝ (Function.uncurry linRemoveCounterexampleQ) Set.univ ∧
      IsGaugeTransform linRemoveCounterexampleQ ∧
      IsLocalGaugeTransformAtZero linRemoveCounterexampleQ ∧ linRemoveCounterexampleT 0 = 1 ∧
      (∀ t, HasDerivAt linRemoveCounterexampleT
        (linearPartMatrix (linRemoveCounterexampleQ t) * linRemoveCounterexampleT t) t) ∧
      (∀ t, HasDerivAt linRemoveCounterexampleU
        (linRemoveCounterexampleQ t (linRemoveCounterexampleU t)) t) := by
  have hGC : IsGaugeCurve linRemoveCounterexampleT :=
    ⟨fun t ↦ (hasDerivAt_linRemoveCounterexampleT t).differentiableAt, fun t ↦
      ⟨⟨_, Real.exp (-(t ^ 2)) • 1,
        by rw [smul_mul_smul_comm, mul_one, ← Real.exp_add]; simp,
        by rw [smul_mul_smul_comm, mul_one, ← Real.exp_add]; simp⟩, rfl⟩⟩
  refine ⟨fun p _ ↦ ?_, ⟨linRemoveCounterexampleT, fun _ ↦ ![1, 0], hGC,
      linRemoveCounterexampleQ_eq_gaugeTransform⟩,
    ⟨linRemoveCounterexampleT, fun _ ↦ ![1, 0], hGC, analyticAt_const,
      fun t ↦ by rw [linRemoveCounterexampleQ_eq_gaugeTransform]⟩,
    by simp [linRemoveCounterexampleT_apply], fun t ↦ ?_, fun t ↦ ?_⟩
  · have hfst : AnalyticAt ℝ (fun z : ℝ × (Fin 2 → ℝ) ↦ z.1) p := analyticAt_fst
    have h2 : AnalyticAt ℝ (fun z : ℝ × (Fin 2 → ℝ) ↦ (2 : ℝ) * z.1) p :=
      analyticAt_const.mul hfst
    have he0 : AnalyticAt ℝ (fun _ : ℝ × (Fin 2 → ℝ) ↦ (![1, 0] : Fin 2 → ℝ)) p :=
      analyticAt_const
    have hsum := (((hfst.mul hfst).rexp).smul he0).add (h2.smul analyticAt_snd)
    have heq : Function.uncurry linRemoveCounterexampleQ =
        ((fun z : ℝ × (Fin 2 → ℝ) ↦ Real.exp (z.1 * z.1) • (![1, 0] : Fin 2 → ℝ)) +
          fun z : ℝ × (Fin 2 → ℝ) ↦ ((2 : ℝ) * z.1) • z.2) := by
      ext ⟨s, x⟩ i; fin_cases i <;> simp [linRemoveCounterexampleQ_apply, sq]
    exact heq ▸ hsum
  · refine (hasDerivAt_linRemoveCounterexampleT t).congr_deriv ?_
    rw [linearPartMatrix_linRemoveCounterexampleQ, linRemoveCounterexampleT_apply,
      smul_mul_smul_comm, mul_one]
  · rw [hasDerivAt_pi]; intro i; fin_cases i
    · have hsq : HasDerivAt (fun s : ℝ ↦ s ^ 2) (2 * t) t := by simpa using hasDerivAt_pow 2 t
      refine ((hasDerivAt_id t).mul hsq.exp).congr_deriv ?_
      simp [linRemoveCounterexampleQ_apply, linRemoveCounterexampleU_apply]; ring
    · simpa [linRemoveCounterexampleQ_apply, linRemoveCounterexampleU_apply] using
        hasDerivAt_const t (0 : ℝ)

/-- On `linRemoveCounterexampleQ`, `removeLinearPartDisplayed` equals `![exp (t ^ 2), 0]`. -/
@[simp]
theorem removeLinearPartDisplayed_linRemoveCounterexampleQ :
    removeLinearPartDisplayed linRemoveCounterexampleT linRemoveCounterexampleQ =
      fun t _ ↦ ![Real.exp (t ^ 2), 0] := by
  ext t y i; rw [removeLinearPartDisplayed_apply, linRemoveCounterexampleQ_apply,
    linearPartMatrix_linRemoveCounterexampleQ]
  have hlin : ((2 * t) • (1 : Matrix (Fin 2) (Fin 2) ℝ)) *ᵥ (linRemoveCounterexampleT t *ᵥ y) =
      (2 * t) • (linRemoveCounterexampleT t *ᵥ y) := by simp [Matrix.smul_mulVec]
  rw [hlin]; simp [show ![0, 0] = (0 : Fin 2 → ℝ) from by ext k; fin_cases k <;> rfl]

/-- **Counterexample to `v(t) = T(t) u(t)` under `removeLinearPartDisplayed` at `t = 1`.** -/
theorem not_hasDerivAt_mulVec_removeLinearPartDisplayed :
    ¬ HasDerivAt (fun t ↦ linRemoveCounterexampleT t *ᵥ linRemoveCounterexampleU t)
        (removeLinearPartDisplayed linRemoveCounterexampleT linRemoveCounterexampleQ 1
          (linRemoveCounterexampleT 1 *ᵥ linRemoveCounterexampleU 1)) 1 := by
  intro h; have hpi := (hasDerivAt_pi.1 h) 0
  rw [removeLinearPartDisplayed_linRemoveCounterexampleQ] at hpi
  have h0 : HasDerivAt (fun t ↦ (linRemoveCounterexampleT t *ᵥ linRemoveCounterexampleU t) 0)
      (Real.exp 1) 1 := by simpa using hpi
  have hfun : (fun t ↦ (linRemoveCounterexampleT t *ᵥ linRemoveCounterexampleU t) 0) =
      fun t ↦ t * Real.exp (2 * t ^ 2) := funext fun t ↦ by
    simp only [linRemoveCounterexampleT_apply, linRemoveCounterexampleU_apply, Matrix.mulVec,
      dotProduct, Fin.sum_univ_two, Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one,
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero]
    rw [← mul_assoc, mul_comm (Real.exp (t ^ 2)) t, mul_assoc, ← Real.exp_add, ← two_mul]
  rw [hfun] at h0
  have h2 : HasDerivAt (fun s : ℝ ↦ 2 * s ^ 2) (2 * (2 * (1 : ℝ))) 1 := by
    simpa using (hasDerivAt_pow 2 (1 : ℝ)).const_mul 2
  have htrue : HasDerivAt (fun t : ℝ ↦ t * Real.exp (2 * t ^ 2)) (5 * Real.exp 2) 1 :=
    ((hasDerivAt_id 1).mul h2.exp).congr_deriv (by norm_num; ring)
  linarith [htrue.unique h0, Real.exp_pos 1, Real.exp_lt_exp.mpr (by norm_num : (1 : ℝ) < 2)]

/-- **Counterexample to `v(t) = T(t)⁻¹ u(t)` under `removeLinearPartDisplayed` at `t = 1`.** -/
theorem not_hasDerivAt_inv_mulVec_removeLinearPartDisplayed :
    ¬ HasDerivAt (fun t ↦ (linRemoveCounterexampleT t)⁻¹ *ᵥ linRemoveCounterexampleU t)
        (removeLinearPartDisplayed linRemoveCounterexampleT linRemoveCounterexampleQ 1
          ((linRemoveCounterexampleT 1)⁻¹ *ᵥ linRemoveCounterexampleU 1)) 1 := by
  intro h; have hpi := (hasDerivAt_pi.1 h) 0
  rw [removeLinearPartDisplayed_linRemoveCounterexampleQ] at hpi
  have h0 : HasDerivAt (fun t ↦ ((linRemoveCounterexampleT t)⁻¹ *ᵥ linRemoveCounterexampleU t) 0)
      (Real.exp 1) 1 := by simpa using hpi
  have hfun : (fun t ↦ ((linRemoveCounterexampleT t)⁻¹ *ᵥ linRemoveCounterexampleU t) 0) = id :=
    funext fun t ↦ by
      rw [linRemoveCounterexampleT_inv]
      simp only [linRemoveCounterexampleU_apply, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.smul_apply, Matrix.one_apply_eq, smul_eq_mul, mul_one, Matrix.cons_val_zero,
        Matrix.cons_val_one, Matrix.cons_val_fin_one, mul_zero, add_zero, id_eq]
      rw [mul_left_comm, ← Real.exp_add, neg_add_cancel, Real.exp_zero, mul_one]
  rw [hfun] at h0; linarith [(hasDerivAt_id 1).unique h0, show (1 : ℝ) < Real.exp 1 by simp]

/-- **Global gauge-transform counterexample to `removeLinearPartDisplayed`.** -/
theorem not_isGaugeTransform_removeLinearPartDisplayed :
    ¬ IsGaugeTransform
      (removeLinearPartDisplayed linRemoveCounterexampleT linRemoveCounterexampleQ) := by
  rw [removeLinearPartDisplayed_linRemoveCounterexampleQ]; exact not_isGaugeTransform_exp_sq

/-- **Local gauge-transform counterexample to `removeLinearPartDisplayed`.** -/
theorem not_isLocalGaugeTransformAtZero_removeLinearPartDisplayed :
    ¬ IsLocalGaugeTransformAtZero
      (removeLinearPartDisplayed linRemoveCounterexampleT linRemoveCounterexampleQ) := by
  rw [removeLinearPartDisplayed_linRemoveCounterexampleQ]
  exact not_isLocalGaugeTransformAtZero_exp_sq

end LinearPartRemovalDiscrepancy
end Papers.arxiv_2506_07189
