module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuntao Lu, Yunxin Zhang, "Approximation
   Error of the Burst Approximation for a Stochastic Gene Expression Model", arXiv:2509.09122
   (v3), https://arxiv.org/abs/2509.09122. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/


public import Papers.arxiv_2509_09122.BurstModel

import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Analysis.SpecificLimits.Normed

/-!
# Translational Burst Approximation Error Bounds

Formalization of Section 4 (`\label{sec7}`, Eq. `\eqref{accuracy}`) and Appendix D of Yuntao Lu
and Yunxin Zhang, *Approximation Error of the Burst Approximation for a Stochastic Gene Expression
Model* (`arXiv:2509.09122v3`), proved under standard Lean axioms:

1. **Resolvent identities and unconditional error bounds
   (`inv_smul_one_sub_generator_sub_inv_smul_one`,
   `linfty_opNorm_inv_smul_one_sub_generator_sub_le`, `resolvent_sub_resolvent_eq`,
   `coarseBinomialMoment_zero_two_sub_burst_eq`,
   `burst_second_moment_error_bound_unconditional`, `burst_second_moment_error_bound_sharp`,
   `burst_second_moment_error_bound`, `burst_variance_error_bound`)**: unconditional proof of
   Eq. `\eqref{accuracy}` and the protein variance bound for all `u, δ > 0`, `v ≥ 0`.
2. **Appendix D intermediate-step note (`appendixD_resolvent_diff_printed_bound_counterexample`)**:
   refutation of the printed intermediate inequality `‖(u I - D)⁻¹ - u⁻¹ I‖_∞ ≤ u⁻¹ ‖D‖_∞`
   (`main.tex`, lines 459–460) for `u < 1`, alongside the corrected
   estimate `≤ u⁻² ‖D‖_∞`.

## Main declarations

* `Papers.arxiv_2509_09122.linfty_opNorm_inv_smul_one_sub_generator_sub_le`,
  `Papers.arxiv_2509_09122.appendixD_resolvent_diff_printed_bound_counterexample`,
  `Papers.arxiv_2509_09122.coarseBinomialMoment_zero_two_sub_burst_eq`,
  `Papers.arxiv_2509_09122.burst_second_moment_error_bound_unconditional`,
  `Papers.arxiv_2509_09122.burst_second_moment_error_bound_sharp`,
  `Papers.arxiv_2509_09122.burst_second_moment_error_bound`,
  `Papers.arxiv_2509_09122.burst_variance_error_bound`

## Formalization notes

* `main.tex` (`arXiv:2509.09122v3`, lines 459–460, Appendix D):
  the intermediate estimate for `‖(u I - D)⁻¹ - u⁻¹ I‖_∞` omits a factor of `u⁻¹` when
  simplifying `I - u⁻¹ (u I - D) = u⁻¹ D`, printing `≤ u⁻¹ ‖D‖_∞` instead of `≤ u⁻² ‖D‖_∞`
  (`appendixD_resolvent_diff_printed_bound_counterexample`; see
  `linfty_opNorm_inv_smul_one_sub_generator_sub_le`,
  `burst_second_moment_error_bound_unconditional`, and `Papers/arxiv_2509_09122/README.md`).
-/

@[expose] public section

open Finset
open scoped BigOperators Matrix Matrix.Norms.Operator

namespace Papers.arxiv_2509_09122

section BurstApproximationBounds

variable {S : Type*} [Fintype S] [DecidableEq S]

/-! ### Section 4 & Appendix D: Unconditional second-order error bound and `O(u⁻²)` decay -/

/-- Resolvent perturbation identity `(u I - D)⁻¹ - u⁻¹ I = u⁻¹ (u I - D)⁻¹ D` (Appendix D). -/
theorem inv_smul_one_sub_generator_sub_inv_smul_one (R : GeneExpressionRates S) :
    (R.u • (1 : Matrix S S ℝ) - R.D)⁻¹ - R.u⁻¹ • (1 : Matrix S S ℝ) =
      R.u⁻¹ • ((R.u • (1 : Matrix S S ℝ) - R.D)⁻¹ * R.D) := by
  set M := R.u • (1 : Matrix S S ℝ) - R.D
  have hdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det _).mp (isUnit_smul_one_sub_generator R R.u_pos)
  have hM : (1 : Matrix S S ℝ) - R.u⁻¹ • M = R.u⁻¹ • R.D := by
    simp only [M, smul_sub, smul_smul, inv_mul_cancel₀ R.u_pos.ne', one_smul,
      sub_sub_cancel]
  calc M⁻¹ - R.u⁻¹ • (1 : Matrix S S ℝ)
      = M⁻¹ * 1 - M⁻¹ * (R.u⁻¹ • M) := by
          rw [Matrix.mul_one, Matrix.mul_smul, Matrix.nonsing_inv_mul M hdet]
    _ = M⁻¹ * (1 - R.u⁻¹ • M) := (Matrix.mul_sub _ _ _).symm
    _ = R.u⁻¹ • (M⁻¹ * R.D) := by rw [hM, Matrix.mul_smul]

/-- `ℓ_∞` operator-norm bound `‖(u I - D)⁻¹ - u⁻¹ I‖_∞ ≤ u⁻² ‖D‖_∞` (Appendix D). -/
theorem linfty_opNorm_inv_smul_one_sub_generator_sub_le (R : GeneExpressionRates S) :
    ‖(R.u • (1 : Matrix S S ℝ) - R.D)⁻¹ - R.u⁻¹ • (1 : Matrix S S ℝ)‖ ≤
      R.u⁻¹ ^ 2 * ‖R.D‖ := by
  rw [inv_smul_one_sub_generator_sub_inv_smul_one, norm_smul, Real.norm_eq_abs,
    abs_of_pos (inv_pos.mpr R.u_pos)]
  calc R.u⁻¹ * ‖(R.u • (1 : Matrix S S ℝ) - R.D)⁻¹ * R.D‖
      ≤ R.u⁻¹ * (‖(R.u • (1 : Matrix S S ℝ) - R.D)⁻¹‖ * ‖R.D‖) :=
        mul_le_mul_of_nonneg_left (norm_mul_le _ _) (inv_pos.mpr R.u_pos).le
    _ ≤ R.u⁻¹ * (R.u⁻¹ * ‖R.D‖) :=
        mul_le_mul_of_nonneg_left
          (mul_le_mul_of_nonneg_right (linfty_opNorm_inv_smul_one_sub_generator_le R R.u_pos)
            (norm_nonneg _))
          (inv_pos.mpr R.u_pos).le
    _ = R.u⁻¹ ^ 2 * ‖R.D‖ := by ring

/-- **Appendix D Intermediate-Step Counterexample (`main.tex`, lines 459–460)**: the printed
intermediate inequality `‖(u I - D)⁻¹ - u⁻¹ I‖_∞ ≤ u⁻¹ ‖D‖_∞` (where a factor of `u⁻¹` was
omitted from `I - u⁻¹(u I - D) = u⁻¹ D`) fails when `u < 1`, whereas the corrected inequality
`‖(u I - D)⁻¹ - u⁻¹ I‖_∞ ≤ u⁻² ‖D‖_∞` (`linfty_opNorm_inv_smul_one_sub_generator_sub_le`) holds
for all `u > 0`. -/
theorem appendixD_resolvent_diff_printed_bound_counterexample :
    ∃ R : GeneExpressionRates (Fin 2),
      R.u⁻¹ * ‖R.D‖ < ‖(R.u • (1 : Matrix (Fin 2) (Fin 2) ℝ) - R.D)⁻¹ - R.u⁻¹ • 1‖ := by
  let R : GeneExpressionRates (Fin 2) := ⟨
    fun i j ↦ if i ≠ j then (1 : ℝ) / 10 else 0, fun _ _ ↦ 0, (1 : ℝ) / 10, 1, 1,
    fun i ↦ by fin_cases i <;> rfl,
    fun i j hij ↦ by simp [hij],
    fun _ _ ↦ le_rfl, by norm_num, by norm_num, by norm_num⟩
  refine ⟨R, ?_⟩
  set M : Matrix (Fin 2) (Fin 2) ℝ := R.u • (1 : Matrix (Fin 2) (Fin 2) ℝ) - R.D
  have hdet : IsUnit M.det :=
    (Matrix.isUnit_iff_isUnit_det M).mp (isUnit_smul_one_sub_generator R R.u_pos)
  let N : Matrix (Fin 2) (Fin 2) ℝ := Matrix.of fun i j ↦ match i, j with
    | 0, 0 => (20 : ℝ) / 3 | 0, 1 => (10 : ℝ) / 3
    | 1, 0 => (10 : ℝ) / 3 | 1, 1 => (20 : ℝ) / 3
  have hD_val : ∀ i j : Fin 2, R.D i j = if i = j then -((1 : ℝ) / 10) else (1 : ℝ) / 10 := by
    intro i j
    fin_cases i <;> fin_cases j <;>
      · simp only [R, GeneExpressionRates.D_apply, GeneExpressionRates.D₁_apply]
        norm_num
  have hMN : M * N = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      · simp only [M, N, R, Matrix.mul_apply, Fin.sum_univ_two, Matrix.sub_apply,
          Matrix.smul_apply, Matrix.one_apply, GeneExpressionRates.D_apply,
          GeneExpressionRates.D₁_apply, Matrix.of_apply]
        norm_num
  have hMinv : M⁻¹ = N := by
    rw [← Matrix.mul_one M⁻¹, ← hMN, ← Matrix.mul_assoc, Matrix.nonsing_inv_mul M hdet,
      Matrix.one_mul]
  have hD_norm : ‖R.D‖ ≤ (1 : ℝ) / 5 := by
    rw [Matrix.linfty_opNorm_eq_opNorm]
    refine ContinuousLinearMap.opNorm_le_bound _ (by norm_num) fun x ↦ ?_
    rw [pi_norm_le_iff_of_nonneg (by positivity)]
    intro i
    rw [Real.norm_eq_abs]
    change |∑ j : Fin 2, R.D i j * x j| ≤ (1 : ℝ) / 5 * ‖x‖
    rw [Fin.sum_univ_two]
    have hx0 : |x 0| ≤ ‖x‖ := Real.norm_eq_abs (x 0) ▸ norm_le_pi_norm x 0
    have hx1 : |x 1| ≤ ‖x‖ := Real.norm_eq_abs (x 1) ▸ norm_le_pi_norm x 1
    fin_cases i <;>
      · simp only [hD_val]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul]; norm_num; linarith
  have hdiff_norm : (20 : ℝ) / 3 ≤ ‖M⁻¹ - R.u⁻¹ • 1‖ := by
    let w : Fin 2 → ℝ := fun i ↦ if i = 0 then 1 else -1
    have hw_norm : ‖w‖ ≤ 1 := by
      rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro i; fin_cases i <;> simp [w]
    have h0 : |((M⁻¹ - R.u⁻¹ • 1) *ᵥ w) 0| ≤ ‖M⁻¹ - R.u⁻¹ • 1‖ := by
      calc |((M⁻¹ - R.u⁻¹ • 1) *ᵥ w) 0|
          ≤ ‖(M⁻¹ - R.u⁻¹ • 1) *ᵥ w‖ := Real.norm_eq_abs _ ▸ norm_le_pi_norm _ 0
        _ ≤ ‖M⁻¹ - R.u⁻¹ • 1‖ * ‖w‖ := Matrix.linfty_opNorm_mulVec _ w
        _ ≤ ‖M⁻¹ - R.u⁻¹ • 1‖ * 1 := mul_le_mul_of_nonneg_left hw_norm (norm_nonneg _)
        _ = ‖M⁻¹ - R.u⁻¹ • 1‖ := mul_one _
    have hval : |((M⁻¹ - R.u⁻¹ • 1) *ᵥ w) 0| = (20 : ℝ) / 3 := by
      rw [hMinv]; simp only [N, R, w, Matrix.mulVec, dotProduct, Fin.sum_univ_two,
        Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply, Matrix.of_apply]; norm_num
    rwa [hval] at h0
  have hu_inv : R.u⁻¹ = 10 := by norm_num [R]
  rw [hu_inv] at hdiff_norm ⊢; linarith

omit [DecidableEq S] in
private lemma norm_ones_vec_le_one : ‖(fun _ : S ↦ (1 : ℝ))‖ ≤ 1 := by
  rw [pi_norm_le_iff_of_nonneg zero_le_one]; intro _; norm_num

private lemma linfty_opNorm_one_le_one : ‖(1 : Matrix S S ℝ)‖ ≤ 1 := by
  rw [Matrix.linfty_opNorm_eq_opNorm]
  exact ContinuousLinearMap.opNorm_le_bound _ zero_le_one fun x ↦ by simp

private lemma abs_dotProduct_mulVec_le {R : GeneExpressionRates S} {π : S → ℝ}
    (hπ : IsStationaryDist R π) (M : Matrix S S ℝ) :
    |π ⬝ᵥ (M *ᵥ fun _ ↦ (1 : ℝ))| ≤ ‖M‖ :=
  (hπ.abs_dotProduct_le_norm _).trans
    ((Matrix.linfty_opNorm_mulVec M _).trans
      ((mul_le_mul_of_nonneg_left norm_ones_vec_le_one (norm_nonneg _)).trans_eq (mul_one _)))

/-- Resolvent difference identity `(δ I - D)⁻¹ - (u I - D)⁻¹ = (u - δ) (u I - D)⁻¹ (δ I - D)⁻¹`. -/
theorem resolvent_sub_resolvent_eq (R : GeneExpressionRates S) :
    (R.δ • (1 : Matrix S S ℝ) - R.D)⁻¹ - (R.u • (1 : Matrix S S ℝ) - R.D)⁻¹ =
      (R.u - R.δ) • ((R.u • (1 : Matrix S S ℝ) - R.D)⁻¹ *
        (R.δ • (1 : Matrix S S ℝ) - R.D)⁻¹) := by
  set M_u := R.u • (1 : Matrix S S ℝ) - R.D
  set M_δ := R.δ • (1 : Matrix S S ℝ) - R.D
  have hu_det : IsUnit M_u.det :=
    (Matrix.isUnit_iff_isUnit_det M_u).mp (isUnit_smul_one_sub_generator R R.u_pos)
  have hδ_det : IsUnit M_δ.det :=
    (Matrix.isUnit_iff_isUnit_det M_δ).mp (isUnit_smul_one_sub_generator R R.δ_pos)
  have hdiff : M_u - M_δ = (R.u - R.δ) • (1 : Matrix S S ℝ) := by
    ext i j; simp only [M_u, M_δ, Matrix.sub_apply, Matrix.smul_apply, Matrix.one_apply,
      smul_eq_mul]
    by_cases hij : i = j <;> simp [hij]
  calc M_δ⁻¹ - M_u⁻¹
      = M_u⁻¹ * (M_u * M_δ⁻¹) - (M_u⁻¹ * M_δ) * M_δ⁻¹ := by
          rw [← Matrix.mul_assoc, Matrix.nonsing_inv_mul M_u hu_det, Matrix.one_mul,
            Matrix.mul_assoc, Matrix.mul_nonsing_inv M_δ hδ_det, Matrix.mul_one]
    _ = M_u⁻¹ * ((M_u - M_δ) * M_δ⁻¹) := by
          rw [Matrix.mul_assoc M_u⁻¹ M_δ M_δ⁻¹, ← Matrix.mul_sub, ← Matrix.sub_mul]
    _ = (R.u - R.δ) • (M_u⁻¹ * M_δ⁻¹) := by
          rw [hdiff, Matrix.smul_mul, Matrix.one_mul, Matrix.mul_smul]

private lemma resolvent_mul_generator_sub_mul_resolvent (R : GeneExpressionRates S) :
    R.u ^ 2 • ((R.u • (1 : Matrix S S ℝ) - R.D)⁻¹ *
      (R.δ • (1 : Matrix S S ℝ) - R.D)⁻¹) -
    (R.u + R.δ) • (R.δ • (1 : Matrix S S ℝ) - R.D)⁻¹ +
    R.u • (R.u • (1 : Matrix S S ℝ) - R.D)⁻¹ =
      R.δ • ((R.u • (1 : Matrix S S ℝ) - R.D)⁻¹ * R.D *
        (R.δ • (1 : Matrix S S ℝ) - R.D)⁻¹) := by
  set U := (R.u • (1 : Matrix S S ℝ) - R.D)⁻¹
  set Δ := (R.δ • (1 : Matrix S S ℝ) - R.D)⁻¹
  have hUD : U * R.D = R.u • U - (1 : Matrix S S ℝ) := by
    have h1 := congr_arg (fun M ↦ R.u • M) (inv_smul_one_sub_generator_sub_inv_smul_one R)
    rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ R.u_pos.ne', one_smul, one_smul] at h1
    exact h1.symm
  have hsub := resolvent_sub_resolvent_eq R
  change Δ - U = (R.u - R.δ) • (U * Δ) at hsub
  have hlin : (R.u - R.δ) • (U * Δ) - (Δ - U) = 0 := sub_eq_zero.mpr hsub.symm
  rw [hUD, Matrix.sub_mul, Matrix.smul_mul, Matrix.one_mul, smul_sub, smul_smul]
  calc R.u ^ 2 • (U * Δ) - (R.u + R.δ) • Δ + R.u • U
      = (R.u ^ 2 • (U * Δ) - (R.u + R.δ) • Δ + R.u • U) -
          R.u • ((R.u - R.δ) • (U * Δ) - (Δ - U)) := by rw [hlin, smul_zero, sub_zero]
    _ = (R.δ * R.u) • (U * Δ) - R.δ • Δ := by
          ext i j; simp only [Matrix.add_apply, Matrix.sub_apply, Matrix.smul_apply,
            smul_eq_mul]; ring

/-- **Exact Two-Term Decomposition of the Second-Order Burst Error**: for any `R` and `π`,
`B_{0,2} - B̃₂ = -(v² / (2 u² (u + δ))) πᵀ D₁ 1 +`
`(v² / (2 u² (u + δ))) πᵀ D₁ (u I - D)⁻¹ D (δ I - D)⁻¹ D₁ 1`. -/
theorem coarseBinomialMoment_zero_two_sub_burst_eq (R : GeneExpressionRates S) (π : S → ℝ) :
    coarseBinomialMoment R π 0 2 - burstCoarseBinomialMoment₂ R π =
      -(R.v ^ 2 / (2 * R.u ^ 2 * (R.u + R.δ))) * (π ⬝ᵥ (R.D₁ *ᵥ fun _ ↦ (1 : ℝ))) +
      (R.v ^ 2 / (2 * R.u ^ 2 * (R.u + R.δ))) *
        (π ⬝ᵥ ((R.D₁ * (R.u • (1 : Matrix S S ℝ) - R.D)⁻¹ * R.D *
          (R.δ • (1 : Matrix S S ℝ) - R.D)⁻¹ * R.D₁) *ᵥ fun _ ↦ (1 : ℝ))) := by
  have huδ : 0 < R.u + R.δ := add_pos R.u_pos R.δ_pos
  set ones : S → ℝ := fun _ ↦ (1 : ℝ)
  set U := (R.u • (1 : Matrix S S ℝ) - R.D)⁻¹
  set Δ := (R.δ • (1 : Matrix S S ℝ) - R.D)⁻¹
  set T₁ : ℝ := π ⬝ᵥ (R.D₁ *ᵥ ones)
  set T₂ : ℝ := π ⬝ᵥ ((R.D₁ * U * Δ * R.D₁) *ᵥ ones)
  set T₃ : ℝ := π ⬝ᵥ ((R.D₁ * Δ * R.D₁) *ᵥ ones)
  set T₄ : ℝ := π ⬝ᵥ ((R.D₁ * U * R.D₁) *ᵥ ones)
  set T₅ : ℝ := π ⬝ᵥ ((R.D₁ * U * R.D * Δ * R.D₁) *ᵥ ones)
  have hrel : R.u ^ 2 * T₂ - (R.u + R.δ) * T₃ + R.u * T₄ = R.δ * T₅ := by
    have hmat := congr_arg (fun M ↦ π ⬝ᵥ ((R.D₁ * M * R.D₁) *ᵥ ones))
      (resolvent_mul_generator_sub_mul_resolvent R)
    rw [Matrix.mul_add, Matrix.mul_sub, Matrix.add_mul, Matrix.sub_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.smul_mulVec,
      Matrix.smul_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_sub,
      dotProduct_smul, dotProduct_smul, dotProduct_smul, dotProduct_smul] at hmat
    simpa only [smul_eq_mul, Matrix.mul_assoc, T₂, T₃, T₄, T₅] using hmat
  rw [coarseBinomialMoment_zero_two, burstCoarseBinomialMoment₂_eq_explicit]
  change (R.v ^ 2 / (2 * R.u * R.δ * (R.u + R.δ)) * T₁ +
      R.v ^ 2 / (2 * R.δ * (R.u + R.δ)) * T₂ +
      R.v ^ 2 / (2 * R.u * R.δ * (R.u + R.δ)) * T₄) -
    (R.v ^ 2 / (2 * R.u ^ 2 * R.δ) * T₁ + R.v ^ 2 / (2 * R.u ^ 2 * R.δ) * T₃) =
    -(R.v ^ 2 / (2 * R.u ^ 2 * (R.u + R.δ))) * T₁ +
      (R.v ^ 2 / (2 * R.u ^ 2 * (R.u + R.δ))) * T₅
  have hlin : R.u ^ 2 * T₂ - (R.u + R.δ) * T₃ + R.u * T₄ - R.δ * T₅ = 0 := sub_eq_zero.mpr hrel
  calc (R.v ^ 2 / (2 * R.u * R.δ * (R.u + R.δ)) * T₁ +
        R.v ^ 2 / (2 * R.δ * (R.u + R.δ)) * T₂ +
        R.v ^ 2 / (2 * R.u * R.δ * (R.u + R.δ)) * T₄) -
      (R.v ^ 2 / (2 * R.u ^ 2 * R.δ) * T₁ + R.v ^ 2 / (2 * R.u ^ 2 * R.δ) * T₃)
      = (R.v ^ 2 / (2 * R.u ^ 2 * R.δ * (R.u + R.δ))) *
          (-R.δ * T₁ + R.δ * T₅ + (R.u ^ 2 * T₂ - (R.u + R.δ) * T₃ + R.u * T₄ - R.δ * T₅)) := by
          field_simp [R.u_pos.ne', R.δ_pos.ne', huδ.ne']; ring
    _ = -(R.v ^ 2 / (2 * R.u ^ 2 * (R.u + R.δ))) * T₁ +
          (R.v ^ 2 / (2 * R.u ^ 2 * (R.u + R.δ))) * T₅ := by
          rw [hlin, add_zero]; field_simp [R.u_pos.ne', R.δ_pos.ne', huδ.ne']

/-- **Unconditional Second-Order Burst Approximation Error Bound (Section 4,
Eq. `\eqref{accuracy}`)**: for ALL `u > 0`, `δ > 0`, `v ≥ 0` and any stationary distribution
`π` of `R.D`, `|B_{0,2} - B̃₂| ≤ v² / (2 u² (u + δ)) ‖D₁‖_∞ + v² / (u² δ (u + δ)) ‖D₁‖_∞²`. -/
theorem burst_second_moment_error_bound_unconditional (R : GeneExpressionRates S) {π : S → ℝ}
    (hπ : IsStationaryDist R π) :
    |coarseBinomialMoment R π 0 2 - burstCoarseBinomialMoment₂ R π| ≤
      R.v ^ 2 / (2 * R.u ^ 2 * (R.u + R.δ)) * ‖R.D₁‖ +
      R.v ^ 2 / (R.u ^ 2 * R.δ * (R.u + R.δ)) * ‖R.D₁‖ ^ 2 := by
  have hu : 0 < R.u := R.u_pos
  have hδ : 0 < R.δ := R.δ_pos
  have huδ : 0 < R.u + R.δ := add_pos hu hδ
  set U := (R.u • (1 : Matrix S S ℝ) - R.D)⁻¹
  set Δ := (R.δ • (1 : Matrix S S ℝ) - R.D)⁻¹
  have hUD_eq : U * R.D = R.u • U - (1 : Matrix S S ℝ) := by
    have h1 := congr_arg (fun M ↦ R.u • M) (inv_smul_one_sub_generator_sub_inv_smul_one R)
    rw [smul_sub, smul_smul, smul_smul, mul_inv_cancel₀ hu.ne', one_smul, one_smul] at h1
    exact h1.symm
  have hUD_norm : ‖U * R.D‖ ≤ 2 := by
    rw [hUD_eq]
    calc ‖R.u • U - (1 : Matrix S S ℝ)‖ ≤ ‖R.u • U‖ + ‖(1 : Matrix S S ℝ)‖ := norm_sub_le _ _
      _ ≤ R.u * R.u⁻¹ + 1 := by
          rw [norm_smul, Real.norm_eq_abs, abs_of_pos hu]
          exact add_le_add (mul_le_mul_of_nonneg_left
            (linfty_opNorm_inv_smul_one_sub_generator_le R hu) hu.le) linfty_opNorm_one_le_one
      _ = 2 := by rw [mul_inv_cancel₀ hu.ne']; norm_num
  have hT₅_bound :
      |π ⬝ᵥ ((R.D₁ * U * R.D * Δ * R.D₁) *ᵥ fun _ ↦ (1 : ℝ))| ≤ 2 * R.δ⁻¹ * ‖R.D₁‖ ^ 2 := by
    have hΔ := linfty_opNorm_inv_smul_one_sub_generator_le R hδ
    have hn : ‖R.D₁ * (U * R.D) * Δ * R.D₁‖ ≤ ‖R.D₁‖ * ‖U * R.D‖ * ‖Δ‖ * ‖R.D₁‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
        (norm_nonneg _))
    calc |π ⬝ᵥ ((R.D₁ * U * R.D * Δ * R.D₁) *ᵥ fun _ ↦ (1 : ℝ))|
        ≤ ‖R.D₁ * (U * R.D) * Δ * R.D₁‖ := by
          simpa only [Matrix.mul_assoc] using abs_dotProduct_mulVec_le hπ _
      _ ≤ ‖R.D₁‖ * 2 * R.δ⁻¹ * ‖R.D₁‖ := hn.trans (by gcongr)
      _ = 2 * R.δ⁻¹ * ‖R.D₁‖ ^ 2 := by ring
  rw [coarseBinomialMoment_zero_two_sub_burst_eq]
  set c : ℝ := R.v ^ 2 / (2 * R.u ^ 2 * (R.u + R.δ))
  have hc : 0 ≤ c := by positivity
  have h1 := abs_dotProduct_mulVec_le hπ R.D₁
  calc |-c * (π ⬝ᵥ (R.D₁ *ᵥ fun _ ↦ (1 : ℝ))) +
        c * (π ⬝ᵥ ((R.D₁ * U * R.D * Δ * R.D₁) *ᵥ fun _ ↦ (1 : ℝ)))|
      ≤ c * |π ⬝ᵥ (R.D₁ *ᵥ fun _ ↦ (1 : ℝ))| +
          c * |π ⬝ᵥ ((R.D₁ * U * R.D * Δ * R.D₁) *ᵥ fun _ ↦ (1 : ℝ))| := by
        refine (abs_add_le _ _).trans_eq ?_
        rw [abs_mul, abs_neg, abs_of_nonneg hc, abs_mul, abs_of_nonneg hc]
    _ ≤ c * ‖R.D₁‖ + c * (2 * R.δ⁻¹ * ‖R.D₁‖ ^ 2) := by gcongr
    _ = R.v ^ 2 / (2 * R.u ^ 2 * (R.u + R.δ)) * ‖R.D₁‖ +
          R.v ^ 2 / (R.u ^ 2 * R.δ * (R.u + R.δ)) * ‖R.D₁‖ ^ 2 := by
        simp only [c]; field_simp [hu.ne', hδ.ne', huδ.ne']

/-- **Sharp Second-Order Burst Approximation Error Bound (Section 4 & Appendix D)**: for any
stationary distribution `π` of `R.D` and all `u, δ > 0`,
`|B_{0,2} - B̃₂| ≤ v² / (2 u² (u + δ)) ‖D₁‖_∞ + v² / (u² δ (u + δ)) ‖D₁‖_∞² +`
`v² / (2 u³ δ²) ‖D₁‖_∞² ‖D‖_∞`. -/
theorem burst_second_moment_error_bound_sharp (R : GeneExpressionRates S) {π : S → ℝ}
    (hπ : IsStationaryDist R π) :
    |coarseBinomialMoment R π 0 2 - burstCoarseBinomialMoment₂ R π| ≤
      R.v ^ 2 / (2 * R.u ^ 2 * (R.u + R.δ)) * ‖R.D₁‖ +
      R.v ^ 2 / (R.u ^ 2 * R.δ * (R.u + R.δ)) * ‖R.D₁‖ ^ 2 +
      R.v ^ 2 / (2 * R.u ^ 3 * R.δ ^ 2) * ‖R.D₁‖ ^ 2 * ‖R.D‖ := by
  have hu : 0 < R.u := R.u_pos
  have hδ : 0 < R.δ := R.δ_pos
  have huδ : 0 < R.u + R.δ := add_pos hu hδ
  set ones : S → ℝ := fun _ ↦ (1 : ℝ)
  set U := (R.u • (1 : Matrix S S ℝ) - R.D)⁻¹
  set Δ := (R.δ • (1 : Matrix S S ℝ) - R.D)⁻¹
  set T₁ : ℝ := π ⬝ᵥ (R.D₁ *ᵥ ones)
  set T₂ : ℝ := π ⬝ᵥ ((R.D₁ * U * Δ * R.D₁) *ᵥ ones)
  set T₃ : ℝ := π ⬝ᵥ ((R.D₁ * Δ * R.D₁) *ᵥ ones)
  set T₄ : ℝ := π ⬝ᵥ ((R.D₁ * U * R.D₁) *ᵥ ones)
  have hU_norm : ‖U‖ ≤ R.u⁻¹ := linfty_opNorm_inv_smul_one_sub_generator_le R hu
  have hΔ_norm : ‖Δ‖ ≤ R.δ⁻¹ := linfty_opNorm_inv_smul_one_sub_generator_le R hδ
  have hUdiff_norm : ‖U - R.u⁻¹ • (1 : Matrix S S ℝ)‖ ≤ R.u⁻¹ ^ 2 * ‖R.D‖ :=
    linfty_opNorm_inv_smul_one_sub_generator_sub_le R
  have hT₁_bound : |T₁| ≤ ‖R.D₁‖ := abs_dotProduct_mulVec_le hπ R.D₁
  have hT₂_bound : |T₂| ≤ R.u⁻¹ * R.δ⁻¹ * ‖R.D₁‖ ^ 2 := by
    have hn : ‖R.D₁ * U * Δ * R.D₁‖ ≤ ‖R.D₁‖ * ‖U‖ * ‖Δ‖ * ‖R.D₁‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
        (norm_nonneg _))
    calc |T₂| ≤ ‖R.D₁‖ * R.u⁻¹ * R.δ⁻¹ * ‖R.D₁‖ :=
          (abs_dotProduct_mulVec_le hπ _).trans (hn.trans (by gcongr))
      _ = R.u⁻¹ * R.δ⁻¹ * ‖R.D₁‖ ^ 2 := by ring
  have hT₄_bound : |T₄| ≤ R.u⁻¹ * ‖R.D₁‖ ^ 2 := by
    have hn : ‖R.D₁ * U * R.D₁‖ ≤ ‖R.D₁‖ * ‖U‖ * ‖R.D₁‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _))
    calc |T₄| ≤ ‖R.D₁‖ * R.u⁻¹ * ‖R.D₁‖ :=
          (abs_dotProduct_mulVec_le hπ _).trans (hn.trans (by gcongr))
      _ = R.u⁻¹ * ‖R.D₁‖ ^ 2 := by ring
  have hT₂₃_bound : |T₂ - R.u⁻¹ * T₃| ≤ R.u⁻¹ ^ 2 * R.δ⁻¹ * ‖R.D₁‖ ^ 2 * ‖R.D‖ := by
    set E := U - R.u⁻¹ • (1 : Matrix S S ℝ)
    have heq : T₂ - R.u⁻¹ * T₃ = π ⬝ᵥ ((R.D₁ * E * Δ * R.D₁) *ᵥ ones) := by
      have hmat : R.D₁ * E * Δ * R.D₁ = R.D₁ * U * Δ * R.D₁ - R.u⁻¹ • (R.D₁ * Δ * R.D₁) := by
        simp only [E, Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul,
          Matrix.mul_one]
      rw [hmat, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
    have hn : ‖R.D₁ * E * Δ * R.D₁‖ ≤ ‖R.D₁‖ * ‖E‖ * ‖Δ‖ * ‖R.D₁‖ :=
      (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
        ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (norm_mul_le _ _) (norm_nonneg _)))
        (norm_nonneg _))
    rw [heq]
    calc |π ⬝ᵥ ((R.D₁ * E * Δ * R.D₁) *ᵥ ones)|
        ≤ ‖R.D₁‖ * (R.u⁻¹ ^ 2 * ‖R.D‖) * R.δ⁻¹ * ‖R.D₁‖ :=
          (abs_dotProduct_mulVec_le hπ _).trans (hn.trans (by gcongr))
      _ = R.u⁻¹ ^ 2 * R.δ⁻¹ * ‖R.D₁‖ ^ 2 * ‖R.D‖ := by ring
  have hdecomp : coarseBinomialMoment R π 0 2 - burstCoarseBinomialMoment₂ R π =
      -(R.v ^ 2 / (2 * R.u ^ 2 * (R.u + R.δ))) * T₁ -
      (R.v ^ 2 / (2 * R.u * (R.u + R.δ))) * T₂ +
      (R.v ^ 2 / (2 * R.u * R.δ)) * (T₂ - R.u⁻¹ * T₃) +
      (R.v ^ 2 / (2 * R.u * R.δ * (R.u + R.δ))) * T₄ := by
    rw [coarseBinomialMoment_zero_two, burstCoarseBinomialMoment₂_eq_explicit]
    change (R.v ^ 2 / (2 * R.u * R.δ * (R.u + R.δ)) * T₁ +
        R.v ^ 2 / (2 * R.δ * (R.u + R.δ)) * T₂ +
        R.v ^ 2 / (2 * R.u * R.δ * (R.u + R.δ)) * T₄) -
      (R.v ^ 2 / (2 * R.u ^ 2 * R.δ) * T₁ + R.v ^ 2 / (2 * R.u ^ 2 * R.δ) * T₃) = _
    field_simp [hu.ne', hδ.ne', huδ.ne']; ring
  rw [hdecomp]
  set c₁ := R.v ^ 2 / (2 * R.u ^ 2 * (R.u + R.δ))
  set c₂ := R.v ^ 2 / (2 * R.u * (R.u + R.δ))
  set c₃ := R.v ^ 2 / (2 * R.u * R.δ)
  set c₄ := R.v ^ 2 / (2 * R.u * R.δ * (R.u + R.δ))
  have hc₁ : 0 ≤ c₁ := by positivity
  have hc₂ : 0 ≤ c₂ := by positivity
  have hc₃ : 0 ≤ c₃ := by positivity
  have hc₄ : 0 ≤ c₄ := by positivity
  have htri : |-c₁ * T₁ - c₂ * T₂ + c₃ * (T₂ - R.u⁻¹ * T₃) + c₄ * T₄| ≤
      c₁ * |T₁| + c₂ * |T₂| + c₃ * |T₂ - R.u⁻¹ * T₃| + c₄ * |T₄| := by
    refine ((abs_add_le _ _).trans (add_le_add ((abs_add_le _ _).trans
      (add_le_add (abs_sub _ _) le_rfl)) le_rfl)).trans_eq ?_
    rw [abs_mul, abs_neg, abs_of_nonneg hc₁, abs_mul, abs_of_nonneg hc₂,
      abs_mul, abs_of_nonneg hc₃, abs_mul, abs_of_nonneg hc₄]
  calc |-c₁ * T₁ - c₂ * T₂ + c₃ * (T₂ - R.u⁻¹ * T₃) + c₄ * T₄|
      ≤ c₁ * ‖R.D₁‖ + c₂ * (R.u⁻¹ * R.δ⁻¹ * ‖R.D₁‖ ^ 2) +
          c₃ * (R.u⁻¹ ^ 2 * R.δ⁻¹ * ‖R.D₁‖ ^ 2 * ‖R.D‖) + c₄ * (R.u⁻¹ * ‖R.D₁‖ ^ 2) :=
        htri.trans (by gcongr)
    _ = R.v ^ 2 / (2 * R.u ^ 2 * (R.u + R.δ)) * ‖R.D₁‖ +
          R.v ^ 2 / (R.u ^ 2 * R.δ * (R.u + R.δ)) * ‖R.D₁‖ ^ 2 +
          R.v ^ 2 / (2 * R.u ^ 3 * R.δ ^ 2) * ‖R.D₁‖ ^ 2 * ‖R.D‖ := by
        simp only [c₁, c₂, c₃, c₄]; field_simp [hu.ne', hδ.ne', huδ.ne']; ring

/-- **Second-Order Burst Approximation Error Bound (Section 4, Eq. `\eqref{accuracy}`)**:
for ALL `u > 0`, `δ > 0`, `v ≥ 0` and any stationary distribution `π` of `R.D`,
`|B_{0,2} - B̃₂| ≤ v² / (2 u² (u + δ)) ‖D₁‖_∞ + v² / (u² δ (u + δ)) ‖D₁‖_∞² +`
`v² / (2 u² δ²) ‖D₁‖_∞² ‖D‖_∞`. -/
theorem burst_second_moment_error_bound (R : GeneExpressionRates S) {π : S → ℝ}
    (hπ : IsStationaryDist R π) :
    |coarseBinomialMoment R π 0 2 - burstCoarseBinomialMoment₂ R π| ≤
      R.v ^ 2 / (2 * R.u ^ 2 * (R.u + R.δ)) * ‖R.D₁‖ +
      R.v ^ 2 / (R.u ^ 2 * R.δ * (R.u + R.δ)) * ‖R.D₁‖ ^ 2 +
      R.v ^ 2 / (2 * R.u ^ 2 * R.δ ^ 2) * ‖R.D₁‖ ^ 2 * ‖R.D‖ := by
  have hu : 0 < R.u := R.u_pos
  have hδ : 0 < R.δ := R.δ_pos
  have hnonneg : 0 ≤ R.v ^ 2 / (2 * R.u ^ 2 * R.δ ^ 2) * ‖R.D₁‖ ^ 2 * ‖R.D‖ := by positivity
  linarith [burst_second_moment_error_bound_unconditional R hπ]

/-- **Protein Variance Approximation Error Bound (Section 4, Figure 4)**:
`|Var_full - Var_burst| ≤ 2 (v² / (2 u² (u + δ)) ‖D₁‖_∞ + v² / (u² δ (u + δ)) ‖D₁‖_∞² +`
`v² / (2 u² δ²) ‖D₁‖_∞² ‖D‖_∞)` for ALL `u > 0`, `δ > 0`, `v ≥ 0`. -/
theorem burst_variance_error_bound (R : GeneExpressionRates S) {π : S → ℝ}
    (hπ : IsStationaryDist R π) :
    |(2 * coarseBinomialMoment R π 0 2 + coarseBinomialMoment R π 0 1 -
        coarseBinomialMoment R π 0 1 ^ 2) -
      (2 * burstCoarseBinomialMoment₂ R π + burstCoarseBinomialMoment₁ R π -
        burstCoarseBinomialMoment₁ R π ^ 2)| ≤
      2 * (R.v ^ 2 / (2 * R.u ^ 2 * (R.u + R.δ)) * ‖R.D₁‖ +
        R.v ^ 2 / (R.u ^ 2 * R.δ * (R.u + R.δ)) * ‖R.D₁‖ ^ 2 +
        R.v ^ 2 / (2 * R.u ^ 2 * R.δ ^ 2) * ‖R.D₁‖ ^ 2 * ‖R.D‖) := by
  rw [proteinVariance_sub_burst_eq_two_mul, abs_mul, abs_of_pos two_pos]
  exact mul_le_mul_of_nonneg_left (burst_second_moment_error_bound R hπ) two_pos.le


end BurstApproximationBounds

end Papers.arxiv_2509_09122
