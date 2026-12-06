/-
Copyright (c) 2026 Marcio Diaz. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Amir Zandieh, Majid Daliri, Majid Hadian,
   Vahab Mirrokni, "TurboQuant: Online Vector Quantization with Near-optimal Distortion Rate",
   arXiv:2504.19874 (v1), https://arxiv.org/abs/2504.19874. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import PaperLib.Probability.RandomMatrix.HaarOrthogonalMinors
public import Papers.arxiv_2504_19874.QJL
public import Papers.arxiv_2504_19874.ScalarQuantizer
public import Papers.arxiv_2504_19874.SphereCoord

import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.Probability.Distributions.Uniform.Sphere.Moments

/-!
# TurboQuant: MSE-Optimal and Inner-Product-Optimal Vector Quantizers

Formalizes Section 3.1 (Algorithm 1 `alg_turboquant_mse`, Theorem 1 `thrm_mse`) and Section 3.2
(inner-product bias of 1-bit `TurboQuant_mse`, Algorithm 2 `alg_turboquant_prod`, Theorem 2
`thrm_prod`) of `arXiv:2504.19874v1`
(*TurboQuant: Online Vector Quantization with Near-optimal Distortion Rate*).

## Main declarations

- `turboQuantMseCodebook`, `turboQuantMseQuant`, `turboQuantMseDeQuant`,
  `turboQuantMseReconstruct`: Algorithm 1 (`TurboQuant_mse`).
- `theorem_turboQuant_mse_eq`, `theorem_turboQuant_mse`, `theorem_turboQuant_mse_oneBit`,
  `theorem_turboQuant_mse_zeroBit`: Theorem 1 (`thrm_mse`), proving unconditionally for all
  `d ≥ 1`, `b ≥ 0`, and `x ∈ S^{d-1}` that `D_mse ≤ (√3 * π / 2) / 4^b` (and `≤ 1 - 2/π` at
  `b = 1`).
- `turboQuantMse_oneBit_inner_bias`, `tendsto_oneBit_inner_bias_factor`: exact multiplicative
  bias `d · c_d² < 1` (converging to `2/π` as `d → ∞`) of 1-bit `TurboQuant_mse` for inner
  products (Section 3.2).
- `turboQuantProdMeasure`, `turboQuantProdQuant`, `turboQuantProdDeQuant`,
  `turboQuantProdReconstruct`: Algorithm 2 (`TurboQuant_prod`).
- `theorem_turboQuant_prod_unbiased`, `theorem_turboQuant_prod_distortion`,
  `theorem_turboQuant_prod_oneBit`, `theorem_turboQuant_prod_twoBit`: Theorem 2 (`thrm_prod`),
  proving unbiasedness `E[⟨y, x̃⟩] = ⟨y, x⟩` and `D_prod ≤ (√3 * π² * ‖y‖₂² / d) / 4^b` for all
  `d ≥ 1`, `b ≥ 1`, `x ∈ S^{d-1}`, and `y ∈ ℝ^d`.
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace Topology

namespace Papers.arxiv_2504_19874

/-! ### Section 1: Algorithm 1 (`TurboQuant_mse`) and Theorem 1 (`thrm_mse`) -/

/-- Codebook used by `TurboQuant_mse` at dimension `d` and bit-width `b`:
the optimal Equation (4) codebook `optimalCodebook d b` for `d ≥ 2`, the exact `{-1, +1}` codebook
on `S⁰` for `d = 1, b ≥ 1`, and `{0}` for `b = 0`. -/
def turboQuantMseCodebook (d b : ℕ) : Fin (2 ^ b) → ℝ :=
  if 2 ≤ d then
    optimalCodebook d b
  else if 1 ≤ b then
    fun i ↦ if i.val = 0 then -1 else 1
  else
    fun _ ↦ 0

/-- **Algorithm 1 (`alg_turboquant_mse`, `Quant_mse`)**:
Rotates `x` by `Q ∈ O(d)` and returns the nearest codebook index for each coordinate. -/
def turboQuantMseQuant {d : ℕ} (b : ℕ) (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (c : Fin (2 ^ b) → ℝ) (x : EuclideanSpace ℝ (Fin d)) : Fin d → Fin (2 ^ b) :=
  haveI : NeZero (2 ^ b) := ⟨by positivity⟩
  let y := Matrix.UnitaryGroup.toLinearIsometryEquiv Q x
  fun j ↦ nearestCentroidIdx c (y j)

/-- **Algorithm 1 (`alg_turboquant_mse`, `DeQuant_mse`)**:
Looks up centroids `c (idx j)` and rotates back via `Qᵀ = Q⁻¹`. -/
def turboQuantMseDeQuant {d : ℕ} (b : ℕ) (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (c : Fin (2 ^ b) → ℝ) (idx : Fin d → Fin (2 ^ b)) : EuclideanSpace ℝ (Fin d) :=
  (Matrix.UnitaryGroup.toLinearIsometryEquiv Q).symm (WithLp.toLp 2 fun j ↦ c (idx j))

/-- End-to-end `TurboQuant_mse` reconstruction `DeQuant_mse (Quant_mse x)` using the optimal
codebook `turboQuantMseCodebook d b`. -/
def turboQuantMseReconstruct {d : ℕ} (b : ℕ) (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  let c := turboQuantMseCodebook d b
  turboQuantMseDeQuant b Q c (turboQuantMseQuant b Q c x)

/-- Pointwise squared-error identity for any orthogonal rotation `Q ∈ O(d)` and any codebook `c`:
`‖x - DeQuant_mse(Quant_mse(x))‖₂² = ∑_j codebookDist c ((Q · x)_j)`. -/
theorem norm_sq_sub_turboQuantMse_eq {d : ℕ} (b : ℕ) (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (c : Fin (2 ^ b) → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    letI : NeZero (2 ^ b) := ⟨by positivity⟩
    ‖x - turboQuantMseDeQuant b Q c (turboQuantMseQuant b Q c x)‖ ^ 2 =
      ∑ j : Fin d, codebookDist c (Matrix.UnitaryGroup.toLinearIsometryEquiv Q x j) := by
  let _ : NeZero (2 ^ b) := ⟨by positivity⟩
  let U := Matrix.UnitaryGroup.toLinearIsometryEquiv Q
  let y := U x
  let yTilde : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ c (nearestCentroidIdx c (y j))
  have hnorm : ‖x - U.symm yTilde‖ = ‖y - yTilde‖ := by
    rw [← U.norm_map (x - U.symm yTilde), map_sub, U.apply_symm_apply]
  change ‖x - U.symm yTilde‖ ^ 2 = ∑ j : Fin d, codebookDist c (y j)
  rw [hnorm, EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [Real.norm_eq_abs, sq_abs]
  exact sq_sub_nearestCentroid_eq_codebookDist c (y j)

/-- Exact MSE identity for `d ≥ 2`: for any codebook `c` and unit vector `x ∈ S^{d-1}`,
`E_Q[‖x - DeQuant_mse(Quant_mse(x))‖₂²] = d * scalarQuantCost d b c`. -/
theorem integral_norm_sq_sub_turboQuantMse_eq {d : ℕ} (hd : 2 ≤ d) (b : ℕ)
    (c : Fin (2 ^ b) → ℝ) (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∫ Q, ‖x.1 - turboQuantMseDeQuant b Q c (turboQuantMseQuant b Q c x.1)‖ ^ 2
        ∂ProbabilityTheory.haarOrthogonalMeasure d =
      (d : ℝ) * scalarQuantCost d b c := by
  have : NeZero (2 ^ b) := ⟨by positivity⟩
  simp_rw [norm_sq_sub_turboQuantMse_eq b _ c x.1, ← coe_rotateUnitVec]
  have hint_j : ∀ j : Fin d,
      Integrable (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
        codebookDist c ((rotateUnitVec Q x).1 j))
        (ProbabilityTheory.haarOrthogonalMeasure d) := by
    intro j
    have hcont : Continuous (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
        codebookDist c ((rotateUnitVec Q x).1 j)) := by
      have h1 : Continuous (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
          (rotateUnitVec Q x).1 j) :=
        ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val).comp
          (continuous_rotateUnitVec x)
      exact (continuous_codebookDist c).comp h1
    exact hcont.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  rw [integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
  have heach : ∀ j : Fin d,
      ∫ Q, codebookDist c ((rotateUnitVec Q x).1 j)
          ∂ProbabilityTheory.haarOrthogonalMeasure d = scalarQuantCost d b c := by
    intro j
    have hlaw := map_coord_rotateUnitVec_haarOrthogonalMeasure hd x j
    have h1 : ∫ Q, codebookDist c ((rotateUnitVec Q x).1 j)
          ∂ProbabilityTheory.haarOrthogonalMeasure d =
        ∫ t, codebookDist c t ∂((ProbabilityTheory.haarOrthogonalMeasure d).map
          (fun Q ↦ (rotateUnitVec Q x).1 j)) := by
      symm
      refine integral_map ?_ (continuous_codebookDist c).aestronglyMeasurable
      exact (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val).comp
        (continuous_rotateUnitVec x)).aemeasurable
    rw [h1, hlaw, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
      (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top), scalarQuantCost_eq]
    refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
    dsimp only
    rw [ENNReal.toReal_ofReal (sphereCoordPDF_nonneg hd t), smul_eq_mul, mul_comm]
  simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]

/-- **Theorem 1 (`thrm_mse`, exact scalar reduction) of `arXiv:2504.19874v1`**:
For every `d ≥ 2`, `b : ℕ`, and `x ∈ S^{d-1}`,
`D_mse(TurboQuant_mse) = d * 𝒞(f_X, b)`. -/
theorem theorem_turboQuant_mse_eq {d : ℕ} (hd : 2 ≤ d) (b : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∫ Q, ‖x.1 - turboQuantMseReconstruct b Q x.1‖ ^ 2
        ∂ProbabilityTheory.haarOrthogonalMeasure d =
      (d : ℝ) * optimalScalarCost d b := by
  unfold turboQuantMseReconstruct turboQuantMseCodebook
  rw [ite_eq_left hd, integral_norm_sq_sub_turboQuantMse_eq hd b (optimalCodebook d b) x,
    scalarQuantCost_optimalCodebook hd b]

/-- Exact MSE of `0`-bit `TurboQuant_mse` for all `d ≥ 1` and `x ∈ S^{d-1}`: `D_mse = 1`. -/
theorem theorem_turboQuant_mse_zeroBit {d : ℕ} (hd : 1 ≤ d)
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∫ Q, ‖x.1 - turboQuantMseReconstruct 0 Q x.1‖ ^ 2
        ∂ProbabilityTheory.haarOrthogonalMeasure d = 1 := by
  by_cases hd2 : 2 ≤ d
  · rw [theorem_turboQuant_mse_eq hd2 0 x, optimalScalarCost_zero hd2]
    have hd0 : (d : ℝ) ≠ 0 := by positivity
    field_simp [hd0]
  · have hd1 : d = 1 := by omega
    subst hd1
    have hpw : ∀ Q : Matrix.orthogonalGroup (Fin 1) ℝ,
        ‖x.1 - turboQuantMseReconstruct 0 Q x.1‖ ^ 2 = 1 := by
      intro Q
      unfold turboQuantMseReconstruct turboQuantMseCodebook
      simp only [Nat.not_ofNat_le_one, not_le.mpr Nat.zero_lt_one, ↓reduceIte]
      rw [norm_sq_sub_turboQuantMse_eq 0 Q (fun _ ↦ 0) x.1]
      have hcard : (Finset.univ : Finset (Fin (2 ^ 0))) = {0} := by
        ext i; simp [Fin.eq_zero i]
      have hdist : ∀ t : ℝ, codebookDist (fun _ : Fin (2 ^ 0) ↦ (0 : ℝ)) t = t ^ 2 := by
        intro t; rw [codebookDist_eq]; simp
      simp_rw [hdist, ← coe_rotateUnitVec]
      have hnorm := mem_sphere_zero_iff_norm.mp (rotateUnitVec Q x).2
      have hsq : ‖(rotateUnitVec Q x).1‖ ^ 2 = 1 := by rw [hnorm, one_pow]
      rw [EuclideanSpace.norm_sq_eq] at hsq
      simpa [Real.norm_eq_abs, sq_abs] using hsq
    simp_rw [hpw]
    simp

/-- In dimension `d = 1` with `b ≥ 1`, `TurboQuant_mse` reconstructs `S⁰ = {-1, +1}` with zero
distortion. -/
private lemma turboQuant_mse_dim_one_of_pos {b : ℕ} (hb : 1 ≤ b)
    (x : sphere (0 : EuclideanSpace ℝ (Fin 1)) 1) :
    ∫ Q, ‖x.1 - turboQuantMseReconstruct b Q x.1‖ ^ 2
        ∂ProbabilityTheory.haarOrthogonalMeasure 1 = 0 := by
  have : NeZero (2 ^ b) := ⟨by positivity⟩
  have h2b : 2 ≤ 2 ^ b := by
    calc
      2 = 2 ^ 1 := by norm_num
      _ ≤ 2 ^ b := Nat.pow_le_pow_right (by norm_num) hb
  have hpw : ∀ Q : Matrix.orthogonalGroup (Fin 1) ℝ,
      ‖x.1 - turboQuantMseReconstruct b Q x.1‖ ^ 2 = 0 := by
    intro Q
    unfold turboQuantMseReconstruct turboQuantMseCodebook
    simp only [Nat.not_ofNat_le_one, hb, ↓reduceIte]
    rw [norm_sq_sub_turboQuantMse_eq b Q (fun i : Fin (2 ^ b) ↦ if i.val = 0 then -1 else 1) x.1]
    simp_rw [← coe_rotateUnitVec]
    have hnorm := mem_sphere_zero_iff_norm.mp (rotateUnitVec Q x).2
    have hsq : ((rotateUnitVec Q x).1 0) ^ 2 = 1 := by
      have h := congrArg (· ^ 2) hnorm
      rw [one_pow, EuclideanSpace.norm_sq_eq] at h
      simpa [Real.norm_eq_abs, sq_abs] using h
    have hval : (rotateUnitVec Q x).1 0 = -1 ∨ (rotateUnitVec Q x).1 0 = 1 := by
      rcases sq_eq_one_iff.mp hsq with h1 | h2
      · exact Or.inr h1
      · exact Or.inl h2
    simp only [Finset.univ_unique, Fin.default_eq_zero, Finset.sum_singleton]
    apply le_antisymm _ (codebookDist_nonneg _ _)
    rcases hval with hneg | hpos
    · refine (codebookDist_le _ _ ⟨0, by omega⟩).trans_eq ?_
      change ((rotateUnitVec Q x).1 0 - (if (0 : ℕ) = 0 then -1 else 1)) ^ 2 = 0
      rw [hneg]; norm_num
    · refine (codebookDist_le _ _ ⟨1, by omega⟩).trans_eq ?_
      change ((rotateUnitVec Q x).1 0 - (if (1 : ℕ) = 0 then -1 else 1)) ^ 2 = 0
      rw [hpos]; norm_num
  simp_rw [hpw]
  simp

/-- **Theorem 1 (`thrm_mse`) of `arXiv:2504.19874v1`**:
For EVERY dimension `d ≥ 1`, EVERY bit-width `b : ℕ`, and EVERY unit vector `x ∈ S^{d-1}`,
the expected reconstruction MSE of `TurboQuant_mse` satisfies
`D_mse = E[‖x - x̃‖₂²] ≤ (√3 * π / 2) / 4^b`. -/
theorem theorem_turboQuant_mse {d : ℕ} (hd : 1 ≤ d) (b : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∫ Q, ‖x.1 - turboQuantMseReconstruct b Q x.1‖ ^ 2
        ∂ProbabilityTheory.haarOrthogonalMeasure d ≤
      (Real.sqrt 3 * Real.pi / 2) / (4 : ℝ) ^ b := by
  by_cases hd2 : 2 ≤ d
  · rw [theorem_turboQuant_mse_eq hd2 b x]
    exact d_mul_optimalScalarCost_le hd2 b
  · have hd1 : d = 1 := by omega
    subst hd1
    rcases Nat.eq_zero_or_pos b with rfl | hb
    · rw [theorem_turboQuant_mse_zeroBit le_rfl x, pow_zero, div_one]
      have h3 : (1 : ℝ) < Real.sqrt 3 := by
        rw [Real.lt_sqrt (by norm_num)]; norm_num
      have hpi : (3 : ℝ) < Real.pi := Real.pi_gt_three
      nlinarith
    · rw [turboQuant_mse_dim_one_of_pos hb x]
      positivity

/-- **Theorem 1 (`thrm_mse`, refined `b = 1` bound)**:
For every `d ≥ 1` and `x ∈ S^{d-1}`, the 1-bit `TurboQuant_mse` distortion satisfies
`D_mse ≤ 1 - 2 / π` (`≈ 0.3634`). -/
theorem theorem_turboQuant_mse_oneBit {d : ℕ} (hd : 1 ≤ d)
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) :
    ∫ Q, ‖x.1 - turboQuantMseReconstruct 1 Q x.1‖ ^ 2
        ∂ProbabilityTheory.haarOrthogonalMeasure d ≤ 1 - 2 / Real.pi := by
  by_cases hd2 : 2 ≤ d
  · rw [theorem_turboQuant_mse_eq hd2 1 x]
    exact d_mul_optimalScalarCost_one_le hd2
  · have hd1 : d = 1 := by omega
    subst hd1
    rw [turboQuant_mse_dim_one_of_pos le_rfl x]
    have hpi : (2 : ℝ) < Real.pi := by linarith [Real.pi_gt_three]
    rw [sub_nonneg, div_le_one Real.pi_pos]
    exact hpi.le

/-! ### Section 2: Exact Inner-Product Bias of 1-Bit `TurboQuant_mse` (Section 3.2) -/

/-- Exact evaluation of the symmetric 1-bit `TurboQuant_mse` estimator on `x ∈ S^{d-1}`:
every coordinate `j` is mapped to `oneBitCentroid d * qjlSign ((Q · x)_j)` (up to zero-measure
sign tie at `0`). -/
private lemma oneBit_dequant_inner_self {d : ℕ} (hd : 2 ≤ d)
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ⟪x, turboQuantMseDeQuant 1 Q (oneBitCodebook d)
        (turboQuantMseQuant 1 Q (oneBitCodebook d) x)⟫ =
      oneBitCentroid d * ∑ j : Fin d, |Matrix.UnitaryGroup.toLinearIsometryEquiv Q x j| := by
  have : NeZero (2 ^ 1) := ⟨by norm_num⟩
  have hc0 := oneBitCentroid_nonneg hd
  let U := Matrix.UnitaryGroup.toLinearIsometryEquiv Q
  let y := U x
  let idx := turboQuantMseQuant 1 Q (oneBitCodebook d) x
  let yTilde : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦ oneBitCodebook d (idx j)
  have h1 : ⟪x, U.symm yTilde⟫ = ⟪y, yTilde⟫ := by
    rw [← U.inner_map_map x (U.symm yTilde), U.apply_symm_apply]
  change ⟪x, U.symm yTilde⟫ = oneBitCentroid d * ∑ j : Fin d, |y j|
  rw [h1, PiLp.inner_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp only [RCLike.inner_apply, conj_trivial, yTilde]
  have hval : oneBitCodebook d (idx j) * y j = oneBitCentroid d * |y j| := by
    have hmin0 := nearestCentroidIdx_spec (oneBitCodebook d) (y j) ⟨0, by norm_num⟩
    have hmin1 := nearestCentroidIdx_spec (oneBitCodebook d) (y j) ⟨1, by norm_num⟩
    have hidx : idx j = nearestCentroidIdx (oneBitCodebook d) (y j) := rfl
    rw [hidx]
    generalize hk : nearestCentroidIdx (oneBitCodebook d) (y j) = k
    rw [hk] at hmin0 hmin1
    fin_cases k
    · -- `k = 0`: centroid is `-c_d`, so `(y j + c_d)^2 ≤ (y j - c_d)^2`, hence `c_d * y j ≤ 0`.
      simp only [oneBitCodebook_apply, ↓reduceIte, one_ne_zero, sub_neg_eq_add] at hmin1 ⊢
      rcases hc0.eq_or_lt with hcz | hcpos
      · rw [← hcz]; simp
      · have hy_np : y j ≤ 0 := by nlinarith
        rw [abs_of_nonpos hy_np]; ring
    · -- `k = 1`: centroid is `+c_d`, so `(y j - c_d)^2 ≤ (y j + c_d)^2`, hence `0 ≤ c_d * y j`.
      simp only [oneBitCodebook_apply, ↓reduceIte, one_ne_zero, sub_neg_eq_add] at hmin0 ⊢
      rcases hc0.eq_or_lt with hcz | hcpos
      · rw [← hcz]; simp
      · have hy_nn : 0 ≤ y j := by nlinarith
        rw [abs_of_nonneg hy_nn]
  exact hval

/-- **Section 3.2 exact 1-bit inner-product bias**:
For every `d ≥ 2`, `x ∈ S^{d-1}`, and `y ∈ ℝ^d`, the symmetric 1-bit `TurboQuant_mse` quantizer
satisfies `E_Q[⟨y, x̃_mse⟩] = (d * c_d²) * ⟨y, x⟩`, where `c_d = E[|X_1|]`. -/
theorem turboQuantMse_oneBit_inner_bias {d : ℕ} (hd : 2 ≤ d)
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ Q, ⟪y, turboQuantMseDeQuant 1 Q (oneBitCodebook d)
          (turboQuantMseQuant 1 Q (oneBitCodebook d) x.1)⟫
        ∂ProbabilityTheory.haarOrthogonalMeasure d =
      ((d : ℝ) * oneBitCentroid d ^ 2) * ⟪y, x.1⟫ := by
  let xHat : Matrix.orthogonalGroup (Fin d) ℝ → EuclideanSpace ℝ (Fin d) := fun Q ↦
    turboQuantMseDeQuant 1 Q (oneBitCodebook d) (turboQuantMseQuant 1 Q (oneBitCodebook d) x.1)
  have hxnorm : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  let yPerp : EuclideanSpace ℝ (Fin d) := y - ⟪y, x.1⟫ • x.1
  have horth : ⟪yPerp, x.1⟫ = 0 := by
    simp only [yPerp, inner_sub_left, inner_smul_left, RCLike.conj_to_real,
      real_inner_self_eq_norm_sq, hxnorm, one_pow, mul_one, sub_self]
  have hy_decomp : y = ⟪y, x.1⟫ • x.1 + yPerp := by simp [yPerp]
  -- Bound `‖xHat Q‖` uniformly so all inner-product functions are integrable under Haar measure.
  have hxHat_bound : ∀ Q, ‖xHat Q‖ ≤ Real.sqrt (d : ℝ) := by
    intro Q
    have hnorm_eq : ‖xHat Q‖ =
        ‖(WithLp.toLp 2 fun j : Fin d ↦
          oneBitCodebook d (turboQuantMseQuant 1 Q (oneBitCodebook d) x.1 j))‖ := by
      dsimp only [xHat, turboQuantMseDeQuant]
      exact LinearIsometryEquiv.norm_map _ _
    rw [hnorm_eq, EuclideanSpace.norm_eq]
    refine Real.sqrt_le_sqrt ?_
    calc
      ∑ j : Fin d, ‖oneBitCodebook d (turboQuantMseQuant 1 Q (oneBitCodebook d) x.1 j)‖ ^ 2
        ≤ ∑ _j : Fin d, (1 : ℝ) := by
          refine Finset.sum_le_sum fun j _ ↦ ?_
          have hmem := (mem_admissibleCodebooks_iff.mp (oneBitCodebook_mem hd)).2
            (turboQuantMseQuant 1 Q (oneBitCodebook d) x.1 j)
          rw [Real.norm_eq_abs, sq_abs]
          nlinarith [hmem.1, hmem.2]
      _ = (d : ℝ) := by simp
  have hmeas_xHat : ∀ v : EuclideanSpace ℝ (Fin d),
      Measurable (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦ ⟪v, xHat Q⟫) := by
    intro v
    have h1 : ∀ Q, ⟪v, xHat Q⟫ =
        ∑ j : Fin d, oneBitCodebook d (turboQuantMseQuant 1 Q (oneBitCodebook d) x.1 j) *
          (Matrix.UnitaryGroup.toLinearIsometryEquiv Q v j) := by
      intro Q
      dsimp only [xHat, turboQuantMseDeQuant]
      rw [← (Matrix.UnitaryGroup.toLinearIsometryEquiv Q).inner_map_map v _,
        LinearIsometryEquiv.apply_symm_apply, PiLp.inner_apply]
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      simp [RCLike.inner_apply, conj_trivial]
    simp_rw [h1]
    refine Finset.measurable_sum _ fun j _ ↦ Measurable.mul ?_ ?_
    · have hcoord : Measurable (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
          Matrix.UnitaryGroup.toLinearIsometryEquiv Q x.1 j) := by
        simp_rw [← coe_rotateUnitVec]
        exact (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val).comp
          (continuous_rotateUnitVec x)).measurable
      have hfn : Measurable (fun t : ℝ ↦
          oneBitCodebook d (nearestCentroidIdx (oneBitCodebook d) t)) :=
        (measurable_of_countable (oneBitCodebook d)).comp
          (measurable_nearestCentroidIdx (oneBitCodebook d))
      exact hfn.comp hcoord
    · have hv : Continuous (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
          Matrix.UnitaryGroup.toLinearIsometryEquiv Q v j) := by
        have heq : (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
              Matrix.UnitaryGroup.toLinearIsometryEquiv Q v j) =
            fun Q ↦ (Q.1.mulVec v.ofLp) j := by
          ext Q; rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
        rw [heq]
        exact (continuous_apply j).comp (continuous_subtype_val.matrix_mulVec continuous_const)
      exact hv.measurable
  have hint_xHat : ∀ v : EuclideanSpace ℝ (Fin d),
      Integrable (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦ ⟪v, xHat Q⟫)
        (ProbabilityTheory.haarOrthogonalMeasure d) := fun v ↦
    Integrable.of_bound (hmeas_xHat v).aestronglyMeasurable (‖v‖ * Real.sqrt (d : ℝ))
      (Eventually.of_forall fun Q ↦ by
        rw [Real.norm_eq_abs]
        exact (abs_real_inner_le_norm v (xHat Q)).trans
          (mul_le_mul_of_nonneg_left (hxHat_bound Q) (norm_nonneg v)))
  -- Orthogonal part vanishes by Householder reflection invariance of `haarOrthogonalMeasure`.
  have hperp_zero : ∫ Q, ⟪yPerp, xHat Q⟫ ∂ProbabilityTheory.haarOrthogonalMeasure d = 0 := by
    by_cases hyp : yPerp = 0
    · simp [hyp]
    · -- Reflection across `(ℝ ∙ yPerp)ᗮ` fixes `x` and negates `yPerp`.
      let ref : EuclideanSpace ℝ (Fin d) ≃ₗᵢ[ℝ] EuclideanSpace ℝ (Fin d) :=
        (ℝ ∙ yPerp)ᗮ.reflection
      let Hmat : Matrix (Fin d) (Fin d) ℝ :=
        LinearMap.toMatrix (EuclideanSpace.basisFun (Fin d) ℝ).toBasis
          (EuclideanSpace.basisFun (Fin d) ℝ).toBasis ref.toLinearMap
      have hH_orth : Hmat ∈ Matrix.orthogonalGroup (Fin d) ℝ := by
        rw [Matrix.mem_orthogonalGroup_iff']
        ext i j
        have hinner := ref.inner_map_map (EuclideanSpace.single i (1 : ℝ))
          (EuclideanSpace.single j (1 : ℝ))
        have hcol : ∀ k : Fin d, ref (EuclideanSpace.single k (1 : ℝ)) =
            WithLp.toLp 2 (fun r ↦ Hmat r k) := by
          intro k; ext r
          simp only [Hmat, LinearMap.toMatrix_apply,
            OrthonormalBasis.coe_toBasis_repr_apply, EuclideanSpace.basisFun_repr,
            OrthonormalBasis.coe_toBasis, EuclideanSpace.basisFun_apply]
          rfl
        rw [hcol i, hcol j, PiLp.inner_apply] at hinner
        simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.one_apply,
          EuclideanSpace.inner_single_left, one_mul,
          RCLike.inner_apply, conj_trivial] at hinner ⊢
        have hcomm : ∑ k : Fin d, Hmat k i * Hmat k j = ∑ k : Fin d, Hmat k j * Hmat k i :=
          Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
        rw [hcomm]
        simpa [eq_comm] using hinner
      let H : Matrix.orthogonalGroup (Fin d) ℝ := ⟨Hmat, hH_orth⟩
      have hH_apply : ∀ v : EuclideanSpace ℝ (Fin d),
          Matrix.UnitaryGroup.toLinearIsometryEquiv H v = ref v := by
        intro v
        ext r
        rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
        simp only [Matrix.mulVec, dotProduct, H, Hmat,
          LinearMap.toMatrix_apply, OrthonormalBasis.coe_toBasis_repr_apply,
          EuclideanSpace.basisFun_repr, OrthonormalBasis.coe_toBasis,
          EuclideanSpace.basisFun_apply]
        have hv : v = ∑ k : Fin d, v k • EuclideanSpace.single k (1 : ℝ) := by
          ext i; simp [Pi.single_apply]
        conv_rhs => rw [hv]
        simp only [map_sum, map_smul, WithLp.ofLp_sum, Finset.sum_apply,
          WithLp.ofLp_smul, Pi.smul_apply, smul_eq_mul]
        exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _
      have hHx : Matrix.UnitaryGroup.toLinearIsometryEquiv H x.1 = x.1 := by
        rw [hH_apply]
        have hx_mem : x.1 ∈ (ℝ ∙ yPerp)ᗮ := by
          rw [Submodule.mem_orthogonal_singleton_iff_inner_right]
          exact horth
        exact Submodule.reflection_mem_subspace_eq_self hx_mem
      have hHy : Matrix.UnitaryGroup.toLinearIsometryEquiv H yPerp = -yPerp := by
        rw [hH_apply]
        have hy_mem : yPerp ∈ (ℝ ∙ yPerp)ᗮᗮ := by
          rw [Submodule.orthogonal_orthogonal]
          exact Submodule.mem_span_singleton_self yPerp
        exact Submodule.reflection_mem_subspace_orthogonalComplement_eq_neg hy_mem
      have hneg_eq : ∀ Q : Matrix.orthogonalGroup (Fin d) ℝ,
          ⟪yPerp, xHat (Q * H)⟫ = -⟪yPerp, xHat Q⟫ := by
        intro Q
        dsimp only [xHat, turboQuantMseDeQuant, turboQuantMseQuant]
        rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, hHx]
        set yTilde : EuclideanSpace ℝ (Fin d) := WithLp.toLp 2 fun j ↦
          oneBitCodebook d (nearestCentroidIdx (oneBitCodebook d)
            (Matrix.UnitaryGroup.toLinearIsometryEquiv Q x.1 j))
        rw [← (Matrix.UnitaryGroup.toLinearIsometryEquiv (Q * H)).inner_map_map yPerp _,
          LinearIsometryEquiv.apply_symm_apply,
          ← (Matrix.UnitaryGroup.toLinearIsometryEquiv Q).inner_map_map yPerp _,
          LinearIsometryEquiv.apply_symm_apply,
          Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, hHy, map_neg, inner_neg_left]
      have hinv := integral_mul_right_eq_self
        (μ := ProbabilityTheory.haarOrthogonalMeasure d) (fun Q ↦ ⟪yPerp, xHat Q⟫) H
      simp_rw [hneg_eq, integral_neg] at hinv
      linarith
  -- Compute the `x`-direction part via `oneBit_dequant_inner_self` and Lemma 1!
  have hself : ∫ Q, ⟪x.1, xHat Q⟫ ∂ProbabilityTheory.haarOrthogonalMeasure d =
      (d : ℝ) * oneBitCentroid d ^ 2 := by
    simp_rw [show ∀ Q, ⟪x.1, xHat Q⟫ =
      oneBitCentroid d * ∑ j : Fin d, |(rotateUnitVec Q x).1 j| from
      fun Q ↦ by rw [oneBit_dequant_inner_self hd Q x.1]; simp_rw [← coe_rotateUnitVec]]
    rw [integral_const_mul]
    have hint_j : ∀ j : Fin d,
        Integrable (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
          |(rotateUnitVec Q x).1 j|)
          (ProbabilityTheory.haarOrthogonalMeasure d) := fun j ↦
      (continuous_abs.comp (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp
        continuous_subtype_val).comp (continuous_rotateUnitVec x))).integrable_of_hasCompactSupport
        (HasCompactSupport.of_compactSpace _)
    rw [integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
    have heach : ∀ j : Fin d,
        ∫ Q, |(rotateUnitVec Q x).1 j|
            ∂ProbabilityTheory.haarOrthogonalMeasure d = oneBitCentroid d := by
      intro j
      have hlaw := map_coord_rotateUnitVec_haarOrthogonalMeasure hd x j
      have h1 : ∫ Q, |(rotateUnitVec Q x).1 j|
            ∂ProbabilityTheory.haarOrthogonalMeasure d =
          ∫ t, |t| ∂((ProbabilityTheory.haarOrthogonalMeasure d).map
            (fun Q ↦ (rotateUnitVec Q x).1 j)) := by
        symm
        refine integral_map ?_ continuous_abs.aestronglyMeasurable
        exact (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp continuous_subtype_val).comp
          (continuous_rotateUnitVec x)).aemeasurable
      rw [h1, hlaw, integral_withDensity_eq_integral_toReal_smul (by fun_prop)
        (Eventually.of_forall fun _ ↦ ENNReal.ofReal_lt_top)]
      have hcomm : (∫ t, (ENNReal.ofReal (sphereCoordPDF d t)).toReal • |t|) =
          ∫ t, |t| * sphereCoordPDF d t := by
        refine integral_congr_ae (Eventually.of_forall fun t ↦ ?_)
        dsimp only
        rw [ENNReal.toReal_ofReal (sphereCoordPDF_nonneg hd t), smul_eq_mul, mul_comm]
      rw [hcomm, integral_abs_mul_sphereCoordPDF hd]
      exact (oneBitCentroid_eq d).symm
    simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
    ring
  have hsplit : ∀ Q, ⟪y, xHat Q⟫ = ⟪y, x.1⟫ * ⟪x.1, xHat Q⟫ + ⟪yPerp, xHat Q⟫ := by
    intro Q
    conv_lhs => rw [hy_decomp]
    rw [inner_add_left, inner_smul_left, RCLike.conj_to_real]
  change ∫ Q, ⟪y, xHat Q⟫ ∂ProbabilityTheory.haarOrthogonalMeasure d = _
  simp_rw [hsplit]
  rw [integral_add ((hint_xHat x.1).const_mul _) (hint_xHat yPerp), integral_const_mul,
    hself, hperp_zero, add_zero]
  ring

/-- The 1-bit multiplicative bias factor `d · c_d²` converges to `2 / π` as `d → ∞`
(Section 3.2 of `arXiv:2504.19874v1`). -/
theorem tendsto_oneBit_inner_bias_factor :
    Tendsto (fun d : ℕ ↦ (d : ℝ) * oneBitCentroid d ^ 2) atTop (𝓝 (2 / Real.pi)) := by
  have h1 : Tendsto (fun d : ℕ ↦
      ((2 : ℝ) * (sphereCoordConst d / Real.sqrt (d : ℝ)) * ((d : ℝ) / ((d : ℝ) - 1))) ^ 2)
      atTop (𝓝 ((2 * (Real.sqrt (2 * Real.pi))⁻¹ * 1) ^ 2)) := by
    have hratio : Tendsto (fun d : ℕ ↦ (d : ℝ) / ((d : ℝ) - 1)) atTop (𝓝 1) := by
      have hinv : Tendsto (fun d : ℕ ↦ (1 : ℝ) - (d : ℝ)⁻¹) atTop (𝓝 1) := by
        simpa using (tendsto_const_nhds (x := (1 : ℝ))).sub
          (tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop)
      have h2 := hinv.inv₀ one_ne_zero
      rw [inv_one] at h2
      refine h2.congr' ?_
      filter_upwards [eventually_ge_atTop 2] with d hd
      have hd_ge : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
      have hd0 : (d : ℝ) ≠ 0 := by linarith
      have hd1 : (d : ℝ) - 1 ≠ 0 := by linarith
      field_simp [hd0, hd1]
    exact (((tendsto_const_nhds.mul tendsto_sphereCoordConst_div_sqrt).mul hratio).pow 2)
  have hlim_eq : (2 * (Real.sqrt (2 * Real.pi))⁻¹ * 1) ^ 2 = 2 / Real.pi := by
    rw [mul_one, mul_pow, inv_pow, Real.sq_sqrt (by positivity)]
    field_simp [Real.pi_pos.ne']
  rw [hlim_eq] at h1
  refine h1.congr' ?_
  filter_upwards [eventually_ge_atTop 2] with d hd
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  have hd1 : (d : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
    linarith
  rw [oneBitCentroid_eq, mul_pow, mul_pow, div_pow, div_pow, Real.sq_sqrt hd_pos.le]
  field_simp [hd_pos.ne', hd1]

/-! ### Section 3: Algorithm 2 (`TurboQuant_prod`) and Theorem 2 (`thrm_prod`) -/

/-- Joint probability measure `(Π, S) ∼ Haar(O(d)) ⊗ 𝒩(0, 1)^{d × d}` for `TurboQuant_prod`
(lines 2–3 of Algorithm 2). -/
def turboQuantProdMeasure (d : ℕ) :
    Measure (Matrix.orthogonalGroup (Fin d) ℝ × (Fin d → Fin d → ℝ)) :=
  (ProbabilityTheory.haarOrthogonalMeasure d).prod (qjlMatrixMeasure d)

instance instIsProbabilityMeasureTurboQuantProd (d : ℕ) :
    IsProbabilityMeasure (turboQuantProdMeasure d) := by
  unfold turboQuantProdMeasure; infer_instance

/-- **Algorithm 2 (`alg_turboquant_prod`, `Quant_prod`)**:
Applies `(b - 1)`-bit `TurboQuant_mse`, computes residual `r = x - x̃_mse`, and returns
`(idx, sign(S · r), ‖r‖₂)`. -/
def turboQuantProdQuant {d : ℕ} (b : ℕ) (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (S : Fin d → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    (Fin d → Fin (2 ^ (b - 1))) × (Fin d → ℝ) × ℝ :=
  let c := turboQuantMseCodebook d (b - 1)
  let idx := turboQuantMseQuant (b - 1) Q c x
  let r := x - turboQuantMseDeQuant (b - 1) Q c idx
  (idx, qjlQuant (Matrix.of S) r, ‖r‖)

/-- **Algorithm 2 (`alg_turboquant_prod`, `DeQuant_prod`)**:
Reconstructs `x̃_mse + ‖r‖₂ · Q_qjl⁻¹(qjl)`. -/
def turboQuantProdDeQuant {d : ℕ} (b : ℕ) (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (S : Fin d → Fin d → ℝ) (code : (Fin d → Fin (2 ^ (b - 1))) × (Fin d → ℝ) × ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  let c := turboQuantMseCodebook d (b - 1)
  let xMse := turboQuantMseDeQuant (b - 1) Q c code.1
  let xQjl := code.2.2 • qjlDeQuant (Matrix.of S) code.2.1
  xMse + xQjl

/-- End-to-end `TurboQuant_prod` reconstruction `DeQuant_prod (Quant_prod x)`. -/
def turboQuantProdReconstruct {d : ℕ} (b : ℕ) (Q : Matrix.orthogonalGroup (Fin d) ℝ)
    (S : Fin d → Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  turboQuantProdDeQuant b Q S (turboQuantProdQuant b Q S x)

/-- Measurability of `turboQuantMseReconstruct` in `Q ∈ O(d)`. -/
private lemma measurable_turboQuantMseReconstruct {d : ℕ} (b : ℕ)
    (x : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
      turboQuantMseReconstruct b Q x) := by
  have : NeZero (2 ^ b) := ⟨by positivity⟩
  let c := turboQuantMseCodebook d b
  have hrot : ∀ v : EuclideanSpace ℝ (Fin d),
      Continuous (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
        Matrix.UnitaryGroup.toLinearIsometryEquiv Q v) := fun v ↦ by
    have heq : (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦
          Matrix.UnitaryGroup.toLinearIsometryEquiv Q v) =
        fun Q ↦ WithLp.toLp 2 (Q.1.mulVec v.ofLp) := by
      ext Q i
      rw [Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
    rw [heq]
    exact (PiLp.continuous_toLp 2 _).comp (continuous_subtype_val.matrix_mulVec continuous_const)
  have hsymm : ∀ (Q : Matrix.orthogonalGroup (Fin d) ℝ) (v : EuclideanSpace ℝ (Fin d)),
      (Matrix.UnitaryGroup.toLinearIsometryEquiv Q).symm v =
        WithLp.toLp 2 (Q⁻¹.1.mulVec v.ofLp) := fun Q v ↦ by
    have hinv : (Matrix.UnitaryGroup.toLinearIsometryEquiv Q).symm v =
        Matrix.UnitaryGroup.toLinearIsometryEquiv Q⁻¹ v := by
      apply (Matrix.UnitaryGroup.toLinearIsometryEquiv Q).injective
      rw [LinearIsometryEquiv.apply_symm_apply,
        ← Matrix.UnitaryGroup.toLinearIsometryEquiv_mul_apply, mul_inv_cancel]
      simp
    rw [hinv, Matrix.UnitaryGroup.toLinearIsometryEquiv_apply]
  have heq : (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦ turboQuantMseReconstruct b Q x) =
      fun Q ↦ WithLp.toLp 2 (Q⁻¹.1.mulVec fun j ↦
        c (nearestCentroidIdx c (Matrix.UnitaryGroup.toLinearIsometryEquiv Q x j))) := by
    funext Q
    unfold turboQuantMseReconstruct turboQuantMseDeQuant turboQuantMseQuant
    exact hsymm Q _
  rw [heq]
  refine (PiLp.continuous_toLp 2 _).measurable.comp ?_
  refine Measurable.of_eval fun i ↦ ?_
  simp only [Matrix.mulVec, dotProduct]
  refine Finset.measurable_sum _ fun j _ ↦ Measurable.mul ?_ ?_
  · have hentry : Continuous (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦ Q⁻¹.1 i j) := by
      have hmul : (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦ Q⁻¹.1 i j) =
          fun Q ↦ (Q⁻¹.1.mulVec (Pi.single j (1 : ℝ))) i := by
        funext Q; simp [Matrix.mulVec, dotProduct, Pi.single_apply]
      rw [hmul]
      exact (continuous_apply i).comp
        ((continuous_subtype_val.comp continuous_inv).matrix_mulVec continuous_const)
    exact hentry.measurable
  · exact ((measurable_of_countable c).comp (measurable_nearestCentroidIdx c)).comp
      (((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.comp (hrot x)).measurable)

/-- Uniform norm bound `‖turboQuantMseReconstruct b Q x‖ ≤ √d` for all `d, b, Q, x`. -/
private lemma norm_turboQuantMseReconstruct_le {d : ℕ} (b : ℕ)
    (Q : Matrix.orthogonalGroup (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    ‖turboQuantMseReconstruct b Q x‖ ≤ Real.sqrt (d : ℝ) := by
  have hc_mem : ∀ i : Fin (2 ^ b), turboQuantMseCodebook d b i ∈ Icc (-1 : ℝ) 1 := by
    intro i
    unfold turboQuantMseCodebook
    split_ifs with hd hb
    · exact (mem_admissibleCodebooks_iff.mp (optimalCodebook_mem hd b)).2 i
    · dsimp only; split_ifs <;> constructor <;> norm_num
    · constructor <;> norm_num
  unfold turboQuantMseReconstruct turboQuantMseDeQuant
  rw [LinearIsometryEquiv.norm_map, EuclideanSpace.norm_eq]
  refine Real.sqrt_le_sqrt ?_
  calc
    ∑ j : Fin d, ‖turboQuantMseCodebook d b
        (turboQuantMseQuant b Q (turboQuantMseCodebook d b) x j)‖ ^ 2
      ≤ ∑ _j : Fin d, (1 : ℝ) := by
        refine Finset.sum_le_sum fun j _ ↦ ?_
        have hmem := hc_mem (turboQuantMseQuant b Q (turboQuantMseCodebook d b) x j)
        rw [Real.norm_eq_abs, sq_abs]
        nlinarith [hmem.1, hmem.2]
    _ = (d : ℝ) := by simp

private lemma memLp_finset_sum_aux {Ω ι : Type*} [MeasurableSpace Ω] {μ : Measure Ω}
    [IsFiniteMeasure μ] {s : Finset ι} {f : ι → Ω → ℝ} {p : ℝ≥0∞}
    (hf : ∀ i ∈ s, MemLp (f i) p μ) :
    MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [memLp_const (0 : ℝ) (p := p) (μ := μ)]
  | insert a s ha ih =>
    have h1 : MemLp (f a) p μ := hf a (Finset.mem_insert_self a s)
    have h2 : MemLp (fun ω ↦ ∑ i ∈ s, f i ω) p μ :=
      ih fun i hi ↦ hf i (Finset.mem_insert_of_mem hi)
    have hsum : (fun ω ↦ ∑ i ∈ insert a s, f i ω) = fun ω ↦ f a ω + ∑ i ∈ s, f i ω := by
      funext ω; exact Finset.sum_insert ha
    rw [hsum]
    exact h1.add h2

/-- Dominating `L²`-integrable envelope for the QJL inner-product term independent of `Q`. -/
private lemma memLp_qjl_envelope {d : ℕ} (y : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun S : Fin d → Fin d → ℝ ↦
      (d : ℝ)⁻¹ * Real.sqrt (Real.pi / 2) * ∑ i : Fin d, |S i ⬝ᵥ y.ofLp|)
      2 (qjlMatrixMeasure d) := by
  refine MemLp.const_mul ?_ _
  refine memLp_finset_sum_aux fun i _ ↦ ?_
  refine MemLp.abs ?_
  simp only [dotProduct]
  refine memLp_finset_sum_aux fun j _ ↦ ?_
  refine MemLp.mul_const ?_ (y.ofLp j)
  have hmp_row : MeasurePreserving (fun S : Fin d → Fin d → ℝ ↦ S i)
      (qjlMatrixMeasure d) (qjlRowMeasure d) := by
    rw [qjlMatrixMeasure_eq]
    exact measurePreserving_eval (fun _ : Fin d ↦ qjlRowMeasure d) i
  have hmp_entry : MeasurePreserving (fun row : Fin d → ℝ ↦ row j)
      (qjlRowMeasure d) (gaussianReal 0 1) := by
    rw [qjlRowMeasure_eq]
    exact measurePreserving_eval (fun _ : Fin d ↦ gaussianReal 0 1) j
  exact (memLp_id_gaussianReal 2).comp_measurePreserving (hmp_entry.comp hmp_row)

private lemma measurable_mat_entry {d : ℕ} (i j : Fin d) :
    Measurable (fun S : Fin d → Fin d → ℝ ↦ S i j) :=
  (measurable_pi_apply j).comp (measurable_pi_apply i)

/-- Joint measurability of `(Q, S) ↦ ⟪y, turboQuantProdReconstruct b Q S x⟫`. -/
private lemma measurable_inner_turboQuantProdReconstruct {d : ℕ} (b : ℕ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun p : Matrix.orthogonalGroup (Fin d) ℝ × (Fin d → Fin d → ℝ) ↦
      ⟪y, turboQuantProdReconstruct b p.1 p.2 x⟫) := by
  let r : Matrix.orthogonalGroup (Fin d) ℝ → EuclideanSpace ℝ (Fin d) :=
    fun Q ↦ x - turboQuantMseReconstruct (b - 1) Q x
  have hr_meas : Measurable r :=
    measurable_const.sub (measurable_turboQuantMseReconstruct (b - 1) x)
  have heq : (fun p : Matrix.orthogonalGroup (Fin d) ℝ × (Fin d → Fin d → ℝ) ↦
        ⟪y, turboQuantProdReconstruct b p.1 p.2 x⟫) =
      fun p ↦ ⟪y, turboQuantMseReconstruct (b - 1) p.1 x⟫ +
        ‖r p.1‖ * ((d : ℝ)⁻¹ * ∑ i : Fin d,
          Real.sqrt (Real.pi / 2) * (p.2 i ⬝ᵥ y.ofLp) * qjlSign (p.2 i ⬝ᵥ (r p.1).ofLp)) := by
    ext ⟨Q, S⟩
    dsimp only [turboQuantProdReconstruct, turboQuantProdDeQuant, turboQuantProdQuant,
      turboQuantMseReconstruct, r]
    rw [inner_add_right, inner_smul_right, inner_qjlDeQuant_qjlQuant (Matrix.of S)]
    rfl
  rw [heq]
  refine Measurable.add ?_ (Measurable.mul ?_ ?_)
  · exact (continuous_const.inner continuous_id).measurable.comp
      ((measurable_turboQuantMseReconstruct (b - 1) x).comp measurable_fst)
  · exact continuous_norm.measurable.comp (hr_meas.comp measurable_fst)
  · refine measurable_const.mul (Finset.measurable_sum _ fun i _ ↦ ?_)
    refine Measurable.mul (measurable_const.mul ?_) ?_
    · simp only [dotProduct]
      refine Finset.measurable_sum _ fun j _ ↦ Measurable.mul ?_ measurable_const
      exact (measurable_mat_entry i j).comp measurable_snd
    · refine measurable_qjlSign.comp ?_
      simp only [dotProduct]
      refine Finset.measurable_sum _ fun j _ ↦ Measurable.mul ?_ ?_
      · exact (measurable_mat_entry i j).comp measurable_snd
      · exact ((EuclideanSpace.proj (𝕜 := ℝ) j).continuous.measurable.comp hr_meas).comp
          measurable_fst

/-- Pointwise envelope bound for the QJL inner-product residual estimator. -/
private lemma abs_inner_qjlDeQuant_qjlQuant_le {d : ℕ} (S : Fin d → Fin d → ℝ)
    (r y : EuclideanSpace ℝ (Fin d)) :
    |⟪y, qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) r)⟫| ≤
      (d : ℝ)⁻¹ * Real.sqrt (Real.pi / 2) * ∑ i : Fin d, |S i ⬝ᵥ y.ofLp| := by
  rw [inner_qjlDeQuant_qjlQuant (Matrix.of S) r y, abs_mul,
    abs_of_nonneg (inv_nonneg.mpr (Nat.cast_nonneg d))]
  have hsum :
      |∑ i : Fin d, Real.sqrt (Real.pi / 2) * ((Matrix.of S) i ⬝ᵥ y.ofLp) *
          qjlSign ((Matrix.of S) i ⬝ᵥ r.ofLp)| ≤
        Real.sqrt (Real.pi / 2) * ∑ i : Fin d, |S i ⬝ᵥ y.ofLp| := by
    calc
      |∑ i : Fin d, Real.sqrt (Real.pi / 2) * ((Matrix.of S) i ⬝ᵥ y.ofLp) *
            qjlSign ((Matrix.of S) i ⬝ᵥ r.ofLp)|
        ≤ ∑ i : Fin d, |Real.sqrt (Real.pi / 2) * ((Matrix.of S) i ⬝ᵥ y.ofLp) *
            qjlSign ((Matrix.of S) i ⬝ᵥ r.ofLp)| := Finset.abs_sum_le_sum_abs _ _
      _ = ∑ i : Fin d, Real.sqrt (Real.pi / 2) * |S i ⬝ᵥ y.ofLp| := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [abs_mul, abs_mul, abs_qjlSign, mul_one, abs_of_nonneg (Real.sqrt_nonneg _)]
          rfl
      _ = Real.sqrt (Real.pi / 2) * ∑ i : Fin d, |S i ⬝ᵥ y.ofLp| := (Finset.mul_sum _ _ _).symm
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left hsum (inv_nonneg.mpr (Nat.cast_nonneg d))

/-- **Theorem 2 (`thrm_prod`, part 1 — Unbiasedness) of `arXiv:2504.19874v1`**:
For every `d ≥ 1`, `b ≥ 1`, `x ∈ S^{d-1}`, and `y ∈ ℝ^d`,
`E[⟨y, DeQuant_prod(Quant_prod(x))⟩] = ⟨y, x⟩`. -/
theorem theorem_turboQuant_prod_unbiased {d : ℕ} (hd : 1 ≤ d) {b : ℕ} (_hb : 1 ≤ b)
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ p, ⟪y, turboQuantProdReconstruct b p.1 p.2 x.1⟫ ∂turboQuantProdMeasure d = ⟪y, x.1⟫ := by
  let r : Matrix.orthogonalGroup (Fin d) ℝ → EuclideanSpace ℝ (Fin d) :=
    fun Q ↦ x.1 - turboQuantMseReconstruct (b - 1) Q x.1
  let env : (Fin d → Fin d → ℝ) → ℝ :=
    fun S ↦ (d : ℝ)⁻¹ * Real.sqrt (Real.pi / 2) * ∑ i : Fin d, |S i ⬝ᵥ y.ofLp|
  have hxnorm : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hr_bound : ∀ Q, ‖r Q‖ ≤ 1 + Real.sqrt (d : ℝ) := fun Q ↦
    (norm_sub_le x.1 _).trans (by linarith [hxnorm, norm_turboQuantMseReconstruct_le (b - 1) Q x.1])
  have hint_env : Integrable env (qjlMatrixMeasure d) :=
    (memLp_qjl_envelope y).integrable one_le_two
  have hint_prod : Integrable
      (fun p : Matrix.orthogonalGroup (Fin d) ℝ × (Fin d → Fin d → ℝ) ↦
        ⟪y, turboQuantProdReconstruct b p.1 p.2 x.1⟫)
      (turboQuantProdMeasure d) := by
    have hdom : Integrable
        (fun p : Matrix.orthogonalGroup (Fin d) ℝ × (Fin d → Fin d → ℝ) ↦
          ‖y‖ * Real.sqrt (d : ℝ) + (1 + Real.sqrt (d : ℝ)) * env p.2)
        (turboQuantProdMeasure d) := by
      unfold turboQuantProdMeasure
      exact (integrable_const _).add ((hint_env.const_mul _).comp_snd _)
    refine hdom.mono' (measurable_inner_turboQuantProdReconstruct b x.1 y).aestronglyMeasurable
      (Eventually.of_forall fun ⟨Q, S⟩ ↦ ?_)
    rw [Real.norm_eq_abs]
    have hexp : ⟪y, turboQuantProdReconstruct b Q S x.1⟫ =
        ⟪y, turboQuantMseReconstruct (b - 1) Q x.1⟫ +
          ‖r Q‖ * ⟪y, qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) (r Q))⟫ := by
      dsimp only [turboQuantProdReconstruct, turboQuantProdDeQuant, turboQuantProdQuant,
        turboQuantMseReconstruct, r]
      rw [inner_add_right, inner_smul_right]
    rw [hexp]
    calc
      |⟪y, turboQuantMseReconstruct (b - 1) Q x.1⟫ +
          ‖r Q‖ * ⟪y, qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) (r Q))⟫|
        ≤ |⟪y, turboQuantMseReconstruct (b - 1) Q x.1⟫| +
            |‖r Q‖ * ⟪y, qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) (r Q))⟫| :=
          abs_add_le _ _
      _ ≤ ‖y‖ * Real.sqrt (d : ℝ) + (1 + Real.sqrt (d : ℝ)) * env S := by
          refine add_le_add ?_ ?_
          · exact (abs_real_inner_le_norm y _).trans
              (mul_le_mul_of_nonneg_left (norm_turboQuantMseReconstruct_le (b - 1) Q x.1)
                (norm_nonneg y))
          · rw [abs_mul, abs_of_nonneg (norm_nonneg _)]
            exact mul_le_mul (hr_bound Q) (abs_inner_qjlDeQuant_qjlQuant_le S (r Q) y)
              (abs_nonneg _) (by positivity)
  unfold turboQuantProdMeasure at hint_prod ⊢
  rw [MeasureTheory.integral_prod _ hint_prod]
  have hinner : ∀ Q : Matrix.orthogonalGroup (Fin d) ℝ,
      ∫ S, ⟪y, turboQuantProdReconstruct b Q S x.1⟫ ∂qjlMatrixMeasure d = ⟪y, x.1⟫ := by
    intro Q
    have hexp : ∀ S : Fin d → Fin d → ℝ, ⟪y, turboQuantProdReconstruct b Q S x.1⟫ =
        ⟪y, turboQuantMseReconstruct (b - 1) Q x.1⟫ +
          ⟪y, ‖r Q‖ • qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) (r Q))⟫ := fun S ↦ by
      dsimp only [turboQuantProdReconstruct, turboQuantProdDeQuant, turboQuantProdQuant,
        turboQuantMseReconstruct, r]
      rw [inner_add_right]
    simp_rw [hexp]
    have hint_qjl : Integrable (fun S : Fin d → Fin d → ℝ ↦
        ⟪y, ‖r Q‖ • qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) (r Q))⟫)
        (qjlMatrixMeasure d) := by
      refine (hint_env.const_mul ‖r Q‖).mono' ?_ (Eventually.of_forall fun S ↦ ?_)
      · have heq : (fun S : Fin d → Fin d → ℝ ↦
              ⟪y, ‖r Q‖ • qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) (r Q))⟫) =
            fun S ↦ ‖r Q‖ * ((d : ℝ)⁻¹ * ∑ i : Fin d,
              Real.sqrt (Real.pi / 2) * (S i ⬝ᵥ y.ofLp) * qjlSign (S i ⬝ᵥ (r Q).ofLp)) := by
          ext S; rw [inner_smul_right, inner_qjlDeQuant_qjlQuant (Matrix.of S)]; rfl
        rw [heq]
        exact (measurable_const.mul (measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
          (measurable_const.mul (Finset.measurable_sum _ fun j _ ↦
            (measurable_mat_entry i j).mul measurable_const)).mul
          (measurable_qjlSign.comp (Finset.measurable_sum _ fun j _ ↦
            (measurable_mat_entry i j).mul measurable_const))))).aestronglyMeasurable
      · rw [Real.norm_eq_abs, inner_smul_right, abs_mul, abs_of_nonneg (norm_nonneg _)]
        exact mul_le_mul_of_nonneg_left (abs_inner_qjlDeQuant_qjlQuant_le S (r Q) y)
          (norm_nonneg _)
    rw [integral_add (integrable_const _) hint_qjl, integral_const, probReal_univ, one_smul,
      qjl_scaled_unbiased hd (r Q) y]
    dsimp only [r]
    rw [inner_sub_right]
    ring
  simp_rw [hinner]
  simp

/-- Reduction of `TurboQuant_prod` inner-product distortion to `(b - 1)`-bit `TurboQuant_mse` MSE:
for all `d ≥ 1`, `b ≥ 1`, `x ∈ S^{d-1}`, and `y ∈ ℝ^d`,
`D_prod ≤ (π / (2d)) * ‖y‖₂² * D_mse(b - 1)`. -/
private lemma turboQuant_prod_distortion_le_mse {d : ℕ} (hd : 1 ≤ d) (b : ℕ)
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ p, (⟪y, x.1⟫ - ⟪y, turboQuantProdReconstruct b p.1 p.2 x.1⟫) ^ 2
        ∂turboQuantProdMeasure d ≤
      (Real.pi / (2 * (d : ℝ))) * ‖y‖ ^ 2 *
        ∫ Q, ‖x.1 - turboQuantMseReconstruct (b - 1) Q x.1‖ ^ 2
          ∂ProbabilityTheory.haarOrthogonalMeasure d := by
  let r : Matrix.orthogonalGroup (Fin d) ℝ → EuclideanSpace ℝ (Fin d) :=
    fun Q ↦ x.1 - turboQuantMseReconstruct (b - 1) Q x.1
  let env : (Fin d → Fin d → ℝ) → ℝ :=
    fun S ↦ (d : ℝ)⁻¹ * Real.sqrt (Real.pi / 2) * ∑ i : Fin d, |S i ⬝ᵥ y.ofLp|
  have hxnorm : ‖x.1‖ = 1 := mem_sphere_zero_iff_norm.mp x.2
  have hr_bound : ∀ Q, ‖r Q‖ ≤ 1 + Real.sqrt (d : ℝ) := fun Q ↦
    (norm_sub_le x.1 _).trans (by linarith [hxnorm, norm_turboQuantMseReconstruct_le (b - 1) Q x.1])
  have hint_env_sq : Integrable (fun S ↦ env S ^ 2) (qjlMatrixMeasure d) :=
    (memLp_qjl_envelope y).integrable_sq
  have hdiff_eq : ∀ Q S,
      ⟪y, x.1⟫ - ⟪y, turboQuantProdReconstruct b Q S x.1⟫ =
        ⟪y, r Q⟫ - ⟪y, ‖r Q‖ • qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) (r Q))⟫ := by
    intro Q S
    dsimp only [turboQuantProdReconstruct, turboQuantProdDeQuant, turboQuantProdQuant,
      turboQuantMseReconstruct, r]
    rw [inner_add_right, inner_sub_right]
    ring
  have hint_prod : Integrable
      (fun p : Matrix.orthogonalGroup (Fin d) ℝ × (Fin d → Fin d → ℝ) ↦
        (⟪y, x.1⟫ - ⟪y, turboQuantProdReconstruct b p.1 p.2 x.1⟫) ^ 2)
      (turboQuantProdMeasure d) := by
    have hdom : Integrable
        (fun p : Matrix.orthogonalGroup (Fin d) ℝ × (Fin d → Fin d → ℝ) ↦
          2 * (‖y‖ * (1 + Real.sqrt (d : ℝ))) ^ 2 + 2 * (1 + Real.sqrt (d : ℝ)) ^ 2 * env p.2 ^ 2)
        (turboQuantProdMeasure d) := by
      unfold turboQuantProdMeasure
      exact (integrable_const _).add ((hint_env_sq.const_mul _).comp_snd _)
    refine hdom.mono'
      ((measurable_const.sub (measurable_inner_turboQuantProdReconstruct b x.1 y)).pow_const
        2).aestronglyMeasurable
      (Eventually.of_forall fun ⟨Q, S⟩ ↦ ?_)
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _), hdiff_eq Q S]
    have ha : |⟪y, r Q⟫| ≤ ‖y‖ * (1 + Real.sqrt (d : ℝ)) :=
      (abs_real_inner_le_norm y (r Q)).trans
        (mul_le_mul_of_nonneg_left (hr_bound Q) (norm_nonneg y))
    have hb' : |⟪y, ‖r Q‖ • qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) (r Q))⟫| ≤
        (1 + Real.sqrt (d : ℝ)) * env S := by
      rw [inner_smul_right, abs_mul, abs_of_nonneg (norm_nonneg _)]
      exact mul_le_mul (hr_bound Q) (abs_inner_qjlDeQuant_qjlQuant_le S (r Q) y)
        (abs_nonneg _) (by positivity)
    have hsq_a : ⟪y, r Q⟫ ^ 2 ≤ (‖y‖ * (1 + Real.sqrt (d : ℝ))) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) ha 2
    have hsq_b : ⟪y, ‖r Q‖ • qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) (r Q))⟫ ^ 2 ≤
        ((1 + Real.sqrt (d : ℝ)) * env S) ^ 2 := by
      rw [← sq_abs]; exact pow_le_pow_left₀ (abs_nonneg _) hb' 2
    have h2ab : (⟪y, r Q⟫ -
        ⟪y, ‖r Q‖ • qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) (r Q))⟫) ^ 2 ≤
        2 * ⟪y, r Q⟫ ^ 2 +
          2 * ⟪y, ‖r Q‖ • qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) (r Q))⟫ ^ 2 := by
      nlinarith [sq_nonneg (⟪y, r Q⟫ +
        ⟪y, ‖r Q‖ • qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) (r Q))⟫)]
    have hmul_sq : ((1 + Real.sqrt (d : ℝ)) * env S) ^ 2 =
        (1 + Real.sqrt (d : ℝ)) ^ 2 * env S ^ 2 := mul_pow _ _ 2
    linarith
  unfold turboQuantProdMeasure at hint_prod ⊢
  rw [MeasureTheory.integral_prod _ hint_prod]
  have hint_r2 : Integrable (fun Q : Matrix.orthogonalGroup (Fin d) ℝ ↦ ‖r Q‖ ^ 2)
      (ProbabilityTheory.haarOrthogonalMeasure d) := by
    refine Integrable.of_bound ?_ ((1 + Real.sqrt (d : ℝ)) ^ 2) (Eventually.of_forall fun Q ↦ ?_)
    · exact ((continuous_norm.measurable.comp
        (measurable_const.sub (measurable_turboQuantMseReconstruct (b - 1) x.1))).pow_const
        2).aestronglyMeasurable
    · rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
      exact pow_le_pow_left₀ (norm_nonneg _) (hr_bound Q) 2
  have houter_le :
      ∫ Q, (∫ S, (⟪y, x.1⟫ - ⟪y, turboQuantProdReconstruct b Q S x.1⟫) ^ 2 ∂qjlMatrixMeasure d)
          ∂ProbabilityTheory.haarOrthogonalMeasure d ≤
        ∫ Q, ((Real.pi / (2 * (d : ℝ))) * ‖y‖ ^ 2) * ‖r Q‖ ^ 2
          ∂ProbabilityTheory.haarOrthogonalMeasure d := by
    refine integral_mono_of_nonneg
      (Eventually.of_forall fun _ ↦ integral_nonneg fun _ ↦ sq_nonneg _)
      (hint_r2.const_mul _) (Eventually.of_forall fun Q ↦ ?_)
    dsimp only
    simp_rw [hdiff_eq Q]
    calc
      ∫ S, (⟪y, r Q⟫ - ⟪y, ‖r Q‖ • qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) (r Q))⟫) ^ 2
          ∂qjlMatrixMeasure d
        ≤ (Real.pi / (2 * (d : ℝ))) * ‖r Q‖ ^ 2 * ‖y‖ ^ 2 := qjl_scaled_mse_le hd (r Q) y
      _ = ((Real.pi / (2 * (d : ℝ))) * ‖y‖ ^ 2) * ‖r Q‖ ^ 2 := by ring
  exact houter_le.trans_eq (integral_const_mul _ _)

/-- **Theorem 2 (`thrm_prod`, part 2 — Inner-product distortion bound) of `arXiv:2504.19874v1`**:
For every `d ≥ 1`, `b ≥ 1`, `x ∈ S^{d-1}`, and `y ∈ ℝ^d`,
`D_prod = E[(⟨y, x⟩ - ⟨y, x̃⟩)²] ≤ (√3 * π² * ‖y‖₂² / d) / 4^b`. -/
theorem theorem_turboQuant_prod_distortion {d : ℕ} (hd : 1 ≤ d) {b : ℕ} (hb : 1 ≤ b)
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ p, (⟪y, x.1⟫ - ⟪y, turboQuantProdReconstruct b p.1 p.2 x.1⟫) ^ 2
        ∂turboQuantProdMeasure d ≤
      (Real.sqrt 3 * Real.pi ^ 2 * ‖y‖ ^ 2 / (d : ℝ)) / (4 : ℝ) ^ b := by
  have h1 := turboQuant_prod_distortion_le_mse hd b x y
  have h2 := theorem_turboQuant_mse hd (b - 1) x
  have hcoeff : 0 ≤ (Real.pi / (2 * (d : ℝ))) * ‖y‖ ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left h2 hcoeff
  refine (h1.trans hmul).trans_eq ?_
  have h4b : (4 : ℝ) ^ b = 4 * (4 : ℝ) ^ (b - 1) := by
    have hb_eq : b = (b - 1) + 1 := by omega
    conv_lhs => rw [hb_eq, pow_succ]
    ring
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  have h4_ne : (4 : ℝ) ^ (b - 1) ≠ 0 := by positivity
  rw [h4b]
  field_simp [hd_ne, h4_ne]
  ring

/-- **Theorem 2 (`thrm_prod`, refined `b = 1` bound)**:
For every `d ≥ 1`, `x ∈ S^{d-1}`, and `y ∈ ℝ^d`,
`D_prod ≤ (π / (2d)) * ‖y‖₂²` (`≈ 1.5708 * ‖y‖₂² / d`). -/
theorem theorem_turboQuant_prod_oneBit {d : ℕ} (hd : 1 ≤ d)
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ p, (⟪y, x.1⟫ - ⟪y, turboQuantProdReconstruct 1 p.1 p.2 x.1⟫) ^ 2
        ∂turboQuantProdMeasure d ≤
      (Real.pi / (2 * (d : ℝ))) * ‖y‖ ^ 2 := by
  have h1 := turboQuant_prod_distortion_le_mse hd 1 x y
  rw [Nat.sub_self, theorem_turboQuant_mse_zeroBit hd x, mul_one] at h1
  exact h1

/-- **Theorem 2 (`thrm_prod`, refined `b = 2` bound)**:
For every `d ≥ 1`, `x ∈ S^{d-1}`, and `y ∈ ℝ^d`,
`D_prod ≤ ((π - 2) / (2d)) * ‖y‖₂²` (`≈ 0.5708 * ‖y‖₂² / d`). -/
theorem theorem_turboQuant_prod_twoBit {d : ℕ} (hd : 1 ≤ d)
    (x : sphere (0 : EuclideanSpace ℝ (Fin d)) 1) (y : EuclideanSpace ℝ (Fin d)) :
    ∫ p, (⟪y, x.1⟫ - ⟪y, turboQuantProdReconstruct 2 p.1 p.2 x.1⟫) ^ 2
        ∂turboQuantProdMeasure d ≤
      ((Real.pi - 2) / (2 * (d : ℝ))) * ‖y‖ ^ 2 := by
  have h1 := turboQuant_prod_distortion_le_mse hd 2 x y
  have h2 := theorem_turboQuant_mse_oneBit hd x
  have hcoeff : 0 ≤ (Real.pi / (2 * (d : ℝ))) * ‖y‖ ^ 2 := by positivity
  have hmul := mul_le_mul_of_nonneg_left h2 hcoeff
  refine (h1.trans hmul).trans_eq ?_
  have hd_ne : (d : ℝ) ≠ 0 := by positivity
  field_simp [hd_ne, Real.pi_pos.ne']

end Papers.arxiv_2504_19874
