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
public import Mathlib.Data.Matrix.Mul
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Moments.Variance

import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.Probability.Independence.Integration
import PaperLib.Probability.Concentration.JohnsonLindenstrauss
import TauCeti.Probability.Distributions.Gaussian.Independence
import TauCeti.Probability.Distributions.Gaussian.Moments
import TauCeti.Probability.Distributions.Gaussian.Multivariate

/-!
# QJL: 1-Bit Quantized Johnson–Lindenstrauss Inner-Product Quantizer

Formalizes Section 2.2, Definition 1 (`def_qjl`), and Lemma 4 (`lem_qjl`) of `arXiv:2504.19874v1`
(*TurboQuant: Online Vector Quantization with Near-optimal Distortion Rate*).

## Main declarations

- `qjlSign`, `qjlQuant`, `qjlDeQuant`, `qjlMatrixMeasure`: the 1-bit QJL quantization map
  `Q_qjl(x) = sign(S · x)`, dequantization map `Q_qjl⁻¹(z) = (√(π/2) / d) · Sᵀ · z`, and i.i.d.
  standard Gaussian matrix distribution `S_{i,j} ∼ 𝒩(0, 1)` (Definition 1).
- `lemma_qjl_unbiased`, `lemma_qjl_variance_le`: unbiasedness and variance bound
  `Var(⟨y, Q_qjl⁻¹(Q_qjl(x))⟩) ≤ (π / (2d)) ‖y‖₂²` for every unit vector `x ∈ S^{d-1}` and
  every `y ∈ ℝ^d` (Lemma 4).
- `qjl_scaled_unbiased`, `qjl_scaled_mse_le`: norm-rescaled QJL guarantees for arbitrary
  residual vectors `r ∈ ℝ^d` (including `r = 0`), used directly in Theorem 2 (`TurboQuant_prod`).
-/

public section

noncomputable section

open Filter MeasureTheory Metric ProbabilityTheory Real Set
open scoped BigOperators ENNReal Matrix NNReal RealInnerProductSpace

namespace Papers.arxiv_2504_19874

/-! ### Section 1: Definition 1 (QJL quantizer, dequantizer, and Gaussian matrix law) -/

/-- Binary sign map `ℝ → {-1, +1}` returning `+1` on `[0, ∞)` and `-1` on `(-∞, 0)`. -/
def qjlSign (t : ℝ) : ℝ :=
  if 0 ≤ t then 1 else -1

@[simp]
theorem qjlSign_sq (t : ℝ) : qjlSign t ^ 2 = 1 := by
  unfold qjlSign; split_ifs <;> norm_num

@[simp]
theorem abs_qjlSign (t : ℝ) : |qjlSign t| = 1 := by
  unfold qjlSign; split_ifs <;> norm_num

@[simp]
theorem mul_qjlSign (t : ℝ) : t * qjlSign t = |t| := by
  unfold qjlSign
  split_ifs with h
  · rw [mul_one, abs_of_nonneg h]
  · rw [mul_neg_one, abs_of_neg (lt_of_not_ge h)]

theorem qjlSign_mul_pos {c : ℝ} (hc : 0 < c) (t : ℝ) : qjlSign (c * t) = qjlSign t := by
  unfold qjlSign
  have hiff : 0 ≤ c * t ↔ 0 ≤ t := mul_nonneg_iff_right_nonneg_of_pos hc
  rw [if_congr hiff rfl rfl]

@[fun_prop]
theorem measurable_qjlSign : Measurable qjlSign :=
  Measurable.ite (measurableSet_Ici (a := (0 : ℝ))) measurable_const measurable_const

/-- **Definition 1 (`def_qjl`, encoder) of `arXiv:2504.19874v1`**:
The 1-bit QJL quantization map `Q_qjl(x) = sign(S · x) ∈ {-1, +1}^d`. -/
def qjlQuant {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    Fin d → ℝ :=
  fun i ↦ qjlSign ((S.mulVec x.ofLp) i)

/-- **Definition 1 (`def_qjl`, decoder) of `arXiv:2504.19874v1`**:
The QJL dequantization map `Q_qjl⁻¹(z) = (√(π / 2) / d) · Sᵀ · z ∈ ℝ^d`. -/
def qjlDeQuant {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ) (z : Fin d → ℝ) :
    EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 ((Real.sqrt (Real.pi / 2) / (d : ℝ)) • S.transpose.mulVec z)

/-- The i.i.d. standard Gaussian row law on `Fin d → ℝ`. -/
def qjlRowMeasure (d : ℕ) : Measure (Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1)

theorem qjlRowMeasure_eq (d : ℕ) :
    qjlRowMeasure d = Measure.pi (fun _ : Fin d ↦ gaussianReal 0 1) := by
  rfl

/-- The i.i.d. standard Gaussian matrix law on `Fin d → Fin d → ℝ` (`S_{i,j} ∼ 𝒩(0, 1)`). -/
def qjlMatrixMeasure (d : ℕ) : Measure (Fin d → Fin d → ℝ) :=
  Measure.pi (fun _ : Fin d ↦ qjlRowMeasure d)

theorem qjlMatrixMeasure_eq (d : ℕ) :
    qjlMatrixMeasure d = Measure.pi (fun _ : Fin d ↦ qjlRowMeasure d) := by
  rfl

instance instIsProbabilityMeasureQjlRow (d : ℕ) : IsProbabilityMeasure (qjlRowMeasure d) := by
  unfold qjlRowMeasure; infer_instance

instance instIsProbabilityMeasureQjlMatrix (d : ℕ) : IsProbabilityMeasure (qjlMatrixMeasure d) := by
  unfold qjlMatrixMeasure; infer_instance

/-- Row-wise expansion of the QJL inner-product estimator:
`⟨y, Q_qjl⁻¹(Q_qjl(x))⟩ = (1/d) ∑_i √(π/2) (s_i · y) sign(s_i · x)`. -/
theorem inner_qjlDeQuant_qjlQuant {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    (x y : EuclideanSpace ℝ (Fin d)) :
    ⟪y, qjlDeQuant S (qjlQuant S x)⟫ =
      (d : ℝ)⁻¹ * ∑ i : Fin d,
        Real.sqrt (Real.pi / 2) * (S i ⬝ᵥ y.ofLp) * qjlSign (S i ⬝ᵥ x.ofLp) := by
  rw [PiLp.inner_apply]
  simp only [qjlDeQuant, qjlQuant, WithLp.ofLp_toLp, Pi.smul_apply, smul_eq_mul,
    Matrix.mulVec, Matrix.transpose_apply, dotProduct, RCLike.inner_apply, conj_trivial]
  calc
    ∑ j : Fin d, (Real.sqrt (Real.pi / 2) / (d : ℝ) *
        ∑ i : Fin d, S i j * qjlSign (∑ k : Fin d, S i k * x.ofLp k)) * y.ofLp j
      = (d : ℝ)⁻¹ * ∑ j : Fin d, ∑ i : Fin d,
          Real.sqrt (Real.pi / 2) * (S i j * y.ofLp j) *
            qjlSign (∑ k : Fin d, S i k * x.ofLp k) := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [Finset.mul_sum, Finset.mul_sum, Finset.sum_mul]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        ring
    _ = (d : ℝ)⁻¹ * ∑ i : Fin d, ∑ j : Fin d,
          Real.sqrt (Real.pi / 2) * (S i j * y.ofLp j) *
            qjlSign (∑ k : Fin d, S i k * x.ofLp k) := by
        congr 1; exact Finset.sum_comm
    _ = (d : ℝ)⁻¹ * ∑ i : Fin d,
          Real.sqrt (Real.pi / 2) * (∑ j : Fin d, S i j * y.ofLp j) *
            qjlSign (∑ k : Fin d, S i k * x.ofLp k) := by
        congr 1
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        rw [Finset.mul_sum, Finset.sum_mul]

/-- Single-row QJL sample `z(s) = √(π/2) * (s · y) * sign(s · x)`. -/
def qjlRowSample {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) (s : Fin d → ℝ) : ℝ :=
  Real.sqrt (Real.pi / 2) * (s ⬝ᵥ y.ofLp) * qjlSign (s ⬝ᵥ x.ofLp)

private lemma measurable_dotProduct_right {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    Measurable (fun s : Fin d → ℝ ↦ s ⬝ᵥ v.ofLp) := by
  simp only [dotProduct]
  exact Finset.measurable_sum _ fun j _ ↦ (measurable_pi_apply j).mul measurable_const

@[fun_prop]
theorem measurable_qjlRowSample {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    Measurable (qjlRowSample x y) := by
  unfold qjlRowSample
  exact (measurable_const.mul (measurable_dotProduct_right y)).mul
    (measurable_qjlSign.comp (measurable_dotProduct_right x))

/-! ### Section 2: Single-row Gaussian projection moments and independence -/

private lemma hasLaw_dotProduct_qjlRow {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    HasLaw (fun s : Fin d → ℝ ↦ s ⬝ᵥ v.ofLp)
      (gaussianReal 0 (‖v‖₊ ^ 2)) (qjlRowMeasure d) :=
  ProbabilityTheory.hasLaw_dotProduct_pi_gaussianReal (ι := Fin d) v

private lemma integral_dotProduct_qjlRow {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ∫ s, (s ⬝ᵥ v.ofLp) ∂qjlRowMeasure d = 0 := by
  rw [(hasLaw_dotProduct_qjlRow v).integral_eq, integral_id_gaussianReal]

private lemma integral_abs_dotProduct_qjlRow {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ∫ s, |s ⬝ᵥ v.ofLp| ∂qjlRowMeasure d = Real.sqrt (2 * ‖v‖ ^ 2 / Real.pi) := by
  have hlaw := hasLaw_dotProduct_qjlRow v
  have h1 : ∫ s, |s ⬝ᵥ v.ofLp| ∂qjlRowMeasure d =
      ∫ t, |t| ∂gaussianReal 0 (‖v‖₊ ^ 2) := by
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (by fun_prop)]
  rw [h1, TauCeti.Probability.integral_abs_gaussianReal]
  simp

private lemma integral_sq_dotProduct_qjlRow {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    ∫ s, (s ⬝ᵥ v.ofLp) ^ 2 ∂qjlRowMeasure d = ‖v‖ ^ 2 := by
  have hlaw := hasLaw_dotProduct_qjlRow v
  have h1 : ∫ s, (s ⬝ᵥ v.ofLp) ^ 2 ∂qjlRowMeasure d =
      ∫ t, t ^ 2 ∂gaussianReal 0 (‖v‖₊ ^ 2) := by
    rw [← hlaw.map_eq, integral_map hlaw.aemeasurable (by fun_prop)]
  rw [h1]
  have h2 := TauCeti.Probability.integral_sub_pow_two_mul_gaussianReal 0 (‖v‖₊ ^ 2) 1
  simpa using h2

private lemma memLp_dotProduct_qjlRow {d : ℕ} (v : EuclideanSpace ℝ (Fin d)) :
    MemLp (fun s : Fin d → ℝ ↦ s ⬝ᵥ v.ofLp) 2 (qjlRowMeasure d) := by
  have hlaw := hasLaw_dotProduct_qjlRow v
  have hgauss : MemLp id 2 (gaussianReal 0 (‖v‖₊ ^ 2)) :=
    ProbabilityTheory.memLp_id_gaussianReal 2
  rw [← hlaw.map_eq] at hgauss
  exact (memLp_map_measure_iff hgauss.aestronglyMeasurable hlaw.aemeasurable).mp hgauss

private lemma memLp_qjlRowSample {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    MemLp (qjlRowSample x y) 2 (qjlRowMeasure d) := by
  refine ((memLp_dotProduct_qjlRow y).const_mul (Real.sqrt (Real.pi / 2))).mono
    (measurable_qjlRowSample x y).aestronglyMeasurable ?_
  refine Eventually.of_forall fun s ↦ ?_
  unfold qjlRowSample
  rw [Real.norm_eq_abs, abs_mul, abs_qjlSign, mul_one, Real.norm_eq_abs]

/-- Orthogonal linear forms of a standard Gaussian row are independent. -/
private lemma indepFun_dotProduct_qjlRow_of_inner_eq_zero {d : ℕ}
    {u v : EuclideanSpace ℝ (Fin d)} (huv : ⟪u, v⟫ = 0) :
    IndepFun (fun s : Fin d → ℝ ↦ s ⬝ᵥ u.ofLp) (fun s : Fin d → ℝ ↦ s ⬝ᵥ v.ofLp)
      (qjlRowMeasure d) := by
  have hmv :
      ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1 =
        (qjlRowMeasure d).map (EuclideanSpace.equiv (Fin d) ℝ).symm := by
    rw [TauCeti.Probability.multivariateGaussian_eq_map_pi]
    congr 1
    ext s i
    simp [CFC.sqrt_one]
  let A : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ j ↦ u.ofLp j
  let B : Matrix (Fin 1) (Fin d) ℝ := Matrix.of fun _ j ↦ v.ofLp j
  have hAB : A * (1 : Matrix (Fin d) (Fin d) ℝ) * B.transpose = 0 := by
    ext i j
    simp only [Matrix.mul_one, Matrix.mul_apply, Matrix.transpose_apply, Matrix.zero_apply, A, B,
      Matrix.of_apply]
    have hinner : ⟪u, v⟫ = ∑ k : Fin d, v.ofLp k * u.ofLp k := by
      rw [PiLp.inner_apply]; simp [RCLike.inner_apply, conj_trivial]
    have hcomm : ∑ k : Fin d, u.ofLp k * v.ofLp k = ∑ k : Fin d, v.ofLp k * u.ofLp k :=
      Finset.sum_congr rfl fun _ _ ↦ mul_comm _ _
    rw [hcomm, ← hinner, huv]
  have hind := (TauCeti.Probability.indepFun_matrix_multivariateGaussian_iff
    (m := (0 : EuclideanSpace ℝ (Fin d))) (S := (1 : Matrix (Fin d) (Fin d) ℝ))
    Matrix.PosSemidef.one A B).mpr hAB
  have heval0 : Measurable (fun w : EuclideanSpace ℝ (Fin 1) ↦ w 0) :=
    (EuclideanSpace.proj (𝕜 := ℝ) (0 : Fin 1)).continuous.measurable
  have hcomp :
      IndepFun (fun x : EuclideanSpace ℝ (Fin d) ↦ (A.toEuclideanLin x) 0)
        (fun x : EuclideanSpace ℝ (Fin d) ↦ (B.toEuclideanLin x) 0)
        (ProbabilityTheory.multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) 1) :=
    hind.comp heval0 heval0
  rw [hmv] at hcomp
  have hmeas_e : Measurable (EuclideanSpace.equiv (Fin d) ℝ).symm :=
    (EuclideanSpace.equiv (Fin d) ℝ).symm.continuous.measurable
  have hmeas_A : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (A.toEuclideanLin x) 0) :=
    heval0.comp (A.toEuclideanLin.continuous_of_finiteDimensional).measurable
  have hmeas_B : Measurable (fun x : EuclideanSpace ℝ (Fin d) ↦ (B.toEuclideanLin x) 0) :=
    heval0.comp (B.toEuclideanLin.continuous_of_finiteDimensional).measurable
  have hpull :
      IndepFun (fun s : Fin d → ℝ ↦ (A.toEuclideanLin ((EuclideanSpace.equiv (Fin d) ℝ).symm s)) 0)
        (fun s : Fin d → ℝ ↦ (B.toEuclideanLin ((EuclideanSpace.equiv (Fin d) ℝ).symm s)) 0)
        (qjlRowMeasure d) := by
    rw [indepFun_iff_measure_inter_preimage_eq_mul] at hcomp ⊢
    intro S T hS hT
    have h1 := hcomp S T hS hT
    rw [Measure.map_apply hmeas_e ((hmeas_A hS).inter (hmeas_B hT)),
      Measure.map_apply hmeas_e (hmeas_A hS),
      Measure.map_apply hmeas_e (hmeas_B hT)] at h1
    simpa only [Set.preimage_inter, Set.preimage_preimage] using h1
  convert hpull using 1 <;>
  · ext s
    change ∑ k : Fin d, s k * _ = ∑ k : Fin d, _ * s k
    exact Finset.sum_congr rfl fun k _ ↦ mul_comm _ _

/-- Single-row QJL unbiasedness: for `‖x‖ = 1`, `E[qjlRowSample x y] = ⟨y, x⟩`. -/
theorem integral_qjlRowSample {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∫ s, qjlRowSample x y s ∂qjlRowMeasure d = ⟪y, x⟫ := by
  let yPerp : EuclideanSpace ℝ (Fin d) := y - ⟪y, x⟫ • x
  have horth : ⟪x, yPerp⟫ = 0 := by
    simp only [yPerp, inner_sub_right, inner_smul_right, real_inner_self_eq_norm_sq, hx, one_pow,
      mul_one, real_inner_comm x y, sub_self]
  have hy_decomp : ∀ s : Fin d → ℝ,
      s ⬝ᵥ y.ofLp = ⟪y, x⟫ * (s ⬝ᵥ x.ofLp) + (s ⬝ᵥ yPerp.ofLp) := by
    intro s
    have hdecomp : y = ⟪y, x⟫ • x + yPerp := by simp [yPerp]
    conv_lhs => rw [hdecomp]
    simp only [dotProduct, PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, mul_add,
      Finset.sum_add_distrib, Finset.mul_sum]
    congr 1
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  have hsample_eq : ∀ s : Fin d → ℝ,
      qjlRowSample x y s =
        Real.sqrt (Real.pi / 2) * ⟪y, x⟫ * |s ⬝ᵥ x.ofLp| +
          Real.sqrt (Real.pi / 2) * ((s ⬝ᵥ yPerp.ofLp) * qjlSign (s ⬝ᵥ x.ofLp)) := by
    intro s
    unfold qjlRowSample
    rw [hy_decomp s, mul_add, add_mul]
    have h1 : Real.sqrt (Real.pi / 2) * (⟪y, x⟫ * (s ⬝ᵥ x.ofLp)) * qjlSign (s ⬝ᵥ x.ofLp) =
        Real.sqrt (Real.pi / 2) * ⟪y, x⟫ * |s ⬝ᵥ x.ofLp| := by
      rw [← mul_qjlSign (s ⬝ᵥ x.ofLp)]; ring
    rw [h1]; ring
  simp_rw [hsample_eq]
  have hint1 : Integrable (fun s : Fin d → ℝ ↦
      Real.sqrt (Real.pi / 2) * ⟪y, x⟫ * |s ⬝ᵥ x.ofLp|) (qjlRowMeasure d) :=
    ((memLp_dotProduct_qjlRow x).integrable one_le_two).abs.const_mul _
  have hind : IndepFun (fun s : Fin d → ℝ ↦ s ⬝ᵥ yPerp.ofLp)
      (fun s : Fin d → ℝ ↦ qjlSign (s ⬝ᵥ x.ofLp)) (qjlRowMeasure d) :=
    (indepFun_dotProduct_qjlRow_of_inner_eq_zero horth).symm.comp measurable_id measurable_qjlSign
  have hint_yp : Integrable (fun s : Fin d → ℝ ↦ s ⬝ᵥ yPerp.ofLp) (qjlRowMeasure d) :=
    (memLp_dotProduct_qjlRow yPerp).integrable one_le_two
  have hint_sgn : Integrable (fun s : Fin d → ℝ ↦ qjlSign (s ⬝ᵥ x.ofLp)) (qjlRowMeasure d) := by
    refine Integrable.of_bound
      (measurable_qjlSign.comp (measurable_dotProduct_right x)).aestronglyMeasurable 1 ?_
    refine Eventually.of_forall fun s ↦ ?_
    rw [Real.norm_eq_abs, abs_qjlSign]
  have hint2 : Integrable (fun s : Fin d → ℝ ↦
      Real.sqrt (Real.pi / 2) * ((s ⬝ᵥ yPerp.ofLp) * qjlSign (s ⬝ᵥ x.ofLp))) (qjlRowMeasure d) := by
    have hmeas2 : Measurable (fun s : Fin d → ℝ ↦
        Real.sqrt (Real.pi / 2) * ((s ⬝ᵥ yPerp.ofLp) * qjlSign (s ⬝ᵥ x.ofLp))) :=
      measurable_const.mul ((measurable_dotProduct_right yPerp).mul
        (measurable_qjlSign.comp (measurable_dotProduct_right x)))
    refine (hint_yp.abs.const_mul (Real.sqrt (Real.pi / 2))).mono'
      hmeas2.aestronglyMeasurable ?_
    refine Eventually.of_forall fun s ↦ ?_
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_qjlSign, mul_one,
      abs_of_nonneg (Real.sqrt_nonneg _)]
  rw [integral_add hint1 hint2, integral_const_mul, integral_const_mul,
    hind.integral_fun_mul_eq_mul_integral
      hint_yp.aestronglyMeasurable hint_sgn.aestronglyMeasurable,
    integral_dotProduct_qjlRow yPerp, zero_mul, mul_zero, add_zero,
    integral_abs_dotProduct_qjlRow x, hx, one_pow, mul_one]
  have hpi : 0 < Real.pi := Real.pi_pos
  have hprod : Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi) = 1 := by
    rw [← Real.sqrt_mul (by positivity), show Real.pi / 2 * (2 / Real.pi) = 1 by field_simp,
      Real.sqrt_one]
  calc
    Real.sqrt (Real.pi / 2) * ⟪y, x⟫ * Real.sqrt (2 / Real.pi)
      = (Real.sqrt (Real.pi / 2) * Real.sqrt (2 / Real.pi)) * ⟪y, x⟫ := by ring
    _ = ⟪y, x⟫ := by rw [hprod, one_mul]

/-- Single-row QJL variance bound (Equation (3) of `arXiv:2504.19874v1`):
`Var(z_i) ≤ (π / 2) ‖y‖₂²`. -/
theorem variance_qjlRowSample_le {d : ℕ} (x y : EuclideanSpace ℝ (Fin d)) :
    variance (qjlRowSample x y) (qjlRowMeasure d) ≤ (Real.pi / 2) * ‖y‖ ^ 2 := by
  have hmem := memLp_qjlRowSample x y
  rw [variance_eq_sub hmem]
  simp only [Pi.pow_apply]
  have hsq : ∫ s, qjlRowSample x y s ^ 2 ∂qjlRowMeasure d = (Real.pi / 2) * ‖y‖ ^ 2 := by
    have hpw : ∀ s : Fin d → ℝ, qjlRowSample x y s ^ 2 = (Real.pi / 2) * (s ⬝ᵥ y.ofLp) ^ 2 := by
      intro s
      unfold qjlRowSample
      rw [mul_pow, mul_pow, qjlSign_sq, mul_one, Real.sq_sqrt (by positivity)]
    simp_rw [hpw]
    rw [integral_const_mul, integral_sq_dotProduct_qjlRow y]
  rw [hsq]
  linarith [sq_nonneg (∫ s, qjlRowSample x y s ∂qjlRowMeasure d)]

/-! ### Section 3: Lemma 4 (`lem_qjl`) and residual-scaled QJL corollaries -/

/-- **Lemma 4 (`lem_qjl`, part 1 — Unbiasedness) of `arXiv:2504.19874v1`**:
For every `d ≥ 1`, unit vector `x ∈ S^{d-1}`, and `y ∈ ℝ^d`,
`E_S[⟨y, Q_qjl⁻¹(Q_qjl(x))⟩] = ⟨y, x⟩`. -/
theorem lemma_qjl_unbiased {d : ℕ} (hd : 1 ≤ d) {x : EuclideanSpace ℝ (Fin d)} (hx : ‖x‖ = 1)
    (y : EuclideanSpace ℝ (Fin d)) :
    ∫ S : Fin d → Fin d → ℝ,
        ⟪y, qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) x)⟫ ∂qjlMatrixMeasure d = ⟪y, x⟫ := by
  have heq : ∀ S : Fin d → Fin d → ℝ,
      ⟪y, qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) x)⟫ =
        (d : ℝ)⁻¹ * ∑ i : Fin d, qjlRowSample x y (S i) := fun S ↦
    inner_qjlDeQuant_qjlQuant (Matrix.of S) x y
  simp_rw [heq]
  rw [integral_const_mul]
  have hint : ∀ i : Fin d,
      Integrable (fun S : Fin d → Fin d → ℝ ↦ qjlRowSample x y (S i))
        (qjlMatrixMeasure d) := by
    intro i
    have hmp : MeasurePreserving (Function.eval i) (qjlMatrixMeasure d) (qjlRowMeasure d) :=
      measurePreserving_eval (fun _ : Fin d ↦ qjlRowMeasure d) i
    exact hmp.integrable_comp_of_integrable ((memLp_qjlRowSample x y).integrable one_le_two)
  rw [integral_finsetSum Finset.univ fun i _ ↦ hint i]
  have heach : ∀ i : Fin d,
      ∫ S, qjlRowSample x y (S i) ∂qjlMatrixMeasure d = ⟪y, x⟫ := by
    intro i
    have hmp : MeasurePreserving (Function.eval i) (qjlMatrixMeasure d) (qjlRowMeasure d) :=
      measurePreserving_eval (fun _ : Fin d ↦ qjlRowMeasure d) i
    rw [← integral_qjlRowSample hx y, ← hmp.map_eq,
      integral_map hmp.aemeasurable (measurable_qjlRowSample x y).aestronglyMeasurable]
  simp_rw [heach, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  field_simp [hd0]

/-- **Lemma 4 (`lem_qjl`, part 2 — Variance bound) of `arXiv:2504.19874v1`**:
For every `d ≥ 1`, `x ∈ S^{d-1}`, and `y ∈ ℝ^d`,
`Var_S(⟨y, Q_qjl⁻¹(Q_qjl(x))⟩) ≤ (π / (2d)) · ‖y‖₂²`. -/
theorem lemma_qjl_variance_le {d : ℕ} (hd : 1 ≤ d) (x y : EuclideanSpace ℝ (Fin d)) :
    variance (fun S : Fin d → Fin d → ℝ ↦ ⟪y, qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) x)⟫)
        (qjlMatrixMeasure d) ≤
      (Real.pi / (2 * (d : ℝ))) * ‖y‖ ^ 2 := by
  have heq : (fun S : Fin d → Fin d → ℝ ↦
        ⟪y, qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) x)⟫) =
      fun S ↦ (d : ℝ)⁻¹ * ∑ i : Fin d, qjlRowSample x y (S i) := by
    ext S; exact inner_qjlDeQuant_qjlQuant (Matrix.of S) x y
  rw [heq, variance_const_mul]
  have hsum :
      variance (fun S : Fin d → Fin d → ℝ ↦ ∑ i : Fin d, qjlRowSample x y (S i))
          (qjlMatrixMeasure d) =
        ∑ i : Fin d, variance (qjlRowSample x y) (qjlRowMeasure d) := by
    have h1 := ProbabilityTheory.variance_sum_pi (μ := fun _ : Fin d ↦ qjlRowMeasure d)
      (X := fun _ : Fin d ↦ qjlRowSample x y) (fun _ ↦ memLp_qjlRowSample x y)
    have hfun : (∑ i : Fin d, fun ω : Fin d → Fin d → ℝ ↦ qjlRowSample x y (ω i)) =
        fun S : Fin d → Fin d → ℝ ↦ ∑ i : Fin d, qjlRowSample x y (S i) := by
      ext S; simp [Finset.sum_apply]
    simpa only [qjlMatrixMeasure, hfun] using h1
  rw [hsum]
  have hle : ∑ _i : Fin d, variance (qjlRowSample x y) (qjlRowMeasure d) ≤
      (d : ℝ) * ((Real.pi / 2) * ‖y‖ ^ 2) := by
    calc
      ∑ _i : Fin d, variance (qjlRowSample x y) (qjlRowMeasure d)
        ≤ ∑ _i : Fin d, ((Real.pi / 2) * ‖y‖ ^ 2) :=
          Finset.sum_le_sum fun _ _ ↦ variance_qjlRowSample_le x y
      _ = (d : ℝ) * ((Real.pi / 2) * ‖y‖ ^ 2) := by
          rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
  have hd_pos : (0 : ℝ) < (d : ℝ) := by positivity
  calc
    ((d : ℝ)⁻¹) ^ 2 * ∑ i : Fin d, variance (qjlRowSample x y) (qjlRowMeasure d)
      ≤ ((d : ℝ)⁻¹) ^ 2 * ((d : ℝ) * ((Real.pi / 2) * ‖y‖ ^ 2)) :=
        mul_le_mul_of_nonneg_left hle (sq_nonneg _)
    _ = (Real.pi / (2 * (d : ℝ))) * ‖y‖ ^ 2 := by
        field_simp [hd_pos.ne']

/-- Norm-rescaled QJL unbiasedness for an arbitrary vector `r ∈ ℝ^d` (including `r = 0`). -/
theorem qjl_scaled_unbiased {d : ℕ} (hd : 1 ≤ d) (r y : EuclideanSpace ℝ (Fin d)) :
    ∫ S : Fin d → Fin d → ℝ,
        ⟪y, ‖r‖ • qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) r)⟫ ∂qjlMatrixMeasure d =
      ⟪y, r⟫ := by
  by_cases hr : r = 0
  · subst hr; simp
  · have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
    let u : EuclideanSpace ℝ (Fin d) := ‖r‖⁻¹ • r
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hr_pos.ne']
    have hq_eq : ∀ S : Fin d → Fin d → ℝ,
        qjlQuant (Matrix.of S) r = qjlQuant (Matrix.of S) u := by
      intro S
      ext i
      unfold qjlQuant
      have hmv : ((Matrix.of S).mulVec u.ofLp) i = ‖r‖⁻¹ * ((Matrix.of S).mulVec r.ofLp) i := by
        simp [u, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
      rw [hmv, qjlSign_mul_pos (inv_pos.mpr hr_pos)]
    simp_rw [hq_eq, inner_smul_right]
    rw [integral_const_mul, lemma_qjl_unbiased hd hu y, ← inner_smul_right]
    congr 1
    simp [u, smul_smul, mul_inv_cancel₀ hr_pos.ne']

/-- Norm-rescaled QJL expected squared inner-product error for arbitrary `r ∈ ℝ^d` (including
`r = 0`): `E_S[(⟨y, r⟩ - ⟨y, ‖r‖ · Q_qjl⁻¹(Q_qjl(r))⟩)²] ≤ (π / (2d)) · ‖r‖² · ‖y‖²`. -/
theorem qjl_scaled_mse_le {d : ℕ} (hd : 1 ≤ d) (r y : EuclideanSpace ℝ (Fin d)) :
    ∫ S : Fin d → Fin d → ℝ,
        (⟪y, r⟫ - ⟪y, ‖r‖ • qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) r)⟫) ^ 2
        ∂qjlMatrixMeasure d ≤
      (Real.pi / (2 * (d : ℝ))) * ‖r‖ ^ 2 * ‖y‖ ^ 2 := by
  by_cases hr : r = 0
  · subst hr; simp
  · have hr_pos : 0 < ‖r‖ := norm_pos_iff.mpr hr
    let u : EuclideanSpace ℝ (Fin d) := ‖r‖⁻¹ • r
    have hu : ‖u‖ = 1 := by
      simp [u, norm_smul, inv_mul_cancel₀ hr_pos.ne']
    have hr_eq : r = ‖r‖ • u := by simp [u, smul_smul, mul_inv_cancel₀ hr_pos.ne']
    have hq_eq : ∀ S : Fin d → Fin d → ℝ,
        qjlQuant (Matrix.of S) r = qjlQuant (Matrix.of S) u := by
      intro S; ext i; unfold qjlQuant
      have hmv : ((Matrix.of S).mulVec u.ofLp) i = ‖r‖⁻¹ * ((Matrix.of S).mulVec r.ofLp) i := by
        simp [u, Matrix.mulVec, dotProduct, Finset.mul_sum, mul_left_comm]
      rw [hmv, qjlSign_mul_pos (inv_pos.mpr hr_pos)]
    have hinner_r : ⟪y, r⟫ = ‖r‖ * ⟪y, u⟫ := by
      conv_lhs => rw [hr_eq]
      rw [inner_smul_right]
    have hpw : ∀ S : Fin d → Fin d → ℝ,
        (⟪y, r⟫ - ⟪y, ‖r‖ • qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) r)⟫) ^ 2 =
          ‖r‖ ^ 2 * (⟪y, qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) u)⟫ - ⟪y, u⟫) ^ 2 := by
      intro S
      rw [hq_eq S, inner_smul_right, hinner_r]
      ring
    simp_rw [hpw]
    rw [integral_const_mul]
    have hmean := lemma_qjl_unbiased hd hu y
    have hvar_eq :
        ∫ S : Fin d → Fin d → ℝ,
            (⟪y, qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) u)⟫ - ⟪y, u⟫) ^ 2
            ∂qjlMatrixMeasure d =
          variance (fun S : Fin d → Fin d → ℝ ↦
            ⟪y, qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) u)⟫) (qjlMatrixMeasure d) := by
      rw [variance_eq_integral, hmean]
      refine Measurable.aemeasurable ?_
      have heq : (fun S : Fin d → Fin d → ℝ ↦
            ⟪y, qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) u)⟫) =
          fun S ↦ (d : ℝ)⁻¹ * ∑ i : Fin d, qjlRowSample u y (S i) := by
        ext S; exact inner_qjlDeQuant_qjlQuant (Matrix.of S) u y
      rw [heq]
      exact measurable_const.mul (Finset.measurable_sum _ fun i _ ↦
        (measurable_qjlRowSample u y).comp (measurable_pi_apply i))
    rw [hvar_eq]
    calc
      ‖r‖ ^ 2 * variance (fun S : Fin d → Fin d → ℝ ↦
          ⟪y, qjlDeQuant (Matrix.of S) (qjlQuant (Matrix.of S) u)⟫) (qjlMatrixMeasure d)
        ≤ ‖r‖ ^ 2 * ((Real.pi / (2 * (d : ℝ))) * ‖y‖ ^ 2) :=
          mul_le_mul_of_nonneg_left (lemma_qjl_variance_le hd u y) (sq_nonneg _)
      _ = (Real.pi / (2 * (d : ℝ))) * ‖r‖ ^ 2 * ‖y‖ ^ 2 := by ring

end Papers.arxiv_2504_19874
