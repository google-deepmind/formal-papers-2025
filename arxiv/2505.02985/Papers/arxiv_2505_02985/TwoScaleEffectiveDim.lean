module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mohammad Partohaghighi, Roummel Marcia,
   YangQuan Chen, "More Optimal Fractional-Order Stochastic Gradient Descent for Non-Convex
   Optimization Problems", arXiv:2505.02985 (v1), https://arxiv.org/abs/2505.02985. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2505_02985.FisherInfo
public import Mathlib.Analysis.Matrix.HermitianFunctionalCalculus
public import Mathlib.Analysis.Matrix.Order
public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.Basic
public import Mathlib.Analysis.SpecialFunctions.Log.Basic
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.MeasureTheory.Integral.Bochner.Basic
public import Mathlib.MeasureTheory.MeasurableSpace.Instances

import PaperLib.Analysis.Matrix.SpectralPseudoinverse
import Mathlib.Analysis.Matrix.Spectrum
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Function.L1Space.Integrable
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Two-Scale Effective Dimension (2SED) and Lemma 1 Upper-Bound Analysis

Formalization of Section II-B and Section IV-B from
`arXiv:2505.02985v1` under standard Lean axioms, using Mathlib's canonical `CFC.sqrt`
(`MatrixOrder`) and importing Section II-A Fisher matrices from
`Papers.arxiv_2505_02985.FisherInfo`.

## Source correspondence (`nonconvex-cdc25.tex`)

- Definition 4, Eqs. (4)–(6):
  `posSemidef_cfcSqrt`, `cfcSqrt_mul_self`, `det_one_add_smul_cfcSqrt_eq_prod_eigenvalues`,
  `det_one_add_smul_cfcSqrt_ge_one`, `curvatureEffectiveDim`, `twoScaleEffectiveDim`,
  `pointwiseCurvatureEffectiveDim`, `pointwiseTwoScaleEffectiveDim`,
  `curvatureEffectiveDim_const`, `twoScaleEffectiveDim_const`,
  `pointwiseCurvatureEffectiveDim_eq_sum_log_eigenvalues`, `curvatureEffectiveDim_nonneg`,
  `twoScaleEffectiveDim_nonneg`, `pointwiseCurvatureEffectiveDim_nonneg`,
  `pointwiseTwoScaleEffectiveDim_nonneg`, `twoScaleEffectiveDim_zeta_one`.
- Lemma 1 (Section IV-B): `emaGeomWeightSum_eq`, `emaGeomWeightSum_le_one`,
  `eigenvalues_le_trace_of_posSemidef`, `emaFisherMatrix`, `posSemidef_emaFisherMatrix`,
  `trace_emaFisherMatrix_le`, `eigenvalues_emaFisherMatrix_le`, `det_one_add_rpow_cfcSqrt_le`,
  `twoScaleEffectiveDim_UpperBound`, `twoScaleEffectiveDim_UpperBound_mono`,
  `twoScaleEffectiveDim_UpperBound_pos`, `twoScaleEffectiveDim_le_upperBound`,
  `pointwiseTwoScaleEffectiveDim_le_upperBound`,
  `pointwiseTwoScaleEffectiveDim_emaFisherMatrix_le_upperBound`,
  `twoScaleEffectiveDim_emaFisherMatrix_le_upperBound`,
  `exists_twoScaleEffectiveDim_uniform_bound`,
  `exists_emaFisherMatrix_twoScaleEffectiveDim_uniform_bound`,
  `exists_pointwiseEmaFisherMatrix_twoScaleEffectiveDim_uniform_bound`,
  `twoScaleEffectiveDim_emaFisherMatrix_dim1_le_upperBound`,
  `twoScaleEffectiveDim_emaFisherMatrix_dim2_le_upperBound`,
  `exists_dim3_emaFisherMatrix_exceeding_twoScaleEffectiveDim_bound`,
  `exists_dim3_emaFisherMatrix_exceeding_paper_bound`,
  `exists_unbiased_dim3_emaFisherMatrix_exceeding_twoScaleEffectiveDim_bound`,
  `exists_unbiased_dim3_emaFisherMatrix_exceeding_paper_bound`.

## Formalization Notes

In Lemma 1, bounding only the gradient second moment
$\mathbb{E}[\|g_s\|^2] \le G^2 + \sigma^2$ suffices in dimensions $d_j = 1$
(`twoScaleEffectiveDim_emaFisherMatrix_dim1_le_upperBound`) and $d_j = 2$
(`twoScaleEffectiveDim_emaFisherMatrix_dim2_le_upperBound`), whereas in dimension $d_j \ge 3$ it
does not control $\mathbb{E}[\det(I_{d_j} + \varepsilon^{-\xi} \widehat{F}^{1/2})]$, even when the
stochastic gradients are unbiased ($\mathbb{E}[g_s] = 0$) and satisfy $\mathbb{E}[\|g_s\|^2] \le 1$
(`exists_dim3_emaFisherMatrix_exceeding_twoScaleEffectiveDim_bound`,
`exists_dim3_emaFisherMatrix_exceeding_paper_bound`,
`exists_unbiased_dim3_emaFisherMatrix_exceeding_twoScaleEffectiveDim_bound`,
`exists_unbiased_dim3_emaFisherMatrix_exceeding_paper_bound`). Under uniform/pointwise gradient
norm control $\|g_s\|^2 \le G^2 + \sigma^2$, both expectation-based and pointwise bounds hold.
-/

public section
noncomputable section

namespace Papers.arxiv_2505_02985

open Filter Finset Matrix MeasureTheory
open scoped BigOperators ENNReal Matrix MatrixOrder Topology

/-! ### Continuous Functional Calculus Square Root and Spectral Determinant -/

section CFCSqrtAPI

/-- The continuous functional calculus square root `CFC.sqrt F` is positive semi-definite. -/
theorem posSemidef_cfcSqrt {d : ℕ} (F : Matrix (Fin d) (Fin d) ℝ) : (CFC.sqrt F).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg F)

/-- For any positive semi-definite matrix $F$, $(\mathrm{CFC.sqrt}\ F)^2 = F$. -/
theorem cfcSqrt_mul_self {d : ℕ} {F : Matrix (Fin d) (Fin d) ℝ} (hF : F.PosSemidef) :
    CFC.sqrt F * CFC.sqrt F = F :=
  CFC.sqrt_mul_sqrt_self F (Matrix.nonneg_iff_posSemidef.mpr hF)

/-- Spectral determinant factorization: for positive semi-definite $F$ and $c \in \mathbb{R}$,
$\det(I_d + c\,\mathrm{CFC.sqrt}\ F) = \prod_{i=1}^d (1 + c \sqrt{\lambda_i(F)})$. -/
theorem det_one_add_smul_cfcSqrt_eq_prod_eigenvalues {d : ℕ}
    {F : Matrix (Fin d) (Fin d) ℝ} (hF : F.PosSemidef) (c : ℝ) :
    (1 + c • CFC.sqrt F).det =
      ∏ i : Fin d, (1 + c * Real.sqrt (hF.isHermitian.eigenvalues i)) := by
  rw [CFC.sqrt_eq_cfc, cfc_nnreal_eq_real _ F, hF.isHermitian.cfc_eq,
    Matrix.IsHermitian.cfc, Unitary.conjStarAlgAut_apply]
  set U : Matrix (Fin d) (Fin d) ℝ :=
    (hF.isHermitian.eigenvectorUnitary : Matrix (Fin d) (Fin d) ℝ)
  set dv : Fin d → ℝ := fun i ↦ Real.sqrt (hF.isHermitian.eigenvalues i)
  have hdiag_eq : (RCLike.ofReal ∘ (fun x : ℝ ↦ ((NNReal.sqrt x.toNNReal : NNReal) : ℝ)) ∘
      hF.isHermitian.eigenvalues) = dv := by
    ext i; simp [dv, Real.coe_sqrt, Real.coe_toNNReal', max_eq_left (hF.eigenvalues_nonneg i)]
  rw [hdiag_eq]
  have hU : U * star U = 1 := Unitary.coe_mul_star_self hF.isHermitian.eigenvectorUnitary
  have hfac :
      1 + c • (U * diagonal dv * star U) = U * diagonal (fun i ↦ 1 + c * dv i) * star U := by
    calc 1 + c • (U * diagonal dv * star U)
        = U * 1 * star U + (U * (c • diagonal dv)) * star U := by
          rw [Matrix.mul_one, hU, Matrix.mul_smul, Matrix.smul_mul]
      _ = U * (1 + c • diagonal dv) * star U := by rw [← Matrix.add_mul, ← Matrix.mul_add]
      _ = U * diagonal (fun i ↦ 1 + c * dv i) * star U := by
          congr 2; ext i k; by_cases hik : i = k <;> simp [hik]
  rw [hfac, Matrix.det_mul, Matrix.det_mul, mul_right_comm, ← Matrix.det_mul, hU,
    Matrix.det_one, one_mul, Matrix.det_diagonal]

/-- For positive semi-definite $F$ and $c \ge 0$, $\det(I_d + c\,\mathrm{CFC.sqrt}\ F) \ge 1$. -/
theorem det_one_add_smul_cfcSqrt_ge_one {d : ℕ}
    {F : Matrix (Fin d) (Fin d) ℝ} (hF : F.PosSemidef) {c : ℝ} (hc : 0 ≤ c) :
    1 ≤ (1 + c • CFC.sqrt F).det := by
  rw [det_one_add_smul_cfcSqrt_eq_prod_eigenvalues hF c]
  calc (1 : ℝ) = ∏ _i : Fin d, (1 : ℝ) := by simp
    _ ≤ ∏ i : Fin d, (1 + c * Real.sqrt (hF.isHermitian.eigenvalues i)) :=
      Finset.prod_le_prod₀ (fun _ _ ↦ zero_le_one) fun i _ ↦
        le_add_of_nonneg_right (mul_nonneg hc (Real.sqrt_nonneg _))

end CFCSqrtAPI

/-! ### Two-Scale Effective Dimension (2SED) -/

section TwoScaleEffectiveDimension

variable {Θ : Type*} [MeasurableSpace Θ]

/-- Curvature-based effective dimension $d_{\mathrm{curv}}(\varepsilon) =
\log \mathbb{E}_\vartheta[\det(I_d + \varepsilon^{-\xi} \widehat{F}(\vartheta)^{1/2})] /
|\log(\varepsilon^\xi)|$. -/
@[nolint defsWithUnderscore]
def curvatureEffectiveDim {d : ℕ} (ν : Measure Θ)
    (Fhat : Θ → Matrix (Fin d) (Fin d) ℝ) (ε ξ : ℝ) : ℝ :=
  Real.log (∫ ϑ, (1 + (ε ^ (-ξ)) • CFC.sqrt (Fhat ϑ)).det ∂ν) / |Real.log (ε ^ ξ)|

/-- Definitional expansion of `curvatureEffectiveDim`. -/
theorem curvatureEffectiveDim_def {d : ℕ} (ν : Measure Θ)
    (Fhat : Θ → Matrix (Fin d) (Fin d) ℝ) (ε ξ : ℝ) :
    curvatureEffectiveDim ν Fhat ε ξ =
      Real.log (∫ ϑ, (1 + (ε ^ (-ξ)) • CFC.sqrt (Fhat ϑ)).det ∂ν) / |Real.log (ε ^ ξ)| := by rfl

/-- Two-Scale Effective Dimension $d_\zeta(\varepsilon) = \zeta d + (1 - \zeta)
d_{\mathrm{curv}}(\varepsilon)$. -/
@[nolint defsWithUnderscore]
def twoScaleEffectiveDim {d : ℕ} (ν : Measure Θ)
    (Fhat : Θ → Matrix (Fin d) (Fin d) ℝ) (ζ ε ξ : ℝ) : ℝ :=
  ζ * (d : ℝ) + (1 - ζ) * curvatureEffectiveDim ν Fhat ε ξ

/-- Definitional expansion of `twoScaleEffectiveDim`. -/
theorem twoScaleEffectiveDim_def {d : ℕ} (ν : Measure Θ)
    (Fhat : Θ → Matrix (Fin d) (Fin d) ℝ) (ζ ε ξ : ℝ) :
    twoScaleEffectiveDim ν Fhat ζ ε ξ =
      ζ * (d : ℝ) + (1 - ζ) * curvatureEffectiveDim ν Fhat ε ξ := by rfl

/-- Pointwise curvature effective dimension
$\log \det(I_d + \varepsilon^{-\xi} \widehat{F}^{1/2}) / |\log(\varepsilon^\xi)|$. -/
@[nolint defsWithUnderscore]
def pointwiseCurvatureEffectiveDim {d : ℕ} (Fhat : Matrix (Fin d) (Fin d) ℝ) (ε ξ : ℝ) : ℝ :=
  Real.log (1 + (ε ^ (-ξ)) • CFC.sqrt Fhat).det / |Real.log (ε ^ ξ)|

/-- Definitional expansion of `pointwiseCurvatureEffectiveDim`. -/
theorem pointwiseCurvatureEffectiveDim_def {d : ℕ} (Fhat : Matrix (Fin d) (Fin d) ℝ) (ε ξ : ℝ) :
    pointwiseCurvatureEffectiveDim Fhat ε ξ =
      Real.log (1 + (ε ^ (-ξ)) • CFC.sqrt Fhat).det / |Real.log (ε ^ ξ)| := by rfl

/-- Pointwise Two-Scale Effective Dimension
$\zeta d + (1 - \zeta) d_{\mathrm{curv}}(\varepsilon)$. -/
@[nolint defsWithUnderscore]
def pointwiseTwoScaleEffectiveDim {d : ℕ} (Fhat : Matrix (Fin d) (Fin d) ℝ) (ζ ε ξ : ℝ) : ℝ :=
  ζ * (d : ℝ) + (1 - ζ) * pointwiseCurvatureEffectiveDim Fhat ε ξ

/-- Definitional expansion of `pointwiseTwoScaleEffectiveDim`. -/
theorem pointwiseTwoScaleEffectiveDim_def {d : ℕ} (Fhat : Matrix (Fin d) (Fin d) ℝ) (ζ ε ξ : ℝ) :
    pointwiseTwoScaleEffectiveDim Fhat ζ ε ξ =
      ζ * (d : ℝ) + (1 - ζ) * pointwiseCurvatureEffectiveDim Fhat ε ξ := by rfl

/-- Constant-matrix specialization of `curvatureEffectiveDim`. -/
theorem curvatureEffectiveDim_const {d : ℕ} (ν : Measure Θ) [IsProbabilityMeasure ν]
    (Fhat : Matrix (Fin d) (Fin d) ℝ) (ε ξ : ℝ) :
    curvatureEffectiveDim ν (fun _ ↦ Fhat) ε ξ = pointwiseCurvatureEffectiveDim Fhat ε ξ := by
  simp [curvatureEffectiveDim_def, pointwiseCurvatureEffectiveDim_def]

/-- Constant-matrix specialization of `twoScaleEffectiveDim`. -/
theorem twoScaleEffectiveDim_const {d : ℕ} (ν : Measure Θ) [IsProbabilityMeasure ν]
    (Fhat : Matrix (Fin d) (Fin d) ℝ) (ζ ε ξ : ℝ) :
    twoScaleEffectiveDim ν (fun _ ↦ Fhat) ζ ε ξ = pointwiseTwoScaleEffectiveDim Fhat ζ ε ξ := by
  simp [twoScaleEffectiveDim_def, pointwiseTwoScaleEffectiveDim_def, curvatureEffectiveDim_const]

/-- Spectral log-sum representation of `pointwiseCurvatureEffectiveDim`. -/
theorem pointwiseCurvatureEffectiveDim_eq_sum_log_eigenvalues {d : ℕ}
    {Fhat : Matrix (Fin d) (Fin d) ℝ} (hF : Fhat.PosSemidef) {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) :
    pointwiseCurvatureEffectiveDim Fhat ε ξ =
      (∑ i : Fin d, Real.log (1 + ε ^ (-ξ) * Real.sqrt (hF.isHermitian.eigenvalues i))) /
        |Real.log (ε ^ ξ)| := by
  rw [pointwiseCurvatureEffectiveDim_def, det_one_add_smul_cfcSqrt_eq_prod_eigenvalues hF,
    Real.log_prod]
  exact fun i _ ↦ (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
    (mul_nonneg (Real.rpow_nonneg hε.le (-ξ)) (Real.sqrt_nonneg _)))).ne'

private lemma abs_log_rpow_eq_mul_abs_log {ε ξ : ℝ} (hε0 : 0 < ε) (hξ : 0 < ξ) :
    |Real.log (ε ^ ξ)| = ξ * |Real.log ε| := by rw [Real.log_rpow hε0, abs_mul, abs_of_pos hξ]

/-- Nonnegativity of `curvatureEffectiveDim` for positive semi-definite matrices. -/
theorem curvatureEffectiveDim_nonneg {d : ℕ} (ν : Measure Θ) [IsProbabilityMeasure ν]
    (Fhat : Θ → Matrix (Fin d) (Fin d) ℝ) (hPSD : ∀ ϑ, (Fhat ϑ).PosSemidef)
    {ε : ℝ} (hε : 0 < ε) (ξ : ℝ)
    (hint : Integrable (fun ϑ ↦ (1 + (ε ^ (-ξ)) • CFC.sqrt (Fhat ϑ)).det) ν) :
    0 ≤ curvatureEffectiveDim ν Fhat ε ξ := by
  rw [curvatureEffectiveDim_def]
  refine div_nonneg (Real.log_nonneg ?_) (abs_nonneg _)
  exact (by simp : (1 : ℝ) = ∫ _ϑ : Θ, (1 : ℝ) ∂ν).trans_le
    (integral_mono (integrable_const 1) hint fun ϑ ↦
      det_one_add_smul_cfcSqrt_ge_one (hPSD ϑ) (Real.rpow_nonneg hε.le (-ξ)))

/-- Nonnegativity of `twoScaleEffectiveDim` for $\zeta \in [0, 1]$ and PSD matrices. -/
theorem twoScaleEffectiveDim_nonneg {d : ℕ} (ν : Measure Θ) [IsProbabilityMeasure ν]
    (Fhat : Θ → Matrix (Fin d) (Fin d) ℝ) (hPSD : ∀ ϑ, (Fhat ϑ).PosSemidef)
    {ζ ε : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hε : 0 < ε) (ξ : ℝ)
    (hint : Integrable (fun ϑ ↦ (1 + (ε ^ (-ξ)) • CFC.sqrt (Fhat ϑ)).det) ν) :
    0 ≤ twoScaleEffectiveDim ν Fhat ζ ε ξ := by
  rw [twoScaleEffectiveDim_def]
  exact add_nonneg (mul_nonneg hζ0 (Nat.cast_nonneg d))
    (mul_nonneg (sub_nonneg.mpr hζ1) (curvatureEffectiveDim_nonneg ν Fhat hPSD hε ξ hint))

/-- Nonnegativity of `pointwiseCurvatureEffectiveDim` for PSD matrices. -/
theorem pointwiseCurvatureEffectiveDim_nonneg {d : ℕ}
    {Fhat : Matrix (Fin d) (Fin d) ℝ} (hF : Fhat.PosSemidef) {ε : ℝ} (hε : 0 < ε) (ξ : ℝ) :
    0 ≤ pointwiseCurvatureEffectiveDim Fhat ε ξ := by
  rw [pointwiseCurvatureEffectiveDim_def]
  exact div_nonneg
    (Real.log_nonneg (det_one_add_smul_cfcSqrt_ge_one hF (Real.rpow_nonneg hε.le (-ξ))))
    (abs_nonneg _)

/-- Nonnegativity of `pointwiseTwoScaleEffectiveDim` for $\zeta \in [0, 1]$ and PSD matrices. -/
theorem pointwiseTwoScaleEffectiveDim_nonneg {d : ℕ}
    {Fhat : Matrix (Fin d) (Fin d) ℝ} (hF : Fhat.PosSemidef)
    {ζ ε : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ ≤ 1) (hε : 0 < ε) (ξ : ℝ) :
    0 ≤ pointwiseTwoScaleEffectiveDim Fhat ζ ε ξ := by
  rw [pointwiseTwoScaleEffectiveDim_def]
  exact add_nonneg (mul_nonneg hζ0 (Nat.cast_nonneg d))
    (mul_nonneg (sub_nonneg.mpr hζ1) (pointwiseCurvatureEffectiveDim_nonneg hF hε ξ))

/-- Limit recovery at $\zeta = 1$: $d_1(\varepsilon) = d$. -/
@[simp, grind =]
theorem twoScaleEffectiveDim_zeta_one {d : ℕ} (ν : Measure Θ)
    (Fhat : Θ → Matrix (Fin d) (Fin d) ℝ) (ε ξ : ℝ) :
    twoScaleEffectiveDim ν Fhat 1 ε ξ = (d : ℝ) := by simp [twoScaleEffectiveDim_def]

end TwoScaleEffectiveDimension

/-! ### EMA Fisher Matrix and Bounding the 2SED Measure -/

section Bounding2SED

variable {Θ Ω : Type*} [MeasurableSpace Θ] [MeasurableSpace Ω]

/-- EMA geometric weight sum $\sum_{s=0}^{t-1} (1 - \gamma)^s \gamma = 1 - (1 - \gamma)^t$. -/
theorem emaGeomWeightSum_eq (γ : ℝ) (t : ℕ) :
    (∑ s ∈ Finset.range t, (1 - γ) ^ s * γ) = 1 - (1 - γ) ^ t := by
  induction t with
  | zero => simp
  | succ k ih => rw [Finset.sum_range_succ, ih, pow_succ]; ring

/-- For $\gamma \le 1$, $\sum_{s=0}^{t-1} (1 - \gamma)^s \gamma \le 1$. -/
theorem emaGeomWeightSum_le_one {γ : ℝ} (hγ1 : γ ≤ 1) (t : ℕ) :
    (∑ s ∈ Finset.range t, (1 - γ) ^ s * γ) ≤ 1 := by
  rw [emaGeomWeightSum_eq γ t]; linarith [pow_nonneg (sub_nonneg.mpr hγ1) t]

/-- Every eigenvalue of a positive semi-definite matrix is bounded above by its trace. -/
theorem eigenvalues_le_trace_of_posSemidef {d_j : ℕ}
    {A : Matrix (Fin d_j) (Fin d_j) ℝ} (hA : A.PosSemidef) (i : Fin d_j) :
    hA.isHermitian.eigenvalues i ≤ A.trace := by
  rw [hA.isHermitian.trace_eq_sum_eigenvalues]
  exact Finset.single_le_sum (fun k _ ↦ hA.eigenvalues_nonneg k) (Finset.mem_univ i)

/-- EMA Fisher matrix $\sum_{s=0}^{t-1} (1 - \gamma)^s \gamma g_s g_s^\top$. -/
@[nolint defsWithUnderscore]
def emaFisherMatrix {d_j : ℕ} (γ : ℝ) (t : ℕ) (g : ℕ → Fin d_j → ℝ) :
    Matrix (Fin d_j) (Fin d_j) ℝ :=
  ∑ s ∈ Finset.range t, ((1 - γ) ^ s * γ) • vecOuterProd (g s)

/-- Definitional expansion of `emaFisherMatrix`. -/
theorem emaFisherMatrix_def {d_j : ℕ} (γ : ℝ) (t : ℕ) (g : ℕ → Fin d_j → ℝ) :
    emaFisherMatrix γ t g =
      ∑ s ∈ Finset.range t, ((1 - γ) ^ s * γ) • vecOuterProd (g s) := by rfl

/-- For $\gamma \in [0, 1]$, `emaFisherMatrix γ t g` is positive semi-definite. -/
theorem posSemidef_emaFisherMatrix {d_j : ℕ} {γ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (t : ℕ) (g : ℕ → Fin d_j → ℝ) : (emaFisherMatrix γ t g).PosSemidef := by
  rw [emaFisherMatrix_def]
  induction t with
  | zero => simp [Matrix.PosSemidef.zero]
  | succ k ih =>
    rw [Finset.sum_range_succ]
    exact ih.add ((posSemidef_vecOuterProd (g k)).smul
      (mul_nonneg (pow_nonneg (sub_nonneg.mpr hγ1) k) hγ0))

private lemma trace_emaFisherMatrix_eq {d_j : ℕ} (γ : ℝ) (t : ℕ) (g : ℕ → Fin d_j → ℝ) :
    (emaFisherMatrix γ t g).trace =
      ∑ s ∈ Finset.range t, ((1 - γ) ^ s * γ) * (∑ i : Fin d_j, (g s i) ^ 2) := by
  rw [emaFisherMatrix_def]
  induction t with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ, Matrix.trace_add, ih,
      Matrix.trace_smul, trace_vecOuterProd, smul_eq_mul]

/-- Trace bound for `emaFisherMatrix γ t g` under uniform gradient norm control. -/
theorem trace_emaFisherMatrix_le {d_j : ℕ} {γ G σ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (t : ℕ) (g : ℕ → Fin d_j → ℝ)
    (hg : ∀ s < t, (∑ i : Fin d_j, (g s i) ^ 2) ≤ G ^ 2 + σ ^ 2) :
    (emaFisherMatrix γ t g).trace ≤ G ^ 2 + σ ^ 2 := by
  rw [trace_emaFisherMatrix_eq]
  calc ∑ s ∈ Finset.range t, ((1 - γ) ^ s * γ) * (∑ i : Fin d_j, (g s i) ^ 2)
      ≤ ∑ s ∈ Finset.range t, ((1 - γ) ^ s * γ) * (G ^ 2 + σ ^ 2) :=
        Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left
          (hg s (Finset.mem_range.mp hs)) (mul_nonneg (pow_nonneg (sub_nonneg.mpr hγ1) s) hγ0)
    _ = (∑ s ∈ Finset.range t, (1 - γ) ^ s * γ) * (G ^ 2 + σ ^ 2) := by rw [← Finset.sum_mul]
    _ ≤ 1 * (G ^ 2 + σ ^ 2) :=
        mul_le_mul_of_nonneg_right (emaGeomWeightSum_le_one hγ1 t) (by positivity)
    _ = G ^ 2 + σ ^ 2 := one_mul _

/-- Eigenvalue bound for `emaFisherMatrix γ t g` under uniform gradient norm control. -/
theorem eigenvalues_emaFisherMatrix_le {d_j : ℕ} {γ G σ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (t : ℕ) (g : ℕ → Fin d_j → ℝ)
    (hg : ∀ s < t, (∑ i : Fin d_j, (g s i) ^ 2) ≤ G ^ 2 + σ ^ 2) (i : Fin d_j) :
    (posSemidef_emaFisherMatrix hγ0 hγ1 t g).isHermitian.eigenvalues i ≤ G ^ 2 + σ ^ 2 :=
  (eigenvalues_le_trace_of_posSemidef (posSemidef_emaFisherMatrix hγ0 hγ1 t g) i).trans
    (trace_emaFisherMatrix_le hγ0 hγ1 t g hg)

/-- Determinant upper bound $\det(I_{d_j} + \varepsilon^{-\xi} \widehat{F}^{1/2}) \le
(1 + \varepsilon^{-\xi} \sqrt{G^2 + \sigma^2})^{d_j}$ from eigenvalue control. -/
theorem det_one_add_rpow_cfcSqrt_le {d_j : ℕ}
    {Fhat : Matrix (Fin d_j) (Fin d_j) ℝ} (hF : Fhat.PosSemidef)
    {G σ ε ξ : ℝ} (hε : 0 < ε)
    (heig : ∀ i : Fin d_j, hF.isHermitian.eigenvalues i ≤ G ^ 2 + σ ^ 2) :
    (1 + (ε ^ (-ξ)) • CFC.sqrt Fhat).det ≤
      (1 + ε ^ (-ξ) * Real.sqrt (G ^ 2 + σ ^ 2)) ^ d_j := by
  rw [det_one_add_smul_cfcSqrt_eq_prod_eigenvalues hF]
  have hc : 0 ≤ ε ^ (-ξ) := Real.rpow_nonneg hε.le (-ξ)
  calc ∏ i : Fin d_j, (1 + ε ^ (-ξ) * Real.sqrt (hF.isHermitian.eigenvalues i))
      ≤ ∏ _i : Fin d_j, (1 + ε ^ (-ξ) * Real.sqrt (G ^ 2 + σ ^ 2)) :=
        Finset.prod_le_prod₀
          (fun i _ ↦ add_nonneg zero_le_one (mul_nonneg hc (Real.sqrt_nonneg _)))
          fun i _ ↦ add_le_add le_rfl (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (heig i)) hc)
    _ = (1 + ε ^ (-ξ) * Real.sqrt (G ^ 2 + σ ^ 2)) ^ d_j := by simp [Finset.prod_const]

/-- Explicit finite upper bound $d_{\mathrm{max,finite}}$ on the 2SED for dimension $d_j$. -/
@[nolint defsWithUnderscore]
def twoScaleEffectiveDim_UpperBound (d_j : ℕ) (ζ ε ξ G σ : ℝ) : ℝ :=
  ζ * (d_j : ℝ) + (1 - ζ) * ((d_j : ℝ) *
    Real.log (1 + ε ^ (-ξ) * Real.sqrt (G ^ 2 + σ ^ 2)) / (ξ * |Real.log ε|))

/-- Definitional expansion of `twoScaleEffectiveDim_UpperBound`. -/
theorem twoScaleEffectiveDim_UpperBound_def (d_j : ℕ) (ζ ε ξ G σ : ℝ) :
    twoScaleEffectiveDim_UpperBound d_j ζ ε ξ G σ = ζ * (d_j : ℝ) + (1 - ζ) * ((d_j : ℝ) *
      Real.log (1 + ε ^ (-ξ) * Real.sqrt (G ^ 2 + σ ^ 2)) / (ξ * |Real.log ε|)) := by rfl

/-- Monotonicity of `twoScaleEffectiveDim_UpperBound` in the layer dimension $d_j \le d_{\max}$. -/
theorem twoScaleEffectiveDim_UpperBound_mono {d_j d_top : ℕ} (hd : d_j ≤ d_top)
    {ζ ε ξ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) (hξ : 0 < ξ)
    (G σ : ℝ) :
    twoScaleEffectiveDim_UpperBound d_j ζ ε ξ G σ ≤
      twoScaleEffectiveDim_UpperBound d_top ζ ε ξ G σ := by
  rw [twoScaleEffectiveDim_UpperBound_def, twoScaleEffectiveDim_UpperBound_def]
  have hd_cast : (d_j : ℝ) ≤ (d_top : ℝ) := Nat.cast_le.mpr hd
  have hlog_nn : 0 ≤ Real.log (1 + ε ^ (-ξ) * Real.sqrt (G ^ 2 + σ ^ 2)) :=
    Real.log_nonneg (le_add_of_nonneg_right
      (mul_nonneg (Real.rpow_nonneg hε0.le (-ξ)) (Real.sqrt_nonneg _)))
  have hden_pos : 0 < ξ * |Real.log ε| := mul_pos hξ (abs_pos.mpr (Real.log_neg hε0 hε1).ne)
  exact add_le_add (mul_le_mul_of_nonneg_left hd_cast hζ0)
    (mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hd_cast hlog_nn) hden_pos.le)
      (sub_nonneg.mpr hζ1.le))

/-- Strict positivity of `twoScaleEffectiveDim_UpperBound` for $d_j \ge 1, G^2 + \sigma^2 > 0$. -/
theorem twoScaleEffectiveDim_UpperBound_pos {d_j : ℕ} (hd : 0 < d_j)
    {ζ ε ξ G σ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) (hξ : 0 < ξ)
    (hGσ : 0 < G ^ 2 + σ ^ 2) : 0 < twoScaleEffectiveDim_UpperBound d_j ζ ε ξ G σ := by
  rw [twoScaleEffectiveDim_UpperBound_def]
  have hd_pos : (0 : ℝ) < d_j := Nat.cast_pos.mpr hd
  have hlog_pos : 0 < Real.log (1 + ε ^ (-ξ) * Real.sqrt (G ^ 2 + σ ^ 2)) :=
    Real.log_pos (lt_add_of_pos_right 1
      (mul_pos (Real.rpow_pos_of_pos hε0 (-ξ)) (Real.sqrt_pos.mpr hGσ)))
  have hden_pos : 0 < ξ * |Real.log ε| := mul_pos hξ (abs_pos.mpr (Real.log_neg hε0 hε1).ne)
  exact add_pos_of_nonneg_of_pos (mul_nonneg hζ0 hd_pos.le)
    (mul_pos (sub_pos.mpr hζ1) (div_pos (mul_pos hd_pos hlog_pos) hden_pos))

/-- Expectation-based per-layer 2SED upper bound from uniform eigenvalue control. -/
theorem twoScaleEffectiveDim_le_upperBound {d_j : ℕ} (ν : Measure Θ) [IsProbabilityMeasure ν]
    (Fhat : Θ → Matrix (Fin d_j) (Fin d_j) ℝ) (hPSD : ∀ ϑ, (Fhat ϑ).PosSemidef)
    {ζ ε ξ G σ : ℝ} (hζ1 : ζ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) (hξ : 0 < ξ)
    (heig : ∀ ϑ (i : Fin d_j), (hPSD ϑ).isHermitian.eigenvalues i ≤ G ^ 2 + σ ^ 2)
    (hint : Integrable (fun ϑ ↦ (1 + (ε ^ (-ξ)) • CFC.sqrt (Fhat ϑ)).det) ν) :
    twoScaleEffectiveDim ν Fhat ζ ε ξ ≤ twoScaleEffectiveDim_UpperBound d_j ζ ε ξ G σ := by
  rw [twoScaleEffectiveDim_def, curvatureEffectiveDim_def, twoScaleEffectiveDim_UpperBound_def,
    abs_log_rpow_eq_mul_abs_log hε0 hξ]
  have hint_pos : 0 < ∫ ϑ, (1 + (ε ^ (-ξ)) • CFC.sqrt (Fhat ϑ)).det ∂ν :=
    lt_of_lt_of_le zero_lt_one ((by simp : (1 : ℝ) = ∫ _ϑ : Θ, (1 : ℝ) ∂ν).trans_le
      (integral_mono (integrable_const 1) hint fun ϑ ↦
        det_one_add_smul_cfcSqrt_ge_one (hPSD ϑ) (Real.rpow_nonneg hε0.le (-ξ))))
  have hint_le : (∫ ϑ, (1 + (ε ^ (-ξ)) • CFC.sqrt (Fhat ϑ)).det ∂ν) ≤
      (1 + ε ^ (-ξ) * Real.sqrt (G ^ 2 + σ ^ 2)) ^ d_j :=
    (integral_mono hint (integrable_const _) fun ϑ ↦
      det_one_add_rpow_cfcSqrt_le (hPSD ϑ) hε0 (heig ϑ)).trans_eq (by simp)
  have hlog_le : Real.log (∫ ϑ, (1 + (ε ^ (-ξ)) • CFC.sqrt (Fhat ϑ)).det ∂ν) ≤
      (d_j : ℝ) * Real.log (1 + ε ^ (-ξ) * Real.sqrt (G ^ 2 + σ ^ 2)) := by
    rw [← Real.log_pow]; exact Real.log_le_log hint_pos hint_le
  have hden_pos : 0 < ξ * |Real.log ε| := mul_pos hξ (abs_pos.mpr (Real.log_neg hε0 hε1).ne)
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hlog_le hden_pos.le) (sub_nonneg.mpr hζ1.le)) _

/-- Pointwise specialization of the per-layer 2SED upper bound. -/
theorem pointwiseTwoScaleEffectiveDim_le_upperBound {d_j : ℕ}
    {Fhat : Matrix (Fin d_j) (Fin d_j) ℝ} (hF : Fhat.PosSemidef)
    {ζ ε ξ G σ : ℝ} (hζ1 : ζ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) (hξ : 0 < ξ)
    (heig : ∀ i : Fin d_j, hF.isHermitian.eigenvalues i ≤ G ^ 2 + σ ^ 2) :
    pointwiseTwoScaleEffectiveDim Fhat ζ ε ξ ≤ twoScaleEffectiveDim_UpperBound d_j ζ ε ξ G σ := by
  rw [← twoScaleEffectiveDim_const (Measure.dirac ()) Fhat ζ ε ξ]
  exact twoScaleEffectiveDim_le_upperBound (Measure.dirac ()) (fun _ ↦ Fhat) (fun _ ↦ hF)
    hζ1 hε0 hε1 hξ (fun _ ↦ heig) (integrable_const _)

/-- Pointwise 2SED upper bound for `emaFisherMatrix γ t g` under uniform gradient norm control. -/
theorem pointwiseTwoScaleEffectiveDim_emaFisherMatrix_le_upperBound {d_j : ℕ}
    {γ ζ ε ξ G σ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hζ1 : ζ < 1) (hε0 : 0 < ε) (hε1 : ε < 1)
    (hξ : 0 < ξ) (t : ℕ) (g : ℕ → Fin d_j → ℝ)
    (hg : ∀ s < t, (∑ i : Fin d_j, (g s i) ^ 2) ≤ G ^ 2 + σ ^ 2) :
    pointwiseTwoScaleEffectiveDim (emaFisherMatrix γ t g) ζ ε ξ ≤
      twoScaleEffectiveDim_UpperBound d_j ζ ε ξ G σ :=
  pointwiseTwoScaleEffectiveDim_le_upperBound (posSemidef_emaFisherMatrix hγ0 hγ1 t g)
    hζ1 hε0 hε1 hξ (eigenvalues_emaFisherMatrix_le hγ0 hγ1 t g hg)

/-- Genuine expectation-based 2SED upper bound for random EMA Fisher matrices under pointwise
gradient norm control $\forall \omega, \forall s < t, \sum_i (g(\omega, s)_i)^2 \le
G^2 + \sigma^2$. -/
theorem twoScaleEffectiveDim_emaFisherMatrix_le_upperBound {d_j : ℕ}
    (P : Measure Ω) [IsProbabilityMeasure P] {γ ζ ε ξ G σ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hζ1 : ζ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) (hξ : 0 < ξ) (t : ℕ) (g : Ω → ℕ → Fin d_j → ℝ)
    (hg : ∀ ω, ∀ s < t, (∑ i : Fin d_j, (g ω s i) ^ 2) ≤ G ^ 2 + σ ^ 2)
    (hint : Integrable
      (fun ω ↦ (1 + (ε ^ (-ξ)) • CFC.sqrt (emaFisherMatrix γ t (g ω))).det) P) :
    twoScaleEffectiveDim P (fun ω ↦ emaFisherMatrix γ t (g ω)) ζ ε ξ ≤
      twoScaleEffectiveDim_UpperBound d_j ζ ε ξ G σ :=
  twoScaleEffectiveDim_le_upperBound P (fun ω ↦ emaFisherMatrix γ t (g ω))
    (fun ω ↦ posSemidef_emaFisherMatrix hγ0 hγ1 t (g ω)) hζ1 hε0 hε1 hξ
    (fun ω i ↦ eigenvalues_emaFisherMatrix_le hγ0 hγ1 t (g ω) (hg ω) i) hint

/-- Expectation-based uniform 2SED bound across all iterations $t$ and layers $j$. -/
theorem exists_twoScaleEffectiveDim_uniform_bound {ι : Type*} [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (d : ι → ℕ) (hd_pos : 0 < ∑ j : ι, d j)
    {ζ ε ξ G σ : ℝ} (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) (hξ : 0 < ξ)
    (hGσ : 0 < G ^ 2 + σ ^ 2) (Fhat : ℕ → (j : ι) → Ω → Matrix (Fin (d j)) (Fin (d j)) ℝ)
    (hPSD : ∀ t j ω, (Fhat t j ω).PosSemidef)
    (heig : ∀ t j ω (i : Fin (d j)), (hPSD t j ω).isHermitian.eigenvalues i ≤ G ^ 2 + σ ^ 2)
    (hint : ∀ t j, Integrable (fun ω ↦ (1 + (ε ^ (-ξ)) • CFC.sqrt (Fhat t j ω)).det) P) :
    ∃ dMaxFinite > 0, ∀ (t : ℕ) (j : ι), twoScaleEffectiveDim P (Fhat t j) ζ ε ξ ≤ dMaxFinite :=
  ⟨twoScaleEffectiveDim_UpperBound (∑ k : ι, d k) ζ ε ξ G σ,
    twoScaleEffectiveDim_UpperBound_pos hd_pos hζ0 hζ1 hε0 hε1 hξ hGσ, fun t j ↦
      (twoScaleEffectiveDim_le_upperBound P (Fhat t j) (hPSD t j) hζ1 hε0 hε1 hξ
        (heig t j) (hint t j)).trans (twoScaleEffectiveDim_UpperBound_mono
          (Finset.single_le_sum (fun k _ ↦ Nat.zero_le (d k)) (Finset.mem_univ j))
          hζ0 hζ1 hε0 hε1 hξ G σ)⟩

/-- Expectation-based end-to-end uniform 2SED bound for random EMA Fisher matrices. -/
theorem exists_emaFisherMatrix_twoScaleEffectiveDim_uniform_bound {ι : Type*} [Fintype ι]
    (P : Measure Ω) [IsProbabilityMeasure P] (d : ι → ℕ) (hd_pos : 0 < ∑ j : ι, d j)
    {γ ζ ε ξ G σ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1) (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1)
    (hε0 : 0 < ε) (hε1 : ε < 1) (hξ : 0 < ξ) (hGσ : 0 < G ^ 2 + σ ^ 2)
    (g : (j : ι) → Ω → ℕ → Fin (d j) → ℝ)
    (hg : ∀ j ω s, (∑ i : Fin (d j), (g j ω s i) ^ 2) ≤ G ^ 2 + σ ^ 2)
    (hint : ∀ t j, Integrable
      (fun ω ↦ (1 + (ε ^ (-ξ)) • CFC.sqrt (emaFisherMatrix γ t (g j ω))).det) P) :
    ∃ dMaxFinite > 0, ∀ (t : ℕ) (j : ι),
      twoScaleEffectiveDim P (fun ω ↦ emaFisherMatrix γ t (g j ω)) ζ ε ξ ≤ dMaxFinite :=
  exists_twoScaleEffectiveDim_uniform_bound P d hd_pos hζ0 hζ1 hε0 hε1 hξ hGσ
    (fun t j ω ↦ emaFisherMatrix γ t (g j ω))
    (fun t j ω ↦ posSemidef_emaFisherMatrix hγ0 hγ1 t (g j ω))
    (fun t j ω i ↦ eigenvalues_emaFisherMatrix_le hγ0 hγ1 t (g j ω) (fun s _ ↦ hg j ω s) i) hint

/-- Pointwise online uniform 2SED bound for trajectory EMA Fisher matrices. -/
theorem exists_pointwiseEmaFisherMatrix_twoScaleEffectiveDim_uniform_bound {ι : Type*} [Fintype ι]
    (d : ι → ℕ) (hd_pos : 0 < ∑ j : ι, d j) {γ ζ ε ξ G σ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hζ0 : 0 ≤ ζ) (hζ1 : ζ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) (hξ : 0 < ξ) (hGσ : 0 < G ^ 2 + σ ^ 2)
    (g : (j : ι) → ℕ → Fin (d j) → ℝ)
    (hg : ∀ j s, (∑ i : Fin (d j), (g j s i) ^ 2) ≤ G ^ 2 + σ ^ 2) :
    ∃ dMaxFinite > 0, ∀ (t : ℕ) (j : ι),
      pointwiseTwoScaleEffectiveDim (emaFisherMatrix γ t (g j)) ζ ε ξ ≤ dMaxFinite :=
  ⟨twoScaleEffectiveDim_UpperBound (∑ k : ι, d k) ζ ε ξ G σ,
    twoScaleEffectiveDim_UpperBound_pos hd_pos hζ0 hζ1 hε0 hε1 hξ hGσ, fun t j ↦
      (pointwiseTwoScaleEffectiveDim_emaFisherMatrix_le_upperBound hγ0 hγ1 hζ1 hε0 hε1 hξ t
        (g j) fun s _ ↦ hg j s).trans (twoScaleEffectiveDim_UpperBound_mono
          (Finset.single_le_sum (fun k _ ↦ Nat.zero_le (d k)) (Finset.mem_univ j))
          hζ0 hζ1 hε0 hε1 hξ G σ)⟩

end Bounding2SED

/-! ### Sharpness of the Second-Moment Hypothesis: 1D Proof vs. 3D Counterexample -/

section SecondMomentAnalysis

variable {Ω : Type*} [MeasurableSpace Ω]

private lemma integrable_range_sum_real {μ : Measure Ω} {f : ℕ → Ω → ℝ} :
    ∀ t : ℕ, (∀ s < t, Integrable (f s) μ) → Integrable (fun ω ↦ ∑ s ∈ Finset.range t, f s ω) μ
  | 0, _ => by simp
  | k + 1, hf => by
    simp_rw [Finset.sum_range_succ]
    exact (integrable_range_sum_real k fun s hs ↦ hf s (Nat.lt_succ_of_lt hs)).add
      (hf k (Nat.lt_succ_self k))

private lemma integral_range_sum_real {μ : Measure Ω} {f : ℕ → Ω → ℝ} :
    ∀ t : ℕ, (∀ s < t, Integrable (f s) μ) →
      (∫ ω, (∑ s ∈ Finset.range t, f s ω) ∂μ) = ∑ s ∈ Finset.range t, ∫ ω, f s ω ∂μ
  | 0, _ => by simp
  | k + 1, hf => by
    simp_rw [Finset.sum_range_succ]
    rw [integral_add (integrable_range_sum_real k fun s hs ↦ hf s (Nat.lt_succ_of_lt hs))
      (hf k (Nat.lt_succ_self k)), integral_range_sum_real k fun s hs ↦ hf s (Nat.lt_succ_of_lt hs)]

private lemma integrable_sqrt_of_nonneg {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX_nn : ∀ ω, 0 ≤ X ω) (hX_int : Integrable X P) :
    Integrable (fun ω ↦ Real.sqrt (X ω)) P := by
  refine Integrable.mono' ((integrable_const (1 : ℝ)).add hX_int)
    (Real.continuous_sqrt.comp_aestronglyMeasurable hX_int.aestronglyMeasurable)
    (Filter.Eventually.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (Real.sqrt_nonneg _)]
  change Real.sqrt (X ω) ≤ 1 + X ω
  by_cases h1 : X ω ≤ 1
  · exact (Real.sqrt_le_one.mpr h1).trans (le_add_of_nonneg_right (hX_nn ω))
  · push Not at h1; nlinarith [Real.sq_sqrt (hX_nn ω), Real.sqrt_nonneg (X ω)]

private lemma integral_sqrt_sq_le_integral {P : Measure Ω} [IsProbabilityMeasure P]
    {X : Ω → ℝ} (hX_nn : ∀ ω, 0 ≤ X ω) (hX_int : Integrable X P) :
    (∫ ω, Real.sqrt (X ω) ∂P) ^ 2 ≤ ∫ ω, X ω ∂P := by
  have hsqrt_int := integrable_sqrt_of_nonneg hX_nn hX_int
  set m : ℝ := ∫ ω, Real.sqrt (X ω) ∂P
  have hexp : (fun ω ↦ (Real.sqrt (X ω) - m) ^ 2) =
      fun ω ↦ (X ω - 2 * m * Real.sqrt (X ω)) + m ^ 2 := by
    ext ω; nlinarith [Real.sq_sqrt (hX_nn ω)]
  have hnonneg : 0 ≤ ∫ ω, (Real.sqrt (X ω) - m) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have hsub_int : Integrable (fun ω ↦ X ω - 2 * m * Real.sqrt (X ω)) P :=
    hX_int.sub (hsqrt_int.const_mul (2 * m))
  rw [hexp, integral_add hsub_int (integrable_const (m ^ 2)),
    integral_sub hX_int (hsqrt_int.const_mul (2 * m)), integral_const_mul] at hnonneg
  simp only [integral_const, probReal_univ, one_smul] at hnonneg
  change 0 ≤ (∫ ω, X ω ∂P) - 2 * m * m + m ^ 2 at hnonneg; nlinarith

/-- One-dimensional second-moment-only 2SED upper bound: for $d_j = 1$, assuming only
$\forall s < t, \mathbb{E}[(g(\omega, s)_0)^2] \le G^2 + \sigma^2$ (and integrability), the
expectation-based 2SED satisfies `twoScaleEffectiveDim_UpperBound 1 ζ ε ξ G σ` via
Cauchy–Schwarz. -/
theorem twoScaleEffectiveDim_emaFisherMatrix_dim1_le_upperBound
    (P : Measure Ω) [IsProbabilityMeasure P]
    {γ ζ ε ξ G σ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hζ1 : ζ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) (hξ : 0 < ξ)
    (t : ℕ) (g : Ω → ℕ → Fin 1 → ℝ)
    (hint_sq : ∀ s < t, Integrable (fun ω ↦ (g ω s 0) ^ 2) P)
    (hg : ∀ s < t, (∫ ω, (g ω s 0) ^ 2 ∂P) ≤ G ^ 2 + σ ^ 2) :
    twoScaleEffectiveDim P (fun ω ↦ emaFisherMatrix γ t (g ω)) ζ ε ξ ≤
      twoScaleEffectiveDim_UpperBound 1 ζ ε ξ G σ := by
  let X : Ω → ℝ := fun ω ↦ ∑ s ∈ Finset.range t, ((1 - γ) ^ s * γ) * (g ω s 0) ^ 2
  have htr_eq : ∀ ω, (emaFisherMatrix γ t (g ω)).trace = X ω := fun ω ↦ by
    rw [trace_emaFisherMatrix_eq]; simp [X]
  have hX_nn : ∀ ω, 0 ≤ X ω := fun ω ↦ Finset.sum_nonneg fun s _ ↦
    mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hγ1) s) hγ0) (sq_nonneg _)
  have hX_int : Integrable X P :=
    integrable_range_sum_real t fun s hs ↦ (hint_sq s hs).const_mul _
  have hsqrt_int := integrable_sqrt_of_nonneg hX_nn hX_int
  have hdet_eq : ∀ ω, (1 + (ε ^ (-ξ)) • CFC.sqrt (emaFisherMatrix γ t (g ω))).det =
      1 + ε ^ (-ξ) * Real.sqrt (X ω) := fun ω ↦ by
    have hpsd := posSemidef_emaFisherMatrix hγ0 hγ1 t (g ω)
    rw [det_one_add_smul_cfcSqrt_eq_prod_eigenvalues hpsd]
    have heig : hpsd.isHermitian.eigenvalues 0 = X ω := by
      have htr := hpsd.isHermitian.trace_eq_sum_eigenvalues
      simp only [Fin.sum_univ_one, RCLike.ofReal_real_eq_id, id_eq] at htr; rw [← htr, htr_eq]
    simp [heig]
  have hint_X_le : (∫ ω, X ω ∂P) ≤ G ^ 2 + σ ^ 2 := by
    rw [integral_range_sum_real t fun s hs ↦ (hint_sq s hs).const_mul _]
    calc ∑ s ∈ Finset.range t, ∫ ω, ((1 - γ) ^ s * γ) * (g ω s 0) ^ 2 ∂P
        = ∑ s ∈ Finset.range t, ((1 - γ) ^ s * γ) * ∫ ω, (g ω s 0) ^ 2 ∂P :=
          Finset.sum_congr rfl fun s _ ↦ integral_const_mul _ _
      _ ≤ ∑ s ∈ Finset.range t, ((1 - γ) ^ s * γ) * (G ^ 2 + σ ^ 2) :=
          Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left
            (hg s (Finset.mem_range.mp hs)) (mul_nonneg (pow_nonneg (sub_nonneg.mpr hγ1) s) hγ0)
      _ = (∑ s ∈ Finset.range t, (1 - γ) ^ s * γ) * (G ^ 2 + σ ^ 2) := by rw [← Finset.sum_mul]
      _ ≤ 1 * (G ^ 2 + σ ^ 2) :=
          mul_le_mul_of_nonneg_right (emaGeomWeightSum_le_one hγ1 t) (by positivity)
      _ = G ^ 2 + σ ^ 2 := one_mul _
  have hm_le : (∫ ω, Real.sqrt (X ω) ∂P) ≤ Real.sqrt (G ^ 2 + σ ^ 2) :=
    Real.le_sqrt_of_sq_le ((integral_sqrt_sq_le_integral hX_nn hX_int).trans hint_X_le)
  have hint_det_eq : (∫ ω, (1 + (ε ^ (-ξ)) • CFC.sqrt (emaFisherMatrix γ t (g ω))).det ∂P) =
      1 + ε ^ (-ξ) * ∫ ω, Real.sqrt (X ω) ∂P := by
    simp_rw [hdet_eq]
    rw [integral_add (integrable_const 1) (hsqrt_int.const_mul _), integral_const_mul,
      integral_const]; simp
  have hc_nn : 0 ≤ ε ^ (-ξ) := Real.rpow_nonneg hε0.le (-ξ)
  have hlog_le : Real.log (1 + ε ^ (-ξ) * ∫ ω, Real.sqrt (X ω) ∂P) ≤
      Real.log (1 + ε ^ (-ξ) * Real.sqrt (G ^ 2 + σ ^ 2)) :=
    Real.log_le_log (lt_of_lt_of_le zero_lt_one (le_add_of_nonneg_right
      (mul_nonneg hc_nn (integral_nonneg fun _ ↦ Real.sqrt_nonneg _))))
      (add_le_add le_rfl (mul_le_mul_of_nonneg_left hm_le hc_nn))
  have hden_pos : 0 < ξ * |Real.log ε| := mul_pos hξ (abs_pos.mpr (Real.log_neg hε0 hε1).ne)
  rw [twoScaleEffectiveDim_def, curvatureEffectiveDim_def, twoScaleEffectiveDim_UpperBound_def,
    abs_log_rpow_eq_mul_abs_log hε0 hξ, hint_det_eq]
  simp only [Nat.cast_one, one_mul]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hlog_le hden_pos.le) (sub_nonneg.mpr hζ1.le)) _

/-- Two-dimensional second-moment-only 2SED upper bound: for $d_j = 2$, assuming only
$\forall s < t, \mathbb{E}[\|g(\omega, s)\|^2] \le G^2 + \sigma^2$ (with measurability and $L^2$
integrability), the expectation-based 2SED satisfies `twoScaleEffectiveDim_UpperBound 2 ζ ε ξ G σ`
via Cauchy–Schwarz and AM–GM. -/
theorem twoScaleEffectiveDim_emaFisherMatrix_dim2_le_upperBound
    (P : Measure Ω) [IsProbabilityMeasure P]
    {γ ζ ε ξ G σ : ℝ} (hγ0 : 0 ≤ γ) (hγ1 : γ ≤ 1)
    (hζ1 : ζ < 1) (hε0 : 0 < ε) (hε1 : ε < 1) (hξ : 0 < ξ)
    (t : ℕ) (g : Ω → ℕ → Fin 2 → ℝ)
    (hg_meas : ∀ s < t, ∀ i : Fin 2, Measurable (fun ω ↦ g ω s i))
    (hint_sq : ∀ s < t, ∀ i : Fin 2, Integrable (fun ω ↦ (g ω s i) ^ 2) P)
    (hg : ∀ s < t, (∫ ω, ∑ i : Fin 2, (g ω s i) ^ 2 ∂P) ≤ G ^ 2 + σ ^ 2) :
    twoScaleEffectiveDim P (fun ω ↦ emaFisherMatrix γ t (g ω)) ζ ε ξ ≤
      twoScaleEffectiveDim_UpperBound 2 ζ ε ξ G σ := by
  let X : Ω → ℝ := fun ω ↦ ∑ s ∈ Finset.range t, ((1 - γ) ^ s * γ) *
    ((g ω s 0) ^ 2 + (g ω s 1) ^ 2)
  have htr_eq : ∀ ω, (emaFisherMatrix γ t (g ω)).trace = X ω := fun ω ↦ by
    rw [trace_emaFisherMatrix_eq]
    refine Finset.sum_congr rfl fun s _ ↦ ?_
    simp [Fin.sum_univ_two]
  have hX_nn : ∀ ω, 0 ≤ X ω := fun ω ↦ Finset.sum_nonneg fun s _ ↦
    mul_nonneg (mul_nonneg (pow_nonneg (sub_nonneg.mpr hγ1) s) hγ0) (by positivity)
  have hint_sum_sq : ∀ s < t, Integrable (fun ω ↦ (g ω s 0) ^ 2 + (g ω s 1) ^ 2) P :=
    fun s hs ↦ (hint_sq s hs 0).add (hint_sq s hs 1)
  have hX_int : Integrable X P :=
    integrable_range_sum_real t fun s hs ↦ (hint_sum_sq s hs).const_mul _
  have hsqrt_int := integrable_sqrt_of_nonneg hX_nn hX_int
  set c : ℝ := ε ^ (-ξ)
  have hc_nn : 0 ≤ c := Real.rpow_nonneg hε0.le (-ξ)
  have hdet_le : ∀ ω, (1 + c • CFC.sqrt (emaFisherMatrix γ t (g ω))).det ≤
      1 + c * Real.sqrt 2 * Real.sqrt (X ω) + (c ^ 2 / 2) * X ω := fun ω ↦ by
    have hpsd := posSemidef_emaFisherMatrix hγ0 hγ1 t (g ω)
    rw [det_one_add_smul_cfcSqrt_eq_prod_eigenvalues hpsd, Fin.prod_univ_two]
    set l0 : ℝ := hpsd.isHermitian.eigenvalues 0
    set l1 : ℝ := hpsd.isHermitian.eigenvalues 1
    have hl0 : 0 ≤ l0 := hpsd.eigenvalues_nonneg 0
    have hl1 : 0 ≤ l1 := hpsd.eigenvalues_nonneg 1
    have hsum : l0 + l1 = X ω := by
      have htr := hpsd.isHermitian.trace_eq_sum_eigenvalues
      simp only [Fin.sum_univ_two, RCLike.ofReal_real_eq_id, id_eq] at htr
      rw [← htr, htr_eq]
    have hprod_le : Real.sqrt l0 * Real.sqrt l1 ≤ X ω / 2 := by
      have hsq_sub : 0 ≤ (Real.sqrt l0 - Real.sqrt l1) ^ 2 := sq_nonneg _
      nlinarith [Real.sq_sqrt hl0, Real.sq_sqrt hl1]
    have hadd_le : Real.sqrt l0 + Real.sqrt l1 ≤ Real.sqrt 2 * Real.sqrt (X ω) := by
      have hsq : (Real.sqrt l0 + Real.sqrt l1) ^ 2 ≤ (Real.sqrt 2 * Real.sqrt (X ω)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (hX_nn ω)]
        have hsq_sub : 0 ≤ (Real.sqrt l0 - Real.sqrt l1) ^ 2 := sq_nonneg _
        nlinarith [Real.sq_sqrt hl0, Real.sq_sqrt hl1]
      nlinarith [Real.sqrt_nonneg l0, Real.sqrt_nonneg l1,
        mul_nonneg (Real.sqrt_nonneg 2) (Real.sqrt_nonneg (X ω))]
    have hexp : (1 + c * Real.sqrt l0) * (1 + c * Real.sqrt l1) =
        1 + c * (Real.sqrt l0 + Real.sqrt l1) + c ^ 2 * (Real.sqrt l0 * Real.sqrt l1) := by ring
    rw [hexp]
    have h1 := mul_le_mul_of_nonneg_left hadd_le hc_nn
    have h2 := mul_le_mul_of_nonneg_left hprod_le (sq_nonneg c)
    linarith
  have hF_meas : Measurable (fun ω ↦ emaFisherMatrix γ t (g ω)) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun k ↦ ?_
    have heq : (fun ω ↦ emaFisherMatrix γ t (g ω) i k) =
        fun ω ↦ ∑ s ∈ Finset.range t, ((1 - γ) ^ s * γ) * (g ω s i * g ω s k) := by
      ext ω; rw [emaFisherMatrix_def]; simp [Matrix.sum_apply, vecOuterProd_apply]
    rw [heq]
    exact Finset.measurable_sum (Finset.range t) fun s hs ↦
      measurable_const.mul ((hg_meas s (Finset.mem_range.mp hs) i).mul
        (hg_meas s (Finset.mem_range.mp hs) k))
  have hsqrt_meas : Measurable (fun ω ↦ CFC.sqrt (emaFisherMatrix γ t (g ω))) :=
    Matrix.measurable_cfc_sqrt.comp hF_meas
  have hmat_meas : Measurable
      (fun ω ↦ (1 : Matrix (Fin 2) (Fin 2) ℝ) + c • CFC.sqrt (emaFisherMatrix γ t (g ω))) := by
    refine measurable_pi_iff.mpr fun i ↦ measurable_pi_iff.mpr fun k ↦ ?_
    simp only [Matrix.add_apply, Matrix.smul_apply, smul_eq_mul]
    exact measurable_const.add (measurable_const.mul
      ((measurable_pi_apply k).comp ((measurable_pi_apply i).comp hsqrt_meas)))
  have hdet_meas :
      StronglyMeasurable (fun ω ↦ (1 + c • CFC.sqrt (emaFisherMatrix γ t (g ω))).det) :=
    (continuous_id.matrix_det.measurable.comp hmat_meas).stronglyMeasurable
  have hdom_int : Integrable
      (fun ω ↦ 1 + c * Real.sqrt 2 * Real.sqrt (X ω) + (c ^ 2 / 2) * X ω) P :=
    ((integrable_const 1).add (hsqrt_int.const_mul (c * Real.sqrt 2))).add
      (hX_int.const_mul (c ^ 2 / 2))
  have hint_det : Integrable (fun ω ↦ (1 + c • CFC.sqrt (emaFisherMatrix γ t (g ω))).det) P :=
    hdom_int.mono' hdet_meas.aestronglyMeasurable (Filter.Eventually.of_forall fun ω ↦ by
      have hdet_nn : 0 ≤ (1 + c • CFC.sqrt (emaFisherMatrix γ t (g ω))).det :=
        zero_le_one.trans (det_one_add_smul_cfcSqrt_ge_one
          (posSemidef_emaFisherMatrix hγ0 hγ1 t (g ω)) hc_nn)
      rw [Real.norm_of_nonneg hdet_nn]
      exact hdet_le ω)
  have hint_X_le : (∫ ω, X ω ∂P) ≤ G ^ 2 + σ ^ 2 := by
    rw [integral_range_sum_real t fun s hs ↦ (hint_sum_sq s hs).const_mul _]
    calc ∑ s ∈ Finset.range t, ∫ ω, ((1 - γ) ^ s * γ) * ((g ω s 0) ^ 2 + (g ω s 1) ^ 2) ∂P
        = ∑ s ∈ Finset.range t, ((1 - γ) ^ s * γ) *
            ∫ ω, ((g ω s 0) ^ 2 + (g ω s 1) ^ 2) ∂P :=
          Finset.sum_congr rfl fun s _ ↦ integral_const_mul _ _
      _ ≤ ∑ s ∈ Finset.range t, ((1 - γ) ^ s * γ) * (G ^ 2 + σ ^ 2) :=
          Finset.sum_le_sum fun s hs ↦ mul_le_mul_of_nonneg_left
            (by simpa [Fin.sum_univ_two] using hg s (Finset.mem_range.mp hs))
            (mul_nonneg (pow_nonneg (sub_nonneg.mpr hγ1) s) hγ0)
      _ = (∑ s ∈ Finset.range t, (1 - γ) ^ s * γ) * (G ^ 2 + σ ^ 2) := by rw [← Finset.sum_mul]
      _ ≤ 1 * (G ^ 2 + σ ^ 2) :=
          mul_le_mul_of_nonneg_right (emaGeomWeightSum_le_one hγ1 t) (by positivity)
      _ = G ^ 2 + σ ^ 2 := one_mul _
  have hm_le : (∫ ω, Real.sqrt (X ω) ∂P) ≤ Real.sqrt (G ^ 2 + σ ^ 2) :=
    Real.le_sqrt_of_sq_le ((integral_sqrt_sq_le_integral hX_nn hX_int).trans hint_X_le)
  have hint_det_le : (∫ ω, (1 + c • CFC.sqrt (emaFisherMatrix γ t (g ω))).det ∂P) ≤
      (1 + c * Real.sqrt (G ^ 2 + σ ^ 2)) ^ 2 := by
    calc (∫ ω, (1 + c • CFC.sqrt (emaFisherMatrix γ t (g ω))).det ∂P)
        ≤ ∫ ω, (1 + c * Real.sqrt 2 * Real.sqrt (X ω) + (c ^ 2 / 2) * X ω) ∂P :=
          integral_mono hint_det hdom_int hdet_le
      _ = 1 + c * Real.sqrt 2 * (∫ ω, Real.sqrt (X ω) ∂P) + (c ^ 2 / 2) * (∫ ω, X ω ∂P) := by
          have ha : (∫ ω, (1 + c * Real.sqrt 2 * Real.sqrt (X ω)) + (c ^ 2 / 2) * X ω ∂P) =
              (∫ ω, 1 + c * Real.sqrt 2 * Real.sqrt (X ω) ∂P) +
                (∫ ω, (c ^ 2 / 2) * X ω ∂P) :=
            integral_add ((integrable_const 1).add (hsqrt_int.const_mul _))
              (hX_int.const_mul _)
          have hb : (∫ ω, (1 : ℝ) + c * Real.sqrt 2 * Real.sqrt (X ω) ∂P) =
              (∫ _ω : Ω, (1 : ℝ) ∂P) + (∫ ω, c * Real.sqrt 2 * Real.sqrt (X ω) ∂P) :=
            integral_add (integrable_const 1) (hsqrt_int.const_mul _)
          rw [ha, hb, integral_const_mul, integral_const_mul, integral_const]
          simp
      _ ≤ 1 + c * Real.sqrt 2 * Real.sqrt (G ^ 2 + σ ^ 2) + (c ^ 2 / 2) * (G ^ 2 + σ ^ 2) := by
          have h1 := mul_le_mul_of_nonneg_left hm_le (mul_nonneg hc_nn (Real.sqrt_nonneg 2))
          have h2 := mul_le_mul_of_nonneg_left hint_X_le (div_nonneg (sq_nonneg c) zero_le_two)
          linarith
      _ ≤ 1 + 2 * c * Real.sqrt (G ^ 2 + σ ^ 2) + c ^ 2 * (G ^ 2 + σ ^ 2) := by
          have hsqrt2_le : Real.sqrt 2 ≤ 2 := Real.sqrt_le_iff.mpr ⟨by norm_num, by norm_num⟩
          have hterm1 : c * Real.sqrt 2 * Real.sqrt (G ^ 2 + σ ^ 2) ≤
              2 * c * Real.sqrt (G ^ 2 + σ ^ 2) := by
            have := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hsqrt2_le hc_nn)
              (Real.sqrt_nonneg (G ^ 2 + σ ^ 2))
            linarith
          have hterm2 : (c ^ 2 / 2) * (G ^ 2 + σ ^ 2) ≤ c ^ 2 * (G ^ 2 + σ ^ 2) :=
            mul_le_mul_of_nonneg_right (by linarith [sq_nonneg c]) (by positivity)
          linarith
      _ = (1 + c * Real.sqrt (G ^ 2 + σ ^ 2)) ^ 2 := by
          rw [add_sq, one_pow, mul_one, mul_pow, Real.sq_sqrt (by positivity)]; ring
  have hint_pos : 0 < ∫ ω, (1 + c • CFC.sqrt (emaFisherMatrix γ t (g ω))).det ∂P :=
    lt_of_lt_of_le zero_lt_one ((by simp : (1 : ℝ) = ∫ _ω : Ω, (1 : ℝ) ∂P).trans_le
      (integral_mono (integrable_const 1) hint_det fun ω ↦
        det_one_add_smul_cfcSqrt_ge_one (posSemidef_emaFisherMatrix hγ0 hγ1 t (g ω)) hc_nn))
  have hlog_le : Real.log (∫ ω, (1 + c • CFC.sqrt (emaFisherMatrix γ t (g ω))).det ∂P) ≤
      (2 : ℝ) * Real.log (1 + c * Real.sqrt (G ^ 2 + σ ^ 2)) := by
    have hlog_eq : Real.log ((1 + c * Real.sqrt (G ^ 2 + σ ^ 2)) ^ 2) =
        (2 : ℝ) * Real.log (1 + c * Real.sqrt (G ^ 2 + σ ^ 2)) := by
      rw [Real.log_pow]; norm_num
    rw [← hlog_eq]
    exact Real.log_le_log hint_pos hint_det_le
  have hden_pos : 0 < ξ * |Real.log ε| := mul_pos hξ (abs_pos.mpr (Real.log_neg hε0 hε1).ne)
  rw [twoScaleEffectiveDim_def, curvatureEffectiveDim_def, twoScaleEffectiveDim_UpperBound_def,
    abs_log_rpow_eq_mul_abs_log hε0 hξ]
  simp only [Nat.cast_ofNat]
  exact add_le_add_right (mul_le_mul_of_nonneg_left
    (div_le_div_of_nonneg_right hlog_le hden_pos.le) (sub_nonneg.mpr hζ1.le)) _

private lemma integral_bool_twoPoint {p : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (f : Bool → ℝ) :
    (∫ ω, f ω ∂(ENNReal.ofReal p • Measure.dirac true +
        ENNReal.ofReal (1 - p) • Measure.dirac false)) = p * f true + (1 - p) * f false := by
  have h1 : Integrable f (ENNReal.ofReal p • Measure.dirac true) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  have h2 : Integrable f (ENNReal.ofReal (1 - p) • Measure.dirac false) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [integral_add_measure h1 h2, integral_smul_measure, integral_smul_measure, integral_dirac,
    integral_dirac, ENNReal.toReal_ofReal hp0, ENNReal.toReal_ofReal (sub_nonneg.mpr hp1),
    smul_eq_mul, smul_eq_mul]

/-- Three-dimensional counterexample showing that the gradient second-moment bound alone
$\mathbb{E}[\|g_s\|^2] \le G^2 + \sigma^2$ does not imply any finite upper bound on the
expectation-based 2SED in dimension $d_j = 3$: for any threshold $B \in \mathbb{R}$, there exist
a probability measure $P$ on `Bool` and 3D random gradients $g$ with
$\forall s, \mathbb{E}[\|g_s\|^2] \le 1^2 + 1^2$ yet $B < d_{1/2}(1/2)$. -/
theorem exists_dim3_emaFisherMatrix_exceeding_twoScaleEffectiveDim_bound (B : ℝ) :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (g : Bool → ℕ → Fin 3 → ℝ),
      (∀ s, (∫ ω, ∑ i : Fin 3, (g ω s i) ^ 2 ∂P) ≤ (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) ∧
      B < twoScaleEffectiveDim P
        (fun ω ↦ emaFisherMatrix (1 / 2) 3 (g ω)) (1 / 2) (1 / 2) 1 := by
  set M : ℝ := max B 0 + 1
  have hB_lt_M : B < M := lt_of_le_of_lt (le_max_left B 0) (lt_add_one _)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set τ : ℝ := 4 * Real.log 2 * M
  have hτ_pos : 0 < τ := by positivity
  set p : ℝ := Real.exp (-τ)
  have hp_pos : 0 < p := Real.exp_pos (-τ)
  have hp_lt_one : p < 1 := by rw [← Real.exp_zero]; exact Real.exp_lt_exp.mpr (by linarith)
  set P : Measure Bool :=
    ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
      mul_one]
    rw [← ENNReal.ofReal_add hp_pos.le (sub_nonneg.mpr hp_lt_one.le)]; norm_num⟩
  set g : Bool → ℕ → Fin 3 → ℝ := fun b s i ↦
    if b then (if i.val = s then 1 / Real.sqrt p else 0) else 0
  refine ⟨P, hP_prob, g, ?_, ?_⟩
  · intro s
    rw [integral_bool_twoPoint hp_pos.le hp_lt_one.le]
    have hfalse : (∑ i : Fin 3, (g false s i) ^ 2) = 0 := by simp [g]
    have htrue : (∑ i : Fin 3, (g true s i) ^ 2) ≤ 1 / p := by
      simp only [g, ↓reduceIte, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
      by_cases h0 : (0 : ℕ) = s
      · subst h0; simp [Real.sq_sqrt hp_pos.le]
      · by_cases h1 : (1 : ℕ) = s
        · subst h1; simp [Real.sq_sqrt hp_pos.le]
        · by_cases h2 : (2 : ℕ) = s
          · subst h2; simp [Real.sq_sqrt hp_pos.le]
          · simp [h0, h1, h2, hp_pos.le]
    rw [hfalse, mul_zero, add_zero]
    have hmul := mul_le_mul_of_nonneg_left htrue hp_pos.le
    rw [mul_one_div_cancel hp_pos.ne'] at hmul; linarith
  · let D : Bool → ℝ := fun ω ↦
      (1 + ((1 / 2 : ℝ) ^ (-(1 : ℝ))) • CFC.sqrt (emaFisherMatrix (1 / 2) 3 (g ω))).det
    set dvec : Fin 3 → ℝ := fun i ↦ ((1 / 2 : ℝ) ^ i.val * (1 / 2)) / p
    have hdvec_nn : ∀ i : Fin 3, 0 ≤ dvec i := fun i ↦ by dsimp [dvec]; positivity
    have hmul_inv : (Real.sqrt p)⁻¹ * (Real.sqrt p)⁻¹ = p⁻¹ := by
      rw [← mul_inv, Real.mul_self_sqrt hp_pos.le]
    have hF_true : emaFisherMatrix (1 / 2) 3 (g true) = Matrix.diagonal dvec := by
      ext i k; rw [emaFisherMatrix_def]
      simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecOuterProd_apply,
        Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Matrix.diagonal_apply,
        show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
      fin_cases i <;> fin_cases k <;> simp [g, dvec, hmul_inv, div_eq_mul_inv, mul_assoc]
    have hsqrt_true : CFC.sqrt (emaFisherMatrix (1 / 2) 3 (g true)) =
        Matrix.diagonal (fun i ↦ Real.sqrt (dvec i)) := by
      rw [hF_true, CFC.sqrt_eq_iff _ _
        (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_diagonal_iff.mpr hdvec_nn))
        (Matrix.nonneg_iff_posSemidef.mpr
          (Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ Real.sqrt_nonneg _)),
        Matrix.diagonal_mul_diagonal]
      congr 1; ext i; exact Real.mul_self_sqrt (hdvec_nn i)
    have hdet_true : 1 / (p * Real.sqrt p) ≤ D true := by
      dsimp only [D]
      rw [hsqrt_true, show ((1 / 2 : ℝ) ^ (-(1 : ℝ))) = 2 by
            rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num,
        show (1 : Matrix (Fin 3) (Fin 3) ℝ) + (2 : ℝ) • Matrix.diagonal (fun i ↦ Real.sqrt (dvec i))
            = Matrix.diagonal (fun i ↦ 1 + 2 * Real.sqrt (dvec i)) by
              ext i k; by_cases hik : i = k <;> simp [hik],
        Matrix.det_diagonal, Fin.prod_univ_three]
      set a : Fin 3 → ℝ := fun i ↦ 2 * Real.sqrt (dvec i)
      have ha : ∀ i, 0 ≤ a i := fun _ ↦ by positivity
      refine le_trans ?_ (mul_le_mul (mul_le_mul (by linarith) (by linarith) (ha 1)
        (by linarith [ha 0])) (by linarith) (ha 2) (by nlinarith [ha 0, ha 1]) :
        a 0 * a 1 * a 2 ≤ (1 + a 0) * (1 + a 1) * (1 + a 2))
      have hd012 : dvec 0 * dvec 1 * dvec 2 = (1 / (8 * p * Real.sqrt p)) ^ 2 := by
        dsimp [dvec]; field_simp [hp_pos.ne']; rw [Real.sq_sqrt hp_pos.le]; ring
      have hprod_eq : a 0 * a 1 * a 2 = 1 / (p * Real.sqrt p) := by
        rw [show a 0 * a 1 * a 2 =
              8 * (Real.sqrt (dvec 0) * Real.sqrt (dvec 1) * Real.sqrt (dvec 2)) by
            dsimp [a]; ring,
          ← Real.sqrt_mul (hdvec_nn 0), ← Real.sqrt_mul (mul_nonneg (hdvec_nn 0) (hdvec_nn 1)),
          hd012, Real.sqrt_sq (by positivity)]
        field_simp [hp_pos.ne']
      exact hprod_eq.ge
    have hE_ge : Real.exp (τ / 2) ≤ ∫ ω, D ω ∂P := by
      rw [integral_bool_twoPoint hp_pos.le hp_lt_one.le]
      have hsqrt_p : Real.sqrt p = Real.exp (-(τ / 2)) := by
        rw [← show Real.exp (-(τ / 2)) ^ 2 = p by rw [sq, ← Real.exp_add]; congr 1; ring,
          Real.sqrt_sq (Real.exp_pos _).le]
      have h1 : Real.exp (τ / 2) = p * (1 / (p * Real.sqrt p)) := by
        rw [hsqrt_p, Real.exp_neg]; field_simp [hp_pos.ne']
      have h2 := mul_le_mul_of_nonneg_left hdet_true hp_pos.le
      have h3 : 0 ≤ (1 - p) * D false := mul_nonneg (sub_nonneg.mpr hp_lt_one.le)
        (le_trans zero_le_one (det_one_add_smul_cfcSqrt_ge_one
          (posSemidef_emaFisherMatrix (by norm_num) (by norm_num) 3 (g false))
          (Real.rpow_nonneg (by norm_num) _)))
      linarith
    have hlog_ge : 2 * Real.log 2 * M ≤ Real.log (∫ ω, D ω ∂P) := by
      have hle := Real.log_le_log (Real.exp_pos (τ / 2)) hE_ge
      rw [Real.log_exp] at hle; have : τ / 2 = 2 * Real.log 2 * M := by dsimp [τ]; ring
      linarith
    have hden : |Real.log ((1 / 2 : ℝ) ^ (1 : ℝ))| = Real.log 2 := by
      rw [Real.rpow_one, one_div, Real.log_inv, abs_neg, abs_of_pos hlog2_pos]
    rw [twoScaleEffectiveDim_def, curvatureEffectiveDim_def, hden]
    have hdiv_ge : 2 * M ≤ Real.log (∫ ω, D ω ∂P) / Real.log 2 :=
      (le_div_iff₀ hlog2_pos).mpr (by linarith)
    change B < (1 / 2 : ℝ) * (3 : ℕ) + (1 - 1 / 2) * (Real.log (∫ ω, D ω ∂P) / Real.log 2)
    norm_num; linarith

/-- Corollary instantiating the 3D second-moment counterexample directly against
`twoScaleEffectiveDim_UpperBound 3 (1/2) (1/2) 1 1 1`. -/
theorem exists_dim3_emaFisherMatrix_exceeding_paper_bound :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (g : Bool → ℕ → Fin 3 → ℝ),
      (∀ s, (∫ ω, ∑ i : Fin 3, (g ω s i) ^ 2 ∂P) ≤ (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) ∧
      twoScaleEffectiveDim_UpperBound 3 (1 / 2) (1 / 2) 1 1 1 <
        twoScaleEffectiveDim P (fun ω ↦ emaFisherMatrix (1 / 2) 3 (g ω)) (1 / 2) (1 / 2) 1 :=
  exists_dim3_emaFisherMatrix_exceeding_twoScaleEffectiveDim_bound _

/-- Strengthened three-dimensional counterexample with unbiased (zero-mean) stochastic gradients:
for any threshold $B \in \mathbb{R}$, there exist a probability measure $P$ on `Bool` and 3D random
gradients $g$ with $\forall s, i, \mathbb{E}[g_{s, i}] = 0$ and
$\forall s, \mathbb{E}[\|g_s\|^2] \le 1^2 \le 1^2 + 1^2$ yet $B < d_{1/2}(1/2)$. -/
theorem exists_unbiased_dim3_emaFisherMatrix_exceeding_twoScaleEffectiveDim_bound (B : ℝ) :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (g : Bool → ℕ → Fin 3 → ℝ),
      (∀ s i, (∫ ω, g ω s i ∂P) = 0) ∧
      (∀ s, (∫ ω, ∑ i : Fin 3, (g ω s i) ^ 2 ∂P) ≤ (1 : ℝ) ^ 2) ∧
      (∀ s, (∫ ω, ∑ i : Fin 3, (g ω s i) ^ 2 ∂P) ≤ (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) ∧
      B < twoScaleEffectiveDim P
        (fun ω ↦ emaFisherMatrix (1 / 2) 3 (g ω)) (1 / 2) (1 / 2) 1 := by
  set M : ℝ := max B 0 + 1
  have hB_lt_M : B < M := lt_of_le_of_lt (le_max_left B 0) (lt_add_one _)
  have hM_ge_one : 1 ≤ M := by linarith [le_max_right B 0]
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos (by norm_num)
  set τ : ℝ := 4 * Real.log 2 * (M + 2)
  have hτ_gt_log2 : Real.log 2 < τ := by dsimp [τ]; nlinarith
  set p : ℝ := Real.exp (-τ)
  have hp_pos : 0 < p := Real.exp_pos (-τ)
  have hp_lt_half : p < 1 / 2 := by
    have hexp : Real.exp (-Real.log 2) = 1 / 2 := by
      rw [Real.exp_neg, Real.exp_log (by norm_num : (0 : ℝ) < 2), one_div]
    rw [← hexp]
    exact Real.exp_lt_exp.mpr (by linarith)
  have hp_lt_one : p < 1 := by linarith
  have h1p_gt_half : 1 / 2 < 1 - p := by linarith
  have h1p_pos : 0 < 1 - p := by linarith
  set P : Measure Bool :=
    ENNReal.ofReal p • Measure.dirac true + ENNReal.ofReal (1 - p) • Measure.dirac false
  have hP_prob : IsProbabilityMeasure P := ⟨by
    simp only [P, add_apply, smul_apply, smul_eq_mul, Measure.dirac_apply_of_mem (Set.mem_univ _),
      mul_one]
    rw [← ENNReal.ofReal_add hp_pos.le (sub_nonneg.mpr hp_lt_one.le)]; norm_num⟩
  set g : Bool → ℕ → Fin 3 → ℝ := fun b s i ↦
    if b then (if i.val = s then Real.sqrt ((1 - p) / p) else 0)
    else (if i.val = s then -Real.sqrt (p / (1 - p)) else 0)
  have hmean : ∀ s i, (∫ ω, g ω s i ∂P) = 0 := by
    intro s i
    rw [integral_bool_twoPoint hp_pos.le hp_lt_one.le]
    by_cases his : i.val = s
    · simp only [g, his, ↓reduceIte, Bool.false_eq_true]
      rw [Real.sqrt_div h1p_pos.le, Real.sqrt_div hp_pos.le]
      have hsp : Real.sqrt p ≠ 0 := (Real.sqrt_pos.mpr hp_pos).ne'
      have hs1p : Real.sqrt (1 - p) ≠ 0 := (Real.sqrt_pos.mpr h1p_pos).ne'
      field_simp [hsp, hs1p]
      nlinarith [Real.sq_sqrt hp_pos.le, Real.sq_sqrt h1p_pos.le]
    · simp [g, his]
  have hsq_le_one : ∀ s, (∫ ω, ∑ i : Fin 3, (g ω s i) ^ 2 ∂P) ≤ (1 : ℝ) ^ 2 := by
    intro s
    rw [integral_bool_twoPoint hp_pos.le hp_lt_one.le]
    have htrue : (∑ i : Fin 3, (g true s i) ^ 2) ≤ (1 - p) / p := by
      simp only [g, ↓reduceIte, Fin.sum_univ_three, Fin.val_zero, Fin.val_one, Fin.val_two]
      by_cases h0 : (0 : ℕ) = s
      · subst h0; simp [Real.sq_sqrt (div_nonneg h1p_pos.le hp_pos.le)]
      · by_cases h1 : (1 : ℕ) = s
        · subst h1; simp [Real.sq_sqrt (div_nonneg h1p_pos.le hp_pos.le)]
        · by_cases h2 : (2 : ℕ) = s
          · subst h2; simp [Real.sq_sqrt (div_nonneg h1p_pos.le hp_pos.le)]
          · simp [h0, h1, h2, div_nonneg h1p_pos.le hp_pos.le]
    have hfalse : (∑ i : Fin 3, (g false s i) ^ 2) ≤ p / (1 - p) := by
      simp only [g, Bool.false_eq_true, ↓reduceIte, Fin.sum_univ_three, Fin.val_zero, Fin.val_one,
        Fin.val_two]
      by_cases h0 : (0 : ℕ) = s
      · subst h0; simp [Real.sq_sqrt (div_nonneg hp_pos.le h1p_pos.le)]
      · by_cases h1 : (1 : ℕ) = s
        · subst h1; simp [Real.sq_sqrt (div_nonneg hp_pos.le h1p_pos.le)]
        · by_cases h2 : (2 : ℕ) = s
          · subst h2; simp [Real.sq_sqrt (div_nonneg hp_pos.le h1p_pos.le)]
          · simp [h0, h1, h2, div_nonneg hp_pos.le h1p_pos.le]
    have hm1 := mul_le_mul_of_nonneg_left htrue hp_pos.le
    have hm2 := mul_le_mul_of_nonneg_left hfalse h1p_pos.le
    rw [mul_div_cancel₀ _ hp_pos.ne'] at hm1
    rw [mul_div_cancel₀ _ h1p_pos.ne'] at hm2
    linarith
  refine ⟨P, hP_prob, g, hmean, hsq_le_one, fun s ↦ by linarith [hsq_le_one s], ?_⟩
  let D : Bool → ℝ := fun ω ↦
    (1 + ((1 / 2 : ℝ) ^ (-(1 : ℝ))) • CFC.sqrt (emaFisherMatrix (1 / 2) 3 (g ω))).det
  set dvec : Fin 3 → ℝ := fun i ↦ ((1 / 2 : ℝ) ^ i.val * (1 / 2)) * ((1 - p) / p)
  have hdvec_nn : ∀ i : Fin 3, 0 ≤ dvec i := fun i ↦ by dsimp [dvec]; positivity
  have hmul_true : Real.sqrt ((1 - p) / p) * Real.sqrt ((1 - p) / p) = (1 - p) / p :=
    Real.mul_self_sqrt (div_nonneg h1p_pos.le hp_pos.le)
  have hF_true : emaFisherMatrix (1 / 2) 3 (g true) = Matrix.diagonal dvec := by
    ext i k; rw [emaFisherMatrix_def]
    simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, vecOuterProd_apply,
      Finset.sum_range_succ, Finset.sum_range_zero, zero_add, Matrix.diagonal_apply,
      show (1 : ℝ) - 1 / 2 = 1 / 2 by norm_num]
    fin_cases i <;> fin_cases k <;> simp [g, dvec, hmul_true, mul_assoc]
  have hsqrt_true : CFC.sqrt (emaFisherMatrix (1 / 2) 3 (g true)) =
      Matrix.diagonal (fun i ↦ Real.sqrt (dvec i)) := by
    rw [hF_true, CFC.sqrt_eq_iff _ _
      (Matrix.nonneg_iff_posSemidef.mpr (Matrix.posSemidef_diagonal_iff.mpr hdvec_nn))
      (Matrix.nonneg_iff_posSemidef.mpr
        (Matrix.posSemidef_diagonal_iff.mpr fun _ ↦ Real.sqrt_nonneg _)),
      Matrix.diagonal_mul_diagonal]
    congr 1; ext i; exact Real.mul_self_sqrt (hdvec_nn i)
  have hdet_true : 1 / (4 * p * Real.sqrt p) ≤ D true := by
    dsimp only [D]
    rw [hsqrt_true, show ((1 / 2 : ℝ) ^ (-(1 : ℝ))) = 2 by
          rw [Real.rpow_neg (by norm_num), Real.rpow_one]; norm_num,
      show (1 : Matrix (Fin 3) (Fin 3) ℝ) + (2 : ℝ) • Matrix.diagonal (fun i ↦ Real.sqrt (dvec i))
          = Matrix.diagonal (fun i ↦ 1 + 2 * Real.sqrt (dvec i)) by
            ext i k; by_cases hik : i = k <;> simp [hik],
      Matrix.det_diagonal, Fin.prod_univ_three]
    set a : Fin 3 → ℝ := fun i ↦ 2 * Real.sqrt (dvec i)
    have ha : ∀ i, 0 ≤ a i := fun _ ↦ by positivity
    refine le_trans ?_ (mul_le_mul (mul_le_mul (by linarith) (by linarith) (ha 1)
      (by linarith [ha 0])) (by linarith) (ha 2) (by nlinarith [ha 0, ha 1]) :
      a 0 * a 1 * a 2 ≤ (1 + a 0) * (1 + a 1) * (1 + a 2))
    have hd012 : dvec 0 * dvec 1 * dvec 2 =
        ((1 - p) * Real.sqrt (1 - p) / (8 * p * Real.sqrt p)) ^ 2 := by
      dsimp [dvec]
      field_simp [hp_pos.ne']
      rw [Real.sq_sqrt hp_pos.le, Real.sq_sqrt h1p_pos.le]
      ring
    have hprod_eq : a 0 * a 1 * a 2 = (1 - p) * Real.sqrt (1 - p) / (p * Real.sqrt p) := by
      rw [show a 0 * a 1 * a 2 =
            8 * (Real.sqrt (dvec 0) * Real.sqrt (dvec 1) * Real.sqrt (dvec 2)) by
          dsimp [a]; ring,
        ← Real.sqrt_mul (hdvec_nn 0), ← Real.sqrt_mul (mul_nonneg (hdvec_nn 0) (hdvec_nn 1)),
        hd012, Real.sqrt_sq (by positivity)]
      field_simp [hp_pos.ne']
    rw [hprod_eq]
    have hnum : 1 / 4 ≤ (1 - p) * Real.sqrt (1 - p) := by
      have hsq : (1 / 4 : ℝ) ^ 2 ≤ ((1 - p) * Real.sqrt (1 - p)) ^ 2 := by
        rw [mul_pow, Real.sq_sqrt h1p_pos.le]
        nlinarith [h1p_gt_half]
      nlinarith [mul_nonneg h1p_pos.le (Real.sqrt_nonneg (1 - p))]
    have hden_pos : 0 < p * Real.sqrt p := mul_pos hp_pos (Real.sqrt_pos.mpr hp_pos)
    calc 1 / (4 * p * Real.sqrt p)
        = (1 / 4) / (p * Real.sqrt p) := by ring
      _ ≤ (1 - p) * Real.sqrt (1 - p) / (p * Real.sqrt p) :=
          div_le_div_of_nonneg_right hnum hden_pos.le
  have hE_ge : Real.exp (2 * Real.log 2 * M) ≤ ∫ ω, D ω ∂P := by
    rw [integral_bool_twoPoint hp_pos.le hp_lt_one.le]
    have hsqrt_p : Real.sqrt p = Real.exp (-(τ / 2)) := by
      rw [← show Real.exp (-(τ / 2)) ^ 2 = p by rw [sq, ← Real.exp_add]; congr 1; ring,
        Real.sqrt_sq (Real.exp_pos _).le]
    have h4 : (4 : ℝ) = Real.exp (2 * Real.log 2) := by
      rw [show (2 : ℝ) * Real.log 2 = Real.log 2 + Real.log 2 by ring, Real.exp_add,
        Real.exp_log (by norm_num : (0 : ℝ) < 2)]
      norm_num
    have h1 : Real.exp (τ / 2 - 2 * Real.log 2) = p * (1 / (4 * p * Real.sqrt p)) := by
      rw [Real.exp_sub, ← h4, hsqrt_p, Real.exp_neg]
      field_simp [hp_pos.ne']
    have h0 : Real.exp (2 * Real.log 2 * M) ≤ Real.exp (τ / 2 - 2 * Real.log 2) :=
      Real.exp_le_exp.mpr (by dsimp [τ]; linarith)
    have h2 := mul_le_mul_of_nonneg_left hdet_true hp_pos.le
    have h3 : 0 ≤ (1 - p) * D false := mul_nonneg (sub_nonneg.mpr hp_lt_one.le)
      (le_trans zero_le_one (det_one_add_smul_cfcSqrt_ge_one
        (posSemidef_emaFisherMatrix (by norm_num) (by norm_num) 3 (g false))
        (Real.rpow_nonneg (by norm_num) _)))
    linarith
  have hlog_ge : 2 * Real.log 2 * M ≤ Real.log (∫ ω, D ω ∂P) := by
    have hle := Real.log_le_log (Real.exp_pos (2 * Real.log 2 * M)) hE_ge
    rwa [Real.log_exp] at hle
  have hden : |Real.log ((1 / 2 : ℝ) ^ (1 : ℝ))| = Real.log 2 := by
    rw [Real.rpow_one, one_div, Real.log_inv, abs_neg, abs_of_pos hlog2_pos]
  rw [twoScaleEffectiveDim_def, curvatureEffectiveDim_def, hden]
  have hdiv_ge : 2 * M ≤ Real.log (∫ ω, D ω ∂P) / Real.log 2 :=
    (le_div_iff₀ hlog2_pos).mpr (by linarith)
  change B < (1 / 2 : ℝ) * (3 : ℕ) + (1 - 1 / 2) * (Real.log (∫ ω, D ω ∂P) / Real.log 2)
  norm_num; linarith

/-- Corollary instantiating the unbiased 3D second-moment counterexample directly against
`twoScaleEffectiveDim_UpperBound 3 (1/2) (1/2) 1 1 1`. -/
theorem exists_unbiased_dim3_emaFisherMatrix_exceeding_paper_bound :
    ∃ (P : Measure Bool) (_ : IsProbabilityMeasure P) (g : Bool → ℕ → Fin 3 → ℝ),
      (∀ s i, (∫ ω, g ω s i ∂P) = 0) ∧
      (∀ s, (∫ ω, ∑ i : Fin 3, (g ω s i) ^ 2 ∂P) ≤ (1 : ℝ) ^ 2) ∧
      (∀ s, (∫ ω, ∑ i : Fin 3, (g ω s i) ^ 2 ∂P) ≤ (1 : ℝ) ^ 2 + (1 : ℝ) ^ 2) ∧
      twoScaleEffectiveDim_UpperBound 3 (1 / 2) (1 / 2) 1 1 1 <
        twoScaleEffectiveDim P (fun ω ↦ emaFisherMatrix (1 / 2) 3 (g ω)) (1 / 2) (1 / 2) 1 :=
  exists_unbiased_dim3_emaFisherMatrix_exceeding_twoScaleEffectiveDim_bound _

end SecondMomentAnalysis

end Papers.arxiv_2505_02985

end
