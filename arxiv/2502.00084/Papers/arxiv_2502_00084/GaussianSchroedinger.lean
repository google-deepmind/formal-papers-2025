module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pablo López-Rivera, "A uniform rate of
   convergence for the entropic potentials in the quadratic Euclidean setting",
   arXiv:2502.00084, https://arxiv.org/abs/2502.00084. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Analysis.Matrix.PosDef
public import Mathlib.Analysis.SpecialFunctions.ContinuousFunctionalCalculus.Rpow.ConjSqrt
public import Mathlib.Probability.Distributions.Gaussian.Multivariate
public import Papers.arxiv_2502_00084.GaussianCase
public import Papers.arxiv_2502_00084.Preliminaries

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.WithDensity
import Mathlib.Probability.Distributions.Gaussian.Fernique
import Papers.arxiv_2502_00084.UniformConvergence
import TauCeti.Analysis.Matrix.EuclideanLin
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.MeasureTheory.OptimalTransport.Coupling
import TauCeti.Probability.Distributions.Gaussian.Density

/-!
# Gaussian Schrödinger System Certification and Joint Non-Vacuity of (A1)–(A3)

This module complements `Papers.arxiv_2502_00084.GaussianCase` by:
1. Constructing the conjugate quadratic dual potential `gaussianEntropicDualPotential A B ε`
   corresponding to `gaussianEntropicPotential A B ε` for arbitrary non-degenerate covariance
   matrices $A, B \succ 0$ on `EuclideanSpace ℝ (Fin d)` and any $\varepsilon > 0$, and certifying
   both `IsEntropicPotentialPair ε μ ν φ ψ` and `IsSchroedingerPotentialSystem ε μ ν φ ψ`
   under standard Lean axioms.
2. Proving `gaussian_satisfies_assumptions_A1_A2_A3` (and a concrete non-isotropic `d = 2`
   witness `gaussian_nonisotropic_dim2_joint_A1_A2_A3`) showing that Assumptions (A1), (A2), and
   (A3), Kantorovich optimality of `∇ φ₀`, `IsEntropicPotentialPair`, and
   `IsSchroedingerPotentialSystem` hold jointly under standard Lean axioms.
3. Instantiating `main_theorem_gradients` and `main_theorem_potentials` on non-degenerate
   Gaussian measures (`gaussian_instantiates_main_theorems`).

## Main declarations

* `Papers.arxiv_2502_00084.gaussianEntropicDualMatrix`,
  `Papers.arxiv_2502_00084.gaussianEntropicDualConst`,
  `Papers.arxiv_2502_00084.gaussianEntropicDualPotential`: conjugate Schrödinger matrix,
  normalizing constant, and quadratic potential paired with `gaussianEntropicPotential A B ε`.
* `Papers.arxiv_2502_00084.gaussianEntropicPotential_isEntropicPotentialPair_and_schroedinger`:
  full standard-Lean-axioms certification of `IsEntropicPotentialPair` and
  `IsSchroedingerPotentialSystem` for arbitrary `A, B ≻ 0` and `ε > 0`.
* `Papers.arxiv_2502_00084.gaussian_satisfies_assumptions_A1_A2_A3`: joint verification of
  Assumptions (A1), (A2), and (A3) for centered non-degenerate Gaussians $\mathcal{N}(0, A)$ and
  $\mathcal{N}(0, B)$ under standard Lean axioms.
* `Papers.arxiv_2502_00084.gaussian_nonisotropic_dim2_joint_A1_A2_A3`: non-isotropic
  two-dimensional joint non-vacuity witness under standard Lean axioms.
* `Papers.arxiv_2502_00084.gaussian_instantiates_main_theorems`: direct instantiation of
  `main_theorem_gradients` and `main_theorem_potentials` on centered non-degenerate Gaussians.

## Source correspondence

* `main.tex`:
  * Section 2 (Eqs. (7)–(9)) & Section 4:
    `gaussianEntropicDualMatrix`, `gaussianEntropicDualPotential`,
    `gaussianEntropicPotential_isEntropicPotentialPair_and_schroedinger`.
  * Section 2 (Assumptions (A1)–(A3), Remarks 2.1–2.3) & Theorems 1.2–1.3 non-vacuity:
    `gaussian_satisfies_assumptions_A1_A2_A3`, `gaussian_nonisotropic_dim2_joint_A1_A2_A3`,
    `gaussian_instantiates_main_theorems`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Ring Set TauCeti
open scoped ContDiff ENNReal Gradient InnerProductSpace Matrix MatrixOrder
open scoped Matrix.Norms.L2Operator RealInnerProductSpace

namespace Papers.arxiv_2502_00084

/-! ### 1. Conjugate Gaussian Entropic Matrix, Potential, and Algebraic Identities -/

/-- The conjugate precision-shift matrix
$U_\varepsilon = A^{1/2}\bigl((A^{1/2} B A^{1/2} + \tfrac{\varepsilon^2}{4} I_d)^{1/2}
+ \tfrac{\varepsilon}{2} I_d\bigr)^{-1} A^{1/2}$ pairing with `gaussianEntropicMatrix A B ε`
in the Gaussian Schrödinger system. -/
@[expose] def gaussianEntropicDualMatrix {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  CFC.sqrt A *
    (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A + (ε ^ 2 / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)) +
      (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *
    CFC.sqrt A

/-- Unfolding lemma for `gaussianEntropicDualMatrix`. -/
theorem gaussianEntropicDualMatrix_def {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    gaussianEntropicDualMatrix A B ε =
      CFC.sqrt A *
        (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A + (ε ^ 2 / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)) +
          (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ))⁻¹ *
        CFC.sqrt A :=
  rfl

/-- The normalizing constant $c_0 = -\frac{\varepsilon}{2}\log\det\bigl(\varepsilon^{-1}
((A^{1/2} B A^{1/2} + \tfrac{\varepsilon^2}{4} I_d)^{1/2} + \tfrac{\varepsilon}{2} I_d)\bigr)$
for the conjugate Gaussian Schrödinger potential `gaussianEntropicDualPotential`. -/
@[expose] def gaussianEntropicDualConst {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) : ℝ :=
  -(ε / 2) * Real.log
    ((ε⁻¹ • (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A +
        (ε ^ 2 / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)) +
      (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).det)

/-- Unfolding lemma for `gaussianEntropicDualConst`. -/
theorem gaussianEntropicDualConst_def {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    gaussianEntropicDualConst A B ε =
      -(ε / 2) * Real.log
        ((ε⁻¹ • (CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A +
            (ε ^ 2 / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)) +
          (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ))).det) :=
  rfl

/-- The conjugate Gaussian entropic Schrödinger potential
$\psi_\varepsilon(y) = \frac{1}{2}\langle y, U_\varepsilon y \rangle + c_0$ paired with
$\varphi_\varepsilon = \mathrm{gaussianEntropicPotential}(A, B, \varepsilon)$ between
$\mathcal{N}(0, A)$ and $\mathcal{N}(0, B)$. -/
@[expose] def gaussianEntropicDualPotential {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ⟪y, (gaussianEntropicDualMatrix A B ε).toEuclideanLin y⟫_ℝ +
    gaussianEntropicDualConst A B ε

/-- Unfolding lemma for `gaussianEntropicDualPotential`. -/
theorem gaussianEntropicDualPotential_def {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    gaussianEntropicDualPotential A B ε = fun y : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * ⟪y, (gaussianEntropicDualMatrix A B ε).toEuclideanLin y⟫_ℝ +
        gaussianEntropicDualConst A B ε :=
  rfl

/-- Pointwise evaluation of `gaussianEntropicDualPotential`. -/
@[simp]
theorem gaussianEntropicDualPotential_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ)
    (y : EuclideanSpace ℝ (Fin d)) :
    gaussianEntropicDualPotential A B ε y =
      (1 / 2 : ℝ) * ⟪y, (gaussianEntropicDualMatrix A B ε).toEuclideanLin y⟫_ℝ +
        gaussianEntropicDualConst A B ε :=
  rfl

private lemma isHermitian_cfcSqrt' {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    (CFC.sqrt M).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian

private lemma posSemidef_cfcSqrt' {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    (CFC.sqrt M).PosSemidef :=
  Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)

private lemma toEuclideanLin_mul_apply {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (M * N).toEuclideanLin x = M.toEuclideanLin (N.toEuclideanLin x) := by
  change Matrix.toLpLin 2 2 (M * N) x = Matrix.toLpLin 2 2 M (Matrix.toLpLin 2 2 N x)
  rw [Matrix.toLpLin_mul_same, LinearMap.comp_apply]

private lemma toEuclideanLin_add_apply {d : ℕ} (M N : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (M + N).toEuclideanLin x = M.toEuclideanLin x + N.toEuclideanLin x := by
  ext i
  simp [Matrix.toLpLin_apply]

private lemma toEuclideanLin_smul_apply {d : ℕ} (c : ℝ) (M : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    (c • M).toEuclideanLin x = c • M.toEuclideanLin x := by
  ext i
  simp [Matrix.toLpLin_apply]

private lemma toEuclideanLin_one_apply {d : ℕ} (x : EuclideanSpace ℝ (Fin d)) :
    (1 : Matrix (Fin d) (Fin d) ℝ).toEuclideanLin x = x := by
  change Matrix.toLpLin 2 2 (1 : Matrix (Fin d) (Fin d) ℝ) x = x
  rw [Matrix.toLpLin_one, LinearMap.id_apply]

private lemma posDef_cfcSqrt_add_smul {d : ℕ} (S : Matrix (Fin d) (Fin d) ℝ)
    {c : ℝ} (hc : 0 < c) :
    (CFC.sqrt S + c • (1 : Matrix (Fin d) (Fin d) ℝ)).PosDef := by
  rw [add_comm]
  exact (Matrix.PosDef.one.smul hc).add_posSemidef (posSemidef_cfcSqrt' S)

/-- The conjugate Gaussian entropic matrix `gaussianEntropicDualMatrix A B ε` is symmetric
(Hermitian) when `ε > 0`. -/
theorem isHermitian_gaussianEntropicDualMatrix {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    {ε : ℝ} (hε : 0 < ε) :
    (gaussianEntropicDualMatrix A B ε).IsHermitian := by
  let S : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt A * B * CFC.sqrt A
  let D : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt (S + (ε ^ 2 / 4) • 1)
  let P_plus : Matrix (Fin d) (Fin d) ℝ := D + (ε / 2) • 1
  have hP_plus_pd : P_plus.PosDef := posDef_cfcSqrt_add_smul _ (half_pos hε)
  have hP_inv_herm : P_plus⁻¹.IsHermitian := hP_plus_pd.inv.isHermitian
  have hR_herm : (CFC.sqrt A).IsHermitian := isHermitian_cfcSqrt' A
  simpa only [gaussianEntropicDualMatrix_def, hR_herm.eq] using
    Matrix.isHermitian_conjTranspose_mul_mul (CFC.sqrt A) hP_inv_herm

private lemma contDiff_quadratic {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * ⟪x, M.toEuclideanLin x⟫_ℝ) := by
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M
  have heq : (fun x : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ⟪x, M.toEuclideanLin x⟫_ℝ) =
      fun x ↦ (1 / 2 : ℝ) * ⟪x, T x⟫_ℝ := by
    ext x; simp [T]
  rw [heq]
  exact contDiff_const.mul (contDiff_id.inner ℝ T.contDiff)

private lemma contDiff_quadratic_add_const {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    ContDiff ℝ ∞ (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * ⟪x, M.toEuclideanLin x⟫_ℝ + c) :=
  (contDiff_quadratic M).add contDiff_const

private lemma integrable_quadratic_add_const_gaussian {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (M : Matrix (Fin d) (Fin d) ℝ) (c : ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * ⟪x, M.toEuclideanLin x⟫_ℝ + c)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S) := by
  let μ := multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S
  have hmem2 : MemLp (id : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d)) 2 μ :=
    ProbabilityTheory.IsGaussian.memLp_two_id
  have hsq : Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦ ‖x‖ ^ 2) μ := by
    simpa using hmem2.integrable_norm_rpow two_ne_zero ENNReal.ofNat_ne_top
  refine ((hsq.const_mul ((1 / 2 : ℝ) * ‖M‖)).add (integrable_const |c|)).mono'
    (contDiff_quadratic_add_const M c).continuous.aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  have hT : ‖M.toEuclideanLin x‖ ≤ ‖M‖ * ‖x‖ := by
    rw [← Matrix.toEuclideanCLM_apply]
    simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M).le_opNorm x
  have hcs : |⟪x, M.toEuclideanLin x⟫_ℝ| ≤ ‖M‖ * ‖x‖ ^ 2 := by
    have h1 := abs_real_inner_le_norm x (M.toEuclideanLin x)
    nlinarith [norm_nonneg x]
  rw [Real.norm_eq_abs]
  have htri := abs_add_le ((1 / 2 : ℝ) * ⟪x, M.toEuclideanLin x⟫_ℝ) c
  rw [abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 2)] at htri
  simp only [Pi.add_apply]
  linarith

private lemma integrable_quadratic_gaussian {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (M : Matrix (Fin d) (Fin d) ℝ) :
    Integrable (fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * ⟪x, M.toEuclideanLin x⟫_ℝ)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) S) := by
  simpa only [add_zero] using integrable_quadratic_add_const_gaussian (S := S) M 0

private lemma hasGradientAt_quadratic_add_const {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦
        (1 / 2 : ℝ) * ⟪y, M.toEuclideanLin y⟫_ℝ + c)
      (M.toEuclideanLin x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M
  have hinner := (hasFDerivAt_id x).inner ℝ T.hasFDerivAt
  have hfn : (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ⟪y, M.toEuclideanLin y⟫_ℝ + c) =
      fun y ↦ (1 / 2 : ℝ) * ⟪id y, T y⟫_ℝ + c := by
    ext y; simp [T]
  rw [hfn]
  refine ((hinner.const_mul (1 / 2 : ℝ)).add_const c).congr_fderiv ?_
  ext v
  have hsymm : ⟪x, M.toEuclideanLin v⟫_ℝ = ⟪v, M.toEuclideanLin x⟫_ℝ := by
    rw [real_inner_comm]
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hM v x
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, T, Matrix.toEuclideanCLM_apply]
  rw [hsymm, real_inner_comm (y := v)]
  ring

private lemma fderiv_gradient_quadratic_add_const {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (c : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    fderiv ℝ (∇ fun y : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * ⟪y, M.toEuclideanLin y⟫_ℝ + c) x =
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M := by
  have hgrad : (∇ fun y : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * ⟪y, M.toEuclideanLin y⟫_ℝ + c) =
      fun y ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M y := by
    ext y
    rw [(hasGradientAt_quadratic_add_const hM c y).gradient, Matrix.toEuclideanCLM_apply]
  rw [hgrad]
  exact (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M).hasFDerivAt.fderiv

/-! ### 2. Certification of the Non-Isotropic Gaussian Schrödinger System -/

private lemma posDef_herm_mul_mul_herm {d : ℕ} {H P : Matrix (Fin d) (Fin d) ℝ}
    (hH : H.IsHermitian) (hH_det : IsUnit H.det) (hP : P.PosDef) :
    (H * P * H).PosDef := by
  have hH_mul_inv : H * H⁻¹ = 1 := Matrix.mul_nonsing_inv H hH_det
  have hH_inj : Function.Injective H.vecMul := fun v₁ v₂ hv ↦ by
    have h' := congrArg (fun u ↦ u ᵥ* H⁻¹) hv
    simpa only [Matrix.vecMul_vecMul, hH_mul_inv, Matrix.vecMul_one] using h'
  have hpd := hP.mul_mul_conjTranspose_same hH_inj
  rwa [hH.eq] at hpd

private lemma sub_smul_one_mul_add_smul_one {d : ℕ} {D S : Matrix (Fin d) (Fin d) ℝ}
    {c : ℝ} (hDD : D * D = S + (c * c) • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    (D - c • (1 : Matrix (Fin d) (Fin d) ℝ)) * (D + c • (1 : Matrix (Fin d) (Fin d) ℝ)) = S := by
  ext i j
  simp only [Matrix.sub_mul, Matrix.mul_add, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hDD, Matrix.sub_apply, Matrix.add_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

private lemma add_smul_one_mul_sub_smul_one {d : ℕ} {D S : Matrix (Fin d) (Fin d) ℝ}
    {c : ℝ} (hDD : D * D = S + (c * c) • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    (D + c • (1 : Matrix (Fin d) (Fin d) ℝ)) * (D - c • (1 : Matrix (Fin d) (Fin d) ℝ)) = S := by
  ext i j
  simp only [Matrix.add_mul, Matrix.mul_sub, Matrix.smul_mul, Matrix.mul_smul,
    Matrix.one_mul, Matrix.mul_one, hDD, Matrix.add_apply, Matrix.sub_apply,
    Matrix.smul_apply, smul_eq_mul]
  ring

private lemma one_add_inv_smul_sub_eq {d : ℕ} (D : Matrix (Fin d) (Fin d) ℝ)
    {ε : ℝ} (hε : ε ≠ 0) :
    (1 : Matrix (Fin d) (Fin d) ℝ) + ε⁻¹ • (D - (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) =
      ε⁻¹ • (D + (ε / 2) • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  ext i j
  simp only [Matrix.add_apply, Matrix.smul_apply, Matrix.sub_apply, smul_eq_mul]
  field_simp
  ring

private lemma gaussian_schroedinger_matrix_system {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {ε : ℝ} (hε : 0 < ε) :
    let Tε := gaussianEntropicMatrix A B ε
    let Uε := gaussianEntropicDualMatrix A B ε
    let c₀ := gaussianEntropicDualConst A B ε
    let Xx := A⁻¹ + ε⁻¹ • Tε
    let Xy := B⁻¹ + ε⁻¹ • Uε
    Xx.PosDef ∧ Xy.PosDef ∧
      Xx * Uε = ε⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      Xy * Tε = ε⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) ∧
      Real.exp (-c₀ / ε) = (A.det * Xx.det) ^ (1 / 2 : ℝ) ∧
      Real.exp (-c₀ / ε) = (B.det * Xy.det) ^ (1 / 2 : ℝ) := by
  intro Tε Uε c₀ Xx Xy
  set R : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt A
  set S : Matrix (Fin d) (Fin d) ℝ := R * B * R
  set D : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt (S + (ε ^ 2 / 4) • 1)
  set P_plus : Matrix (Fin d) (Fin d) ℝ := D + (ε / 2) • 1
  set P_minus : Matrix (Fin d) (Fin d) ℝ := D - (ε / 2) • 1
  have hR_herm : R.IsHermitian := isHermitian_cfcSqrt' A
  have hR_det_unit : IsUnit R.det :=
    (Matrix.isUnit_iff_isUnit_det R).mp (hA.isStrictlyPositive.isUnit_cfcSqrt A)
  have hRR : R * R = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
  have hR_inv_mul : R⁻¹ * R = 1 := Matrix.nonsing_inv_mul R hR_det_unit
  have hR_mul_inv : R * R⁻¹ = 1 := Matrix.mul_nonsing_inv R hR_det_unit
  have hR_inv_sq : R⁻¹ * R⁻¹ = A⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc A * (R⁻¹ * R⁻¹) = (R * R) * (R⁻¹ * R⁻¹) := by rw [hRR]
      _ = R * (R * R⁻¹) * R⁻¹ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hR_mul_inv, Matrix.mul_one, hR_mul_inv]
  have hS_pd : S.PosDef := posDef_sqrt_mul_mul_sqrt hA hB
  have hS_det_unit : IsUnit S.det := isUnit_iff_ne_zero.mpr hS_pd.det_pos.ne'
  have hD_nonneg : 0 ≤ S + (ε ^ 2 / 4) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    (hS_pd.posSemidef.add ((Matrix.PosSemidef.one).smul (by positivity))).nonneg
  have hDD : D * D = S + ((ε / 2) * (ε / 2)) • (1 : Matrix (Fin d) (Fin d) ℝ) :=
    (CFC.sqrt_mul_sqrt_self _ hD_nonneg).trans (by rw [show ε ^ 2 / 4 = (ε / 2) * (ε / 2) by ring])
  have hP_plus_pd : P_plus.PosDef := posDef_cfcSqrt_add_smul _ (half_pos hε)
  have hP_plus_det_unit : IsUnit P_plus.det := isUnit_iff_ne_zero.mpr hP_plus_pd.det_pos.ne'
  have hP_plus_mul_inv : P_plus * P_plus⁻¹ = 1 := Matrix.mul_nonsing_inv P_plus hP_plus_det_unit
  have hP_plus_inv_mul : P_plus⁻¹ * P_plus = 1 := Matrix.nonsing_inv_mul P_plus hP_plus_det_unit
  have hPmPp : P_minus * P_plus = S := sub_smul_one_mul_add_smul_one hDD
  have hPpPm : P_plus * P_minus = S := add_smul_one_mul_sub_smul_one hDD
  have hS_comm_Pp : S * P_plus = P_plus * S := by
    calc S * P_plus = (P_plus * P_minus) * P_plus := by rw [hPpPm]
      _ = P_plus * (P_minus * P_plus) := by rw [Matrix.mul_assoc]
      _ = P_plus * S := by rw [hPmPp]
  have hS_inv_comm_Pp : S⁻¹ * P_plus = P_plus * S⁻¹ := by
    have h1 : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det_unit
    have h2 : S * S⁻¹ = 1 := Matrix.mul_nonsing_inv S hS_det_unit
    calc S⁻¹ * P_plus = S⁻¹ * P_plus * (S * S⁻¹) := by rw [h2, Matrix.mul_one]
      _ = S⁻¹ * (P_plus * S) * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = S⁻¹ * (S * P_plus) * S⁻¹ := by rw [← hS_comm_Pp]
      _ = (S⁻¹ * S) * P_plus * S⁻¹ := by simp only [Matrix.mul_assoc]
      _ = P_plus * S⁻¹ := by rw [h1, Matrix.one_mul]
  have hS_inv_mul_Pm : S⁻¹ * P_minus = P_plus⁻¹ := by
    refine (Matrix.inv_eq_right_inv ?_).symm
    calc P_plus * (S⁻¹ * P_minus) = (P_plus * S⁻¹) * P_minus := by rw [Matrix.mul_assoc]
      _ = (S⁻¹ * P_plus) * P_minus := by rw [← hS_inv_comm_Pp]
      _ = S⁻¹ * (P_plus * P_minus) := by rw [Matrix.mul_assoc]
      _ = S⁻¹ * S := by rw [hPpPm]
      _ = 1 := Matrix.nonsing_inv_mul S hS_det_unit
  have hS_mul_Pp_inv : S * P_plus⁻¹ = P_minus := by
    calc S * P_plus⁻¹ = (P_minus * P_plus) * P_plus⁻¹ := by rw [hPmPp]
      _ = P_minus * (P_plus * P_plus⁻¹) := by rw [Matrix.mul_assoc]
      _ = P_minus := by rw [hP_plus_mul_inv, Matrix.mul_one]
  have hB_inv_eq : B⁻¹ = R * S⁻¹ * R := by
    apply Matrix.inv_eq_left_inv
    have hS_mul : S⁻¹ * S = 1 := Matrix.nonsing_inv_mul S hS_det_unit
    calc (R * S⁻¹ * R) * B = R * S⁻¹ * (R * B * R) * R⁻¹ := by
          simp only [Matrix.mul_assoc, hR_mul_inv, Matrix.mul_one]
      _ = R * (S⁻¹ * S) * R⁻¹ := by simp only [S, Matrix.mul_assoc]
      _ = 1 := by rw [hS_mul, Matrix.mul_one, hR_mul_inv]
  have hTε_eq : Tε = R⁻¹ * P_minus * R⁻¹ := by
    rw [show Tε = gaussianEntropicMatrix A B ε from rfl, gaussianEntropicMatrix_def]
    rw [Matrix.mul_sub, Matrix.sub_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      hR_inv_sq]
  have hUε_eq : Uε = R * P_plus⁻¹ * R := by
    rw [show Uε = gaussianEntropicDualMatrix A B ε from rfl, gaussianEntropicDualMatrix_def]
  have hXx_eq : Xx = ε⁻¹ • (R⁻¹ * P_plus * R⁻¹) := by
    have hA_inv : A⁻¹ = R⁻¹ * (1 : Matrix (Fin d) (Fin d) ℝ) * R⁻¹ := by
      rw [Matrix.mul_one, hR_inv_sq]
    calc Xx = R⁻¹ * (1 : Matrix (Fin d) (Fin d) ℝ) * R⁻¹ + ε⁻¹ • (R⁻¹ * P_minus * R⁻¹) := by
          rw [show Xx = A⁻¹ + ε⁻¹ • Tε from rfl, hA_inv, hTε_eq]
      _ = R⁻¹ * ((1 : Matrix (Fin d) (Fin d) ℝ) + ε⁻¹ • P_minus) * R⁻¹ := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
      _ = ε⁻¹ • (R⁻¹ * P_plus * R⁻¹) := by
          rw [one_add_inv_smul_sub_eq D hε.ne', Matrix.mul_smul, Matrix.smul_mul]
  have hXy_eq : Xy = R * (S⁻¹ + ε⁻¹ • P_plus⁻¹) * R := by
    calc Xy = R * S⁻¹ * R + ε⁻¹ • (R * P_plus⁻¹ * R) := by
          rw [show Xy = B⁻¹ + ε⁻¹ • Uε from rfl, hB_inv_eq, hUε_eq]
      _ = R * (S⁻¹ + ε⁻¹ • P_plus⁻¹) * R := by
          rw [Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul]
  have hR_inv_det_unit : IsUnit (R⁻¹).det := by
    rw [Matrix.det_nonsing_inv R, Ring.inverse_eq_inv]
    exact isUnit_iff_ne_zero.mpr (inv_ne_zero hR_det_unit.ne_zero)
  have hXx_pd : Xx.PosDef := by
    rw [hXx_eq]
    exact (posDef_herm_mul_mul_herm hR_herm.inv hR_inv_det_unit hP_plus_pd).smul (inv_pos.mpr hε)
  have hUε_pd : Uε.PosDef := by
    rw [hUε_eq]
    exact posDef_herm_mul_mul_herm hR_herm hR_det_unit hP_plus_pd.inv
  have hXy_pd : Xy.PosDef := hB.inv.add (hUε_pd.smul (inv_pos.mpr hε))
  have hXx_mul_Uε : Xx * Uε = ε⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    calc Xx * Uε = (ε⁻¹ • (R⁻¹ * P_plus * R⁻¹)) * (R * P_plus⁻¹ * R) := by rw [hXx_eq, hUε_eq]
      _ = ε⁻¹ • (R⁻¹ * P_plus * (R⁻¹ * R) * P_plus⁻¹ * R) := by
          simp only [Matrix.smul_mul, Matrix.mul_assoc]
      _ = ε⁻¹ • (R⁻¹ * (P_plus * P_plus⁻¹) * R) := by
          rw [hR_inv_mul, Matrix.mul_one]; simp only [Matrix.mul_assoc]
      _ = ε⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
          rw [hP_plus_mul_inv, Matrix.mul_one, hR_inv_mul]
  have hXy_mul_Tε : Xy * Tε = ε⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
    have hinner : (S⁻¹ + ε⁻¹ • P_plus⁻¹) * P_minus = ε⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      calc (S⁻¹ + ε⁻¹ • P_plus⁻¹) * P_minus
          = S⁻¹ * P_minus + ε⁻¹ • (P_plus⁻¹ * P_minus) := by
            rw [Matrix.add_mul, Matrix.smul_mul]
        _ = P_plus⁻¹ + ε⁻¹ • (P_plus⁻¹ * P_minus) := by rw [hS_inv_mul_Pm]
        _ = ε⁻¹ • (P_plus⁻¹ * (ε • 1) + P_plus⁻¹ * P_minus) := by
            rw [Matrix.mul_smul, smul_add, smul_smul, inv_mul_cancel₀ hε.ne', one_smul,
              Matrix.mul_one]
        _ = ε⁻¹ • (P_plus⁻¹ * (ε • 1 + P_minus)) := by rw [← Matrix.mul_add]
        _ = ε⁻¹ • (P_plus⁻¹ * P_plus) := by
            have heq : ε • (1 : Matrix (Fin d) (Fin d) ℝ) + P_minus = P_plus := by
              ext i j; simp [P_plus, P_minus]; ring
            rw [heq]
        _ = ε⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by rw [hP_plus_inv_mul]
    calc Xy * Tε = (R * (S⁻¹ + ε⁻¹ • P_plus⁻¹) * R) * (R⁻¹ * P_minus * R⁻¹) := by
          rw [hXy_eq, hTε_eq]
      _ = R * ((S⁻¹ + ε⁻¹ • P_plus⁻¹) * (R * R⁻¹) * P_minus) * R⁻¹ := by
          simp only [Matrix.mul_assoc]
      _ = R * ((S⁻¹ + ε⁻¹ • P_plus⁻¹) * P_minus) * R⁻¹ := by rw [hR_mul_inv, Matrix.mul_one]
      _ = R * (ε⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ)) * R⁻¹ := by rw [hinner]
      _ = ε⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
          rw [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hR_mul_inv]
  have hdet_R_inv : R.det * (R⁻¹).det = 1 := by
    rw [← Matrix.det_mul, hR_mul_inv, Matrix.det_one]
  have hdet_A_Xx : A.det * Xx.det = (ε⁻¹ • P_plus).det := by
    have hprod : A * Xx = R * (ε⁻¹ • P_plus) * R⁻¹ := by
      calc A * Xx = (R * R) * (ε⁻¹ • (R⁻¹ * P_plus * R⁻¹)) := by rw [hRR, hXx_eq]
        _ = R * (R * R⁻¹) * (ε⁻¹ • P_plus) * R⁻¹ := by
            simp only [Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_assoc]
        _ = R * (ε⁻¹ • P_plus) * R⁻¹ := by rw [hR_mul_inv, Matrix.mul_one]
    rw [← Matrix.det_mul, hprod, Matrix.det_mul, Matrix.det_mul, mul_right_comm, hdet_R_inv,
      one_mul]
  have hdet_B_Xy : B.det * Xy.det = (ε⁻¹ • P_plus).det := by
    have hprod : B * Xy = R⁻¹ * (ε⁻¹ • P_plus) * R := by
      have hB_eq : B = R⁻¹ * S * R⁻¹ := by
        calc B = (R⁻¹ * R) * B * (R * R⁻¹) := by
              rw [hR_inv_mul, hR_mul_inv, Matrix.one_mul, Matrix.mul_one]
          _ = R⁻¹ * (R * B * R) * R⁻¹ := by simp only [Matrix.mul_assoc]
      have hmid : S * (S⁻¹ + ε⁻¹ • P_plus⁻¹) = ε⁻¹ • P_plus := by
        rw [Matrix.mul_add, Matrix.mul_nonsing_inv S hS_det_unit, Matrix.mul_smul, hS_mul_Pp_inv]
        exact one_add_inv_smul_sub_eq D hε.ne'
      calc B * Xy = (R⁻¹ * S * R⁻¹) * (R * (S⁻¹ + ε⁻¹ • P_plus⁻¹) * R) := by rw [hB_eq, hXy_eq]
        _ = R⁻¹ * (S * (R⁻¹ * R) * (S⁻¹ + ε⁻¹ • P_plus⁻¹)) * R := by
            simp only [Matrix.mul_assoc]
        _ = R⁻¹ * (ε⁻¹ • P_plus) * R := by rw [hR_inv_mul, Matrix.mul_one, hmid]
    rw [← Matrix.det_mul, hprod, Matrix.det_mul, Matrix.det_mul, mul_right_comm,
      mul_comm (R⁻¹).det R.det, hdet_R_inv, one_mul]
  have hPp_scaled_pos : 0 < (ε⁻¹ • P_plus).det := (hP_plus_pd.smul (inv_pos.mpr hε)).det_pos
  have hexp_c0 : Real.exp (-c₀ / ε) = ((ε⁻¹ • P_plus).det) ^ (1 / 2 : ℝ) := by
    rw [show c₀ = gaussianEntropicDualConst A B ε from rfl, gaussianEntropicDualConst_def]
    rw [show -(-(ε / 2) * Real.log ((ε⁻¹ • P_plus).det)) / ε =
        (1 / 2 : ℝ) * Real.log ((ε⁻¹ • P_plus).det) by field_simp,
      mul_comm (1 / 2 : ℝ), Real.exp_mul, Real.exp_log hPp_scaled_pos]
  exact ⟨hXx_pd, hXy_pd, hXx_mul_Uε, hXy_mul_Tε,
    by rw [hdet_A_Xx, hexp_c0], by rw [hdet_B_Xy, hexp_c0]⟩

private lemma entropic_gibbs_real_algebra (a b c d ε c₁ c₂ : ℝ) (hε : ε ≠ 0) :
    -a / 2 + (c - ((1 / 2 : ℝ) * d + c₁) - ((1 / 2 : ℝ) * b + c₂)) / ε =
      -(c₁ + c₂) / ε + -(a + ε⁻¹ * b - 2 * ε⁻¹ * c + ε⁻¹ * d) / 2 := by
  field_simp
  ring

private lemma entropic_gibbs_exponent_eq {d : ℕ}
    {M N L K : Matrix (Fin d) (Fin d) ℝ} (hK_herm : K.IsHermitian)
    {ε c₁ c₂ : ℝ} (hε : 0 < ε)
    (hK_eq : K = M⁻¹ + ε⁻¹ • N) (hKL : K * L = ε⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))
    (x y : EuclideanSpace ℝ (Fin d)) :
    -⟪y, M⁻¹.toEuclideanLin y⟫_ℝ / 2 +
        (⟪x, y⟫_ℝ - ((1 / 2 : ℝ) * ⟪x, L.toEuclideanLin x⟫_ℝ + c₁) -
          ((1 / 2 : ℝ) * ⟪y, N.toEuclideanLin y⟫_ℝ + c₂)) / ε =
      -(c₁ + c₂) / ε + -⟪y - L.toEuclideanLin x,
        K.toEuclideanLin (y - L.toEuclideanLin x)⟫_ℝ / 2 := by
  have hK_mx : K.toEuclideanLin (L.toEuclideanLin x) = ε⁻¹ • x := by
    rw [← toEuclideanLin_mul_apply, hKL, toEuclideanLin_smul_apply, toEuclideanLin_one_apply]
  have hsymm_K : ⟪L.toEuclideanLin x, K.toEuclideanLin y⟫_ℝ =
      ⟪y, K.toEuclideanLin (L.toEuclideanLin x)⟫_ℝ := by
    rw [real_inner_comm]
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hK_herm y (L.toEuclideanLin x)
  have hexp_sq : ⟪y - L.toEuclideanLin x, K.toEuclideanLin (y - L.toEuclideanLin x)⟫_ℝ =
      ⟪y, K.toEuclideanLin y⟫_ℝ - 2 * ε⁻¹ * ⟪x, y⟫_ℝ +
        ε⁻¹ * ⟪x, L.toEuclideanLin x⟫_ℝ := by
    rw [map_sub, inner_sub_left, inner_sub_right, inner_sub_right, hsymm_K, hK_mx,
      inner_smul_right, inner_smul_right, real_inner_comm y x,
      real_inner_comm (L.toEuclideanLin x) x]
    ring
  have hK_y : K.toEuclideanLin y = M⁻¹.toEuclideanLin y + ε⁻¹ • N.toEuclideanLin y := by
    rw [hK_eq, toEuclideanLin_add_apply, toEuclideanLin_smul_apply]
  rw [hexp_sq, hK_y, inner_add_right, inner_smul_right]
  exact entropic_gibbs_real_algebra _ _ _ _ ε c₁ c₂ hε.ne'

private lemma gaussian_withDensity_entropic_eq {d : ℕ}
    {M N L K : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) (hK : K.PosDef)
    (hK_herm : K.IsHermitian) {ε c₁ c₂ : ℝ} (hε : 0 < ε)
    (hK_eq : K = M⁻¹ + ε⁻¹ • N) (hKL : K * L = ε⁻¹ • (1 : Matrix (Fin d) (Fin d) ℝ))
    (hc_exp : Real.exp (-(c₁ + c₂) / ε) = (M.det * K.det) ^ (1 / 2 : ℝ))
    (x : EuclideanSpace ℝ (Fin d)) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) M).withDensity (fun y ↦
        ENNReal.ofReal (Real.exp ((⟪x, y⟫ -
          ((1 / 2 : ℝ) * ⟪x, L.toEuclideanLin x⟫ + c₁) -
          ((1 / 2 : ℝ) * ⟪y, N.toEuclideanLin y⟫ + c₂)) / ε))) =
      multivariateGaussian (L.toEuclideanLin x) K⁻¹ := by
  let E := EuclideanSpace ℝ (Fin d)
  have hK_inv_inv : (K⁻¹)⁻¹ = K :=
    Matrix.nonsing_inv_nonsing_inv K (isUnit_iff_ne_zero.mpr hK.det_pos.ne')
  have hdet_K_inv : K.det⁻¹ = (K⁻¹).det := by
    rw [Matrix.det_nonsing_inv K, Ring.inverse_eq_inv]
  have hcoeff :
      ((2 * Real.pi) ^ (-(d : ℝ) / 2) * M.det ^ (-(1 : ℝ) / 2)) * Real.exp (-(c₁ + c₂) / ε) =
        (2 * Real.pi) ^ (-(d : ℝ) / 2) * (K⁻¹).det ^ (-(1 : ℝ) / 2) := by
    have hdetM : 0 < M.det := hM.det_pos
    have hdetK : 0 < K.det := hK.det_pos
    rw [hc_exp, Real.mul_rpow hdetM.le hdetK.le, ← hdet_K_inv]
    have hmul : M.det ^ (-(1 : ℝ) / 2) * (M.det ^ (1 / 2 : ℝ) * K.det ^ (1 / 2 : ℝ)) =
        (M.det ^ (-(1 : ℝ) / 2) * M.det ^ (1 / 2 : ℝ)) * K.det ^ (1 / 2 : ℝ) := by ring
    have hcancel : M.det ^ (-(1 : ℝ) / 2) * M.det ^ (1 / 2 : ℝ) = 1 := by
      rw [← Real.rpow_add hdetM]; norm_num
    have hinv_eq : K.det ^ (1 / 2 : ℝ) = (K.det⁻¹) ^ (-(1 : ℝ) / 2) := by
      rw [Real.inv_rpow hdetK.le, neg_div, Real.rpow_neg hdetK.le, inv_inv]
    rw [mul_assoc _ (M.det ^ (-(1 : ℝ) / 2)), hmul, hcancel, one_mul, hinv_eq]
  have hm_eq : multivariateGaussian (0 : E) M =
      volume.withDensity (TauCeti.Probability.multivariateGaussianPDF 0 M) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hM 0
  have hcond_eq : multivariateGaussian (L.toEuclideanLin x) K⁻¹ =
      volume.withDensity
        (TauCeti.Probability.multivariateGaussianPDF (L.toEuclideanLin x) K⁻¹) :=
    TauCeti.Probability.multivariateGaussian_eq_withDensity hK.inv _
  have hdens_meas : Measurable (fun y : E ↦ ENNReal.ofReal (Real.exp ((⟪x, y⟫ -
      ((1 / 2 : ℝ) * ⟪x, L.toEuclideanLin x⟫ + c₁) -
      ((1 / 2 : ℝ) * ⟪y, N.toEuclideanLin y⟫ + c₂)) / ε))) := by
    have hm1 : Measurable fun y : E ↦ ⟪x, y⟫ := (continuous_const.inner continuous_id).measurable
    have hm2 : Measurable fun y : E ↦ (1 / 2 : ℝ) * ⟪y, N.toEuclideanLin y⟫ + c₂ :=
      (contDiff_quadratic_add_const N c₂).continuous.measurable
    fun_prop
  rw [hm_eq, hcond_eq, ← MeasureTheory.withDensity_mul volume
    (TauCeti.Probability.measurable_multivariateGaussianPDF 0 M) hdens_meas]
  congr 1 with y
  rw [Pi.mul_apply, TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDF_def]
  dsimp only
  rw [← ENNReal.ofReal_mul (TauCeti.Probability.multivariateGaussianPDFReal_nonneg 0 M y)]
  congr 1
  rw [TauCeti.Probability.multivariateGaussianPDFReal_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  dsimp only
  simp only [Fintype.card_fin, sub_zero, hK_inv_inv]
  rw [mul_assoc, ← Real.exp_add, entropic_gibbs_exponent_eq hK_herm hε hK_eq hKL x y,
    Real.exp_add, ← mul_assoc, hcoeff]

private lemma integral_withDensity_eq_one_of_measure_univ {α : Type*} [MeasurableSpace α]
    (m : Measure α) {g : α → ℝ} (hg_meas : Measurable g) (hg_nn : ∀ y, 0 ≤ g y)
    (huniv : (m.withDensity (fun y ↦ ENNReal.ofReal (g y))) Set.univ = 1) :
    (∫⁻ y, ENNReal.ofReal (g y) ∂m = 1) ∧ ∫ y, g y ∂m = 1 := by
  have hlint : ∫⁻ y, ENNReal.ofReal (g y) ∂m = 1 := by
    simpa only [withDensity_apply _ MeasurableSet.univ, Measure.restrict_univ] using huniv
  have hfin : HasFiniteIntegral g m := by
    rw [HasFiniteIntegral]
    simp_rw [fun y ↦ Real.eNorm_of_nonneg (hg_nn y), hlint]
    exact ENNReal.one_lt_top
  have hg_int : Integrable g m := ⟨hg_meas.aestronglyMeasurable, hfin⟩
  have h_eq : ENNReal.ofReal (∫ y, g y ∂m) = 1 := by
    rw [ofReal_integral_eq_lintegral_ofReal hg_int (ae_of_all _ hg_nn), hlint]
  exact ⟨hlint, (ENNReal.ofReal_eq_one).mp h_eq⟩

/-- **Full Gaussian Schrödinger certification (standard Lean axioms)**: for arbitrary
dimension `d : ℕ`, positive-definite covariance matrices `A, B ≻ 0`, and any temperature
`ε > 0`, the explicit quadratic potentials `φ := gaussianEntropicPotential A B ε` and
`ψ := gaussianEntropicDualPotential A B ε` satisfy `ContDiff ℝ ∞`,
`IsEntropicPotentialPair ε μ ν φ ψ`, and `IsSchroedingerPotentialSystem ε μ ν φ ψ` between
`μ = multivariateGaussian 0 A` and `ν = multivariateGaussian 0 B`. -/
theorem gaussianEntropicPotential_isEntropicPotentialPair_and_schroedinger {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {ε : ℝ} (hε : 0 < ε) :
    ContDiff ℝ ∞ (gaussianEntropicPotential A B ε) ∧
      ContDiff ℝ ∞ (gaussianEntropicDualPotential A B ε) ∧
      IsEntropicPotentialPair ε
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) A)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) B)
        (gaussianEntropicPotential A B ε)
        (gaussianEntropicDualPotential A B ε) ∧
      IsSchroedingerPotentialSystem ε
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) A)
        (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) B)
        (gaussianEntropicPotential A B ε)
        (gaussianEntropicDualPotential A B ε) := by
  let E := EuclideanSpace ℝ (Fin d)
  let μ : Measure E := multivariateGaussian (0 : E) A
  let ν : Measure E := multivariateGaussian (0 : E) B
  let φ : E → ℝ := gaussianEntropicPotential A B ε
  let ψ : E → ℝ := gaussianEntropicDualPotential A B ε
  change ContDiff ℝ ∞ φ ∧ ContDiff ℝ ∞ ψ ∧
      IsEntropicPotentialPair ε μ ν φ ψ ∧
      IsSchroedingerPotentialSystem ε μ ν φ ψ
  set Tε : Matrix (Fin d) (Fin d) ℝ := gaussianEntropicMatrix A B ε
  set Uε : Matrix (Fin d) (Fin d) ℝ := gaussianEntropicDualMatrix A B ε
  set c₀ : ℝ := gaussianEntropicDualConst A B ε
  set Xx : Matrix (Fin d) (Fin d) ℝ := A⁻¹ + ε⁻¹ • Tε
  set Xy : Matrix (Fin d) (Fin d) ℝ := B⁻¹ + ε⁻¹ • Uε
  obtain ⟨hXx_pd, hXy_pd, hXx_mul_Uε, hXy_mul_Tε, hexp_A, hexp_B⟩ :=
    gaussian_schroedinger_matrix_system hA hB hε
  have hcond_meas_eq : ∀ x : E,
      ν.withDensity (fun y ↦ ENNReal.ofReal (entropicGibbsDensity ε φ ψ (x, y))) =
        multivariateGaussian (Tε.toEuclideanLin x) Xy⁻¹ := fun x ↦ by
    have heq : ∀ y : E, entropicGibbsDensity ε φ ψ (x, y) =
        Real.exp ((⟪x, y⟫ - ((1 / 2 : ℝ) * ⟪x, Tε.toEuclideanLin x⟫ + 0) -
          ((1 / 2 : ℝ) * ⟪y, Uε.toEuclideanLin y⟫ + c₀)) / ε) := fun y ↦ by
      simp only [entropicGibbsDensity_apply, φ, ψ, gaussianEntropicPotential_apply,
        gaussianEntropicDualPotential_apply, add_zero]
      rfl
    simp_rw [heq]
    exact gaussian_withDensity_entropic_eq hB hXy_pd hXy_pd.isHermitian hε
      rfl hXy_mul_Tε (by simpa only [zero_add] using hexp_B) x
  have hrow_meas_eq : ∀ y : E,
      μ.withDensity (fun x ↦ ENNReal.ofReal (entropicGibbsDensity ε φ ψ (x, y))) =
        multivariateGaussian (Uε.toEuclideanLin y) Xx⁻¹ := fun y ↦ by
    have heq : ∀ x : E, entropicGibbsDensity ε φ ψ (x, y) =
        Real.exp ((⟪y, x⟫ - ((1 / 2 : ℝ) * ⟪y, Uε.toEuclideanLin y⟫ + c₀) -
          ((1 / 2 : ℝ) * ⟪x, Tε.toEuclideanLin x⟫ + 0)) / ε) := fun x ↦ by
      simp only [entropicGibbsDensity_apply, φ, ψ, gaussianEntropicPotential_apply,
        gaussianEntropicDualPotential_apply, real_inner_comm x y]
      dsimp only [Tε, Uε, c₀]
      congr 1
      ring
    simp_rw [heq]
    exact gaussian_withDensity_entropic_eq hA hXx_pd hXx_pd.isHermitian hε
      rfl hXx_mul_Uε (by simpa only [add_zero] using hexp_A) y
  have hφ_cd : ContDiff ℝ ∞ φ := contDiff_quadratic Tε
  have hψ_cd : ContDiff ℝ ∞ ψ := contDiff_quadratic_add_const Uε c₀
  have hrow_both : ∀ x : E,
      (∫⁻ y : E, ENNReal.ofReal (entropicGibbsDensity ε φ ψ (x, y)) ∂ν = 1) ∧
        ∫ y : E, entropicGibbsDensity ε φ ψ (x, y) ∂ν = 1 := fun x ↦ by
    have hm : Measurable (fun y : E ↦ entropicGibbsDensity ε φ ψ (x, y)) :=
      (measurable_entropicGibbsDensity ε hφ_cd.continuous.measurable
        hψ_cd.continuous.measurable).comp (measurable_const.prodMk measurable_id)
    exact integral_withDensity_eq_one_of_measure_univ ν hm
      (fun y ↦ (entropicGibbsDensity_pos ε φ ψ (x, y)).le) (by rw [hcond_meas_eq x, measure_univ])
  have hcol_both : ∀ y : E,
      (∫⁻ x : E, ENNReal.ofReal (entropicGibbsDensity ε φ ψ (x, y)) ∂μ = 1) ∧
        ∫ x : E, entropicGibbsDensity ε φ ψ (x, y) ∂μ = 1 := fun y ↦ by
    have hm : Measurable (fun x : E ↦ entropicGibbsDensity ε φ ψ (x, y)) :=
      (measurable_entropicGibbsDensity ε hφ_cd.continuous.measurable
        hψ_cd.continuous.measurable).comp (measurable_id.prodMk measurable_const)
    exact integral_withDensity_eq_one_of_measure_univ μ hm
      (fun x ↦ (entropicGibbsDensity_pos ε φ ψ (x, y)).le) (by rw [hrow_meas_eq y, measure_univ])
  have hφ_int : Integrable φ μ := integrable_quadratic_gaussian (S := A) Tε
  have hψ_int : Integrable ψ ν := integrable_quadratic_add_const_gaussian (S := B) Uε c₀
  have hπ_coup : TauCeti.IsCoupling ((μ.prod ν).withDensity fun z ↦
      ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - φ z.1 - ψ z.2) / ε))) μ ν := by
    have hm : Measurable fun z : E × E ↦
        ENNReal.ofReal (Real.exp ((⟪z.1, z.2⟫ - φ z.1 - ψ z.2) / ε)) :=
      ENNReal.measurable_ofReal.comp
        (measurable_entropicGibbsDensity ε hφ_cd.continuous.measurable hψ_cd.continuous.measurable)
    exact TauCeti.isCoupling_withDensity_of_lintegral_eq (by simp) hm.aemeasurable
      (ae_of_all _ fun x ↦ (hrow_both x).1) (ae_of_all _ fun y ↦ (hcol_both y).1)
  have hbary : ∀ x : E, ∇ φ x =
      ∫ y : E, y ∂(ν.withDensity fun y ↦ ENNReal.ofReal (entropicGibbsDensity ε φ ψ (x, y))) :=
    fun x ↦ by
      rw [hcond_meas_eq x, ProbabilityTheory.integral_id_multivariateGaussian,
        gradient_gaussianEntropicPotential (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) B ε x]
  refine ⟨hφ_cd, hψ_cd, ?_, ?_⟩
  · rw [isEntropicPotentialPair_iff]
    exact ⟨inferInstance, inferInstance, hε, hφ_cd.continuous.measurable,
      hψ_cd.continuous.measurable, hφ_int, hψ_int, hπ_coup⟩
  · rw [isSchroedingerPotentialSystem_iff]
    exact ⟨fun x ↦ (hrow_both x).2, fun y ↦ (hcol_both y).2, hbary⟩

/-! ### 3. Joint Non-Vacuity of Assumptions (A1)–(A3) and Main-Theorem Instantiation -/

private lemma gaussian_gibbs_density_of_posDef {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    let E := EuclideanSpace ℝ (Fin d)
    let V : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ⟪x, A⁻¹.toEuclideanLin x⟫_ℝ -
      Real.log ((2 * Real.pi) ^ (-(d : ℝ) / 2) * A.det ^ (-(1 : ℝ) / 2))
    IsGibbsDensityMeasure V (multivariateGaussian (0 : E) A) := by
  intro E V
  rw [isGibbsDensityMeasure_iff, TauCeti.Probability.multivariateGaussian_eq_withDensity hA 0]
  congr 1 with x
  rw [TauCeti.Probability.multivariateGaussianPDF_def,
    TauCeti.Probability.multivariateGaussianPDFReal_def]
  have hdetA : 0 < A.det := hA.det_pos
  have hcoeff : 0 < (2 * Real.pi) ^ (-(d : ℝ) / 2) * A.det ^ (-(1 : ℝ) / 2) := by positivity
  simp only [Fintype.card_fin, sub_zero, V]
  rw [neg_sub, Real.exp_sub, Real.exp_log hcoeff, div_eq_mul_inv _ (Real.exp _), ← Real.exp_neg]
  congr 1
  congr 1
  congr 1
  ring

private lemma posDef_eigenvalue_lower_bound {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.PosDef) :
    ∃ β : ℝ, 0 < β ∧ ∀ v : EuclideanSpace ℝ (Fin d), β * ‖v‖ ^ 2 ≤ ⟪v, M.toEuclideanLin v⟫_ℝ := by
  rcases Nat.eq_zero_or_pos d with rfl | hd_pos
  · refine ⟨1, one_pos, fun v ↦ ?_⟩
    rw [Subsingleton.elim v 0]; simp
  · have : Nonempty (Fin d) := ⟨⟨0, hd_pos⟩⟩
    let lam : ℝ := Finset.univ.inf' Finset.univ_nonempty hM.isHermitian.eigenvalues
    have hlam_pos : 0 < lam :=
      (Finset.lt_inf'_iff Finset.univ_nonempty).mpr fun i _ ↦ hM.eigenvalues_pos i
    refine ⟨lam, hlam_pos, fun v ↦ ?_⟩
    have hquad : ⟪v, M.toEuclideanLin v⟫_ℝ =
        ∑ j : Fin d, hM.isHermitian.eigenvalues j *
          ‖hM.isHermitian.eigenvectorBasis.repr v j‖ ^ 2 := by
      have hspec := hM.isHermitian.inner_toEuclideanLin_sum_smul_eigenvectorBasis
        (fun j ↦ hM.isHermitian.eigenvectorBasis.repr v j)
      rwa [hM.isHermitian.eigenvectorBasis.sum_repr v] at hspec
    have hnorm : ‖v‖ ^ 2 = ∑ j : Fin d, ‖hM.isHermitian.eigenvectorBasis.repr v j‖ ^ 2 := by
      rw [← hM.isHermitian.eigenvectorBasis.repr.norm_map, EuclideanSpace.norm_sq_eq]
    rw [hquad, hnorm, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦
      mul_le_mul_of_nonneg_right (Finset.inf'_le _ (Finset.mem_univ j)) (sq_nonneg _)

/-- **Joint verification of (A1)–(A3) for arbitrary non-degenerate Gaussians (standard Lean
axioms)**: for any dimension `d : ℕ` and positive-definite covariance matrices `A, B ≻ 0`, the
centered Gaussian measures `μ = multivariateGaussian 0 A` and `ν = multivariateGaussian 0 B`
jointly satisfy `SatisfiesAssumptionA1 V W μ ν α β`, `SatisfiesAssumptionA2 μ cP`, and
`SatisfiesAssumptionA3 V`. -/
theorem gaussian_satisfies_assumptions_A1_A2_A3 {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := multivariateGaussian (0 : E) A
    let ν : Measure E := multivariateGaussian (0 : E) B
    ∃ (V W : E → ℝ) (α β cP : ℝ),
      SatisfiesAssumptionA1 V W μ ν α β ∧
      SatisfiesAssumptionA2 μ cP ∧
      SatisfiesAssumptionA3 V := by
  intro E μ ν
  let cA : ℝ := -Real.log ((2 * Real.pi) ^ (-(d : ℝ) / 2) * A.det ^ (-(1 : ℝ) / 2))
  let cB : ℝ := -Real.log ((2 * Real.pi) ^ (-(d : ℝ) / 2) * B.det ^ (-(1 : ℝ) / 2))
  let V : E → ℝ := fun x ↦ (1 / 2 : ℝ) * ⟪x, A⁻¹.toEuclideanLin x⟫_ℝ + cA
  let W : E → ℝ := fun y ↦ (1 / 2 : ℝ) * ⟪y, B⁻¹.toEuclideanLin y⟫_ℝ + cB
  have hμ_dens : IsGibbsDensityMeasure V μ := by
    simpa only [V, cA, ← sub_eq_add_neg] using gaussian_gibbs_density_of_posDef hA
  have hν_dens : IsGibbsDensityMeasure W ν := by
    simpa only [W, cB, ← sub_eq_add_neg] using gaussian_gibbs_density_of_posDef hB
  have hV_cd : ContDiff ℝ ∞ V := contDiff_quadratic_add_const A⁻¹ cA
  have hW_cd : ContDiff ℝ ∞ W := contDiff_quadratic_add_const B⁻¹ cB
  have hV_hess_eq : ∀ x v : E, ⟪fderiv ℝ (∇ V) x v, v⟫_ℝ = ⟪A⁻¹.toEuclideanLin v, v⟫_ℝ :=
    fun x v ↦ by
      rw [fderiv_gradient_quadratic_add_const hA.inv.isHermitian cA x, Matrix.toEuclideanCLM_apply]
  have hW_hess_eq : ∀ y v : E, ⟪fderiv ℝ (∇ W) y v, v⟫_ℝ = ⟪v, B⁻¹.toEuclideanLin v⟫_ℝ :=
    fun y v ↦ by
      rw [fderiv_gradient_quadratic_add_const hB.inv.isHermitian cB y, Matrix.toEuclideanCLM_apply,
        real_inner_comm]
  let α : ℝ := ‖A⁻¹‖ + 1
  have hα : 0 < α := add_pos_of_nonneg_of_pos (norm_nonneg _) one_pos
  have hV_upper : ∀ x v : E, ⟪fderiv ℝ (∇ V) x v, v⟫_ℝ ≤ α * ‖v‖ ^ 2 := fun x v ↦ by
    rw [hV_hess_eq x v]
    have hcs : ⟪A⁻¹.toEuclideanLin v, v⟫_ℝ ≤ ‖A⁻¹.toEuclideanLin v‖ * ‖v‖ :=
      real_inner_le_norm _ _
    have hop : ‖A⁻¹.toEuclideanLin v‖ ≤ ‖A⁻¹‖ * ‖v‖ := by
      rw [← Matrix.toEuclideanCLM_apply]
      simpa only [Matrix.l2_opNorm_toEuclideanCLM] using
        (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) A⁻¹).le_opNorm v
    have hnorm : ⟪A⁻¹.toEuclideanLin v, v⟫_ℝ ≤ ‖A⁻¹‖ * ‖v‖ ^ 2 := by nlinarith [norm_nonneg v]
    have hle : ‖A⁻¹‖ * ‖v‖ ^ 2 ≤ (‖A⁻¹‖ + 1) * ‖v‖ ^ 2 := by nlinarith [sq_nonneg ‖v‖]
    exact hnorm.trans hle
  obtain ⟨β, hβ, hW_lower0⟩ := posDef_eigenvalue_lower_bound hB.inv
  have hW_lower : ∀ y v : E, β * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ W) y v, v⟫_ℝ := fun y v ↦ by
    rw [hW_hess_eq y v]; exact hW_lower0 v
  obtain ⟨lam, hlam, hV_lower0⟩ := posDef_eigenvalue_lower_bound hA.inv
  have hV_lower : ∀ x v : E, lam * ‖v‖ ^ 2 ≤ ⟪fderiv ℝ (∇ V) x v, v⟫_ℝ := fun x v ↦ by
    rw [hV_hess_eq x v, real_inner_comm]; exact hV_lower0 v
  have hV_cd2 : ContDiff ℝ 2 V := hV_cd.of_le (WithTop.coe_le_coe.mpr le_top)
  have hV_sc : StrongConvexOn Set.univ lam V :=
    strongConvexOn_of_hessian_lower_bound hV_cd2 hV_lower
  have hA1 : SatisfiesAssumptionA1 V W μ ν α β := by
    rw [satisfiesAssumptionA1_iff]
    exact ⟨inferInstance, inferInstance, hμ_dens, hν_dens, hV_cd, hW_cd, hα, hβ,
      hV_upper, hW_lower⟩
  have hA2 : SatisfiesAssumptionA2 μ (1 / lam) :=
    satisfiesAssumptionA2_of_strongConvex hμ_dens hlam hV_sc
  have hV_conv : ConvexOn ℝ Set.univ V :=
    convexOn_of_hessian_nonneg hV_cd2 fun x v ↦
      le_trans (mul_nonneg hlam.le (sq_nonneg ‖v‖)) (hV_lower x v)
  have hμ2 : TauCeti.HasFiniteMoment 2 μ :=
    hasFiniteMoment_of_satisfiesAssumptionA2 hA2 ENNReal.ofNat_ne_top
  have hA3 : SatisfiesAssumptionA3 V :=
    satisfiesAssumptionA3_of_convexOn_hasFiniteMoment hμ_dens hV_conv
      (hV_cd.of_le (WithTop.coe_le_coe.mpr le_top)) hμ2
  exact ⟨V, W, α, β, 1 / lam, hA1, hA2, hA3⟩

/-- **Non-isotropic 2D joint non-vacuity witness (standard Lean axioms)**: in dimension `d = 2`
with distinct non-isotropic diagonal covariance matrices `A = diag(1, 2)` and `B = diag(3, 1)`,
Assumptions (A1), (A2), and (A3), Kantorovich optimality of `∇ (gaussianBrenierPotential A B)`,
and for every `ε > 0` both `IsEntropicPotentialPair` and `IsSchroedingerPotentialSystem` hold
simultaneously under standard Lean axioms. -/
theorem gaussian_nonisotropic_dim2_joint_A1_A2_A3 :
    let E := EuclideanSpace ℝ (Fin 2)
    let A : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![1, 2]
    let B : Matrix (Fin 2) (Fin 2) ℝ := Matrix.diagonal ![3, 1]
    let μ : Measure E := multivariateGaussian (0 : E) A
    let ν : Measure E := multivariateGaussian (0 : E) B
    A.PosDef ∧ B.PosDef ∧ A ≠ B ∧
      (∃ (V W : E → ℝ) (α β cP : ℝ),
        SatisfiesAssumptionA1 V W μ ν α β ∧
        SatisfiesAssumptionA2 μ cP ∧
        SatisfiesAssumptionA3 V) ∧
      TauCeti.IsKantorovichOptimalTransportMap (quadraticCost E) μ ν
        (∇ (gaussianBrenierPotential A B)) ∧
      (∀ ε > 0,
        IsEntropicPotentialPair ε μ ν
          (gaussianEntropicPotential A B ε) (gaussianEntropicDualPotential A B ε) ∧
        IsSchroedingerPotentialSystem ε μ ν
          (gaussianEntropicPotential A B ε) (gaussianEntropicDualPotential A B ε)) := by
  intro E A B μ ν
  have hA : A.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hB : B.PosDef := Matrix.posDef_diagonal_iff.mpr fun i ↦ by fin_cases i <;> norm_num
  have hne : A ≠ B := fun h ↦ by
    have h0 := congrArg (fun M : Matrix (Fin 2) (Fin 2) ℝ ↦ M 0 0) h
    norm_num [A, B] at h0
  refine ⟨hA, hB, hne, gaussian_satisfies_assumptions_A1_A2_A3 hA hB, ?_, fun ε hε ↦ ?_⟩
  · simpa only [quadraticCost_def] using gaussianBrenierPotential_isOptimal hA hB
  · exact ⟨(gaussianEntropicPotential_isEntropicPotentialPair_and_schroedinger hA hB hε).2.2.1,
      (gaussianEntropicPotential_isEntropicPotentialPair_and_schroedinger hA hB hε).2.2.2⟩

/-- **Instantiation of `main_theorem_gradients` and `main_theorem_potentials` on Gaussians**:
for any dimension `d : ℕ`, positive-definite covariance matrices `A, B ≻ 0`, and compact
`K ⊆ EuclideanSpace ℝ (Fin d)`, the mean-zero normalized Gaussian Brenier and entropic
potentials satisfy both main uniform convergence theorems (`main_theorem_gradients` and
`main_theorem_potentials`). -/
theorem gaussian_instantiates_main_theorems {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {K : Set (EuclideanSpace ℝ (Fin d))} (hK : IsCompact K) :
    let E := EuclideanSpace ℝ (Fin d)
    let μ : Measure E := multivariateGaussian (0 : E) A
    let φ₀ : E → ℝ := fun x ↦ gaussianBrenierPotential A B x -
      ∫ z : E, gaussianBrenierPotential A B z ∂μ
    let φ : ℝ → E → ℝ := fun ε x ↦ gaussianEntropicPotential A B ε x -
      ∫ z : E, gaussianEntropicPotential A B ε z ∂μ
    ∃ C_grad > 0, ∃ C_pot > 0, ∀ ε > 0, ∀ x ∈ K,
      ‖∇ (φ ε) x - ∇ φ₀ x‖ ≤ C_grad * ε ^ ((1 : ℝ) / ((d : ℝ) + 4)) ∧
      |φ ε x - φ₀ x| ≤ C_pot * (ε ^ ((1 : ℝ) / ((d : ℝ) + 4)) + ε) := by
  intro E μ φ₀ φ
  let ν : Measure E := multivariateGaussian (0 : E) B
  obtain ⟨V, W, α, β, cP, hA1, hA2, _⟩ := gaussian_satisfies_assumptions_A1_A2_A3 hA hB
  let m₀ : ℝ := ∫ z : E, gaussianBrenierPotential A B z ∂μ
  let mε : ℝ → ℝ := fun ε ↦ ∫ z : E, gaussianEntropicPotential A B ε z ∂μ
  let ψ : ℝ → E → ℝ := fun ε y ↦ gaussianEntropicDualPotential A B ε y + mε ε
  have hφ₀_cd : ContDiff ℝ ∞ φ₀ := by
    rw [show φ₀ = fun x ↦ (1 / 2 : ℝ) * ⟪x, (gaussianBrenierMatrix A B).toEuclideanLin x⟫_ℝ - m₀
      from rfl]
    exact (contDiff_quadratic (gaussianBrenierMatrix A B)).sub contDiff_const
  have hgrad₀_eq : ∇ φ₀ = ∇ (gaussianBrenierPotential A B) := by
    ext x
    dsimp only [φ₀]
    rw [gradient, fderiv_sub_const]
    rfl
  have hgrad₀_cont : Continuous (∇ φ₀) := by
    have heq : ∇ φ₀ = fun x ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ)
        (gaussianBrenierMatrix A B) x := by
      ext x; rw [hgrad₀_eq, gradient_gaussianBrenierPotential, Matrix.toEuclideanCLM_apply]
    rw [heq]
    exact (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (gaussianBrenierMatrix A B)).continuous
  have hφ₀_int : Integrable (gaussianBrenierPotential A B) μ := by
    rw [gaussianBrenierPotential_def]
    exact integrable_quadratic_gaussian (S := A) (gaussianBrenierMatrix A B)
  have hφ₀_mean : ∫ x : E, φ₀ x ∂μ = 0 := by
    dsimp only [φ₀]
    rw [integral_sub hφ₀_int (integrable_const m₀), integral_const, probReal_univ, one_smul,
      sub_self]
  have hφ₀_opt : TauCeti.IsKantorovichOptimalTransportMap (quadraticCost E) μ ν (∇ φ₀) := by
    rw [hgrad₀_eq, quadraticCost_def]
    exact gaussianBrenierPotential_isOptimal hA hB
  have hφ_cd : ∀ ε > 0, ContDiff ℝ ∞ (φ ε) := fun ε _ ↦ by
    rw [show φ ε = fun x ↦
        (1 / 2 : ℝ) * ⟪x, (gaussianEntropicMatrix A B ε).toEuclideanLin x⟫_ℝ - mε ε from rfl]
    exact (contDiff_quadratic (gaussianEntropicMatrix A B ε)).sub contDiff_const
  have hφ_int : ∀ ε > 0, Integrable (gaussianEntropicPotential A B ε) μ := fun ε _ ↦ by
    rw [gaussianEntropicPotential_def]
    exact integrable_quadratic_gaussian (S := A) (gaussianEntropicMatrix A B ε)
  have hφ_mean : ∀ ε > 0, ∫ x : E, φ ε x ∂μ = 0 := fun ε hε ↦ by
    dsimp only [φ]
    rw [integral_sub (hφ_int ε hε) (integrable_const (mε ε)), integral_const, probReal_univ,
      one_smul, sub_self]
  have hφ_pair : ∀ ε > 0, IsEntropicPotentialPair ε μ ν (φ ε) (ψ ε) := fun ε hε ↦ by
    obtain ⟨_, _, hpair, _⟩ :=
      gaussianEntropicPotential_isEntropicPotentialPair_and_schroedinger hA hB hε
    obtain ⟨hμp, hνp, _, hφm, hψm, hφi, hψi, hπ⟩ :=
      (isEntropicPotentialPair_iff ε μ ν _ _).mp hpair
    rw [isEntropicPotentialPair_iff]
    refine ⟨hμp, hνp, hε, hφm.sub measurable_const, hψm.add measurable_const,
      hφi.sub (integrable_const _), hψi.add (integrable_const _), ?_⟩
    convert hπ using 3 with z
    congr 2; simp only [φ, ψ, mε]; ring
  obtain ⟨C_grad, hC_grad, hgrad_bd⟩ :=
    main_theorem_gradients hA1 hA2 hgrad₀_cont hφ₀_opt
      (fun ε hε ↦ (hφ_cd ε hε).continuous) hφ_pair hK
  obtain ⟨C_pot, hC_pot, hpot_bd⟩ :=
    main_theorem_potentials hA1 hA2 (hφ₀_cd.differentiable (by norm_num)) hgrad₀_cont
      hφ₀_mean hφ₀_opt (fun ε hε ↦ (hφ_cd ε hε).continuous) hφ_mean hφ_pair hK
  refine ⟨C_grad, hC_grad, C_pot, hC_pot, fun ε hε x hxK ↦ ?_⟩
  have hg := hgrad_bd ε hε x hxK
  have hp := hpot_bd ε hε x hxK
  rw [finrank_euclideanSpace_fin] at hg hp
  exact ⟨hg, hp⟩

end Papers.arxiv_2502_00084

end

end
