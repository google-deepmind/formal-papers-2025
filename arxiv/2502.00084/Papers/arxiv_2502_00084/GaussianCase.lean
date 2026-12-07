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
public import TauCeti.Analysis.Matrix.GeometricMean
public import TauCeti.MeasureTheory.OptimalTransport.Brenier
public import TauCeti.Probability.Distributions.Gaussian.Affine

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Probability.Distributions.Gaussian.Fernique
import TauCeti.Analysis.Convex.Hessian
import TauCeti.Analysis.Matrix.L2OpNorm
import TauCeti.Analysis.Matrix.Spectrum
import TauCeti.Analysis.Matrix.Sqrt

/-!
# Gaussian Entropic Optimal Transport and $O(\varepsilon)$ Uniform Gradient Rate

This module formalizes the explicit Gaussian case of quadratic Euclidean optimal transport and its
entropic regularization from Pablo López-Rivera, *"A uniform rate of convergence for the entropic
potentials in the quadratic Euclidean setting"* (`arXiv:2502.00084`), Proposition 1.1 and Section 4.

For centered non-degenerate Gaussian measures $\mu = \mathcal{N}(0, A)$ and
$\nu = \mathcal{N}(0, B)$ on $\mathbb{R}^d$ with positive-definite covariance matrices
$A, B \succ 0$, the quadratic Brenier potential $\varphi_0$ and the entropic potential
$\varphi_\varepsilon$ ($\varepsilon > 0$) are explicit quadratic forms whose gradients are linear
maps:
* $\nabla \varphi_0(x) = A^{-1/2}(A^{1/2} B A^{1/2})^{1/2} A^{-1/2} x$;
* $\nabla \varphi_\varepsilon(x) = \bigl(A^{-1/2}(A^{1/2} B A^{1/2} + \tfrac{\varepsilon^2}{4}
  I_d)^{1/2} A^{-1/2} - \tfrac{\varepsilon}{2} A^{-1}\bigr) x$.

Using the spectral decomposition of positive-definite matrices instead of an external Fréchet
derivative expansion of the matrix square root, we establish the perturbation bound
$$\|(S + \delta I_d)^{1/2} - S^{1/2}\|_{\mathrm{op}}
  \le \frac{\delta}{2} \|S^{-1}\|_{\mathrm{op}}^{1/2}
    + \frac{\delta^2}{2} \|S^{-1}\|_{\mathrm{op}}^{3/2}$$
for $S \succ 0$ and $\delta > 0$, and deduce the uniform $O(\varepsilon)$ convergence rate on
closed Euclidean balls $K = \overline{\mathrm{B}}(0, R)$:
$$\sup_{x \in K} |\nabla \varphi_\varepsilon(x) - \nabla \varphi_0(x)|
  \le R \varepsilon \frac{\|A^{-1}\|_{\mathrm{op}}}{2}
    \left(\varepsilon \frac{\|(A^{1/2} B A^{1/2})^{-1}\|_{\mathrm{op}}^{1/2}}{4}
      + \varepsilon^3 \frac{\|(A^{1/2} B A^{1/2})^{-1}\|_{\mathrm{op}}^{3/2}}{16} + 1\right).$$

## Main declarations

* `Papers.arxiv_2502_00084.gaussianBrenierMatrix`,
  `Papers.arxiv_2502_00084.gaussianBrenierPotential`: the closed-form quadratic Brenier matrix
  and potential for $\mathcal{N}(0, A) \to \mathcal{N}(0, B)$.
* `Papers.arxiv_2502_00084.gaussianEntropicMatrix`,
  `Papers.arxiv_2502_00084.gaussianEntropicPotential`: the closed-form entropic Brenier matrix
  and potential at regularization scale $\varepsilon$.
* `Papers.arxiv_2502_00084.gradient_gaussianBrenierPotential`,
  `Papers.arxiv_2502_00084.gradient_gaussianEntropicPotential`: exact linear gradient formulas.
* `Papers.arxiv_2502_00084.gaussianBrenierPotential_isOptimal`: optimality of
  $\nabla \varphi_0$ as a quadratic Kantorovich optimal transport map from $\mathcal{N}(0, A)$ to
  $\mathcal{N}(0, B)$.
* `Papers.arxiv_2502_00084.opNorm_sqrt_add_smul_one_sub_sqrt_le`: $\ell^2$ operator-norm
  perturbation bound for $(S + \delta I_d)^{1/2} - S^{1/2}$ when $S \succ 0$ and $\delta > 0$.
* `Papers.arxiv_2502_00084.gaussian_entropic_gradient_uniform_rate`: the $O(\varepsilon)$ uniform
  gradient error bound on $\overline{\mathrm{B}}(0, R)$.

## Source correspondence

* `main.tex`:
  * Section 4, display equations for $\nabla \varphi_0$ and $\nabla \varphi_\varepsilon$:
    `gaussianBrenierMatrix`, `gaussianBrenierPotential`, `gaussianEntropicMatrix`,
    `gaussianEntropicPotential`, `gradient_gaussianBrenierPotential`,
    `gradient_gaussianEntropicPotential`, and `gaussianBrenierPotential_isOptimal`.
  * Section 4, matrix square root perturbation step: `opNorm_sqrt_add_smul_one_sub_sqrt_le` and
    `opNorm_inv_sqrt_mul_mul_inv_sqrt_le`.
  * Proposition 1.1 and Section 4: `gaussian_entropic_gradient_uniform_rate`.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Ring Set TauCeti
open scoped Gradient InnerProductSpace Matrix MatrixOrder Matrix.Norms.L2Operator

namespace Papers.arxiv_2502_00084

/-! ### 1. Gaussian Brenier and Entropic Potentials -/

/-- The symmetric linear transport matrix $A^{-1/2}(A^{1/2} B A^{1/2})^{1/2} A^{-1/2}$ mapping
$\mathcal{N}(0, A)$ to $\mathcal{N}(0, B)$ under quadratic cost. -/
@[expose] def gaussianBrenierMatrix {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (CFC.sqrt A)⁻¹ * CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A) * (CFC.sqrt A)⁻¹

/-- Unfolding lemma for `gaussianBrenierMatrix`. -/
theorem gaussianBrenierMatrix_def {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    gaussianBrenierMatrix A B =
      (CFC.sqrt A)⁻¹ * CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A) * (CFC.sqrt A)⁻¹ :=
  rfl

/-- For positive-definite `A`, `gaussianBrenierMatrix A B` equals the matrix geometric mean
`A⁻¹ʳ # B`. -/
theorem gaussianBrenierMatrix_eq_geometricMean {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.PosDef) (B : Matrix (Fin d) (Fin d) ℝ) :
    gaussianBrenierMatrix A B = geometricMean A⁻¹ʳ B :=
  (hA.geometricMean_ringInverse_eq_sqrt_mul_mul_sqrt (T := B)).symm

/-- The quadratic Brenier potential
$\varphi_0(x) = \frac{1}{2} \langle x, T_0 x \rangle$ between $\mathcal{N}(0, A)$ and
$\mathcal{N}(0, B)$. -/
@[expose] def gaussianBrenierPotential {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, (gaussianBrenierMatrix A B).toEuclideanLin x⟫_ℝ

/-- Unfolding lemma for `gaussianBrenierPotential`. -/
theorem gaussianBrenierPotential_def {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    gaussianBrenierPotential A B = fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * ⟪x, (gaussianBrenierMatrix A B).toEuclideanLin x⟫_ℝ :=
  rfl

/-- Pointwise evaluation of `gaussianBrenierPotential`. -/
@[simp]
theorem gaussianBrenierPotential_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianBrenierPotential A B x =
      (1 / 2 : ℝ) * ⟪x, (gaussianBrenierMatrix A B).toEuclideanLin x⟫_ℝ :=
  rfl

/-- The symmetric matrix
$T_\varepsilon = A^{-1/2}(A^{1/2} B A^{1/2} + \tfrac{\varepsilon^2}{4} I_d)^{1/2} A^{-1/2}
- \tfrac{\varepsilon}{2} A^{-1}$ defining the gradient of the entropic Brenier potential between
$\mathcal{N}(0, A)$ and $\mathcal{N}(0, B)$ at regularization $\varepsilon$. -/
@[expose] def gaussianEntropicMatrix {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  (CFC.sqrt A)⁻¹ *
    CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A + (ε ^ 2 / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)) *
    (CFC.sqrt A)⁻¹ - (ε / 2) • A⁻¹

/-- Unfolding lemma for `gaussianEntropicMatrix`. -/
theorem gaussianEntropicMatrix_def {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    gaussianEntropicMatrix A B ε =
      (CFC.sqrt A)⁻¹ *
        CFC.sqrt (CFC.sqrt A * B * CFC.sqrt A + (ε ^ 2 / 4) • (1 : Matrix (Fin d) (Fin d) ℝ)) *
        (CFC.sqrt A)⁻¹ - (ε / 2) • A⁻¹ :=
  rfl

/-- At $\varepsilon = 0$, `gaussianEntropicMatrix A B 0` reduces to `gaussianBrenierMatrix A B`. -/
@[simp]
theorem gaussianEntropicMatrix_zero {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    gaussianEntropicMatrix A B 0 = gaussianBrenierMatrix A B := by
  simp [gaussianEntropicMatrix_def, gaussianBrenierMatrix_def]

/-- The quadratic entropic Brenier potential
$\varphi_\varepsilon(x) = \frac{1}{2} \langle x, T_\varepsilon x \rangle$ between
$\mathcal{N}(0, A)$ and $\mathcal{N}(0, B)$. -/
@[expose] def gaussianEntropicPotential {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  (1 / 2 : ℝ) * ⟪x, (gaussianEntropicMatrix A B ε).toEuclideanLin x⟫_ℝ

/-- Unfolding lemma for `gaussianEntropicPotential`. -/
theorem gaussianEntropicPotential_def {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    gaussianEntropicPotential A B ε = fun x : EuclideanSpace ℝ (Fin d) ↦
      (1 / 2 : ℝ) * ⟪x, (gaussianEntropicMatrix A B ε).toEuclideanLin x⟫_ℝ :=
  rfl

/-- Pointwise evaluation of `gaussianEntropicPotential`. -/
@[simp]
theorem gaussianEntropicPotential_apply {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    gaussianEntropicPotential A B ε x =
      (1 / 2 : ℝ) * ⟪x, (gaussianEntropicMatrix A B ε).toEuclideanLin x⟫_ℝ :=
  rfl

/-- At $\varepsilon = 0$, `gaussianEntropicPotential A B 0` reduces to
`gaussianBrenierPotential A B`. -/
@[simp]
theorem gaussianEntropicPotential_zero {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    gaussianEntropicPotential A B 0 = gaussianBrenierPotential A B := by
  ext x
  simp

/-! ### 2. Symmetry and Gradients of Quadratic Potentials -/

private lemma isHermitian_cfcSqrt {d : ℕ} (M : Matrix (Fin d) (Fin d) ℝ) :
    (CFC.sqrt M).IsHermitian :=
  (Matrix.nonneg_iff_posSemidef.mp (CFC.sqrt_nonneg M)).isHermitian

private lemma isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt {d : ℕ}
    (A X : Matrix (Fin d) (Fin d) ℝ) (hX : X.IsHermitian) :
    ((CFC.sqrt A)⁻¹ * X * (CFC.sqrt A)⁻¹).IsHermitian := by
  have hR : ((CFC.sqrt A)⁻¹).IsHermitian := (isHermitian_cfcSqrt A).inv
  simpa only [hR.eq] using Matrix.isHermitian_conjTranspose_mul_mul (CFC.sqrt A)⁻¹ hX

/-- The Gaussian Brenier matrix is symmetric (Hermitian). -/
theorem isHermitian_gaussianBrenierMatrix {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ) :
    (gaussianBrenierMatrix A B).IsHermitian :=
  isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt A _ (isHermitian_cfcSqrt _)

/-- The Gaussian entropic matrix is symmetric (Hermitian) when `A` is Hermitian. -/
theorem isHermitian_gaussianEntropicMatrix {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsHermitian) (B : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ) :
    (gaussianEntropicMatrix A B ε).IsHermitian := by
  refine (isHermitian_inv_cfcSqrt_mul_mul_inv_cfcSqrt A _ (isHermitian_cfcSqrt _)).sub ?_
  ext i j
  simp only [Matrix.conjTranspose_apply, Matrix.smul_apply, smul_eq_mul, star_trivial]
  exact congrArg (fun x ↦ ε / 2 * x) (by simpa only [star_trivial] using hA.inv.apply i j)

private lemma hasGradientAt_half_inner_toEuclideanLin {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (x : EuclideanSpace ℝ (Fin d)) :
    HasGradientAt (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ⟪y, M.toEuclideanLin y⟫_ℝ)
      (M.toEuclideanLin x) x := by
  rw [hasGradientAt_iff_hasFDerivAt]
  let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M
  have hinner := (hasFDerivAt_id x).inner ℝ T.hasFDerivAt
  have hfn : (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ⟪y, M.toEuclideanLin y⟫_ℝ) =
      fun y ↦ (1 / 2 : ℝ) * ⟪id y, T y⟫_ℝ := by
    ext y
    simp [T]
  rw [hfn]
  refine (hinner.const_mul (1 / 2 : ℝ)).congr_fderiv ?_
  ext v
  have hsymm : ⟪x, M.toEuclideanLin v⟫_ℝ = ⟪v, M.toEuclideanLin x⟫_ℝ := by
    rw [real_inner_comm]
    exact Matrix.isSymmetric_toEuclideanLin_iff.mpr hM v x
  simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.prod_apply,
    ContinuousLinearMap.id_apply, id_eq, fderivInnerCLM_apply,
    InnerProductSpace.toDual_apply_apply, smul_eq_mul, T, Matrix.toEuclideanCLM_apply]
  rw [hsymm, real_inner_comm (y := v)]
  ring

private lemma differentiableAt_half_inner_toEuclideanLin {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (x : EuclideanSpace ℝ (Fin d)) :
    DifferentiableAt ℝ
      (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ⟪y, M.toEuclideanLin y⟫_ℝ) x :=
  (hasGradientAt_half_inner_toEuclideanLin hM x).differentiableAt

private lemma gradient_half_inner_toEuclideanLin {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ⟪y, M.toEuclideanLin y⟫_ℝ) x =
      M.toEuclideanLin x :=
  (hasGradientAt_half_inner_toEuclideanLin hM x).gradient

private lemma hasFDerivAt_gradient_half_inner_toEuclideanLin {d : ℕ}
    {M : Matrix (Fin d) (Fin d) ℝ} (hM : M.IsHermitian) (x : EuclideanSpace ℝ (Fin d)) :
    HasFDerivAt (∇ fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ⟪y, M.toEuclideanLin y⟫_ℝ)
      (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M) x := by
  have hgrad : (∇ fun y : EuclideanSpace ℝ (Fin d) ↦ (1 / 2 : ℝ) * ⟪y, M.toEuclideanLin y⟫_ℝ) =
      fun y ↦ Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M y := by
    ext y
    rw [gradient_half_inner_toEuclideanLin hM y, Matrix.toEuclideanCLM_apply]
  rw [hgrad]
  exact (Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) M).hasFDerivAt

/-- The gradient of the Gaussian Brenier potential is the linear map of
`gaussianBrenierMatrix A B`. -/
@[simp]
theorem gradient_gaussianBrenierPotential {d : ℕ} (A B : Matrix (Fin d) (Fin d) ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (gaussianBrenierPotential A B) x = (gaussianBrenierMatrix A B).toEuclideanLin x :=
  gradient_half_inner_toEuclideanLin (isHermitian_gaussianBrenierMatrix A B) x

/-- The gradient of the Gaussian entropic potential is the linear map of
`gaussianEntropicMatrix A B ε` when `A` is symmetric. -/
@[simp]
theorem gradient_gaussianEntropicPotential {d : ℕ} {A : Matrix (Fin d) (Fin d) ℝ}
    (hA : A.IsSymm) (B : Matrix (Fin d) (Fin d) ℝ) (ε : ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    ∇ (gaussianEntropicPotential A B ε) x = (gaussianEntropicMatrix A B ε).toEuclideanLin x :=
  gradient_half_inner_toEuclideanLin
    (isHermitian_gaussianEntropicMatrix (Matrix.isHermitian_iff_isSymm.mpr hA) B ε) x

/-! ### 3. Brenier Optimality of the Gaussian Potential -/

/-- The Gaussian Brenier matrix `T₀` satisfies `T₀ * A * T₀ᵀ = B` whenever `A` is positive
definite and `B` is positive semidefinite. -/
theorem gaussianBrenierMatrix_mul_mul_transpose {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (hB : B.PosSemidef) :
    gaussianBrenierMatrix A B * A * (gaussianBrenierMatrix A B)ᵀ = B := by
  rw [gaussianBrenierMatrix_eq_geometricMean hA B, ← Matrix.conjTranspose_eq_transpose_of_trivial]
  exact hA.mul_mul_conjTranspose_geometricMean hB

/-- The Gaussian Brenier matrix `T₀` is positive semidefinite whenever `A` is positive definite
and `B` is positive semidefinite. -/
theorem posSemidef_gaussianBrenierMatrix {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) :
    (gaussianBrenierMatrix A B).PosSemidef := by
  rw [gaussianBrenierMatrix_eq_geometricMean hA B]
  exact Matrix.nonneg_iff_posSemidef.mp (geometricMean_nonneg _ _)

/-- Pushing forward `multivariateGaussian 0 A` along `∇ (gaussianBrenierPotential A B)` yields
`multivariateGaussian 0 B`. -/
theorem map_gradient_gaussianBrenierPotential {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (hB : B.PosSemidef) :
    (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) A).map
        (∇ (gaussianBrenierPotential A B)) =
      multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) B := by
  have hgrad : (∇ (gaussianBrenierPotential A B)) = fun x : EuclideanSpace ℝ (Fin d) ↦
      (gaussianBrenierMatrix A B).toEuclideanLin x + 0 := by
    ext x
    simp
  rw [hgrad, TauCeti.Probability.map_affine_multivariateGaussian 0 hA.posSemidef
    (gaussianBrenierMatrix A B) 0, map_zero, add_zero,
    gaussianBrenierMatrix_mul_mul_transpose hA hB]

/-- The Gaussian Brenier potential is convex on `EuclideanSpace ℝ (Fin d)` when `A` is positive
definite. -/
theorem convexOn_gaussianBrenierPotential {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (B : Matrix (Fin d) (Fin d) ℝ) :
    ConvexOn ℝ univ (gaussianBrenierPotential A B) := by
  have hpsd := posSemidef_gaussianBrenierMatrix (B := B) hA
  have hherm := isHermitian_gaussianBrenierMatrix A B
  refine TauCeti.convexOn_of_hasFDerivAt_gradient convex_univ isOpen_univ
    (fun x _ ↦ differentiableAt_half_inner_toEuclideanLin hherm x)
    (fun x _ ↦ hasFDerivAt_gradient_half_inner_toEuclideanLin hherm x)
    (fun x _ v ↦ ?_)
  simp only [Matrix.toEuclideanCLM_apply, EuclideanSpace.inner_eq_star_dotProduct,
    Matrix.toLpLin_apply, star_trivial]
  exact hpsd.dotProduct_mulVec_nonneg v.ofLp

/-- `∇ (gaussianBrenierPotential A B)` is a Kantorovich optimal transport map for the quadratic
cost `‖x - y‖ ^ 2 / 2` from `multivariateGaussian 0 A` to `multivariateGaussian 0 B`. -/
theorem gaussianBrenierPotential_isOptimal {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    IsKantorovichOptimalTransportMap
      (fun z : EuclideanSpace ℝ (Fin d) × EuclideanSpace ℝ (Fin d) ↦
        ENNReal.ofReal (‖z.1 - z.2‖ ^ 2 / 2))
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) A)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) B)
      (∇ (gaussianBrenierPotential A B)) := by
  let u : EuclideanSpace ℝ (Fin d) → EReal := fun x ↦ (gaussianBrenierPotential A B x : EReal)
  have hu_toReal : (fun x ↦ (u x).toReal) = gaussianBrenierPotential A B :=
    funext fun x ↦ EReal.toReal_coe _
  have hconv_univ := convexOn_gaussianBrenierPotential hA B
  have hconv : Convex ℝ {p : EuclideanSpace ℝ (Fin d) × ℝ | u p.1 ≤ p.2} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, u, EReal.coe_le_coe_iff] at hp hq ⊢
    calc gaussianBrenierPotential A B (a • p.1 + b • q.1)
        ≤ a • gaussianBrenierPotential A B p.1 + b • gaussianBrenierPotential A B q.1 :=
          hconv_univ.2 trivial trivial ha hb hab
      _ ≤ a * p.2 + b * q.2 := by
          simp only [smul_eq_mul]
          gcongr
  have hmeas : Measurable (∇ fun x ↦ (u x).toReal) := by
    rw [hu_toReal]
    let T : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
      Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) (gaussianBrenierMatrix A B)
    have hlin : (∇ (gaussianBrenierPotential A B)) = T := by
      ext x
      simp [T]
    rw [hlin]
    exact T.continuous.measurable
  have hlaw : HasLaw (∇ fun x ↦ (u x).toReal)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) B)
      (multivariateGaussian (0 : EuclideanSpace ℝ (Fin d)) A) := by
    refine ⟨hmeas.aemeasurable, ?_⟩
    rw [hu_toReal]
    exact map_gradient_gaussianBrenierPotential hA hB.posSemidef
  have hgrad_eq : (∇ fun x ↦ (u x).toReal) = ∇ (gaussianBrenierPotential A B) := by
    rw [hu_toReal]
  rw [← hgrad_eq]
  exact isKantorovichOptimalTransportMap_gradient
    IsGaussian.memLp_two_id IsGaussian.memLp_two_id hconv
    (fun _ ↦ EReal.coe_ne_bot _)
    (Filter.Eventually.of_forall fun x ↦ ⟨EReal.coe_ne_top _,
      differentiableAt_half_inner_toEuclideanLin (isHermitian_gaussianBrenierMatrix A B) x⟩)
    hlaw

/-! ### 4. Spectral Matrix Square Root Perturbation and Sandwich Bounds -/

private lemma l2_opNorm_unitary_conj {d : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℝ) (X : Matrix (Fin d) (Fin d) ℝ) :
    ‖(U : Matrix (Fin d) (Fin d) ℝ) * X * star (U : Matrix (Fin d) (Fin d) ℝ)‖ = ‖X‖ := by
  rcases isEmpty_or_nonempty (Fin d) with hempty | hne
  · have : Subsingleton (Matrix (Fin d) (Fin d) ℝ) := inferInstance
    rw [Subsingleton.elim ((U : Matrix (Fin d) (Fin d) ℝ) * X * star _) X]
  · have hU_star : star (U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ) = 1 :=
      Unitary.coe_star_mul_self U
    have hU_norm : ‖(U : Matrix (Fin d) (Fin d) ℝ)‖ = 1 := by
      have h1 : ‖star (U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ)‖ =
          ‖(U : Matrix (Fin d) (Fin d) ℝ)‖ * ‖(U : Matrix (Fin d) (Fin d) ℝ)‖ :=
        CStarRing.norm_star_mul_self
      rw [hU_star, norm_one] at h1
      nlinarith [norm_nonneg (U : Matrix (Fin d) (Fin d) ℝ)]
    have hstar_norm : ‖star (U : Matrix (Fin d) (Fin d) ℝ)‖ = 1 := by
      rw [norm_star, hU_norm]
    refine le_antisymm ?_ ?_
    · calc ‖(U : Matrix (Fin d) (Fin d) ℝ) * X * star (U : Matrix (Fin d) (Fin d) ℝ)‖
          ≤ ‖(U : Matrix (Fin d) (Fin d) ℝ) * X‖ * ‖star (U : Matrix (Fin d) (Fin d) ℝ)‖ :=
            norm_mul_le _ _
        _ ≤ ‖(U : Matrix (Fin d) (Fin d) ℝ)‖ * ‖X‖ * ‖star (U : Matrix (Fin d) (Fin d) ℝ)‖ := by
            gcongr; exact norm_mul_le _ _
        _ = ‖X‖ := by rw [hU_norm, hstar_norm]; ring
    · have hrec : X = star (U : Matrix (Fin d) (Fin d) ℝ) *
          ((U : Matrix (Fin d) (Fin d) ℝ) * X * star (U : Matrix (Fin d) (Fin d) ℝ)) *
          (U : Matrix (Fin d) (Fin d) ℝ) := by
        simp only [← Matrix.mul_assoc, hU_star, Matrix.one_mul,
          Matrix.mul_assoc _ (star _) _, Matrix.mul_one]
      conv_lhs => rw [hrec]
      calc ‖star (U : Matrix (Fin d) (Fin d) ℝ) *
              ((U : Matrix (Fin d) (Fin d) ℝ) * X * star (U : Matrix (Fin d) (Fin d) ℝ)) *
              (U : Matrix (Fin d) (Fin d) ℝ)‖
          ≤ ‖star (U : Matrix (Fin d) (Fin d) ℝ) *
              ((U : Matrix (Fin d) (Fin d) ℝ) * X * star (U : Matrix (Fin d) (Fin d) ℝ))‖ *
              ‖(U : Matrix (Fin d) (Fin d) ℝ)‖ := norm_mul_le _ _
        _ ≤ ‖star (U : Matrix (Fin d) (Fin d) ℝ)‖ *
              ‖(U : Matrix (Fin d) (Fin d) ℝ) * X * star (U : Matrix (Fin d) (Fin d) ℝ)‖ *
              ‖(U : Matrix (Fin d) (Fin d) ℝ)‖ := by gcongr; exact norm_mul_le _ _
        _ = ‖(U : Matrix (Fin d) (Fin d) ℝ) * X * star (U : Matrix (Fin d) (Fin d) ℝ)‖ := by
              rw [hU_norm, hstar_norm]; ring

private lemma cfcSqrt_unitary_conj_diagonal {d : ℕ}
    (U : Matrix.unitaryGroup (Fin d) ℝ) {w : Fin d → ℝ} (hw : ∀ i, 0 ≤ w i) :
    CFC.sqrt ((U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal w *
        star (U : Matrix (Fin d) (Fin d) ℝ)) =
      (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun i ↦ Real.sqrt (w i)) *
        star (U : Matrix (Fin d) (Fin d) ℝ) := by
  let D : Matrix (Fin d) (Fin d) ℝ := Matrix.diagonal fun i ↦ Real.sqrt (w i)
  let Y : Matrix (Fin d) (Fin d) ℝ :=
    (U : Matrix (Fin d) (Fin d) ℝ) * D * star (U : Matrix (Fin d) (Fin d) ℝ)
  have hD_psd : D.PosSemidef := Matrix.PosSemidef.diagonal fun _ ↦ Real.sqrt_nonneg _
  have hY_psd : Y.PosSemidef := by
    simpa [Y, Matrix.star_eq_conjTranspose] using
      hD_psd.mul_mul_conjTranspose_same (U : Matrix (Fin d) (Fin d) ℝ)
  have hU_star : star (U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    Unitary.coe_star_mul_self U
  have hYY : Y * Y =
      (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal w * star (U : Matrix (Fin d) (Fin d) ℝ) := by
    have hDD : D * D = Matrix.diagonal w := by
      rw [Matrix.diagonal_mul_diagonal]
      congr 1
      ext i
      exact Real.mul_self_sqrt (hw i)
    calc Y * Y = (U : Matrix (Fin d) (Fin d) ℝ) * D *
            (star (U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ)) * D *
            star (U : Matrix (Fin d) (Fin d) ℝ) := by simp only [Y, Matrix.mul_assoc]
      _ = (U : Matrix (Fin d) (Fin d) ℝ) * (D * D) * star (U : Matrix (Fin d) (Fin d) ℝ) := by
            rw [hU_star]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal w *
            star (U : Matrix (Fin d) (Fin d) ℝ) := by rw [hDD]
  have hX_nonneg : 0 ≤ (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal w *
      star (U : Matrix (Fin d) (Fin d) ℝ) := by
    rw [← hYY]
    have hprod : Y * Y = Y * Yᴴ := by rw [hY_psd.isHermitian.eq]
    rw [hprod]
    exact (Matrix.posSemidef_self_mul_conjTranspose Y).nonneg
  exact (CFC.sqrt_eq_iff _ Y hX_nonneg hY_psd.nonneg).mpr hYY

private lemma real_sqrt_add_sub_sqrt_le {t δ : ℝ} (ht : 0 < t) (hδ : 0 ≤ δ) :
    0 ≤ Real.sqrt (t + δ) - Real.sqrt t ∧
      Real.sqrt (t + δ) - Real.sqrt t ≤ (δ / 2) * (t⁻¹) ^ (1 / 2 : ℝ) := by
  have hle : Real.sqrt t ≤ Real.sqrt (t + δ) := Real.sqrt_le_sqrt (by linarith)
  refine ⟨sub_nonneg.mpr hle, ?_⟩
  have hst : 0 < Real.sqrt t := Real.sqrt_pos.mpr ht
  have hsum_pos : 0 < Real.sqrt (t + δ) + Real.sqrt t := by linarith
  have hdiff :
      (Real.sqrt (t + δ) - Real.sqrt t) * (Real.sqrt (t + δ) + Real.sqrt t) = δ := by
    nlinarith [Real.sq_sqrt (by linarith : 0 ≤ t + δ), Real.sq_sqrt ht.le]
  have hquot : Real.sqrt (t + δ) - Real.sqrt t = δ / (Real.sqrt (t + δ) + Real.sqrt t) := by
    rw [eq_div_iff hsum_pos.ne', hdiff]
  rw [hquot, ← Real.sqrt_eq_rpow, Real.sqrt_inv]
  calc δ / (Real.sqrt (t + δ) + Real.sqrt t)
      ≤ δ / (2 * Real.sqrt t) := by gcongr; linarith
    _ = (δ / 2) * (Real.sqrt t)⁻¹ := by ring

/-- Operator-norm perturbation bound for the square root of a positive-definite matrix under a
positive scalar shift: for `S ≻ 0` and `0 < δ`,
`‖CFC.sqrt (S + δ • 1) - CFC.sqrt S‖ ≤ (δ / 2) * ‖S⁻¹‖ ^ (1 / 2) + (δ ^ 2 / 2) * ‖S⁻¹‖ ^ (3 / 2)`.
-/
theorem opNorm_sqrt_add_smul_one_sub_sqrt_le {d : ℕ}
    {S : Matrix (Fin d) (Fin d) ℝ} (hS : S.PosDef) {δ : ℝ} (hδ : 0 < δ) :
    ‖CFC.sqrt (S + δ • (1 : Matrix (Fin d) (Fin d) ℝ)) - CFC.sqrt S‖ ≤
      (δ / 2) * ‖S⁻¹‖ ^ (1 / 2 : ℝ) + (δ ^ 2 / 2) * ‖S⁻¹‖ ^ (3 / 2 : ℝ) := by
  let U : Matrix.unitaryGroup (Fin d) ℝ := hS.isHermitian.eigenvectorUnitary
  let μ : Fin d → ℝ := hS.isHermitian.eigenvalues
  have hS_spec : S = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal μ *
      star (U : Matrix (Fin d) (Fin d) ℝ) := by
    simpa [U, μ, Unitary.conjStarAlgAut_apply] using hS.isHermitian.spectral_theorem
  have hU_mul_star : (U : Matrix (Fin d) (Fin d) ℝ) * star (U : Matrix (Fin d) (Fin d) ℝ) = 1 :=
    Unitary.coe_mul_star_self U
  have hS_shift_spec : S + δ • (1 : Matrix (Fin d) (Fin d) ℝ) =
      (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun i ↦ μ i + δ) *
        star (U : Matrix (Fin d) (Fin d) ℝ) := by
    have hdiag : Matrix.diagonal (fun i ↦ μ i + δ) =
        Matrix.diagonal μ + δ • (1 : Matrix (Fin d) (Fin d) ℝ) := by
      ext i j
      by_cases hij : i = j <;> simp [hij]
    rw [hdiag, Matrix.mul_add, Matrix.add_mul, Matrix.mul_smul, Matrix.smul_mul,
      Matrix.mul_one, hU_mul_star, hS_spec]
  have hS_inv_spec : S⁻¹ = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun i ↦ (μ i)⁻¹) *
      star (U : Matrix (Fin d) (Fin d) ℝ) := by
    apply Matrix.inv_eq_right_inv
    have hU_star_mul : star (U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ) = 1 :=
      Unitary.coe_star_mul_self U
    calc S * ((U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal (fun i ↦ (μ i)⁻¹) *
            star (U : Matrix (Fin d) (Fin d) ℝ))
        = (U : Matrix (Fin d) (Fin d) ℝ) * Matrix.diagonal μ *
            (star (U : Matrix (Fin d) (Fin d) ℝ) * (U : Matrix (Fin d) (Fin d) ℝ)) *
            Matrix.diagonal (fun i ↦ (μ i)⁻¹) * star (U : Matrix (Fin d) (Fin d) ℝ) := by
          conv_lhs => rw [hS_spec]
          simp only [Matrix.mul_assoc]
      _ = (U : Matrix (Fin d) (Fin d) ℝ) *
            (Matrix.diagonal μ * Matrix.diagonal (fun i ↦ (μ i)⁻¹)) *
            star (U : Matrix (Fin d) (Fin d) ℝ) := by
          rw [hU_star_mul]; simp only [Matrix.mul_one, Matrix.mul_assoc]
      _ = 1 := by
          have hprod : Matrix.diagonal μ * Matrix.diagonal (fun i ↦ (μ i)⁻¹) = 1 := by
            rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
            congr 1
            ext i
            exact mul_inv_cancel₀ (hS.eigenvalues_pos i).ne'
          rw [hprod, Matrix.mul_one, hU_mul_star]
  have hsqrt_shift := cfcSqrt_unitary_conj_diagonal (w := fun i ↦ μ i + δ) U fun i ↦ by
    linarith [hS.eigenvalues_pos i]
  have hsqrt_S := cfcSqrt_unitary_conj_diagonal (w := μ) U fun i ↦ (hS.eigenvalues_pos i).le
  rw [← hS_shift_spec] at hsqrt_shift
  rw [← hS_spec] at hsqrt_S
  have hdiff_mat : CFC.sqrt (S + δ • (1 : Matrix (Fin d) (Fin d) ℝ)) - CFC.sqrt S =
      (U : Matrix (Fin d) (Fin d) ℝ) *
        Matrix.diagonal (fun i ↦ Real.sqrt (μ i + δ) - Real.sqrt (μ i)) *
        star (U : Matrix (Fin d) (Fin d) ℝ) := by
    rw [hsqrt_shift, hsqrt_S, ← Matrix.sub_mul, ← Matrix.mul_sub, ← Matrix.diagonal_sub]
  rw [hdiff_mat, l2_opNorm_unitary_conj, Matrix.l2_opNorm_diagonal]
  have hS_inv_norm : ‖S⁻¹‖ = ‖fun i ↦ (μ i)⁻¹‖ := by
    rw [hS_inv_spec, l2_opNorm_unitary_conj, Matrix.l2_opNorm_diagonal]
  have hrhs_nonneg : 0 ≤ (δ / 2) * ‖S⁻¹‖ ^ (1 / 2 : ℝ) + (δ ^ 2 / 2) * ‖S⁻¹‖ ^ (3 / 2 : ℝ) := by
    positivity
  rw [pi_norm_le_iff_of_nonneg hrhs_nonneg]
  intro i
  obtain ⟨h0, h1⟩ := real_sqrt_add_sub_sqrt_le (hS.eigenvalues_pos i) hδ.le
  rw [Real.norm_eq_abs, abs_of_nonneg h0]
  have hinv_le : (μ i)⁻¹ ≤ ‖S⁻¹‖ := by
    rw [hS_inv_norm]
    have hle := norm_le_pi_norm (fun j ↦ (μ j)⁻¹) i
    rwa [Real.norm_eq_abs, abs_of_nonneg (inv_nonneg.mpr (hS.eigenvalues_pos i).le)] at hle
  have hrpow_le : (μ i)⁻¹ ^ (1 / 2 : ℝ) ≤ ‖S⁻¹‖ ^ (1 / 2 : ℝ) :=
    Real.rpow_le_rpow (inv_nonneg.mpr (hS.eigenvalues_pos i).le) hinv_le (by norm_num)
  have hterm2_nonneg : 0 ≤ (δ ^ 2 / 2) * ‖S⁻¹‖ ^ (3 / 2 : ℝ) := by positivity
  calc Real.sqrt (μ i + δ) - Real.sqrt (μ i)
      ≤ (δ / 2) * (μ i)⁻¹ ^ (1 / 2 : ℝ) := h1
    _ ≤ (δ / 2) * ‖S⁻¹‖ ^ (1 / 2 : ℝ) := by gcongr
    _ ≤ (δ / 2) * ‖S⁻¹‖ ^ (1 / 2 : ℝ) + (δ ^ 2 / 2) * ‖S⁻¹‖ ^ (3 / 2 : ℝ) :=
          le_add_of_nonneg_right hterm2_nonneg

/-- Congruence by `(CFC.sqrt A)⁻¹` scales the $\ell^2$ operator norm by at most `‖A⁻¹‖` when
`A ≻ 0`. -/
theorem opNorm_inv_sqrt_mul_mul_inv_sqrt_le {d : ℕ}
    {A : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (X : Matrix (Fin d) (Fin d) ℝ) :
    ‖(CFC.sqrt A)⁻¹ * X * (CFC.sqrt A)⁻¹‖ ≤ ‖A⁻¹‖ * ‖X‖ := by
  let Rinv : Matrix (Fin d) (Fin d) ℝ := (CFC.sqrt A)⁻¹
  have hRinv_herm : Rinv.IsHermitian := (isHermitian_cfcSqrt A).inv
  have hRinv_sq : Rinv * Rinv = A⁻¹ := by
    have hsq : CFC.sqrt A * CFC.sqrt A = A := CFC.sqrt_mul_sqrt_self A hA.posSemidef.nonneg
    calc Rinv * Rinv = (CFC.sqrt A * CFC.sqrt A)⁻¹ := (Matrix.mul_inv_rev _ _).symm
      _ = A⁻¹ := by rw [hsq]
  have hnorm_sq : ‖Rinv‖ ^ 2 = ‖A⁻¹‖ := by
    have hcs : ‖star Rinv * Rinv‖ = ‖Rinv‖ * ‖Rinv‖ := CStarRing.norm_star_mul_self
    rw [Matrix.star_eq_conjTranspose, hRinv_herm.eq, hRinv_sq, ← sq] at hcs
    exact hcs.symm
  calc ‖Rinv * X * Rinv‖ ≤ ‖Rinv * X‖ * ‖Rinv‖ := norm_mul_le _ _
    _ ≤ ‖Rinv‖ * ‖X‖ * ‖Rinv‖ := by gcongr; exact norm_mul_le _ _
    _ = ‖Rinv‖ ^ 2 * ‖X‖ := by ring
    _ = ‖A⁻¹‖ * ‖X‖ := by rw [hnorm_sq]

/-- If `A` and `B` are positive definite, then `CFC.sqrt A * B * CFC.sqrt A` is positive
definite. -/
theorem posDef_sqrt_mul_mul_sqrt {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (hB : B.PosDef) :
    (CFC.sqrt A * B * CFC.sqrt A).PosDef := by
  have hunit : IsUnit (CFC.sqrt A) := hA.isStrictlyPositive.isUnit_cfcSqrt A
  have hR : (CFC.sqrt A).IsHermitian := isHermitian_cfcSqrt A
  have hpos := (Matrix.IsUnit.posDef_star_left_conjugate_iff hunit).2 hB
  simpa only [Matrix.star_eq_conjTranspose, hR.eq] using hpos

/-! ### 5. Uniform $O(\varepsilon)$ Gradient Convergence Rate on Compact Balls -/

/-- **Uniform $O(\varepsilon)$ Gaussian entropic gradient convergence rate**: For centered
non-degenerate Gaussian measures $\mathcal{N}(0, A)$ and $\mathcal{N}(0, B)$ with $A, B \succ 0$,
on the closed Euclidean ball $K = \overline{\mathrm{B}}(0, R)$ ($R > 0$), the uniform gradient error
between the entropic potential $\varphi_\varepsilon$ ($\varepsilon > 0$) and the Brenier
potential $\varphi_0$ satisfies
$$\sup_{x \in K} \|\nabla \varphi_\varepsilon(x) - \nabla \varphi_0(x)\|
  \le R \varepsilon \frac{\|A^{-1}\|_{\mathrm{op}}}{2}
    \left(\varepsilon \frac{\|(A^{1/2} B A^{1/2})^{-1}\|_{\mathrm{op}}^{1/2}}{4}
      + \varepsilon^3 \frac{\|(A^{1/2} B A^{1/2})^{-1}\|_{\mathrm{op}}^{3/2}}{16} + 1\right).$$ -/
theorem gaussian_entropic_gradient_uniform_rate {d : ℕ}
    {A B : Matrix (Fin d) (Fin d) ℝ} (hA : A.PosDef) (hB : B.PosDef)
    {R : ℝ} (hR : 0 < R) {ε : ℝ} (hε : 0 < ε) :
    sSup ((fun x ↦ ‖∇ (gaussianEntropicPotential A B ε) x -
      ∇ (gaussianBrenierPotential A B) x‖) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R) ≤
      R * ε * (‖A⁻¹‖ / 2) *
        (ε * ‖(CFC.sqrt A * B * CFC.sqrt A)⁻¹‖ ^ (1 / 2 : ℝ) / 4 +
          ε ^ 3 * ‖(CFC.sqrt A * B * CFC.sqrt A)⁻¹‖ ^ (3 / 2 : ℝ) / 16 + 1) := by
  let S : Matrix (Fin d) (Fin d) ℝ := CFC.sqrt A * B * CFC.sqrt A
  let δ : ℝ := ε ^ 2 / 4
  let D : Matrix (Fin d) (Fin d) ℝ :=
    gaussianEntropicMatrix A B ε - gaussianBrenierMatrix A B
  have hS : S.PosDef := posDef_sqrt_mul_mul_sqrt hA hB
  have hδ : 0 < δ := by positivity
  have hD_norm : ‖D‖ ≤ ε * (‖A⁻¹‖ / 2) *
      (ε * ‖S⁻¹‖ ^ (1 / 2 : ℝ) / 4 + ε ^ 3 * ‖S⁻¹‖ ^ (3 / 2 : ℝ) / 16 + 1) := by
    have hD_eq : D = (CFC.sqrt A)⁻¹ * (CFC.sqrt (S + δ • 1) - CFC.sqrt S) * (CFC.sqrt A)⁻¹ -
        (ε / 2) • A⁻¹ := by
      simp only [D, S, δ, gaussianEntropicMatrix_def, gaussianBrenierMatrix_def,
        Matrix.mul_sub, Matrix.sub_mul]
      abel
    have hsqrt_bound := opNorm_sqrt_add_smul_one_sub_sqrt_le hS hδ
    have hsmul_norm : ‖(ε / 2) • A⁻¹‖ = (ε / 2) * ‖A⁻¹‖ := by
      rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity)]
    calc ‖D‖
        ≤ ‖(CFC.sqrt A)⁻¹ * (CFC.sqrt (S + δ • 1) - CFC.sqrt S) * (CFC.sqrt A)⁻¹‖ +
            ‖(ε / 2) • A⁻¹‖ := by rw [hD_eq]; exact norm_sub_le _ _
      _ ≤ ‖A⁻¹‖ * ‖CFC.sqrt (S + δ • 1) - CFC.sqrt S‖ + (ε / 2) * ‖A⁻¹‖ := by
            rw [hsmul_norm]
            gcongr
            exact opNorm_inv_sqrt_mul_mul_inv_sqrt_le hA _
      _ ≤ ‖A⁻¹‖ * ((δ / 2) * ‖S⁻¹‖ ^ (1 / 2 : ℝ) + (δ ^ 2 / 2) * ‖S⁻¹‖ ^ (3 / 2 : ℝ)) +
            (ε / 2) * ‖A⁻¹‖ := by gcongr
      _ = ε * (‖A⁻¹‖ / 2) *
            (ε * ‖S⁻¹‖ ^ (1 / 2 : ℝ) / 4 + ε ^ 3 * ‖S⁻¹‖ ^ (3 / 2 : ℝ) / 16 + 1) := by
            simp only [δ]
            ring
  have hne : ((fun x ↦ ‖∇ (gaussianEntropicPotential A B ε) x -
      ∇ (gaussianBrenierPotential A B) x‖) ''
        Metric.closedBall (0 : EuclideanSpace ℝ (Fin d)) R).Nonempty :=
    ⟨_, ⟨0, Metric.mem_closedBall_self hR.le, rfl⟩⟩
  refine csSup_le hne ?_
  rintro _ ⟨x, hx, rfl⟩
  have hxR : ‖x‖ ≤ R := by simpa [dist_zero_right] using hx
  let DCLM : EuclideanSpace ℝ (Fin d) →L[ℝ] EuclideanSpace ℝ (Fin d) :=
    Matrix.toEuclideanCLM (n := Fin d) (𝕜 := ℝ) D
  have hgrad_diff : ∇ (gaussianEntropicPotential A B ε) x -
      ∇ (gaussianBrenierPotential A B) x = D.toEuclideanLin x := by
    rw [gradient_gaussianEntropicPotential (Matrix.isHermitian_iff_isSymm.mp hA.isHermitian) B ε x,
      gradient_gaussianBrenierPotential A B x, ← Matrix.toEuclideanCLM_apply,
      ← Matrix.toEuclideanCLM_apply, ← sub_apply, ← map_sub]
    rfl
  calc ‖∇ (gaussianEntropicPotential A B ε) x - ∇ (gaussianBrenierPotential A B) x‖
      = ‖D.toEuclideanLin x‖ := by rw [hgrad_diff]
    _ ≤ ‖D‖ * ‖x‖ := by
          rw [← Matrix.toEuclideanCLM_apply]
          simpa only [DCLM, Matrix.l2_opNorm_toEuclideanCLM] using DCLM.le_opNorm x
    _ ≤ (ε * (‖A⁻¹‖ / 2) *
          (ε * ‖S⁻¹‖ ^ (1 / 2 : ℝ) / 4 + ε ^ 3 * ‖S⁻¹‖ ^ (3 / 2 : ℝ) / 16 + 1)) * R := by
          gcongr
    _ = R * ε * (‖A⁻¹‖ / 2) *
          (ε * ‖S⁻¹‖ ^ (1 / 2 : ℝ) / 4 + ε ^ 3 * ‖S⁻¹‖ ^ (3 / 2 : ℝ) / 16 + 1) := by
          ring

end Papers.arxiv_2502_00084
