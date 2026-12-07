module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Fabiana Camattari, Sabrina Guastavino,
   Francesco Marchetti, and Emma Perracchione, "Feature Understanding and Sparsity Enhancement
   via 2-Layered kernel machines (2L-FUSE)", arXiv:2509.07806 (v1),
   https://arxiv.org/abs/2509.07806v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode, Section 5). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md. -/

public import TauCeti.Analysis.Matrix.EuclideanLin

/-!
# Core Definitions for Two-Layered Kernel Machines and 2L-FUSE

Core definitions, definitional unfolding lemmas (`_def`), and minimal `@[simp, grind =]`
application / membership lemmas for two-layered kernel machines and spectral feature reduction
(2L-FUSE) on `EuclideanSpace ℝ (Fin d)`. Algebraic identities and theorems live in
`Papers.arxiv_2509_07806.KernelOps`.

## Source correspondence

`MainArXive.tex` (`arXiv:2509.07806v1`):
* Section 2 (lines 233–269): `isotropicKernel`, `kernelCollocMatrix`,
  `nodalCoeffs`, `nodalInterpolant`.
* Section 3 (lines 296–326): `shapeMatrix`, `twoLayeredKernel`,
  `pullbackKernel`.
* Subsection 3.2 & Remark 3.1 (lines 380–430): `spectralFeatureMap`,
  `reducedFeatureMap`, `truncatedShapeMatrix`, `coordPrefixProj`.
* Remark 3.2 (lines 434–440): `ridgeMatrix`, `ridgeCoeffs`,
  `smoothedData`, `ridgePredictor`.
* Section 4 (lines 454–473): `unitCube`, `rmse`, `rmsre`,
  `syntheticTargetF1`, `syntheticTargetF2`.

## Formalization Notes

None.
-/

public section
noncomputable section
namespace Papers.arxiv_2509_07806

open Matrix Set
open scoped BigOperators Matrix

/-! ### 1. Isotropic and Two-Layered Mahalanobis Kernels -/

section Kernels
variable {d : ℕ}

/-- Isotropic radial kernel $\kappa_\varepsilon(x, z) = \phi(\varepsilon \|x - z\|_2)$ on
`EuclideanSpace ℝ (Fin d)`. -/
def isotropicKernel (ϕ : ℝ → ℝ) (ε : ℝ) (x z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ϕ (ε * ‖x - z‖)
theorem isotropicKernel_def (ϕ : ℝ → ℝ) (ε : ℝ) (x z : EuclideanSpace ℝ (Fin d)) :
    isotropicKernel ϕ ε x z = ϕ (ε * ‖x - z‖) := by rfl

/-- The $d \times d$ symmetric shape matrix $\mathsf{\Theta} = \mathsf{\Sigma}^{\intercal}
\mathsf{\Sigma}$ induced by a weight matrix $S \in \mathbb{R}^{d \times d}$. -/
def shapeMatrix (S : Matrix (Fin d) (Fin d) ℝ) : Matrix (Fin d) (Fin d) ℝ := Sᵀ * S
theorem shapeMatrix_def (S : Matrix (Fin d) (Fin d) ℝ) : shapeMatrix S = Sᵀ * S := by rfl

/-- Two-layered Mahalanobis radial kernel
$\kappa_S(x, z) = \phi\bigl(\sqrt{(x - z)^{\intercal} S^{\intercal} S (x - z)}\bigr)$. -/
def twoLayeredKernel (ϕ : ℝ → ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ϕ (Real.sqrt (dotProduct (x.ofLp - z.ofLp) (shapeMatrix S *ᵥ (x.ofLp - z.ofLp))))
theorem twoLayeredKernel_def (ϕ : ℝ → ℝ) (S : Matrix (Fin d) (Fin d) ℝ)
    (x z : EuclideanSpace ℝ (Fin d)) :
    twoLayeredKernel ϕ S x z =
      ϕ (Real.sqrt (dotProduct (x.ofLp - z.ofLp) (shapeMatrix S *ᵥ (x.ofLp - z.ofLp)))) := by
  rfl

/-- Pullback $\kappa_S(x, z) = \kappa(S x, S z)$ along `Matrix.toEuclideanLin S`. -/
def pullbackKernel (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (x z : EuclideanSpace ℝ (Fin d)) : ℝ :=
  κ (Matrix.toEuclideanLin S x) (Matrix.toEuclideanLin S z)
theorem pullbackKernel_def (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) → ℝ)
    (S : Matrix (Fin d) (Fin d) ℝ) (x z : EuclideanSpace ℝ (Fin d)) :
    pullbackKernel κ S x z = κ (Matrix.toEuclideanLin S x) (Matrix.toEuclideanLin S z) := by rfl

end Kernels

/-! ### 2. Nodal Collocation and Tikhonov / Ridge Operators -/

section CollocAndRidge

/-- Kernel collocation (Gram) matrix $\mathsf{K}_{ij} = \kappa(x_i, x_j)$. -/
def kernelCollocMatrix {Ω ι : Type*} (κ : Ω → Ω → ℝ) (x : ι → Ω) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ κ (x i) (x j)
theorem kernelCollocMatrix_def {Ω ι : Type*} (κ : Ω → Ω → ℝ) (x : ι → Ω) :
    kernelCollocMatrix κ x = Matrix.of fun i j ↦ κ (x i) (x j) := by rfl
@[simp, grind =] theorem kernelCollocMatrix_apply {Ω ι : Type*} (κ : Ω → Ω → ℝ) (x : ι → Ω)
    (i j : ι) : kernelCollocMatrix κ x i j = κ (x i) (x j) := by rfl

/-- Nodal expansion coefficients $\boldsymbol{c} = \mathsf{K}^{-1} \boldsymbol{f}$. -/
def nodalCoeffs {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : Ω → Ω → ℝ) (x : ι → Ω) (fVec : ι → ℝ) : ι → ℝ :=
  (kernelCollocMatrix κ x)⁻¹ *ᵥ fVec
theorem nodalCoeffs_def {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : Ω → Ω → ℝ) (x : ι → Ω) (fVec : ι → ℝ) :
    nodalCoeffs κ x fVec = (kernelCollocMatrix κ x)⁻¹ *ᵥ fVec := by rfl

/-- Nodal kernel interpolant $s(z) = \sum_i c_i \kappa(z, x_i)$. -/
def nodalInterpolant {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : Ω → Ω → ℝ) (x : ι → Ω) (fVec : ι → ℝ) (z : Ω) : ℝ :=
  ∑ i : ι, nodalCoeffs κ x fVec i * κ z (x i)
theorem nodalInterpolant_def {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : Ω → Ω → ℝ) (x : ι → Ω) (fVec : ι → ℝ) (z : Ω) :
    nodalInterpolant κ x fVec z = ∑ i : ι, nodalCoeffs κ x fVec i * κ z (x i) := by rfl

/-- Tikhonov / ridge-shifted matrix $\mathsf{K} + \lambda \mathsf{I}$. -/
def ridgeMatrix {ι : Type*} [DecidableEq ι] (K : Matrix ι ι ℝ) (reg : ℝ) : Matrix ι ι ℝ :=
  K + reg • (1 : Matrix ι ι ℝ)
theorem ridgeMatrix_def {ι : Type*} [DecidableEq ι] (K : Matrix ι ι ℝ) (reg : ℝ) :
    ridgeMatrix K reg = K + reg • (1 : Matrix ι ι ℝ) := by rfl
theorem ridgeMatrix_apply {ι : Type*} [DecidableEq ι] (K : Matrix ι ι ℝ) (reg : ℝ) (i j : ι) :
    ridgeMatrix K reg i j = K i j + reg * (1 : Matrix ι ι ℝ) i j := by rfl

/-- Ridge / Tikhonov coefficient vector $\boldsymbol{c}_\lambda = (\mathsf{K} + \lambda
\mathsf{I})^{-1} \boldsymbol{f}$. -/
def ridgeCoeffs {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : Ω → Ω → ℝ) (x : ι → Ω) (reg : ℝ) (fVec : ι → ℝ) : ι → ℝ :=
  (ridgeMatrix (kernelCollocMatrix κ x) reg)⁻¹ *ᵥ fVec
theorem ridgeCoeffs_def {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : Ω → Ω → ℝ) (x : ι → Ω) (reg : ℝ) (fVec : ι → ℝ) :
    ridgeCoeffs κ x reg fVec = (ridgeMatrix (kernelCollocMatrix κ x) reg)⁻¹ *ᵥ fVec := by rfl

/-- Smoothed target vector $\hat{\boldsymbol{f}} = (\mathsf{K} + \lambda \mathsf{I})^{-1}
\mathsf{K} \boldsymbol{f}$. -/
def smoothedData {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : Ω → Ω → ℝ) (x : ι → Ω) (reg : ℝ) (fVec : ι → ℝ) : ι → ℝ :=
  (ridgeMatrix (kernelCollocMatrix κ x) reg)⁻¹ *ᵥ (kernelCollocMatrix κ x *ᵥ fVec)
theorem smoothedData_def {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : Ω → Ω → ℝ) (x : ι → Ω) (reg : ℝ) (fVec : ι → ℝ) :
    smoothedData κ x reg fVec =
      (ridgeMatrix (kernelCollocMatrix κ x) reg)⁻¹ *ᵥ (kernelCollocMatrix κ x *ᵥ fVec) := by rfl

/-- Kernel ridge / Tikhonov predictor $s_\lambda(z) = \sum_i c_{\lambda,i} \kappa(z, x_i)$. -/
def ridgePredictor {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : Ω → Ω → ℝ) (x : ι → Ω) (reg : ℝ) (fVec : ι → ℝ) (z : Ω) : ℝ :=
  ∑ i : ι, ridgeCoeffs κ x reg fVec i * κ z (x i)
theorem ridgePredictor_def {Ω ι : Type*} [Fintype ι] [DecidableEq ι]
    (κ : Ω → Ω → ℝ) (x : ι → Ω) (reg : ℝ) (fVec : ι → ℝ) (z : Ω) :
    ridgePredictor κ x reg fVec z = ∑ i : ι, ridgeCoeffs κ x reg fVec i * κ z (x i) := by rfl

end CollocAndRidge

/-! ### 3. Spectral Feature Maps, Truncated Shape Matrix, and Coordinate Projection -/

section SpectralFeatures
variable {d p : ℕ}

/-- Full spectral feature map $\bar{x}_k = \sqrt{\lambda_k} \sum_{j=1}^d V_{jk} x_j$. -/
def spectralFeatureMap (V : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 (fun k : Fin d ↦ Real.sqrt (lam k) * ∑ j : Fin d, V j k * x j)
theorem spectralFeatureMap_def (V : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    spectralFeatureMap V lam x =
      WithLp.toLp 2 (fun k : Fin d ↦ Real.sqrt (lam k) * ∑ j : Fin d, V j k * x j) := by rfl
@[simp, grind =] theorem spectralFeatureMap_apply (V : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) (k : Fin d) :
    spectralFeatureMap V lam x k = Real.sqrt (lam k) * ∑ j : Fin d, V j k * x j := by rfl

/-- Reduced 2L-FUSE feature map retaining the first `p ≤ d` eigen-directions. -/
def reducedFeatureMap (hp : p ≤ d) (V : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun k : Fin p ↦
    Real.sqrt (lam (Fin.castLE hp k)) * ∑ j : Fin d, V j (Fin.castLE hp k) * x j)
theorem reducedFeatureMap_def (hp : p ≤ d) (V : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ)
    (x : EuclideanSpace ℝ (Fin d)) :
    reducedFeatureMap hp V lam x =
      WithLp.toLp 2 (fun k : Fin p ↦
        Real.sqrt (lam (Fin.castLE hp k)) * ∑ j : Fin d, V j (Fin.castLE hp k) * x j) := by rfl
@[simp, grind =] theorem reducedFeatureMap_apply (hp : p ≤ d) (V : Matrix (Fin d) (Fin d) ℝ)
    (lam : Fin d → ℝ) (x : EuclideanSpace ℝ (Fin d)) (k : Fin p) :
    reducedFeatureMap hp V lam x k =
      Real.sqrt (lam (Fin.castLE hp k)) * ∑ j : Fin d, V j (Fin.castLE hp k) * x j := by rfl

/-- Rank-`p` spectrally truncated shape matrix retaining eigenvalues at indices `k.1 < p`. -/
def truncatedShapeMatrix (p : ℕ) (V : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ) :
    Matrix (Fin d) (Fin d) ℝ :=
  V * Matrix.diagonal (fun k : Fin d ↦ if k.1 < p then lam k else 0) * Vᵀ
theorem truncatedShapeMatrix_def (p : ℕ) (V : Matrix (Fin d) (Fin d) ℝ) (lam : Fin d → ℝ) :
    truncatedShapeMatrix p V lam =
      V * Matrix.diagonal (fun k : Fin d ↦ if k.1 < p then lam k else 0) * Vᵀ := by rfl

/-- Prefix coordinate projection retaining the first `p ≤ d` coordinates. -/
def coordPrefixProj (hp : p ≤ d) (x : EuclideanSpace ℝ (Fin d)) : EuclideanSpace ℝ (Fin p) :=
  WithLp.toLp 2 (fun k : Fin p ↦ x (Fin.castLE hp k))
theorem coordPrefixProj_def (hp : p ≤ d) (x : EuclideanSpace ℝ (Fin d)) :
    coordPrefixProj hp x = WithLp.toLp 2 (fun k : Fin p ↦ x (Fin.castLE hp k)) := by rfl
@[simp, grind =] theorem coordPrefixProj_apply (hp : p ≤ d) (x : EuclideanSpace ℝ (Fin d))
    (k : Fin p) : coordPrefixProj hp x k = x (Fin.castLE hp k) := by rfl

end SpectralFeatures

/-! ### 4. Unit-Cube Domain, Error Metrics, and Synthetic Benchmark Functions -/

section DomainAndBenchmarks

/-- The $d$-dimensional closed unit cube $[0, 1]^d \subseteq \mathbb{R}^d$. -/
def unitCube (d : ℕ) : Set (EuclideanSpace ℝ (Fin d)) :=
  {x | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1}
theorem unitCube_def (d : ℕ) :
    unitCube d = {x : EuclideanSpace ℝ (Fin d) | ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1} := by rfl
@[simp, grind =] theorem mem_unitCube_iff {d : ℕ} {x : EuclideanSpace ℝ (Fin d)} :
    x ∈ unitCube d ↔ ∀ i : Fin d, x i ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-- Root Mean Square Error $\mathrm{RMSE}(F, \hat{F})$ on `Fin n → ℝ`. -/
def rmse {n : ℕ} (F Fhat : Fin n → ℝ) : ℝ :=
  Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (F i - Fhat i) ^ 2)
theorem rmse_def {n : ℕ} (F Fhat : Fin n → ℝ) :
    rmse F Fhat = Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, (F i - Fhat i) ^ 2) := by rfl

/-- Root Mean Square Relative Error $\mathrm{RMSRE}(F, \hat{F})$ on `Fin n → ℝ`. -/
def rmsre {n : ℕ} (F Fhat : Fin n → ℝ) : ℝ :=
  Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, ((F i - Fhat i) / F i) ^ 2)
theorem rmsre_def {n : ℕ} (F Fhat : Fin n → ℝ) :
    rmsre F Fhat = Real.sqrt ((n : ℝ)⁻¹ * ∑ i : Fin n, ((F i - Fhat i) / F i) ^ 2) := by rfl

/-- First synthetic benchmark target $f_1(x) = \exp\bigl(-\sum_{j=1}^6 (x_j - 1/2)^2\bigr)$ on
`EuclideanSpace ℝ (Fin 35)`. -/
def syntheticTargetF1 (x : EuclideanSpace ℝ (Fin 35)) : ℝ :=
  Real.exp (-∑ j : Fin 6, (x (Fin.castLE (by decide) j) - (1 / 2 : ℝ)) ^ 2)
theorem syntheticTargetF1_def (x : EuclideanSpace ℝ (Fin 35)) :
    syntheticTargetF1 x =
      Real.exp (-∑ j : Fin 6, (x (Fin.castLE (by decide) j) - (1 / 2 : ℝ)) ^ 2) := by rfl

/-- Second synthetic benchmark target family $f_2^\alpha(x)$ on `EuclideanSpace ℝ (Fin 15)`
parameterized by $\alpha \in \mathbb{Z}$. -/
def syntheticTargetF2 (α : ℤ) (x : EuclideanSpace ℝ (Fin 15)) : ℝ :=
  Real.exp ((x 0) ^ 2) + Real.exp (x 1) + 3 * x 2 + Real.cos (x 3 * x 4) + 4 * (x 5) ^ 2 +
    (10 : ℝ) ^ α * (Real.log (x 6 + 2) + Real.log (x 7 + 2)) +
    (10 : ℝ) ^ (-8 : ℤ) * ∑ k : Fin 7, x ⟨k.1 + 8, by omega⟩
theorem syntheticTargetF2_def (α : ℤ) (x : EuclideanSpace ℝ (Fin 15)) :
    syntheticTargetF2 α x =
      Real.exp ((x 0) ^ 2) + Real.exp (x 1) + 3 * x 2 + Real.cos (x 3 * x 4) + 4 * (x 5) ^ 2 +
        (10 : ℝ) ^ α * (Real.log (x 6 + 2) + Real.log (x 7 + 2)) +
        (10 : ℝ) ^ (-8 : ℤ) * ∑ k : Fin 7, x ⟨k.1 + 8, by omega⟩ := by rfl

end DomainAndBenchmarks
end Papers.arxiv_2509_07806
