module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Alejandro N Diaz, Shane A McQuarrie, John T
   Tencer, Patrick J Blonigan, "Interpretable and flexible non-intrusive reduced-order models
   using reproducing kernel Hilbert spaces", arXiv:2506.10224 (v1),
   https://arxiv.org/abs/2506.10224, DOI: https://doi.org/10.1016/j.cma.2026.118734. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2506_10224.Defs
public import Papers.arxiv_2506_10224.KernelInterpolation

/-!
# Scenario-Specific Kernel Selection and Input Normalization (Section 2.3)

This module formalizes Section 2.3 of Diaz, McQuarrie, Tencer,
and Blonigan (`arXiv:2506.10224v1`) under standard Lean axioms:

1. **Radial basis function (RBF) kernels (`\label{eq:rbf_kernel}`, Table 1)**:
   - `rbfKernel`, `rbfEvalVec`, `rbfInterpolantEval`, and the five Table 1 generator profiles
     (`gaussianRbfProfile`, `basicMaternRbfProfile`, `invQuadraticRbfProfile`,
     `invMultiquadricRbfProfile`, `thinPlateSplineRbfProfile`).
   - Strict positive definiteness of Gaussian and basic Matérn RBF kernels on any real inner-product
     space (`isStrictlyPosDefKernel_rbfKernel_gaussianRbfProfile`,
     `isStrictlyPosDefKernel_rbfKernel_basicMaternRbfProfile`).
2. **Feature map and hybrid kernels**:
   - `featureDataMatrix`, `featureMapKernel`, `featureMapCoeffMatrix`, positive semidefiniteness for
     $G \succeq 0$ (`posSemidef_featureMapKernel`), and compressed online evaluation
     $s_v^\gamma(x) = C \phi(x)$ (`featureMapKernel_interpolant_eval`).
   - Linear-quadratic feature map evaluation using `linQuadFeatureMap` from
     `Papers.arxiv_2506_10224.Defs` (`fromCols_mulVec_linQuadFeatureMap`).
   - Hybrid feature-map + RBF kernels (`hybridKernel`), strict positive definiteness
     (`isStrictlyPosDefKernel_hybridKernel`), and online decomposition
     (`hybridKernel_interpolant_eval`).
3. **Input normalization into $[0, 1]$ (Remark 2.1)**:
   - Pullback kernels (`normalizedKernel`), preservation of PSD and strict PD properties.
   - Coordinatewise min-max normalization (`minMaxNormalize`, `rowMin`, `rowMax`, `rowRange`),
     range containment in $[0, 1]$ (`minMaxNormalize_mem_Icc`,
     `minMaxNormalize_rowMin_rowRange_mem_Icc`) with exact attainment of $0$ and $1$, and scaled
     identity feature weighting (`normalizedFeatureWeightMatrix`).
4. **Concrete non-vacuity witness**: `gaussian_rkhs_vector_representer_witness`.

## Main declarations

- `Papers.arxiv_2506_10224.rbfKernel`, `Papers.arxiv_2506_10224.rbfEvalVec`,
  `Papers.arxiv_2506_10224.rbfInterpolantEval`, `Papers.arxiv_2506_10224.gaussianRbfProfile`,
  `Papers.arxiv_2506_10224.basicMaternRbfProfile`,
  `Papers.arxiv_2506_10224.invQuadraticRbfProfile`,
  `Papers.arxiv_2506_10224.invMultiquadricRbfProfile`,
  `Papers.arxiv_2506_10224.thinPlateSplineRbfProfile`,
  `Papers.arxiv_2506_10224.isStrictlyPosDefKernel_rbfKernel_gaussianRbfProfile`,
  `Papers.arxiv_2506_10224.isStrictlyPosDefKernel_rbfKernel_basicMaternRbfProfile`
- `Papers.arxiv_2506_10224.featureDataMatrix`, `Papers.arxiv_2506_10224.featureMapKernel`,
  `Papers.arxiv_2506_10224.featureMapCoeffMatrix`,
  `Papers.arxiv_2506_10224.posSemidef_featureMapKernel`,
  `Papers.arxiv_2506_10224.featureMapKernel_interpolant_eval`,
  `Papers.arxiv_2506_10224.fromCols_mulVec_linQuadFeatureMap`
- `Papers.arxiv_2506_10224.hybridKernel`,
  `Papers.arxiv_2506_10224.isStrictlyPosDefKernel_hybridKernel`,
  `Papers.arxiv_2506_10224.hybridKernel_interpolant_eval`
- `Papers.arxiv_2506_10224.normalizedKernel`, `Papers.arxiv_2506_10224.minMaxNormalize`,
  `Papers.arxiv_2506_10224.rowMin`, `Papers.arxiv_2506_10224.rowMax`,
  `Papers.arxiv_2506_10224.rowRange`, `Papers.arxiv_2506_10224.minMaxNormalize_mem_Icc`,
  `Papers.arxiv_2506_10224.minMaxNormalize_rowMin_rowRange_mem_Icc`,
  `Papers.arxiv_2506_10224.normalizedFeatureWeightMatrix`,
  `Papers.arxiv_2506_10224.gaussian_rkhs_vector_representer_witness`

## Source correspondence

- `main.tex`, Section 2.3 (`\label{sec:kernel_selection}`, Table 1 `\label{tbl:rbf_kernels}`,
  Remark 2.1
  `\label{remark:kernel_normalization}`).

## Formalization Notes

None.
-/

public section

open Matrix InnerProductSpace
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2506_10224

/-! ### 1. Radial Basis Function Kernels and Table 1 Profiles -/

section RbfKernels
variable {E m n_y : Type*} [SeminormedAddCommGroup E]

/-- A radial basis function (RBF) kernel $K(x, x') = \psi(\epsilon \|x - x'\|)$ with radial
generator $\psi : \mathbb{R} \to \mathbb{R}$ and shape parameter $\epsilon \in \mathbb{R}$. -/
def rbfKernel (ψ : ℝ → ℝ) (ε : ℝ) (x x' : E) : ℝ := ψ (ε * ‖x - x'‖)
theorem rbfKernel_def (ψ : ℝ → ℝ) (ε : ℝ) (x x' : E) :
    rbfKernel ψ ε x x' = ψ (ε * ‖x - x'‖) := by rfl
/-- Every RBF kernel `rbfKernel ψ ε` is symmetric. -/
theorem isSymmetricKernel_rbfKernel (ψ : ℝ → ℝ) (ε : ℝ) :
    IsSymmetricKernel (rbfKernel ψ ε (E := E)) := isSymmetricKernel_iff.mpr fun x x' ↦ by
  rw [rbfKernel_def, rbfKernel_def, norm_sub_rev]
@[simp, grind =] theorem rbfKernel_self (ψ : ℝ → ℝ) (ε : ℝ) (x : E) :
    rbfKernel ψ ε x x = ψ 0 := by simp [rbfKernel_def]

/-- The RBF evaluation vector
$\psi_\epsilon(x) = [\psi(\epsilon \|x_1 - x\|), \dots, \psi(\epsilon \|x_m - x\|)]^{\mathsf{T}}
\in \mathbb{R}^m$. -/
def rbfEvalVec (ψ : ℝ → ℝ) (ε : ℝ) (X : m → E) (x : E) : m → ℝ :=
  fun j ↦ ψ (ε * ‖X j - x‖)
theorem rbfEvalVec_def (ψ : ℝ → ℝ) (ε : ℝ) (X : m → E) (x : E) :
    rbfEvalVec ψ ε X x = fun j ↦ ψ (ε * ‖X j - x‖) := by rfl
@[simp, grind =] theorem rbfEvalVec_apply (ψ : ℝ → ℝ) (ε : ℝ) (X : m → E) (x : E) (j : m) :
    rbfEvalVec ψ ε X x j = rbfKernel ψ ε (X j) x := by rfl
/-- Online evaluation of an RBF kernel interpolant
$s_v^\gamma(x) = \Omega_{\mathrm{mat}}^{\mathsf{T}} \psi_\epsilon(x) \in \mathbb{R}^{n_y}$. -/
def rbfInterpolantEval [Fintype m] (Ω_mat : Matrix m n_y ℝ) (ψ : ℝ → ℝ) (ε : ℝ)
    (X : m → E) (x : E) : n_y → ℝ := Ω_matᵀ *ᵥ rbfEvalVec ψ ε X x
theorem rbfInterpolantEval_def [Fintype m] (Ω_mat : Matrix m n_y ℝ) (ψ : ℝ → ℝ) (ε : ℝ)
    (X : m → E) (x : E) :
    rbfInterpolantEval Ω_mat ψ ε X x = Ω_matᵀ *ᵥ rbfEvalVec ψ ε X x := by rfl

/-- Gaussian RBF kernel-generating profile $\psi(x) = \exp(-x^2)$. -/
noncomputable def gaussianRbfProfile (x : ℝ) : ℝ := Real.exp (-x ^ 2)
theorem gaussianRbfProfile_def (x : ℝ) : gaussianRbfProfile x = Real.exp (-x ^ 2) := by rfl
@[simp, grind =] theorem gaussianRbfProfile_zero : gaussianRbfProfile 0 = 1 := by
  simp [gaussianRbfProfile_def]
/-- Basic Matérn ($C^0$ / exponential) RBF kernel-generating profile $\psi(x) = \exp(-|x|)$,
agreeing with $\exp(-x)$ on $\mathbb{R}_{\ge 0}$. -/
noncomputable def basicMaternRbfProfile (x : ℝ) : ℝ := Real.exp (-|x|)
theorem basicMaternRbfProfile_def (x : ℝ) : basicMaternRbfProfile x = Real.exp (-|x|) := by rfl
@[simp, grind =] theorem basicMaternRbfProfile_zero : basicMaternRbfProfile 0 = 1 := by
  simp [basicMaternRbfProfile_def]
theorem basicMaternRbfProfile_of_nonneg {x : ℝ} (hx : 0 ≤ x) :
    basicMaternRbfProfile x = Real.exp (-x) := by
  rw [basicMaternRbfProfile_def, abs_of_nonneg hx]
/-- Inverse quadratic RBF kernel-generating profile $\psi(x) = (1 + x^2)^{-1}$. -/
noncomputable def invQuadraticRbfProfile (x : ℝ) : ℝ := (1 + x ^ 2)⁻¹
theorem invQuadraticRbfProfile_def (x : ℝ) : invQuadraticRbfProfile x = (1 + x ^ 2)⁻¹ := by rfl
@[simp, grind =] theorem invQuadraticRbfProfile_zero : invQuadraticRbfProfile 0 = 1 := by
  simp [invQuadraticRbfProfile_def]
theorem invQuadraticRbfProfile_pos (x : ℝ) : 0 < invQuadraticRbfProfile x := by
  rw [invQuadraticRbfProfile_def]; positivity
/-- Inverse multiquadric RBF kernel-generating profile $\psi(x) = (1 + x^2)^{-1/2}$. -/
noncomputable def invMultiquadricRbfProfile (x : ℝ) : ℝ := (Real.sqrt (1 + x ^ 2))⁻¹
theorem invMultiquadricRbfProfile_def (x : ℝ) :
    invMultiquadricRbfProfile x = (Real.sqrt (1 + x ^ 2))⁻¹ := by rfl
@[simp, grind =] theorem invMultiquadricRbfProfile_zero : invMultiquadricRbfProfile 0 = 1 := by
  simp [invMultiquadricRbfProfile_def]
theorem invMultiquadricRbfProfile_pos (x : ℝ) : 0 < invMultiquadricRbfProfile x := by
  rw [invMultiquadricRbfProfile_def]; positivity
/-- Thin plate spline RBF kernel-generating profile $\psi(x) = x^2 \log(x)$ (with Lean's standard
convention $\log 0 = 0$, so $\psi(0) = 0$). -/
noncomputable def thinPlateSplineRbfProfile (x : ℝ) : ℝ := x ^ 2 * Real.log x
theorem thinPlateSplineRbfProfile_def (x : ℝ) :
    thinPlateSplineRbfProfile x = x ^ 2 * Real.log x := by rfl
@[simp, grind =] theorem thinPlateSplineRbfProfile_zero : thinPlateSplineRbfProfile 0 = 0 := by
  simp [thinPlateSplineRbfProfile_def]
@[simp, grind =] theorem thinPlateSplineRbfProfile_one : thinPlateSplineRbfProfile 1 = 0 := by
  simp [thinPlateSplineRbfProfile_def]

/-- Bridge between `rbfKernel gaussianRbfProfile ε` and `RadialBasis.gaussianKernel (ε ^ 2)`. -/
theorem rbfKernel_gaussianRbfProfile_eq (ε : ℝ) (x x' : E) :
    rbfKernel gaussianRbfProfile ε x x' = RadialBasis.gaussianKernel (ε ^ 2) x x' := by
  rw [rbfKernel_def, gaussianRbfProfile_def, RadialBasis.gaussianKernel_def]
  congr 1; ring
/-- Bridge between `rbfKernel basicMaternRbfProfile ε` and `RadialBasis.maternC0Kernel ε` for
$\epsilon \ge 0$. -/
theorem rbfKernel_basicMaternRbfProfile_eq {ε : ℝ} (hε : 0 ≤ ε) (x x' : E) :
    rbfKernel basicMaternRbfProfile ε x x' = RadialBasis.maternC0Kernel ε x x' := by
  rw [rbfKernel_def, basicMaternRbfProfile_of_nonneg (mul_nonneg hε (norm_nonneg _)),
    RadialBasis.maternC0Kernel_def, RadialBasis.maternC0Profile_def]
/-- **Strict positive definiteness of the Gaussian RBF kernel** `rbfKernel gaussianRbfProfile ε`
for every $\epsilon > 0$ on any real inner-product space $V$. -/
theorem isStrictlyPosDefKernel_rbfKernel_gaussianRbfProfile {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ε : ℝ} (hε : 0 < ε) :
    Matrix.IsStrictlyPosDefKernel (rbfKernel gaussianRbfProfile ε (E := V)) := by
  have heq : rbfKernel gaussianRbfProfile ε (E := V) =
      RadialBasis.gaussianKernel (ε ^ 2) (E := V) :=
    funext fun x ↦ funext fun x' ↦ rbfKernel_gaussianRbfProfile_eq ε x x'
  rw [heq]; exact RadialBasis.isStrictlyPosDefKernel_gaussianKernel (sq_pos_of_pos hε)
/-- **Strict positive definiteness of the basic Matérn RBF kernel**
`rbfKernel basicMaternRbfProfile ε` for every $\epsilon > 0$ on any real inner-product space $V$. -/
theorem isStrictlyPosDefKernel_rbfKernel_basicMaternRbfProfile {V : Type*} [NormedAddCommGroup V]
    [InnerProductSpace ℝ V] {ε : ℝ} (hε : 0 < ε) :
    Matrix.IsStrictlyPosDefKernel (rbfKernel basicMaternRbfProfile ε (E := V)) := by
  have heq : rbfKernel basicMaternRbfProfile ε (E := V) =
      RadialBasis.maternC0Kernel ε (E := V) :=
    funext fun x ↦ funext fun x' ↦ rbfKernel_basicMaternRbfProfile_eq hε.le x x'
  rw [heq]; exact RadialBasis.isStrictlyPosDefKernel_maternC0Kernel hε
end RbfKernels

/-! ### 2. Feature Map Kernels -/

section FeatureMapKernels
variable {Ω m n_y n_φ : Type*}

/-- The feature data matrix $\phi(X) = [\phi(x_1) \cdots \phi(x_m)] \in
\mathbb{R}^{n_\phi \times m}$ for a sample configuration $X : m \to \Omega$. -/
def featureDataMatrix (φ : Ω → n_φ → ℝ) (X : m → Ω) : Matrix n_φ m ℝ :=
  Matrix.of fun i j ↦ φ (X j) i
theorem featureDataMatrix_def (φ : Ω → n_φ → ℝ) (X : m → Ω) :
    featureDataMatrix φ X = Matrix.of fun i j ↦ φ (X j) i := by rfl
@[simp, grind =] theorem featureDataMatrix_apply (φ : Ω → n_φ → ℝ) (X : m → Ω) (i : n_φ) (j : m) :
    featureDataMatrix φ X i j = φ (X j) i := by rfl

variable [Fintype n_φ]

/-- A feature map kernel $K(x, x') = \phi(x)^{\mathsf{T}} G \phi(x')$ induced by a feature map
$\phi : \Omega \to \mathbb{R}^{n_\phi}$ and weighting matrix
$G \in \mathbb{R}^{n_\phi \times n_\phi}$. -/
def featureMapKernel (φ : Ω → n_φ → ℝ) (G : Matrix n_φ n_φ ℝ) (x x' : Ω) : ℝ :=
  Matrix.qInner G (φ x) (φ x')
theorem featureMapKernel_def (φ : Ω → n_φ → ℝ) (G : Matrix n_φ n_φ ℝ) (x x' : Ω) :
    featureMapKernel φ G x x' = Matrix.qInner G (φ x) (φ x') := by rfl
/-- When $G$ is symmetric, `featureMapKernel φ G` is a symmetric kernel. -/
theorem isSymmetricKernel_featureMapKernel (φ : Ω → n_φ → ℝ) {G : Matrix n_φ n_φ ℝ}
    (hG : G.IsSymm) : IsSymmetricKernel (featureMapKernel φ G) :=
  isSymmetricKernel_iff.mpr fun x x' ↦ Matrix.qInner_symm hG (φ x) (φ x')
/-- When $G \succeq 0$ (`G.PosSemidef`), the feature map kernel `featureMapKernel φ G` is a
positive-semidefinite kernel (`Matrix.PosSemidef`). -/
theorem posSemidef_featureMapKernel (φ : Ω → n_φ → ℝ) {G : Matrix n_φ n_φ ℝ}
    (hG : G.PosSemidef) : Matrix.PosSemidef (featureMapKernel φ G) := by
  have hGsymm : G.IsSymm := by
    change Gᵀ = G
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hG.1
  refine ⟨Matrix.IsHermitian.ext fun x x' ↦ by
    simp [isSymmetricKernel_iff.mp (isSymmetricKernel_featureMapKernel φ hGsymm) x' x], fun v ↦ ?_⟩
  have hquad : (v.sum fun a va ↦ v.sum fun b vb ↦ star va * featureMapKernel φ G a b * vb) =
      Matrix.qNormSq G (fun i ↦ ∑ a ∈ v.support, v a * φ a i) := by
    change (∑ a ∈ v.support, ∑ b ∈ v.support, star (v a) * featureMapKernel φ G a b * v b) =
      Matrix.qNormSq G (fun i ↦ ∑ a ∈ v.support, v a * φ a i)
    rw [Matrix.qNormSq_def, Matrix.qInner_def]
    simp only [featureMapKernel_def, Matrix.qInner_def, star_trivial, dotProduct,
      Matrix.mulVec, Finset.sum_mul]
    simp only [Finset.mul_sum]
    simp only [Finset.sum_mul]
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    symm
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun b _ ↦ by ring
  rw [hquad]
  exact Matrix.qNormSq_nonneg hG _
/-- Gram factorization of the sample kernel matrix of a feature map kernel:
$K(X, X) = \phi(X)^{\mathsf{T}} G \phi(X)$. -/
theorem sampleKernelMatrix_featureMapKernel (φ : Ω → n_φ → ℝ) (G : Matrix n_φ n_φ ℝ)
    (X : m → Ω) :
    sampleKernelMatrix (featureMapKernel φ G) X =
      (featureDataMatrix φ X)ᵀ * G * featureDataMatrix φ X := by
  ext j k
  simp only [sampleKernelMatrix_apply, featureMapKernel_def, Matrix.qInner_def, dotProduct,
    Matrix.mulVec, Matrix.mul_apply, Matrix.transpose_apply, featureDataMatrix_apply,
    Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring
/-- Nodal evaluation vector factorization for a feature map kernel:
$K(X, x) = \phi(X)^{\mathsf{T}} G \phi(x)$. -/
theorem featureMapKernel_evalVec (φ : Ω → n_φ → ℝ) (G : Matrix n_φ n_φ ℝ) (X : m → Ω) (x : Ω) :
    (fun j ↦ featureMapKernel φ G (X j) x) = ((featureDataMatrix φ X)ᵀ * G) *ᵥ φ x := by
  ext j
  simp only [featureMapKernel_def, Matrix.qInner_def, dotProduct, Matrix.mulVec, Matrix.mul_apply,
    Matrix.transpose_apply, featureDataMatrix_apply, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun b _ ↦ Finset.sum_congr rfl fun a _ ↦ by ring

variable [Fintype m]

/-- The precomputed compressed feature operator matrix
$C = \Omega_{\mathrm{mat}}^{\mathsf{T}} \phi(X)^{\mathsf{T}} G \in \mathbb{R}^{n_y \times n_\phi}$
for online evaluation of a feature map kernel interpolant. -/
def featureMapCoeffMatrix (Ω_mat : Matrix m n_y ℝ) (φ : Ω → n_φ → ℝ) (X : m → Ω)
    (G : Matrix n_φ n_φ ℝ) : Matrix n_y n_φ ℝ :=
  Ω_matᵀ * (featureDataMatrix φ X)ᵀ * G
theorem featureMapCoeffMatrix_def (Ω_mat : Matrix m n_y ℝ) (φ : Ω → n_φ → ℝ) (X : m → Ω)
    (G : Matrix n_φ n_φ ℝ) :
    featureMapCoeffMatrix Ω_mat φ X G = Ω_matᵀ * (featureDataMatrix φ X)ᵀ * G := by rfl
/-- **Feature map kernel interpolant online evaluation factorization**:
$s_v^\gamma(x) = \Omega_{\mathrm{mat}}^{\mathsf{T}} K(X, x) = C \phi(x)$ with
$C = \Omega_{\mathrm{mat}}^{\mathsf{T}} \phi(X)^{\mathsf{T}} G$. -/
theorem featureMapKernel_interpolant_eval (Ω_mat : Matrix m n_y ℝ) (φ : Ω → n_φ → ℝ)
    (X : m → Ω) (G : Matrix n_φ n_φ ℝ) (x : Ω) :
    Ω_matᵀ *ᵥ (fun j ↦ featureMapKernel φ G (X j) x) =
      featureMapCoeffMatrix Ω_mat φ X G *ᵥ φ x := by
  rw [featureMapKernel_evalVec, Matrix.mulVec_mulVec, ← Matrix.mul_assoc,
    ← featureMapCoeffMatrix_def]

end FeatureMapKernels

/-! ### 3. Hybrid Feature-Map + RBF Kernels -/

section HybridKernels
variable {E m n_y n_φ : Type*} [SeminormedAddCommGroup E] [Fintype n_φ]

/-- A hybrid feature-map + RBF kernel
$K(x, x') = c_\phi \phi(x)^{\mathsf{T}} G \phi(x') + c_\psi \psi(\epsilon \|x - x'\|)$. -/
def hybridKernel (c_φ : ℝ) (φ : E → n_φ → ℝ) (G : Matrix n_φ n_φ ℝ)
    (c_ψ : ℝ) (ψ : ℝ → ℝ) (ε : ℝ) (x x' : E) : ℝ :=
  c_φ * featureMapKernel φ G x x' + c_ψ * rbfKernel ψ ε x x'
theorem hybridKernel_def (c_φ : ℝ) (φ : E → n_φ → ℝ) (G : Matrix n_φ n_φ ℝ)
    (c_ψ : ℝ) (ψ : ℝ → ℝ) (ε : ℝ) (x x' : E) :
    hybridKernel c_φ φ G c_ψ ψ ε x x' =
      c_φ * featureMapKernel φ G x x' + c_ψ * rbfKernel ψ ε x x' := by rfl
/-- When $G$ is symmetric, `hybridKernel c_φ φ G c_ψ ψ ε` is symmetric. -/
theorem isSymmetricKernel_hybridKernel (c_φ : ℝ) (φ : E → n_φ → ℝ) {G : Matrix n_φ n_φ ℝ}
    (hG : G.IsSymm) (c_ψ : ℝ) (ψ : ℝ → ℝ) (ε : ℝ) :
    IsSymmetricKernel (hybridKernel c_φ φ G c_ψ ψ ε) := isSymmetricKernel_iff.mpr fun x x' ↦ by
  rw [hybridKernel_def, hybridKernel_def,
    isSymmetricKernel_iff.mp (isSymmetricKernel_featureMapKernel φ hG) x x',
    isSymmetricKernel_iff.mp (isSymmetricKernel_rbfKernel ψ ε) x x']
/-- **Strict positive definiteness of a hybrid kernel**: if $c_\phi \ge 0$, $G \succeq 0$,
$c_\psi > 0$, and the RBF component `rbfKernel ψ ε` is strictly positive definite, then
`hybridKernel c_φ φ G c_ψ ψ ε` is strictly positive definite. -/
theorem isStrictlyPosDefKernel_hybridKernel {c_φ : ℝ} (hc_φ : 0 ≤ c_φ) (φ : E → n_φ → ℝ)
    {G : Matrix n_φ n_φ ℝ} (hG : G.PosSemidef) {c_ψ : ℝ} (hc_ψ : 0 < c_ψ)
    {ψ : ℝ → ℝ} {ε : ℝ} (hψ : Matrix.IsStrictlyPosDefKernel (rbfKernel ψ ε (E := E))) :
    Matrix.IsStrictlyPosDefKernel (hybridKernel c_φ φ G c_ψ ψ ε) := by
  have hGsymm : G.IsSymm := by
    change Gᵀ = G
    simpa only [IsHermitian, conjTranspose_eq_transpose_of_trivial] using hG.1
  rw [Matrix.isStrictlyPosDefKernel_iff]
  refine ⟨isSymmetricKernel_iff.mp (isSymmetricKernel_hybridKernel c_φ φ hGsymm c_ψ ψ ε),
    fun N X hX c hc ↦ ?_⟩
  have hsplit :
      (∑ j, ∑ k, c j * c k * hybridKernel c_φ φ G c_ψ ψ ε (X j) (X k)) =
        c_φ * (∑ j, ∑ k, c j * c k * featureMapKernel φ G (X j) (X k)) +
          c_ψ * (∑ j, ∑ k, c j * c k * rbfKernel ψ ε (X j) (X k)) := by
    simp only [hybridKernel_def, Finset.mul_sum]
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun k _ ↦ by ring
  have hfm_nn : 0 ≤ ∑ j, ∑ k, c j * c k * featureMapKernel φ G (X j) (X k) := by
    have hpsd := posSemidef_sampleKernelMatrix (posSemidef_featureMapKernel φ hG) X
    have hdot := hpsd.dotProduct_mulVec_nonneg c
    rwa [show star c ⬝ᵥ (sampleKernelMatrix (featureMapKernel φ G) X *ᵥ c) =
        ∑ j, ∑ k, c j * c k * featureMapKernel φ G (X j) (X k) by
      simp only [dotProduct, Matrix.mulVec, sampleKernelMatrix_apply, Pi.star_apply, star_trivial,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring] at hdot
  have hrbf_pos : 0 < ∑ j, ∑ k, c j * c k * rbfKernel ψ ε (X j) (X k) :=
    (Matrix.isStrictlyPosDefKernel_iff.mp hψ).2 N X hX c hc
  rw [hsplit]
  exact add_pos_of_nonneg_of_pos (mul_nonneg hc_φ hfm_nn) (mul_pos hc_ψ hrbf_pos)
/-- **Hybrid kernel interpolant online evaluation decomposition**:
$\Omega_{\mathrm{mat}}^{\mathsf{T}} K(X, x) = C \phi(x) + c_\psi \Omega_{\mathrm{mat}}^{\mathsf{T}}
\psi_\epsilon(x)$ where $C = c_\phi \Omega_{\mathrm{mat}}^{\mathsf{T}} \phi(X)^{\mathsf{T}} G$. -/
theorem hybridKernel_interpolant_eval [Fintype m] (Ω_mat : Matrix m n_y ℝ) (c_φ : ℝ)
    (φ : E → n_φ → ℝ) (G : Matrix n_φ n_φ ℝ) (c_ψ : ℝ) (ψ : ℝ → ℝ) (ε : ℝ)
    (X : m → E) (x : E) :
    Ω_matᵀ *ᵥ (fun j ↦ hybridKernel c_φ φ G c_ψ ψ ε (X j) x) =
      (c_φ • featureMapCoeffMatrix Ω_mat φ X G) *ᵥ φ x +
        c_ψ • (Ω_matᵀ *ᵥ rbfEvalVec ψ ε X x) := by
  have hvec : (fun j ↦ hybridKernel c_φ φ G c_ψ ψ ε (X j) x) =
      c_φ • (fun j ↦ featureMapKernel φ G (X j) x) + c_ψ • rbfEvalVec ψ ε X x := by
    ext j; simp [hybridKernel_def, rbfEvalVec_def, rbfKernel_def]
  rw [hvec, Matrix.mulVec_add, Matrix.mulVec_smul, Matrix.mulVec_smul,
    featureMapKernel_interpolant_eval, Matrix.smul_mulVec]
end HybridKernels

/-! ### 4. Input Normalization and Coordinate Scaling into $[0, 1]$ (Remark 2.1) -/

section InputNormalization
variable {Ω Ω' : Type*}

/-- The normalized pullback kernel $K_\nu(x, x') = K(\nu(x), \nu(x'))$ associated with a kernel
$K : \Omega \times \Omega \to \mathbb{R}$ and normalization map $\nu : \Omega' \to \Omega$. -/
def normalizedKernel (K : Ω → Ω → ℝ) (ν : Ω' → Ω) (x x' : Ω') : ℝ := K (ν x) (ν x')
theorem normalizedKernel_def (K : Ω → Ω → ℝ) (ν : Ω' → Ω) (x x' : Ω') :
    normalizedKernel K ν x x' = K (ν x) (ν x') := by rfl
/-- Pulling back a symmetric kernel along any map $\nu$ preserves symmetry. -/
theorem isSymmetricKernel_normalizedKernel {K : Ω → Ω → ℝ} (hK : IsSymmetricKernel K)
    (ν : Ω' → Ω) : IsSymmetricKernel (normalizedKernel K ν) :=
  isSymmetricKernel_iff.mpr fun x x' ↦ isSymmetricKernel_iff.mp hK (ν x) (ν x')
/-- Pulling back a positive-semidefinite kernel along any map $\nu$ yields a PSD kernel. -/
theorem posSemidef_normalizedKernel {K : Ω → Ω → ℝ} (hK : Matrix.PosSemidef K) (ν : Ω' → Ω) :
    Matrix.PosSemidef (normalizedKernel K ν) := hK.submatrix ν
/-- Pulling back a strictly positive-definite kernel along an injective normalization map $\nu$
yields a strictly positive-definite kernel. -/
theorem isStrictlyPosDefKernel_normalizedKernel {K : Ω → Ω → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel K) {ν : Ω' → Ω} (hν : Function.Injective ν) :
    Matrix.IsStrictlyPosDefKernel (normalizedKernel K ν) := hK.comp_injective hν

/-- Componentwise min-max input normalization
$\nu(x)_i = (x_i - \bar{x}_i) / \sigma_i$ corresponding to $\nu(x) = \Sigma^{-1}(x - \bar{x})$
with $\Sigma = \mathrm{diag}(\sigma)$. -/
noncomputable def minMaxNormalize {n_x : Type*} (x_bar σ : n_x → ℝ) (x : n_x → ℝ) : n_x → ℝ :=
  fun i ↦ (x i - x_bar i) / σ i
theorem minMaxNormalize_def {n_x : Type*} (x_bar σ x : n_x → ℝ) :
    minMaxNormalize x_bar σ x = fun i ↦ (x i - x_bar i) / σ i := by rfl
@[simp, grind =] theorem minMaxNormalize_apply {n_x : Type*} (x_bar σ x : n_x → ℝ) (i : n_x) :
    minMaxNormalize x_bar σ x i = (x i - x_bar i) / σ i := by rfl
/-- Representation of `minMaxNormalize` via the inverse-scale diagonal matrix
$\mathrm{diag}(\sigma^{-1}) (x - \bar{x})$. -/
theorem minMaxNormalize_eq_diagonal_inv_mulVec {n_x : Type*} [Fintype n_x] [DecidableEq n_x]
    (x_bar σ x : n_x → ℝ) :
    minMaxNormalize x_bar σ x = Matrix.diagonal (fun i ↦ (σ i)⁻¹) *ᵥ (x - x_bar) := by
  ext i; rw [minMaxNormalize_apply, Matrix.mulVec_diagonal, Pi.sub_apply, div_eq_inv_mul]
/-- When every scale parameter satisfies $\sigma_i \ne 0$, `minMaxNormalize x_bar σ` is
injective. -/
theorem injective_minMaxNormalize {n_x : Type*} {x_bar σ : n_x → ℝ} (hσ : ∀ i, σ i ≠ 0) :
    Function.Injective (minMaxNormalize x_bar σ) := fun x₁ x₂ h ↦ by
  ext i
  have hi : (x₁ i - x_bar i) / σ i = (x₂ i - x_bar i) / σ i := congr_fun h i
  have hmul : (x₁ i - x_bar i) / σ i * σ i = (x₂ i - x_bar i) / σ i * σ i :=
    congrArg (· * σ i) hi
  rw [div_mul_cancel₀ _ (hσ i), div_mul_cancel₀ _ (hσ i)] at hmul; linarith
/-- If $\bar{x}_i \le X_{i, j} \le \bar{x}_i + \sigma_i$ with $\sigma_i > 0$ (as when
$\bar{x}_i = \min_j X_{i, j}$ and $\sigma_i = \max_j X_{i, j} - \min_j X_{i, j} > 0$), then the
normalized coordinate `minMaxNormalize x_bar σ (X_{:, j}) i` lies in $[0, 1]$. -/
theorem minMaxNormalize_mem_Icc {n_x m : Type*} {x_bar σ : n_x → ℝ} {X : Matrix n_x m ℝ}
    {i : n_x} {j : m} (hσ : 0 < σ i) (hmin : x_bar i ≤ X i j)
    (hmax : X i j ≤ x_bar i + σ i) :
    minMaxNormalize x_bar σ (fun i' ↦ X i' j) i ∈ Set.Icc (0 : ℝ) 1 := by
  rw [minMaxNormalize_apply, Set.mem_Icc]
  exact ⟨div_nonneg (sub_nonneg.mpr hmin) hσ.le, (div_le_one hσ).mpr (by linarith)⟩

/-- Row-wise minimum $\bar{x}_i = \min_j X_{i, j}$ of a data matrix
$X \in \mathbb{R}^{n_x \times m}$ (Remark 2.1, Equation (2.13)). -/
noncomputable def rowMin {n_x m : Type*} [Fintype m] [Nonempty m] (X : Matrix n_x m ℝ) :
    n_x → ℝ :=
  fun i ↦ Finset.univ.inf' Finset.univ_nonempty (fun j ↦ X i j)

/-- Row-wise maximum $\max_j X_{i, j}$ of a data matrix $X \in \mathbb{R}^{n_x \times m}$. -/
noncomputable def rowMax {n_x m : Type*} [Fintype m] [Nonempty m] (X : Matrix n_x m ℝ) :
    n_x → ℝ :=
  fun i ↦ Finset.univ.sup' Finset.univ_nonempty (fun j ↦ X i j)

/-- Row-wise range $\sigma_i = \max_j X_{i, j} - \min_j X_{i, j}$ of a data matrix $X$
(Remark 2.1, Equation (2.13)). -/
noncomputable def rowRange {n_x m : Type*} [Fintype m] [Nonempty m] (X : Matrix n_x m ℝ) :
    n_x → ℝ :=
  fun i ↦ rowMax X i - rowMin X i

/-- **Remark 2.1 min-max data normalization**: choosing $\bar{x}_i = \min_j X_{i, j}$ and
$\sigma_i = \max_j X_{i, j} - \min_j X_{i, j} > 0$ maps every data column into $[0, 1]$ at
coordinate $i$. -/
theorem minMaxNormalize_rowMin_rowRange_mem_Icc {n_x m : Type*} [Fintype m] [Nonempty m]
    (X : Matrix n_x m ℝ) {i : n_x} (hσ : 0 < rowRange X i) (j : m) :
    minMaxNormalize (rowMin X) (rowRange X) (fun i' ↦ X i' j) i ∈ Set.Icc (0 : ℝ) 1 := by
  refine minMaxNormalize_mem_Icc hσ
    (Finset.inf'_le (fun k ↦ X i k) (Finset.mem_univ j)) ?_
  have hle : X i j ≤ rowMax X i := Finset.le_sup' (fun k ↦ X i k) (Finset.mem_univ j)
  dsimp [rowRange]; linarith

/-- Min-max normalization attains $0$ on the data column achieving `rowMin X i`. -/
theorem exists_minMaxNormalize_rowMin_rowRange_eq_zero {n_x m : Type*} [Fintype m] [Nonempty m]
    (X : Matrix n_x m ℝ) (i : n_x) :
    ∃ j : m, minMaxNormalize (rowMin X) (rowRange X) (fun i' ↦ X i' j) i = 0 := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty (fun k ↦ X i k)
  exact ⟨j, by rw [minMaxNormalize_apply, rowMin, ← hj, sub_self, zero_div]⟩

/-- When `0 < rowRange X i`, min-max normalization attains $1$ on the data column achieving
`rowMax X i`. -/
theorem exists_minMaxNormalize_rowMin_rowRange_eq_one {n_x m : Type*} [Fintype m] [Nonempty m]
    (X : Matrix n_x m ℝ) {i : n_x} (hσ : 0 < rowRange X i) :
    ∃ j : m, minMaxNormalize (rowMin X) (rowRange X) (fun i' ↦ X i' j) i = 1 := by
  obtain ⟨j, _, hj⟩ := Finset.exists_mem_eq_sup' Finset.univ_nonempty (fun k ↦ X i k)
  refine ⟨j, ?_⟩
  rw [minMaxNormalize_apply, show X i j - rowMin X i = rowRange X i by
    dsimp [rowRange, rowMax]; linarith [hj], div_self hσ.ne']

/-- The scaled identity feature-map weighting matrix $G = (1 / n_\phi) I \in
\mathbb{R}^{n_\phi \times n_\phi}$. -/
noncomputable def normalizedFeatureWeightMatrix (n_φ : Type*) [Fintype n_φ] [DecidableEq n_φ] :
    Matrix n_φ n_φ ℝ := (Fintype.card n_φ : ℝ)⁻¹ • (1 : Matrix n_φ n_φ ℝ)
theorem normalizedFeatureWeightMatrix_def (n_φ : Type*) [Fintype n_φ] [DecidableEq n_φ] :
    normalizedFeatureWeightMatrix n_φ =
      (Fintype.card n_φ : ℝ)⁻¹ • (1 : Matrix n_φ n_φ ℝ) := by rfl
/-- Positive semidefiniteness of `normalizedFeatureWeightMatrix n_φ`. -/
theorem posSemidef_normalizedFeatureWeightMatrix (n_φ : Type*) [Fintype n_φ] [DecidableEq n_φ] :
    (normalizedFeatureWeightMatrix n_φ).PosSemidef :=
  Matrix.PosSemidef.one.smul (by positivity)
/-- Strict positive definiteness of `normalizedFeatureWeightMatrix n_φ` on a nonempty feature
index type `n_φ`. -/
theorem posDef_normalizedFeatureWeightMatrix (n_φ : Type*) [Fintype n_φ] [DecidableEq n_φ]
    [Nonempty n_φ] : (normalizedFeatureWeightMatrix n_φ).PosDef :=
  Matrix.PosDef.one.smul (inv_pos.mpr (Nat.cast_pos.mpr Fintype.card_pos))
end InputNormalization

/-! ### 5. Concrete Non-Vacuity Witness on the Gaussian Kolmogorov RKHS -/

section NonVacuityWitness

/-- Concrete two-node sample configuration $X = (0, 1)$ in $\mathbb{R}$ and two-component target
data $Y = I_2 \in \mathbb{R}^{2 \times 2}$ on the Moore–Aronszajn Kolmogorov RKHS of the Gaussian
RBF kernel ($\epsilon = 1$), demonstrating joint non-vacuity of the strictly positive-definite
collocation matrix, regularized system matrix, and vector representer global minimizer. -/
theorem gaussian_rkhs_vector_representer_witness :
    let hspd := isStrictlyPosDefKernel_rbfKernel_gaussianRbfProfile (V := ℝ) one_pos
    let hpsd := hspd.posSemidef
    let : RKHS ℝ hpsd.KolmogorovSpace ℝ ℝ := hpsd.rkhs
    let X : Fin 2 → ℝ := ![0, 1]
    let Y : Matrix (Fin 2) (Fin 2) ℝ := 1
    let γ : ℝ := 1
    Function.Injective X ∧
      (RKHS.collocationMatrix hpsd.KolmogorovSpace X).PosDef ∧
      (regKernelMatrix hpsd.KolmogorovSpace X γ).PosDef ∧
      (∀ s : Fin 2 → hpsd.KolmogorovSpace,
        vecKernelObjective hpsd.KolmogorovSpace X Y γ
          (vecRegKernelInterpolant hpsd.KolmogorovSpace X Y γ) ≤
          vecKernelObjective hpsd.KolmogorovSpace X Y γ s) := by
  intro hspd hpsd _ X Y γ
  have hX : Function.Injective X := by
    intro i j hij
    fin_cases i <;> fin_cases j <;> simp_all [X]
  refine ⟨hX, ?_, posDef_regKernelMatrix hpsd.KolmogorovSpace X one_pos,
    fun s ↦ vecKernelObjective_vecRegKernelInterpolant_le hpsd.KolmogorovSpace X Y one_pos s⟩
  rw [collocationMatrix_kolmogorovSpace_eq_sampleKernelMatrix hpsd X]
  exact posDef_sampleKernelMatrix_of_isStrictlyPosDefKernel hspd hX

end NonVacuityWitness

end Papers.arxiv_2506_10224
