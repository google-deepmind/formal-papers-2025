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

public import PaperLib.NumericalAnalysis.Approximation.Kernel
public import PaperLib.NumericalAnalysis.ModelReduction.WeightedProj
public import PaperLib.NumericalAnalysis.ScatteredData.MaternKernel

/-!
# Regularized Kernel Interpolation and Vector Representer Theorem (Sections 2.1–2.2)

This module formalizes Sections 2.1–2.2 of Diaz, McQuarrie, Tencer, and Blonigan
(`arXiv:2506.10224v1`) under standard Lean axioms:

1. **Scalar-valued regularized kernel interpolation**:
   - Positive-definite and strictly positive-definite scalar kernels (`IsSymmetricKernel`,
     `sampleKernelMatrix`, finite-sample characterizations
     `posSemidef_iff_forall_sampleKernelMatrix_posSemidef` and
     `isStrictlyPosDefKernel_iff_forall_sampleKernelMatrix_posDef`).
   - Reproducing kernel Hilbert space nodal evaluations (`kernelEvalVec`, `nodalKernelComb`) and
     the quadratic RKHS norm identity $\|v\|_{\mathcal{H}_K}^2 = \omega^{\mathsf{T}} K(X, X)\omega$.
   - The regularized kernel interpolation objective `scalarKernelObjective`, system matrix
     `regKernelMatrix` ($K(X, X) + \gamma I$), coefficient vector `regKernelCoeffs`, interpolant
     `regKernelInterpolant`, and the Scalar Representer Theorem proving unique global optimality
     over all $s \in \mathcal{H}_K$ for every $\gamma > 0$, plus $\gamma = 0$ nodal exactness.
   - The closed-form square-root formula for the native-space power function
     $P_{K, X}(x) = \sqrt{K(x, x) - K(X, x)^{\mathsf{T}} K(X, X)^{-1} K(X, x)}$ and the pointwise
     error bound $|v(x) - s_v^0(x)| \le P_{K, X}(x)\|v\|_{\mathcal{H}_K}$.
2. **Vector-valued regularized kernel interpolation**:
   - The Cartesian product RKHS $\mathcal{H}_K^{n_y}$ inner product `vecRkhsInner`, squared norm
     `vecRkhsNormSq`, and norm `vecRkhsNorm`.
   - Componentwise decoupling of `vecKernelObjective` into $n_y$ independent scalar objectives.
   - The Vector Representer Theorem (`vecRegKernelCoeffMatrix`, `vecRegKernelInterpolant`), trace
     representation of the squared product RKHS norm, and unique global optimality.
   - The $M$-weighted vector power-function error bound for $M = L L^{\mathsf{T}}$:
     $\|v(x) - s_v^0(x)\|_M \le P_{K, X}(x)\|L\|_2\|v\|_{\mathcal{H}_K^{n_y}}$ (both in general
     native-space interpolant form `qNorm_sub_vecKernelInterpolant_le_of_interpolates` and
     explicit `vecKernelInterpolant` form `qNorm_sub_vecKernelInterpolant_le`).

Kernel selection (Section 2.3: RBF, feature-map, hybrid kernels, and Remark 2.1 normalization) is
formalized in `Papers.arxiv_2506_10224.KernelSelection`.

## Main declarations

* `Papers.arxiv_2506_10224.IsSymmetricKernel`, `Papers.arxiv_2506_10224.sampleKernelMatrix`,
  `Papers.arxiv_2506_10224.posSemidef_iff_forall_sampleKernelMatrix_posSemidef`,
  `Papers.arxiv_2506_10224.isStrictlyPosDefKernel_iff_forall_sampleKernelMatrix_posDef`
* `Papers.arxiv_2506_10224.kernelEvalVec`, `Papers.arxiv_2506_10224.nodalKernelComb`,
  `Papers.arxiv_2506_10224.norm_nodalKernelComb_sq`
* `Papers.arxiv_2506_10224.scalarKernelObjective`, `Papers.arxiv_2506_10224.regKernelMatrix`,
  `Papers.arxiv_2506_10224.regKernelCoeffs`, `Papers.arxiv_2506_10224.regKernelInterpolant`,
  `Papers.arxiv_2506_10224.scalarKernelObjective_sub_regKernelInterpolant`,
  `Papers.arxiv_2506_10224.scalarKernelObjective_regKernelInterpolant_le`,
  `Papers.arxiv_2506_10224.scalarKernelObjective_eq_iff`
* `Papers.arxiv_2506_10224.powerFunction_eq_sqrt`,
  `Papers.arxiv_2506_10224.abs_sub_kernelInterpolant_le_powerFunction_mul_norm`
* `Papers.arxiv_2506_10224.vecRkhsInner`, `Papers.arxiv_2506_10224.vecRkhsNormSq`,
  `Papers.arxiv_2506_10224.vecRkhsNorm`, `Papers.arxiv_2506_10224.vecKernelObjective`,
  `Papers.arxiv_2506_10224.vecKernelObjective_eq_sum_scalarKernelObjective`,
  `Papers.arxiv_2506_10224.vecRegKernelCoeffMatrix`,
  `Papers.arxiv_2506_10224.vecRegKernelInterpolant`,
  `Papers.arxiv_2506_10224.vecKernelObjective_vecRegKernelInterpolant_le`,
  `Papers.arxiv_2506_10224.vecKernelObjective_eq_iff`,
  `Papers.arxiv_2506_10224.vecKernelInterpolant`,
  `Papers.arxiv_2506_10224.qNorm_sub_vecKernelInterpolant_le_of_interpolates`,
  `Papers.arxiv_2506_10224.qNorm_sub_vecKernelInterpolant_le`

## Source correspondence

`main.tex`, Sections 2.1–2.2:
* Definition 2.1: `IsSymmetricKernel`, `sampleKernelMatrix`,
  `posSemidef_sampleKernelMatrix`, `posSemidef_iff_forall_sampleKernelMatrix_posSemidef`,
  `posDef_sampleKernelMatrix_of_isStrictlyPosDefKernel`,
  `isStrictlyPosDefKernel_iff_forall_sampleKernelMatrix_posDef`.
* Definition 2.2 and Equation (2.1): `kernelEvalVec`, `nodalKernelComb`,
  `nodalKernelComb_apply`, `inner_nodalKernelComb_nodalKernelComb`, `norm_nodalKernelComb_sq`,
  `norm_nodalKernelComb_sq_eq_sum`.
* Definition 2.3:
  `scalarKernelObjective`.
* Theorem 2.1: `regKernelMatrix`, `posDef_regKernelMatrix`,
  `regKernelCoeffs`, `regKernelMatrix_mulVec_regKernelCoeffs`, `regKernelMatrix_mulVec_eq_iff`,
  `regKernelInterpolant`, `regKernelInterpolant_apply`,
  `scalarKernelObjective_sub_regKernelInterpolant`,
  `scalarKernelObjective_regKernelInterpolant_le`, `scalarKernelObjective_eq_iff`,
  `isMinOn_scalarKernelObjective_iff`, `regKernelInterpolant_zero_apply_node`.
* Theorem 2.2: `powerFunction_sq_eq`, `powerFunction_eq_sqrt`,
  `abs_sub_kernelInterpolant_le_powerFunction_mul_norm`.
* Section 2.2: `vecRkhsInner`, `vecRkhsNormSq`, `vecRkhsNorm`,
  `vecKernelObjective`, `vecKernelObjective_eq_sum_scalarKernelObjective`.
* Corollary 2.1: `vecRegKernelCoeffMatrix`,
  `regKernelMatrix_mul_vecRegKernelCoeffMatrix`, `regKernelMatrix_mul_eq_iff`,
  `vecRegKernelInterpolant`, `vecRegKernelInterpolant_apply`,
  `vecRkhsNormSq_vecRegKernelInterpolant`, `vecKernelObjective_sub_vecRegKernelInterpolant`,
  `vecKernelObjective_vecRegKernelInterpolant_le`, `vecKernelObjective_eq_iff`,
  `isMinOn_vecKernelObjective_iff`.
* Corollary 2.2: `vecKernelInterpolant`,
  `qNorm_sub_vecKernelInterpolant_le_of_interpolates`, `qNorm_sub_vecKernelInterpolant_le`,
  `qNorm_sub_vecKernelInterpolant_le_toEuclideanLin`.

## Formalization Notes

None.
-/

public section

open Matrix InnerProductSpace
open scoped Matrix Matrix.Norms.L2Operator InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2506_10224

/-! ### 1. Positive-Definite Kernels and RKHS Nodal Combinations (Section 2.1) -/

section PositiveDefiniteKernels
variable {Ω m : Type*}

/-- A real-valued function $K : \Omega \times \Omega \to \mathbb{R}$ is a symmetric kernel function
if $K(x, x') = K(x', x)$ for all $x, x' \in \Omega$. -/
def IsSymmetricKernel (K : Ω → Ω → ℝ) : Prop := ∀ x x', K x x' = K x' x
theorem isSymmetricKernel_def (K : Ω → Ω → ℝ) :
    IsSymmetricKernel K = ∀ x x', K x x' = K x' x := by rfl
@[simp, grind =] theorem isSymmetricKernel_iff {K : Ω → Ω → ℝ} :
    IsSymmetricKernel K ↔ ∀ x x', K x x' = K x' x := Iff.rfl

/-- The sample kernel matrix $K(X, X) \in \mathbb{R}^{m \times m}$ with entries
$K(X, X)_{i, j} = K(x_i, x_j)$ associated with a sample configuration $X : m \to \Omega$. -/
def sampleKernelMatrix (K : Ω → Ω → ℝ) (X : m → Ω) : Matrix m m ℝ :=
  Matrix.of fun i j ↦ K (X i) (X j)
theorem sampleKernelMatrix_def (K : Ω → Ω → ℝ) (X : m → Ω) :
    sampleKernelMatrix K X = Matrix.of fun i j ↦ K (X i) (X j) := by rfl
@[simp, grind =] theorem sampleKernelMatrix_apply (K : Ω → Ω → ℝ) (X : m → Ω) (i j : m) :
    sampleKernelMatrix K X i j = K (X i) (X j) := by rfl

/-- For a symmetric kernel `K`, every sample kernel matrix `sampleKernelMatrix K X` is symmetric. -/
theorem isSymm_sampleKernelMatrix {K : Ω → Ω → ℝ} (hK : IsSymmetricKernel K) (X : m → Ω) :
    (sampleKernelMatrix K X).IsSymm :=
  Matrix.IsSymm.ext fun i j ↦ hK (X j) (X i)
/-- Every positive-semidefinite kernel `K : Ω → Ω → ℝ` is symmetric. -/
theorem isSymmetricKernel_of_posSemidef {K : Ω → Ω → ℝ} (hK : Matrix.PosSemidef K) :
    IsSymmetricKernel K := fun x x' ↦ by simpa using hK.1.apply x' x
/-- For a positive-semidefinite kernel `K`, every `sampleKernelMatrix K X` is PSD. -/
theorem posSemidef_sampleKernelMatrix {K : Ω → Ω → ℝ} (hK : Matrix.PosSemidef K) (X : m → Ω) :
    (sampleKernelMatrix K X).PosSemidef := hK.submatrix X
/-- **Definition 2.1 (Positive-definite kernel characterization)**: a kernel $K : \Omega \times
\Omega \to \mathbb{R}$ is positive semidefinite (`Matrix.PosSemidef K`) if and only if it is
symmetric and for every finite sample size $n \in \mathbb{N}$ and injective sample configuration
$X : \mathrm{Fin}\,n \to \Omega$, `sampleKernelMatrix K X` is positive semidefinite. -/
theorem posSemidef_iff_forall_sampleKernelMatrix_posSemidef {K : Ω → Ω → ℝ} :
    Matrix.PosSemidef K ↔
      IsSymmetricKernel K ∧
        ∀ (n : ℕ) (X : Fin n → Ω), Function.Injective X → (sampleKernelMatrix K X).PosSemidef := by
  refine ⟨fun hK ↦ ⟨isSymmetricKernel_of_posSemidef hK, fun _ X _ ↦
    posSemidef_sampleKernelMatrix hK X⟩, fun ⟨hSymm, hFin⟩ ↦ ?_⟩
  refine ⟨Matrix.IsHermitian.ext fun x y ↦ by simp [hSymm y x], fun c ↦ ?_⟩
  let e : Fin c.support.card ≃ c.support := (Fintype.equivFinOfCardEq (Fintype.card_coe _)).symm
  let X : Fin c.support.card → Ω := fun i ↦ (e i).1
  have hX : Function.Injective X := fun i j hij ↦ e.injective (Subtype.ext hij)
  let v : Fin c.support.card → ℝ := fun i ↦ c (X i)
  have hpsd := (hFin c.support.card X hX).dotProduct_mulVec_nonneg v
  have hquad : (c.sum fun a ca ↦ c.sum fun b cb ↦ star ca * K a b * cb) =
      star v ⬝ᵥ (sampleKernelMatrix K X *ᵥ v) := by
    change (∑ a ∈ c.support, ∑ b ∈ c.support, star (c a) * K a b * c b) =
      star v ⬝ᵥ (sampleKernelMatrix K X *ᵥ v)
    simp only [dotProduct, Matrix.mulVec, sampleKernelMatrix_apply, Pi.star_apply, star_trivial,
      Finset.mul_sum]
    rw [← Finset.sum_coe_sort c.support, Fintype.sum_equiv e.symm _ (fun i ↦
      ∑ b ∈ c.support, c (X i) * K (X i) b * c b) (fun a ↦ by simp [X])]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [← Finset.sum_coe_sort c.support, Fintype.sum_equiv e.symm _ (fun j ↦
      v i * (K (X i) (X j) * v j)) (fun b ↦ by simp [v, X]; ring)]
  rw [hquad]; exact hpsd
/-- Every strictly positive-definite kernel `K : Ω → Ω → ℝ` is symmetric. -/
theorem isSymmetricKernel_of_isStrictlyPosDefKernel {K : Ω → Ω → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel K) : IsSymmetricKernel K := hK.symm
/-- For a strictly positive-definite kernel `K` and any injective sample configuration `X : m → Ω`,
`sampleKernelMatrix K X` is strictly positive definite (`Matrix.PosDef`). -/
theorem posDef_sampleKernelMatrix_of_isStrictlyPosDefKernel {K : Ω → Ω → ℝ}
    (hK : Matrix.IsStrictlyPosDefKernel K) {X : m → Ω} (hX : Function.Injective X) :
    (sampleKernelMatrix K X).PosDef := hK.posDef_of_injective hX
/-- A kernel `K : Ω → Ω → ℝ` is strictly positive definite iff for every finite sample size `n : ℕ`
and injective `X : Fin n → Ω`, `sampleKernelMatrix K X` is strictly positive definite. -/
theorem isStrictlyPosDefKernel_iff_forall_sampleKernelMatrix_posDef {K : Ω → Ω → ℝ} :
    Matrix.IsStrictlyPosDefKernel K ↔
      ∀ (n : ℕ) (X : Fin n → Ω), Function.Injective X → (sampleKernelMatrix K X).PosDef :=
  Matrix.isStrictlyPosDefKernel_iff_forall_posDef
/-- On the Moore–Aronszajn Kolmogorov RKHS `hK.KolmogorovSpace` of a positive-semidefinite kernel
`K`, `RKHS.collocationMatrix` coincides with `sampleKernelMatrix K X`. -/
theorem collocationMatrix_kolmogorovSpace_eq_sampleKernelMatrix {K : Ω → Ω → ℝ}
    (hK : Matrix.PosSemidef K) (X : m → Ω) :
    let : RKHS ℝ hK.KolmogorovSpace Ω ℝ := hK.rkhs
    RKHS.collocationMatrix hK.KolmogorovSpace X = sampleKernelMatrix K X := by
  intro; ext i j; simp [hK.rkhs_kernel_one]
end PositiveDefiniteKernels

section RKHSNodalCombination
variable {Ω m : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H Ω ℝ]

private lemma inner_kerFun_one_eq (a b : Ω) :
    ⟪RKHS.kerFun H a 1, RKHS.kerFun H b 1⟫_ℝ = RKHS.kernel H b a 1 := by simp
private lemma rkhs_kernel_symm (a b : Ω) : RKHS.kernel H a b 1 = RKHS.kernel H b a 1 := by
  have h1 : ⟪RKHS.kerFun H a 1, RKHS.kerFun H b 1⟫_ℝ = RKHS.kernel H b a 1 :=
    inner_kerFun_one_eq H a b
  have h2 : ⟪RKHS.kerFun H a 1, RKHS.kerFun H b 1⟫_ℝ = RKHS.kernel H a b 1 := by
    rw [real_inner_comm, inner_kerFun_one_eq]
  exact h2.symm.trans h1

/-- The nodal kernel evaluation vector
$K(X, x) = [K(x_1, x), \dots, K(x_m, x)]^{\mathsf{T}} \in \mathbb{R}^m$ at $x \in \Omega$. -/
noncomputable def kernelEvalVec (X : m → Ω) (x : Ω) : m → ℝ :=
  fun j ↦ RKHS.kernel H (X j) x 1
theorem kernelEvalVec_def (X : m → Ω) (x : Ω) :
    kernelEvalVec H X x = fun j ↦ RKHS.kernel H (X j) x 1 := by rfl
@[simp, grind =] theorem kernelEvalVec_apply (X : m → Ω) (x : Ω) (j : m) :
    kernelEvalVec H X x j = RKHS.kernel H (X j) x 1 := by rfl
/-- At a sample node `X k`, `kernelEvalVec H X (X k)` gives column `k` of `collocationMatrix`. -/
theorem kernelEvalVec_node (X : m → Ω) (k j : m) :
    kernelEvalVec H X (X k) j = RKHS.collocationMatrix H X j k := by
  rw [kernelEvalVec_apply, RKHS.collocationMatrix_apply]

variable [Fintype m]

/-- A nodal kernel expansion $v = \sum_{j=1}^m \omega_j K(x_j, \cdot) \in \mathcal{H}_K$ in `H`. -/
noncomputable def nodalKernelComb (X : m → Ω) (ω : m → ℝ) : H :=
  ∑ j, ω j • RKHS.kerFun H (X j) 1
theorem nodalKernelComb_def (X : m → Ω) (ω : m → ℝ) :
    nodalKernelComb H X ω = ∑ j, ω j • RKHS.kerFun H (X j) 1 := by rfl
/-- Every nodal kernel combination belongs to `RKHS.nodalSubspace H X`. -/
theorem nodalKernelComb_mem_nodalSubspace (X : m → Ω) (ω : m → ℝ) :
    nodalKernelComb H X ω ∈ RKHS.nodalSubspace H X :=
  (RKHS.nodalSubspace H X).sum_mem fun j _ ↦
    (RKHS.nodalSubspace H X).smul_mem _ (RKHS.kerFun_mem_nodalSubspace X j)
/-- Pointwise evaluation: $v(x) = \sum_{j=1}^m \omega_j K(x_j, x) = \omega^{\mathsf{T}} K(X, x)$. -/
@[simp, grind =] theorem nodalKernelComb_apply (X : m → Ω) (ω : m → ℝ) (x : Ω) :
    nodalKernelComb H X ω x = dotProduct ω (kernelEvalVec H X x) := by
  simp only [nodalKernelComb_def, dotProduct, kernelEvalVec_apply]
  rw [← RKHS.eval_apply x, map_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  simp [RKHS.kerFun_apply, rkhs_kernel_symm H x (X j)]
/-- Vector of nodal evaluations `(fun j ↦ nodalKernelComb H X ω (X j))` equals
`RKHS.collocationMatrix H X *ᵥ ω`. -/
theorem fun_nodalKernelComb_apply_node (X : m → Ω) (ω : m → ℝ) :
    (fun j ↦ nodalKernelComb H X ω (X j)) = RKHS.collocationMatrix H X *ᵥ ω := by
  ext i; rw [nodalKernelComb_apply, Matrix.mulVec, dotProduct_comm]
  refine Finset.sum_congr rfl fun j _ ↦ by simp [rkhs_kernel_symm H (X j) (X i)]
/-- Reproducing-property inner product of a nodal kernel combination with an arbitrary $s \in H$:
$\langle \sum_j \omega_j K(x_j, \cdot), s \rangle_{\mathcal{H}_K} = \sum_j \omega_j s(x_j)$. -/
theorem inner_nodalKernelComb_left (X : m → Ω) (ω : m → ℝ) (s : H) :
    ⟪nodalKernelComb H X ω, s⟫_ℝ = ∑ j, ω j * s (X j) := by
  rw [nodalKernelComb_def, sum_inner]
  refine Finset.sum_congr rfl fun j _ ↦ by simp [real_inner_smul_left]
/-- Reproducing-property inner product with `nodalKernelComb` in the right slot. -/
theorem inner_nodalKernelComb_right (X : m → Ω) (s : H) (ω : m → ℝ) :
    ⟪s, nodalKernelComb H X ω⟫_ℝ = ∑ j, ω j * s (X j) := by
  rw [real_inner_comm, inner_nodalKernelComb_left]
/-- Inner product between two nodal kernel combinations in $\mathcal{H}_K$:
$\langle v, v' \rangle_{\mathcal{H}_K} = \sum_{j=1}^m \sum_{k=1}^{m'} \omega_j \omega'_k
K(x_j, x'_k)$. -/
theorem inner_nodalKernelComb_nodalKernelComb {m' : Type*} [Fintype m']
    (X : m → Ω) (X' : m' → Ω) (ω : m → ℝ) (ω' : m' → ℝ) :
    ⟪nodalKernelComb H X ω, nodalKernelComb H X' ω'⟫_ℝ =
      ∑ j, ∑ k, ω j * ω' k * RKHS.kernel H (X j) (X' k) 1 := by
  rw [inner_nodalKernelComb_left]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [nodalKernelComb_apply, dotProduct, Finset.mul_sum]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [kernelEvalVec_apply, rkhs_kernel_symm H (X' k) (X j), mul_assoc]
/-- Bilinear expansion of the squared RKHS norm of a nodal kernel combination:
$\|v\|_{\mathcal{H}_K}^2 = \sum_{j=1}^m \sum_{k=1}^m \omega_j \omega_k K(x_j, x_k)$. -/
theorem norm_nodalKernelComb_sq_eq_sum (X : m → Ω) (ω : m → ℝ) :
    ‖nodalKernelComb H X ω‖ ^ 2 =
      ∑ j, ∑ k, ω j * ω k * RKHS.kernel H (X j) (X k) 1 := by
  rw [← real_inner_self_eq_norm_sq, inner_nodalKernelComb_nodalKernelComb]
/-- Quadratic matrix-form RKHS norm identity for a nodal kernel combination:
$\|v\|_{\mathcal{H}_K}^2 = \omega^{\mathsf{T}} K(X, X)\omega$. -/
theorem norm_nodalKernelComb_sq (X : m → Ω) (ω : m → ℝ) :
    ‖nodalKernelComb H X ω‖ ^ 2 = dotProduct ω (RKHS.collocationMatrix H X *ᵥ ω) := by
  rw [norm_nodalKernelComb_sq_eq_sum]
  simp only [dotProduct, Matrix.mulVec, RKHS.collocationMatrix_apply, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring
end RKHSNodalCombination

/-! ### 2. Scalar Regularized Kernel Interpolation and the Representer Theorem (Section 2.1) -/

section ScalarRepresenter
variable {Ω m : Type*} (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H] [RKHS ℝ H Ω ℝ]

/-- The scalar regularized kernel interpolation objective functional
$J_\gamma(s) = \sum_{j=1}^m (y_j - s(x_j))^2 + \gamma \|s\|_{\mathcal{H}_K}^2$ over $s \in H$. -/
noncomputable def scalarKernelObjective [Fintype m] (X : m → Ω) (y : m → ℝ) (γ : ℝ) (s : H) : ℝ :=
  (∑ j, (y j - s (X j)) ^ 2) + γ * ‖s‖ ^ 2
theorem scalarKernelObjective_def [Fintype m] (X : m → Ω) (y : m → ℝ) (γ : ℝ) (s : H) :
    scalarKernelObjective H X y γ s = (∑ j, (y j - s (X j)) ^ 2) + γ * ‖s‖ ^ 2 := by rfl
/-- Nonnegativity of `scalarKernelObjective` for $\gamma \ge 0$. -/
theorem scalarKernelObjective_nonneg [Fintype m] (X : m → Ω) (y : m → ℝ) {γ : ℝ} (hγ : 0 ≤ γ)
    (s : H) : 0 ≤ scalarKernelObjective H X y γ s :=
  add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg hγ (sq_nonneg _))

private lemma posDef_add_of_posSemidef_of_posDef {A B : Matrix m m ℝ}
    (hA : A.PosSemidef) (hB : B.PosDef) : (A + B).PosDef := by
  refine ⟨hA.1.add hB.1, fun v hv ↦ ?_⟩
  have hsum : (v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * (A + B) i j * xj) =
      (v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * A i j * xj) +
        (v.sum fun i xi ↦ v.sum fun j xj ↦ star xi * B i j * xj) := by
    simp only [Finsupp.sum, Matrix.add_apply, mul_add, add_mul, Finset.sum_add_distrib]
  rw [hsum]; exact add_pos_of_nonneg_of_pos (hA.2 v) (hB.2 hv)

variable [CompleteSpace H] [DecidableEq m]

/-- The regularized kernel system matrix $K(X, X) + \gamma I \in \mathbb{R}^{m \times m}$. -/
noncomputable def regKernelMatrix (X : m → Ω) (γ : ℝ) : Matrix m m ℝ :=
  RKHS.collocationMatrix H X + γ • (1 : Matrix m m ℝ)
theorem regKernelMatrix_def (X : m → Ω) (γ : ℝ) :
    regKernelMatrix H X γ = RKHS.collocationMatrix H X + γ • (1 : Matrix m m ℝ) := by rfl
@[simp, grind =] theorem regKernelMatrix_zero (X : m → Ω) :
    regKernelMatrix H X 0 = RKHS.collocationMatrix H X := by simp [regKernelMatrix_def]
/-- Symmetry of the regularized kernel system matrix `regKernelMatrix H X γ`. -/
theorem isSymm_regKernelMatrix (X : m → Ω) (γ : ℝ) : (regKernelMatrix H X γ).IsSymm :=
  (RKHS.isSymm_collocationMatrix H X).add (Matrix.isSymm_one.smul γ)
/-- Positive semidefiniteness of `regKernelMatrix H X γ` for $\gamma \ge 0$. -/
theorem posSemidef_regKernelMatrix (X : m → Ω) {γ : ℝ} (hγ : 0 ≤ γ) :
    (regKernelMatrix H X γ).PosSemidef :=
  (RKHS.posSemidef_collocationMatrix H X).add (Matrix.PosSemidef.one.smul hγ)
/-- Strict positive definiteness of `regKernelMatrix H X γ` ($K(X, X) + \gamma I \succ 0$) for every
regularization parameter $\gamma > 0$, unconditionally on the kernel or node configuration. -/
theorem posDef_regKernelMatrix (X : m → Ω) {γ : ℝ} (hγ : 0 < γ) :
    (regKernelMatrix H X γ).PosDef :=
  posDef_add_of_posSemidef_of_posDef (RKHS.posSemidef_collocationMatrix H X)
    (Matrix.PosDef.one.smul hγ)

variable [Fintype m]

/-- The regularized kernel coefficient vector
$\omega = (K(X, X) + \gamma I)^{-1} y \in \mathbb{R}^m$. -/
noncomputable def regKernelCoeffs (X : m → Ω) (y : m → ℝ) (γ : ℝ) : m → ℝ :=
  (regKernelMatrix H X γ)⁻¹ *ᵥ y
theorem regKernelCoeffs_def (X : m → Ω) (y : m → ℝ) (γ : ℝ) :
    regKernelCoeffs H X y γ = (regKernelMatrix H X γ)⁻¹ *ᵥ y := by rfl
@[simp, grind =] theorem regKernelCoeffs_zero (X : m → Ω) (y : m → ℝ) :
    regKernelCoeffs H X y 0 = RKHS.interpCoeffs H X y := by
  simp [regKernelCoeffs_def, RKHS.interpCoeffs_def]
/-- For $\gamma > 0$, `regKernelCoeffs H X y γ` solves $(K(X, X) + \gamma I)\omega = y$. -/
theorem regKernelMatrix_mulVec_regKernelCoeffs (X : m → Ω) (y : m → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    regKernelMatrix H X γ *ᵥ regKernelCoeffs H X y γ = y := by
  have hPD := posDef_regKernelMatrix H X hγ
  rw [regKernelCoeffs_def, Matrix.mulVec_mulVec,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit), Matrix.one_mulVec]
/-- For $\gamma > 0$, $(K(X, X) + \gamma I)\omega = y$ holds iff
$\omega = \mathrm{regKernelCoeffs}\,H\,X\,y\,\gamma$. -/
theorem regKernelMatrix_mulVec_eq_iff (X : m → Ω) (ω y : m → ℝ) {γ : ℝ} (hγ : 0 < γ) :
    regKernelMatrix H X γ *ᵥ ω = y ↔ ω = regKernelCoeffs H X y γ := by
  have hPD := posDef_regKernelMatrix H X hγ
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ regKernelMatrix_mulVec_regKernelCoeffs H X y hγ⟩
  rw [regKernelCoeffs_def, ← h, Matrix.mulVec_mulVec,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit), Matrix.one_mulVec]

/-- The scalar regularized kernel interpolant
$s_v^\gamma = \sum_{j=1}^m \omega_j K(x_j, \cdot) \in \mathcal{H}_K$ with
$\omega = (K(X, X) + \gamma I)^{-1} y$. -/
noncomputable def regKernelInterpolant (X : m → Ω) (y : m → ℝ) (γ : ℝ) : H :=
  nodalKernelComb H X (regKernelCoeffs H X y γ)
theorem regKernelInterpolant_def (X : m → Ω) (y : m → ℝ) (γ : ℝ) :
    regKernelInterpolant H X y γ = nodalKernelComb H X (regKernelCoeffs H X y γ) := by rfl
/-- Every regularized kernel interpolant lies in `RKHS.nodalSubspace H X`. -/
theorem regKernelInterpolant_mem_nodalSubspace (X : m → Ω) (y : m → ℝ) (γ : ℝ) :
    regKernelInterpolant H X y γ ∈ RKHS.nodalSubspace H X :=
  nodalKernelComb_mem_nodalSubspace H X (regKernelCoeffs H X y γ)
/-- At $\gamma = 0$, `regKernelInterpolant H X y 0` coincides with
`RKHS.kernelInterpolant H X y`. -/
@[simp, grind =] theorem regKernelInterpolant_zero (X : m → Ω) (y : m → ℝ) :
    regKernelInterpolant H X y 0 = RKHS.kernelInterpolant H X y := by
  simp [regKernelInterpolant_def, nodalKernelComb_def, RKHS.kernelInterpolant_def]
/-- Pointwise evaluation formula for the scalar regularized kernel interpolant:
$s_v^\gamma(x) = \sum_{j=1}^m \omega_j K(x_j, x) = \omega^{\mathsf{T}} K(X, x)$. -/
theorem regKernelInterpolant_apply (X : m → Ω) (y : m → ℝ) (γ : ℝ) (x : Ω) :
    regKernelInterpolant H X y γ x =
      dotProduct (regKernelCoeffs H X y γ) (kernelEvalVec H X x) :=
  nodalKernelComb_apply H X (regKernelCoeffs H X y γ) x
/-- Squared RKHS norm of `regKernelInterpolant H X y γ`:
$\|s_v^\gamma\|_{\mathcal{H}_K}^2 = \omega^{\mathsf{T}} K(X, X)\omega$. -/
theorem norm_regKernelInterpolant_sq (X : m → Ω) (y : m → ℝ) (γ : ℝ) :
    ‖regKernelInterpolant H X y γ‖ ^ 2 =
      dotProduct (regKernelCoeffs H X y γ)
        (RKHS.collocationMatrix H X *ᵥ regKernelCoeffs H X y γ) :=
  norm_nodalKernelComb_sq H X (regKernelCoeffs H X y γ)
/-- Nodal residual identity for $\gamma > 0$: $y_j - s_v^\gamma(x_j) = \gamma \omega_j$. -/
theorem sub_regKernelInterpolant_apply_node (X : m → Ω) (y : m → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (j : m) : y j - regKernelInterpolant H X y γ (X j) = γ * regKernelCoeffs H X y γ j := by
  have hsys := congr_fun (regKernelMatrix_mulVec_regKernelCoeffs H X y hγ) j
  have heval := congr_fun (fun_nodalKernelComb_apply_node H X (regKernelCoeffs H X y γ)) j
  simp only [regKernelMatrix_def, Matrix.add_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec,
    Pi.add_apply, Pi.smul_apply, smul_eq_mul] at hsys
  change y j - nodalKernelComb H X (regKernelCoeffs H X y γ) (X j) = _; linarith
/-- Inner-product pairing of `regKernelInterpolant H X y γ` with any $s \in \mathcal{H}_K$:
$\langle s_v^\gamma, s \rangle_{\mathcal{H}_K} = \sum_{j=1}^m \omega_j s(x_j)$. -/
theorem inner_regKernelInterpolant_left (X : m → Ω) (y : m → ℝ) (γ : ℝ) (s : H) :
    ⟪regKernelInterpolant H X y γ, s⟫_ℝ = ∑ j, regKernelCoeffs H X y γ j * s (X j) :=
  inner_nodalKernelComb_left H X (regKernelCoeffs H X y γ) s
/-- First-order variational optimality identity for `regKernelInterpolant H X y γ` ($\gamma > 0$):
$\gamma \langle s_v^\gamma, s \rangle_{\mathcal{H}_K} =
\sum_{j=1}^m (y_j - s_v^\gamma(x_j)) s(x_j)$ for all $s \in \mathcal{H}_K$. -/
theorem mul_inner_regKernelInterpolant_left (X : m → Ω) (y : m → ℝ) {γ : ℝ} (hγ : 0 < γ)
    (s : H) : γ * ⟪regKernelInterpolant H X y γ, s⟫_ℝ =
      ∑ j, (y j - regKernelInterpolant H X y γ (X j)) * s (X j) := by
  rw [inner_regKernelInterpolant_left, Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [sub_regKernelInterpolant_apply_node H X y hγ j, mul_assoc]
/-- Exact quadratic completion-of-squares identity for the scalar regularized objective
($\gamma > 0$): for every $s \in \mathcal{H}_K$,
$J_\gamma(s) - J_\gamma(s_v^\gamma) =
\sum_{j=1}^m (s(x_j) - s_v^\gamma(x_j))^2 + \gamma \|s - s_v^\gamma\|_{\mathcal{H}_K}^2$. -/
theorem scalarKernelObjective_sub_regKernelInterpolant (X : m → Ω) (y : m → ℝ) {γ : ℝ}
    (hγ : 0 < γ) (s : H) :
    scalarKernelObjective H X y γ s -
        scalarKernelObjective H X y γ (regKernelInterpolant H X y γ) =
      (∑ j, (s (X j) - regKernelInterpolant H X y γ (X j)) ^ 2) +
        γ * ‖s - regKernelInterpolant H X y γ‖ ^ 2 := by
  set s₀ := regKernelInterpolant H X y γ
  have hdata :
      (∑ j, (y j - s (X j)) ^ 2) - (∑ j, (y j - s₀ (X j)) ^ 2) =
        (∑ j, (s (X j) - s₀ (X j)) ^ 2) -
          2 * ∑ j, (y j - s₀ (X j)) * (s (X j) - s₀ (X j)) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun j _ ↦ by ring
  have hvar :
      ∑ j, (y j - s₀ (X j)) * (s (X j) - s₀ (X j)) = γ * ⟪s₀, s - s₀⟫_ℝ := by
    simpa [s₀] using (mul_inner_regKernelInterpolant_left H X y hγ (s - s₀)).symm
  have hnorm : ‖s‖ ^ 2 - ‖s₀‖ ^ 2 = 2 * ⟪s₀, s - s₀⟫_ℝ + ‖s - s₀‖ ^ 2 := by
    have hadd : ‖s₀ + (s - s₀)‖ ^ 2 = ‖s₀‖ ^ 2 + 2 * ⟪s₀, s - s₀⟫_ℝ + ‖s - s₀‖ ^ 2 :=
      norm_add_sq_real s₀ (s - s₀)
    rw [add_sub_cancel] at hadd; linarith
  simp only [scalarKernelObjective_def]
  calc
    ((∑ j, (y j - s (X j)) ^ 2) + γ * ‖s‖ ^ 2) -
        ((∑ j, (y j - s₀ (X j)) ^ 2) + γ * ‖s₀‖ ^ 2)
      = ((∑ j, (y j - s (X j)) ^ 2) - (∑ j, (y j - s₀ (X j)) ^ 2)) +
          γ * (‖s‖ ^ 2 - ‖s₀‖ ^ 2) := by ring
    _ = (∑ j, (s (X j) - s₀ (X j)) ^ 2) + γ * ‖s - s₀‖ ^ 2 := by
        rw [hdata, hvar, hnorm]; ring
/-- **Scalar Representer Theorem (global optimality)**: for every $\gamma > 0$ and every
$s \in \mathcal{H}_K$, $J_\gamma(s_v^\gamma) \le J_\gamma(s)$. -/
theorem scalarKernelObjective_regKernelInterpolant_le (X : m → Ω) (y : m → ℝ) {γ : ℝ}
    (hγ : 0 < γ) (s : H) :
    scalarKernelObjective H X y γ (regKernelInterpolant H X y γ) ≤
      scalarKernelObjective H X y γ s := by
  have hsub := scalarKernelObjective_sub_regKernelInterpolant H X y hγ s
  have hnn : 0 ≤ (∑ j, (s (X j) - regKernelInterpolant H X y γ (X j)) ^ 2) +
      γ * ‖s - regKernelInterpolant H X y γ‖ ^ 2 :=
    add_nonneg (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (mul_nonneg hγ.le (sq_nonneg _))
  linarith
/-- **Scalar Representer Theorem (uniqueness of the global minimizer)**: for $\gamma > 0$,
$J_\gamma(s) = J_\gamma(s_v^\gamma)$ if and only if $s = s_v^\gamma$. -/
theorem scalarKernelObjective_eq_iff (X : m → Ω) (y : m → ℝ) {γ : ℝ} (hγ : 0 < γ) (s : H) :
    scalarKernelObjective H X y γ s =
      scalarKernelObjective H X y γ (regKernelInterpolant H X y γ) ↔
        s = regKernelInterpolant H X y γ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hsub := scalarKernelObjective_sub_regKernelInterpolant H X y hγ s
  rw [heq, sub_self] at hsub
  have h1 : 0 ≤ ∑ j, (s (X j) - regKernelInterpolant H X y γ (X j)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ ‖s - regKernelInterpolant H X y γ‖ ^ 2 := sq_nonneg _
  have hnorm0 : ‖s - regKernelInterpolant H X y γ‖ ^ 2 = 0 := by nlinarith
  exact sub_eq_zero.mp (norm_eq_zero.mp (sq_eq_zero_iff.mp hnorm0))
/-- Full characterization of the unique global minimizer of `scalarKernelObjective H X y γ` for
$\gamma > 0$. -/
theorem isMinOn_scalarKernelObjective_iff (X : m → Ω) (y : m → ℝ) {γ : ℝ} (hγ : 0 < γ) (s : H) :
    (∀ s' : H, scalarKernelObjective H X y γ s ≤ scalarKernelObjective H X y γ s') ↔
      s = regKernelInterpolant H X y γ := by
  refine ⟨fun hmin ↦ ?_, fun h s' ↦ h ▸ scalarKernelObjective_regKernelInterpolant_le H X y hγ s'⟩
  exact (scalarKernelObjective_eq_iff H X y hγ s).mp
    (le_antisymm (hmin _) (scalarKernelObjective_regKernelInterpolant_le H X y hγ s))
/-- Without regularization ($\gamma = 0$), when $K(X, X)$ is strictly positive definite,
`regKernelInterpolant H X y 0` exactly interpolates the data: $s_v^0(x_j) = y_j$. -/
theorem regKernelInterpolant_zero_apply_node {X : m → Ω}
    (hK : (RKHS.collocationMatrix H X).PosDef) (y : m → ℝ) (j : m) :
    regKernelInterpolant H X y 0 (X j) = y j := by
  rw [regKernelInterpolant_zero]; exact RKHS.kernelInterpolant_apply_node hK y j
/-- Without regularization ($\gamma = 0$), for a strictly positive-definite kernel and pairwise
distinct sample points (`Function.Injective X`), `regKernelInterpolant H X y 0` interpolates $y$. -/
theorem regKernelInterpolant_zero_apply_node_of_isStrictlyPosDefKernel
    (hK : Matrix.IsStrictlyPosDefKernel (fun a b : Ω ↦ RKHS.kernel H a b 1))
    {X : m → Ω} (hX : Function.Injective X) (y : m → ℝ) (j : m) :
    regKernelInterpolant H X y 0 (X j) = y j :=
  regKernelInterpolant_zero_apply_node H
    (RKHS.posDef_collocationMatrix_of_isStrictlyPosDefKernel H hK hX) y j
end ScalarRepresenter

/-! ### 3. Power Function Closed-Form Characterization and Error Bound (Theorem 2.2) -/

section PowerFunctionBound
variable {Ω m : Type*} [Fintype m] [DecidableEq m] (H : Type*) [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]

/-- Closed-form quadratic identity for the squared native-space power function when $K(X, X)$ is
positive definite:
$P_{K, X}(x)^2 = K(x, x) - K(X, x)^{\mathsf{T}} K(X, X)^{-1} K(X, x)$. -/
theorem powerFunction_sq_eq {X : m → Ω} (hK : (RKHS.collocationMatrix H X).PosDef) (x : Ω) :
    RKHS.powerFunction H X x ^ 2 =
      RKHS.kernel H x x 1 -
        dotProduct (kernelEvalVec H X x)
          ((RKHS.collocationMatrix H X)⁻¹ *ᵥ kernelEvalVec H X x) := by
  rw [RKHS.powerFunction_eq_norm_sub_kernelInterpolant hK x]
  have heval : (fun i ↦ RKHS.kernel H (X i) x 1) = fun i ↦ (RKHS.kerFun H x 1) (X i) := by
    ext i; simp [RKHS.kerFun_apply]
  rw [heval, RKHS.norm_sub_kernelInterpolant_sq hK (RKHS.kerFun H x 1)]
  have hnorm : ‖RKHS.kerFun H x 1‖ ^ 2 = RKHS.kernel H x x 1 := by
    rw [← real_inner_self_eq_norm_sq, inner_kerFun_one_eq H x x]
  rw [hnorm, ← heval, ← kernelEvalVec_def]
/-- Nonnegativity of the Schur-complement power-function radicand
$K(x, x) - K(X, x)^{\mathsf{T}} K(X, X)^{-1} K(X, x) \ge 0$ when $K(X, X)$ is positive definite. -/
theorem sub_dotProduct_inv_collocationMatrix_nonneg {X : m → Ω}
    (hK : (RKHS.collocationMatrix H X).PosDef) (x : Ω) :
    0 ≤ RKHS.kernel H x x 1 -
      dotProduct (kernelEvalVec H X x)
        ((RKHS.collocationMatrix H X)⁻¹ *ᵥ kernelEvalVec H X x) := by
  rw [← powerFunction_sq_eq H hK x]; exact sq_nonneg _
/-- **Power function closed-form formula**: when $K(X, X)$ is positive definite,
$P_{K, X}(x) = \sqrt{K(x, x) - K(X, x)^{\mathsf{T}} K(X, X)^{-1} K(X, x)}$. -/
theorem powerFunction_eq_sqrt {X : m → Ω} (hK : (RKHS.collocationMatrix H X).PosDef) (x : Ω) :
    RKHS.powerFunction H X x =
      Real.sqrt (RKHS.kernel H x x 1 -
        dotProduct (kernelEvalVec H X x)
          ((RKHS.collocationMatrix H X)⁻¹ *ᵥ kernelEvalVec H X x)) := by
  rw [← powerFunction_sq_eq H hK x, Real.sqrt_sq (RKHS.powerFunction_nonneg X x)]
/-- **Power function pointwise error bound**: for any $v \in \mathcal{H}_K$ and its unregularized
kernel interpolant $s_v^0 = \mathrm{kernelInterpolant}\,H\,X\,(v \circ X)$, when $K(X, X)$ is
positive definite, $|v(x) - s_v^0(x)| \le P_{K, X}(x) \|v\|_{\mathcal{H}_K}$. -/
theorem abs_sub_kernelInterpolant_le_powerFunction_mul_norm {X : m → Ω}
    (hK : (RKHS.collocationMatrix H X).PosDef) (v : H) (x : Ω) :
    |v x - RKHS.kernelInterpolant H X (fun j ↦ v (X j)) x| ≤
      RKHS.powerFunction H X x * ‖v‖ :=
  RKHS.abs_sub_apply_le_powerFunction_mul_norm
    (RKHS.kernelInterpolant_mem_nodalSubspace H X (fun j ↦ v (X j)))
    (RKHS.kernelInterpolant_apply_node hK (fun j ↦ v (X j))) x
/-- Pointwise power-function error bound stated in terms of `regKernelInterpolant H X (v ∘ X) 0`. -/
theorem abs_sub_regKernelInterpolant_zero_le_powerFunction_mul_norm {X : m → Ω}
    (hK : (RKHS.collocationMatrix H X).PosDef) (v : H) (x : Ω) :
    |v x - regKernelInterpolant H X (fun j ↦ v (X j)) 0 x| ≤
      RKHS.powerFunction H X x * ‖v‖ := by
  rw [regKernelInterpolant_zero]
  exact abs_sub_kernelInterpolant_le_powerFunction_mul_norm H hK v x
end PowerFunctionBound

/-! ### 4. Vector-Valued Regularized Kernel Interpolation and Decoupling (Section 2.2) -/

section ProductRkhsNorm
variable {n_y : Type*} [Fintype n_y] (H : Type*) [NormedAddCommGroup H]

/-- The squared product RKHS norm
$\|u\|_{\mathcal{H}_K^{n_y}}^2 = \sum_{i=1}^{n_y} \|u_i\|_{\mathcal{H}_K}^2$ on $n_y \to H$. -/
noncomputable def vecRkhsNormSq (u : n_y → H) : ℝ := ∑ i, ‖u i‖ ^ 2
theorem vecRkhsNormSq_def (u : n_y → H) : vecRkhsNormSq H u = ∑ i, ‖u i‖ ^ 2 := by rfl
theorem vecRkhsNormSq_nonneg (u : n_y → H) : 0 ≤ vecRkhsNormSq H u :=
  Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
@[simp, grind =] theorem vecRkhsNormSq_zero : vecRkhsNormSq H (0 : n_y → H) = 0 := by
  simp [vecRkhsNormSq_def]
/-- Definiteness of `vecRkhsNormSq`: $\|u\|_{\mathcal{H}_K^{n_y}}^2 = 0 \leftrightarrow u = 0$. -/
theorem vecRkhsNormSq_eq_zero_iff {u : n_y → H} : vecRkhsNormSq H u = 0 ↔ u = 0 := by
  rw [vecRkhsNormSq_def, Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _]
  refine ⟨fun h ↦ funext fun i ↦ norm_eq_zero.mp (sq_eq_zero_iff.mp (h i (Finset.mem_univ i))),
    fun h i _ ↦ by simp [h]⟩

/-- The product RKHS norm
$\|u\|_{\mathcal{H}_K^{n_y}} = \sqrt{\sum_{i=1}^{n_y} \|u_i\|_{\mathcal{H}_K}^2}$ on $n_y \to H$. -/
noncomputable def vecRkhsNorm (u : n_y → H) : ℝ := Real.sqrt (vecRkhsNormSq H u)
theorem vecRkhsNorm_def (u : n_y → H) : vecRkhsNorm H u = Real.sqrt (vecRkhsNormSq H u) := by rfl
theorem vecRkhsNorm_nonneg (u : n_y → H) : 0 ≤ vecRkhsNorm H u := Real.sqrt_nonneg _
@[simp, grind =] theorem vecRkhsNorm_sq (u : n_y → H) :
    vecRkhsNorm H u ^ 2 = vecRkhsNormSq H u := Real.sq_sqrt (vecRkhsNormSq_nonneg H u)
/-- Definiteness of `vecRkhsNorm`: $\|u\|_{\mathcal{H}_K^{n_y}} = 0 \leftrightarrow u = 0$. -/
theorem vecRkhsNorm_eq_zero_iff {u : n_y → H} : vecRkhsNorm H u = 0 ↔ u = 0 := by
  rw [vecRkhsNorm_def, Real.sqrt_eq_zero (vecRkhsNormSq_nonneg H u), vecRkhsNormSq_eq_zero_iff]

variable [InnerProductSpace ℝ H]

/-- The inner product $\langle u, w \rangle_{\mathcal{H}_K^{n_y}} =
\sum_{i=1}^{n_y} \langle u_i, w_i \rangle_{\mathcal{H}_K}$ on $\mathcal{H}_K^{n_y}$. -/
noncomputable def vecRkhsInner (u w : n_y → H) : ℝ := ∑ i, ⟪u i, w i⟫_ℝ
theorem vecRkhsInner_def (u w : n_y → H) : vecRkhsInner H u w = ∑ i, ⟪u i, w i⟫_ℝ := by rfl
theorem vecRkhsInner_comm (u w : n_y → H) : vecRkhsInner H u w = vecRkhsInner H w u :=
  Finset.sum_congr rfl fun i _ ↦ real_inner_comm (w i) (u i)
theorem vecRkhsNormSq_eq_vecRkhsInner (u : n_y → H) :
    vecRkhsNormSq H u = vecRkhsInner H u u :=
  Finset.sum_congr rfl fun i _ ↦ (real_inner_self_eq_norm_sq (u i)).symm
end ProductRkhsNorm

section VectorValuedInterpolation
variable {Ω m n_y : Type*} [Fintype m] (H : Type*) [NormedAddCommGroup H]
  [InnerProductSpace ℝ H] [RKHS ℝ H Ω ℝ]

/-- The vector-valued regularized kernel interpolation objective functional
$J_\gamma^{\mathrm{vec}}(s) =
\sum_{j=1}^m \|y_j - s(x_j)\|_2^2 + \gamma \|s\|_{\mathcal{H}_K^{n_y}}^2$ for data matrix
$Y = [y_1 \cdots y_m] \in \mathbb{R}^{n_y \times m}$ and candidate $s \in \mathcal{H}_K^{n_y}$. -/
noncomputable def vecKernelObjective [Fintype n_y] (X : m → Ω) (Y : Matrix n_y m ℝ) (γ : ℝ)
    (s : n_y → H) : ℝ :=
  (∑ j, ∑ i, (Y i j - s i (X j)) ^ 2) + γ * vecRkhsNormSq H s
theorem vecKernelObjective_def [Fintype n_y] (X : m → Ω) (Y : Matrix n_y m ℝ) (γ : ℝ)
    (s : n_y → H) : vecKernelObjective H X Y γ s =
      (∑ j, ∑ i, (Y i j - s i (X j)) ^ 2) + γ * vecRkhsNormSq H s := by rfl
/-- Expression of `vecKernelObjective` in terms of Euclidean $2$-norms of column residuals
$\|y_j - s(x_j)\|_2^2$ on `EuclideanSpace ℝ n_y` and `vecRkhsNorm H s ^ 2`. -/
theorem vecKernelObjective_eq_sum_euclideanNorm_sq [Fintype n_y] (X : m → Ω)
    (Y : Matrix n_y m ℝ) (γ : ℝ) (s : n_y → H) :
    vecKernelObjective H X Y γ s =
      (∑ j, ‖WithLp.toLp 2 (fun i ↦ Y i j - s i (X j))‖ ^ 2) + γ * vecRkhsNorm H s ^ 2 := by
  rw [vecKernelObjective_def, vecRkhsNorm_sq]; congr 1
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  rw [EuclideanSpace.norm_sq_eq]
  refine Finset.sum_congr rfl fun i _ ↦ (Real.norm_eq_abs _).symm ▸ (sq_abs _).symm
/-- **Componentwise decoupling identity**: the vector-valued regularized kernel objective decouples
into the sum of $n_y$ independent scalar regularized kernel objectives:
$J_\gamma^{\mathrm{vec}}(s) = \sum_{i=1}^{n_y} J_\gamma(s_i; Y_{i, :})$. -/
theorem vecKernelObjective_eq_sum_scalarKernelObjective [Fintype n_y] (X : m → Ω)
    (Y : Matrix n_y m ℝ) (γ : ℝ) (s : n_y → H) :
    vecKernelObjective H X Y γ s =
      ∑ i, scalarKernelObjective H X (fun j ↦ Y i j) γ (s i) := by
  simp only [vecKernelObjective_def, vecRkhsNormSq_def, scalarKernelObjective_def]
  rw [Finset.sum_comm, Finset.mul_sum, ← Finset.sum_add_distrib]

variable [CompleteSpace H]

/-- Vector-valued nodal kernel combination $s \in \mathcal{H}_K^{n_y}$ with coefficient matrix
$\Omega_{\mathrm{mat}} \in \mathbb{R}^{m \times n_y}$. -/
noncomputable def vecNodalKernelComb (X : m → Ω) (Ω_mat : Matrix m n_y ℝ) : n_y → H :=
  fun i ↦ nodalKernelComb H X (fun j ↦ Ω_mat j i)
theorem vecNodalKernelComb_def (X : m → Ω) (Ω_mat : Matrix m n_y ℝ) :
    vecNodalKernelComb H X Ω_mat = fun i ↦ nodalKernelComb H X (fun j ↦ Ω_mat j i) := by rfl
/-- Pointwise evaluation: $s(x) = \Omega_{\mathrm{mat}}^{\mathsf{T}} K(X, x)$. -/
theorem vecNodalKernelComb_apply (X : m → Ω) (Ω_mat : Matrix m n_y ℝ) (x : Ω) :
    (fun i ↦ vecNodalKernelComb H X Ω_mat i x) = Ω_matᵀ *ᵥ kernelEvalVec H X x := by
  ext i; simp [vecNodalKernelComb_def, Matrix.mulVec, Matrix.transpose_apply]
/-- Trace formula for the squared product RKHS norm of a vector nodal kernel combination:
$\|s\|_{\mathcal{H}_K^{n_y}}^2 =
\mathrm{tr}(\Omega_{\mathrm{mat}}^{\mathsf{T}} K(X, X)\Omega_{\mathrm{mat}})$. -/
theorem vecRkhsNormSq_vecNodalKernelComb [Fintype n_y] (X : m → Ω) (Ω_mat : Matrix m n_y ℝ) :
    vecRkhsNormSq H (vecNodalKernelComb H X Ω_mat) =
      Matrix.trace (Ω_matᵀ * RKHS.collocationMatrix H X * Ω_mat) := by
  rw [vecRkhsNormSq_def, Matrix.trace]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [vecNodalKernelComb_def, norm_nodalKernelComb_sq]
  simp only [Matrix.diag_apply, Matrix.mul_apply, Matrix.transpose_apply, dotProduct,
    Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ by ring

variable [DecidableEq m]

/-- The regularized coefficient matrix
$\Omega_{\mathrm{mat}} = (K(X, X) + \gamma I)^{-1} Y^{\mathsf{T}} \in \mathbb{R}^{m \times n_y}$. -/
noncomputable def vecRegKernelCoeffMatrix (X : m → Ω) (Y : Matrix n_y m ℝ) (γ : ℝ) :
    Matrix m n_y ℝ := (regKernelMatrix H X γ)⁻¹ * Yᵀ
theorem vecRegKernelCoeffMatrix_def (X : m → Ω) (Y : Matrix n_y m ℝ) (γ : ℝ) :
    vecRegKernelCoeffMatrix H X Y γ = (regKernelMatrix H X γ)⁻¹ * Yᵀ := by rfl
/-- The $i$-th column of `vecRegKernelCoeffMatrix H X Y γ` equals `regKernelCoeffs` for row $i$. -/
theorem vecRegKernelCoeffMatrix_col (X : m → Ω) (Y : Matrix n_y m ℝ) (γ : ℝ) (i : n_y) :
    (fun j ↦ vecRegKernelCoeffMatrix H X Y γ j i) =
      regKernelCoeffs H X (fun j ↦ Y i j) γ := by
  ext j
  simp [vecRegKernelCoeffMatrix_def, regKernelCoeffs_def, Matrix.mul_apply, Matrix.mulVec,
    dotProduct]
/-- For $\gamma > 0$, `vecRegKernelCoeffMatrix H X Y γ` solves
$(K(X, X) + \gamma I)\Omega_{\mathrm{mat}} = Y^{\mathsf{T}}$. -/
theorem regKernelMatrix_mul_vecRegKernelCoeffMatrix (X : m → Ω) (Y : Matrix n_y m ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    regKernelMatrix H X γ * vecRegKernelCoeffMatrix H X Y γ = Yᵀ := by
  have hPD := posDef_regKernelMatrix H X hγ
  rw [vecRegKernelCoeffMatrix_def, ← Matrix.mul_assoc,
    Matrix.mul_nonsing_inv _ ((Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit), Matrix.one_mul]
/-- For $\gamma > 0$, $(K(X, X) + \gamma I)\Omega_{\mathrm{mat}} = Y^{\mathsf{T}}$ holds iff
$\Omega_{\mathrm{mat}} = \mathrm{vecRegKernelCoeffMatrix}\,H\,X\,Y\,\gamma$. -/
theorem regKernelMatrix_mul_eq_iff (X : m → Ω) (Ω_mat : Matrix m n_y ℝ) (Y : Matrix n_y m ℝ)
    {γ : ℝ} (hγ : 0 < γ) :
    regKernelMatrix H X γ * Ω_mat = Yᵀ ↔ Ω_mat = vecRegKernelCoeffMatrix H X Y γ := by
  have hPD := posDef_regKernelMatrix H X hγ
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ regKernelMatrix_mul_vecRegKernelCoeffMatrix H X Y hγ⟩
  rw [vecRegKernelCoeffMatrix_def, ← h, ← Matrix.mul_assoc,
    Matrix.nonsing_inv_mul _ ((Matrix.isUnit_iff_isUnit_det _).mp hPD.isUnit), Matrix.one_mul]

/-- The vector-valued regularized kernel interpolant
$s_v^\gamma = (s_{v_1}^\gamma, \dots, s_{v_{n_y}}^\gamma) \in \mathcal{H}_K^{n_y}$. -/
noncomputable def vecRegKernelInterpolant (X : m → Ω) (Y : Matrix n_y m ℝ) (γ : ℝ) : n_y → H :=
  fun i ↦ regKernelInterpolant H X (fun j ↦ Y i j) γ
theorem vecRegKernelInterpolant_def (X : m → Ω) (Y : Matrix n_y m ℝ) (γ : ℝ) :
    vecRegKernelInterpolant H X Y γ =
      fun i ↦ regKernelInterpolant H X (fun j ↦ Y i j) γ := by rfl
/-- Representation of `vecRegKernelInterpolant` as `vecNodalKernelComb`. -/
theorem vecRegKernelInterpolant_eq_vecNodalKernelComb (X : m → Ω) (Y : Matrix n_y m ℝ) (γ : ℝ) :
    vecRegKernelInterpolant H X Y γ =
      vecNodalKernelComb H X (vecRegKernelCoeffMatrix H X Y γ) :=
  funext fun i ↦ congrArg (nodalKernelComb H X) (vecRegKernelCoeffMatrix_col H X Y γ i).symm
/-- **Vector Representer Theorem (pointwise evaluation formula)**:
$s_v^\gamma(x) = \Omega_{\mathrm{mat}}^{\mathsf{T}} K(X, x)$. -/
theorem vecRegKernelInterpolant_apply (X : m → Ω) (Y : Matrix n_y m ℝ) (γ : ℝ) (x : Ω) :
    (fun i ↦ vecRegKernelInterpolant H X Y γ i x) =
      (vecRegKernelCoeffMatrix H X Y γ)ᵀ *ᵥ kernelEvalVec H X x := by
  rw [vecRegKernelInterpolant_eq_vecNodalKernelComb, vecNodalKernelComb_apply]

variable [Fintype n_y]

/-- Trace formula for the squared product RKHS norm of `vecRegKernelInterpolant H X Y γ`:
$\|s_v^\gamma\|_{\mathcal{H}_K^{n_y}}^2 =
\mathrm{tr}(\Omega_{\mathrm{mat}}^{\mathsf{T}} K(X, X)\Omega_{\mathrm{mat}})$. -/
theorem vecRkhsNormSq_vecRegKernelInterpolant (X : m → Ω) (Y : Matrix n_y m ℝ) (γ : ℝ) :
    vecRkhsNormSq H (vecRegKernelInterpolant H X Y γ) =
      Matrix.trace ((vecRegKernelCoeffMatrix H X Y γ)ᵀ * RKHS.collocationMatrix H X *
        vecRegKernelCoeffMatrix H X Y γ) := by
  rw [vecRegKernelInterpolant_eq_vecNodalKernelComb, vecRkhsNormSq_vecNodalKernelComb]
/-- Exact quadratic completion-of-squares identity for the vector regularized kernel objective
($\gamma > 0$). -/
theorem vecKernelObjective_sub_vecRegKernelInterpolant (X : m → Ω) (Y : Matrix n_y m ℝ)
    {γ : ℝ} (hγ : 0 < γ) (s : n_y → H) :
    vecKernelObjective H X Y γ s -
        vecKernelObjective H X Y γ (vecRegKernelInterpolant H X Y γ) =
      (∑ j, ∑ i, (s i (X j) - vecRegKernelInterpolant H X Y γ i (X j)) ^ 2) +
        γ * vecRkhsNormSq H (fun i ↦ s i - vecRegKernelInterpolant H X Y γ i) := by
  rw [vecKernelObjective_eq_sum_scalarKernelObjective,
    vecKernelObjective_eq_sum_scalarKernelObjective, ← Finset.sum_sub_distrib]
  have hsum :
      (∑ i, (scalarKernelObjective H X (fun j ↦ Y i j) γ (s i) -
        scalarKernelObjective H X (fun j ↦ Y i j) γ (vecRegKernelInterpolant H X Y γ i))) =
      ∑ i, ((∑ j, (s i (X j) - vecRegKernelInterpolant H X Y γ i (X j)) ^ 2) +
        γ * ‖s i - vecRegKernelInterpolant H X Y γ i‖ ^ 2) :=
    Finset.sum_congr rfl fun i _ ↦
      scalarKernelObjective_sub_regKernelInterpolant H X (fun j ↦ Y i j) hγ (s i)
  rw [hsum, Finset.sum_add_distrib, Finset.sum_comm, ← Finset.mul_sum, ← vecRkhsNormSq_def]
/-- **Vector Representer Theorem (global optimality)**: for every $\gamma > 0$ and every
$s \in \mathcal{H}_K^{n_y}$,
$J_\gamma^{\mathrm{vec}}(s_v^\gamma) \le J_\gamma^{\mathrm{vec}}(s)$. -/
theorem vecKernelObjective_vecRegKernelInterpolant_le (X : m → Ω) (Y : Matrix n_y m ℝ)
    {γ : ℝ} (hγ : 0 < γ) (s : n_y → H) :
    vecKernelObjective H X Y γ (vecRegKernelInterpolant H X Y γ) ≤
      vecKernelObjective H X Y γ s := by
  rw [vecKernelObjective_eq_sum_scalarKernelObjective,
    vecKernelObjective_eq_sum_scalarKernelObjective]
  exact Finset.sum_le_sum fun i _ ↦
    scalarKernelObjective_regKernelInterpolant_le H X (fun j ↦ Y i j) hγ (s i)
/-- **Vector Representer Theorem (uniqueness of the global minimizer)**: for $\gamma > 0$,
$J_\gamma^{\mathrm{vec}}(s) = J_\gamma^{\mathrm{vec}}(s_v^\gamma)$ if and only if
$s = s_v^\gamma$. -/
theorem vecKernelObjective_eq_iff (X : m → Ω) (Y : Matrix n_y m ℝ) {γ : ℝ} (hγ : 0 < γ)
    (s : n_y → H) :
    vecKernelObjective H X Y γ s =
      vecKernelObjective H X Y γ (vecRegKernelInterpolant H X Y γ) ↔
        s = vecRegKernelInterpolant H X Y γ := by
  refine ⟨fun heq ↦ ?_, fun h ↦ h ▸ rfl⟩
  have hsub := vecKernelObjective_sub_vecRegKernelInterpolant H X Y hγ s
  rw [heq, sub_self] at hsub
  have h1 : 0 ≤ ∑ j, ∑ i, (s i (X j) - vecRegKernelInterpolant H X Y γ i (X j)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have h2 : 0 ≤ vecRkhsNormSq H (fun i ↦ s i - vecRegKernelInterpolant H X Y γ i) :=
    vecRkhsNormSq_nonneg H _
  have hnorm0 : vecRkhsNormSq H (fun i ↦ s i - vecRegKernelInterpolant H X Y γ i) = 0 := by
    nlinarith
  have hzero := (vecRkhsNormSq_eq_zero_iff H).mp hnorm0
  exact funext fun i ↦ sub_eq_zero.mp (congr_fun hzero i)
/-- Full characterization of the unique global minimizer of `vecKernelObjective H X Y γ` for
$\gamma > 0$. -/
theorem isMinOn_vecKernelObjective_iff (X : m → Ω) (Y : Matrix n_y m ℝ) {γ : ℝ} (hγ : 0 < γ)
    (s : n_y → H) :
    (∀ s' : n_y → H, vecKernelObjective H X Y γ s ≤ vecKernelObjective H X Y γ s') ↔
      s = vecRegKernelInterpolant H X Y γ := by
  refine ⟨fun hmin ↦ ?_,
    fun h s' ↦ h ▸ vecKernelObjective_vecRegKernelInterpolant_le H X Y hγ s'⟩
  exact (vecKernelObjective_eq_iff H X Y hγ s).mp
    (le_antisymm (hmin _) (vecKernelObjective_vecRegKernelInterpolant_le H X Y hγ s))
end VectorValuedInterpolation

/-! ### 5. Weighted Vector Power Function Error Bound (Corollary 2.2) -/

section VectorPowerFunctionBound
variable {Ω m n_y : Type*} [Fintype m] [DecidableEq m] (H : Type*)
  [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [RKHS ℝ H Ω ℝ]

/-- The unregularized ($\gamma = 0$) vector-valued kernel interpolant
$s_v^0 = (s_{v_1}^0, \dots, s_{v_{n_y}}^0) \in \mathcal{H}_K^{n_y}$ of a target
$v \in \mathcal{H}_K^{n_y}$ at sample nodes $X : m \to \Omega$. -/
noncomputable def vecKernelInterpolant (X : m → Ω) (v : n_y → H) : n_y → H :=
  fun i ↦ RKHS.kernelInterpolant H X (fun j ↦ v i (X j))
theorem vecKernelInterpolant_def (X : m → Ω) (v : n_y → H) :
    vecKernelInterpolant H X v =
      fun i ↦ RKHS.kernelInterpolant H X (fun j ↦ v i (X j)) := by rfl
/-- Compatibility between `vecKernelInterpolant H X v` and `vecRegKernelInterpolant ... 0`. -/
theorem vecKernelInterpolant_eq_vecRegKernelInterpolant_zero (X : m → Ω) (v : n_y → H) :
    vecKernelInterpolant H X v =
      vecRegKernelInterpolant H X (Matrix.of fun i j ↦ v i (X j)) 0 := by
  ext i; simp [vecKernelInterpolant_def, vecRegKernelInterpolant_def]
/-- Nodal exactness of `vecKernelInterpolant H X v` when $K(X, X)$ is positive definite:
$s_v^0(x_j) = v(x_j)$ for every component $i$ and node $j$. -/
theorem vecKernelInterpolant_apply_node {X : m → Ω} (hK : (RKHS.collocationMatrix H X).PosDef)
    (v : n_y → H) (i : n_y) (j : m) :
    vecKernelInterpolant H X v i (X j) = v i (X j) :=
  RKHS.kernelInterpolant_apply_node hK (fun k ↦ v i (X k)) j

variable [Fintype n_y]

/-- Componentwise sum-of-squares error bound for `vecKernelInterpolant H X v` when $K(X, X)$ is
positive definite:
$\sum_{i=1}^{n_y} |v_i(x) - s_{v_i}^0(x)|^2 \le P_{K, X}(x)^2 \|v\|_{\mathcal{H}_K^{n_y}}^2$. -/
theorem sum_sub_vecKernelInterpolant_sq_le {X : m → Ω}
    (hK : (RKHS.collocationMatrix H X).PosDef) (v : n_y → H) (x : Ω) :
    (∑ i, (v i x - vecKernelInterpolant H X v i x) ^ 2) ≤
      RKHS.powerFunction H X x ^ 2 * vecRkhsNormSq H v := by
  rw [vecRkhsNormSq_def, Finset.mul_sum]
  refine Finset.sum_le_sum fun i _ ↦ ?_
  have h1 := abs_sub_kernelInterpolant_le_powerFunction_mul_norm H hK (v i) x
  have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
  rw [sq_abs, mul_pow] at h2; exact h2
/-- Euclidean $2$-norm error bound for `vecKernelInterpolant H X v` on `EuclideanSpace ℝ n_y`:
$\|v(x) - s_v^0(x)\|_2 \le P_{K, X}(x) \|v\|_{\mathcal{H}_K^{n_y}}$. -/
theorem euclideanNorm_sub_vecKernelInterpolant_le {X : m → Ω}
    (hK : (RKHS.collocationMatrix H X).PosDef) (v : n_y → H) (x : Ω) :
    ‖WithLp.toLp 2 (fun i ↦ v i x - vecKernelInterpolant H X v i x)‖ ≤
      RKHS.powerFunction H X x * vecRkhsNorm H v := by
  refine (sq_le_sq₀ (norm_nonneg _)
    (mul_nonneg (RKHS.powerFunction_nonneg X x) (vecRkhsNorm_nonneg H v))).mp ?_
  rw [EuclideanSpace.norm_sq_eq, mul_pow, vecRkhsNorm_sq]
  have hsum : (∑ i, ‖v i x - vecKernelInterpolant H X v i x‖ ^ 2) =
      ∑ i, (v i x - vecKernelInterpolant H X v i x) ^ 2 :=
    Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
  rw [hsum]; exact sum_sub_vecKernelInterpolant_sq_le H hK v x

variable [DecidableEq n_y]

/-- Under a Cholesky/Gram factorization $M = L L^{\mathsf{T}}$, the weighted quadratic norm
$\|w\|_M$ (`Matrix.qNorm M w`) equals the Euclidean $2$-norm $\|L^{\mathsf{T}} w\|_2$. -/
theorem qNorm_eq_norm_transpose_toEuclideanLin {M L : Matrix n_y n_y ℝ} (hML : M = L * Lᵀ)
    (w : n_y → ℝ) :
    Matrix.qNorm M w = ‖Lᵀ.toEuclideanLin (WithLp.toLp 2 w)‖ := by
  have hfactor : (Lᵀ)ᵀ * Lᵀ = M := by rw [Matrix.transpose_transpose, hML]
  rw [Matrix.qNorm_eq_weightedNorm, Matrix.weightedNorm_eq_norm_toEuclideanLin hfactor]
/-- Under $M = L L^{\mathsf{T}}$, the weighted norm $\|w\|_M$ is bounded by $\|L\|_2 \|w\|_2$. -/
theorem qNorm_le_l2_opNorm_mul_euclideanNorm {M L : Matrix n_y n_y ℝ} (hML : M = L * Lᵀ)
    (w : n_y → ℝ) : Matrix.qNorm M w ≤ ‖L‖ * ‖WithLp.toLp 2 w‖ := by
  rw [qNorm_eq_norm_transpose_toEuclideanLin hML w, ← Matrix.l2_opNorm_transpose L]
  exact Matrix.norm_toEuclideanLin_le Lᵀ (WithLp.toLp 2 w)
/-- Under $M = L L^{\mathsf{T}}$, `Matrix.qOpNormFromTo (1 : Matrix n_y n_y ℝ) M 1 = ‖L‖`. -/
theorem qOpNormFromTo_one_eq_l2_opNorm {M L : Matrix n_y n_y ℝ} (hML : M = L * Lᵀ) :
    Matrix.qOpNormFromTo (1 : Matrix n_y n_y ℝ) M (1 : Matrix n_y n_y ℝ) = ‖L‖ := by
  have hM_psd : M.PosSemidef := by
    rw [hML]
    simpa only [conjTranspose_eq_transpose_of_trivial] using
      Matrix.posSemidef_self_mul_conjTranspose L
  have hq1 : ∀ w : n_y → ℝ, Matrix.qNorm (1 : Matrix n_y n_y ℝ) w = ‖WithLp.toLp 2 w‖ := fun w ↦ by
    rw [Matrix.qNorm_eq_weightedNorm, Matrix.weightedNorm_one]
  refine le_antisymm ?_ ?_
  · refine Matrix.qOpNormFromTo_le_of_forall_le (norm_nonneg L) fun w ↦ ?_
    rw [Matrix.one_mulVec, hq1 w]; exact qNorm_le_l2_opNorm_mul_euclideanNorm hML w
  · rw [← Matrix.l2_opNorm_transpose L]
    refine Matrix.l2_opNorm_le_of_forall_norm_toEuclideanLin_le
      (Matrix.qOpNormFromTo_nonneg (1 : Matrix n_y n_y ℝ) M (1 : Matrix n_y n_y ℝ)) fun y ↦ ?_
    calc
      ‖Lᵀ.toEuclideanLin y‖ = Matrix.qNorm M ((1 : Matrix n_y n_y ℝ) *ᵥ y.ofLp) := by
        rw [Matrix.one_mulVec, qNorm_eq_norm_transpose_toEuclideanLin hML y.ofLp]
      _ ≤ Matrix.qOpNormFromTo (1 : Matrix n_y n_y ℝ) M (1 : Matrix n_y n_y ℝ) *
            Matrix.qNorm (1 : Matrix n_y n_y ℝ) y.ofLp :=
        Matrix.qNorm_mulVec_le_qOpNormFromTo Matrix.PosDef.one hM_psd
          (1 : Matrix n_y n_y ℝ) y.ofLp
      _ = Matrix.qOpNormFromTo (1 : Matrix n_y n_y ℝ) M (1 : Matrix n_y n_y ℝ) * ‖y‖ := by
        rw [hq1 y.ofLp]
/-- **Weighted vector power-function error bound**: for any $v \in \mathcal{H}_K^{n_y}$, any
weighting matrix $M = L L^{\mathsf{T}} \in \mathbb{R}^{n_y \times n_y}$, and positive-definite
collocation matrix $K(X, X)$,
$\|v(x) - s_v^0(x)\|_M \le P_{K, X}(x) \|L\|_2 \|v\|_{\mathcal{H}_K^{n_y}}$ for all
$x \in \Omega$. -/
theorem qNorm_sub_vecKernelInterpolant_le {X : m → Ω}
    (hK : (RKHS.collocationMatrix H X).PosDef) {M L : Matrix n_y n_y ℝ} (hML : M = L * Lᵀ)
    (v : n_y → H) (x : Ω) :
    Matrix.qNorm M (fun i ↦ v i x - vecKernelInterpolant H X v i x) ≤
      RKHS.powerFunction H X x * ‖L‖ * vecRkhsNorm H v := by
  calc
    Matrix.qNorm M (fun i ↦ v i x - vecKernelInterpolant H X v i x)
      ≤ ‖L‖ * ‖WithLp.toLp 2 (fun i ↦ v i x - vecKernelInterpolant H X v i x)‖ :=
        qNorm_le_l2_opNorm_mul_euclideanNorm hML _
    _ ≤ ‖L‖ * (RKHS.powerFunction H X x * vecRkhsNorm H v) :=
        mul_le_mul_of_nonneg_left (euclideanNorm_sub_vecKernelInterpolant_le H hK v x)
          (norm_nonneg L)
    _ = RKHS.powerFunction H X x * ‖L‖ * vecRkhsNorm H v := by ring
/-- Weighted vector power-function error bound stated explicitly with
`‖Lᵀ.toEuclideanLin.toContinuousLinearMap‖`. -/
theorem qNorm_sub_vecKernelInterpolant_le_toEuclideanLin {X : m → Ω}
    (hK : (RKHS.collocationMatrix H X).PosDef) {M L : Matrix n_y n_y ℝ} (hML : M = L * Lᵀ)
    (v : n_y → H) (x : Ω) :
    Matrix.qNorm M (fun i ↦ v i x - vecKernelInterpolant H X v i x) ≤
      RKHS.powerFunction H X x * ‖Lᵀ.toEuclideanLin.toContinuousLinearMap‖ *
        vecRkhsNorm H v := by
  have heq : ‖Lᵀ.toEuclideanLin.toContinuousLinearMap‖ = ‖L‖ :=
    (Matrix.l2_opNorm_def Lᵀ).symm.trans (Matrix.l2_opNorm_transpose L)
  rw [heq]; exact qNorm_sub_vecKernelInterpolant_le H hK hML v x
/-- Weighted vector power-function error bound stated in terms of
`Matrix.qOpNormFromTo (1 : Matrix n_y n_y ℝ) M 1`. -/
theorem qNorm_sub_vecKernelInterpolant_le_qOpNormFromTo {X : m → Ω}
    (hK : (RKHS.collocationMatrix H X).PosDef) {M L : Matrix n_y n_y ℝ} (hML : M = L * Lᵀ)
    (v : n_y → H) (x : Ω) :
    Matrix.qNorm M (fun i ↦ v i x - vecKernelInterpolant H X v i x) ≤
      RKHS.powerFunction H X x *
        Matrix.qOpNormFromTo (1 : Matrix n_y n_y ℝ) M (1 : Matrix n_y n_y ℝ) *
        vecRkhsNorm H v := by
  rw [qOpNormFromTo_one_eq_l2_opNorm hML]
  exact qNorm_sub_vecKernelInterpolant_le H hK hML v x
end VectorPowerFunctionBound

/-- **Weighted vector power-function error bound (general native-space interpolant form)**: for any
$v \in \mathcal{H}_K^{n_y}$ and any componentwise nodal-subspace interpolant
$s \in (\mathcal{V}_X)^{n_y}$ matching $v$ at $X$, with weighting matrix $M = L L^{\mathsf{T}}$,
$\|v(x) - s(x)\|_M \le P_{K, X}(x) \|L\|_2 \|v\|_{\mathcal{H}_K^{n_y}}$ for all $x \in \Omega$. -/
theorem qNorm_sub_vecKernelInterpolant_le_of_interpolates {Ω m n_y : Type*} [Fintype m]
    [Fintype n_y] [DecidableEq n_y] (H : Type*) [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [RKHS ℝ H Ω ℝ] {M L : Matrix n_y n_y ℝ} (hML : M = L * Lᵀ)
    (X : m → Ω) (v s : n_y → H)
    (hs_mem : ∀ i : n_y, s i ∈ RKHS.nodalSubspace H X)
    (hs_interp : ∀ (i : n_y) (j : m), s i (X j) = v i (X j)) (x : Ω) :
    Matrix.qNorm M (fun i ↦ v i x - s i x) ≤
      RKHS.powerFunction H X x * ‖L‖ * vecRkhsNorm H v := by
  have hsum : (∑ i, (v i x - s i x) ^ 2) ≤
      RKHS.powerFunction H X x ^ 2 * vecRkhsNormSq H v := by
    rw [vecRkhsNormSq_def, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have h1 := RKHS.abs_sub_apply_le_powerFunction_mul_norm (hs_mem i) (hs_interp i) x
    have h2 := pow_le_pow_left₀ (abs_nonneg _) h1 2
    rw [sq_abs, mul_pow] at h2; exact h2
  have heuc : ‖WithLp.toLp 2 (fun i ↦ v i x - s i x)‖ ≤
      RKHS.powerFunction H X x * vecRkhsNorm H v := by
    refine (sq_le_sq₀ (norm_nonneg _)
      (mul_nonneg (RKHS.powerFunction_nonneg X x) (vecRkhsNorm_nonneg H v))).mp ?_
    rw [EuclideanSpace.norm_sq_eq, mul_pow, vecRkhsNorm_sq]
    have hnorm : (∑ i, ‖v i x - s i x‖ ^ 2) = ∑ i, (v i x - s i x) ^ 2 :=
      Finset.sum_congr rfl fun _ _ ↦ by rw [Real.norm_eq_abs, sq_abs]
    rw [hnorm]; exact hsum
  calc
    Matrix.qNorm M (fun i ↦ v i x - s i x)
      ≤ ‖L‖ * ‖WithLp.toLp 2 (fun i ↦ v i x - s i x)‖ :=
        qNorm_le_l2_opNorm_mul_euclideanNorm hML _
    _ ≤ ‖L‖ * (RKHS.powerFunction H X x * vecRkhsNorm H v) :=
        mul_le_mul_of_nonneg_left heuc (norm_nonneg L)
    _ = RKHS.powerFunction H X x * ‖L‖ * vecRkhsNorm H v := by ring

end Papers.arxiv_2506_10224
