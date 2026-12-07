module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Adrienne M. Propp, Jonas A. Actor, Elise
   Walker, Houman Owhadi, Nathaniel Trask, Daniel M. Tartakovsky, "Discovery of Probabilistic
   Dirichlet-to-Neumann Maps on Graphs", arXiv:2506.02337 (v2),
   https://arxiv.org/abs/2506.02337. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.EuclideanDist
public import Mathlib.Analysis.InnerProductSpace.Reproducing
public import Mathlib.Basic.Real.Basic
public import Mathlib.LinearAlgebra.Matrix.PosDef

import Mathlib.Analysis.InnerProductSpace.Projection.Submodule
import Mathlib.Analysis.Matrix.Order
import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Data.Matrix.Mul
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Order.Bounds.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# RKHS Optimal Recovery and Regularized Kernel Ridge Minimization

This module formalizes the reproducing kernel Hilbert space (RKHS) optimal recovery results
for Gaussian process regression in Propp et al., *Discovery of Probabilistic Dirichlet-to-Neumann
Maps on Graphs* (`arXiv:2506.02337v2`): the squared-exponential RBF kernel, the finite-data
representer reduction, the closed-form value of the regularized GP recovery objective, and the
quadratic form bound for the RKHS norm of the posterior kernel section.

## Main declarations

- `rbfKernel`: squared-exponential RBF kernel `K(x, y) = exp(-‖x - y‖₂² / ℓ)`.
- `scalarKernel`, `scalarKerFun`, `gramMatrix`, `regularizedGramMatrix`: scalar RKHS kernel
  evaluation, Gram matrix `K(X, X)`, and Tikhonov-regularized Gram matrix `K(X, X) + σ_ε² I`.
- `representer_gpRecovery`: finite-sample representer inequality showing that orthogonal
  projection onto `span {K(x_i, ·) | i}` never increases the regularized GP recovery objective.
- `thm_inner_min`: closed-form minimum `ℓ(X; Y) = Yᵀ (K(X, X) + σ_ε² I)⁻¹ Y` of the noisy GP
  recovery problem over `H_K`.
- `lem_reproducing_property_example`: upper bound
  `‖K(·, X) (K(X, X) + σ_ε² I)⁻¹ K(X, x)‖_{H_K}² ≤ K(X, x)ᵀ (K(X, X) + σ_ε² I)⁻¹ K(X, x)`.

## Source correspondence

- `optimal_recovery.tex:48-50` (Equation 10, squared exponential RBF kernel): `rbfKernel`.
- `optimal_recovery.tex:61-63` (Equation 12, noisy GP recovery objective): `gpRecoveryObj`.
- `optimal_recovery.tex:68-78` and `appendix.tex:3-46` (Theorem 1):
  `gpRecoveryObj_ge_closedForm`, `gpRecoveryObj_minimizer`, and `thm_inner_min`.
- `appendix.tex:49-71` (Lemma 1):
  `norm_posteriorKernelSection_sq_eq` and `lem_reproducing_property_example`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2506_02337

open scoped Matrix

/-- **Squared exponential RBF kernel (`optimal_recovery.tex:49`)**:
`K(x, y) = exp(-‖x - y‖₂² / ℓ)` on `EuclideanSpace ℝ (Fin d)`. -/
noncomputable def rbfKernel {d : ℕ} (ℓ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) : ℝ :=
  Real.exp (-‖x - y‖ ^ 2 / ℓ)

theorem rbfKernel_def {d : ℕ} (ℓ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    rbfKernel ℓ x y = Real.exp (-‖x - y‖ ^ 2 / ℓ) := by
  rfl

@[simp]
theorem rbfKernel_self {d : ℕ} (ℓ : ℝ) (x : EuclideanSpace ℝ (Fin d)) :
    rbfKernel ℓ x x = 1 := by
  simp [rbfKernel]

theorem rbfKernel_symm {d : ℕ} (ℓ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    rbfKernel ℓ x y = rbfKernel ℓ y x := by
  simp only [rbfKernel, norm_sub_rev]

theorem rbfKernel_pos {d : ℕ} (ℓ : ℝ) (x y : EuclideanSpace ℝ (Fin d)) :
    0 < rbfKernel ℓ x y :=
  Real.exp_pos _

section ScalarRKHS

variable (H : Type*) {X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- Scalar kernel evaluation `K(x, y)` of a real-valued RKHS `H` on `X`. -/
noncomputable def scalarKernel (x y : X) : ℝ :=
  RKHS.kernel H x y 1

/-- Canonical kernel section `K(x, ·) ∈ H` representing point evaluation at `x : X`. -/
noncomputable def scalarKerFun (x : X) : H :=
  RKHS.kerFun H x 1

@[simp]
theorem inner_scalarKerFun (f : H) (x : X) :
    inner ℝ f (scalarKerFun H x) = f x := by
  simp [scalarKerFun]

@[simp]
theorem scalarKerFun_inner (x : X) (f : H) :
    inner ℝ (scalarKerFun H x) f = f x := by
  simp [scalarKerFun]

@[simp]
theorem scalarKernel_apply (x y : X) :
    scalarKernel H x y = scalarKerFun H y x := by
  simp [scalarKernel, scalarKerFun]

theorem scalarKernel_symm (x y : X) :
    scalarKernel H x y = scalarKernel H y x := by
  have h1 : inner ℝ (RKHS.kernel H x y 1) (1 : ℝ) =
      inner ℝ (RKHS.kerFun H y 1) (RKHS.kerFun H x 1) :=
    RKHS.kernel_inner H x y 1 1
  have h2 : inner ℝ (RKHS.kernel H y x 1) (1 : ℝ) =
      inner ℝ (RKHS.kerFun H x 1) (RKHS.kerFun H y 1) :=
    RKHS.kernel_inner H y x 1 1
  simp only [RCLike.inner_apply, conj_trivial, one_mul] at h1 h2
  rw [scalarKernel, scalarKernel, h1, real_inner_comm, ← h2]

/-- Gram matrix `K(X, X)` with `(i, j)`-entry `K(x_i, x_j)`. -/
noncomputable def gramMatrix {ι : Type*} (xs : ι → X) : Matrix ι ι ℝ :=
  Matrix.of fun i j ↦ scalarKernel H (xs i) (xs j)

@[simp]
theorem gramMatrix_apply {ι : Type*} (xs : ι → X) (i j : ι) :
    gramMatrix H xs i j = scalarKernel H (xs i) (xs j) := by
  rfl

/-- Cross-covariance column vector `K(X, x)` with `i`-th entry `K(x_i, x)`. -/
noncomputable def kernelCrossVec {ι : Type*} (xs : ι → X) (x : X) : ι → ℝ :=
  fun i ↦ scalarKernel H (xs i) x

@[simp]
theorem kernelCrossVec_apply {ι : Type*} (xs : ι → X) (x : X) (i : ι) :
    kernelCrossVec H xs x i = scalarKernel H (xs i) x := by
  rfl

/-- The Gram matrix `K(X, X)` of an RKHS is symmetric positive semidefinite. -/
theorem gramMatrix_posSemidef {ι : Type*} (xs : ι → X) :
    (gramMatrix H xs).PosSemidef := by
  refine ⟨?_, fun c ↦ ?_⟩
  · ext i j
    simp only [Matrix.conjTranspose_apply, star_trivial, gramMatrix_apply]
    exact scalarKernel_symm H (xs j) (xs i)
  · let g : H := c.sum fun i ci ↦ ci • scalarKerFun H (xs i)
    have hnonneg : 0 ≤ inner ℝ g g := real_inner_self_nonneg
    have hexpand : inner ℝ g g =
        c.sum fun i ci ↦ c.sum fun j cj ↦ star ci * gramMatrix H xs i j * cj := by
      simp only [g, Finsupp.sum_inner, Finsupp.inner_sum, inner_smul_left, inner_smul_right,
        scalarKerFun_inner, gramMatrix_apply, scalarKernel_apply, star_trivial,
        RCLike.conj_to_real]
      refine Finsupp.sum_congr fun i _ ↦ ?_
      rw [Finsupp.mul_sum]
      refine Finsupp.sum_congr fun j _ ↦ ?_
      rw [← scalarKernel_apply, ← scalarKernel_apply, scalarKernel_symm H (xs i) (xs j)]
      ring
    linarith

/-- Tikhonov-regularized Gram matrix `K(X, X) + σsq • I`. -/
noncomputable def regularizedGramMatrix {ι : Type*} [DecidableEq ι]
    (xs : ι → X) (σsq : ℝ) : Matrix ι ι ℝ :=
  gramMatrix H xs + σsq • (1 : Matrix ι ι ℝ)

theorem regularizedGramMatrix_def {ι : Type*} [DecidableEq ι]
    (xs : ι → X) (σsq : ℝ) :
    regularizedGramMatrix H xs σsq = gramMatrix H xs + σsq • (1 : Matrix ι ι ℝ) := by
  rfl

/-- For `0 < σsq`, the regularized Gram matrix `K(X, X) + σsq • I` is positive definite. -/
theorem regularizedGramMatrix_posDef {ι : Type*} [DecidableEq ι]
    (xs : ι → X) {σsq : ℝ} (hσ : 0 < σsq) :
    (regularizedGramMatrix H xs σsq).PosDef := by
  have h1 : (σsq • (1 : Matrix ι ι ℝ)).PosDef :=
    Matrix.PosDef.smul Matrix.PosDef.one hσ
  have h0 : (gramMatrix H xs).PosSemidef := gramMatrix_posSemidef H xs
  refine ⟨h0.isHermitian.add h1.isHermitian, fun c hc ↦ ?_⟩
  have ha : 0 ≤ c.sum fun i ci ↦ c.sum fun j cj ↦ star ci * gramMatrix H xs i j * cj := h0.2 c
  have hb : 0 < c.sum fun i ci ↦ c.sum fun j cj ↦ star ci * (σsq • (1 : Matrix ι ι ℝ)) i j * cj :=
    h1.2 hc
  have hsum : (c.sum fun i ci ↦ c.sum fun j cj ↦
        star ci * (gramMatrix H xs + σsq • (1 : Matrix ι ι ℝ)) i j * cj) =
      (c.sum fun i ci ↦ c.sum fun j cj ↦ star ci * gramMatrix H xs i j * cj) +
      (c.sum fun i ci ↦ c.sum fun j cj ↦ star ci * (σsq • (1 : Matrix ι ι ℝ)) i j * cj) := by
    simp only [Matrix.add_apply, mul_add, add_mul, Finsupp.sum_add]
  rw [regularizedGramMatrix_def, hsum]
  linarith

theorem regularizedGramMatrix_isUnit {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : ι → X) {σsq : ℝ} (hσ : 0 < σsq) :
    IsUnit (regularizedGramMatrix H xs σsq) :=
  (regularizedGramMatrix_posDef H xs hσ).isUnit

theorem regularizedGramMatrix_inv_posDef {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : ι → X) {σsq : ℝ} (hσ : 0 < σsq) :
    (regularizedGramMatrix H xs σsq)⁻¹.PosDef :=
  (regularizedGramMatrix_posDef H xs hσ).inv

/-- Linear combination `∑ i, V i • K(x_i, ·) ∈ H` of kernel sections at training inputs. -/
noncomputable def kernelExpansion {ι : Type*} [Fintype ι] (xs : ι → X) (V : ι → ℝ) : H :=
  ∑ i : ι, V i • scalarKerFun H (xs i)

@[simp]
theorem kernelExpansion_apply {ι : Type*} [Fintype ι] (xs : ι → X) (V : ι → ℝ) (x : X) :
    kernelExpansion H xs V x = ∑ i : ι, V i * scalarKernel H (xs i) x := by
  rw [← inner_scalarKerFun, kernelExpansion, sum_inner]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [inner_smul_left, RCLike.conj_to_real, inner_scalarKerFun, ← scalarKernel_apply,
    scalarKernel_symm]

theorem inner_kernelExpansion_right {ι : Type*} [Fintype ι] (xs : ι → X) (V : ι → ℝ) (f : H) :
    inner ℝ f (kernelExpansion H xs V) = ∑ i : ι, V i * f (xs i) := by
  simp only [kernelExpansion, inner_sum, inner_smul_right, inner_scalarKerFun]

theorem kernelExpansion_eval_vec {ι : Type*} [Fintype ι] (xs : ι → X) (V : ι → ℝ) :
    (fun i ↦ kernelExpansion H xs V (xs i)) = gramMatrix H xs *ᵥ V := by
  ext i
  simp only [kernelExpansion_apply, Matrix.mulVec, dotProduct, gramMatrix_apply,
    scalarKernel_symm H (xs i)]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

theorem norm_kernelExpansion_sq {ι : Type*} [Fintype ι] (xs : ι → X) (V : ι → ℝ) :
    ‖kernelExpansion H xs V‖ ^ 2 = dotProduct V (gramMatrix H xs *ᵥ V) := by
  rw [← real_inner_self_eq_norm_sq, kernelExpansion, sum_inner]
  simp only [inner_sum, inner_smul_left, inner_smul_right, RCLike.conj_to_real,
    scalarKerFun_inner, scalarKernel_apply, dotProduct, Matrix.mulVec, gramMatrix_apply,
    Finset.mul_sum]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- **Noisy GP recovery objective (`optimal_recovery.tex:62`, `optimal_recovery.tex:72`)**:
`‖f‖_{H_K}² + (1 / σ_ε²) ‖f(X) - Y‖₂²` for `f ∈ H_K`, training data `(xs, ys)`, and noise
variance `σsq = σ_ε²`. -/
noncomputable def gpRecoveryObj {ι : Type*} [Fintype ι]
    (xs : ι → X) (ys : ι → ℝ) (σsq : ℝ) (f : H) : ℝ :=
  ‖f‖ ^ 2 + (1 / σsq) * ∑ i : ι, (f (xs i) - ys i) ^ 2

omit [CompleteSpace H] in
theorem gpRecoveryObj_def {ι : Type*} [Fintype ι]
    (xs : ι → X) (ys : ι → ℝ) (σsq : ℝ) (f : H) :
    gpRecoveryObj H xs ys σsq f = ‖f‖ ^ 2 + (1 / σsq) * ∑ i : ι, (f (xs i) - ys i) ^ 2 := by
  rfl

/-- Finite-dimensional kernel ridge objective (`appendix.tex:11`):
`Vᵀ K V + (1 / σ_ε²) ‖K V - Y‖₂²`. -/
noncomputable def finiteGpRecoveryObj {ι : Type*} [Fintype ι]
    (K : Matrix ι ι ℝ) (ys : ι → ℝ) (σsq : ℝ) (V : ι → ℝ) : ℝ :=
  dotProduct V (K *ᵥ V) + (1 / σsq) * ∑ i : ι, ((K *ᵥ V) i - ys i) ^ 2

theorem gpRecoveryObj_kernelExpansion {ι : Type*} [Fintype ι]
    (xs : ι → X) (ys : ι → ℝ) (σsq : ℝ) (V : ι → ℝ) :
    gpRecoveryObj H xs ys σsq (kernelExpansion H xs V) =
      finiteGpRecoveryObj (gramMatrix H xs) ys σsq V := by
  simp only [gpRecoveryObj_def, finiteGpRecoveryObj, norm_kernelExpansion_sq,
    congr_fun (kernelExpansion_eval_vec H xs V)]

/-- **Finite-sample Representer Theorem (`optimal_recovery.tex:64`, `appendix.tex:5-12`)**:
For any `f ∈ H_K` and `σsq : ℝ`, there exists a kernel expansion `f₀ = ∑ i, V_i K(x_i, ·)`
achieving `gpRecoveryObj H xs ys σsq f₀ ≤ gpRecoveryObj H xs ys σsq f`. -/
theorem representer_gpRecovery {ι : Type*} [Fintype ι]
    (xs : ι → X) (ys : ι → ℝ) (σsq : ℝ) (f : H) :
    ∃ V : ι → ℝ,
      gpRecoveryObj H xs ys σsq (kernelExpansion H xs V) ≤ gpRecoveryObj H xs ys σsq f := by
  classical
  let S : Submodule ℝ H := Submodule.span ℝ (Set.range fun i : ι ↦ scalarKerFun H (xs i))
  have hfin : FiniteDimensional ℝ S := FiniteDimensional.span_of_finite ℝ (Set.finite_range _)
  let f₀ : H := S.starProjection f
  have hf₀_mem : f₀ ∈ S := S.starProjection_apply_mem f
  rw [Finsupp.mem_span_range_iff_exists_finsupp] at hf₀_mem
  obtain ⟨c, hc⟩ := hf₀_mem
  refine ⟨fun i ↦ c i, ?_⟩
  have hker_eq : kernelExpansion H xs (fun i ↦ c i) = f₀ := by
    rw [← hc, Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    rfl
  have horth : f - f₀ ∈ Sᗮ := Submodule.sub_starProjection_mem_orthogonal f
  have heval_eq : ∀ i : ι, f₀ (xs i) = f (xs i) := by
    intro i
    have hmem : scalarKerFun H (xs i) ∈ S := Submodule.subset_span ⟨i, rfl⟩
    have hinner : inner ℝ (f - f₀) (scalarKerFun H (xs i)) = 0 :=
      Submodule.inner_left_of_mem_orthogonal hmem horth
    rw [inner_sub_left, inner_scalarKerFun, inner_scalarKerFun, sub_eq_zero] at hinner
    exact hinner.symm
  have hnorm_le : ‖f₀‖ ^ 2 ≤ ‖f‖ ^ 2 := by
    have hinner0 : inner ℝ f₀ (f - f₀) = 0 :=
      Submodule.inner_right_of_mem_orthogonal (S.starProjection_apply_mem f) horth
    have hinner0' : inner ℝ (f - f₀) f₀ = 0 := by
      rw [real_inner_comm]
      exact hinner0
    have hsplit : ‖f‖ ^ 2 = ‖f₀‖ ^ 2 + ‖f - f₀‖ ^ 2 := by
      rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq,
        ← real_inner_self_eq_norm_sq]
      have hf : f = f₀ + (f - f₀) := by abel
      conv_lhs => rw [hf]
      rw [inner_add_left, inner_add_right, inner_add_right, hinner0, hinner0']
      ring
    nlinarith [sq_nonneg ‖f - f₀‖]
  rw [hker_eq]
  simp only [gpRecoveryObj_def, heval_eq]
  linarith

end ScalarRKHS

section FiniteQuadraticMinimizer

variable {ι : Type*} [Fintype ι]

/-- Closed-form finite-dimensional minimizer `V* = (K + σsq • I)⁻¹ *ᵥ Y` (`appendix.tex:22`). -/
noncomputable def gpRecoveryMinimizerCoeffs [DecidableEq ι]
    (K : Matrix ι ι ℝ) (ys : ι → ℝ) (σsq : ℝ) : ι → ℝ :=
  (K + σsq • (1 : Matrix ι ι ℝ))⁻¹ *ᵥ ys

private lemma posSemidef_mul_add_smul [DecidableEq ι] {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    {σsq : ℝ} (hσ : 0 ≤ σsq) :
    (K * (K + σsq • (1 : Matrix ι ι ℝ))).PosSemidef := by
  have hKK : (K * K).PosSemidef := by
    have : K * K = Kᴴ * K := by rw [hK.isHermitian.eq]
    rw [this]
    exact Matrix.posSemidef_conjTranspose_mul_self K
  have hmul : K * (K + σsq • (1 : Matrix ι ι ℝ)) = K * K + σsq • K := by
    rw [mul_add, Matrix.mul_smul, Matrix.mul_one]
  rw [hmul]
  exact hKK.add (hK.smul hσ)

private lemma dotProduct_mulVec_nonneg_of_posSemidef {M : Matrix ι ι ℝ} (hM : M.PosSemidef)
    (w : ι → ℝ) :
    0 ≤ dotProduct w (M *ᵥ w) := by
  classical
  let c : ι →₀ ℝ := ∑ i : ι, Finsupp.single i (w i)
  have hc : ∀ i : ι, c i = w i := by
    intro i
    simp [c, Finsupp.single_apply]
  have h0 := hM.2 c
  rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)] at h0
  simp only [hc, star_trivial] at h0
  have hinner : ∀ i : ι,
      (c.sum fun j xj ↦ w i * M i j * xj) = ∑ j : ι, w i * M i j * w j := by
    intro i
    rw [Finsupp.sum_fintype _ _ (fun _ ↦ by simp)]
    simp only [hc]
  simp only [hinner] at h0
  have heq : (∑ i : ι, ∑ j : ι, w i * M i j * w j) = dotProduct w (M *ᵥ w) := by
    simp only [dotProduct, Matrix.mulVec, Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  linarith

private lemma dotProduct_mulVec_symm {M : Matrix ι ι ℝ} (hM : Mᵀ = M) (u v : ι → ℝ) :
    dotProduct (M *ᵥ u) v = dotProduct u (M *ᵥ v) := by
  simp only [dotProduct, Matrix.mulVec, Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun i _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
  have hij : M j i = M i j := by
    have h := congr_fun (congr_fun hM i) j
    simpa [Matrix.transpose_apply] using h
  rw [hij]
  ring

private lemma isUnit_add_smul_one_of_posSemidef [DecidableEq ι] {K : Matrix ι ι ℝ}
    (hK : K.PosSemidef) {σsq : ℝ} (hσ : 0 < σsq) :
    IsUnit (K + σsq • (1 : Matrix ι ι ℝ)) := by
  have h1 : (σsq • (1 : Matrix ι ι ℝ)).PosDef := Matrix.PosDef.smul Matrix.PosDef.one hσ
  have hpd : (K + σsq • (1 : Matrix ι ι ℝ)).PosDef := by
    refine ⟨hK.isHermitian.add h1.isHermitian, fun c hc ↦ ?_⟩
    have ha := hK.2 c
    have hb := h1.2 hc
    have hsum : (c.sum fun i ci ↦ c.sum fun j cj ↦
          star ci * (K + σsq • (1 : Matrix ι ι ℝ)) i j * cj) =
        (c.sum fun i ci ↦ c.sum fun j cj ↦ star ci * K i j * cj) +
        (c.sum fun i ci ↦ c.sum fun j cj ↦ star ci * (σsq • (1 : Matrix ι ι ℝ)) i j * cj) := by
      simp only [Matrix.add_apply, mul_add, add_mul, Finsupp.sum_add]
    rw [hsum]
    linarith
  exact hpd.isUnit

/-- **Exact sum-of-squares completion (`appendix.tex:27-44`)**:
For symmetric positive semidefinite `K` and `0 < σsq`, writing `V* = (K + σsq • I)⁻¹ *ᵥ Y`,
`Vᵀ K V + (1/σsq) ‖K V - Y‖₂² - Yᵀ (K + σsq • I)⁻¹ Y =
(1/σsq) (V - V*)ᵀ K (K + σsq • I) (V - V*)`. -/
theorem finiteGpRecoveryObj_sub_closedForm [DecidableEq ι] {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    (ys : ι → ℝ) {σsq : ℝ} (hσ : 0 < σsq) (V : ι → ℝ) :
    finiteGpRecoveryObj K ys σsq V -
        dotProduct ys ((K + σsq • (1 : Matrix ι ι ℝ))⁻¹ *ᵥ ys) =
      (1 / σsq) * dotProduct (V - gpRecoveryMinimizerCoeffs K ys σsq)
        ((K * (K + σsq • (1 : Matrix ι ι ℝ))) *ᵥ (V - gpRecoveryMinimizerCoeffs K ys σsq)) := by
  let A : Matrix ι ι ℝ := K + σsq • (1 : Matrix ι ι ℝ)
  have hA_unit : IsUnit A := isUnit_add_smul_one_of_posSemidef hK hσ
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_unit
  let Vstar : ι → ℝ := A⁻¹ *ᵥ ys
  have hAV : A *ᵥ Vstar = ys := by
    simp only [Vstar, Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv A hA_det, Matrix.one_mulVec]
  have hK_symm : Kᵀ = K := hK.isHermitian.eq
  have hA_symm : Aᵀ = A :=
    (hK.isHermitian.add (Matrix.PosDef.smul Matrix.PosDef.one hσ).isHermitian).eq
  have hAinv_symm : A⁻¹ᵀ = A⁻¹ := by
    have ht := Matrix.transpose_nonsing_inv A
    rw [hA_symm] at ht
    exact ht
  have hKA_comm : K * A = A * K := by
    simp only [A, mul_add, add_mul, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one,
      Matrix.one_mul]
  have hσ_ne : σsq ≠ 0 := ne_of_gt hσ
  have hq : dotProduct (V - Vstar) ((K * A) *ᵥ (V - Vstar)) =
      dotProduct V ((K * A) *ᵥ V) - 2 * dotProduct V (K *ᵥ ys) +
        dotProduct ys ((A⁻¹ * K) *ᵥ ys) := by
    have h1 : (K * A) *ᵥ (V - Vstar) = (K * A) *ᵥ V - K *ᵥ ys := by
      rw [Matrix.mulVec_sub, ← Matrix.mulVec_mulVec, ← Matrix.mulVec_mulVec, hAV]
    have h2 : dotProduct Vstar ((K * A) *ᵥ V) = dotProduct V (K *ᵥ ys) := by
      rw [hKA_comm, ← Matrix.mulVec_mulVec, ← dotProduct_mulVec_symm hA_symm, hAV,
        dotProduct_comm, ← dotProduct_mulVec_symm hK_symm]
    have h3 : dotProduct Vstar (K *ᵥ ys) = dotProduct ys ((A⁻¹ * K) *ᵥ ys) := by
      dsimp only [Vstar]
      rw [dotProduct_mulVec_symm hAinv_symm, Matrix.mulVec_mulVec]
    rw [h1, sub_dotProduct, dotProduct_sub, dotProduct_sub, h2, h3]
    ring
  have hVKA : dotProduct V ((K * A) *ᵥ V) =
      dotProduct V (K *ᵥ (K *ᵥ V)) + σsq * dotProduct V (K *ᵥ V) := by
    have hmul : K * A = K * K + σsq • K := by
      simp only [A, mul_add, Matrix.mul_smul, Matrix.mul_one]
    rw [hmul, Matrix.add_mulVec, Matrix.smul_mulVec, dotProduct_add, dotProduct_smul,
      Matrix.mulVec_mulVec, smul_eq_mul]
  have hnorm_sq : (∑ i : ι, ((K *ᵥ V) i - ys i) ^ 2) =
      dotProduct V (K *ᵥ (K *ᵥ V)) - 2 * dotProduct V (K *ᵥ ys) + dotProduct ys ys := by
    have hsum : (∑ i : ι, ((K *ᵥ V) i - ys i) ^ 2) =
        dotProduct (K *ᵥ V) (K *ᵥ V) - 2 * dotProduct (K *ᵥ V) ys + dotProduct ys ys := by
      simp only [dotProduct, sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib,
        Finset.mul_sum]
      simp_rw [sq, mul_assoc]
    rw [hsum, dotProduct_mulVec_symm hK_symm, dotProduct_mulVec_symm hK_symm]
  have hAinvK : dotProduct ys ((A⁻¹ * K) *ᵥ ys) =
      dotProduct ys ys - σsq * dotProduct ys (A⁻¹ *ᵥ ys) := by
    have hK_eq : K = A - σsq • (1 : Matrix ι ι ℝ) := by simp [A]
    have hmul : A⁻¹ * K = 1 - σsq • A⁻¹ := by
      rw [hK_eq, mul_sub, Matrix.nonsing_inv_mul A hA_det, Matrix.mul_smul, Matrix.mul_one]
    rw [hmul, Matrix.sub_mulVec, Matrix.one_mulVec, Matrix.smul_mulVec, dotProduct_sub,
      dotProduct_smul, smul_eq_mul]
  change finiteGpRecoveryObj K ys σsq V - dotProduct ys (A⁻¹ *ᵥ ys) =
    (1 / σsq) * dotProduct (V - Vstar) ((K * A) *ᵥ (V - Vstar))
  rw [finiteGpRecoveryObj, hnorm_sq, hq, hVKA, hAinvK]
  field_simp [hσ_ne]
  ring

/-- Lower bound for the finite-dimensional kernel ridge objective (`appendix.tex:11, 42`). -/
theorem finiteGpRecoveryObj_ge_closedForm [DecidableEq ι] {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    (ys : ι → ℝ) {σsq : ℝ} (hσ : 0 < σsq) (V : ι → ℝ) :
    dotProduct ys ((K + σsq • (1 : Matrix ι ι ℝ))⁻¹ *ᵥ ys) ≤
      finiteGpRecoveryObj K ys σsq V := by
  have hdiff := finiteGpRecoveryObj_sub_closedForm hK ys hσ V
  have hpsd := posSemidef_mul_add_smul hK (le_of_lt hσ)
  have hnn := dotProduct_mulVec_nonneg_of_posSemidef hpsd (V - gpRecoveryMinimizerCoeffs K ys σsq)
  have hpos : 0 ≤ (1 / σsq) * dotProduct (V - gpRecoveryMinimizerCoeffs K ys σsq)
      ((K * (K + σsq • (1 : Matrix ι ι ℝ))) *ᵥ (V - gpRecoveryMinimizerCoeffs K ys σsq)) :=
    mul_nonneg (by positivity) hnn
  linarith

/-- Attainment of the minimum at `V* = (K + σsq • I)⁻¹ *ᵥ Y` (`appendix.tex:22, 42`). -/
theorem finiteGpRecoveryObj_minimizer [DecidableEq ι] {K : Matrix ι ι ℝ} (hK : K.PosSemidef)
    (ys : ι → ℝ) {σsq : ℝ} (hσ : 0 < σsq) :
    finiteGpRecoveryObj K ys σsq (gpRecoveryMinimizerCoeffs K ys σsq) =
      dotProduct ys ((K + σsq • (1 : Matrix ι ι ℝ))⁻¹ *ᵥ ys) := by
  have hdiff := finiteGpRecoveryObj_sub_closedForm hK ys hσ (gpRecoveryMinimizerCoeffs K ys σsq)
  simp only [sub_self, Matrix.mulVec_zero, dotProduct_zero, mul_zero, sub_eq_zero] at hdiff
  exact hdiff

end FiniteQuadraticMinimizer

section MainRKHSResults

variable (H : Type*) {X : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
  [CompleteSpace H] [RKHS ℝ H X ℝ]

/-- Closed-form RKHS minimizer `f*(·) = K(·, X) (K(X, X) + σ_ε² I)⁻¹ Y` (`appendix.tex:25`). -/
noncomputable def gpRecoveryMinimizer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : ι → X) (ys : ι → ℝ) (σsq : ℝ) : H :=
  kernelExpansion H xs (gpRecoveryMinimizerCoeffs (gramMatrix H xs) ys σsq)

/-- **Theorem 1 (`optimal_recovery.tex:68-78`, lower bound)**:
For every `f ∈ H_K` and `0 < σsq`,
`Yᵀ (K(X, X) + σ_ε² I)⁻¹ Y ≤ ‖f‖_{H_K}² + (1 / σ_ε²) ‖f(X) - Y‖₂²`. -/
theorem gpRecoveryObj_ge_closedForm {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : ι → X) (ys : ι → ℝ) {σsq : ℝ} (hσ : 0 < σsq) (f : H) :
    dotProduct ys ((regularizedGramMatrix H xs σsq)⁻¹ *ᵥ ys) ≤
      gpRecoveryObj H xs ys σsq f := by
  obtain ⟨V, hV⟩ := representer_gpRecovery H xs ys σsq f
  rw [gpRecoveryObj_kernelExpansion] at hV
  exact le_trans (finiteGpRecoveryObj_ge_closedForm (gramMatrix_posSemidef H xs) ys hσ V) hV

/-- **Theorem 1 (`optimal_recovery.tex:68-78`, attainment)**:
At `f* = gpRecoveryMinimizer H xs ys σsq`, the GP recovery objective equals
`Yᵀ (K(X, X) + σ_ε² I)⁻¹ Y`. -/
theorem gpRecoveryObj_minimizer {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : ι → X) (ys : ι → ℝ) {σsq : ℝ} (hσ : 0 < σsq) :
    gpRecoveryObj H xs ys σsq (gpRecoveryMinimizer H xs ys σsq) =
      dotProduct ys ((regularizedGramMatrix H xs σsq)⁻¹ *ᵥ ys) := by
  rw [gpRecoveryMinimizer, gpRecoveryObj_kernelExpansion]
  exact finiteGpRecoveryObj_minimizer (gramMatrix_posSemidef H xs) ys hσ

/-- **Theorem 1 (`optimal_recovery.tex:68-78`, `appendix.tex:3-46`)**:
`ℓ(X; Y) = Yᵀ (K(X, X) + σ_ε² I)⁻¹ Y` is the least value of `gpRecoveryObj H xs ys σsq` over
`f ∈ H_K`. -/
theorem thm_inner_min {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : ι → X) (ys : ι → ℝ) {σsq : ℝ} (hσ : 0 < σsq) :
    IsLeast (Set.range (gpRecoveryObj H xs ys σsq))
      (dotProduct ys ((regularizedGramMatrix H xs σsq)⁻¹ *ᵥ ys)) := by
  refine ⟨⟨gpRecoveryMinimizer H xs ys σsq, gpRecoveryObj_minimizer H xs ys hσ⟩, ?_⟩
  rintro _ ⟨f, rfl⟩
  exact gpRecoveryObj_ge_closedForm H xs ys hσ f

/-- Posterior RKHS kernel section `g_x = K(·, X) (K(X, X) + σ_ε² I)⁻¹ K(X, x) ∈ H_K`
(`appendix.tex:52`). -/
noncomputable def posteriorKernelSection {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : ι → X) (σsq : ℝ) (x : X) : H :=
  kernelExpansion H xs ((regularizedGramMatrix H xs σsq)⁻¹ *ᵥ kernelCrossVec H xs x)

@[simp]
theorem posteriorKernelSection_def {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : ι → X) (σsq : ℝ) (x : X) :
    posteriorKernelSection H xs σsq x =
      kernelExpansion H xs ((regularizedGramMatrix H xs σsq)⁻¹ *ᵥ kernelCrossVec H xs x) := by
  rfl

/-- Exact identity for the squared RKHS norm of `g_x` (`appendix.tex:67`):
`‖g_x‖_{H_K}² = K(X, x)ᵀ A⁻¹ K(X, x) - σ_ε² ‖A⁻¹ K(X, x)‖₂²`. -/
theorem norm_posteriorKernelSection_sq_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : ι → X) {σsq : ℝ} (hσ : 0 < σsq) (x : X) :
    ‖posteriorKernelSection H xs σsq x‖ ^ 2 =
      dotProduct (kernelCrossVec H xs x)
        ((regularizedGramMatrix H xs σsq)⁻¹ *ᵥ kernelCrossVec H xs x) -
      σsq * ∑ i : ι,
        ((regularizedGramMatrix H xs σsq)⁻¹ *ᵥ kernelCrossVec H xs x) i ^ 2 := by
  let A : Matrix ι ι ℝ := regularizedGramMatrix H xs σsq
  let k : ι → ℝ := kernelCrossVec H xs x
  have hA_unit : IsUnit A := regularizedGramMatrix_isUnit H xs hσ
  have hA_det : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp hA_unit
  have hA_symm : Aᵀ = A := (regularizedGramMatrix_posDef H xs hσ).isHermitian.eq
  have hAinv_symm : A⁻¹ᵀ = A⁻¹ := by
    have ht := Matrix.transpose_nonsing_inv A
    rw [hA_symm] at ht
    exact ht
  have hK_eq : gramMatrix H xs = A - σsq • (1 : Matrix ι ι ℝ) := by
    simp [A, regularizedGramMatrix_def]
  change ‖kernelExpansion H xs (A⁻¹ *ᵥ k)‖ ^ 2 =
    dotProduct k (A⁻¹ *ᵥ k) - σsq * ∑ i : ι, (A⁻¹ *ᵥ k) i ^ 2
  rw [norm_kernelExpansion_sq]
  have hquad : dotProduct (A⁻¹ *ᵥ k) (gramMatrix H xs *ᵥ (A⁻¹ *ᵥ k)) =
      dotProduct k ((A⁻¹ * gramMatrix H xs * A⁻¹) *ᵥ k) := by
    rw [dotProduct_mulVec_symm hAinv_symm, Matrix.mulVec_mulVec, Matrix.mulVec_mulVec,
      Matrix.mul_assoc]
  have hmid : A⁻¹ * gramMatrix H xs * A⁻¹ = A⁻¹ - σsq • (A⁻¹ * A⁻¹) := by
    rw [hK_eq, mul_sub, sub_mul, Matrix.nonsing_inv_mul A hA_det, Matrix.one_mul,
      Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one]
  have hsq : dotProduct k ((A⁻¹ * A⁻¹) *ᵥ k) = ∑ i : ι, (A⁻¹ *ᵥ k) i ^ 2 := by
    rw [← Matrix.mulVec_mulVec, ← dotProduct_mulVec_symm hAinv_symm]
    simp only [dotProduct, sq]
  rw [hquad, hmid, Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul,
    smul_eq_mul, hsq]

/-- **Lemma 1 (`appendix.tex:49-71`)**:
For `0 < σsq`, the squared RKHS norm of `K(·, X) [K(X, X) + σ_ε² I]⁻¹ K(X, x)` is bounded
above by `K(X, x)ᵀ [K(X, X) + σ_ε² I]⁻¹ K(X, x)`. -/
theorem lem_reproducing_property_example {ι : Type*} [Fintype ι] [DecidableEq ι]
    (xs : ι → X) {σsq : ℝ} (hσ : 0 < σsq) (x : X) :
    ‖posteriorKernelSection H xs σsq x‖ ^ 2 ≤
      dotProduct (kernelCrossVec H xs x)
        ((regularizedGramMatrix H xs σsq)⁻¹ *ᵥ kernelCrossVec H xs x) := by
  rw [norm_posteriorKernelSection_sq_eq H xs hσ x]
  have hsum : 0 ≤ ∑ i : ι, ((regularizedGramMatrix H xs σsq)⁻¹ *ᵥ kernelCrossVec H xs x) i ^ 2 :=
    Finset.sum_nonneg fun i _ ↦ sq_nonneg _
  nlinarith

end MainRKHSResults

end Papers.arxiv_2506_02337
