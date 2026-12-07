module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anna Volpara, Alessandro Lupoli, Emma
   Perracchione, "Variably Scaled Kernels for the regularized solution of the parametric Fourier
   imaging problem", arXiv:2505.14060, https://arxiv.org/abs/2505.14060. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Fourier.LpSpace
public import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
public import Mathlib.LinearAlgebra.Matrix.PosDef
public import Mathlib.MeasureTheory.Function.LpSeminorm.CompareExp
public import Mathlib.MeasureTheory.Function.LpSeminorm.Indicator
public import Mathlib.MeasureTheory.Measure.Real

/-!
# Variably Scaled Kernel Interpolation and $L^2$ Fourier Stability

This module formalizes the Variably Scaled Kernel (VSK) interpolant, its cardinal (Lagrange)
basis and Lebesgue function, the Lebesgue interpolation error bound, the continuous cutoff
extension outside a compact frequency domain, and the $L^2$ Fourier stability estimate
established in Section 2.1 of Volpara, Lupoli, and Perracchione (`arXiv:2505.14060`).

## Main declarations

* `vskKernelMatrix`: the $n \times n$ VSK collocation matrix induced by a kernel $\kappa$ on
  $E \times \mathbb{R}$, nodes $\{u_i\}_{i=1}^n$, and scaling function $\tilde{g}$.
* `vskInterpolant` and `vskInterp`: VSK linear combinations and the canonical VSK interpolant
  $P_g^{\tilde{g}}$ solving the collocation system.
* `vskCardinalBasis` and `vskLebesgueFunction`: the VSK Lagrange cardinal basis $\{\varphi_j\}$
  and Lebesgue function $\lambda(z) = \sum_{j=1}^n |\varphi_j(z)|$.
* `abs_sub_vskInterp_le`: the VSK Lebesgue error bound
  $|g(z) - P_g^{\tilde{g}}(z)| \le |g(z) - P_{\tilde{g}}^{\tilde{g}}(z)| +
  \|\tilde{\mathbf{g}} - \mathbf{g}\|_\infty \lambda(z)$.
* `vskExtendRaw` and `vskExtend`: the two-stage continuous cutoff extension of $P_g^{\tilde{g}}$
  beyond a frequency domain $D$.
* `indicatorLp`: restriction of an $L^2$ element to a measurable subset $D \subseteq E$.
* `fourier_l2_stability_estimate`: the $L^2$ Fourier stability bound
  $\|f - \bar{f}\|_{L^2(E)} \le \nu + \|g - P_g^{\tilde{g}}\|_{L^2(E \setminus D)}$.

## Source correspondence

* Section 2.1 (`sec:error`), Equations `(1)`–`(4)` and Theorem 2.1 (`ArXive.tex:180-300`).

## Formalization Notes

* In `ArXive.tex:203`, the evaluation argument of the scaling function in the VSK expansion is
  printed as $\kappa((\boldsymbol{u}_i, \tilde{g}(\boldsymbol{u}_i)),
  (\boldsymbol{u}, \tilde{g}(\boldsymbol{u}_i)))$ instead of
  $\kappa((\boldsymbol{u}_i, \tilde{g}(\boldsymbol{u}_i)),
  (\boldsymbol{u}, \tilde{g}(\boldsymbol{u})))$; `vskInterpolant` uses the intended evaluation
  $\tilde{g}(\boldsymbol{u})$ so that nodal collocation matches the symmetric matrix
  $\mathsf{K}_{ij} = \kappa((\boldsymbol{u}_i, \tilde{g}(\boldsymbol{u}_i)),
  (\boldsymbol{u}_j, \tilde{g}(\boldsymbol{u}_j)))$.
-/

public section

namespace Papers.arxiv_2505_14060

open scoped BigOperators
open MeasureTheory FourierTransform

section VSKDefinitions

variable {E : Type*} {n : ℕ}

/-- The `n × n` Variably Scaled Kernel (VSK) collocation matrix
`K_{ij} = κ((u_i, gtilde(u_i)), (u_j, gtilde(u_j)))` induced by a kernel `κ` on `E × ℝ`,
interpolation nodes `u : Fin n → E`, and scaling function `gtilde : E → ℝ`. -/
@[expose] def vskKernelMatrix (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (gtilde : E → ℝ) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ κ (u i, gtilde (u i)) (u j, gtilde (u j))

/-- Unfolding lemma for `vskKernelMatrix`. -/
theorem vskKernelMatrix_def (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (gtilde : E → ℝ) :
    vskKernelMatrix κ u gtilde =
      Matrix.of fun i j ↦ κ (u i, gtilde (u i)) (u j, gtilde (u j)) :=
  rfl

/-- Entrywise evaluation of `vskKernelMatrix`. -/
@[simp]
theorem vskKernelMatrix_apply (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (gtilde : E → ℝ) (i j : Fin n) :
    vskKernelMatrix κ u gtilde i j = κ (u i, gtilde (u i)) (u j, gtilde (u j)) :=
  rfl

/-- Symmetry of `vskKernelMatrix` when the underlying kernel `κ` is symmetric. -/
theorem vskKernelMatrix_isSymm {κ : (E × ℝ) → (E × ℝ) → ℝ}
    (hSymm : ∀ p q, κ p q = κ q p) (u : Fin n → E) (gtilde : E → ℝ) :
    (vskKernelMatrix κ u gtilde).IsSymm := by
  ext i j
  exact hSymm (u j, gtilde (u j)) (u i, gtilde (u i))

/-- A VSK linear combination `P(z) = ∑ i, c_i * κ((u_i, gtilde(u_i)), (z, gtilde(z)))`
with coefficient vector `c : Fin n → ℝ`. -/
@[expose] def vskInterpolant (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (gtilde : E → ℝ) (c : Fin n → ℝ) (z : E) : ℝ :=
  ∑ i : Fin n, c i * κ (u i, gtilde (u i)) (z, gtilde z)

/-- Unfolding lemma for `vskInterpolant`. -/
theorem vskInterpolant_def (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (gtilde : E → ℝ) (c : Fin n → ℝ) :
    vskInterpolant κ u gtilde c =
      fun z ↦ ∑ i : Fin n, c i * κ (u i, gtilde (u i)) (z, gtilde z) :=
  rfl

/-- Pointwise evaluation of `vskInterpolant`. -/
@[simp]
theorem vskInterpolant_apply (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (gtilde : E → ℝ) (c : Fin n → ℝ) (z : E) :
    vskInterpolant κ u gtilde c z =
      ∑ i : Fin n, c i * κ (u i, gtilde (u i)) (z, gtilde z) :=
  rfl

theorem vskInterpolant_zero (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (gtilde : E → ℝ) (z : E) :
    vskInterpolant κ u gtilde 0 z = 0 := by
  simp [vskInterpolant_apply]

theorem vskInterpolant_add (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (gtilde : E → ℝ) (c₁ c₂ : Fin n → ℝ) (z : E) :
    vskInterpolant κ u gtilde (c₁ + c₂) z =
      vskInterpolant κ u gtilde c₁ z + vskInterpolant κ u gtilde c₂ z := by
  simp [vskInterpolant_apply, add_mul, Finset.sum_add_distrib]

theorem vskInterpolant_sub (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (gtilde : E → ℝ) (c₁ c₂ : Fin n → ℝ) (z : E) :
    vskInterpolant κ u gtilde (c₁ - c₂) z =
      vskInterpolant κ u gtilde c₁ z - vskInterpolant κ u gtilde c₂ z := by
  simp [vskInterpolant_apply, sub_mul, Finset.sum_sub_distrib]

theorem vskInterpolant_smul (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (gtilde : E → ℝ) (a : ℝ) (c : Fin n → ℝ) (z : E) :
    vskInterpolant κ u gtilde (a • c) z = a * vskInterpolant κ u gtilde c z := by
  simp [vskInterpolant_apply, Finset.mul_sum, mul_assoc]

/-- Evaluating a VSK linear combination at the node `u j` equals the `j`-th entry of
`(vskKernelMatrix κ u gtilde) *ᵥ c` whenever the collocation matrix is symmetric. -/
theorem vskInterpolant_node_eq_mulVec {κ : (E × ℝ) → (E × ℝ) → ℝ}
    {u : Fin n → E} {gtilde : E → ℝ}
    (hSymm : (vskKernelMatrix κ u gtilde).IsSymm) (c : Fin n → ℝ) (j : Fin n) :
    vskInterpolant κ u gtilde c (u j) = (vskKernelMatrix κ u gtilde).mulVec c j := by
  simp only [vskInterpolant_apply, Matrix.mulVec, dotProduct, vskKernelMatrix_apply]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  have hij : κ (u j, gtilde (u j)) (u i, gtilde (u i)) =
      κ (u i, gtilde (u i)) (u j, gtilde (u j)) := by
    simpa [vskKernelMatrix_apply] using congrFun (congrFun hSymm i) j
  rw [← hij, mul_comm]

/-- Canonical VSK interpolation coefficient vector `c = K⁻¹ g` solving `K c = g`. -/
@[expose] noncomputable def vskCoeffs (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (gtilde : E → ℝ) (g : Fin n → ℝ) : Fin n → ℝ :=
  (vskKernelMatrix κ u gtilde)⁻¹.mulVec g

/-- Unfolding lemma for `vskCoeffs`. -/
theorem vskCoeffs_def (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (gtilde : E → ℝ) (g : Fin n → ℝ) :
    vskCoeffs κ u gtilde g = (vskKernelMatrix κ u gtilde)⁻¹.mulVec g :=
  rfl

/-- Canonical VSK interpolant `P_g^{\tilde{g}}` with scaling function `gtilde`
interpolating the nodal values `g : Fin n → ℝ` at `u : Fin n → E`. -/
@[expose] noncomputable def vskInterp (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (gtilde : E → ℝ) (g : Fin n → ℝ) (z : E) : ℝ :=
  vskInterpolant κ u gtilde (vskCoeffs κ u gtilde g) z

/-- Unfolding lemma for `vskInterp`. -/
theorem vskInterp_def (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (gtilde : E → ℝ) (g : Fin n → ℝ) :
    vskInterp κ u gtilde g =
      vskInterpolant κ u gtilde (vskCoeffs κ u gtilde g) :=
  rfl

/-- Interpolation property `P_g^{\tilde{g}}(u_j) = g_j` when the VSK collocation matrix `K`
is symmetric and invertible. -/
theorem vskInterp_node {κ : (E × ℝ) → (E × ℝ) → ℝ}
    {u : Fin n → E} {gtilde : E → ℝ}
    (hSymm : (vskKernelMatrix κ u gtilde).IsSymm)
    (hUnit : IsUnit (vskKernelMatrix κ u gtilde)) (g : Fin n → ℝ) (j : Fin n) :
    vskInterp κ u gtilde g (u j) = g j := by
  have hdet : IsUnit (vskKernelMatrix κ u gtilde).det :=
    (Matrix.isUnit_iff_isUnit_det _).mp hUnit
  rw [vskInterp_def, vskInterpolant_node_eq_mulVec hSymm, vskCoeffs_def,
    Matrix.mulVec_mulVec, Matrix.mul_nonsing_inv _ hdet, Matrix.one_mulVec]

/-- Interpolation property `P_g^{\tilde{g}}(u_j) = g_j` when the VSK collocation matrix `K`
is positive definite (`Matrix.PosDef`). -/
theorem vskInterp_node_of_posDef {κ : (E × ℝ) → (E × ℝ) → ℝ}
    {u : Fin n → E} {gtilde : E → ℝ}
    (hPos : (vskKernelMatrix κ u gtilde).PosDef) (g : Fin n → ℝ) (j : Fin n) :
    vskInterp κ u gtilde g (u j) = g j :=
  vskInterp_node hPos.isHermitian.isSymm hPos.isUnit g j

@[simp]
theorem vskInterp_zero (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (gtilde : E → ℝ) (z : E) :
    vskInterp κ u gtilde 0 z = 0 := by
  simp [vskInterp_def, vskCoeffs_def]

theorem vskInterp_add (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (gtilde : E → ℝ) (g₁ g₂ : Fin n → ℝ) (z : E) :
    vskInterp κ u gtilde (g₁ + g₂) z =
      vskInterp κ u gtilde g₁ z + vskInterp κ u gtilde g₂ z := by
  simp only [vskInterp_def, vskCoeffs_def, Matrix.mulVec_add, vskInterpolant_add]

theorem vskInterp_sub (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (gtilde : E → ℝ) (g₁ g₂ : Fin n → ℝ) (z : E) :
    vskInterp κ u gtilde (g₁ - g₂) z =
      vskInterp κ u gtilde g₁ z - vskInterp κ u gtilde g₂ z := by
  simp only [vskInterp_def, vskCoeffs_def, Matrix.mulVec_sub, vskInterpolant_sub]

theorem vskInterp_smul (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (gtilde : E → ℝ) (a : ℝ) (g : Fin n → ℝ) (z : E) :
    vskInterp κ u gtilde (a • g) z = a * vskInterp κ u gtilde g z := by
  simp only [vskInterp_def, vskCoeffs_def, Matrix.mulVec_smul, vskInterpolant_smul]

/-- The `j`-th Lagrange (cardinal) basis function `φ_j` of the VSK space for scaling
function `gtilde`, interpolating the `j`-th standard basis vector `Pi.single j 1`. -/
@[expose] noncomputable def vskCardinalBasis (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (gtilde : E → ℝ) (j : Fin n) (z : E) : ℝ :=
  vskInterp κ u gtilde (Pi.single j 1) z

/-- Unfolding lemma for `vskCardinalBasis`. -/
theorem vskCardinalBasis_def (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (gtilde : E → ℝ) (j : Fin n) :
    vskCardinalBasis κ u gtilde j = vskInterp κ u gtilde (Pi.single j 1) :=
  rfl

/-- Cardinality property `φ_j(u_i) = δ_{ij}` of the VSK Lagrange basis. -/
theorem vskCardinalBasis_node {κ : (E × ℝ) → (E × ℝ) → ℝ}
    {u : Fin n → E} {gtilde : E → ℝ}
    (hSymm : (vskKernelMatrix κ u gtilde).IsSymm)
    (hUnit : IsUnit (vskKernelMatrix κ u gtilde)) (i j : Fin n) :
    vskCardinalBasis κ u gtilde j (u i) = if i = j then 1 else 0 := by
  rw [vskCardinalBasis_def, vskInterp_node hSymm hUnit]
  simp [Pi.single_apply]

/-- Representation of the canonical VSK interpolant in the Lagrange cardinal basis:
`P_g^{\tilde{g}}(z) = ∑ j, g_j * φ_j(z)`. -/
theorem vskInterp_eq_sum_cardinalBasis (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (gtilde : E → ℝ) (g : Fin n → ℝ) (z : E) :
    vskInterp κ u gtilde g z = ∑ j : Fin n, g j * vskCardinalBasis κ u gtilde j z := by
  have hg : g = ∑ j : Fin n, g j • Pi.single j 1 := by
    ext i
    simp [Finset.sum_apply, Pi.single_apply]
  calc
    vskInterp κ u gtilde g z = vskInterp κ u gtilde (∑ j : Fin n, g j • Pi.single j 1) z := by
      nth_rw 1 [hg]
    _ = ∑ j : Fin n, vskInterp κ u gtilde (g j • Pi.single j 1) z := by
      induction (Finset.univ : Finset (Fin n)) using Finset.induction_on with
      | empty => simp
      | @insert a s ha ih =>
        rw [Finset.sum_insert ha, vskInterp_add, ih, Finset.sum_insert ha]
    _ = ∑ j : Fin n, g j * vskCardinalBasis κ u gtilde j z := by
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [vskInterp_smul, vskCardinalBasis_def]

/-- The VSK Lebesgue function `λ(z) = ∑ j, |φ_j(z)|` associated with nodes `u`,
kernel `κ`, and scaling function `gtilde`. -/
@[expose] noncomputable def vskLebesgueFunction (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (gtilde : E → ℝ) (z : E) : ℝ :=
  ∑ j : Fin n, |vskCardinalBasis κ u gtilde j z|

/-- Unfolding lemma for `vskLebesgueFunction`. -/
theorem vskLebesgueFunction_def (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (gtilde : E → ℝ) :
    vskLebesgueFunction κ u gtilde = fun z ↦ ∑ j : Fin n, |vskCardinalBasis κ u gtilde j z| :=
  rfl

/-- Non-negativity of the VSK Lebesgue function. -/
theorem vskLebesgueFunction_nonneg (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (gtilde : E → ℝ) (z : E) :
    0 ≤ vskLebesgueFunction κ u gtilde z :=
  Finset.sum_nonneg fun _ _ ↦ abs_nonneg _

/-- Pointwise bound on a VSK interpolant in terms of a uniform nodal bound and the Lebesgue
function. -/
theorem abs_vskInterp_le (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (gtilde : E → ℝ) (h : Fin n → ℝ)
    {M : ℝ} (hM : ∀ j : Fin n, |h j| ≤ M) (z : E) :
    |vskInterp κ u gtilde h z| ≤ M * vskLebesgueFunction κ u gtilde z := by
  rw [vskInterp_eq_sum_cardinalBasis, vskLebesgueFunction_def, Finset.mul_sum]
  calc
    |∑ j : Fin n, h j * vskCardinalBasis κ u gtilde j z|
      ≤ ∑ j : Fin n, |h j * vskCardinalBasis κ u gtilde j z| := Finset.abs_sum_le_sum_abs _ _
    _ = ∑ j : Fin n, |h j| * |vskCardinalBasis κ u gtilde j z| := by
      refine Finset.sum_congr rfl fun j _ ↦ abs_mul _ _
    _ ≤ ∑ j : Fin n, M * |vskCardinalBasis κ u gtilde j z| := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      exact mul_le_mul_of_nonneg_right (hM j) (abs_nonneg _)

/-- VSK Lebesgue interpolation error bound (Section 2.1, Equations `(3)`–`(4)`):
for any target function `g : E → ℝ`, scaling function `gtilde : E → ℝ`, and uniform nodal
discrepancy bound `M ≥ max_j |gtilde(u_j) - g(u_j)|`,
`|g(z) - P_g^{\tilde{g}}(z)| ≤ |g(z) - P_{\tilde{g}}^{\tilde{g}}(z)| + M * λ(z)`. -/
theorem abs_sub_vskInterp_le (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (g gtilde : E → ℝ)
    {M : ℝ} (hM : ∀ j : Fin n, |gtilde (u j) - g (u j)| ≤ M) (z : E) :
    |g z - vskInterp κ u gtilde (fun j ↦ g (u j)) z| ≤
      |g z - vskInterp κ u gtilde (fun j ↦ gtilde (u j)) z| +
        M * vskLebesgueFunction κ u gtilde z := by
  have hsplit : g z - vskInterp κ u gtilde (fun j ↦ g (u j)) z =
      (g z - vskInterp κ u gtilde (fun j ↦ gtilde (u j)) z) +
        vskInterp κ u gtilde ((fun j ↦ gtilde (u j)) - (fun j ↦ g (u j))) z := by
    rw [vskInterp_sub]
    ring
  calc
    |g z - vskInterp κ u gtilde (fun j ↦ g (u j)) z|
      ≤ |g z - vskInterp κ u gtilde (fun j ↦ gtilde (u j)) z| +
          |vskInterp κ u gtilde ((fun j ↦ gtilde (u j)) - (fun j ↦ g (u j))) z| := by
        rw [hsplit]
        exact abs_add_le _ _
    _ ≤ |g z - vskInterp κ u gtilde (fun j ↦ gtilde (u j)) z| +
          M * vskLebesgueFunction κ u gtilde z := by
        gcongr
        exact abs_vskInterp_le κ u gtilde ((fun j ↦ gtilde (u j)) - (fun j ↦ g (u j))) hM z

/-- When `gtilde` matches `g` at all interpolation nodes `u_j`, the VSK Lebesgue error bound
reduces to `|g(z) - P_g^{\tilde{g}}(z)| ≤ |g(z) - P_{\tilde{g}}^{\tilde{g}}(z)|`. -/
theorem abs_sub_vskInterp_le_of_eq_on_nodes (κ : (E × ℝ) → (E × ℝ) → ℝ)
    (u : Fin n → E) (g gtilde : E → ℝ)
    (hEq : ∀ j : Fin n, gtilde (u j) = g (u j)) (z : E) :
    |g z - vskInterp κ u gtilde (fun j ↦ g (u j)) z| ≤
      |g z - vskInterp κ u gtilde (fun j ↦ gtilde (u j)) z| := by
  have h0 : ∀ j : Fin n, |gtilde (u j) - g (u j)| ≤ 0 := fun j ↦ by simp [hEq j]
  simpa using abs_sub_vskInterp_le κ u g gtilde h0 z

/-- First-stage constant extension `\hat{P}_g^{\tilde{g}}` outside a domain `D ⊆ E`
(Section 2.1, Equation `(2a)`). -/
@[expose] def vskExtendRaw (D : Set E) [DecidablePred (· ∈ D)] (P : E → ℝ) (c : ℝ)
    (z : E) : ℝ :=
  if z ∈ D then P z else c

/-- Unfolding lemma for `vskExtendRaw`. -/
theorem vskExtendRaw_def (D : Set E) [DecidablePred (· ∈ D)] (P : E → ℝ) (c : ℝ) (z : E) :
    vskExtendRaw D P c z = if z ∈ D then P z else c :=
  rfl

theorem vskExtendRaw_of_mem {D : Set E} [DecidablePred (· ∈ D)] {P : E → ℝ} {c : ℝ} {z : E}
    (hz : z ∈ D) :
    vskExtendRaw D P c z = P z := by
  simp [vskExtendRaw, hz]

theorem vskExtendRaw_of_notMem {D : Set E} [DecidablePred (· ∈ D)] {P : E → ℝ} {c : ℝ} {z : E}
    (hz : z ∉ D) :
    vskExtendRaw D P c z = c := by
  simp [vskExtendRaw, hz]

/-- Two-stage cutoff extension `\hat{P}_g^{\tilde{g}}(z) * φ(z)` onto all of `E`
(Section 2.1, Equation `(2b)`). -/
@[expose] def vskExtend (D : Set E) [DecidablePred (· ∈ D)] (P : E → ℝ) (c : ℝ)
    (phi : E → ℝ) (z : E) : ℝ :=
  vskExtendRaw D P c z * phi z

/-- Unfolding lemma for `vskExtend`. -/
theorem vskExtend_def (D : Set E) [DecidablePred (· ∈ D)] (P : E → ℝ) (c : ℝ)
    (phi : E → ℝ) (z : E) :
    vskExtend D P c phi z = vskExtendRaw D P c z * phi z :=
  rfl

theorem vskExtend_eq_of_mem {D : Set E} [DecidablePred (· ∈ D)] {P : E → ℝ} {c : ℝ}
    {phi : E → ℝ} {z : E} (hz : z ∈ D) (hphi : phi z = 1) :
    vskExtend D P c phi z = P z := by
  simp [vskExtend, vskExtendRaw, hz, hphi]

theorem vskExtend_eq_mul_of_notMem {D : Set E} [DecidablePred (· ∈ D)] {P : E → ℝ} {c : ℝ}
    {phi : E → ℝ} {z : E} (hz : z ∉ D) :
    vskExtend D P c phi z = c * phi z := by
  simp [vskExtend, vskExtendRaw, hz]

end VSKDefinitions

section IndicatorLp

variable {E : Type*} [MeasurableSpace E] {μ : Measure E}

/-- Multiplication by the indicator function `1_D` as a map on `L^2(E, μ; ℂ)`. -/
@[expose] noncomputable def indicatorLp {D : Set E} (hD : MeasurableSet D)
    (h : Lp ℂ 2 μ) : Lp ℂ 2 μ :=
  ((Lp.memLp h).indicator hD.nullMeasurableSet).toLp (D.indicator h)

/-- Unfolding lemma for `indicatorLp`. -/
theorem indicatorLp_def {D : Set E} (hD : MeasurableSet D) (h : Lp ℂ 2 μ) :
    indicatorLp hD h = ((Lp.memLp h).indicator hD.nullMeasurableSet).toLp (D.indicator h) :=
  rfl

/-- Almost-everywhere representative of `indicatorLp hD h`. -/
theorem indicatorLp_coeFn {D : Set E} (hD : MeasurableSet D)
    (h : Lp ℂ 2 μ) :
    (indicatorLp hD h : E → ℂ) =ᵐ[μ] D.indicator h :=
  MemLp.coeFn_toLp _

end IndicatorLp

section FourierStability

variable {E : Type*}
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  [MeasurableSpace E] [BorelSpace E]

/-- Splitting an `L^2` norm into a measurable set `D` and its complement `Dᶜ`:
`‖h‖_{L^2(E)} ≤ ‖h · 1_D‖_{L^2(E)} + ‖h · 1_{Dᶜ}‖_{L^2(E)}`. -/
theorem norm_le_norm_indicatorLp_add_compl {D : Set E} (hD : MeasurableSet D)
    (h : Lp ℂ 2 (volume : Measure E)) :
    ‖h‖ ≤ ‖indicatorLp hD h‖ + ‖indicatorLp hD.compl h‖ := by
  have hsum : indicatorLp hD h + indicatorLp hD.compl h = h := by
    refine Lp.ext ?_
    filter_upwards [Lp.coeFn_add (indicatorLp hD h) (indicatorLp hD.compl h),
      indicatorLp_coeFn hD h, indicatorLp_coeFn hD.compl h] with x hx1 hx2 hx3
    rw [hx1, Pi.add_apply, hx2, hx3]
    by_cases hx : x ∈ D <;> simp [hx]
  calc
    ‖h‖ = ‖indicatorLp hD h + indicatorLp hD.compl h‖ := by rw [hsum]
    _ ≤ ‖indicatorLp hD h‖ + ‖indicatorLp hD.compl h‖ := norm_add_le _ _

/-- Bounding the `L^2(D)` norm of a function bounded by `M ≥ 0` on a finite-measure set `D`:
`‖h · 1_D‖_{L^2(E)} ≤ M * √(volume.real D)`. -/
theorem norm_indicatorLp_le_mul_sqrt_volume_real {D : Set E} (hD : MeasurableSet D)
    (hDfin : volume D ≠ ⊤) (h : Lp ℂ 2 (volume : Measure E))
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ᵐ u ∂volume, u ∈ D → ‖h u‖ ≤ M) :
    ‖indicatorLp hD h‖ ≤ M * Real.sqrt (volume.real D) := by
  have hae : ∀ᵐ u ∂volume, ‖(indicatorLp hD h) u‖ ≤ ‖D.indicator (fun _ ↦ M) u‖ := by
    filter_upwards [indicatorLp_coeFn hD h, hM] with u hInd hu
    rw [hInd]
    by_cases huD : u ∈ D
    · simp [huD, Real.norm_of_nonneg hM0, hu huD]
    · simp [huD]
  have heLp : eLpNorm (indicatorLp hD h) 2 volume ≤ ENNReal.ofReal M * volume D ^ (1 / 2 : ℝ) := by
    calc
      eLpNorm (indicatorLp hD h) 2 volume
        ≤ eLpNorm (D.indicator (fun _ ↦ M)) 2 volume :=
          eLpNorm_mono_ae (Lp.aestronglyMeasurable _) hae
      _ = ENNReal.ofReal M * volume D ^ (1 / 2 : ℝ) := by
        rw [eLpNorm_indicator_const hD.nullMeasurableSet (by norm_num) (by norm_num),
          Real.eNorm_eq_ofReal hM0]
        simp
  rw [Lp.norm_def]
  have hRHS_ne_top : ENNReal.ofReal M * volume D ^ (1 / 2 : ℝ) ≠ ⊤ :=
    ENNReal.mul_ne_top ENNReal.ofReal_ne_top (ENNReal.rpow_ne_top_of_nonneg (by norm_num) hDfin)
  calc
    (eLpNorm (indicatorLp hD h) 2 volume).toReal
      ≤ (ENNReal.ofReal M * volume D ^ (1 / 2 : ℝ)).toReal :=
        ENNReal.toReal_mono hRHS_ne_top heLp
    _ = M * Real.sqrt (volume.real D) := by
      rw [ENNReal.toReal_mul, ENNReal.toReal_ofReal hM0, ← ENNReal.toReal_rpow,
        Measure.real, Real.sqrt_eq_rpow]

/-- **Theorem 2.1 (`fourier_l2_stability_estimate`)**: If `f, fbar, g, P ∈ L^2(E; ℂ)` satisfy
`𝓕 f = g` and `𝓕 fbar = P`, `D ⊆ E` is measurable with finite measure, and `‖g u - P u‖ ≤ M`
almost everywhere on `D` (`0 ≤ M`), then
`‖f - fbar‖_{L^2(E)} ≤ M * √(volume.real D) + ‖(g - P) · 1_{E \ D}‖_{L^2(E)}`. -/
theorem fourier_l2_stability_estimate {D : Set E} (hD : MeasurableSet D)
    (hDfin : volume D ≠ ⊤)
    {f fbar g P : Lp ℂ 2 (volume : Measure E)}
    (hf : 𝓕 f = g) (hfbar : 𝓕 fbar = P)
    {M : ℝ} (hM0 : 0 ≤ M) (hM : ∀ᵐ u ∂volume, u ∈ D → ‖(g - P) u‖ ≤ M) :
    ‖f - fbar‖ ≤ M * Real.sqrt (volume.real D) + ‖indicatorLp hD.compl (g - P)‖ := by
  have hPlanch : ‖f - fbar‖ = ‖g - P‖ := by
    have hmap : 𝓕 (f - fbar) = 𝓕 f - 𝓕 fbar := (Lp.fourierTransformₗᵢ E ℂ).map_sub f fbar
    rw [← Lp.norm_fourier_eq (f - fbar), hmap, hf, hfbar]
  calc
    ‖f - fbar‖ = ‖g - P‖ := hPlanch
    _ ≤ ‖indicatorLp hD (g - P)‖ + ‖indicatorLp hD.compl (g - P)‖ :=
      norm_le_norm_indicatorLp_add_compl hD (g - P)
    _ ≤ M * Real.sqrt (volume.real D) + ‖indicatorLp hD.compl (g - P)‖ := by
      gcongr
      exact norm_indicatorLp_le_mul_sqrt_volume_real hD hDfin (g - P) hM0 hM

/-- **Theorem 2.1 (`fourier_l2_stability_estimate_sSup`)**: Supremum form of the $L^2$ Fourier
stability estimate using explicit representatives `g₀, P₀ : E → ℂ` of `g, P` (e.g. their
continuous representatives), with `ν = (⨆ u, ‖g₀ u - P₀ u‖) * √(volume.real D)`. -/
theorem fourier_l2_stability_estimate_sSup {D : Set E} (hD : MeasurableSet D)
    (hDfin : volume D ≠ ⊤)
    {f fbar g P : Lp ℂ 2 (volume : Measure E)}
    (hf : 𝓕 f = g) (hfbar : 𝓕 fbar = P)
    {g₀ P₀ : E → ℂ} (hg_ae : (g : E → ℂ) =ᵐ[volume] g₀) (hP_ae : (P : E → ℂ) =ᵐ[volume] P₀)
    (hBdd : BddAbove (Set.range fun u : E ↦ ‖g₀ u - P₀ u‖)) :
    ‖f - fbar‖ ≤
      (⨆ u : E, ‖g₀ u - P₀ u‖) * Real.sqrt (volume.real D) +
        ‖indicatorLp hD.compl (g - P)‖ := by
  have hSup0 : 0 ≤ ⨆ u : E, ‖g₀ u - P₀ u‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  refine fourier_l2_stability_estimate hD hDfin hf hfbar hSup0 ?_
  filter_upwards [Lp.coeFn_sub g P, hg_ae, hP_ae] with u hu hg hP _
  rw [hu, Pi.sub_apply, hg, hP]
  exact le_ciSup hBdd u

/-- **Theorem 2.1 (`fourier_l2_stability_estimate_sSup_sq`)**: Exact squared-supremum form
`ν = √(((⨆ u, ‖g₀ u - P₀ u‖) ^ 2) * volume.real D)` using explicit representatives
`g₀, P₀ : E → ℂ` of `g, P`, matching Theorem 2.1 (`ArXive.tex:253-262`). -/
theorem fourier_l2_stability_estimate_sSup_sq {D : Set E} (hD : MeasurableSet D)
    (hDfin : volume D ≠ ⊤)
    {f fbar g P : Lp ℂ 2 (volume : Measure E)}
    (hf : 𝓕 f = g) (hfbar : 𝓕 fbar = P)
    {g₀ P₀ : E → ℂ} (hg_ae : (g : E → ℂ) =ᵐ[volume] g₀) (hP_ae : (P : E → ℂ) =ᵐ[volume] P₀)
    (hBdd : BddAbove (Set.range fun u : E ↦ ‖g₀ u - P₀ u‖)) :
    ‖f - fbar‖ ≤
      Real.sqrt (((⨆ u : E, ‖g₀ u - P₀ u‖) ^ 2) * volume.real D) +
        ‖indicatorLp hD.compl (g - P)‖ := by
  have hSup0 : 0 ≤ ⨆ u : E, ‖g₀ u - P₀ u‖ := Real.iSup_nonneg fun _ ↦ norm_nonneg _
  rw [Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hSup0]
  exact fourier_l2_stability_estimate_sSup hD hDfin hf hfbar hg_ae hP_ae hBdd

end FourierStability

private example :
    let D : Set ℝ := Set.Icc (0 : ℝ) 1
    let hD : MeasurableSet D := measurableSet_Icc
    let g₀ : ℝ → ℂ := fun x ↦ ((max (1 - |x|) 0 : ℝ) : ℂ)
    let P₀ : ℝ → ℂ := 0
    ∃ (f fbar g P : Lp ℂ 2 (volume : Measure ℝ)),
      𝓕 f = g ∧ 𝓕 fbar = P ∧
      (g : ℝ → ℂ) =ᵐ[volume] g₀ ∧ (P : ℝ → ℂ) =ᵐ[volume] P₀ ∧
      g₀ 0 = 1 ∧ volume.real D = 1 ∧
      ‖f - fbar‖ ≤
        Real.sqrt (((⨆ u : ℝ, ‖g₀ u - P₀ u‖) ^ 2) * volume.real D) +
          ‖indicatorLp hD.compl (g - P)‖ := by
  intro D hD g₀ P₀
  have hg₀ : Continuous g₀ :=
    Complex.continuous_ofReal.comp ((continuous_const.sub continuous_abs).max continuous_const)
  have hInd : MemLp (Set.indicator (Set.Icc (-1 : ℝ) 1) (fun _ ↦ (1 : ℝ))) 2 volume :=
    memLp_indicator_const 2 measurableSet_Icc.nullMeasurableSet (1 : ℝ)
      (Or.inr (by simp))
  have hgMem : MemLp g₀ 2 (volume : Measure ℝ) := by
    refine hInd.mono' hg₀.aestronglyMeasurable (Filter.Eventually.of_forall fun x ↦ ?_)
    by_cases hx : x ∈ Set.Icc (-1 : ℝ) 1
    · have h1 : |x| ≤ 1 := abs_le.2 hx
      have h0 : 0 ≤ 1 - |x| := sub_nonneg.2 h1
      simp only [g₀, hx, Set.indicator_of_mem]
      rw [Complex.norm_real, Real.norm_of_nonneg (le_max_of_le_right le_rfl),
        max_eq_left h0]
      linarith [abs_nonneg x]
    · have h1 : 1 < |x| := by
        rcases lt_or_ge 1 |x| with h | h
        · exact h
        · exact absurd (abs_le.1 h) hx
      have h0 : 1 - |x| ≤ 0 := by linarith
      simp [g₀, hx, max_eq_right h0]
  let g : Lp ℂ 2 (volume : Measure ℝ) := hgMem.toLp g₀
  let f : Lp ℂ 2 (volume : Measure ℝ) := 𝓕⁻ g
  refine ⟨f, 0, g, 0, (Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply g,
    (Lp.fourierTransformₗᵢ ℝ ℂ).map_zero, MemLp.coeFn_toLp hgMem, Lp.coeFn_zero _ _ _,
    by simp [g₀], by simp [D], ?_⟩
  have hBdd : BddAbove (Set.range fun u : ℝ ↦ ‖g₀ u - P₀ u‖) := by
    refine ⟨1, Set.forall_mem_range.2 fun u ↦ ?_⟩
    simp only [P₀, Pi.zero_apply, sub_zero, g₀, Complex.norm_real]
    rw [Real.norm_of_nonneg (le_max_right _ _)]
    exact max_le (by linarith [abs_nonneg u]) zero_le_one
  exact fourier_l2_stability_estimate_sSup_sq hD (by simp [D])
    ((Lp.fourierTransformₗᵢ ℝ ℂ).apply_symm_apply g) (Lp.fourierTransformₗᵢ ℝ ℂ).map_zero
    (MemLp.coeFn_toLp hgMem) (Lp.coeFn_zero _ _ _) hBdd

section RadialKernelAndSanity

/-- Radial kernel `κ(p, q) = φ(‖p - q‖)` on a normed space (Section 2.1).
On `E × ℝ`, `‖·‖` is Mathlib's product sup-norm `max ‖u - v‖ |y - z|`; see `radialKernelL2`
for the Euclidean `ℓ_2` norm on `E × ℝ`. -/
@[expose] def radialKernel {α : Type*} [NormedAddCommGroup α] (φ : ℝ → ℝ) (p q : α) : ℝ :=
  φ ‖p - q‖

/-- Unfolding lemma for `radialKernel`. -/
theorem radialKernel_def {α : Type*} [NormedAddCommGroup α] (φ : ℝ → ℝ) (p q : α) :
    radialKernel φ p q = φ ‖p - q‖ :=
  rfl

theorem radialKernel_symm {α : Type*} [NormedAddCommGroup α] (φ : ℝ → ℝ) (p q : α) :
    radialKernel φ p q = radialKernel φ q p := by
  simp only [radialKernel, norm_sub_rev]

/-- Any radial kernel on `E × ℝ` (with Mathlib's product norm) induces a symmetric VSK
collocation matrix. -/
theorem vskKernelMatrix_radialKernel_isSymm {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (φ : ℝ → ℝ) (u : Fin n → E) (gtilde : E → ℝ) :
    (vskKernelMatrix (radialKernel φ) u gtilde).IsSymm :=
  vskKernelMatrix_isSymm (radialKernel_symm φ) u gtilde

/-- Euclidean `ℓ_2` radial kernel `κ((u, y), (v, z)) = φ(√(‖u - v‖² + (y - z)²))` on `E × ℝ`,
matching the `‖·‖_2` radial norm of `ArXive.tex:192`. -/
@[expose] noncomputable def radialKernelL2 {E : Type*} [NormedAddCommGroup E]
    (φ : ℝ → ℝ) (p q : E × ℝ) : ℝ :=
  φ (Real.sqrt (‖p.1 - q.1‖ ^ 2 + (p.2 - q.2) ^ 2))

/-- Unfolding lemma for `radialKernelL2`. -/
theorem radialKernelL2_def {E : Type*} [NormedAddCommGroup E]
    (φ : ℝ → ℝ) (p q : E × ℝ) :
    radialKernelL2 φ p q = φ (Real.sqrt (‖p.1 - q.1‖ ^ 2 + (p.2 - q.2) ^ 2)) :=
  rfl

theorem radialKernelL2_symm {E : Type*} [NormedAddCommGroup E]
    (φ : ℝ → ℝ) (p q : E × ℝ) :
    radialKernelL2 φ p q = radialKernelL2 φ q p := by
  simp only [radialKernelL2_def, norm_sub_rev]
  have hsq : (p.2 - q.2) ^ 2 = (q.2 - p.2) ^ 2 := by ring
  rw [hsq]

/-- Any Euclidean `ℓ_2` radial kernel on `E × ℝ` induces a symmetric VSK collocation matrix. -/
theorem vskKernelMatrix_radialKernelL2_isSymm {E : Type*} [NormedAddCommGroup E] {n : ℕ}
    (φ : ℝ → ℝ) (u : Fin n → E) (gtilde : E → ℝ) :
    (vskKernelMatrix (radialKernelL2 φ) u gtilde).IsSymm :=
  vskKernelMatrix_isSymm (radialKernelL2_symm φ) u gtilde

/-- Concrete 2-node VSK interpolation sanity check: for `κ(p, q) = 1 + δ_{p,q}` on `ℝ × ℝ`,
nodes `u = ![0, 1]`, and `gtilde(x) = x`, the VSK collocation matrix `[[2, 1], [1, 2]]` is
invertible (`det = 3 ≠ 0`) and `vskInterp` recovers arbitrary nodal values `g = ![g₀, g₁]`. -/
theorem vskInterp_two_node_sanity (g₀ g₁ : ℝ) :
    let κ : (ℝ × ℝ) → (ℝ × ℝ) → ℝ := fun p q ↦ if p = q then 2 else 1
    let u : Fin 2 → ℝ := ![0, 1]
    let gtilde : ℝ → ℝ := fun x ↦ x
    let g : Fin 2 → ℝ := ![g₀, g₁]
    vskInterp κ u gtilde g 0 = g₀ ∧ vskInterp κ u gtilde g 1 = g₁ := by
  classical
  intro κ u gtilde g
  have hSymm : (vskKernelMatrix κ u gtilde).IsSymm := by
    refine vskKernelMatrix_isSymm (fun p q ↦ ?_) u gtilde
    simp only [κ]
    by_cases hpq : p = q
    · subst hpq; simp
    · have hqp : q ≠ p := Ne.symm hpq
      simp [hpq, hqp]
  have hdet_eq : (vskKernelMatrix κ u gtilde).det = 3 := by
    rw [Matrix.det_fin_two]
    simp [vskKernelMatrix_apply, κ, u, gtilde]
    norm_num
  have hUnit : IsUnit (vskKernelMatrix κ u gtilde) := by
    rw [Matrix.isUnit_iff_isUnit_det, hdet_eq]
    exact isUnit_iff_ne_zero.mpr (by norm_num)
  exact ⟨vskInterp_node hSymm hUnit g 0, vskInterp_node hSymm hUnit g 1⟩

end RadialKernelAndSanity

end Papers.arxiv_2505_14060
