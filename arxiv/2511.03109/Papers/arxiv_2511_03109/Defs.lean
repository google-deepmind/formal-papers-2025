module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Abraham Khan, Chao Chen, Vishwas Rao,
   Arvind K. Saibaba, "Parametric Hierarchical Matrix Approximations to Kernel Matrices",
   arXiv:2511.03109v2, https://arxiv.org/abs/2511.03109. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.LinearAlgebra.Matrix.FaceSplit
public import PaperLib.NumericalAnalysis.Approximation.ChebyshevL2
public import PaperLib.NumericalAnalysis.LinearAlgebra.ClusterTree
public import PaperLib.NumericalAnalysis.LinearAlgebra.TensorTrain

/-!
# Core Definitions: Parametric Kernels, Chebyshev Interpolation, and TT Core Algebra

Shared definitions and foundational lemmas for `arXiv:2511.03109v2`
(*Parametric Hierarchical Matrix Approximations to Kernel Matrices*):

1. **Parametric kernels and submatrices**: total dimension `deltaDim`, global Chebyshev node
   count `globalChebCount`, parametric kernel matrix `kernelMatrix`, isotropy and translation
   invariance (`IsIsotropicKernel`, `IsTranslationInvariantKernel`), and block submatrix extraction
   `submatrixBlock`.
2. **Chebyshev nodes and multidimensional Lagrange interpolation**: ascending 1D Chebyshev nodes
   `chebNode1D`, univariate Lagrange basis polynomials `lagrangePoly1D` with degree and
   reproduction APIs, multidimensional box nodes `boxChebNode` and basis functions
   `boxLagrangePoly`, and the three multidimensional kernel interpolants `phiInterp`,
   `varphiInterp`, and `psiInterp`.
3. **Tensor Chebyshev norm, mode-$k$ product, and little-endian TT core unfoldings**:
   `tensorChebNorm`, general tensor mode-$k$ matrix product `tensorModeProduct`, column-major
   core unfoldings `coreUnfold1` ($\mathbf{G}^{\{1\}}$) and `coreUnfold2` ($\mathbf{G}^{\{2\}}$),
   and mode-2 vector contraction `coreMode2Contract`.

## Main declarations

* `Papers.arxiv_2511_03109.deltaDim`, `Papers.arxiv_2511_03109.globalChebCount`,
  `Papers.arxiv_2511_03109.kernelMatrix`, `Papers.arxiv_2511_03109.IsIsotropicKernel`,
  `Papers.arxiv_2511_03109.IsTranslationInvariantKernel`,
  `Papers.arxiv_2511_03109.IsIsotropicKernel.isTranslationInvariant`,
  `Papers.arxiv_2511_03109.submatrixBlock`.
* `Papers.arxiv_2511_03109.chebNode1D`, `Papers.arxiv_2511_03109.strictMono_chebNode1D`,
  `Papers.arxiv_2511_03109.lagrangePoly1D`, `Papers.arxiv_2511_03109.lagrangePoly1D_reproduce`,
  `Papers.arxiv_2511_03109.boxChebNode`, `Papers.arxiv_2511_03109.boxLagrangePoly`,
  `Papers.arxiv_2511_03109.phiInterp`, `Papers.arxiv_2511_03109.varphiInterp`,
  `Papers.arxiv_2511_03109.psiInterp`.
* `Papers.arxiv_2511_03109.tensorChebNorm`, `Papers.arxiv_2511_03109.tensorModeProduct`,
  `Papers.arxiv_2511_03109.coreUnfold1`, `Papers.arxiv_2511_03109.coreUnfold2`,
  `Papers.arxiv_2511_03109.coreMode2Contract`.

## Source correspondence

Corresponds to `main_draft.tex` (`arXiv:2511.03109v2`):
* Section 1, Section 5: `deltaDim`,
  `kernelMatrix`, `IsIsotropicKernel`, `IsTranslationInvariantKernel`.
* Section 2.1: `tensorChebNorm`, `tensorModeProduct`,
  `coreUnfold1`, `coreUnfold2`, `coreMode2Contract`.
* Section 2.2: `chebNode1D`, `lagrangePoly1D`,
  `boxChebNode`, `boxLagrangePoly`, `phiInterp`, `varphiInterp`, `psiInterp`, `globalChebCount`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_03109

open Polynomial

/-! ### 1. Dimensions, Parametric Kernel Matrices, and Symmetry Properties -/

section Kernels

/-- Total tensor-train dimension $\Delta = 2 d + d_\theta$ combining source spatial coordinates,
parameter coordinates, and target spatial coordinates. -/
def deltaDim (d dθ : ℕ) : ℕ := 2 * d + dθ

/-- Definitional expansion of `deltaDim`. -/
theorem deltaDim_def (d dθ : ℕ) : deltaDim d dθ = 2 * d + dθ := by rfl

/-- Global Chebyshev node count $p = \max(p_s, p_\theta)$. -/
def globalChebCount (pₛ pθ : ℕ) : ℕ := max pₛ pθ

/-- Definitional expansion of `globalChebCount`. -/
theorem globalChebCount_def (pₛ pθ : ℕ) : globalChebCount pₛ pθ = max pₛ pθ := by rfl

/-- Parametric kernel matrix $\mathbf{K}(X, X; \boldsymbol{\theta}) \in \mathbb{R}^{n \times n}$
with $(i, j)$ entry $\kappa(\mathbf{x}_i, \mathbf{x}_j; \boldsymbol{\theta})$. -/
def kernelMatrix {d dθ n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ)
    (θ : EuclideanSpace ℝ (Fin dθ)) : Matrix (Fin n) (Fin n) ℝ :=
  Matrix.of fun i j ↦ κ (X i) (X j) θ

/-- Definitional expansion of `kernelMatrix`. -/
theorem kernelMatrix_def {d dθ n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ)
    (θ : EuclideanSpace ℝ (Fin dθ)) :
    kernelMatrix X κ θ = Matrix.of fun i j ↦ κ (X i) (X j) θ := by rfl

/-- Entrywise evaluation of `kernelMatrix`. -/
@[simp, grind =]
theorem kernelMatrix_apply {d dθ n : ℕ} (X : Fin n → EuclideanSpace ℝ (Fin d))
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ)
    (θ : EuclideanSpace ℝ (Fin dθ)) (i j : Fin n) :
    kernelMatrix X κ θ i j = κ (X i) (X j) θ := by rfl

/-- A parametric kernel $\kappa(\mathbf{x}, \mathbf{y}; \boldsymbol{\theta})$ is *isotropic*
if it depends on $(\mathbf{x}, \mathbf{y})$ solely through the Euclidean distance
$\|\mathbf{x} - \mathbf{y}\|_2$. -/
def IsIsotropicKernel {d dθ : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ) : Prop :=
  ∃ f : EuclideanSpace ℝ (Fin dθ) → ℝ → ℝ, ∀ x y θ, κ x y θ = f θ ‖x - y‖

/-- Definitional expansion of `IsIsotropicKernel`. -/
theorem isIsotropicKernel_def {d dθ : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ) :
    IsIsotropicKernel κ =
      (∃ f : EuclideanSpace ℝ (Fin dθ) → ℝ → ℝ, ∀ x y θ, κ x y θ = f θ ‖x - y‖) := by rfl

/-- A parametric kernel $\kappa$ is *translation-invariant* if
$\kappa(\mathbf{x} + \mathbf{c}, \mathbf{y} + \mathbf{c}; \boldsymbol{\theta}) =
\kappa(\mathbf{x}, \mathbf{y}; \boldsymbol{\theta})$ for all spatial shifts $\mathbf{c}$. -/
def IsTranslationInvariantKernel {d dθ : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ) : Prop :=
  ∀ x y c θ, κ (x + c) (y + c) θ = κ x y θ

/-- Definitional expansion of `IsTranslationInvariantKernel`. -/
theorem isTranslationInvariantKernel_def {d dθ : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ) :
    IsTranslationInvariantKernel κ =
      (∀ x y c θ, κ (x + c) (y + c) θ = κ x y θ) := by rfl

/-- Every isotropic kernel is translation-invariant. -/
theorem IsIsotropicKernel.isTranslationInvariant {d dθ : ℕ}
    {κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ}
    (hκ : IsIsotropicKernel κ) : IsTranslationInvariantKernel κ := by
  obtain ⟨f, hf⟩ := hκ
  intro x y c θ
  rw [hf (x + c) (y + c) θ, hf x y θ, add_sub_add_right_eq_sub]

/-- Submatrix block $(\mathbf{M})_b$ extracted by row embedding `e₁` and column embedding `e₂`. -/
def submatrixBlock {m n k l : ℕ} {α : Type*} (M : Matrix (Fin m) (Fin n) α)
    (e₁ : Fin k ↪ Fin m) (e₂ : Fin l ↪ Fin n) : Matrix (Fin k) (Fin l) α :=
  M.submatrix e₁ e₂

/-- Definitional expansion of `submatrixBlock`. -/
theorem submatrixBlock_def {m n k l : ℕ} {α : Type*} (M : Matrix (Fin m) (Fin n) α)
    (e₁ : Fin k ↪ Fin m) (e₂ : Fin l ↪ Fin n) :
    submatrixBlock M e₁ e₂ = M.submatrix e₁ e₂ := by rfl

/-- Entrywise evaluation of `submatrixBlock`. -/
@[simp, grind =]
theorem submatrixBlock_apply {m n k l : ℕ} {α : Type*} (M : Matrix (Fin m) (Fin n) α)
    (e₁ : Fin k ↪ Fin m) (e₂ : Fin l ↪ Fin n) (i : Fin k) (j : Fin l) :
    submatrixBlock M e₁ e₂ i j = M (e₁ i) (e₂ j) := by rfl

end Kernels

/-! ### 2. Univariate Chebyshev Nodes and Multidimensional Lagrange Interpolation -/

section PolynomialInterpolation

/-- Ascending first-kind Chebyshev nodes $\eta_0 < \dots < \eta_{p - 1}$ on $[a, b]$
(`p > 0`), obtained by reversing `Polynomial.Chebyshev.affineChebyshevZeroNode`. -/
noncomputable def chebNode1D (a b : ℝ) (p : ℕ) (hp : 0 < p) (j : Fin p) : ℝ :=
  Polynomial.Chebyshev.affineChebyshevZeroNode a b (p - 1)
    ((j.cast (Nat.sub_add_cancel hp).symm).rev)

/-- Definitional expansion of `chebNode1D`. -/
theorem chebNode1D_def (a b : ℝ) (p : ℕ) (hp : 0 < p) (j : Fin p) :
    chebNode1D a b p hp j = Polynomial.Chebyshev.affineChebyshevZeroNode a b (p - 1)
      ((j.cast (Nat.sub_add_cancel hp).symm).rev) := by rfl

/-- Every node `chebNode1D a b p hp j` lies in $[a, b]$ whenever $a \le b$. -/
theorem chebNode1D_mem_Icc {a b : ℝ} (hab : a ≤ b) (p : ℕ) (hp : 0 < p) (j : Fin p) :
    chebNode1D a b p hp j ∈ Set.Icc a b :=
  Polynomial.Chebyshev.affineChebyshevZeroNode_mem_Icc hab (p - 1) _

/-- When $a < b$, `chebNode1D a b p hp` is strictly increasing. -/
theorem strictMono_chebNode1D {a b : ℝ} (hab : a < b) (p : ℕ) (hp : 0 < p) :
    StrictMono (chebNode1D a b p hp) := by
  intro i j hij
  refine Polynomial.Chebyshev.strictAnti_affineChebyshevZeroNode hab (p - 1) ?_
  rw [Fin.rev_lt_rev]
  exact hij

/-- When $a < b$, the $p$ nodes `chebNode1D a b p hp` are pairwise distinct. -/
theorem injective_chebNode1D {a b : ℝ} (hab : a < b) (p : ℕ) (hp : 0 < p) :
    Function.Injective (chebNode1D a b p hp) :=
  (strictMono_chebNode1D hab p hp).injective

/-- Degree-$(p - 1)$ univariate Lagrange basis polynomial $\ell_k^{([a, b])}$ at the Chebyshev
nodes `chebNode1D a b p hp`. -/
noncomputable def lagrangePoly1D (a b : ℝ) (p : ℕ) (hp : 0 < p) (k : Fin p) : ℝ[X] :=
  Lagrange.basis Finset.univ (chebNode1D a b p hp) k

/-- Definitional expansion of `lagrangePoly1D`. -/
theorem lagrangePoly1D_def (a b : ℝ) (p : ℕ) (hp : 0 < p) (k : Fin p) :
    lagrangePoly1D a b p hp k = Lagrange.basis Finset.univ (chebNode1D a b p hp) k := by rfl

/-- Evaluation of `lagrangePoly1D` at `chebNode1D` satisfies the Kronecker delta relation when
$a < b$. -/
@[simp, grind =]
theorem lagrangePoly1D_eval_node {a b : ℝ} (hab : a < b) (p : ℕ) (hp : 0 < p) (k j : Fin p) :
    (lagrangePoly1D a b p hp k).eval (chebNode1D a b p hp j) = if k = j then 1 else 0 := by
  by_cases hkj : k = j
  · subst hkj
    simp [lagrangePoly1D_def,
      Lagrange.eval_basis_self (injective_chebNode1D hab p hp).injOn (Finset.mem_univ k)]
  · simp [lagrangePoly1D_def, hkj,
      Lagrange.eval_basis_of_ne hkj (Finset.mem_univ j)]

/-- Every univariate Chebyshev-Lagrange basis polynomial `lagrangePoly1D a b p hp k` has degree
strictly less than $p$. -/
theorem natDegree_lagrangePoly1D_lt (a b : ℝ) (p : ℕ) (hp : 0 < p) (k : Fin p) :
    (lagrangePoly1D a b p hp k).natDegree < p := by
  classical
  rw [lagrangePoly1D_def, Lagrange.basis]
  have hle : (∏ j ∈ (Finset.univ : Finset (Fin p)).erase k,
      (Lagrange.basisDivisor (chebNode1D a b p hp k) (chebNode1D a b p hp j))).natDegree ≤
      ∑ j ∈ (Finset.univ : Finset (Fin p)).erase k,
        (Lagrange.basisDivisor (chebNode1D a b p hp k) (chebNode1D a b p hp j)).natDegree :=
    Polynomial.natDegree_prod_le _ _
  have hterm : ∀ j ∈ (Finset.univ : Finset (Fin p)).erase k,
      (Lagrange.basisDivisor (chebNode1D a b p hp k) (chebNode1D a b p hp j)).natDegree ≤ 1 := by
    intro j _
    rw [Lagrange.basisDivisor]
    exact (Polynomial.natDegree_mul_le).trans (by simp)
  have hsum := hle.trans (Finset.sum_le_sum hterm)
  rw [Finset.sum_const, smul_eq_mul, mul_one,
    Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_fin] at hsum
  exact Nat.lt_of_le_of_lt hsum (Nat.sub_lt hp one_pos)

/-- Lagrange reproduction identity: for $a < b$, every polynomial $q \in \mathbb{R}[X]$ of degree
strictly less than $p$ is reproduced by its values at `chebNode1D a b p hp`. -/
theorem lagrangePoly1D_reproduce_poly {a b : ℝ} (hab : a < b) (p : ℕ) (hp : 0 < p)
    {q : ℝ[X]} (hq : q.natDegree < p) :
    q = ∑ k : Fin p, q.eval (chebNode1D a b p hp k) • lagrangePoly1D a b p hp k := by
  have hinj : Set.InjOn (chebNode1D a b p hp) (Finset.univ : Finset (Fin p)) :=
    (injective_chebNode1D hab p hp).injOn
  have hdeg : q.degree < (Finset.univ : Finset (Fin p)).card := by
    rw [Finset.card_fin]
    rcases eq_or_ne q 0 with rfl | hq0
    · simp
    · rw [Polynomial.degree_eq_natDegree hq0]
      exact Nat.cast_lt.mpr hq
  have hint := Lagrange.eq_interpolate_of_eval_eq (fun k ↦ q.eval (chebNode1D a b p hp k))
    hinj hdeg (fun _ _ ↦ rfl)
  conv_lhs => rw [hint]
  simp [Lagrange.interpolate_apply, lagrangePoly1D_def, Polynomial.smul_eq_C_mul]

/-- Pointwise evaluation form of `lagrangePoly1D_reproduce_poly`. -/
theorem lagrangePoly1D_reproduce {a b : ℝ} (hab : a < b) (p : ℕ) (hp : 0 < p)
    {q : ℝ[X]} (hq : q.natDegree < p) (x : ℝ) :
    q.eval x = ∑ k : Fin p, q.eval (chebNode1D a b p hp k) *
      (lagrangePoly1D a b p hp k).eval x := by
  conv_lhs => rw [lagrangePoly1D_reproduce_poly hab p hp hq]
  change (evalRingHom x) _ = _
  rw [map_sum]
  simp [Polynomial.eval_smul]

/-- Partition-of-unity property of univariate Chebyshev-Lagrange polynomials when $a < b$. -/
theorem sum_lagrangePoly1D_eq_one {a b : ℝ} (hab : a < b) (p : ℕ) (hp : 0 < p) (x : ℝ) :
    ∑ k : Fin p, (lagrangePoly1D a b p hp k).eval x = 1 := by
  have hq : (1 : ℝ[X]).natDegree < p := by simpa using hp
  simpa using (lagrangePoly1D_reproduce hab p hp hq x).symm

/-- Multidimensional Chebyshev node $\vec{\eta}_{\vec{\imath}}^{(B)} \in \mathbb{R}^d$ associated
with a hyperbox $B$ and multi-index $\vec{\imath} \in \{0, \dots, p - 1\}^d$. -/
noncomputable def boxChebNode {d : ℕ} (B : ClusterTree.Box d) (p : ℕ) (hp : 0 < p)
    (idx : Fin d → Fin p) : EuclideanSpace ℝ (Fin d) :=
  WithLp.toLp 2 fun k ↦ chebNode1D (B.lo k) (B.hi k) p hp (idx k)

/-- Definitional expansion of `boxChebNode`. -/
theorem boxChebNode_def {d : ℕ} (B : ClusterTree.Box d) (p : ℕ) (hp : 0 < p)
    (idx : Fin d → Fin p) :
    boxChebNode B p hp idx = WithLp.toLp 2 fun k ↦ chebNode1D (B.lo k) (B.hi k) p hp (idx k) := by
  rfl

/-- Coordinate evaluation of `boxChebNode`. -/
@[simp, grind =]
theorem boxChebNode_apply {d : ℕ} (B : ClusterTree.Box d) (p : ℕ) (hp : 0 < p)
    (idx : Fin d → Fin p) (k : Fin d) :
    boxChebNode B p hp idx k = chebNode1D (B.lo k) (B.hi k) p hp (idx k) := by rfl

/-- Every multidimensional Chebyshev node of `B` lies inside `B.toSet`. -/
theorem boxChebNode_mem_toSet {d : ℕ} (B : ClusterTree.Box d) (p : ℕ) (hp : 0 < p)
    (idx : Fin d → Fin p) :
    boxChebNode B p hp idx ∈ B.toSet := by
  intro k
  exact chebNode1D_mem_Icc (B.le k) p hp (idx k)

/-- Multidimensional tensor-product Lagrange polynomial
$\Lambda_{\vec{\imath}}^{(B)}(\mathbf{x}) = \prod_{k = 1}^{d} \ell_{i_k}^{(B_k)}(x_k)$. -/
noncomputable def boxLagrangePoly {d : ℕ} (B : ClusterTree.Box d) (p : ℕ) (hp : 0 < p)
    (idx : Fin d → Fin p) (x : EuclideanSpace ℝ (Fin d)) : ℝ :=
  ∏ k : Fin d, (lagrangePoly1D (B.lo k) (B.hi k) p hp (idx k)).eval (x k)

/-- Definitional expansion of `boxLagrangePoly`. -/
theorem boxLagrangePoly_def {d : ℕ} (B : ClusterTree.Box d) (p : ℕ) (hp : 0 < p)
    (idx : Fin d → Fin p) (x : EuclideanSpace ℝ (Fin d)) :
    boxLagrangePoly B p hp idx x =
      ∏ k : Fin d, (lagrangePoly1D (B.lo k) (B.hi k) p hp (idx k)).eval (x k) := by rfl

/-- Kronecker delta evaluation of `boxLagrangePoly` at `boxChebNode` when $B$ has strictly
positive edge lengths in all coordinates. -/
@[simp, grind =]
theorem boxLagrangePoly_at_node {d : ℕ} {B : ClusterTree.Box d}
    (hB : ∀ k : Fin d, B.lo k < B.hi k) (p : ℕ) (hp : 0 < p) (idx idx' : Fin d → Fin p) :
    boxLagrangePoly B p hp idx (boxChebNode B p hp idx') = if idx = idx' then 1 else 0 := by
  classical
  rw [boxLagrangePoly_def]
  simp only [boxChebNode_apply, lagrangePoly1D_eval_node (hB _) p hp]
  by_cases h : idx = idx'
  · subst h
    simp
  · simp only [h, ↓reduceIte]
    have hne : ∃ k : Fin d, idx k ≠ idx' k := by
      by_contra hall
      push Not at hall
      exact h (funext hall)
    obtain ⟨k, hk⟩ := hne
    exact Finset.prod_eq_zero (Finset.mem_univ k) (by simp [hk])

/-- Multidimensional partition of unity for `boxLagrangePoly`. -/
theorem sum_boxLagrangePoly_eq_one {d : ℕ} {B : ClusterTree.Box d}
    (hB : ∀ k : Fin d, B.lo k < B.hi k) (p : ℕ) (hp : 0 < p) (x : EuclideanSpace ℝ (Fin d)) :
    ∑ idx : Fin d → Fin p, boxLagrangePoly B p hp idx x = 1 := by
  simp only [boxLagrangePoly_def]
  rw [← Fintype.prod_sum (fun k j ↦ (lagrangePoly1D (B.lo k) (B.hi k) p hp j).eval (x k))]
  exact Finset.prod_eq_one fun k _ ↦ sum_lagrangePoly1D_eq_one (hB k) p hp (x k)

/-- Three-way spatial-and-parameter multidimensional Chebyshev-Lagrange kernel interpolant
$\phi^{(\sigma \times \tau)}(\mathbf{x}, \mathbf{y}; \boldsymbol{\theta})$. -/
noncomputable def phiInterp {d dθ : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ)
    (Bσ Bτ : ClusterTree.Box d) (Bθ : ClusterTree.Box dθ)
    (pₛ pθ : ℕ) (hpₛ : 0 < pₛ) (hpθ : 0 < pθ)
    (x y : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin dθ)) : ℝ :=
  ∑ i : Fin d → Fin pₛ, ∑ k : Fin dθ → Fin pθ, ∑ j : Fin d → Fin pₛ,
    κ (boxChebNode Bσ pₛ hpₛ i) (boxChebNode Bτ pₛ hpₛ j) (boxChebNode Bθ pθ hpθ k) *
      boxLagrangePoly Bσ pₛ hpₛ i x * boxLagrangePoly Bθ pθ hpθ k θ *
      boxLagrangePoly Bτ pₛ hpₛ j y

/-- Definitional expansion of `phiInterp`. -/
theorem phiInterp_def {d dθ : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ)
    (Bσ Bτ : ClusterTree.Box d) (Bθ : ClusterTree.Box dθ)
    (pₛ pθ : ℕ) (hpₛ : 0 < pₛ) (hpθ : 0 < pθ)
    (x y : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin dθ)) :
    phiInterp κ Bσ Bτ Bθ pₛ pθ hpₛ hpθ x y θ =
      ∑ i : Fin d → Fin pₛ, ∑ k : Fin dθ → Fin pθ, ∑ j : Fin d → Fin pₛ,
        κ (boxChebNode Bσ pₛ hpₛ i) (boxChebNode Bτ pₛ hpₛ j) (boxChebNode Bθ pθ hpθ k) *
          boxLagrangePoly Bσ pₛ hpₛ i x * boxLagrangePoly Bθ pθ hpθ k θ *
          boxLagrangePoly Bτ pₛ hpₛ j y := by rfl

/-- Exact nodal interpolation property of `phiInterp`. -/
theorem phiInterp_at_nodes {d dθ : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ)
    {Bσ Bτ : ClusterTree.Box d} {Bθ : ClusterTree.Box dθ}
    (hσ : ∀ k, Bσ.lo k < Bσ.hi k) (hτ : ∀ k, Bτ.lo k < Bτ.hi k) (hθ : ∀ k, Bθ.lo k < Bθ.hi k)
    (pₛ pθ : ℕ) (hpₛ : 0 < pₛ) (hpθ : 0 < pθ)
    (i : Fin d → Fin pₛ) (j : Fin d → Fin pₛ) (k : Fin dθ → Fin pθ) :
    phiInterp κ Bσ Bτ Bθ pₛ pθ hpₛ hpθ
      (boxChebNode Bσ pₛ hpₛ i) (boxChebNode Bτ pₛ hpₛ j) (boxChebNode Bθ pθ hpθ k) =
      κ (boxChebNode Bσ pₛ hpₛ i) (boxChebNode Bτ pₛ hpₛ j) (boxChebNode Bθ pθ hpθ k) := by
  classical
  rw [phiInterp_def]
  simp only [boxLagrangePoly_at_node hσ, boxLagrangePoly_at_node hτ, boxLagrangePoly_at_node hθ]
  simp [Finset.sum_ite_eq']

/-- Spatial-only multidimensional Chebyshev-Lagrange kernel interpolant
$\varphi^{(\sigma \times \tau)}(\mathbf{x}, \mathbf{y}; \boldsymbol{\theta})$. -/
noncomputable def varphiInterp {d dθ : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ)
    (Bσ Bτ : ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ)
    (x y : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin dθ)) : ℝ :=
  ∑ i : Fin d → Fin pₛ, ∑ j : Fin d → Fin pₛ,
    κ (boxChebNode Bσ pₛ hpₛ i) (boxChebNode Bτ pₛ hpₛ j) θ *
      boxLagrangePoly Bσ pₛ hpₛ i x * boxLagrangePoly Bτ pₛ hpₛ j y

/-- Definitional expansion of `varphiInterp`. -/
theorem varphiInterp_def {d dθ : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ)
    (Bσ Bτ : ClusterTree.Box d) (pₛ : ℕ) (hpₛ : 0 < pₛ)
    (x y : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin dθ)) :
    varphiInterp κ Bσ Bτ pₛ hpₛ x y θ =
      ∑ i : Fin d → Fin pₛ, ∑ j : Fin d → Fin pₛ,
        κ (boxChebNode Bσ pₛ hpₛ i) (boxChebNode Bτ pₛ hpₛ j) θ *
          boxLagrangePoly Bσ pₛ hpₛ i x * boxLagrangePoly Bτ pₛ hpₛ j y := by rfl

/-- Exact nodal interpolation property of `varphiInterp`. -/
theorem varphiInterp_at_nodes {d dθ : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ)
    {Bσ Bτ : ClusterTree.Box d}
    (hσ : ∀ k, Bσ.lo k < Bσ.hi k) (hτ : ∀ k, Bτ.lo k < Bτ.hi k)
    (pₛ : ℕ) (hpₛ : 0 < pₛ) (i j : Fin d → Fin pₛ) (θ : EuclideanSpace ℝ (Fin dθ)) :
    varphiInterp κ Bσ Bτ pₛ hpₛ (boxChebNode Bσ pₛ hpₛ i) (boxChebNode Bτ pₛ hpₛ j) θ =
      κ (boxChebNode Bσ pₛ hpₛ i) (boxChebNode Bτ pₛ hpₛ j) θ := by
  classical
  rw [varphiInterp_def]
  simp only [boxLagrangePoly_at_node hσ, boxLagrangePoly_at_node hτ]
  simp [Finset.sum_ite_eq']

/-- Parameter-only multidimensional Chebyshev-Lagrange kernel interpolant
$\psi(\mathbf{x}, \mathbf{y}; \boldsymbol{\theta})$. -/
noncomputable def psiInterp {d dθ : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ)
    (Bθ : ClusterTree.Box dθ) (pθ : ℕ) (hpθ : 0 < pθ)
    (x y : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin dθ)) : ℝ :=
  ∑ k : Fin dθ → Fin pθ,
    κ x y (boxChebNode Bθ pθ hpθ k) * boxLagrangePoly Bθ pθ hpθ k θ

/-- Definitional expansion of `psiInterp`. -/
theorem psiInterp_def {d dθ : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ)
    (Bθ : ClusterTree.Box dθ) (pθ : ℕ) (hpθ : 0 < pθ)
    (x y : EuclideanSpace ℝ (Fin d)) (θ : EuclideanSpace ℝ (Fin dθ)) :
    psiInterp κ Bθ pθ hpθ x y θ =
      ∑ k : Fin dθ → Fin pθ,
        κ x y (boxChebNode Bθ pθ hpθ k) * boxLagrangePoly Bθ pθ hpθ k θ := by rfl

/-- Exact nodal interpolation property of `psiInterp`. -/
theorem psiInterp_at_nodes {d dθ : ℕ}
    (κ : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin d) →
      EuclideanSpace ℝ (Fin dθ) → ℝ)
    {Bθ : ClusterTree.Box dθ} (hθ : ∀ k, Bθ.lo k < Bθ.hi k)
    (pθ : ℕ) (hpθ : 0 < pθ) (x y : EuclideanSpace ℝ (Fin d)) (k : Fin dθ → Fin pθ) :
    psiInterp κ Bθ pθ hpθ x y (boxChebNode Bθ pθ hpθ k) =
      κ x y (boxChebNode Bθ pθ hpθ k) := by
  classical
  rw [psiInterp_def]
  simp only [boxLagrangePoly_at_node hθ]
  simp [Finset.sum_ite_eq']

end PolynomialInterpolation

/-! ### 3. Tensor Chebyshev Norm and Little-Endian TT Core Unfoldings -/

section TensorTrainHelpers

/-- Chebyshev norm $\|\boldsymbol{\mathcal{X}}\|_C = \max_{\mathbf{i}} |\mathcal{X}_{\mathbf{i}}|$
of a real tensor indexed by a nonempty finite type `α`. -/
def tensorChebNorm {α : Type*} [Fintype α] [Nonempty α] (X : α → ℝ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty fun i ↦ |X i|

/-- Definitional expansion of `tensorChebNorm`. -/
theorem tensorChebNorm_def {α : Type*} [Fintype α] [Nonempty α] (X : α → ℝ) :
    tensorChebNorm X = Finset.univ.sup' Finset.univ_nonempty fun i ↦ |X i| := by rfl

/-- Nonnegativity of `tensorChebNorm`. -/
theorem tensorChebNorm_nonneg {α : Type*} [Fintype α] [Nonempty α] (X : α → ℝ) :
    0 ≤ tensorChebNorm X := by
  obtain ⟨i⟩ := ‹Nonempty α›
  exact (abs_nonneg (X i)).trans (Finset.le_sup' (fun j ↦ |X j|) (Finset.mem_univ i))

/-- Entrywise bound by `tensorChebNorm`. -/
theorem abs_apply_le_tensorChebNorm {α : Type*} [Fintype α] [Nonempty α] (X : α → ℝ) (i : α) :
    |X i| ≤ tensorChebNorm X :=
  Finset.le_sup' (fun j ↦ |X j|) (Finset.mem_univ i)

/-- Subadditivity of `tensorChebNorm`. -/
theorem tensorChebNorm_add_le {α : Type*} [Fintype α] [Nonempty α] (X Y : α → ℝ) :
    tensorChebNorm (X + Y) ≤ tensorChebNorm X + tensorChebNorm Y := by
  refine Finset.sup'_le Finset.univ_nonempty _ fun i _ ↦ ?_
  calc |X i + Y i| ≤ |X i| + |Y i| := abs_add_le _ _
    _ ≤ tensorChebNorm X + tensorChebNorm Y :=
        add_le_add (abs_apply_le_tensorChebNorm X i) (abs_apply_le_tensorChebNorm Y i)

/-- Little-endian first unfolding $\mathbf{G}^{\{1\}} = \mathrm{reshape}(\mathcal{G}, [r_L, m r_R])$
of a three-way TT core `G : Fin rL → Fin m → Fin rR → R`. -/
def coreUnfold1 {rL m rR : ℕ} {R : Type*} (G : Fin rL → Fin m → Fin rR → R) :
    Matrix (Fin rL) (Fin (rR * m)) R :=
  Matrix.of fun α c ↦ let p := finProdFinEquiv.symm c; G α p.2 p.1

/-- Definitional expansion of `coreUnfold1`. -/
theorem coreUnfold1_def {rL m rR : ℕ} {R : Type*} (G : Fin rL → Fin m → Fin rR → R) :
    coreUnfold1 G = Matrix.of fun α c ↦ let p := finProdFinEquiv.symm c; G α p.2 p.1 := by rfl

/-- Coordinate evaluation of `coreUnfold1` at flattened column `finProdFinEquiv (β, s)`. -/
@[simp, grind =]
theorem coreUnfold1_apply_finProd {rL m rR : ℕ} {R : Type*} (G : Fin rL → Fin m → Fin rR → R)
    (α : Fin rL) (β : Fin rR) (s : Fin m) :
    coreUnfold1 G α (finProdFinEquiv (β, s)) = G α s β := by
  rw [coreUnfold1_def, Matrix.of_apply, Equiv.symm_apply_apply]

/-- Entrywise evaluation of `coreUnfold1`. -/
theorem coreUnfold1_apply {rL m rR : ℕ} {R : Type*} (G : Fin rL → Fin m → Fin rR → R)
    (α : Fin rL) (c : Fin (rR * m)) :
    coreUnfold1 G α c = G α (finProdFinEquiv.symm c).2 (finProdFinEquiv.symm c).1 := by rfl

/-- Little-endian second unfolding $\mathbf{G}^{\{2\}} =
\mathrm{reshape}(\mathcal{G}, [r_L m, r_R])$ of a three-way TT core
`G : Fin rL → Fin m → Fin rR → R`. -/
def coreUnfold2 {rL m rR : ℕ} {R : Type*} (G : Fin rL → Fin m → Fin rR → R) :
    Matrix (Fin (m * rL)) (Fin rR) R :=
  Matrix.of fun r β ↦ let p := finProdFinEquiv.symm r; G p.2 p.1 β

/-- Definitional expansion of `coreUnfold2`. -/
theorem coreUnfold2_def {rL m rR : ℕ} {R : Type*} (G : Fin rL → Fin m → Fin rR → R) :
    coreUnfold2 G = Matrix.of fun r β ↦ let p := finProdFinEquiv.symm r; G p.2 p.1 β := by rfl

/-- Coordinate evaluation of `coreUnfold2` at flattened row `finProdFinEquiv (s, α)`. -/
@[simp, grind =]
theorem coreUnfold2_apply_finProd {rL m rR : ℕ} {R : Type*} (G : Fin rL → Fin m → Fin rR → R)
    (s : Fin m) (α : Fin rL) (β : Fin rR) :
    coreUnfold2 G (finProdFinEquiv (s, α)) β = G α s β := by
  rw [coreUnfold2_def, Matrix.of_apply, Equiv.symm_apply_apply]

/-- Entrywise evaluation of `coreUnfold2`. -/
theorem coreUnfold2_apply {rL m rR : ℕ} {R : Type*} (G : Fin rL → Fin m → Fin rR → R)
    (r : Fin (m * rL)) (β : Fin rR) :
    coreUnfold2 G r β = G (finProdFinEquiv.symm r).2 (finProdFinEquiv.symm r).1 β := by rfl

/-- Mode-2 contraction $\mathcal{G} \times_2 \mathbf{v} \in \mathbb{R}^{r_L \times r_R}$ of a
three-way TT core `G : Fin rL → Fin m → Fin rR → R` with a vector `v : Fin m → R`. -/
def coreMode2Contract {rL m rR : ℕ} {R : Type*} [CommSemiring R]
    (G : Fin rL → Fin m → Fin rR → R) (v : Fin m → R) : Matrix (Fin rL) (Fin rR) R :=
  Matrix.of fun α β ↦ ∑ s : Fin m, G α s β * v s

/-- Definitional expansion of `coreMode2Contract`. -/
theorem coreMode2Contract_def {rL m rR : ℕ} {R : Type*} [CommSemiring R]
    (G : Fin rL → Fin m → Fin rR → R) (v : Fin m → R) :
    coreMode2Contract G v = Matrix.of fun α β ↦ ∑ s : Fin m, G α s β * v s := by rfl

/-- Entrywise evaluation of `coreMode2Contract`. -/
@[simp, grind =]
theorem coreMode2Contract_apply {rL m rR : ℕ} {R : Type*} [CommSemiring R]
    (G : Fin rL → Fin m → Fin rR → R) (v : Fin m → R) (α : Fin rL) (β : Fin rR) :
    coreMode2Contract G v α β = ∑ s : Fin m, G α s β * v s := by rfl

/-- General mode-$k$ tensor-matrix product $\boldsymbol{\mathcal{Y}} =
\boldsymbol{\mathcal{X}} \times_k \mathbf{A}$ (`main_draft.tex`, Section 2.1, lines 237–239) of a
$q$-way tensor `X : ((t : Fin q) → Fin (dims t)) → R` with a matrix
`A : Matrix (Fin m) (Fin (dims k)) R`. -/
def tensorModeProduct {q : ℕ} {dims : Fin q → ℕ} {m : ℕ} {R : Type*} [CommSemiring R]
    (X : ((t : Fin q) → Fin (dims t)) → R) (k : Fin q) (A : Matrix (Fin m) (Fin (dims k)) R)
    (idx : (t : Fin q) → Fin (Function.update dims k m t)) : R :=
  ∑ s : Fin (dims k),
    X (fun t ↦ if h : t = k then h ▸ s
      else Fin.cast (Function.update_of_ne h m dims) (idx t)) *
      A (Fin.cast (Function.update_self k m dims) (idx k)) s

/-- Definitional expansion of `tensorModeProduct`. -/
theorem tensorModeProduct_def {q : ℕ} {dims : Fin q → ℕ} {m : ℕ} {R : Type*} [CommSemiring R]
    (X : ((t : Fin q) → Fin (dims t)) → R) (k : Fin q) (A : Matrix (Fin m) (Fin (dims k)) R)
    (idx : (t : Fin q) → Fin (Function.update dims k m t)) :
    tensorModeProduct X k A idx = ∑ s : Fin (dims k),
      X (fun t ↦ if h : t = k then h ▸ s
        else Fin.cast (Function.update_of_ne h m dims) (idx t)) *
        A (Fin.cast (Function.update_self k m dims) (idx k)) s := by rfl

/-- Entrywise evaluation of `tensorModeProduct`. -/
@[simp, grind =]
theorem tensorModeProduct_apply {q : ℕ} {dims : Fin q → ℕ} {m : ℕ} {R : Type*} [CommSemiring R]
    (X : ((t : Fin q) → Fin (dims t)) → R) (k : Fin q) (A : Matrix (Fin m) (Fin (dims k)) R)
    (idx : (t : Fin q) → Fin (Function.update dims k m t)) :
    tensorModeProduct X k A idx = ∑ s : Fin (dims k),
      X (fun t ↦ if h : t = k then h ▸ s
        else Fin.cast (Function.update_of_ne h m dims) (idx t)) *
        A (Fin.cast (Function.update_self k m dims) (idx k)) s := by rfl

/-- `coreMode2Contract G v` agrees with the mode-2 (`1 : Fin 3`) `tensorModeProduct` of the 3-way
core `G` against the $1 \times m$ row matrix `Matrix.of fun _ s ↦ v s`. -/
theorem coreMode2Contract_eq_tensorModeProduct {rL m rR : ℕ} {R : Type*} [CommSemiring R]
    (G : Fin rL → Fin m → Fin rR → R) (v : Fin m → R) (α : Fin rL) (β : Fin rR) :
    coreMode2Contract G v α β =
      tensorModeProduct (q := 3) (dims := ![rL, m, rR]) (m := 1)
        (fun idx ↦ G (idx 0) (idx 1) (idx 2)) 1 (Matrix.of fun _ s ↦ v s)
        (fun t ↦ match t with
          | 0 => α
          | 1 => ⟨0, by simp⟩
          | 2 => β) := by
  rw [coreMode2Contract_apply, tensorModeProduct_def]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rfl

end TensorTrainHelpers

end Papers.arxiv_2511_03109
