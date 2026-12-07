module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mikhail S. Arbatskiy, Maksim V. Kukushkin,
   Dmitriy E. Balandin, Alexey V. Churov, "Natural methods of unsupervised topological
   alignment", arXiv:2510.26631v2, https://arxiv.org/abs/2510.26631v2. Original paper copyright (c)
   2026 the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_26631.CoupledLaplacian
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import TauCeti.Analysis.InnerProductSpace.NormalOperator

/-!
# Generalized Eigenvalue Problem and B-Orthogonal Complements

Formalization of Subsection 3.1.1 (generalized eigenvectors, `B`-orthogonal kernel complementation,
the `B`-normality spectral criterion, and `B`-orthonormal eigenbases on `\mathbf{1}^{\perp(B)}`) of
*Natural methods of unsupervised topological alignment* (`arXiv:2510.26631v2`) under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2510_26631.bInner`, `Papers.arxiv_2510_26631.IsBOrthonormal`,
  `Papers.arxiv_2510_26631.IsCompleteBOrthonormalEigenbasis`,
  `Papers.arxiv_2510_26631.HasCompleteBOrthonormalEigenbasis`: `B`-sesquilinear form,
  `B`-orthonormality, and complete `B`-orthonormal generalized eigenbases for `L e = λ B e`.
- `Papers.arxiv_2510_26631.IsBNormal`,
  `Papers.arxiv_2510_26631.posDef_of_isBOrthonormal_basis`,
  `Papers.arxiv_2510_26631.hasCompleteBOrthonormalEigenbasis_iff`,
  `Papers.arxiv_2510_26631.exists_conjTranspose_mul_mul_eq_one_of_posDef`: `B`-normality,
  the necessary-and-sufficient criterion for a complete `B`-orthonormal generalized eigenbasis, and
  congruence normalization `P^* B P = I` for positive definite `B`.
- `Papers.arxiv_2510_26631.bOrthogonal`,
  `Papers.arxiv_2510_26631.isCompl_bOrthogonal_of_posDef`: `B`-orthogonal complement and
  direct-sum decomposition `ℂ^n = S ⊕_B S^{\perp(B)}` for positive definite `B`.
- `Papers.arxiv_2510_26631.oneVec`,
  `Papers.arxiv_2510_26631.IsPerpBOrthonormalEigenbasis`,
  `Papers.arxiv_2510_26631.exists_perp_bOrthonormalEigenbasis`,
  `Papers.arxiv_2510_26631.perpEigenvalues_ne_zero_of_connected`,
  `Papers.arxiv_2510_26631.generalizedEigenproblem_nonHermitian_witness`: all-ones vector,
  `B`-orthonormal generalized eigenbasis of `coupledLaplacian W` on `\mathbf{1}^{\perp(B)}`,
  non-vanishing of all `n - 1` perpendicular eigenvalues on connected support graphs, and a
  non-Hermitian `2 × 2` witness with non-scalar `B`.

## Source correspondence

- Subsection 3.1.1 intro & eqs. `\eqref{4y}`, `\eqref{6y}`, `ℂ^n = \mathrm{N}(L) ⊕_B`
  `\mathrm{N}(L)^{\perp(B)}` (lines 370–408 of `Aligh-arXive.tex`): `bInner`, `IsBOrthonormal`,
  `bOrthogonal`, `isCompl_bOrthogonal_of_posDef`, `oneVec`, `IsPerpBOrthonormalEigenbasis`,
  `exists_perp_bOrthonormalEigenbasis`, `perpEigenvalues_ne_zero_of_connected`,
  `generalizedEigenproblem_nonHermitian_witness`.
- Theorem 2 (`\label{T2}`, lines 424–496 of `Aligh-arXive.tex`):
  `IsCompleteBOrthonormalEigenbasis`, `HasCompleteBOrthonormalEigenbasis`, `IsBNormal`,
  `isBNormal_iff_conj_comm`, `isBNormal_inv_mul_iff`, `posDef_of_isBOrthonormal_basis`,
  `hasCompleteBOrthonormalEigenbasis_iff`, `exists_conjTranspose_mul_mul_eq_one_of_posDef`,
  `generalizedEigenproblem_nonHermitian_witness`.

## Formalization Notes

None.
-/

public section

open scoped ComplexOrder InnerProductSpace Matrix

namespace Papers.arxiv_2510_26631

private theorem toEuclideanLin_mul {n : Type*} [Fintype n] [DecidableEq n] (A B : Matrix n n ℂ) :
    Matrix.toEuclideanLin (A * B) = Matrix.toEuclideanLin A ∘ₗ Matrix.toEuclideanLin B := by
  ext1 x; ext i; simp [toEuclideanLin_apply]

private theorem toEuclideanLin_one_eq {n : Type*} [Fintype n] [DecidableEq n] :
    Matrix.toEuclideanLin (1 : Matrix n n ℂ) = 1 := by ext1 x; ext i; simp

private theorem mul_inv_eq_one_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : IsUnit B) : B * B⁻¹ = 1 :=
  Matrix.mul_nonsing_inv B ((Matrix.isUnit_iff_isUnit_det B).mp hB)

private theorem inv_mul_eq_one_of_isUnit {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : IsUnit B) : B⁻¹ * B = 1 :=
  Matrix.nonsing_inv_mul B ((Matrix.isUnit_iff_isUnit_det B).mp hB)

/-! ### Subsection 3.1.1: B-Inner Product, B-Orthonormality, and B-Normality -/

/-- The `B`-sesquilinear form `(B x, y)_{ℂ^n}` on `EuclideanSpace ℂ n`. -/
noncomputable def bInner {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ)
    (x y : EuclideanSpace ℂ n) : ℂ := cInner (Matrix.toEuclideanLin B x) y

/-- Definitional unfolding of `bInner`. -/
theorem bInner_def {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ)
    (x y : EuclideanSpace ℂ n) : bInner B x y = cInner (Matrix.toEuclideanLin B x) y := by rfl

private theorem bInner_eq_inner {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ)
    (x y : EuclideanSpace ℂ n) : bInner B x y = ⟪y, Matrix.toEuclideanLin B x⟫_ℂ := by
  rw [bInner_def, cInner_eq_inner]

/-- Additivity of `bInner` in the first argument. -/
theorem bInner_add_left {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ)
    (x₁ x₂ y : EuclideanSpace ℂ n) : bInner B (x₁ + x₂) y = bInner B x₁ y + bInner B x₂ y := by
  simp [bInner_eq_inner, inner_add_right]

/-- Homogeneity of `bInner` in the first argument. -/
theorem bInner_smul_left {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) (c : ℂ)
    (x y : EuclideanSpace ℂ n) : bInner B (c • x) y = c * bInner B x y := by
  simp [bInner_eq_inner, inner_smul_right]

/-- Additivity of `bInner` in the second argument. -/
theorem bInner_add_right {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ)
    (x y₁ y₂ : EuclideanSpace ℂ n) : bInner B x (y₁ + y₂) = bInner B x y₁ + bInner B x y₂ := by
  simp [bInner_eq_inner, inner_add_left]

/-- Conjugate-linearity of `bInner` in the second argument. -/
theorem bInner_smul_right {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ) (c : ℂ)
    (x y : EuclideanSpace ℂ n) : bInner B x (c • y) = starRingEnd ℂ c * bInner B x y := by
  simp [bInner_eq_inner, inner_smul_left]

/-- `bInner` vanishes when its first argument is zero. -/
@[simp] theorem bInner_zero_left {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (y : EuclideanSpace ℂ n) : bInner B 0 y = 0 := by simp [bInner_eq_inner]

/-- `bInner` vanishes when its second argument is zero. -/
@[simp] theorem bInner_zero_right {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (x : EuclideanSpace ℂ n) : bInner B x 0 = 0 := by simp [bInner_eq_inner]

/-- Finite-sum linearity of `bInner` in the first argument. -/
theorem bInner_sum_left {n ι : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ)
    (s : Finset ι) (f : ι → EuclideanSpace ℂ n) (y : EuclideanSpace ℂ n) :
    bInner B (∑ i ∈ s, f i) y = ∑ i ∈ s, bInner B (f i) y := by simp [bInner_eq_inner, inner_sum]

/-- Finite-sum linearity of `bInner` in the second argument. -/
theorem bInner_sum_right {n ι : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ)
    (s : Finset ι) (x : EuclideanSpace ℂ n) (g : ι → EuclideanSpace ℂ n) :
    bInner B x (∑ i ∈ s, g i) = ∑ i ∈ s, bInner B x (g i) := by simp [bInner_eq_inner, sum_inner]

/-- Dot-product formula `bInner B x y = star y.ofLp ⬝ᵥ (B *ᵥ x.ofLp)`. -/
theorem bInner_eq_dotProduct {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ)
    (x y : EuclideanSpace ℂ n) : bInner B x y = star y.ofLp ⬝ᵥ (B *ᵥ x.ofLp) := by
  rw [bInner_def, cInner_def]; simp only [dotProduct, Pi.star_apply, starRingEnd_apply,
    toEuclideanLin_apply, Matrix.mulVec]; exact Finset.sum_congr rfl fun _ _ ↦ by ring

/-- Left-multiplication rewrite `bInner B (A x) y = cInner ((B * A) x) y`. -/
theorem bInner_toEuclideanLin_left {n : Type*} [Fintype n] [DecidableEq n] (B A : Matrix n n ℂ)
    (x y : EuclideanSpace ℂ n) :
    bInner B (Matrix.toEuclideanLin A x) y = cInner (Matrix.toEuclideanLin (B * A) x) y := by
  rw [bInner_def, toEuclideanLin_mul, LinearMap.comp_apply]

/-- When `B` is invertible, `bInner B ((B⁻¹ * L) x) y = cInner (L x) y`. -/
theorem bInner_inv_mul_left {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℂ}
    (hB : IsUnit B) (L : Matrix n n ℂ) (x y : EuclideanSpace ℂ n) :
    bInner B (Matrix.toEuclideanLin (B⁻¹ * L) x) y = cInner (Matrix.toEuclideanLin L x) y := by
  rw [bInner_toEuclideanLin_left, ← Matrix.mul_assoc, mul_inv_eq_one_of_isUnit hB, Matrix.one_mul]

/-- Conjugate symmetry of `bInner` when `B` is Hermitian. -/
theorem bInner_conj_symm_of_isHermitian {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (x y : EuclideanSpace ℂ n) :
    starRingEnd ℂ (bInner B x y) = bInner B y x := by
  rw [bInner_eq_inner, bInner_eq_inner, inner_conj_symm, ← LinearMap.adjoint_inner_right,
    ← Matrix.toEuclideanLin_conjTranspose_eq_adjoint, hB.eq]

/-- Nonnegativity of `re (bInner B x x)` when `B` is positive semidefinite. -/
theorem re_bInner_self_nonneg_of_posSemidef {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.PosSemidef) (x : EuclideanSpace ℂ n) : 0 ≤ (bInner B x x).re := by
  rw [bInner_eq_dotProduct]; exact hB.re_dotProduct_nonneg x.ofLp

/-- Strict positivity of `re (bInner B x x)` on nonzero vectors when `B` is positive definite. -/
theorem re_bInner_self_pos_of_posDef {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℂ}
    (hB : B.PosDef) {x : EuclideanSpace ℂ n} (hx : x ≠ 0) : 0 < (bInner B x x).re := by
  rw [bInner_eq_dotProduct]; exact hB.re_dotProduct_pos fun h0 ↦ hx (WithLp.ofLp_injective 2 h0)

/-- Definiteness of `bInner B x x` when `B` is positive definite. -/
theorem bInner_self_eq_zero_iff_of_posDef {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℂ}
    (hB : B.PosDef) (x : EuclideanSpace ℂ n) : bInner B x x = 0 ↔ x = 0 := by
  refine ⟨fun hx ↦ ?_, fun h ↦ h ▸ bInner_zero_left B 0⟩
  by_contra hx0; have hpos := re_bInner_self_pos_of_posDef hB hx0
  rw [hx, Complex.zero_re] at hpos; exact lt_irrefl 0 hpos

/-- Entry formula `(Xᴴ * B * X) j k = bInner B (colVec X k) (colVec X j)`. -/
theorem conjTranspose_mul_mul_apply_eq_bInner {n m : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (X : Matrix n m ℂ) (j k : m) :
    (Xᴴ * B * X) j k = bInner B (colVec X k) (colVec X j) := by
  rw [bInner_eq_dotProduct]; simp only [Matrix.mul_apply, Matrix.conjTranspose_apply,
    Matrix.mulVec, dotProduct, colVec_apply, Pi.star_apply]
  simp_rw [Finset.sum_mul, Finset.mul_sum]; rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring

/-- `B`-orthonormality of a family `e : k → EuclideanSpace ℂ n`. -/
def IsBOrthonormal {n k : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ)
    (e : k → EuclideanSpace ℂ n) : Prop :=
  (∀ s : k, bInner B (e s) (e s) = 1) ∧ Pairwise fun s t ↦ bInner B (e s) (e t) = 0

/-- Definitional unfolding of `IsBOrthonormal`. -/
theorem isBOrthonormal_def {n k : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ)
    (e : k → EuclideanSpace ℂ n) : IsBOrthonormal B e ↔
      (∀ s : k, bInner B (e s) (e s) = 1) ∧ Pairwise fun s t ↦ bInner B (e s) (e t) = 0 := Iff.rfl

/-- Characterization of `IsBOrthonormal`. -/
@[simp] theorem isBOrthonormal_iff {n k : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ)
    (e : k → EuclideanSpace ℂ n) : IsBOrthonormal B e ↔
      (∀ s : k, bInner B (e s) (e s) = 1) ∧ Pairwise fun s t ↦ bInner B (e s) (e t) = 0 := Iff.rfl

/-- Kronecker-delta characterization of `IsBOrthonormal`. -/
theorem isBOrthonormal_iff_ite {n k : Type*} [Fintype n] [DecidableEq n] [DecidableEq k]
    (B : Matrix n n ℂ) (e : k → EuclideanSpace ℂ n) :
    IsBOrthonormal B e ↔ ∀ s t : k, bInner B (e s) (e t) = if s = t then 1 else 0 := by
  refine ⟨fun ⟨h1, h0⟩ s t ↦ ?_, fun h ↦ ⟨fun s ↦ by simpa using h s s, fun s t hne ↦ by
    simpa [hne] using h s t⟩⟩
  split_ifs with hst <;> [exact hst ▸ h1 s; exact h0 hst]

/-- Matrix equivalence `Xᴴ * B * X = 1 ↔ IsBOrthonormal B (colVec X)`. -/
theorem conjTranspose_mul_mul_eq_one_iff_isBOrthonormal {n m : Type*} [Fintype n] [DecidableEq n]
    [DecidableEq m] (B : Matrix n n ℂ) (X : Matrix n m ℂ) :
    Xᴴ * B * X = 1 ↔ IsBOrthonormal B (colVec X) := by
  rw [isBOrthonormal_iff_ite]; refine ⟨fun h s t ↦ ?_, fun h ↦ ?_⟩
  · have hts := congrFun (congrFun h t) s
    rw [conjTranspose_mul_mul_apply_eq_bInner, Matrix.one_apply] at hts; simpa [eq_comm] using hts
  · ext t s; rw [conjTranspose_mul_mul_apply_eq_bInner, Matrix.one_apply, h s t]; simp [eq_comm]

/-- Reindexing by an injective map preserves `IsBOrthonormal`. -/
theorem IsBOrthonormal.comp {n k k' : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℂ}
    {e : k → EuclideanSpace ℂ n} (he : IsBOrthonormal B e) (f : k' → k)
    (hf : Function.Injective f) : IsBOrthonormal B (e ∘ f) :=
  ⟨fun s ↦ he.1 (f s), fun _ _ hst ↦ he.2 (hf.ne hst)⟩

/-- Any `B`-orthonormal family is linearly independent. -/
theorem IsBOrthonormal.linearIndependent {n k : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} {e : k → EuclideanSpace ℂ n} (he : IsBOrthonormal B e) :
    LinearIndependent ℂ e := by
  classical
  rw [linearIndependent_iff]; intro l hl; ext t
  have h0 : bInner B (l.sum fun s c ↦ c • e s) (e t) = 0 := by
    rw [← Finsupp.linearCombination_apply, hl, bInner_zero_left]
  rw [Finsupp.sum, bInner_sum_left] at h0; simp_rw [bInner_smul_left] at h0
  by_cases ht : t ∈ l.support
  · rw [Finset.sum_eq_single t (fun s _ hst ↦ by rw [he.2 hst, mul_zero])
      (fun hnt ↦ absurd ht hnt), he.1 t, mul_one] at h0; exact h0
  · exact Finsupp.notMem_support_iff.mp ht

/-- A `B`-orthonormal family indexed by `n` spans `EuclideanSpace ℂ n`. -/
theorem IsBOrthonormal.span_eq_top {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℂ}
    {e : n → EuclideanSpace ℂ n} (he : IsBOrthonormal B e) :
    Submodule.span ℂ (Set.range e) = ⊤ :=
  he.linearIndependent.span_eq_top_of_card_eq_finrank' finrank_euclideanSpace.symm

/-- A complete `B`-orthonormal system of generalized eigenvectors for `L e = λ B e`. -/
def IsCompleteBOrthonormalEigenbasis {n : Type*} [Fintype n] [DecidableEq n]
    (L B : Matrix n n ℂ) (e : n → EuclideanSpace ℂ n) (lam : n → ℂ) : Prop :=
  IsBOrthonormal B e ∧ LinearIndependent ℂ e ∧ Submodule.span ℂ (Set.range e) = ⊤ ∧
    ∀ s : n, Matrix.toEuclideanLin L (e s) = lam s • Matrix.toEuclideanLin B (e s)

/-- Definitional unfolding of `IsCompleteBOrthonormalEigenbasis`. -/
theorem isCompleteBOrthonormalEigenbasis_def {n : Type*} [Fintype n] [DecidableEq n]
    (L B : Matrix n n ℂ) (e : n → EuclideanSpace ℂ n) (lam : n → ℂ) :
    IsCompleteBOrthonormalEigenbasis L B e lam ↔ IsBOrthonormal B e ∧ LinearIndependent ℂ e ∧
      Submodule.span ℂ (Set.range e) = ⊤ ∧
        ∀ s : n, Matrix.toEuclideanLin L (e s) = lam s • Matrix.toEuclideanLin B (e s) := Iff.rfl

/-- Constructor for `IsCompleteBOrthonormalEigenbasis` from `IsBOrthonormal`. -/
theorem IsCompleteBOrthonormalEigenbasis.mk_of_isBOrthonormal {n : Type*} [Fintype n]
    [DecidableEq n] {L B : Matrix n n ℂ} {e : n → EuclideanSpace ℂ n} {lam : n → ℂ}
    (hOrth : IsBOrthonormal B e)
    (hEig : ∀ s : n, Matrix.toEuclideanLin L (e s) = lam s • Matrix.toEuclideanLin B (e s)) :
    IsCompleteBOrthonormalEigenbasis L B e lam :=
  ⟨hOrth, hOrth.linearIndependent, hOrth.span_eq_top, hEig⟩

/-- Existence of a complete `B`-orthonormal system of generalized eigenvectors for `L e = λ B e`. -/
def HasCompleteBOrthonormalEigenbasis {n : Type*} [Fintype n] [DecidableEq n]
    (L B : Matrix n n ℂ) : Prop :=
  ∃ (e : n → EuclideanSpace ℂ n) (lam : n → ℂ), IsCompleteBOrthonormalEigenbasis L B e lam

/-- Definitional unfolding of `HasCompleteBOrthonormalEigenbasis`. -/
theorem hasCompleteBOrthonormalEigenbasis_def {n : Type*} [Fintype n] [DecidableEq n]
    (L B : Matrix n n ℂ) : HasCompleteBOrthonormalEigenbasis L B ↔
      ∃ (e : n → EuclideanSpace ℂ n) (lam : n → ℂ), IsCompleteBOrthonormalEigenbasis L B e lam :=
  Iff.rfl

/-- Normality of `A` with respect to `bInner B`. -/
def IsBNormal {n : Type*} [Fintype n] [DecidableEq n] (B A : Matrix n n ℂ) : Prop :=
  ∃ A_adj : Matrix n n ℂ, (∀ x y : EuclideanSpace ℂ n,
      bInner B (Matrix.toEuclideanLin A x) y = bInner B x (Matrix.toEuclideanLin A_adj y)) ∧
    A * A_adj = A_adj * A

/-- Definitional unfolding of `IsBNormal`. -/
theorem isBNormal_def {n : Type*} [Fintype n] [DecidableEq n] (B A : Matrix n n ℂ) :
    IsBNormal B A ↔ ∃ A_adj : Matrix n n ℂ, (∀ x y : EuclideanSpace ℂ n,
      bInner B (Matrix.toEuclideanLin A x) y = bInner B x (Matrix.toEuclideanLin A_adj y)) ∧
    A * A_adj = A_adj * A := Iff.rfl

private theorem cInner_toEuclideanLin_left {n : Type*} [Fintype n] [DecidableEq n]
    (M : Matrix n n ℂ) (x y : EuclideanSpace ℂ n) :
    cInner (Matrix.toEuclideanLin M x) y = cInner x (Matrix.toEuclideanLin Mᴴ y) := by
  rw [cInner_eq_inner, cInner_eq_inner, Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
    LinearMap.adjoint_inner_left]

private theorem toEuclideanLin_eq_of_forall_cInner {n : Type*} [Fintype n] [DecidableEq n]
    {M₁ M₂ : Matrix n n ℂ} (h : ∀ x y : EuclideanSpace ℂ n,
      cInner x (Matrix.toEuclideanLin M₁ y) = cInner x (Matrix.toEuclideanLin M₂ y)) : M₁ = M₂ := by
  apply Matrix.toEuclideanLin.injective; ext1 y
  exact ext_inner_right ℂ fun x ↦ by simpa only [cInner_eq_inner] using h x y

/-- Characterization of `B`-normality when `B` is Hermitian and invertible. -/
theorem isBNormal_iff_conj_comm {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℂ}
    (hBh : B.IsHermitian) (hBu : IsUnit B) (A : Matrix n n ℂ) :
    IsBNormal B A ↔ A * (B⁻¹ * Aᴴ * B) = (B⁻¹ * Aᴴ * B) * A := by
  have hBinv := mul_inv_eq_one_of_isUnit hBu; have hBinv' := inv_mul_eq_one_of_isUnit hBu
  have hadj : ∀ A_adj : Matrix n n ℂ, (∀ x y : EuclideanSpace ℂ n,
      bInner B (Matrix.toEuclideanLin A x) y = bInner B x (Matrix.toEuclideanLin A_adj y)) ↔
      A_adj = B⁻¹ * Aᴴ * B := fun A_adj ↦ by
    have hEq : (∀ x y : EuclideanSpace ℂ n, bInner B (Matrix.toEuclideanLin A x) y =
        bInner B x (Matrix.toEuclideanLin A_adj y)) ↔ Aᴴ * B = B * A_adj := by
      refine ⟨fun hx ↦ toEuclideanLin_eq_of_forall_cInner fun x y ↦ ?_, fun hM x y ↦ ?_⟩
      · have hxy := hx x y
        rw [bInner_toEuclideanLin_left, cInner_toEuclideanLin_left, Matrix.conjTranspose_mul,
          hBh.eq, bInner_def, cInner_toEuclideanLin_left, hBh.eq] at hxy
        simpa only [toEuclideanLin_mul, LinearMap.comp_apply] using hxy
      · rw [bInner_toEuclideanLin_left, cInner_toEuclideanLin_left, Matrix.conjTranspose_mul,
          hBh.eq, hM, toEuclideanLin_mul, LinearMap.comp_apply, bInner_def,
          cInner_toEuclideanLin_left, hBh.eq]
    rw [hEq]; refine ⟨fun hM ↦ ?_, fun hM ↦ by
      rw [hM, ← Matrix.mul_assoc, ← Matrix.mul_assoc, hBinv, Matrix.one_mul]⟩
    calc A_adj = (B⁻¹ * B) * A_adj := by rw [hBinv', Matrix.one_mul]
      _ = B⁻¹ * (Aᴴ * B) := by rw [Matrix.mul_assoc, hM]
      _ = B⁻¹ * Aᴴ * B := (Matrix.mul_assoc _ _ _).symm
  exact ⟨fun ⟨A_adj, hA, hcomm⟩ ↦ (hadj A_adj).mp hA ▸ hcomm,
    fun hcomm ↦ ⟨B⁻¹ * Aᴴ * B, (hadj _).mpr rfl, hcomm⟩⟩

/-- Equivalent matrix form of `B`-normality for `B⁻¹ * L`: `L * B⁻¹ * Lᴴ = Lᴴ * B⁻¹ * L`. -/
theorem isBNormal_inv_mul_iff {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℂ}
    (hBh : B.IsHermitian) (hBu : IsUnit B) (L : Matrix n n ℂ) :
    IsBNormal B (B⁻¹ * L) ↔ L * B⁻¹ * Lᴴ = Lᴴ * B⁻¹ * L := by
  rw [isBNormal_iff_conj_comm hBh hBu]
  have hBinv := mul_inv_eq_one_of_isUnit hBu; have hBinv' := inv_mul_eq_one_of_isUnit hBu
  have hAdj : B⁻¹ * (B⁻¹ * L)ᴴ * B = B⁻¹ * Lᴴ := by
    rw [Matrix.conjTranspose_mul, Matrix.conjTranspose_nonsing_inv, hBh.eq]
    simp only [Matrix.mul_assoc, hBinv', Matrix.mul_one]
  rw [hAdj]; refine ⟨fun hcomm ↦ ?_, fun hcomm ↦ ?_⟩
  · have hmul := congrArg (B * ·) hcomm
    simp only [← Matrix.mul_assoc, hBinv, Matrix.one_mul] at hmul; exact hmul
  · calc (B⁻¹ * L) * (B⁻¹ * Lᴴ) = B⁻¹ * (L * B⁻¹ * Lᴴ) := by simp only [Matrix.mul_assoc]
      _ = B⁻¹ * (Lᴴ * B⁻¹ * L) := by rw [hcomm]
      _ = (B⁻¹ * Lᴴ) * (B⁻¹ * L) := by simp only [Matrix.mul_assoc]

/-! ### Private B-Inner-Product Space Wrapper -/

private structure BSpace {n : Type*} [Fintype n] [DecidableEq n]
    (B : Matrix n n ℂ) (hB : B.PosDef) where vec : EuclideanSpace ℂ n

@[ext] private theorem BSpace.ext {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} {hB : B.PosDef} {x y : BSpace B hB} (h : x.vec = y.vec) : x = y := by
  cases x; cases y; congr

private instance {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℂ} {hB : B.PosDef} :
    AddCommGroup (BSpace B hB) :=
  let _ : Zero (BSpace B hB) := ⟨⟨0⟩⟩; let _ : Add (BSpace B hB) := ⟨fun x y ↦ ⟨x.vec + y.vec⟩⟩
  let _ : Neg (BSpace B hB) := ⟨fun x ↦ ⟨-x.vec⟩⟩
  let _ : Sub (BSpace B hB) := ⟨fun x y ↦ ⟨x.vec - y.vec⟩⟩
  let _ : SMul ℕ (BSpace B hB) := ⟨fun k x ↦ ⟨k • x.vec⟩⟩
  let _ : SMul ℤ (BSpace B hB) := ⟨fun k x ↦ ⟨k • x.vec⟩⟩
  Function.Injective.addCommGroup BSpace.vec (fun _ _ h ↦ BSpace.ext h)
    rfl (fun _ _ ↦ rfl) (fun _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ rfl)

private instance {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℂ} {hB : B.PosDef} :
    Module ℂ (BSpace B hB) :=
  let _ : SMul ℂ (BSpace B hB) := ⟨fun c x ↦ ⟨c • x.vec⟩⟩
  Function.Injective.module ℂ { toFun := BSpace.vec, map_zero' := rfl, map_add' := fun _ _ ↦ rfl }
    (fun _ _ h ↦ BSpace.ext h) (fun _ _ ↦ rfl)

private def bSpaceEquiv {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ)
    (hB : B.PosDef) : BSpace B hB ≃ₗ[ℂ] EuclideanSpace ℂ n where
  toFun := BSpace.vec; invFun := BSpace.mk
  left_inv _ := rfl; right_inv _ := rfl; map_add' _ _ := rfl; map_smul' _ _ := rfl

private instance {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℂ} {hB : B.PosDef} :
    FiniteDimensional ℂ (BSpace B hB) := (bSpaceEquiv B hB).symm.finiteDimensional

private theorem finrank_bSpace {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ)
    (hB : B.PosDef) : Module.finrank ℂ (BSpace B hB) = Fintype.card n := by
  rw [(bSpaceEquiv B hB).finrank_eq, finrank_euclideanSpace]

@[instance_reducible]
private noncomputable def bCore {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ)
    (hB : B.PosDef) : InnerProductSpace.Core ℂ (BSpace B hB) where
  inner x y := bInner B y.vec x.vec
  conj_inner_symm x y := bInner_conj_symm_of_isHermitian hB.isHermitian x.vec y.vec
  re_inner_nonneg x := re_bInner_self_nonneg_of_posSemidef hB.posSemidef x.vec
  add_left x y z := bInner_add_right B z.vec x.vec y.vec
  smul_left x y c := bInner_smul_right B c y.vec x.vec
  definite x hx := BSpace.ext ((bInner_self_eq_zero_iff_of_posDef hB x.vec).mp hx)

private noncomputable local instance instNormedAddCommGroupBSpace
    {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℂ} {hB : B.PosDef} :
    NormedAddCommGroup (BSpace B hB) := (bCore B hB).toNormedAddCommGroup

private noncomputable local instance instInnerProductSpaceBSpace
    {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℂ} {hB : B.PosDef} :
    InnerProductSpace ℂ (BSpace B hB) :=
  let _ : InnerProductSpace.Core ℂ (BSpace B hB) := bCore B hB
  { __ := bCore B hB
    norm_smul_le := fun c x ↦ by
      have hsq : (bInner B (c • x.vec) (c • x.vec)).re =
          ‖c‖ ^ 2 * (bInner B x.vec x.vec).re := by
        rw [bInner_smul_left, bInner_smul_right, mul_left_comm, ← mul_assoc,
          mul_comm (starRingEnd ℂ c) c, Complex.mul_conj, Complex.normSq_eq_norm_sq,
          Complex.re_ofReal_mul]
      change √((bInner B (c • x.vec) (c • x.vec)).re) ≤ ‖c‖ * √((bInner B x.vec x.vec).re)
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (norm_nonneg c)]
    norm_sq_eq_re_inner := fun x ↦ by
      change (√((bInner B x.vec x.vec).re)) ^ 2 = (bInner B x.vec x.vec).re
      exact Real.sq_sqrt (re_bInner_self_nonneg_of_posSemidef hB.posSemidef x.vec) }

private theorem inner_bSpace_eq {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℂ}
    {hB : B.PosDef} (x y : BSpace B hB) : ⟪x, y⟫_ℂ = bInner B y.vec x.vec := rfl

private noncomputable def bLin {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ)
    (hB : B.PosDef) (A : Matrix n n ℂ) : BSpace B hB →ₗ[ℂ] BSpace B hB :=
  (bSpaceEquiv B hB).symm.toLinearMap ∘ₗ Matrix.toEuclideanLin A ∘ₗ (bSpaceEquiv B hB).toLinearMap

private theorem bLin_mul {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ)
    (hB : B.PosDef) (A₁ A₂ : Matrix n n ℂ) :
    bLin B hB (A₁ * A₂) = bLin B hB A₁ ∘ₗ bLin B hB A₂ := by
  ext1 x; apply BSpace.ext; change Matrix.toEuclideanLin (A₁ * A₂) x.vec =
    Matrix.toEuclideanLin A₁ (Matrix.toEuclideanLin A₂ x.vec)
  rw [toEuclideanLin_mul, LinearMap.comp_apply]

private theorem bLin_injective {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ)
    (hB : B.PosDef) : Function.Injective (bLin B hB) := fun _ _ h ↦ by
  apply Matrix.toEuclideanLin.injective; ext1 x
  exact congrArg BSpace.vec (LinearMap.congr_fun h ⟨x⟩)

private theorem adjoint_bLin_eq_of_bInner {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℂ}
    {hB : B.PosDef} {A A_adj : Matrix n n ℂ} (h : ∀ x y : EuclideanSpace ℂ n,
      bInner B (Matrix.toEuclideanLin A x) y = bInner B x (Matrix.toEuclideanLin A_adj y)) :
    LinearMap.adjoint (bLin B hB A) = bLin B hB A_adj :=
  ((LinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ (h y.vec x.vec).symm).symm

private theorem isStarNormal_bLin_of_isBNormal {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} {hB : B.PosDef} {A : Matrix n n ℂ} (hN : IsBNormal B A) :
    IsStarNormal (bLin B hB A) := by
  rcases hN with ⟨A_adj, hadj, hcomm⟩; refine ⟨?_⟩
  rw [LinearMap.star_eq_adjoint, adjoint_bLin_eq_of_bInner hadj, commute_iff_eq,
    Module.End.mul_eq_comp, Module.End.mul_eq_comp, ← bLin_mul, ← bLin_mul, hcomm]

private theorem isStarNormal_of_orthonormalBasis_eigenvectors {E ι : Type*} [Fintype ι]
    [NormedAddCommGroup E] [InnerProductSpace ℂ E] [FiniteDimensional ℂ E]
    (b : OrthonormalBasis ι ℂ E) (T : E →ₗ[ℂ] E) (lam : ι → ℂ)
    (hb : ∀ s : ι, T (b s) = lam s • b s) : IsStarNormal T := by
  classical
  have hadj : ∀ s : ι, LinearMap.adjoint T (b s) = star (lam s) • b s := fun s ↦ by
    refine ext_inner_left ℂ fun y ↦ ?_
    rw [← b.sum_repr' y]
    simp_rw [sum_inner, inner_smul_left, LinearMap.adjoint_inner_right]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [hb t, inner_smul_right, inner_smul_left, orthonormal_iff_ite.mp b.orthonormal t s]
    split_ifs with hts
    · subst hts; simp [mul_comm]
    · simp
  refine ⟨?_⟩; rw [LinearMap.star_eq_adjoint, commute_iff_eq]; apply b.toBasis.ext; intro s
  change LinearMap.adjoint T (T (b s)) = T (LinearMap.adjoint T (b s))
  rw [hb s, map_smul, hadj s, map_smul, hb s, smul_smul, smul_smul, mul_comm]

private theorem adjoint_apply_eq_zero_of_isStarNormal {E : Type*} [NormedAddCommGroup E]
    [InnerProductSpace ℂ E] [FiniteDimensional ℂ E] {T : E →ₗ[ℂ] E} (hT : IsStarNormal T)
    {x : E} (hx : T x = 0) : LinearMap.adjoint T x = 0 := by
  have hc := hT.star_comm_self.eq
  rw [LinearMap.star_eq_adjoint, Module.End.mul_eq_comp, Module.End.mul_eq_comp] at hc
  have h0 : ⟪LinearMap.adjoint T x, LinearMap.adjoint T x⟫_ℂ = 0 := calc
    ⟪LinearMap.adjoint T x, LinearMap.adjoint T x⟫_ℂ
      = ⟪T (LinearMap.adjoint T x), x⟫_ℂ := LinearMap.adjoint_inner_right T _ x
    _ = ⟪LinearMap.adjoint T (T x), x⟫_ℂ := by
        rw [← LinearMap.comp_apply, hc.symm, LinearMap.comp_apply]
    _ = 0 := by rw [hx, map_zero, inner_zero_left]
  exact inner_self_eq_zero.mp h0

/-! ### Subsection 3.1.1: Theorem 2, B-Orthogonal Complements, and Remark 1 -/

private theorem toEuclideanLin_inv_mul_apply_eq {n : Type*} [Fintype n] [DecidableEq n]
    {L B : Matrix n n ℂ} (hB : IsUnit B) {v : EuclideanSpace ℂ n} {μ : ℂ}
    (hv : Matrix.toEuclideanLin L v = μ • Matrix.toEuclideanLin B v) :
    Matrix.toEuclideanLin (B⁻¹ * L) v = μ • v := by
  rw [toEuclideanLin_mul, LinearMap.comp_apply, hv, map_smul, ← LinearMap.comp_apply,
    ← toEuclideanLin_mul, inv_mul_eq_one_of_isUnit hB, toEuclideanLin_one_eq]; rfl

private theorem basis_sum_repr {V ι : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V] {e : ι → V}
    (hLin : LinearIndependent ℂ e) (hSpan : Submodule.span ℂ (Set.range e) = ⊤) (z : V) :
    let b := Module.Basis.mk hLin hSpan.ge; z = ∑ s : ι, b.repr z s • e s := by
  intro b; conv_lhs => rw [← b.linearCombination_repr z, Finsupp.linearCombination_apply]
  rw [Finsupp.sum_fintype (b.repr z) (fun i a ↦ a • b i) (fun i ↦ zero_smul ℂ (b i))]
  exact Finset.sum_congr rfl fun s _ ↦ by simp [b]

private theorem basis_repr_sum_smul {V ι : Type*} [Fintype ι] [AddCommGroup V] [Module ℂ V]
    {e : ι → V} (hLin : LinearIndependent ℂ e) (hSpan : Submodule.span ℂ (Set.range e) = ⊤)
    (f : ι → ℂ) (s : ι) :
    (Module.Basis.mk hLin hSpan.ge).repr (∑ t : ι, f t • e t) s = f s := by
  classical
  let b := Module.Basis.mk hLin hSpan.ge
  have hbe : ∀ t : ι, b.repr (e t) = Finsupp.single t 1 := fun t ↦ by
    have : e t = b t := by simp [b]
    rw [this, b.repr_self]
  change b.repr (∑ t : ι, f t • e t) s = f s
  simp [map_sum, map_smul, hbe, Finsupp.single_apply]

private theorem bInner_eq_sum_repr {n ι : Type*} [Fintype n] [DecidableEq n] [Fintype ι]
    {B : Matrix n n ℂ} {e : ι → EuclideanSpace ℂ n} (he : IsBOrthonormal B e)
    (hLin : LinearIndependent ℂ e) (hSpan : Submodule.span ℂ (Set.range e) = ⊤)
    (x y : EuclideanSpace ℂ n) :
    bInner B x y = ∑ s : ι,
      (Module.Basis.mk hLin hSpan.ge).repr x s *
        starRingEnd ℂ ((Module.Basis.mk hLin hSpan.ge).repr y s) := by
  classical
  conv_lhs => rw [basis_sum_repr hLin hSpan x, basis_sum_repr hLin hSpan y, bInner_sum_left]
  refine Finset.sum_congr rfl fun s _ ↦ ?_
  rw [bInner_smul_left, bInner_sum_right]; simp_rw [bInner_smul_right]
  rw [Finset.sum_eq_single s (fun t _ hts ↦ by rw [he.2 hts.symm, mul_zero])
    (fun hs ↦ absurd (Finset.mem_univ s) hs), he.1 s, mul_one]

/-- Any `n × n` complex matrix possessing a complete `B`-orthonormal family `e : n → ℂ^n` is
Hermitian positive definite (`B.PosDef`). -/
theorem posDef_of_isBOrthonormal_basis {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} {e : n → EuclideanSpace ℂ n} (he : IsBOrthonormal B e) : B.PosDef := by
  let b := Module.Basis.mk he.linearIndependent he.span_eq_top.ge
  have hb_repr := bInner_eq_sum_repr he he.linearIndependent he.span_eq_top
  have hHerm : B.IsHermitian := by
    ext i j
    have hbij : ∀ u v : EuclideanSpace ℂ n, starRingEnd ℂ (bInner B v u) = bInner B u v := by
      intro u v; rw [hb_repr v u, hb_repr u v, map_sum]
      exact Finset.sum_congr rfl fun s _ ↦ by simp [mul_comm]
    have hsing : ∀ p q : n,
        bInner B (EuclideanSpace.single q (1 : ℂ)) (EuclideanSpace.single p (1 : ℂ)) = B p q := by
      intro p q; rw [bInner_def, cInner_def]
      exact (Finset.sum_eq_single p (fun k _ hk ↦ by simp [PiLp.single_apply, hk])
        (fun hp ↦ absurd (Finset.mem_univ p) hp)).trans (by simp [toEuclideanLin_apply])
    have hij := hbij (EuclideanSpace.single j 1) (EuclideanSpace.single i 1)
    rw [hsing j i, hsing i j] at hij; simpa [Matrix.conjTranspose_apply] using hij
  refine Matrix.PosDef.of_dotProduct_mulVec_pos hHerm fun x hx ↦ ?_
  let xE : EuclideanSpace ℂ n := WithLp.toLp 2 x
  have hxE : xE ≠ 0 := fun h0 ↦ hx (congrArg WithLp.ofLp h0)
  rw [(bInner_eq_dotProduct B xE xE).symm, hb_repr xE xE,
    show (∑ s : n, b.repr xE s * starRingEnd ℂ (b.repr xE s)) =
      ((∑ s : n, ‖b.repr xE s‖ ^ 2 : ℝ) : ℂ) by
      simp_rw [Complex.mul_conj, Complex.normSq_eq_norm_sq]; push_cast; rfl,
    Complex.zero_lt_real]
  have hne : ∃ s : n, b.repr xE s ≠ 0 := by
    by_contra hall; push Not at hall; apply hxE
    have hrepr := basis_sum_repr he.linearIndependent he.span_eq_top xE
    change xE = ∑ s : n, b.repr xE s • e s at hrepr
    rw [hrepr]; exact Finset.sum_eq_zero fun s _ ↦ by simp [hall s]
  rcases hne with ⟨s₀, hs₀⟩
  exact Finset.sum_pos' (fun _ _ ↦ sq_nonneg _)
    ⟨s₀, Finset.mem_univ s₀, sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hs₀)⟩

/-- Criterion for `L e = λ B e` (`B` invertible) to possess a complete `B`-orthonormal
eigenbasis: `B.PosDef` and `IsBNormal B (B⁻¹ * L)`. -/
theorem hasCompleteBOrthonormalEigenbasis_iff {n : Type*} [Fintype n] [DecidableEq n]
    (L : Matrix n n ℂ) {B : Matrix n n ℂ} (hB : IsUnit B) :
    HasCompleteBOrthonormalEigenbasis L B ↔ B.PosDef ∧ IsBNormal B (B⁻¹ * L) := by
  have hBinv' := mul_inv_eq_one_of_isUnit hB
  constructor
  · rintro ⟨e, lam, hOrth, _, _, hEig⟩
    have hBpos : B.PosDef := posDef_of_isBOrthonormal_basis hOrth
    refine ⟨hBpos, ?_⟩
    let v : n → BSpace B hBpos := fun s ↦ ⟨e s⟩
    have hv : Orthonormal ℂ v := orthonormal_iff_ite.mpr fun s t ↦ by
      rw [inner_bSpace_eq]; by_cases hst : s = t
      · subst hst; simp [v, hOrth.1 s]
      · simp [v, hst, hOrth.2 (Ne.symm hst)]
    let be := OrthonormalBasis.mk hv
      ((hv.linearIndependent.span_eq_top_of_card_eq_finrank' (by rw [finrank_bSpace B hBpos])).ge)
    let T := bLin B hBpos (B⁻¹ * L)
    have hT : ∀ s : n, T (be s) = lam s • be s := fun s ↦ by
      have hbe : be s = ⟨e s⟩ := by simp [be, v]
      rw [hbe]; exact BSpace.ext (toEuclideanLin_inv_mul_apply_eq hB (hEig s))
    have hTnorm := isStarNormal_of_orthonormalBasis_eigenvectors be T lam hT
    rw [isBNormal_inv_mul_iff hBpos.isHermitian hB]
    have hadj_mat : LinearMap.adjoint T = bLin B hBpos (B⁻¹ * Lᴴ) := by
      refine adjoint_bLin_eq_of_bInner fun x y ↦ ?_
      rw [bInner_inv_mul_left hB, cInner_toEuclideanLin_left, bInner_def,
        cInner_toEuclideanLin_left, hBpos.isHermitian.eq, ← LinearMap.comp_apply,
        ← toEuclideanLin_mul, ← Matrix.mul_assoc, hBinv', Matrix.one_mul]
    have hcomm_op : bLin B hBpos ((B⁻¹ * L) * (B⁻¹ * Lᴴ)) =
        bLin B hBpos ((B⁻¹ * Lᴴ) * (B⁻¹ * L)) := by
      have hc := hTnorm.star_comm_self.eq
      rw [LinearMap.star_eq_adjoint, hadj_mat, Module.End.mul_eq_comp,
        Module.End.mul_eq_comp] at hc
      exact (bLin_mul B hBpos (B⁻¹ * L) (B⁻¹ * Lᴴ)).trans hc.symm |>.trans
        (bLin_mul B hBpos (B⁻¹ * Lᴴ) (B⁻¹ * L)).symm
    have hmul := congrArg (B * ·) (bLin_injective B hBpos hcomm_op)
    simp only [← Matrix.mul_assoc, hBinv', Matrix.one_mul] at hmul; exact hmul
  · rintro ⟨hBpos, hBNorm⟩
    have _ : IsStarNormal (bLin B hBpos (B⁻¹ * L)) := isStarNormal_bLin_of_isBNormal hBNorm
    obtain ⟨be, lam, hbe⟩ := LinearMap.exists_orthonormalBasis_apply_eq_smul_of_isStarNormal
      (bLin B hBpos (B⁻¹ * L)) (ι := n) (finrank_bSpace B hBpos).symm
    let e : n → EuclideanSpace ℂ n := fun s ↦ (be s).vec
    have hOrth : IsBOrthonormal B e := (isBOrthonormal_iff_ite B e).mpr fun s t ↦ by
      have hst := orthonormal_iff_ite.mp be.orthonormal t s
      rw [inner_bSpace_eq] at hst; simpa [e, eq_comm] using hst
    have hEig : ∀ s : n, Matrix.toEuclideanLin L (e s) = lam s • Matrix.toEuclideanLin B (e s) :=
      fun s ↦ by
        have hs := congrArg BSpace.vec (hbe s)
        change Matrix.toEuclideanLin (B⁻¹ * L) (e s) = lam s • e s at hs
        have hBhs := congrArg (Matrix.toEuclideanLin B) hs
        rwa [← LinearMap.comp_apply, ← toEuclideanLin_mul, ← Matrix.mul_assoc, hBinv',
          Matrix.one_mul, map_smul] at hBhs
    exact ⟨e, lam, IsCompleteBOrthonormalEigenbasis.mk_of_isBOrthonormal hOrth hEig⟩

/-- The `B`-orthogonal complement of a submodule `S` with respect to `bInner B`. -/
noncomputable def bOrthogonal {n : Type*} [Fintype n] [DecidableEq n] (B : Matrix n n ℂ)
    (S : Submodule ℂ (EuclideanSpace ℂ n)) : Submodule ℂ (EuclideanSpace ℂ n) where
  carrier := {x | ∀ y ∈ S, bInner B x y = 0}
  zero_mem' _ _ := bInner_zero_left B _
  add_mem' hx₁ hx₂ y hy := by rw [bInner_add_left, hx₁ y hy, hx₂ y hy, add_zero]
  smul_mem' c x hx y hy := by rw [bInner_smul_left, hx y hy, mul_zero]

/-- Membership characterization for `bOrthogonal`. -/
@[simp] theorem mem_bOrthogonal_iff {n : Type*} [Fintype n] [DecidableEq n] {B : Matrix n n ℂ}
    {S : Submodule ℂ (EuclideanSpace ℂ n)} {x : EuclideanSpace ℂ n} :
    x ∈ bOrthogonal B S ↔ ∀ y ∈ S, bInner B x y = 0 := Iff.rfl

/-- When `B` is positive definite, any submodule `S` and its `B`-orthogonal complement
`bOrthogonal B S` form a complementary direct sum `ℂ^n = S ⊕_B S^{\perp(B)}`. -/
theorem isCompl_bOrthogonal_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.PosDef) (S : Submodule ℂ (EuclideanSpace ℂ n)) :
    IsCompl S (bOrthogonal B S) := by
  refine IsCompl.of_eq ?_ ?_
  · rw [eq_bot_iff]; rintro x ⟨hxS, hxO⟩
    exact (bInner_self_eq_zero_iff_of_posDef hB x).mp (hxO x hxS)
  · rw [eq_top_iff]; intro x _
    let S' : Submodule ℂ (BSpace B hB) := S.comap (bSpaceEquiv B hB).toLinearMap
    have htop : (⟨x⟩ : BSpace B hB) ∈ S' ⊔ S'ᗮ := by
      rw [(Submodule.isCompl_orthogonal S').sup_eq_top]; trivial
    rcases Submodule.mem_sup.mp htop with ⟨u, hu, v, hv, huv⟩
    exact Submodule.mem_sup.mpr ⟨u.vec, hu, v.vec, fun y hy ↦
      (Submodule.mem_orthogonal S' v).mp hv ⟨y⟩ hy, congrArg BSpace.vec huv⟩

/-- Every Hermitian positive definite matrix `B` admits an invertible frame matrix `P` normalizing
`B` to the identity via `Pᴴ * B * P = 1`. -/
theorem exists_conjTranspose_mul_mul_eq_one_of_posDef {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.PosDef) :
    ∃ P : Matrix n n ℂ, IsUnit P ∧ Pᴴ * B * P = 1 := by
  have hBNorm : IsBNormal B (B⁻¹ * B) := by
    rw [isBNormal_inv_mul_iff hB.isHermitian hB.isUnit, hB.isHermitian.eq]
  obtain ⟨e, _, hOrth, _, _, _⟩ :=
    (hasCompleteBOrthonormalEigenbasis_iff B hB.isUnit).mpr ⟨hB, hBNorm⟩
  let P : Matrix n n ℂ := Matrix.of fun i j ↦ e j i
  have hP_col : colVec P = e := by ext j i; simp [P]
  have hPBP : Pᴴ * B * P = 1 := by
    rwa [conjTranspose_mul_mul_eq_one_iff_isBOrthonormal, hP_col]
  have h1 : (Pᴴ * B) * P = 1 := hPBP
  have h2 : P * (Pᴴ * B) = 1 := mul_eq_one_comm.mp h1
  exact ⟨P, ⟨⟨P, Pᴴ * B, h2, h1⟩, rfl⟩, hPBP⟩

/-! ### Subsection 3.1.1: All-Ones Vector and Orthogonal Generalized Eigenbasis -/

/-- The all-ones vector `\mathbf{1}` in `EuclideanSpace ℂ n`. -/
noncomputable def oneVec (n : Type*) : EuclideanSpace ℂ n := WithLp.toLp 2 (fun _ ↦ (1 : ℂ))

/-- Definitional unfolding of `oneVec`. -/
theorem oneVec_def (n : Type*) : oneVec n = WithLp.toLp 2 (fun _ ↦ (1 : ℂ)) := by rfl

/-- Coordinate evaluation of `oneVec`. -/
@[simp, grind =] theorem oneVec_apply (n : Type*) (s : n) : oneVec n s = 1 := by rfl

/-- A `B`-orthonormal family of `n - 1` generalized eigenvectors of `coupledLaplacian W`
`B`-orthogonal to `\mathbf{1}`. -/
def IsPerpBOrthonormalEigenbasis {n : ℕ} (W B : Matrix (Fin n) (Fin n) ℂ)
    (e : Fin (n - 1) → EuclideanSpace ℂ (Fin n)) (lam : Fin (n - 1) → ℂ) : Prop :=
  IsBOrthonormal B e ∧ (∀ s : Fin (n - 1), bInner B (e s) (oneVec (Fin n)) = 0) ∧
    ∀ s : Fin (n - 1),
      Matrix.toEuclideanLin (coupledLaplacian W) (e s) = lam s • Matrix.toEuclideanLin B (e s)

/-- Definitional unfolding of `IsPerpBOrthonormalEigenbasis`. -/
theorem isPerpBOrthonormalEigenbasis_def {n : ℕ} (W B : Matrix (Fin n) (Fin n) ℂ)
    (e : Fin (n - 1) → EuclideanSpace ℂ (Fin n)) (lam : Fin (n - 1) → ℂ) :
    IsPerpBOrthonormalEigenbasis W B e lam ↔
      IsBOrthonormal B e ∧ (∀ s : Fin (n - 1), bInner B (e s) (oneVec (Fin n)) = 0) ∧
        ∀ s : Fin (n - 1),
          Matrix.toEuclideanLin (coupledLaplacian W) (e s) =
            lam s • Matrix.toEuclideanLin B (e s) := Iff.rfl

/-- Symmetry of `B`-orthogonality to `oneVec` when `B` is Hermitian. -/
theorem bInner_oneVec_eq_zero_iff {n : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (hB : B.IsHermitian) (x : EuclideanSpace ℂ n) :
    bInner B (oneVec n) x = 0 ↔ bInner B x (oneVec n) = 0 := by
  rw [← bInner_conj_symm_of_isHermitian hB x (oneVec n), map_eq_zero]

/-- Characterization of `(Xᴴ * B) *ᵥ 1 = 0` via column `B`-orthogonality to `oneVec`. -/
theorem conjTranspose_mul_mulVec_one_eq_zero_iff {n m : Type*} [Fintype n] [DecidableEq n]
    {B : Matrix n n ℂ} (X : Matrix n m ℂ) :
    (Xᴴ * B) *ᵥ 1 = 0 ↔ ∀ j : m, bInner B (oneVec n) (colVec X j) = 0 := by
  refine ⟨fun h j ↦ ?_, fun h ↦ ?_⟩
  · have hj := congrFun h j; rw [bInner_def, cInner_def]
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
      starRingEnd_apply, toEuclideanLin_apply, oneVec_apply, Pi.one_apply, mul_one, colVec_apply,
      Pi.zero_apply, Finset.sum_mul] at hj ⊢
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring).trans hj
  · ext j; have hj := h j; rw [bInner_def, cInner_def] at hj
    simp only [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.conjTranspose_apply,
      starRingEnd_apply, toEuclideanLin_apply, oneVec_apply, Pi.one_apply, mul_one, colVec_apply,
      Pi.zero_apply, Finset.sum_mul] at hj ⊢
    rw [Finset.sum_comm]
    exact (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_congr rfl fun _ _ ↦ by ring).trans hj

/-- `oneVec` lies in the kernel of `Matrix.toEuclideanLin (coupledLaplacian W)` for symmetric `W`.
-/
theorem toEuclideanLin_coupledLaplacian_oneVec {n : Type*} [Fintype n] [DecidableEq n]
    {W : Matrix n n ℂ} (hW : W.IsSymm) :
    Matrix.toEuclideanLin (coupledLaplacian W) (oneVec n) = 0 := by
  ext i; have h1 : (oneVec n).ofLp = (1 : n → ℂ) := rfl
  rw [toEuclideanLin_apply, h1]; exact congrFun (coupledLaplacian_mulVec_one hW) i

/-- Existence of a `B`-orthonormal eigenbasis of `coupledLaplacian W` on `\mathbf{1}^{\perp_B}`. -/
theorem exists_perp_bOrthonormalEigenbasis {n : ℕ} (hn : 1 ≤ n)
    {W B : Matrix (Fin n) (Fin n) ℂ} (hW : W.IsSymm)
    (hEig : HasCompleteBOrthonormalEigenbasis (coupledLaplacian W) B) :
    ∃ (e : Fin (n - 1) → EuclideanSpace ℂ (Fin n)) (lam : Fin (n - 1) → ℂ),
      IsPerpBOrthonormalEigenbasis W B e lam := by
  rcases hEig with ⟨e₀, lam₀, hOrth₀, hLin₀, hSpan₀, heig₀⟩
  have hBpos : B.PosDef := posDef_of_isBOrthonormal_basis hOrth₀
  have hBu := hBpos.isUnit; have hBinv' := mul_inv_eq_one_of_isUnit hBu
  have hBNorm : IsBNormal B (B⁻¹ * coupledLaplacian W) :=
    ((hasCompleteBOrthonormalEigenbasis_iff (coupledLaplacian W) hBu).mp
      ⟨e₀, lam₀, hOrth₀, hLin₀, hSpan₀, heig₀⟩).2
  let T : BSpace B hBpos →ₗ[ℂ] BSpace B hBpos := bLin B hBpos (B⁻¹ * coupledLaplacian W)
  have hTnorm : IsStarNormal T := isStarNormal_bLin_of_isBNormal hBNorm
  let bOne : BSpace B hBpos := ⟨oneVec (Fin n)⟩
  have hbOne0 : bOne ≠ 0 := fun h0 ↦
    one_ne_zero (congrArg (fun z : BSpace B hBpos ↦ z.vec ⟨0, hn⟩) h0)
  have hTone : T bOne = 0 := by
    apply BSpace.ext; change Matrix.toEuclideanLin (B⁻¹ * coupledLaplacian W) (oneVec (Fin n)) = 0
    rw [toEuclideanLin_mul, LinearMap.comp_apply, toEuclideanLin_coupledLaplacian_oneVec hW,
      map_zero]
  have hAdjOne := adjoint_apply_eq_zero_of_isStarNormal hTnorm hTone
  let J : Submodule ℂ (BSpace B hBpos) := (Submodule.span ℂ {bOne})ᗮ
  have hJ_inv : ∀ x ∈ J, T x ∈ J := fun x hx ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hx ⊢
    rw [← LinearMap.adjoint_inner_right, hAdjOne, inner_zero_right]
  have hJ_adj_inv : ∀ x ∈ J, LinearMap.adjoint T x ∈ J := fun x hx ↦ by
    rw [Submodule.mem_orthogonal_singleton_iff_inner_left] at hx ⊢
    rw [LinearMap.adjoint_inner_left, hTone, inner_zero_right]
  let TJ : J →ₗ[ℂ] J := T.restrict hJ_inv
  have hTJ_adj : LinearMap.adjoint TJ = (LinearMap.adjoint T).restrict hJ_adj_inv :=
    ((LinearMap.eq_adjoint_iff _ _).mpr fun x y ↦ LinearMap.adjoint_inner_left T y.1 x.1).symm
  have _ : IsStarNormal TJ := ⟨by
    rw [LinearMap.star_eq_adjoint, hTJ_adj, commute_iff_eq]; ext1 ⟨x, hx⟩
    have hc :=
      congrArg (fun f : BSpace B hBpos →ₗ[ℂ] BSpace B hBpos ↦ f x) hTnorm.star_comm_self.eq
    rw [LinearMap.star_eq_adjoint] at hc; exact Subtype.ext (BSpace.ext (congrArg BSpace.vec hc))⟩
  have hdimJ : Fintype.card (Fin (n - 1)) = Module.finrank ℂ J := by
    have hsum := Submodule.finrank_add_finrank_orthogonal (Submodule.span ℂ {bOne})
    rw [finrank_span_singleton hbOne0, finrank_bSpace B hBpos, Fintype.card_fin] at hsum
    change 1 + Module.finrank ℂ J = n at hsum; rw [Fintype.card_fin]; omega
  obtain ⟨be, lam, hbe⟩ :=
    LinearMap.exists_orthonormalBasis_apply_eq_smul_of_isStarNormal TJ (ι := Fin (n - 1)) hdimJ
  let e : Fin (n - 1) → EuclideanSpace ℂ (Fin n) := fun s ↦ (be s).1.vec
  refine ⟨e, lam, (isBOrthonormal_iff_ite B e).mpr fun s t ↦ ?_, fun s ↦ ?_, fun s ↦ ?_⟩
  · have hst := orthonormal_iff_ite.mp be.orthonormal t s
    change ⟪(be t).1, (be s).1⟫_ℂ = if t = s then 1 else 0 at hst
    rw [inner_bSpace_eq] at hst; simpa [e, eq_comm] using hst
  · have hmem := Submodule.mem_orthogonal_singleton_iff_inner_left.mp (be s).2
    rw [inner_bSpace_eq] at hmem
    exact (bInner_oneVec_eq_zero_iff hBpos.isHermitian (e s)).mp hmem
  · have hs := congrArg (fun z : J ↦ z.1.vec) (hbe s)
    change Matrix.toEuclideanLin (B⁻¹ * coupledLaplacian W) (e s) = lam s • e s at hs
    have hBhs := congrArg (Matrix.toEuclideanLin B) hs
    rwa [← LinearMap.comp_apply, ← toEuclideanLin_mul, ← Matrix.mul_assoc, hBinv',
      Matrix.one_mul, map_smul] at hBhs

/-- When `supportGraph W` is connected and `B` is positive definite, every generalized eigenvalue
`lam s` of an `IsPerpBOrthonormalEigenbasis W B e lam` on `\mathbf{1}^{\perp(B)}` is nonzero. -/
theorem perpEigenvalues_ne_zero_of_connected {n : ℕ} {W B : Matrix (Fin n) (Fin n) ℂ}
    (hB : B.PosDef) (hW : W.IsSymm) (hRe : ∀ s j, 0 ≤ (W s j).re)
    (hIm : ∀ s j, 0 ≤ (W s j).im) (hConn : (supportGraph W).Connected)
    {e : Fin (n - 1) → EuclideanSpace ℂ (Fin n)} {lam : Fin (n - 1) → ℂ}
    (he : IsPerpBOrthonormalEigenbasis W B e lam) (s : Fin (n - 1)) :
    lam s ≠ 0 := by
  intro hs0
  have hLe : coupledLaplacian W *ᵥ (e s).ofLp = 0 := by
    ext i
    have hi := congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v i) (he.2.2 s)
    rw [hs0, zero_smul] at hi
    simpa [Matrix.toLpLin_apply] using hi
  obtain ⟨a, ha⟩ :=
    (coupledLaplacian_mulVec_eq_zero_iff_const hW hRe hIm hConn (e s).ofLp).mp hLe
  have he_eq : e s = a • oneVec (Fin n) := by ext i; simpa [oneVec] using congrFun ha i
  have hinner0 := he.2.1 s
  rw [he_eq, bInner_smul_left] at hinner0
  obtain ⟨i₀⟩ := hConn.nonempty
  have hOne_ne : oneVec (Fin n) ≠ 0 := fun h0 ↦
    (one_ne_zero : (1 : ℂ) ≠ 0)
      (by simpa [oneVec] using congrArg (fun v : EuclideanSpace ℂ (Fin n) ↦ v i₀) h0)
  have ha0 : a = 0 := (mul_eq_zero.mp hinner0).resolve_right
    ((bInner_self_eq_zero_iff_of_posDef hB (oneVec (Fin n))).not.mpr hOne_ne)
  have h1 := he.1.1 s
  rw [he_eq, ha0, zero_smul, bInner_zero_left] at h1
  exact zero_ne_one h1

/-- Unconditional non-degenerate `2 × 2` witness with non-Hermitian symmetric weight matrix
`W_{sj} = 1 + i` (`s ≠ j`), `W_{ss} = 0`, and non-scalar Hermitian positive definite
`B = \mathrm{diag}(1, 2)` satisfying `IsBNormal B (B⁻¹ * coupledLaplacian W)`,
`HasCompleteBOrthonormalEigenbasis (coupledLaplacian W) B`, and a nonzero perpendicular eigenvalue
on `\mathbf{1}^{\perp(B)}`. -/
theorem generalizedEigenproblem_nonHermitian_witness :
    ∃ W B : Matrix (Fin 2) (Fin 2) ℂ,
      W.IsSymm ∧
      (∀ s j, 0 ≤ (W s j).re) ∧
      (∀ s j, 0 ≤ (W s j).im) ∧
      (supportGraph W).Connected ∧
      ¬(coupledLaplacian W).IsHermitian ∧
      B.PosDef ∧
      (∀ c : ℂ, B ≠ c • 1) ∧
      IsBNormal B (B⁻¹ * coupledLaplacian W) ∧
      HasCompleteBOrthonormalEigenbasis (coupledLaplacian W) B ∧
      ∃ (e : Fin 1 → EuclideanSpace ℂ (Fin 2)) (lam : Fin 1 → ℂ),
        IsPerpBOrthonormalEigenbasis W B e lam ∧ lam 0 ≠ 0 := by
  let W : Matrix (Fin 2) (Fin 2) ℂ :=
    Matrix.of fun s j : Fin 2 ↦ if s = j then 0 else (1 + Complex.I)
  let B : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, 2]
  have hWsymm : W.IsSymm := by ext s j; fin_cases s <;> fin_cases j <;> rfl
  have hWre : ∀ s j, 0 ≤ (W s j).re := fun s j ↦ by fin_cases s <;> fin_cases j <;> simp [W]
  have hWim : ∀ s j, 0 ≤ (W s j).im := fun s j ↦ by fin_cases s <;> fin_cases j <;> simp [W]
  have h1I : (1 + Complex.I : ℂ) ≠ 0 := fun h0 ↦ by
    have hre := congrArg Complex.re h0; simp at hre
  have hadj01 : (supportGraph W).Adj 0 1 := by
    rw [supportGraph_adj_of_isSymm hWsymm]; exact ⟨by decide, by simpa [W] using h1I⟩
  have hConn : (supportGraph W).Connected := ⟨fun u v ↦ by
    fin_cases u <;> fin_cases v
    · exact .rfl
    · exact hadj01.reachable
    · exact hadj01.symm.reachable
    · exact .rfl⟩
  have hNotHerm : ¬(coupledLaplacian W).IsHermitian := by
    intro hH
    have h01 := congrFun (congrFun hH 0) 1
    have hne : (0 : Fin 2) ≠ 1 := by decide
    rw [Matrix.conjTranspose_apply, coupledLaplacian_apply_ne _ hne,
      coupledLaplacian_apply_ne _ hne.symm] at h01
    have him := congrArg Complex.im h01
    simp [W] at him
    norm_num at him
  have hBpos : B.PosDef := by
    rw [Matrix.posDef_diagonal_iff]
    intro i; fin_cases i <;> norm_num
  have hBnonscalar : ∀ c : ℂ, B ≠ c • 1 := by
    intro c hc
    have h0 : (1 : ℂ) = c := by simpa [B] using congrFun (congrFun hc 0) 0
    have h1 : (2 : ℂ) = c := by simpa [B] using congrFun (congrFun hc 1) 1
    rw [← h0] at h1
    norm_num at h1
  let Binv : Matrix (Fin 2) (Fin 2) ℂ := Matrix.diagonal ![1, (1 / 2 : ℂ)]
  have hBinv_eq : Binv * B = 1 := by
    rw [Matrix.diagonal_mul_diagonal, ← Matrix.diagonal_one]
    congr 1; ext i; fin_cases i <;> norm_num
  have hBinv : B⁻¹ = Binv := Matrix.inv_eq_left_inv hBinv_eq
  have hBNorm : IsBNormal B (B⁻¹ * coupledLaplacian W) := by
    rw [isBNormal_inv_mul_iff hBpos.isHermitian hBpos.isUnit, hBinv]
    ext s j; fin_cases s <;> fin_cases j <;>
      simp [W, Binv, coupledLaplacian_def, coupledDegree_def, Matrix.mul_apply,
        Fin.sum_univ_two] <;> ring
  have hComplete : HasCompleteBOrthonormalEigenbasis (coupledLaplacian W) B :=
    (hasCompleteBOrthonormalEigenbasis_iff (coupledLaplacian W) hBpos.isUnit).mpr ⟨hBpos, hBNorm⟩
  obtain ⟨e, lam, he⟩ :=
    exists_perp_bOrthonormalEigenbasis (by decide : 1 ≤ 2) hWsymm hComplete
  exact ⟨W, B, hWsymm, hWre, hWim, hConn, hNotHerm, hBpos, hBnonscalar, hBNorm, hComplete,
    e, lam, he, perpEigenvalues_ne_zero_of_connected hBpos hWsymm hWre hWim hConn he 0⟩

end Papers.arxiv_2510_26631
