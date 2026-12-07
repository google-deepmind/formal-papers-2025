module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. D. Ledger, W. R. B. Lionheart, J. Elgy,
   "How far are two symmetric matrices from commuting? With an application to object
   characterisation and identification in metal detection", arXiv:2502.13038,
   https://arxiv.org/abs/2502.13038. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.LinearAlgebra.CrossProduct
public import Papers.arxiv_2502_13038.RotationMetrics

import PaperLib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import TauCeti.Analysis.Matrix.Frobenius
import TauCeti.LinearAlgebra.Matrix.OrthogonalGroup.Basic
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Product Metrics, Spectral Sign-Orbit Quotient, and Explicit `3 × 3` Eigensystems

This module formalizes under standard Lean axioms Section 3.2 and Appendix A of P. D. Ledger,
W. R. B. Lionheart, and J. Elgy, *"How far are two symmetric matrices from commuting? With an
application to object characterisation and identification in metal detection"*
(`arXiv:2502.13038v1`), importing `Papers.arxiv_2502_13038.RotationMetrics`.

## Main declarations

* **Product metrics and sign-orbit quotient on symmetric matrices with distinct eigenvalues**:
  - `Papers.arxiv_2502_13038.prodDist`: `ℓ²` product distance
    `√(d₁(Λ_A, Λ_B)^2 + d₂(Q_A, Q_B)^2)` and its four metric axioms whenever `d₁` and `d₂`
    satisfy the metric axioms.
  - `Papers.arxiv_2502_13038.evenSignDiagGroup`: finite subgroup of determinant-one diagonal
    `±1` sign matrices in `SO(n)` (of cardinality `2^(n-1)` for `n ≥ 1`), acting freely on `SO(n)`.
  - `Papers.arxiv_2502_13038.minSignRotDist`: minimum rotation distance over sign flips of
    orthonormal eigenvectors, `inf_{S ∈ evenSignDiagGroup n} d(Q_A, S * Q_B)`, preserving symmetry
    and triangle inequality when `d` is left-invariant on `SO(n)`.
  - `Papers.arxiv_2502_13038.orderedEigenvalues` and
    `Papers.arxiv_2502_13038.HasStrictDecrEigenvalues`: ordered eigenvalues on `Fin n` and
    predicate characterizing `n × n` real symmetric matrices with strictly decreasing eigenvalues,
    together with uniqueness of the spectral decomposition up to `evenSignDiagGroup n`, the
    well-defined quotient product metric `Papers.arxiv_2502_13038.distinctSymmProdDist`, and
    `O(n)`-orbit classification by eigenvalues.
* **Explicit `3 × 3` symmetric eigenvalues (repaired Cardano–Smith formulas + erratum witnesses)**:
  - `Papers.arxiv_2502_13038.cardanoMean`, `Papers.arxiv_2502_13038.cardanoP`,
    `Papers.arxiv_2502_13038.cardanoQ`, `Papers.arxiv_2502_13038.cardanoPhi`,
    `Papers.arxiv_2502_13038.cardanoEig₁`, `Papers.arxiv_2502_13038.cardanoEig₂`,
    `Papers.arxiv_2502_13038.cardanoEig₃`.
  - `Papers.arxiv_2502_13038.cardanoQ_sq_le_cardanoP_cube`: `q^2 ≤ p^3` for all `3 × 3` real
    symmetric matrices (and exact Cardano discriminant identity).
  - `Papers.arxiv_2502_13038.cardano_eigenvalues₀`: exact identification of the repaired
    trigonometric eigenvalues with `hA.eigenvalues₀ 0`, `hA.eigenvalues₀ 1`, `hA.eigenvalues₀ 2`
    when `p > 0` (and constant `m` when `p = 0`).
  - `Papers.arxiv_2502_13038.cardano_discriminant_erratum_counterexample` and
    `Papers.arxiv_2502_13038.cardano_factor_two_erratum_counterexample`: concrete `3 × 3`
    symmetric matrices with distinct eigenvalues witnessing the `p^2 - q^2 < 0` and missing factor
    `2` discrepancies in Appendix A.
* **Explicit adjugate and `3 × 3` cross-product eigenvectors (repaired + erratum witness)**:
  - `Papers.arxiv_2502_13038.adjugate_col_eigenvector_of_rank_eq_pred`: every nonzero column of
    `adj(A - λI)` is an eigenvector when `rank(A - λI) = n - 1` (e.g. simple eigenvalues).
  - `Papers.arxiv_2502_13038.cross_col_eigenvector_of_linearIndependent`: repaired `3 × 3`
    cross-product eigenvector theorem showing that if two columns of `B = A - λI` are linearly
    independent (with `det B = 0`), their cross product is a nonzero eigenvector of `A`.
  - `Papers.arxiv_2502_13038.cross_eigenvector_erratum_counterexample`: concrete `3 × 3`
    symmetric witness `diag(3, 2, 1)` at `λ = 3` whose linearly dependent columns have vanishing
    cross product.

## Source correspondence

Corresponds to `mptnumanalpaperv8.tex` (`arXiv:2502.13038v1`):
* Section 3.2 (lines 222–235): product metric `d_{prod}`, sign-flip
  subgroup in `SO(n)`, minimal rotation distance over `±1` column sign changes, well-defined
  metric on symmetric matrices with strictly decreasing eigenvalues, and `O(n)`-orbit classification
  by ordered eigenvalues.
* Appendix A (lines 1578–1611): Cardano–Smith `3 × 3` symmetric
  eigenvalue formulas (lines 1580–1587), adjugate rank-one nullspace eigenvectors for simple
  eigenvalues, and `3 × 3` column cross-product eigenvectors.

## Formalization Notes

Three mathematical discrepancies in Appendix A of
`arXiv:2502.13038v1` are verified here:
1. Line 1587 writes `3φ = tan⁻¹(√(p² - q²) / q)`; for `A = diag(4, -1, -3)` one has
   `p² - q² = -155 / 9 < 0` (`cardano_discriminant_erratum_counterexample`), whereas the true
   nonnegative quantity is `p³ - q² ≥ 0` (`cardanoQ_sq_le_cardanoP_cube`).
2. Lines 1582–1585 omit the factor `2` in `λ₁(A) = m + 2√p cos φ` and transpose the signs of `λ₂`
   and `λ₃` relative to decreasing order; for `A = diag(3, 0, -3)` the un-doubled value
   `m + √p cos φ = 3 / 2` is not a root of `A.charpoly`
   (`cardano_factor_two_erratum_counterexample`), whereas the repaired formulas recover
   `λ₁ ≥ λ₂ ≥ λ₃` (`cardano_eigenvalues₀`).
3. Line 1608 states that `u × v` yields an eigenvector "provided `u` and `v` are linearly
   dependent" and vanishes when they are not; for `A = diag(3, 2, 1)` at `λ = 3`, the first two
   columns of `B = A - 3I` are linearly dependent and satisfy `u × v = 0`
   (`cross_eigenvector_erratum_counterexample`), whereas linear independence of `u` and `v` gives
   a nonzero eigenvector `u × v` (`cross_col_eigenvector_of_linearIndependent`).
-/

public section

noncomputable section

open Matrix
open scoped Matrix Matrix.Norms.Frobenius InnerProductSpace

namespace Papers.arxiv_2502_13038

/-! ### Section 3.2: Product metrics, sign-flip quotient, and `O(n)`-orbit classification -/

/-- The `ℓ²` product distance `√(d₁(Λ_A, Λ_B)^2 + d₂(Q_A, Q_B)^2)` on pairs `(Λ, Q)` of real
`n × n` matrices and rotations `SO(n)`. -/
def prodDist {n : ℕ}
    (d₁ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (d₂ : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ)
    (p q : Matrix (Fin n) (Fin n) ℝ × Matrix.specialOrthogonalGroup (Fin n) ℝ) : ℝ :=
  Real.sqrt (d₁ p.1 q.1 ^ 2 + d₂ p.2 q.2 ^ 2)

/-- Unfolding equation for `prodDist`. -/
theorem prodDist_def {n : ℕ}
    (d₁ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (d₂ : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ)
    (p q : Matrix (Fin n) (Fin n) ℝ × Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    prodDist d₁ d₂ p q = Real.sqrt (d₁ p.1 q.1 ^ 2 + d₂ p.2 q.2 ^ 2) :=
  (rfl)

/-- Nonnegativity of `prodDist`. -/
theorem prodDist_nonneg {n : ℕ}
    (d₁ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (d₂ : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ)
    (p q : Matrix (Fin n) (Fin n) ℝ × Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    0 ≤ prodDist d₁ d₂ p q :=
  Real.sqrt_nonneg _

/-- Self-distance vanishes for `prodDist` when `d₁` and `d₂` vanish on the diagonal. -/
theorem prodDist_self {n : ℕ}
    {d₁ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {d₂ : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ}
    (h₁ : ∀ x, d₁ x x = 0) (h₂ : ∀ Q, d₂ Q Q = 0)
    (p : Matrix (Fin n) (Fin n) ℝ × Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    prodDist d₁ d₂ p p = 0 := by
  rw [prodDist_def, h₁ p.1, h₂ p.2, zero_pow two_ne_zero, add_zero, Real.sqrt_zero]

/-- Strict positivity of `prodDist` for distinct pairs when `d₁` and `d₂` are nondegenerate. -/
theorem prodDist_pos_of_ne {n : ℕ}
    {d₁ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {d₂ : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ}
    (h₁ : ∀ {x y}, x ≠ y → 0 < d₁ x y) (h₂ : ∀ {P Q}, P ≠ Q → 0 < d₂ P Q)
    {p q : Matrix (Fin n) (Fin n) ℝ × Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hne : p ≠ q) :
    0 < prodDist d₁ d₂ p q := by
  rw [prodDist_def, Real.sqrt_pos]
  by_cases hfst : p.1 = q.1
  · have hsnd : p.2 ≠ q.2 := fun h ↦ hne (Prod.ext hfst h)
    exact add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos (h₂ hsnd))
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (h₁ hfst)) (sq_nonneg _)

/-- Symmetry of `prodDist` when `d₁` and `d₂` are symmetric. -/
theorem prodDist_comm {n : ℕ}
    {d₁ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {d₂ : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ}
    (h₁ : ∀ x y, d₁ x y = d₁ y x) (h₂ : ∀ P Q, d₂ P Q = d₂ Q P)
    (p q : Matrix (Fin n) (Fin n) ℝ × Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    prodDist d₁ d₂ p q = prodDist d₁ d₂ q p := by
  rw [prodDist_def, prodDist_def, h₁ p.1 q.1, h₂ p.2 q.2]

/-- Triangle inequality for `prodDist` when `d₁` and `d₂` are nonnegative and satisfy the
triangle inequality. -/
theorem prodDist_triangle {n : ℕ}
    {d₁ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {d₂ : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ}
    (hn₁ : ∀ x y, 0 ≤ d₁ x y) (hn₂ : ∀ P Q, 0 ≤ d₂ P Q)
    (ht₁ : ∀ x y z, d₁ x z ≤ d₁ x y + d₁ y z)
    (ht₂ : ∀ P Q R, d₂ P R ≤ d₂ P Q + d₂ Q R)
    (p q r : Matrix (Fin n) (Fin n) ℝ × Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    prodDist d₁ d₂ p r ≤ prodDist d₁ d₂ p q + prodDist d₁ d₂ q r := by
  rw [prodDist_def, prodDist_def, prodDist_def]
  have h1 : d₁ p.1 r.1 ^ 2 ≤ (d₁ p.1 q.1 + d₁ q.1 r.1) ^ 2 := by
    nlinarith [ht₁ p.1 q.1 r.1, hn₁ p.1 r.1, hn₁ p.1 q.1, hn₁ q.1 r.1]
  have h2 : d₂ p.2 r.2 ^ 2 ≤ (d₂ p.2 q.2 + d₂ q.2 r.2) ^ 2 := by
    nlinarith [ht₂ p.2 q.2 r.2, hn₂ p.2 r.2, hn₂ p.2 q.2, hn₂ q.2 r.2]
  have hcs : (d₁ p.1 q.1 * d₁ q.1 r.1 + d₂ p.2 q.2 * d₂ q.2 r.2) ^ 2 ≤
      (d₁ p.1 q.1 ^ 2 + d₂ p.2 q.2 ^ 2) * (d₁ q.1 r.1 ^ 2 + d₂ q.2 r.2 ^ 2) := by
    nlinarith [sq_nonneg (d₁ p.1 q.1 * d₂ q.2 r.2 - d₂ p.2 q.2 * d₁ q.1 r.1)]
  have hcross : d₁ p.1 q.1 * d₁ q.1 r.1 + d₂ p.2 q.2 * d₂ q.2 r.2 ≤
      Real.sqrt (d₁ p.1 q.1 ^ 2 + d₂ p.2 q.2 ^ 2) *
        Real.sqrt (d₁ q.1 r.1 ^ 2 + d₂ q.2 r.2 ^ 2) := by
    rw [← Real.sqrt_mul (by positivity)]; exact Real.le_sqrt_of_sq_le hcs
  have hsq_le : d₁ p.1 r.1 ^ 2 + d₂ p.2 r.2 ^ 2 ≤
      (Real.sqrt (d₁ p.1 q.1 ^ 2 + d₂ p.2 q.2 ^ 2) +
        Real.sqrt (d₁ q.1 r.1 ^ 2 + d₂ q.2 r.2 ^ 2)) ^ 2 := by
    rw [add_sq, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
    nlinarith
  exact Real.sqrt_le_iff.mpr ⟨by positivity, hsq_le⟩

/-- The subgroup of `SO(n)` consisting of diagonal matrices with `±1` diagonal entries and
determinant `1` (column sign-change matrices). -/
def evenSignDiagGroup (n : ℕ) : Subgroup (Matrix.specialOrthogonalGroup (Fin n) ℝ) where
  carrier := { S | ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ S.1 = Matrix.diagonal s }
  mul_mem' := by
    rintro A B ⟨sa, hsa, hA⟩ ⟨sb, hsb, hB⟩
    refine ⟨fun i ↦ sa i * sb i, fun i ↦ ?_, ?_⟩
    · rcases hsa i with ha | ha <;> rcases hsb i with hb | hb <;> simp [ha, hb]
    · rw [Submonoid.coe_mul, hA, hB, Matrix.diagonal_mul_diagonal]
  one_mem' := ⟨fun _ ↦ 1, fun _ ↦ Or.inl rfl, Matrix.diagonal_one.symm⟩
  inv_mem' := by
    rintro A ⟨s, hs, hA⟩
    refine ⟨s, hs, ?_⟩
    have hinv : (A⁻¹ : Matrix.specialOrthogonalGroup (Fin n) ℝ).1 = A.1ᵀ := rfl
    rw [hinv, hA, Matrix.diagonal_transpose]

/-- Membership characterization for `evenSignDiagGroup n`. -/
@[grind =]
theorem mem_evenSignDiagGroup_iff {n : ℕ} (S : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    S ∈ evenSignDiagGroup n ↔
      ∃ s : Fin n → ℝ, (∀ i, s i = 1 ∨ s i = -1) ∧ S.1 = Matrix.diagonal s :=
  Iff.rfl

noncomputable instance instFintypeEvenSignDiagGroup (n : ℕ) :
    Fintype (evenSignDiagGroup n) := by
  classical
  let f : evenSignDiagGroup n → (Fin n → Bool) := fun S i ↦ decide (S.1.1 i i = 1)
  refine Fintype.ofInjective f ?_
  rintro ⟨A, hAmem⟩ ⟨B, hBmem⟩ hfab
  obtain ⟨sA, hsA, hAd⟩ := (mem_evenSignDiagGroup_iff A).mp hAmem
  obtain ⟨sB, hsB, hBd⟩ := (mem_evenSignDiagGroup_iff B).mp hBmem
  apply Subtype.ext; apply Subtype.ext
  rw [hAd, hBd]; congr 1; ext i
  have hi := congrFun hfab i
  have hAi : A.1 i i = sA i := by rw [hAd, Matrix.diagonal_apply_eq]
  have hBi : B.1 i i = sB i := by rw [hBd, Matrix.diagonal_apply_eq]
  simp only [f, hAi, hBi, decide_eq_decide] at hi
  rcases hsA i with h1 | h1 <;> rcases hsB i with h2 | h2
  · rw [h1, h2]
  · simp [h1, h2] at hi; norm_num at hi
  · simp [h1, h2] at hi; norm_num at hi
  · rw [h1, h2]

/-- `evenSignDiagGroup n` is nonempty (contains `1`). -/
theorem evenSignDiagGroup_nonempty (n : ℕ) :
    (Finset.univ : Finset (evenSignDiagGroup n)).Nonempty :=
  ⟨1, Finset.mem_univ 1⟩

/-- Every element of `evenSignDiagGroup n` is an involution (`S * S = 1`, `S⁻¹ = S`). -/
theorem evenSignDiagGroup_mul_self {n : ℕ} (S : evenSignDiagGroup n) :
    S.1 * S.1 = 1 := by
  obtain ⟨s, hs, hS⟩ := (mem_evenSignDiagGroup_iff S.1).mp S.2
  apply Subtype.ext
  rw [Submonoid.coe_mul, hS, Matrix.diagonal_mul_diagonal]
  ext i j
  rcases eq_or_ne i j with rfl | hij
  · rcases hs i with h | h <;> simp [h]
  · simp [hij]

/-- Every element of `evenSignDiagGroup n` equals its own inverse. -/
@[simp]
theorem evenSignDiagGroup_inv {n : ℕ} (S : evenSignDiagGroup n) :
    (S.1 : Matrix.specialOrthogonalGroup (Fin n) ℝ)⁻¹ = S.1 :=
  inv_eq_iff_mul_eq_one.mpr (evenSignDiagGroup_mul_self S)

/-- For `n = 3`, the cardinality of `evenSignDiagGroup 3` is `4`. -/
theorem card_evenSignDiagGroup_fin_three :
    Fintype.card (evenSignDiagGroup 3) = 4 := by
  let g : Fin 2 × Fin 2 → evenSignDiagGroup 3 := fun p ↦
    let a : ℝ := if p.1 = 0 then 1 else -1
    let b : ℝ := if p.2 = 0 then 1 else -1
    ⟨⟨Matrix.diagonal ![a, b, a * b], by
      have ha : a = 1 ∨ a = -1 := by by_cases hp1 : p.1 = 0 <;> simp [a, hp1]
      have hb : b = 1 ∨ b = -1 := by by_cases hp2 : p.2 = 0 <;> simp [b, hp2]
      rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff,
        Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal, Matrix.det_diagonal,
        Fin.prod_univ_three]
      refine ⟨?_, ?_⟩
      · ext i j
        rcases eq_or_ne i j with rfl | hij
        · fin_cases i <;>
            (rcases ha with ha0 | ha0 <;> rcases hb with hb0 | hb0 <;> simp [ha0, hb0])
        · simp [hij]
      · rcases ha with ha0 | ha0 <;> rcases hb with hb0 | hb0 <;> simp [ha0, hb0]⟩,
      ⟨![a, b, a * b], fun i ↦ by
        fin_cases i
        · by_cases hp1 : p.1 = 0 <;> simp [a, hp1]
        · by_cases hp2 : p.2 = 0 <;> simp [b, hp2]
        · by_cases hp1 : p.1 = 0 <;> by_cases hp2 : p.2 = 0 <;> simp [a, b, hp1, hp2], rfl⟩⟩
  have hbij : Function.Bijective g := by
    refine ⟨?_, ?_⟩
    · rintro ⟨a₁, b₁⟩ ⟨a₂, b₂⟩ h
      have h0 := congrArg (fun x : evenSignDiagGroup 3 ↦ x.1.1 0 0) h
      have h1 := congrArg (fun x : evenSignDiagGroup 3 ↦ x.1.1 1 1) h
      simp only [g, Matrix.diagonal_apply_eq, Matrix.cons_val_zero, Matrix.cons_val_one] at h0 h1
      have ha : a₁ = a₂ := by
        fin_cases a₁ <;> fin_cases a₂ <;> simp at h0 ⊢ <;> norm_num at h0
      have hb : b₁ = b₂ := by
        fin_cases b₁ <;> fin_cases b₂ <;> simp at h1 ⊢ <;> norm_num at h1
      exact Prod.ext ha hb
    · rintro ⟨S, hSmem⟩
      obtain ⟨s, hs, hS⟩ := (mem_evenSignDiagGroup_iff S).mp hSmem
      have hdet : s 0 * s 1 * s 2 = 1 := by
        have hd := (Matrix.mem_specialOrthogonalGroup_iff.mp S.2).2
        rw [hS, Matrix.det_diagonal, Fin.prod_univ_three] at hd; linarith
      let a₁ : Fin 2 := if s 0 = 1 then 0 else 1
      let b₁ : Fin 2 := if s 1 = 1 then 0 else 1
      refine ⟨(a₁, b₁), Subtype.ext (Subtype.ext ?_)⟩
      change Matrix.diagonal ![if a₁ = 0 then (1 : ℝ) else -1, if b₁ = 0 then 1 else -1,
        (if a₁ = 0 then 1 else -1) * (if b₁ = 0 then 1 else -1)] = S.1
      rw [hS]; congr 1; ext i
      have ha_val : (if a₁ = 0 then (1 : ℝ) else -1) = s 0 := by
        rcases hs 0 with h0 | h0
        · simp [a₁, h0]
        · have hne : (-1 : ℝ) ≠ 1 := by norm_num
          simp [a₁, h0, hne]
      have hb_val : (if b₁ = 0 then (1 : ℝ) else -1) = s 1 := by
        rcases hs 1 with h1 | h1
        · simp [b₁, h1]
        · have hne : (-1 : ℝ) ≠ 1 := by norm_num
          simp [b₁, h1, hne]
      fin_cases i
      · exact ha_val
      · exact hb_val
      · dsimp
        rw [ha_val, hb_val]
        rcases hs 0 with h0 | h0 <;> rcases hs 1 with h1 | h1 <;> rcases hs 2 with h2 | h2 <;>
          simp [h0, h1, h2] at hdet ⊢ <;> norm_num at hdet
  rw [← Fintype.card_of_bijective hbij, Fintype.card_prod, Fintype.card_fin]

/-- Minimal rotation distance over eigenvector sign flips in `evenSignDiagGroup n`:
`min_{S ∈ evenSignDiagGroup n} d(Q_A, S * Q_B)` (for `A = Q_Aᵀ Λ_A Q_A` and `B = Q_Bᵀ Λ_B Q_B`,
flipping eigenvector signs replaces `Q_B` by `S * Q_B`). -/
def minSignRotDist {n : ℕ}
    (d : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ)
    (QA QB : Matrix.specialOrthogonalGroup (Fin n) ℝ) : ℝ :=
  Finset.univ.inf' (evenSignDiagGroup_nonempty n) fun S : evenSignDiagGroup n ↦ d QA (S.1 * QB)

/-- Unfolding equation for `minSignRotDist`. -/
theorem minSignRotDist_def {n : ℕ}
    (d : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ)
    (QA QB : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    minSignRotDist d QA QB =
      Finset.univ.inf' (evenSignDiagGroup_nonempty n) fun S : evenSignDiagGroup n ↦
        d QA (S.1 * QB) :=
  (rfl)

/-- Lower bound characterization for `minSignRotDist`. -/
theorem minSignRotDist_le {n : ℕ}
    (d : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ)
    (QA QB : Matrix.specialOrthogonalGroup (Fin n) ℝ) (S : evenSignDiagGroup n) :
    minSignRotDist d QA QB ≤ d QA (S.1 * QB) :=
  Finset.inf'_le (fun S : evenSignDiagGroup n ↦ d QA (S.1 * QB)) (Finset.mem_univ S)

/-- There exists a sign matrix `S ∈ evenSignDiagGroup n` attaining `minSignRotDist`. -/
theorem exists_minSignRotDist_eq {n : ℕ}
    (d : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ)
    (QA QB : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    ∃ S : evenSignDiagGroup n, minSignRotDist d QA QB = d QA (S.1 * QB) := by
  obtain ⟨S, -, hS⟩ := Finset.exists_mem_eq_inf' (evenSignDiagGroup_nonempty n)
    fun S : evenSignDiagGroup n ↦ d QA (S.1 * QB)
  exact ⟨S, hS⟩

/-- Invariance of `minSignRotDist` in the second argument under sign flips in
`evenSignDiagGroup n`. -/
theorem minSignRotDist_mul_right {n : ℕ}
    (d : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ)
    (QA QB : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : evenSignDiagGroup n) :
    minSignRotDist d QA (T.1 * QB) = minSignRotDist d QA QB := by
  rw [minSignRotDist_def, minSignRotDist_def]
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun S _ ↦ ?_
    have h := Finset.inf'_le (fun X : evenSignDiagGroup n ↦ d QA (X.1 * (T.1 * QB)))
      (Finset.mem_univ (S * T⁻¹))
    have hmul : (S * T⁻¹).1 * (T.1 * QB) = S.1 * QB := by
      calc
        (S * T⁻¹).1 * (T.1 * QB) = S.1 * (T.1⁻¹ * T.1) * QB := by
          simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]
        _ = S.1 * QB := by rw [inv_mul_cancel, mul_one]
    rwa [hmul] at h
  · refine Finset.le_inf' _ _ fun S _ ↦ ?_
    have h := Finset.inf'_le (fun X : evenSignDiagGroup n ↦ d QA (X.1 * QB))
      (Finset.mem_univ (S * T))
    have hmul : (S * T).1 * QB = S.1 * (T.1 * QB) := by
      simp only [Subgroup.coe_mul, mul_assoc]
    rwa [hmul] at h

/-- Invariance of `minSignRotDist` in the first argument under sign flips when `d` is
left-invariant on `SO(n)`. -/
theorem minSignRotDist_mul_left {n : ℕ}
    {d : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ}
    (hl : ∀ U P Q, d (U * P) (U * Q) = d P Q)
    (QA QB : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : evenSignDiagGroup n) :
    minSignRotDist d (T.1 * QA) QB = minSignRotDist d QA QB := by
  rw [minSignRotDist_def, minSignRotDist_def]
  apply le_antisymm
  · refine Finset.le_inf' _ _ fun S _ ↦ ?_
    have h := Finset.inf'_le (fun X : evenSignDiagGroup n ↦ d (T.1 * QA) (X.1 * QB))
      (Finset.mem_univ (T * S))
    have hmul : d (T.1 * QA) ((T * S).1 * QB) = d QA (S.1 * QB) := by
      calc
        d (T.1 * QA) ((T * S).1 * QB) = d (T.1 * QA) (T.1 * (S.1 * QB)) := by
          simp only [Subgroup.coe_mul, mul_assoc]
        _ = d QA (S.1 * QB) := hl T.1 QA (S.1 * QB)
    rwa [hmul] at h
  · refine Finset.le_inf' _ _ fun S _ ↦ ?_
    have h := Finset.inf'_le (fun X : evenSignDiagGroup n ↦ d QA (X.1 * QB))
      (Finset.mem_univ (T⁻¹ * S))
    have hmul : d QA ((T⁻¹ * S).1 * QB) = d (T.1 * QA) (S.1 * QB) := by
      calc
        d QA ((T⁻¹ * S).1 * QB) = d (T.1 * QA) (T.1 * ((T⁻¹ * S).1 * QB)) :=
          (hl T.1 QA ((T⁻¹ * S).1 * QB)).symm
        _ = d (T.1 * QA) (S.1 * QB) := by
          have heq : T.1 * ((T⁻¹ * S).1 * QB) = S.1 * QB := by
            calc
              T.1 * ((T⁻¹ * S).1 * QB) = (T.1 * T.1⁻¹) * S.1 * QB := by
                simp only [Subgroup.coe_mul, Subgroup.coe_inv, mul_assoc]
              _ = S.1 * QB := by rw [mul_inv_cancel, one_mul]
          rw [heq]
    rwa [hmul] at h

/-- Invariance of `minSignRotDist` under simultaneous right multiplication `(QA * U, QB * U)`
when `d` is right-invariant on `SO(n)` (corresponding to coordinate-frame rotation `A' = Uᵀ A U`
or `Q_{A'} = Q_A Q_{Rot}ᵀ`). -/
theorem minSignRotDist_mul_coord {n : ℕ}
    {d : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ}
    (hr : ∀ P Q U, d (P * U) (Q * U) = d P Q)
    (QA QB U : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    minSignRotDist d (QA * U) (QB * U) = minSignRotDist d QA QB := by
  rw [minSignRotDist_def, minSignRotDist_def]
  congr 1
  ext S
  rw [← mul_assoc S.1 QB U, hr]

/-- Nonnegativity of `minSignRotDist` when `d` is nonnegative. -/
theorem minSignRotDist_nonneg {n : ℕ}
    {d : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ}
    (hn : ∀ P Q, 0 ≤ d P Q)
    (QA QB : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    0 ≤ minSignRotDist d QA QB := by
  obtain ⟨S, hS⟩ := exists_minSignRotDist_eq d QA QB
  rw [hS]
  exact hn QA (S.1 * QB)

/-- Self-orbit vanishing of `minSignRotDist`. -/
theorem minSignRotDist_self_orbit {n : ℕ}
    {d : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ}
    (h0 : ∀ Q, d Q Q = 0) (hn : ∀ P Q, 0 ≤ d P Q)
    (QA : Matrix.specialOrthogonalGroup (Fin n) ℝ) (T : evenSignDiagGroup n) :
    minSignRotDist d QA (T.1 * QA) = 0 := by
  rw [minSignRotDist_mul_right]
  apply le_antisymm
  · have h := minSignRotDist_le d QA QA 1
    simpa [h0 QA] using h
  · exact minSignRotDist_nonneg hn QA QA

/-- Strict positivity of `minSignRotDist` for rotations in distinct sign orbits. -/
theorem minSignRotDist_pos_of_not_orbit {n : ℕ}
    {d : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ}
    (hpos : ∀ {P Q}, P ≠ Q → 0 < d P Q)
    {QA QB : Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hne : ∀ S : evenSignDiagGroup n, QA ≠ S.1 * QB) :
    0 < minSignRotDist d QA QB := by
  obtain ⟨S, hS⟩ := exists_minSignRotDist_eq d QA QB
  rw [hS]
  exact hpos (hne S)

/-- Symmetry of `minSignRotDist` when `d` is symmetric and left-invariant on `SO(n)`. -/
theorem minSignRotDist_comm {n : ℕ}
    {d : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ}
    (hcomm : ∀ P Q, d P Q = d Q P) (hl : ∀ U P Q, d (U * P) (U * Q) = d P Q)
    (QA QB : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    minSignRotDist d QA QB = minSignRotDist d QB QA := by
  obtain ⟨S, hS⟩ := exists_minSignRotDist_eq d QA QB
  obtain ⟨T, hT⟩ := exists_minSignRotDist_eq d QB QA
  apply le_antisymm
  · calc
      minSignRotDist d QA QB ≤ d QA (T.1⁻¹ * QB) := minSignRotDist_le d QA QB T⁻¹
      _ = d (T.1 * QA) (T.1 * (T.1⁻¹ * QB)) := (hl T.1 QA (T.1⁻¹ * QB)).symm
      _ = d (T.1 * QA) QB := by rw [← mul_assoc, mul_inv_cancel, one_mul]
      _ = d QB (T.1 * QA) := hcomm _ _
      _ = minSignRotDist d QB QA := hT.symm
  · calc
      minSignRotDist d QB QA ≤ d QB (S.1⁻¹ * QA) := minSignRotDist_le d QB QA S⁻¹
      _ = d (S.1 * QB) (S.1 * (S.1⁻¹ * QA)) := (hl S.1 QB (S.1⁻¹ * QA)).symm
      _ = d (S.1 * QB) QA := by rw [← mul_assoc, mul_inv_cancel, one_mul]
      _ = d QA (S.1 * QB) := hcomm _ _
      _ = minSignRotDist d QA QB := hS.symm

/-- Triangle inequality for `minSignRotDist` when `d` satisfies the triangle inequality and
left invariance on `SO(n)`. -/
theorem minSignRotDist_triangle {n : ℕ}
    {d : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ}
    (htri : ∀ P Q R, d P R ≤ d P Q + d Q R) (hl : ∀ U P Q, d (U * P) (U * Q) = d P Q)
    (QA QB QC : Matrix.specialOrthogonalGroup (Fin n) ℝ) :
    minSignRotDist d QA QC ≤ minSignRotDist d QA QB + minSignRotDist d QB QC := by
  obtain ⟨S, hS⟩ := exists_minSignRotDist_eq d QA QB
  obtain ⟨T, hT⟩ := exists_minSignRotDist_eq d QB QC
  calc
    minSignRotDist d QA QC ≤ d QA ((S * T).1 * QC) := minSignRotDist_le d QA QC (S * T)
    _ ≤ d QA (S.1 * QB) + d (S.1 * QB) ((S * T).1 * QC) := htri _ _ _
    _ = minSignRotDist d QA QB + d (S.1 * QB) (S.1 * (T.1 * QC)) := by
        rw [← hS]; simp only [Subgroup.coe_mul, mul_assoc]
    _ = minSignRotDist d QA QB + d QB (T.1 * QC) := by rw [hl S.1 QB (T.1 * QC)]
    _ = minSignRotDist d QA QB + minSignRotDist d QB QC := by rw [← hT]

/-- Decreasingly ordered eigenvalues `λ_0(A) ≥ λ_1(A) ≥ ... ≥ λ_{n-1}(A)` of a real symmetric
`n × n` matrix `A`, indexed directly by `Fin n`. -/
def orderedEigenvalues {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Fin n → ℝ :=
  fun i ↦ hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i)

/-- Unfolding equation for `orderedEigenvalues`. -/
theorem orderedEigenvalues_def {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian)
    (i : Fin n) :
    orderedEigenvalues hA i = hA.eigenvalues₀ (Fin.cast (Fintype.card_fin n).symm i) :=
  (rfl)

/-- Entrywise agreement of `orderedEigenvalues hA` and `hA.eigenvalues₀` on `Fin 3`. -/
theorem orderedEigenvalues_fin_three_apply {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) :
    orderedEigenvalues hA 0 = hA.eigenvalues₀ 0 ∧
      orderedEigenvalues hA 1 = hA.eigenvalues₀ 1 ∧
      orderedEigenvalues hA 2 = hA.eigenvalues₀ 2 := by
  refine ⟨congrArg hA.eigenvalues₀ (Fin.ext ?_), congrArg hA.eigenvalues₀ (Fin.ext ?_),
    congrArg hA.eigenvalues₀ (Fin.ext ?_)⟩ <;> simp [Fintype.card_fin]

/-- `orderedEigenvalues hA` is antitone (`i ≤ j → λ_j(A) ≤ λ_i(A)`). -/
theorem orderedEigenvalues_antitone {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Antitone (orderedEigenvalues hA) :=
  fun _ _ hij ↦ hA.eigenvalues₀_antitone hij

/-- `orderedEigenvalues hA` is strictly antitone iff `hA.eigenvalues₀` is strictly antitone. -/
theorem strictAnti_orderedEigenvalues_iff {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    StrictAnti (orderedEigenvalues hA) ↔ StrictAnti hA.eigenvalues₀ := by
  constructor
  · intro h i j hij
    exact h (show Fin.cast (Fintype.card_fin n) i < Fin.cast (Fintype.card_fin n) j from hij)
  · intro h i j hij
    exact h hij

/-- A real symmetric `n × n` matrix `A` has strictly decreasing eigenvalues when
`hA.eigenvalues₀` is strictly antitone (`i < j → λ_j < λ_i`). -/
def HasStrictDecrEigenvalues {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) : Prop :=
  ∃ hA : A.IsHermitian, StrictAnti hA.eigenvalues₀

/-- Unfolding characterization of `HasStrictDecrEigenvalues`. -/
theorem hasStrictDecrEigenvalues_iff {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ) :
    HasStrictDecrEigenvalues A ↔ ∃ hA : A.IsHermitian, StrictAnti hA.eigenvalues₀ :=
  Iff.rfl

/-- Canonical `SO(n)` spectral diagonalization `A = Q_Aᵀ * diag(orderedEigenvalues hA) * Q_A` for
any real symmetric matrix `A` (reindexing into decreasing eigenvalue order on `Fin n` and flipping
the sign of row `0` when the orthogonal factor has determinant `-1` for `n ≥ 1`). -/
theorem exists_specialOrthogonal_spectral {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) :
    ∃ Q : Matrix.specialOrthogonalGroup (Fin n) ℝ,
      A = Q.1ᵀ * Matrix.diagonal (orderedEigenvalues hA) * Q.1 := by
  by_cases hn : n = 0
  · subst hn; exact ⟨1, Matrix.ext fun i ↦ Fin.elim0 i⟩
  · have hpos : 0 < n := Nat.pos_of_ne_zero hn
    let U₀ : Matrix (Fin n) (Fin n) ℝ := (hA.eigenvectorUnitary : Matrix (Fin n) (Fin n) ℝ)
    have hU₀_orth : U₀ ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff, ← Matrix.conjTranspose_eq_transpose_of_trivial]
      simpa [U₀, Matrix.star_eq_conjTranspose] using
        (Matrix.mem_unitaryGroup_iff.mp hA.eigenvectorUnitary.2)
    have hU₀_spec : A = U₀ * Matrix.diagonal hA.eigenvalues * U₀ᵀ := by
      simpa [U₀, Unitary.conjStarAlgAut_apply, Matrix.star_eq_conjTranspose,
        Matrix.conjTranspose_eq_transpose_of_trivial] using hA.spectral_theorem
    let e₀ : Fin n ≃ Fin (Fintype.card (Fin n)) :=
      (Fintype.equivOfCardEq (Fintype.card_fin (Fintype.card (Fin n)))).symm
    let c : Fin n ≃ Fin (Fintype.card (Fin n)) :=
      (Fin.castOrderIso (Fintype.card_fin n).symm).toEquiv
    let π : Fin n ≃ Fin n := c.trans e₀.symm
    let P : Matrix (Fin n) (Fin n) ℝ := Matrix.of fun i j ↦ if i = π j then 1 else 0
    have hP_orth : P ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      rw [Matrix.mem_orthogonalGroup_iff]
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, P, Matrix.of_apply, Matrix.one_apply]
      have hsum : (∑ x : Fin n, (if i = π x then (1 : ℝ) else 0) *
          (if j = π x then 1 else 0)) =
          ∑ x : Fin n, if x = π.symm i then (if j = i then (1 : ℝ) else 0) else 0 := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        by_cases hx : x = π.symm i
        · subst hx; simp
        · have hix : i ≠ π x := fun h ↦ hx (by simpa using congrArg π.symm h.symm)
          simp [hx, hix]
      rw [hsum]
      simp [eq_comm]
    have hP_sq : P * Pᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hP_orth
    have hP_diag : Pᵀ * Matrix.diagonal hA.eigenvalues * P =
        Matrix.diagonal (orderedEigenvalues hA) := by
      ext i j
      simp only [Matrix.mul_apply, Matrix.transpose_apply, Matrix.diagonal_apply, P,
        Matrix.of_apply]
      have h1 : ∀ x : Fin n,
          (∑ k : Fin n, (if k = π i then (1 : ℝ) else 0) *
            (if k = x then hA.eigenvalues k else 0)) =
          if x = π i then hA.eigenvalues (π i) else 0 := fun x ↦ by
        rw [Finset.sum_eq_single (π i)]
        · simp [eq_comm]
        · intro b _ hb; simp [hb]
        · intro h; exact absurd (Finset.mem_univ _) h
      simp_rw [h1]
      rw [Finset.sum_eq_single (π i)]
      · rcases eq_or_ne i j with rfl | hij
        · have hev : hA.eigenvalues (π i) = orderedEigenvalues hA i := by
            simp [Matrix.IsHermitian.eigenvalues, orderedEigenvalues, π, e₀, c]
          simp [hev]
        · simp [hij, π.injective.ne hij]
      · intro b _ hb; simp [hb]
      · intro h; exact absurd (Finset.mem_univ _) h
    let U₁ : Matrix (Fin n) (Fin n) ℝ := U₀ * P
    have hU₁_orth : U₁ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
      Submonoid.mul_mem _ hU₀_orth hP_orth
    have hU₁_spec : A = U₁ * Matrix.diagonal (orderedEigenvalues hA) * U₁ᵀ := by
      calc
        A = U₀ * (P * Pᵀ) * Matrix.diagonal hA.eigenvalues * (P * Pᵀ) * U₀ᵀ := by
          simp only [hP_sq, Matrix.mul_one, ← hU₀_spec]
        _ = U₁ * (Pᵀ * Matrix.diagonal hA.eigenvalues * P) * U₁ᵀ := by
          simp only [U₁, Matrix.transpose_mul, Matrix.mul_assoc]
        _ = U₁ * Matrix.diagonal (orderedEigenvalues hA) * U₁ᵀ := by rw [hP_diag]
    rcases TauCeti.det_eq_one_or_neg_one_of_mem_orthogonalGroup hU₁_orth with hdet | hdet
    · let Q : Matrix.specialOrthogonalGroup (Fin n) ℝ := ⟨U₁ᵀ, by
        rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff,
          Matrix.transpose_transpose, Matrix.det_transpose]
        exact ⟨(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU₁_orth, hdet⟩⟩
      exact ⟨Q, by simpa [Q, Matrix.transpose_transpose] using hU₁_spec⟩
    · let S : Matrix (Fin n) (Fin n) ℝ :=
        (TauCeti.orthogonalDiagonalReflection ℝ (⟨0, hpos⟩ : Fin n) : Matrix (Fin n) (Fin n) ℝ)
      have hS_orth : S ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
        (TauCeti.orthogonalDiagonalReflection ℝ (⟨0, hpos⟩ : Fin n)).2
      have hS_det : S.det = -1 :=
        TauCeti.det_orthogonalDiagonalReflection ℝ (⟨0, hpos⟩ : Fin n)
      have hS_sq : S * Sᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp hS_orth
      have hS_symm : Sᵀ = S := by
        simp [S, TauCeti.coe_orthogonalDiagonalReflection, Matrix.diagonal_transpose]
      have hS_diag : Sᵀ * Matrix.diagonal (orderedEigenvalues hA) * S =
          Matrix.diagonal (orderedEigenvalues hA) := by
        ext i j
        simp only [S, TauCeti.coe_orthogonalDiagonalReflection, Matrix.diagonal_transpose,
          Matrix.diagonal_mul_diagonal]
        rcases eq_or_ne i j with rfl | hij
        · by_cases hi : i = ⟨0, hpos⟩ <;> simp [hi]
        · simp [hij]
      let U₂ := U₁ * S
      have hU₂_orth : U₂ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
        Submonoid.mul_mem _ hU₁_orth hS_orth
      have hU₂_det : U₂.det = 1 := by rw [Matrix.det_mul, hdet, hS_det]; ring
      let Q : Matrix.specialOrthogonalGroup (Fin n) ℝ := ⟨U₂ᵀ, by
        rw [Matrix.mem_specialOrthogonalGroup_iff, Matrix.mem_orthogonalGroup_iff,
          Matrix.transpose_transpose, Matrix.det_transpose]
        exact ⟨(Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hU₂_orth, hU₂_det⟩⟩
      have hspec₂ : A = U₂ * Matrix.diagonal (orderedEigenvalues hA) * U₂ᵀ := by
        calc
          A = U₁ * (S * Sᵀ) * Matrix.diagonal (orderedEigenvalues hA) * (S * Sᵀ) * U₁ᵀ := by
            simp only [hS_sq, Matrix.mul_one, ← hU₁_spec]
          _ = U₂ * (Sᵀ * Matrix.diagonal (orderedEigenvalues hA) * S) * U₂ᵀ := by
            simp only [U₂, Matrix.transpose_mul, Matrix.mul_assoc, hS_symm]
          _ = U₂ * Matrix.diagonal (orderedEigenvalues hA) * U₂ᵀ := by rw [hS_diag]
      exact ⟨Q, by simpa [Q, Matrix.transpose_transpose] using hspec₂⟩

/-- Every column `Q.1ᵀ.col i` (equivalently row `i` of `Q.1`) of a spectral rotation
`A = Q.1ᵀ * Matrix.diagonal d * Q.1` (`Q ∈ SO(n)`) is an eigenvector of `A` with eigenvalue
`d i`. -/
theorem mulVec_transpose_col_of_spectral {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    {Q : Matrix.specialOrthogonalGroup (Fin n) ℝ} {d : Fin n → ℝ}
    (hspec : A = Q.1ᵀ * Matrix.diagonal d * Q.1) (i : Fin n) :
    A *ᵥ Q.1ᵀ.col i = d i • Q.1ᵀ.col i := by
  have hQQ : Q.1 * Q.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp Q.2.1
  rw [← Matrix.mulVec_single_one Q.1ᵀ i, hspec, ← Matrix.mulVec_mulVec,
    Matrix.mulVec_mulVec _ Q.1 Q.1ᵀ, hQQ, Matrix.one_mulVec, ← Matrix.mulVec_mulVec,
    Matrix.diagonal_mulVec_single, mul_one,
    show Pi.single i (d i) = d i • Pi.single i (1 : ℝ) by ext j; simp [Pi.single_apply],
    Matrix.mulVec_smul]

/-- **Sign-orbit uniqueness of `Q_A ∈ SO(n)` for distinct eigenvalues**: if `A` has strictly
decreasing eigenvalues `λ₀ > ... > λ_{n-1}` and `Q₁, Q₂ ∈ SO(n)` both satisfy
`Q₁ᵀ Λ Q₁ = A = Q₂ᵀ Λ Q₂`, then `Q₂ = S * Q₁` for a unique `S ∈ evenSignDiagGroup n` (specifically
`S = Q₂ * Q₁⁻¹`). -/
theorem eq_mul_evenSignDiagGroup_of_spectral_eq {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hstrict : StrictAnti hA.eigenvalues₀)
    {Q₁ Q₂ : Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (h₁ : A = Q₁.1ᵀ * Matrix.diagonal (orderedEigenvalues hA) * Q₁.1)
    (h₂ : A = Q₂.1ᵀ * Matrix.diagonal (orderedEigenvalues hA) * Q₂.1) :
    Q₂ * Q₁⁻¹ ∈ evenSignDiagGroup n := by
  have hQ₁_orth : Q₁.1 * Q₁.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp Q₁.2.1
  have hQ₁_orth' : Q₁.1ᵀ * Q₁.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp Q₁.2.1
  have hQ₂_orth : Q₂.1 * Q₂.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp Q₂.2.1
  let R : Matrix (Fin n) (Fin n) ℝ := Q₂.1 * Q₁.1ᵀ
  have hcomm : R * Matrix.diagonal (orderedEigenvalues hA) =
      Matrix.diagonal (orderedEigenvalues hA) * R := by
    have heq : Q₁.1ᵀ * Matrix.diagonal (orderedEigenvalues hA) * Q₁.1 =
        Q₂.1ᵀ * Matrix.diagonal (orderedEigenvalues hA) * Q₂.1 := h₁.symm.trans h₂
    calc
      R * Matrix.diagonal (orderedEigenvalues hA)
          = Q₂.1 * (Q₁.1ᵀ * Matrix.diagonal (orderedEigenvalues hA) * Q₁.1) * Q₁.1ᵀ := by
          simp only [R, Matrix.mul_assoc, hQ₁_orth, Matrix.mul_one]
      _ = Q₂.1 * (Q₂.1ᵀ * Matrix.diagonal (orderedEigenvalues hA) * Q₂.1) * Q₁.1ᵀ := by rw [heq]
      _ = (Q₂.1 * Q₂.1ᵀ) * Matrix.diagonal (orderedEigenvalues hA) * (Q₂.1 * Q₁.1ᵀ) := by
          simp only [Matrix.mul_assoc]
      _ = Matrix.diagonal (orderedEigenvalues hA) * R := by rw [hQ₂_orth, Matrix.one_mul]
  have hstrict' : StrictAnti (orderedEigenvalues hA) :=
    (strictAnti_orderedEigenvalues_iff hA).mpr hstrict
  have hR_diag : R.IsDiag := fun i j hij ↦ by
    have hentry := congrFun (congrFun hcomm i) j
    simp only [Matrix.mul_diagonal, Matrix.diagonal_mul] at hentry
    have hne : orderedEigenvalues hA j ≠ orderedEigenvalues hA i := hstrict'.injective.ne hij.symm
    exact (mul_eq_zero.mp (by linarith : R i j * (orderedEigenvalues hA j - orderedEigenvalues hA i)
      = 0)).resolve_right (sub_ne_zero.mpr hne)
  have hR_orth : R * Rᵀ = 1 := by
    calc
      R * Rᵀ = (Q₂.1 * Q₁.1ᵀ) * (Q₁.1 * Q₂.1ᵀ) := by
        simp only [R, Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = Q₂.1 * (Q₁.1ᵀ * Q₁.1) * Q₂.1ᵀ := by simp only [Matrix.mul_assoc]
      _ = 1 := by rw [hQ₁_orth', Matrix.mul_one, hQ₂_orth]
  have hS_diag : (Q₂ * Q₁⁻¹).1 = Matrix.diagonal R.diag := hR_diag.diagonal_diag.symm
  refine (mem_evenSignDiagGroup_iff (Q₂ * Q₁⁻¹)).mpr ⟨R.diag, fun i ↦ ?_, hS_diag⟩
  have hii := congrFun (congrFun hR_orth i) i
  rw [← hR_diag.diagonal_diag, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal,
    Matrix.diagonal_apply_eq, Matrix.one_apply_eq] at hii
  exact mul_self_eq_one_iff.mp hii

/-- Canonical `SO(n)` spectral rotation matrix chosen from `exists_specialOrthogonal_spectral`
for a real symmetric matrix `A`. -/
def chosenSpectralRot {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    Matrix.specialOrthogonalGroup (Fin n) ℝ :=
  Classical.choose (exists_specialOrthogonal_spectral hA)

/-- Spec identity for `chosenSpectralRot`. -/
theorem chosenSpectralRot_spec {n : ℕ} {A : Matrix (Fin n) (Fin n) ℝ} (hA : A.IsHermitian) :
    A = (chosenSpectralRot hA).1ᵀ * Matrix.diagonal (orderedEigenvalues hA) *
      (chosenSpectralRot hA).1 :=
  Classical.choose_spec (exists_specialOrthogonal_spectral hA)

/-- Well-defined product distance on real symmetric `n × n` matrices with strictly decreasing
eigenvalues, taking the minimum over `evenSignDiagGroup n` of the rotation distance `d₂` on
`SO(n)` and combining it in `ℓ²` with `d₁` on ordered eigenvalue matrices. -/
def distinctSymmProdDist {n : ℕ}
    (d₁ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ)
    (d₂ : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ)
    (A B : { M : Matrix (Fin n) (Fin n) ℝ // HasStrictDecrEigenvalues M }) : ℝ :=
  prodDist d₁ (minSignRotDist d₂)
    (Matrix.diagonal (orderedEigenvalues A.2.choose), chosenSpectralRot A.2.choose)
    (Matrix.diagonal (orderedEigenvalues B.2.choose), chosenSpectralRot B.2.choose)

/-- Independence of `distinctSymmProdDist` from the choice of diagonalizing `SO(n)` matrices:
any `QA, QB ∈ SO(n)` diagonalizing `A` and `B` with decreasing eigenvalues give the exact same
distance when `d₂` is left-invariant on `SO(n)`. -/
theorem distinctSymmProdDist_eq_of_spectral {n : ℕ}
    {d₁ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {d₂ : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ}
    (hl : ∀ U P Q, d₂ (U * P) (U * Q) = d₂ P Q)
    {A B : { M : Matrix (Fin n) (Fin n) ℝ // HasStrictDecrEigenvalues M }}
    {hA : A.1.IsHermitian} {hB : B.1.IsHermitian}
    {QA QB : Matrix.specialOrthogonalGroup (Fin n) ℝ}
    (hQA : A.1 = QA.1ᵀ * Matrix.diagonal (orderedEigenvalues hA) * QA.1)
    (hQB : B.1 = QB.1ᵀ * Matrix.diagonal (orderedEigenvalues hB) * QB.1) :
    distinctSymmProdDist d₁ d₂ A B =
      prodDist d₁ (minSignRotDist d₂)
        (Matrix.diagonal (orderedEigenvalues hA), QA)
        (Matrix.diagonal (orderedEigenvalues hB), QB) := by
  let hA₀ := A.2.choose
  let hB₀ := B.2.choose
  have heigA : orderedEigenvalues hA₀ = orderedEigenvalues hA := rfl
  have heigB : orderedEigenvalues hB₀ = orderedEigenvalues hB := rfl
  have hstrictA : StrictAnti hA₀.eigenvalues₀ := A.2.choose_spec
  have hstrictB : StrictAnti hB₀.eigenvalues₀ := B.2.choose_spec
  let SA : evenSignDiagGroup n :=
    ⟨QA * (chosenSpectralRot hA₀)⁻¹,
      eq_mul_evenSignDiagGroup_of_spectral_eq hA₀ hstrictA (chosenSpectralRot_spec hA₀)
        (by simpa [heigA] using hQA)⟩
  let SB : evenSignDiagGroup n :=
    ⟨QB * (chosenSpectralRot hB₀)⁻¹,
      eq_mul_evenSignDiagGroup_of_spectral_eq hB₀ hstrictB (chosenSpectralRot_spec hB₀)
        (by simpa [heigB] using hQB)⟩
  have hQA_eq : QA = SA.1 * chosenSpectralRot hA₀ := by
    change QA = (QA * (chosenSpectralRot hA₀)⁻¹) * chosenSpectralRot hA₀
    rw [mul_assoc, inv_mul_cancel, mul_one]
  have hQB_eq : QB = SB.1 * chosenSpectralRot hB₀ := by
    change QB = (QB * (chosenSpectralRot hB₀)⁻¹) * chosenSpectralRot hB₀
    rw [mul_assoc, inv_mul_cancel, mul_one]
  rw [distinctSymmProdDist, prodDist_def, prodDist_def]
  simp only [heigA, heigB, hQA_eq, hQB_eq, minSignRotDist_mul_left hl, minSignRotDist_mul_right]

/-- Self-distance vanishes for `distinctSymmProdDist`. -/
theorem distinctSymmProdDist_self {n : ℕ}
    {d₁ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {d₂ : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ}
    (h₁ : ∀ x, d₁ x x = 0) (h₂ : ∀ Q, d₂ Q Q = 0) (hn₂ : ∀ P Q, 0 ≤ d₂ P Q)
    (A : { M : Matrix (Fin n) (Fin n) ℝ // HasStrictDecrEigenvalues M }) :
    distinctSymmProdDist d₁ d₂ A A = 0 :=
  prodDist_self h₁ (fun Q ↦ by simpa using minSignRotDist_self_orbit h₂ hn₂ Q 1) _

/-- Strict positivity of `distinctSymmProdDist` for distinct symmetric matrices with strictly
decreasing eigenvalues. -/
theorem distinctSymmProdDist_pos_of_ne {n : ℕ}
    {d₁ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {d₂ : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ}
    (h₁ : ∀ {x y}, x ≠ y → 0 < d₁ x y) (h₂ : ∀ {P Q}, P ≠ Q → 0 < d₂ P Q)
    {A B : { M : Matrix (Fin n) (Fin n) ℝ // HasStrictDecrEigenvalues M }}
    (hne : A ≠ B) :
    0 < distinctSymmProdDist d₁ d₂ A B := by
  rw [distinctSymmProdDist, prodDist_def, Real.sqrt_pos]
  let hA := A.2.choose
  let hB := B.2.choose
  by_cases hlam : Matrix.diagonal (orderedEigenvalues hA) =
      Matrix.diagonal (orderedEigenvalues hB)
  · refine add_pos_of_nonneg_of_pos (sq_nonneg _) (sq_pos_of_pos ?_)
    refine minSignRotDist_pos_of_not_orbit h₂ fun S hQ ↦ hne (Subtype.ext ?_)
    have hspecA := chosenSpectralRot_spec hA
    have hspecB := chosenSpectralRot_spec hB
    have hQ' : chosenSpectralRot hA = S.1 * chosenSpectralRot hB := hQ
    have hS_symm : S.1.1ᵀ * Matrix.diagonal (orderedEigenvalues hB) * S.1.1 =
        Matrix.diagonal (orderedEigenvalues hB) := by
      rcases (mem_evenSignDiagGroup_iff S.1).mp S.2 with ⟨s, hs, hSd⟩
      rw [hSd, Matrix.diagonal_transpose]
      ext i j
      rcases eq_or_ne i j with rfl | hij
      · rcases hs i with h | h <;> simp [h]
      · simp [hij]
    calc
      A.1 = (chosenSpectralRot hA).1ᵀ * Matrix.diagonal (orderedEigenvalues hA) *
          (chosenSpectralRot hA).1 := hspecA
      _ = (S.1 * chosenSpectralRot hB).1ᵀ * Matrix.diagonal (orderedEigenvalues hB) *
          (S.1 * chosenSpectralRot hB).1 := by rw [hQ', hlam]
      _ = (chosenSpectralRot hB).1ᵀ *
          (S.1.1ᵀ * Matrix.diagonal (orderedEigenvalues hB) * S.1.1) *
          (chosenSpectralRot hB).1 := by
          simp only [Submonoid.coe_mul, Matrix.transpose_mul, Matrix.mul_assoc]
      _ = B.1 := by rw [hS_symm, ← hspecB]
  · exact add_pos_of_pos_of_nonneg (sq_pos_of_pos (h₁ hlam)) (sq_nonneg _)

/-- Symmetry of `distinctSymmProdDist` when `d₁` and `d₂` are symmetric and `d₂` is
left-invariant on `SO(n)`. -/
theorem distinctSymmProdDist_comm {n : ℕ}
    {d₁ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {d₂ : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ}
    (hc₁ : ∀ x y, d₁ x y = d₁ y x) (hc₂ : ∀ P Q, d₂ P Q = d₂ Q P)
    (hl₂ : ∀ U P Q, d₂ (U * P) (U * Q) = d₂ P Q)
    (A B : { M : Matrix (Fin n) (Fin n) ℝ // HasStrictDecrEigenvalues M }) :
    distinctSymmProdDist d₁ d₂ A B = distinctSymmProdDist d₁ d₂ B A :=
  prodDist_comm hc₁ (minSignRotDist_comm hc₂ hl₂) _ _

/-- Triangle inequality for `distinctSymmProdDist`. -/
theorem distinctSymmProdDist_triangle {n : ℕ}
    {d₁ : Matrix (Fin n) (Fin n) ℝ → Matrix (Fin n) (Fin n) ℝ → ℝ}
    {d₂ : Matrix.specialOrthogonalGroup (Fin n) ℝ →
      Matrix.specialOrthogonalGroup (Fin n) ℝ → ℝ}
    (hn₁ : ∀ x y, 0 ≤ d₁ x y) (hn₂ : ∀ P Q, 0 ≤ d₂ P Q)
    (ht₁ : ∀ x y z, d₁ x z ≤ d₁ x y + d₁ y z)
    (ht₂ : ∀ P Q R, d₂ P R ≤ d₂ P Q + d₂ Q R)
    (hl₂ : ∀ U P Q, d₂ (U * P) (U * Q) = d₂ P Q)
    (A B C : { M : Matrix (Fin n) (Fin n) ℝ // HasStrictDecrEigenvalues M }) :
    distinctSymmProdDist d₁ d₂ A C ≤
      distinctSymmProdDist d₁ d₂ A B + distinctSymmProdDist d₁ d₂ B C :=
  prodDist_triangle hn₁ (minSignRotDist_nonneg hn₂) ht₁ (minSignRotDist_triangle ht₂ hl₂) _ _ _

/-- **`O(n)`-orbit classification by eigenvalues**: two real symmetric `n × n` matrices are
conjugate by an orthogonal matrix (`Q * A * Qᵀ = B` with `Q ∈ O(n)`) if and only if they have
the same ordered eigenvalues `hA.eigenvalues₀ = hB.eigenvalues₀`. -/
theorem exists_orthogonal_conj_eq_iff_eigenvalues₀_eq {n : ℕ} {A B : Matrix (Fin n) (Fin n) ℝ}
    (hA : A.IsHermitian) (hB : B.IsHermitian) :
    (∃ Q ∈ Matrix.orthogonalGroup (Fin n) ℝ, Q * A * Qᵀ = B) ↔
      hA.eigenvalues₀ = hB.eigenvalues₀ := by
  constructor
  · rintro ⟨Q, hQ, hQAB⟩
    have hQtQ : Qᵀ * Q = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp hQ
    have hchar : B.charpoly = A.charpoly := by
      rw [← hQAB, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQtQ, Matrix.one_mul]
    have hsort : List.ofFn hB.eigenvalues₀ = List.ofFn hA.eigenvalues₀ := by
      rw [← hB.sort_roots_charpoly_eq_eigenvalues₀, ← hA.sort_roots_charpoly_eq_eigenvalues₀,
        hchar]
    exact (List.ofFn_inj.mp hsort).symm
  · intro heig
    obtain ⟨QA, hQA⟩ := exists_specialOrthogonal_spectral hA
    obtain ⟨QB, hQB⟩ := exists_specialOrthogonal_spectral hB
    let Q : Matrix (Fin n) (Fin n) ℝ := QB.1ᵀ * QA.1
    have hQ : Q ∈ Matrix.orthogonalGroup (Fin n) ℝ := by
      have hQBt : QB.1ᵀ ∈ Matrix.orthogonalGroup (Fin n) ℝ :=
        (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mpr (by
          rw [Matrix.transpose_transpose]
          exact (Matrix.mem_orthogonalGroup_iff' (Fin n) ℝ).mp QB.2.1)
      exact Submonoid.mul_mem _ hQBt QA.2.1
    refine ⟨Q, hQ, ?_⟩
    have hQAA : QA.1 * QA.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin n) ℝ).mp QA.2.1
    have heig' : orderedEigenvalues hA = orderedEigenvalues hB := by
      ext i
      simp [orderedEigenvalues, heig]
    have hLHS : Q * A * Qᵀ =
        (QB.1ᵀ * QA.1) * (QA.1ᵀ * Matrix.diagonal (orderedEigenvalues hA) * QA.1) *
          (QA.1ᵀ * QB.1) := by
      conv_lhs => rw [hQA]
      simp only [Q, Matrix.transpose_mul, Matrix.transpose_transpose]
    calc
      Q * A * Qᵀ = (QB.1ᵀ * QA.1) * (QA.1ᵀ * Matrix.diagonal (orderedEigenvalues hA) * QA.1) *
          (QA.1ᵀ * QB.1) := hLHS
      _ = QB.1ᵀ * ((QA.1 * QA.1ᵀ) * Matrix.diagonal (orderedEigenvalues hA) * (QA.1 * QA.1ᵀ)) *
          QB.1 := by simp only [Matrix.mul_assoc]
      _ = QB.1ᵀ * Matrix.diagonal (orderedEigenvalues hB) * QB.1 := by
        rw [hQAA, Matrix.one_mul, Matrix.mul_one, heig']
      _ = B := hQB.symm

/-! ### Appendix A: Explicit `3 × 3` symmetric eigenvalues and erratum witnesses -/

/-- Mean trace parameter `m = tr(A) / 3` for a `3 × 3` matrix `A`. -/
def cardanoMean (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  A.trace / 3

/-- Unfolding equation for `cardanoMean`. -/
theorem cardanoMean_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    cardanoMean A = A.trace / 3 :=
  (rfl)

/-- Half-squared deviatoric Frobenius parameter `p = ‖dev(A)‖^2 / 6` for a `3 × 3` matrix `A`. -/
def cardanoP (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  ‖deviatoric3 A‖ ^ 2 / 6

/-- Unfolding equation for `cardanoP`. -/
theorem cardanoP_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    cardanoP A = ‖deviatoric3 A‖ ^ 2 / 6 :=
  (rfl)

/-- Half-determinant parameter `q = det(dev(A)) / 2` for a `3 × 3` matrix `A`. -/
def cardanoQ (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  (deviatoric3 A).det / 2

/-- Unfolding equation for `cardanoQ`. -/
theorem cardanoQ_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    cardanoQ A = (deviatoric3 A).det / 2 :=
  (rfl)

/-- Cardano–Smith angle `φ = arccos(q / p^(3/2)) / 3 ∈ [0, π/3]` (returning `0` when `p = 0`). -/
def cardanoPhi (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  if cardanoP A = 0 then 0 else Real.arccos (cardanoQ A / (Real.sqrt (cardanoP A)) ^ 3) / 3

/-- Unfolding equation for `cardanoPhi`. -/
theorem cardanoPhi_def (A : Matrix (Fin 3) (Fin 3) ℝ) :
    cardanoPhi A =
      if cardanoP A = 0 then 0 else Real.arccos (cardanoQ A / (Real.sqrt (cardanoP A)) ^ 3) / 3 :=
  (rfl)

/-- Explicit Cardano–Smith largest eigenvalue formula `λ₀ = m + 2 √p cos φ`. -/
def cardanoEig₁ (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  cardanoMean A + 2 * Real.sqrt (cardanoP A) * Real.cos (cardanoPhi A)

/-- Explicit Cardano–Smith middle eigenvalue formula
`λ₁ = m - √p (cos φ - √3 sin φ) = m + 2 √p cos(φ - 2π/3)`. -/
def cardanoEig₂ (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  cardanoMean A - Real.sqrt (cardanoP A) *
    (Real.cos (cardanoPhi A) - Real.sqrt 3 * Real.sin (cardanoPhi A))

/-- Explicit Cardano–Smith smallest eigenvalue formula
`λ₂ = m - √p (cos φ + √3 sin φ) = m + 2 √p cos(φ + 2π/3)`. -/
def cardanoEig₃ (A : Matrix (Fin 3) (Fin 3) ℝ) : ℝ :=
  cardanoMean A - Real.sqrt (cardanoP A) *
    (Real.cos (cardanoPhi A) + Real.sqrt 3 * Real.sin (cardanoPhi A))

private lemma eq_of_sorted3_of_multiset_eq {a₀ a₁ a₂ b₀ b₁ b₂ : ℝ}
    (ha : a₂ ≤ a₁ ∧ a₁ ≤ a₀) (hb : b₂ ≤ b₁ ∧ b₁ ≤ b₀)
    (hm : Multiset.ofList [a₀, a₁, a₂] = Multiset.ofList [b₀, b₁, b₂]) :
    a₀ = b₀ ∧ a₁ = b₁ ∧ a₂ = b₂ := by
  have ha0_mem : a₀ ∈ Multiset.ofList [b₀, b₁, b₂] := by rw [← hm]; simp
  have hb0_mem : b₀ ∈ Multiset.ofList [a₀, a₁, a₂] := by rw [hm]; simp
  have ha2_mem : a₂ ∈ Multiset.ofList [b₀, b₁, b₂] := by rw [← hm]; simp
  have hb2_mem : b₂ ∈ Multiset.ofList [a₀, a₁, a₂] := by rw [hm]; simp
  simp only [Multiset.mem_coe, List.mem_cons, List.not_mem_nil, or_false]
    at ha0_mem hb0_mem ha2_mem hb2_mem
  have h0 : a₀ = b₀ := le_antisymm
    (by rcases ha0_mem with rfl | rfl | rfl <;> linarith [hb.1, hb.2])
    (by rcases hb0_mem with rfl | rfl | rfl <;> linarith [ha.1, ha.2])
  have h2 : a₂ = b₂ := le_antisymm
    (by rcases hb2_mem with rfl | rfl | rfl <;> linarith [ha.1, ha.2])
    (by rcases ha2_mem with rfl | rfl | rfl <;> linarith [hb.1, hb.2])
  have hsum := congrArg Multiset.sum hm
  simp only [Multiset.sum_coe, List.sum_cons, List.sum_nil] at hsum
  exact ⟨h0, by linarith, h2⟩

private lemma sum_orderedEigenvalues_fin_three {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsHermitian) :
    orderedEigenvalues hA 0 + orderedEigenvalues hA 1 + orderedEigenvalues hA 2 = A.trace := by
  obtain ⟨Q, hQ⟩ := exists_specialOrthogonal_spectral hA
  have hQQt : Q.1 * Q.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp Q.2.1
  have htr : A.trace = (Matrix.diagonal (orderedEigenvalues hA)).trace := by
    conv_lhs => rw [hQ]
    rw [Matrix.trace_mul_comm, ← Matrix.mul_assoc, hQQt, Matrix.one_mul]
  rw [htr, Matrix.trace_diagonal, Fin.sum_univ_three]

private lemma cardanoP_nonneg (A : Matrix (Fin 3) (Fin 3) ℝ) : 0 ≤ cardanoP A := by
  rw [cardanoP_def]; positivity

private lemma cardanoP_eq_of_isHermitian {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) :
    let hD := IsHermitian.deviatoric3 hA
    cardanoP A = (orderedEigenvalues hD 0 ^ 2 + orderedEigenvalues hD 1 ^ 2 +
      orderedEigenvalues hD 2 ^ 2) / 6 := by
  intro hD
  let e : Fin 3 ≃ Fin (Fintype.card (Fin 3)) := (Fin.castOrderIso (Fintype.card_fin 3).symm).toEquiv
  have hsum : (∑ j : Fin 3, orderedEigenvalues hD j ^ 2) = ∑ i, hD.eigenvalues₀ i ^ 2 :=
    Fintype.sum_equiv e (fun j ↦ orderedEigenvalues hD j ^ 2) (fun i ↦ hD.eigenvalues₀ i ^ 2)
      fun _ ↦ rfl
  rw [cardanoP_def, frobenius_norm_sq_eq_sum_eigenvalues₀_sq hD, ← hsum, Fin.sum_univ_three]

private lemma cardanoQ_eq_of_isHermitian {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) :
    let hD := IsHermitian.deviatoric3 hA
    cardanoQ A = (orderedEigenvalues hD 0 * orderedEigenvalues hD 1 *
      orderedEigenvalues hD 2) / 2 := by
  intro hD
  obtain ⟨Q, hQ⟩ := exists_specialOrthogonal_spectral hD
  have hdetQ : Q.1.det = 1 := (Matrix.mem_specialOrthogonalGroup_iff.mp Q.2).2
  have hdet : (deviatoric3 A).det =
      orderedEigenvalues hD 0 * orderedEigenvalues hD 1 * orderedEigenvalues hD 2 := by
    conv_lhs => rw [hQ]
    rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_transpose, hdetQ, Matrix.det_diagonal,
      Fin.prod_univ_three]
    ring
  rw [cardanoQ_def, hdet]

/-- **Cardano cubic discriminant identity and nonnegativity `q^2 ≤ p^3`**: for every `3 × 3` real
symmetric matrix `A`, `p^3 - q^2 = (1/108) ((μ₀ - μ₁)(μ₁ - μ₂)(μ₀ - μ₂))^2 ≥ 0`, where
`μ₀ ≥ μ₁ ≥ μ₂` are the eigenvalues of `dev(A)`. -/
theorem cardanoQ_sq_le_cardanoP_cube {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) :
    cardanoQ A ^ 2 ≤ cardanoP A ^ 3 := by
  let hD := IsHermitian.deviatoric3 hA
  let x := orderedEigenvalues hD 0
  let y := orderedEigenvalues hD 1
  let z := orderedEigenvalues hD 2
  have hsum : x + y + z = 0 := by
    have htr := sum_orderedEigenvalues_fin_three hD
    rwa [trace_deviatoric3] at htr
  have hz : z = -(x + y) := by linarith
  have hp : cardanoP A = (x ^ 2 + y ^ 2 + z ^ 2) / 6 := cardanoP_eq_of_isHermitian hA
  have hq : cardanoQ A = (x * y * z) / 2 := cardanoQ_eq_of_isHermitian hA
  have hdiff : cardanoP A ^ 3 - cardanoQ A ^ 2 =
      ((x - y) * (y - z) * (x - z)) ^ 2 / 108 := by rw [hp, hq, hz]; ring
  linarith [show 0 ≤ ((x - y) * (y - z) * (x - z)) ^ 2 / 108 by positivity]

/-- For `A : Matrix (Fin 3) (Fin 3) ℝ` symmetric, `cardanoPhi A ∈ [0, π/3]`. -/
theorem cardanoPhi_mem_Icc (A : Matrix (Fin 3) (Fin 3) ℝ) :
    cardanoPhi A ∈ Set.Icc 0 (Real.pi / 3) := by
  rw [cardanoPhi_def]
  split_ifs
  · exact ⟨le_rfl, by positivity⟩
  · exact ⟨by linarith [Real.arccos_nonneg (cardanoQ A / (Real.sqrt (cardanoP A)) ^ 3)],
      by linarith [Real.arccos_le_pi (cardanoQ A / (Real.sqrt (cardanoP A)) ^ 3)]⟩

/-- **Repaired Cardano–Smith explicit eigenvalue formulas**: for every `3 × 3` real symmetric matrix
`A` (`hA : A.IsHermitian`), the three ordered eigenvalues `hA.eigenvalues₀ 0 ≥ hA.eigenvalues₀ 1 ≥
hA.eigenvalues₀ 2` match `cardanoEig₁ A`, `cardanoEig₂ A`, and `cardanoEig₃ A` verbatim. -/
theorem cardano_eigenvalues₀ {A : Matrix (Fin 3) (Fin 3) ℝ} (hA : A.IsHermitian) :
    hA.eigenvalues₀ 0 = cardanoEig₁ A ∧
      hA.eigenvalues₀ 1 = cardanoEig₂ A ∧
      hA.eigenvalues₀ 2 = cardanoEig₃ A := by
  let hD := IsHermitian.deviatoric3 hA
  let m := cardanoMean A
  let p := cardanoP A
  let q := cardanoQ A
  let φ := cardanoPhi A
  have hAeig := orderedEigenvalues_fin_three_apply hA
  have hantiA : orderedEigenvalues hA 2 ≤ orderedEigenvalues hA 1 ∧
      orderedEigenvalues hA 1 ≤ orderedEigenvalues hA 0 :=
    ⟨orderedEigenvalues_antitone hA (by decide), orderedEigenvalues_antitone hA (by decide)⟩
  have hantiD : orderedEigenvalues hD 2 ≤ orderedEigenvalues hD 1 ∧
      orderedEigenvalues hD 1 ≤ orderedEigenvalues hD 0 :=
    ⟨orderedEigenvalues_antitone hD (by decide), orderedEigenvalues_antitone hD (by decide)⟩
  have hD_eig : orderedEigenvalues hD 0 = orderedEigenvalues hA 0 - m ∧
      orderedEigenvalues hD 1 = orderedEigenvalues hA 1 - m ∧
      orderedEigenvalues hD 2 = orderedEigenvalues hA 2 - m := by
    obtain ⟨Q, hQ⟩ := exists_specialOrthogonal_spectral hA
    have hQtQ : Q.1ᵀ * Q.1 = 1 := (Matrix.mem_orthogonalGroup_iff' (Fin 3) ℝ).mp Q.2.1
    have hQQt : Q.1 * Q.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp Q.2.1
    have hdev_spec : deviatoric3 A =
        Q.1ᵀ * Matrix.diagonal (fun j : Fin 3 ↦ orderedEigenvalues hA j - m) * Q.1 := by
      have hm1 : (m • (1 : Matrix (Fin 3) (Fin 3) ℝ)) =
          Q.1ᵀ * Matrix.diagonal (fun _ : Fin 3 ↦ m) * Q.1 := by
        have hdm : Matrix.diagonal (fun _ : Fin 3 ↦ m) = m • (1 : Matrix (Fin 3) (Fin 3) ℝ) := by
          ext r c; by_cases hrc : r = c <;> simp [hrc]
        rw [hdm, Matrix.mul_smul, Matrix.smul_mul, Matrix.mul_one, hQtQ]
      have hdiag_sub : Matrix.diagonal (fun j : Fin 3 ↦ orderedEigenvalues hA j - m) =
          Matrix.diagonal (orderedEigenvalues hA) - Matrix.diagonal (fun _ : Fin 3 ↦ m) := by
        ext r c; by_cases hrc : r = c <;> simp [hrc]
      rw [deviatoric3_def]
      change A - m • 1 = _
      conv_lhs => rw [hQ, hm1]
      rw [hdiag_sub, Matrix.mul_sub, Matrix.sub_mul]
    have hchar1 : (deviatoric3 A).charpoly =
        (Matrix.diagonal (fun j : Fin 3 ↦ orderedEigenvalues hA j - m)).charpoly := by
      rw [hdev_spec, Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQQt, Matrix.one_mul]
    obtain ⟨QD, hQD⟩ := exists_specialOrthogonal_spectral hD
    have hQDD : QD.1 * QD.1ᵀ = 1 := (Matrix.mem_orthogonalGroup_iff (Fin 3) ℝ).mp QD.2.1
    have hchar2 : (deviatoric3 A).charpoly =
        (Matrix.diagonal (orderedEigenvalues hD)).charpoly := by
      conv_lhs => rw [hQD]
      rw [Matrix.charpoly_mul_comm, ← Matrix.mul_assoc, hQDD, Matrix.one_mul]
    have hpoly_eq :
        (([orderedEigenvalues hD 0, orderedEigenvalues hD 1, orderedEigenvalues hD 2] : List ℝ).map
          fun t ↦ Polynomial.X - Polynomial.C t).prod =
        (([orderedEigenvalues hA 0 - m, orderedEigenvalues hA 1 - m,
            orderedEigenvalues hA 2 - m] : List ℝ).map
          fun t ↦ Polynomial.X - Polynomial.C t).prod := by
      have hp1 : (Matrix.diagonal (orderedEigenvalues hD)).charpoly =
          (([orderedEigenvalues hD 0, orderedEigenvalues hD 1,
              orderedEigenvalues hD 2] : List ℝ).map
            fun t ↦ Polynomial.X - Polynomial.C t).prod := by
        rw [Matrix.charpoly_diagonal, Fin.prod_univ_three]; simp [mul_assoc]
      have hp2 : (Matrix.diagonal (fun j : Fin 3 ↦ orderedEigenvalues hA j - m)).charpoly =
          (([orderedEigenvalues hA 0 - m, orderedEigenvalues hA 1 - m,
              orderedEigenvalues hA 2 - m] : List ℝ).map
            fun t ↦ Polynomial.X - Polynomial.C t).prod := by
        rw [Matrix.charpoly_diagonal, Fin.prod_univ_three]; simp [mul_assoc]
      exact hp1.symm.trans (hchar2.symm.trans (hchar1.trans hp2))
    have hmult : Multiset.ofList
        [orderedEigenvalues hD 0, orderedEigenvalues hD 1, orderedEigenvalues hD 2] =
        Multiset.ofList
          [orderedEigenvalues hA 0 - m, orderedEigenvalues hA 1 - m,
            orderedEigenvalues hA 2 - m] := by
      have hr := congrArg Polynomial.roots hpoly_eq
      simpa only [← Multiset.map_coe, ← Multiset.prod_coe,
        Polynomial.roots_multiset_prod_X_sub_C] using hr
    exact eq_of_sorted3_of_multiset_eq hantiD
      ⟨sub_le_sub_right hantiA.1 m, sub_le_sub_right hantiA.2 m⟩ hmult
  have hsumD : orderedEigenvalues hD 0 + orderedEigenvalues hD 1 + orderedEigenvalues hD 2 = 0 := by
    have htr := sum_orderedEigenvalues_fin_three hD
    rwa [trace_deviatoric3] at htr
  have hp_nonneg : 0 ≤ p := cardanoP_nonneg A
  rw [← hAeig.1, ← hAeig.2.1, ← hAeig.2.2]
  by_cases hp0 : p = 0
  · have hD0 : orderedEigenvalues hD 0 = 0 ∧ orderedEigenvalues hD 1 = 0 ∧
        orderedEigenvalues hD 2 = 0 := by
      have hp_eq := cardanoP_eq_of_isHermitian hA
      rw [show cardanoP A = p from rfl, hp0] at hp_eq
      refine ⟨?_, ?_, ?_⟩ <;>
        nlinarith [sq_nonneg (orderedEigenvalues hD 0), sq_nonneg (orderedEigenvalues hD 1),
          sq_nonneg (orderedEigenvalues hD 2)]
    have hphi : φ = 0 := by simp [φ, cardanoPhi_def, show cardanoP A = p from rfl, hp0]
    simp only [cardanoEig₁, cardanoEig₂, cardanoEig₃, show cardanoPhi A = φ from rfl, hphi,
      show cardanoP A = p from rfl, show cardanoMean A = m from rfl, hp0, Real.sqrt_zero,
      mul_zero, zero_mul, add_zero, sub_zero]
    exact ⟨by linarith [hD_eig.1, hD0.1], by linarith [hD_eig.2.1, hD0.2.1],
      by linarith [hD_eig.2.2, hD0.2.2]⟩
  · have hp_pos : 0 < p := lt_of_le_of_ne hp_nonneg (Ne.symm hp0)
    have hsqrt_p : 0 < Real.sqrt p := Real.sqrt_pos.mpr hp_pos
    have hcos3 : Real.cos (3 * φ) = q / (Real.sqrt p) ^ 3 := by
      have hphi_eq : 3 * φ = Real.arccos (q / (Real.sqrt p) ^ 3) := by
        dsimp [φ]
        rw [cardanoPhi_def, show cardanoP A = p from rfl, show cardanoQ A = q from rfl]
        simp only [hp0, ↓reduceIte]; ring
      have hbd : q / (Real.sqrt p) ^ 3 ∈ Set.Icc (-1 : ℝ) 1 := by
        have hq2 : q ^ 2 ≤ p ^ 3 := cardanoQ_sq_le_cardanoP_cube hA
        have hsq_p3 : ((Real.sqrt p) ^ 3) ^ 2 = p ^ 3 := by
          rw [← pow_mul, mul_comm 3 2, pow_mul, Real.sq_sqrt hp_nonneg]
        have habs : |q| ≤ (Real.sqrt p) ^ 3 := by
          rw [← Real.sqrt_sq_eq_abs, ← Real.sqrt_sq (by positivity : 0 ≤ (Real.sqrt p) ^ 3), hsq_p3]
          exact Real.sqrt_le_sqrt hq2
        rw [Set.mem_Icc, div_le_one (by positivity), le_div_iff₀ (by positivity), neg_one_mul]
        exact abs_le.mp habs
      rw [hphi_eq, Real.cos_arccos hbd.1 hbd.2]
    let r := Real.sqrt p
    let c₀ := 2 * r * Real.cos φ
    let c₁ := -r * (Real.cos φ - Real.sqrt 3 * Real.sin φ)
    let c₂ := -r * (Real.cos φ + Real.sqrt 3 * Real.sin φ)
    have hc_poly : ∀ t : ℝ, (t - c₀) * (t - c₁) * (t - c₂) = t ^ 3 - 3 * p * t - 2 * q := by
      intro t
      have hsin_sq : Real.sin φ ^ 2 = 1 - Real.cos φ ^ 2 := by
        linarith [Real.sin_sq_add_cos_sq φ]
      have hr2 : r ^ 2 = p := Real.sq_sqrt hp_nonneg
      have hcos3' : 4 * Real.cos φ ^ 3 - 3 * Real.cos φ = q / r ^ 3 := by
        rw [← hcos3, Real.cos_three_mul]
      have hq_eq : q = r ^ 3 * (4 * Real.cos φ ^ 3 - 3 * Real.cos φ) := by
        rw [hcos3', mul_div_cancel₀ _ (pow_ne_zero 3 hsqrt_p.ne')]
      have hs3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by positivity)
      calc
        (t - c₀) * (t - c₁) * (t - c₂)
            = t ^ 3 - r ^ 2 * (3 * Real.cos φ ^ 2 + Real.sqrt 3 ^ 2 * Real.sin φ ^ 2) * t -
                2 * r ^ 3 * (Real.cos φ * (Real.cos φ ^ 2 - Real.sqrt 3 ^ 2 * Real.sin φ ^ 2)) := by
              dsimp [c₀, c₁, c₂]; ring
        _ = t ^ 3 - 3 * r ^ 2 * (Real.cos φ ^ 2 + Real.sin φ ^ 2) * t -
                2 * r ^ 3 * (Real.cos φ * (Real.cos φ ^ 2 - 3 * Real.sin φ ^ 2)) := by
              rw [hs3]; ring
        _ = t ^ 3 - 3 * p * t - 2 * (r ^ 3 * (4 * Real.cos φ ^ 3 - 3 * Real.cos φ)) := by
              rw [Real.cos_sq_add_sin_sq, hsin_sq, hr2]; ring
        _ = t ^ 3 - 3 * p * t - 2 * q := by rw [← hq_eq]
    have hD_poly : ∀ t : ℝ,
        (t - orderedEigenvalues hD 0) * (t - orderedEigenvalues hD 1) *
            (t - orderedEigenvalues hD 2) = t ^ 3 - 3 * p * t - 2 * q := by
      intro t
      have hp_eq := cardanoP_eq_of_isHermitian hA
      have hq_eq := cardanoQ_eq_of_isHermitian hA
      have hz2 : orderedEigenvalues hD 2 = -(orderedEigenvalues hD 0 + orderedEigenvalues hD 1) :=
        by linarith
      rw [show cardanoP A = p from rfl] at hp_eq
      rw [show cardanoQ A = q from rfl] at hq_eq
      rw [hp_eq, hq_eq, hz2]; ring
    have hphi_mem := cardanoPhi_mem_Icc A
    have hsin_nonneg : 0 ≤ Real.sin φ :=
      Real.sin_nonneg_of_nonneg_of_le_pi hphi_mem.1 (by linarith [hphi_mem.2, Real.pi_pos])
    have hc_order : c₂ ≤ c₁ ∧ c₁ ≤ c₀ := by
      have hle1 : Real.sin φ ≤ Real.sqrt 3 * Real.cos φ := by
        have h1 : 0 ≤ Real.sin (Real.pi / 3 - φ) :=
          Real.sin_nonneg_of_nonneg_of_le_pi (by linarith [hphi_mem.2])
            (by linarith [hphi_mem.1, Real.pi_pos])
        rw [Real.sin_sub, Real.sin_pi_div_three, Real.cos_pi_div_three] at h1; linarith
      have hdiff1 : 0 ≤ c₁ - c₂ := by
        have : c₁ - c₂ = 2 * r * Real.sqrt 3 * Real.sin φ := by dsimp [c₁, c₂]; ring
        rw [this]; positivity
      have hdiff2 : 0 ≤ c₀ - c₁ := by
        have : c₀ - c₁ = r * (3 * Real.cos φ - Real.sqrt 3 * Real.sin φ) := by
          dsimp [c₀, c₁]; ring
        rw [this]
        have h3 : Real.sqrt 3 * Real.sin φ ≤ 3 * Real.cos φ := by
          calc
            Real.sqrt 3 * Real.sin φ ≤ Real.sqrt 3 * (Real.sqrt 3 * Real.cos φ) :=
              mul_le_mul_of_nonneg_left hle1 (by positivity)
            _ = 3 * Real.cos φ := by rw [← mul_assoc, Real.mul_self_sqrt (by positivity)]
        exact mul_nonneg hsqrt_p.le (sub_nonneg.mpr h3)
      exact ⟨sub_nonneg.mp hdiff1, sub_nonneg.mp hdiff2⟩
    have hprod_eq :
        (([c₀, c₁, c₂] : List ℝ).map fun t ↦ Polynomial.X - Polynomial.C t).prod =
          (([orderedEigenvalues hD 0, orderedEigenvalues hD 1,
              orderedEigenvalues hD 2] : List ℝ).map
            fun t ↦ Polynomial.X - Polynomial.C t).prod := by
      apply Polynomial.funext; intro t
      simp only [List.map_cons, List.map_nil, List.prod_cons, List.prod_nil, mul_one,
        Polynomial.eval_mul, Polynomial.eval_sub, Polynomial.eval_X, Polynomial.eval_C,
        ← mul_assoc]
      exact (hc_poly t).trans (hD_poly t).symm
    have hmult_eq : Multiset.ofList [c₀, c₁, c₂] =
        Multiset.ofList
          [orderedEigenvalues hD 0, orderedEigenvalues hD 1, orderedEigenvalues hD 2] := by
      have hr1 := congrArg Polynomial.roots hprod_eq
      simpa only [← Multiset.map_coe, ← Multiset.prod_coe,
        Polynomial.roots_multiset_prod_X_sub_C] using hr1
    have heq := eq_of_sorted3_of_multiset_eq hc_order hantiD hmult_eq
    simp only [cardanoEig₁, cardanoEig₂, cardanoEig₃, show cardanoMean A = m from rfl,
      show cardanoP A = p from rfl, show cardanoPhi A = φ from rfl]
    refine ⟨by linarith [hD_eig.1, heq.1], ?_, ?_⟩
    · have h1' : orderedEigenvalues hA 1 - m = c₁ := hD_eig.2.1.symm.trans heq.2.1.symm
      dsimp [c₁] at h1'; linarith
    · have h2' : orderedEigenvalues hA 2 - m = c₂ := hD_eig.2.2.symm.trans heq.2.2.symm
      dsimp [c₂] at h2'; linarith

/-- **Erratum witness 1 (Appendix A, line 1587)**: the paper writes `√(p² - q²) / q`, which takes
a negative radicand `p² - q² = -155 / 9 < 0` on the concrete `3 × 3` symmetric matrix
`A = diag(4, -1, -3)` with distinct eigenvalues `4 > -1 > -3`
(whereas `p³ - q² = 1225 / 27 ≥ 0`). -/
theorem cardano_discriminant_erratum_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![4, -1, -3]
    A.IsHermitian ∧
      cardanoP A ^ 2 - cardanoQ A ^ 2 = -(155 / 9 : ℝ) ∧
      cardanoP A ^ 2 - cardanoQ A ^ 2 < 0 ∧
      0 ≤ cardanoP A ^ 3 - cardanoQ A ^ 2 := by
  intro A
  have hA : A.IsHermitian := Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ rfl
  have htr : A.trace = 0 := by simp [A, Matrix.trace_diagonal, Fin.sum_univ_three]; norm_num
  have hdev : deviatoric3 A = A := by rw [deviatoric3_def, htr, zero_div, zero_smul, sub_zero]
  have hp : cardanoP A = 13 / 3 := by
    rw [cardanoP_def, hdev, frobenius_norm_sq_eq_sum_sq]; simp [A, Fin.sum_univ_three]; norm_num
  have hq : cardanoQ A = 6 := by
    rw [cardanoQ_def, hdev, Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
  refine ⟨hA, ?_, ?_, ?_⟩ <;> rw [hp, hq] <;> norm_num

/-- **Erratum witness 2 (Appendix A, line 1582)**: the paper's un-doubled expression
`m + √p cos φ` yields `3 / 2` on `A = diag(3, 0, -3)` (with distinct eigenvalues `3 > 0 > -3`),
which is not an eigenvalue of `A`, whereas `cardanoEig₁ A = m + 2 √p cos φ = 3` is exact. -/
theorem cardano_factor_two_erratum_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![3, 0, -3]
    let unDoubled : ℝ := cardanoMean A + Real.sqrt (cardanoP A) * Real.cos (cardanoPhi A)
    A.IsHermitian ∧
      unDoubled = 3 / 2 ∧
      ¬ A.charpoly.IsRoot unDoubled ∧
      cardanoEig₁ A = 3 ∧
      A.charpoly.IsRoot (cardanoEig₁ A) := by
  intro A unDoubled
  have hA : A.IsHermitian := Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ rfl
  have htr : A.trace = 0 := by simp [A, Matrix.trace_diagonal, Fin.sum_univ_three]
  have hdev : deviatoric3 A = A := by rw [deviatoric3_def, htr, zero_div, zero_smul, sub_zero]
  have hm : cardanoMean A = 0 := by rw [cardanoMean_def, htr, zero_div]
  have hp : cardanoP A = 3 := by
    rw [cardanoP_def, hdev, frobenius_norm_sq_eq_sum_sq]; simp [A, Fin.sum_univ_three]; norm_num
  have hq : cardanoQ A = 0 := by
    rw [cardanoQ_def, hdev, Matrix.det_diagonal, Fin.prod_univ_three]; norm_num
  have hphi : cardanoPhi A = Real.pi / 6 := by
    rw [cardanoPhi_def, hp, hq]
    have hne : (3 : ℝ) ≠ 0 := by norm_num
    simp only [hne, ↓reduceIte, zero_div, Real.arccos_zero]; ring
  have hcos : Real.cos (cardanoPhi A) = Real.sqrt 3 / 2 := by rw [hphi, Real.cos_pi_div_six]
  have hun : unDoubled = 3 / 2 := by
    dsimp [unDoubled]
    rw [hm, hp, hcos, zero_add, ← mul_div_assoc, Real.mul_self_sqrt (by positivity)]
  have hchar : A.charpoly = (Polynomial.X - Polynomial.C 3) * Polynomial.X *
      (Polynomial.X + Polynomial.C 3) := by
    rw [Matrix.charpoly_diagonal, Fin.prod_univ_three]; simp [sub_eq_add_neg]
  have hnot : ¬ A.charpoly.IsRoot unDoubled := by
    rw [hun, hchar, Polynomial.IsRoot.def]; simp; norm_num
  have heig1 : cardanoEig₁ A = 3 := by
    rw [cardanoEig₁, hm, hp, hcos]
    linarith [Real.mul_self_sqrt (show (0 : ℝ) ≤ 3 by positivity)]
  have his : A.charpoly.IsRoot (cardanoEig₁ A) := by
    rw [heig1, hchar, Polynomial.IsRoot.def]; simp
  exact ⟨hA, hun, hnot, heig1, his⟩

/-- **Adjugate eigenvector construction (Appendix A)**: if `λ` is an eigenvalue of `A` such that
`B = A - λ • 1` has rank `n - 1` (e.g. a simple eigenvalue), then every nonzero column of
`B.adjugate` is an eigenvector of `A` with eigenvalue `λ`. -/
theorem adjugate_col_eigenvector_of_rank_eq_pred {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) (hrank : (A - lam • 1).rank + 1 = n) {j : Fin n} :
    A *ᵥ (A - lam • 1).adjugate.col j = lam • (A - lam • 1).adjugate.col j := by
  let B := A - lam • 1
  have hdet : B.det = 0 := by
    rw [Matrix.det_eq_zero_iff_rank_lt_card, Fintype.card_fin]
    exact Nat.lt_of_lt_of_le (Nat.lt_succ_self B.rank) hrank.le
  have hmul : B * B.adjugate = 0 := by rw [Matrix.mul_adjugate, hdet, zero_smul]
  have hBmul : B *ᵥ B.adjugate.col j = 0 := by
    ext i; simpa [Matrix.mulVec, dotProduct, Matrix.mul_apply, Matrix.col_apply] using
      congrFun (congrFun hmul i) j
  have hsub : B *ᵥ B.adjugate.col j = A *ᵥ B.adjugate.col j - lam • B.adjugate.col j := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  exact sub_eq_zero.mp (hsub.symm.trans hBmul)

/-- When `rank (A - λ • 1) = n - 1`, at least one column of `(A - λ • 1).adjugate` is a nonzero
eigenvector of `A` with eigenvalue `λ`. -/
theorem exists_nonzero_adjugate_col_eigenvector {n : ℕ} (A : Matrix (Fin n) (Fin n) ℝ)
    (lam : ℝ) (hrank : (A - lam • 1).rank + 1 = n) :
    ∃ j : Fin n, (A - lam • 1).adjugate.col j ≠ 0 ∧
      A *ᵥ (A - lam • 1).adjugate.col j = lam • (A - lam • 1).adjugate.col j := by
  have hadj_ne : (A - lam • 1).adjugate ≠ 0 :=
    Matrix.adjugate_ne_zero_of_rank_add_one_eq_card (by simpa [Fintype.card_fin] using hrank)
  have hj : ∃ j : Fin n, (A - lam • 1).adjugate.col j ≠ 0 := by
    by_contra hall; push Not at hall
    exact hadj_ne (Matrix.ext fun i j ↦ congrFun (hall j) i)
  obtain ⟨j, hjne⟩ := hj
  exact ⟨j, hjne, adjugate_col_eigenvector_of_rank_eq_pred A lam hrank⟩

/-- **Repaired cross-product eigenvector theorem (Appendix A)**: for a `3 × 3` symmetric matrix
`A` and eigenvalue `λ` (`det(A - λI) = 0`), if two columns `B.col j₁` and `B.col j₂` of
`B = A - λI` are linearly independent, then their cross product `B.col j₁ ⨯₃ B.col j₂` is a
nonzero eigenvector of `A` with eigenvalue `λ`. -/
theorem cross_col_eigenvector_of_linearIndependent {A : Matrix (Fin 3) (Fin 3) ℝ}
    (hA : A.IsHermitian) (lam : ℝ) (hdet : (A - lam • 1).det = 0) {j₁ j₂ : Fin 3}
    (hli : LinearIndependent ℝ ![(A - lam • 1).col j₁, (A - lam • 1).col j₂]) :
    let v := (A - lam • 1).col j₁ ⨯₃ (A - lam • 1).col j₂
    v ≠ 0 ∧ A *ᵥ v = lam • v := by
  let B := A - lam • 1
  have hAsymm : Aᵀ = A := by simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using hA.eq
  have hB_symm : Bᵀ = B := by
    rw [Matrix.transpose_sub, Matrix.transpose_smul, Matrix.transpose_one, hAsymm]
  let u := B.col j₁
  let v := B.col j₂
  let cross := u ⨯₃ v
  have hcross_ne : cross ≠ 0 := fun h0 ↦ by
    have hx0 : cross ⬝ᵥ cross = 0 := by rw [h0, dotProduct_zero]
    have hgram : (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 = cross ⬝ᵥ cross := by
      simp [cross, cross_apply, dotProduct, Fin.sum_univ_three]; ring
    have hw0 : (u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2 = 0 := hgram.trans hx0
    by_cases hu0 : u ⬝ᵥ u = 0
    · have hu_zero : u = 0 := funext fun i ↦ sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ sq_nonneg (u l))).mp
          (by simpa [dotProduct, sq] using hu0) i (Finset.mem_univ i))
      exact hli.ne_zero 0 hu_zero
    · let c := (u ⬝ᵥ v) / (u ⬝ᵥ u)
      have hdiff_sq : (v - c • u) ⬝ᵥ (v - c • u) = 0 := by
        rw [dotProduct_sub, sub_dotProduct, sub_dotProduct, dotProduct_smul, smul_dotProduct,
          smul_dotProduct, dotProduct_smul, smul_eq_mul, smul_eq_mul, smul_eq_mul,
          dotProduct_comm v u]
        calc
          v ⬝ᵥ v - c * (u ⬝ᵥ v) - (c * (u ⬝ᵥ v) - c * (c * (u ⬝ᵥ u)))
              = ((u ⬝ᵥ u) * (v ⬝ᵥ v) - (u ⬝ᵥ v) ^ 2) / (u ⬝ᵥ u) := by
                dsimp [c]; field_simp; ring
          _ = 0 := by rw [hw0, zero_div]
      have hv_eq : v = c • u := sub_eq_zero.mp (funext fun i ↦ sq_eq_zero_iff.mp
        ((Finset.sum_eq_zero_iff_of_nonneg (fun l _ ↦ sq_nonneg _)).mp
          (by simpa [dotProduct, sq] using hdiff_sq) i (Finset.mem_univ i)))
      have hlc : (Fintype.linearCombination ℝ ![u, v]) ![c, -1] = 0 := by
        simp [Fintype.linearCombination_apply, Fin.sum_univ_two, hv_eq]
      have hcoef := Fintype.linearIndependent_iff.mp hli ![c, -1] hlc 1
      simp at hcoef
  have hrank_lt : B.rank < 3 := by
    simpa [Fintype.card_fin] using Matrix.det_eq_zero_iff_rank_lt_card.mp hdet
  have hcol_span : ∀ j : Fin 3, B.col j ∈ Submodule.span ℝ {u, v} := by
    have hspan_le : Submodule.span ℝ {u, v} ≤ LinearMap.range B.mulVecLin := by
      rw [Submodule.span_le]
      rintro x (rfl | rfl)
      · exact ⟨Pi.single j₁ 1, by simp [u]⟩
      · exact ⟨Pi.single j₂ 1, by simp [v]⟩
    have hspan_dim : Module.finrank ℝ (Submodule.span ℝ {u, v}) = 2 := by
      have hset : Set.range ![u, v] = {u, v} := by
        ext x; simp only [Set.mem_range, Fin.exists_fin_two, Set.mem_insert_iff,
          Set.mem_singleton_iff]
        exact ⟨by rintro (h | h) <;> [exact Or.inl h.symm; exact Or.inr h.symm],
          by rintro (rfl | rfl) <;> [exact Or.inl rfl; exact Or.inr rfl]⟩
      rw [← hset]
      exact (finrank_span_eq_card hli).trans (Fintype.card_fin 2)
    have hrange_le : Module.finrank ℝ (LinearMap.range B.mulVecLin) ≤ 2 := by
      change B.rank ≤ 2; omega
    have hle2 : Module.finrank ℝ (Submodule.span ℝ {u, v}) ≤
        Module.finrank ℝ (LinearMap.range B.mulVecLin) := Submodule.finrank_mono hspan_le
    have heq_sub : Submodule.span ℝ {u, v} = LinearMap.range B.mulVecLin :=
      Submodule.eq_of_le_of_finrank_eq hspan_le (by omega)
    intro j; rw [heq_sub]; exact ⟨Pi.single j 1, by simp⟩
  have hBcross : B *ᵥ cross = 0 := by
    ext i
    have hi_row : B i = B.col i := funext fun k ↦ by
      simpa [Matrix.col_apply] using congrFun (congrFun hB_symm k) i
    rw [Matrix.mulVec, hi_row]
    obtain ⟨a, b, hab⟩ := Submodule.mem_span_pair.mp (hcol_span i)
    rw [← hab, add_dotProduct, smul_dotProduct, smul_dotProduct,
      show u ⬝ᵥ cross = 0 from dot_self_cross u v, show v ⬝ᵥ cross = 0 from dot_cross_self u v,
      smul_zero, smul_zero, add_zero]
    rfl
  have hsub : B *ᵥ cross = A *ᵥ cross - lam • cross := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, Matrix.one_mulVec]
  exact ⟨hcross_ne, sub_eq_zero.mp (hsub.symm.trans hBcross)⟩

/-- **Erratum witness 3 (Appendix A, line 1608)**: the paper states that `u × v` yields an
eigenvector "provided `u` and `v` are linearly dependent" and vanishes when they are not; on
`A = diag(3, 2, 1)` at eigenvalue `λ = 3`, columns `0` and `1` of `B = A - 3I` are linearly
dependent and give `u × v = 0`, whereas linearly independent columns `1` and `2` yield the nonzero
eigenvector `![1, 0, 0]`. -/
theorem cross_eigenvector_erratum_counterexample :
    let A : Matrix (Fin 3) (Fin 3) ℝ := Matrix.diagonal ![3, 2, 1]
    let B : Matrix (Fin 3) (Fin 3) ℝ := A - (3 : ℝ) • 1
    A.IsHermitian ∧
      B.det = 0 ∧
      ¬ LinearIndependent ℝ ![B.col 0, B.col 1] ∧
      B.col 0 ⨯₃ B.col 1 = 0 ∧
      LinearIndependent ℝ ![B.col 1, B.col 2] ∧
      B.col 1 ⨯₃ B.col 2 ≠ 0 ∧
      A *ᵥ (B.col 1 ⨯₃ B.col 2) = (3 : ℝ) • (B.col 1 ⨯₃ B.col 2) := by
  intro A B
  have hA : A.IsHermitian := Matrix.isHermitian_diagonal_iff.mpr fun _ ↦ rfl
  have hB_diag : B = Matrix.diagonal ![0, -1, -2] := by
    ext i j
    fin_cases i <;> fin_cases j <;> simp [B, A] <;> norm_num
  have hdet : B.det = 0 := by
    rw [hB_diag, Matrix.det_diagonal, Fin.prod_univ_three]
    simp
  have hcol0 : B.col 0 = 0 := by
    ext i; fin_cases i <;> simp [hB_diag]
  have hcol1 : B.col 1 = ![0, -1, 0] := by
    ext i; fin_cases i <;> simp [hB_diag]
  have hcol2 : B.col 2 = ![0, 0, -2] := by
    ext i; fin_cases i <;> simp [hB_diag]
  have hdep : ¬ LinearIndependent ℝ ![B.col 0, B.col 1] := by
    intro hli
    exact hli.ne_zero 0 (by simpa using hcol0)
  have hcross01 : B.col 0 ⨯₃ B.col 1 = 0 := by
    rw [hcol0]
    ext i
    fin_cases i <;> simp
  have hli12 : LinearIndependent ℝ ![B.col 1, B.col 2] := by
    rw [Fintype.linearIndependent_iff]
    intro g hg i
    have h1 := congrFun hg 1
    have h2 := congrFun hg 2
    simp only [Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one, hcol1, hcol2,
      Pi.smul_apply, Pi.add_apply, smul_eq_mul, Pi.zero_apply] at h1 h2
    have hg0 : g 0 = 0 := by
      have h1' : g 0 * -1 + g 1 * 0 = 0 := h1
      linarith
    have hg1 : g 1 = 0 := by
      have h2' : g 0 * 0 + g 1 * -2 = 0 := h2
      linarith
    fin_cases i
    · exact hg0
    · exact hg1
  have hres := cross_col_eigenvector_of_linearIndependent hA 3 hdet hli12
  exact ⟨hA, hdet, hdep, hcross01, hli12, hres.1, hres.2⟩

end Papers.arxiv_2502_13038
