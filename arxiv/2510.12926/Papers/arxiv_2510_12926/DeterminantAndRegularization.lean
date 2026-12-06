module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaron Kent-Dobias, "Structure of solutions
   to continuous constraint satisfaction problems through the statistics of wedged and inscribed
   spheres", arXiv:2510.12926 (v1), https://arxiv.org/abs/2510.12926. Original paper copyright
   (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
public import Mathlib.LinearAlgebra.ExteriorAlgebra.Basis
public import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import PaperLib.LinearAlgebra.Matrix.Adjugate
import Papers.arxiv_2510_12926.Defs
import TauCeti.LinearAlgebra.ExteriorAlgebra.Contraction

/-!
# Jacobian Determinants, Berezin Integration, and `ω`-Regularization

This module formalizes the non-Euclidean block Jacobian matrices, the squared-Jacobian Gaussian
and Grassmann/Berezin integral representation, the rank-deficiency vanishing of sub-dimensional
Gram matrices, and the `ω`-regularization subset-cardinality limit from Sections 3.4 and 3.5 of
Jaron Kent-Dobias, *"Structure of solutions to continuous constraint satisfaction problems
through the statistics of wedged and inscribed spheres"* (`arXiv:2510.12926v1`):

* Non-Euclidean wedged and inscribed block Jacobians (`nonEuclideanWedgedJacobian`,
  `nonEuclideanInscribedJacobian`, Section 3.4, Eqs. 15–16), their square-matrix reindexings
  for `D ≤ N`, their `M * Mᵀ` Gram quadratic forms, and their spherical perceptron specializations
  (`quadForm_sphericalPerceptronWedgedJacobian`, `quadForm_sphericalPerceptronInscribedJacobian`,
  Section 4, Eqs. 25–26).
* Absolute determinant identity `|det M| = √(det (M * Mᵀ))` (`abs_det_eq_sqrt_det_mul_transpose`),
  Gram matrix `gramMatrixOfCols`, and quadratic forms for wedged and inscribed Jacobians
  (`quadForm_gramMatrixOfCols`, `inscribedBorderedMatrix`,
  `quadForm_inscribedBordered_mul_transpose`, Section 3.5, Eqs. 17–19).
* Grassmann / Berezin integral `berezinIntegral` and quadratic Berezin exponential
  `berezinExpQuad` on `ExteriorAlgebra ℝ (Fin D ⊕ₗ Fin D → ℝ)` satisfying
  `berezinIntegral D (berezinExpQuad A) = A.det` (Section 3.5, Eq. 17).
* Vanishing of `D × D` Gram determinants built from `d < D` vectors
  (`det_gramMatrixOfCols_eq_zero_of_lt`), subset-cardinality expansion of the `ω`-weighted
  product (`prod_omega_weighted_add_eq`, Eqs. 20–21), and the `ω → ∞` limit selecting the
  `d = D` sector (`tendsto_omega_regularized_sum`, Eq. 22).

All results in this module are proved under standard Lean axioms (`propext`, `Classical.choice`,
`Quot.sound`).

## Main declarations

* `Papers.arxiv_2510_12926.nonEuclideanWedgedJacobian` / `nonEuclideanWedgedSquareMatrix` /
  `quadForm_nonEuclideanWedgedJacobian` / `quadForm_sphericalPerceptronWedgedJacobian`:
  block Jacobian and quadratic forms for non-Euclidean wedged spheres (Eqs. 15 and 25).
* `Papers.arxiv_2510_12926.nonEuclideanInscribedJacobian` / `nonEuclideanInscribedSquareMatrix` /
  `quadForm_nonEuclideanInscribedJacobian` / `quadForm_sphericalPerceptronInscribedJacobian`:
  bordered block Jacobian and quadratic forms for non-Euclidean inscribed spheres (Eqs. 16 and 26).
* `Papers.arxiv_2510_12926.abs_det_eq_sqrt_det_mul_transpose`: `|M.det| = Real.sqrt (M * Mᵀ).det`.
* `Papers.arxiv_2510_12926.gramMatrixOfCols` / `quadForm_gramMatrixOfCols`: Gram matrix and
  quadratic form identity (Section 3.5, Eq. 18).
* `Papers.arxiv_2510_12926.inscribedBorderedMatrix` /
  `quadForm_inscribedBordered_mul_transpose`: bordered inscribed Jacobian and its squared
  quadratic form (Section 3.5, Eq. 19).
* `Papers.arxiv_2510_12926.berezinIntegral` / `berezinExpQuad` /
  `berezinIntegral_berezinExpQuad`: Berezin integral and Gaussian Grassmann determinant
  identity (Section 3.5, Eq. 17).
* `Papers.arxiv_2510_12926.det_gramMatrixOfCols_eq_zero_of_lt`: vanishing of `D × D` Gram
  determinant for `d < D`.
* `Papers.arxiv_2510_12926.prod_omega_weighted_add_eq` / `tendsto_omega_regularized_sum`:
  `ω`-regularized subset expansion and `ω → ∞` asymptotic limit (Section 3.5, Eqs. 20–22).

## Source correspondence

* `inscribed_spheres.tex`, Section 3.4, Eqs. (15)–(16).
* `inscribed_spheres.tex`, Section 3.5,
  Eqs. (17)–(22).
* `inscribed_spheres.tex`, Section 4, Eqs. (25)–(26).
-/

public section

namespace Papers.arxiv_2510_12926

open scoped Matrix

/-! ### Non-Euclidean Block Jacobians (Section 3.4, Eqs. 15–16 & Section 4, Eqs. 25–26) -/

/-- Block Jacobian matrix `[∇h^{σ_1} ⋯ ∇h^{σ_D} ∇g_1 ⋯ ∇g_{N-D}]` of size `N × (D + (N - D))`
for wedged spheres of fixed radius on an implicitly defined `D`-dimensional configuration
manifold `{x ∈ ℝ^N | ∀ i, g_i(x) = 0}` (Section 3.4, Eq. 15). -/
noncomputable def nonEuclideanWedgedJacobian {N D : ℕ}
    (gradH : Fin D → EuclideanSpace ℝ (Fin N))
    (gradG : Fin (N - D) → EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin N) (Fin D ⊕ Fin (N - D)) ℝ :=
  Matrix.of fun k col ↦ match col with
    | Sum.inl a => gradH a k
    | Sum.inr i => gradG i k

@[simp]
theorem nonEuclideanWedgedJacobian_apply_inl {N D : ℕ}
    (gradH : Fin D → EuclideanSpace ℝ (Fin N))
    (gradG : Fin (N - D) → EuclideanSpace ℝ (Fin N))
    (k : Fin N) (a : Fin D) :
    nonEuclideanWedgedJacobian gradH gradG k (Sum.inl a) = gradH a k := by
  unfold nonEuclideanWedgedJacobian; rfl

@[simp]
theorem nonEuclideanWedgedJacobian_apply_inr {N D : ℕ}
    (gradH : Fin D → EuclideanSpace ℝ (Fin N))
    (gradG : Fin (N - D) → EuclideanSpace ℝ (Fin N))
    (k : Fin N) (i : Fin (N - D)) :
    nonEuclideanWedgedJacobian gradH gradG k (Sum.inr i) = gradG i k := by
  unfold nonEuclideanWedgedJacobian; rfl

/-- Canonical column equivalence `Fin D ⊕ Fin (N - D) ≃ Fin N` when `D ≤ N`. -/
def nonEuclideanWedgedColEquiv {N D : ℕ} (hDN : D ≤ N) :
    Fin D ⊕ Fin (N - D) ≃ Fin N :=
  finSumFinEquiv.trans (finCongr (Nat.add_sub_of_le hDN))

/-- Square `N × N` non-Euclidean wedged Jacobian matrix when `D ≤ N` (Section 3.4, Eq. 15). -/
noncomputable def nonEuclideanWedgedSquareMatrix {N D : ℕ} (hDN : D ≤ N)
    (gradH : Fin D → EuclideanSpace ℝ (Fin N))
    (gradG : Fin (N - D) → EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin N) (Fin N) ℝ :=
  (nonEuclideanWedgedJacobian gradH gradG).reindex
    (Equiv.refl (Fin N)) (nonEuclideanWedgedColEquiv hDN)

/-- Gram product `M * Mᵀ` is invariant under column reindexing `Fin D ⊕ Fin (N - D) ≃ Fin N`. -/
theorem nonEuclideanWedgedSquareMatrix_mul_transpose {N D : ℕ} (hDN : D ≤ N)
    (gradH : Fin D → EuclideanSpace ℝ (Fin N))
    (gradG : Fin (N - D) → EuclideanSpace ℝ (Fin N)) :
    nonEuclideanWedgedSquareMatrix hDN gradH gradG *
        (nonEuclideanWedgedSquareMatrix hDN gradH gradG)ᵀ =
      nonEuclideanWedgedJacobian gradH gradG *
        (nonEuclideanWedgedJacobian gradH gradG)ᵀ := by
  ext i j
  simp only [nonEuclideanWedgedSquareMatrix, Matrix.mul_apply, Matrix.transpose_apply,
    Matrix.reindex_apply, Equiv.refl_symm, Equiv.coe_refl]
  exact Equiv.sum_comp (nonEuclideanWedgedColEquiv hDN).symm
    (fun col ↦ nonEuclideanWedgedJacobian gradH gradG i col *
      nonEuclideanWedgedJacobian gradH gradG j col)

/-- Quadratic form of `M * Mᵀ` for the non-Euclidean wedged Jacobian (Section 3.4, Eq. 15):
`sᵀ (M Mᵀ) s = ∑_{a=1}^D ⟪s, ∇h^{σ_a}⟫² + ∑_{i=1}^{N-D} ⟪s, ∇g_i⟫²`. -/
theorem quadForm_nonEuclideanWedgedJacobian {N D : ℕ}
    (gradH : Fin D → EuclideanSpace ℝ (Fin N))
    (gradG : Fin (N - D) → EuclideanSpace ℝ (Fin N))
    (s : EuclideanSpace ℝ (Fin N)) :
    ∑ i : Fin N, ∑ j : Fin N,
      s i * (nonEuclideanWedgedJacobian gradH gradG *
        (nonEuclideanWedgedJacobian gradH gradG)ᵀ) i j * s j =
      (∑ a : Fin D, (@inner ℝ _ _ s (gradH a)) ^ 2) +
        (∑ i : Fin (N - D), (@inner ℝ _ _ s (gradG i)) ^ 2) := by
  have hinnerH : ∀ a : Fin D, @inner ℝ _ _ s (gradH a) = ∑ k : Fin N, s k * gradH a k := by
    intro a
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  have hinnerG : ∀ i : Fin (N - D), @inner ℝ _ _ s (gradG i) = ∑ k : Fin N, s k * gradG i k := by
    intro i
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  set M := nonEuclideanWedgedJacobian gradH gradG
  have hquad :
      ∑ i : Fin N, ∑ j : Fin N, s i * (M * Mᵀ) i j * s j =
        ∑ col : Fin D ⊕ Fin (N - D), (∑ i : Fin N, s i * M i col) ^ 2 := by
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    have hswap : ∀ j : Fin N,
        ∑ i : Fin N, ∑ col : Fin D ⊕ Fin (N - D), s i * (M i col * M j col) * s j =
        ∑ col : Fin D ⊕ Fin (N - D), ∑ i : Fin N, s i * (M i col * M j col) * s j :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    ring
  rw [hquad, Fintype.sum_sum_type]
  congr 1
  · refine Finset.sum_congr rfl fun a _ ↦ ?_
    simp [M, hinnerH]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [M, hinnerG]

/-- Spherical perceptron specialization of the wedged Jacobian quadratic form (`D = N - 1`,
`∇g(x) = x`; Section 4, Eq. 25):
`sᵀ (M Mᵀ) s = ∑_{a=1}^{N-1} ⟪s, ξ^a⟫² + ⟪s, x⟫²`. -/
theorem quadForm_sphericalPerceptronWedgedJacobian {N : ℕ}
    (ξ : Fin (N - 1) → EuclideanSpace ℝ (Fin N))
    (x s : EuclideanSpace ℝ (Fin N)) :
    ∑ i : Fin N, ∑ j : Fin N,
      s i * (nonEuclideanWedgedJacobian ξ (fun _ : Fin (N - (N - 1)) ↦ x) *
        (nonEuclideanWedgedJacobian ξ (fun _ : Fin (N - (N - 1)) ↦ x))ᵀ) i j * s j =
      (∑ a : Fin (N - 1), (@inner ℝ _ _ s (ξ a)) ^ 2) +
        ((N - (N - 1) : ℕ) : ℝ) * (@inner ℝ _ _ s x) ^ 2 := by
  rw [quadForm_nonEuclideanWedgedJacobian]
  simp

/-- Bordered block Jacobian matrix
```
  [ ∇h^{σ_1} ⋯ ∇h^{σ_{D+1}}  ∇g_1 ⋯ ∇g_{N-D} ]
  [    -1    ⋯     -1          0   ⋯    0    ]
```
of size `(N + 1) × ((D + 1) + (N - D))` for inscribed spheres of variable radius on an
implicitly defined `D`-dimensional configuration manifold (Section 3.4, Eq. 16). -/
noncomputable def nonEuclideanInscribedJacobian {N D : ℕ}
    (gradH : Fin (D + 1) → EuclideanSpace ℝ (Fin N))
    (gradG : Fin (N - D) → EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin N ⊕ Unit) (Fin (D + 1) ⊕ Fin (N - D)) ℝ :=
  Matrix.of fun row col ↦ match row, col with
    | Sum.inl k, Sum.inl a => gradH a k
    | Sum.inl k, Sum.inr i => gradG i k
    | Sum.inr (), Sum.inl _ => -1
    | Sum.inr (), Sum.inr _ => 0

@[simp]
theorem nonEuclideanInscribedJacobian_apply_inl_inl {N D : ℕ}
    (gradH : Fin (D + 1) → EuclideanSpace ℝ (Fin N))
    (gradG : Fin (N - D) → EuclideanSpace ℝ (Fin N))
    (k : Fin N) (a : Fin (D + 1)) :
    nonEuclideanInscribedJacobian gradH gradG (Sum.inl k) (Sum.inl a) = gradH a k := by
  unfold nonEuclideanInscribedJacobian; rfl

@[simp]
theorem nonEuclideanInscribedJacobian_apply_inl_inr {N D : ℕ}
    (gradH : Fin (D + 1) → EuclideanSpace ℝ (Fin N))
    (gradG : Fin (N - D) → EuclideanSpace ℝ (Fin N))
    (k : Fin N) (i : Fin (N - D)) :
    nonEuclideanInscribedJacobian gradH gradG (Sum.inl k) (Sum.inr i) = gradG i k := by
  unfold nonEuclideanInscribedJacobian; rfl

@[simp]
theorem nonEuclideanInscribedJacobian_apply_inr_inl {N D : ℕ}
    (gradH : Fin (D + 1) → EuclideanSpace ℝ (Fin N))
    (gradG : Fin (N - D) → EuclideanSpace ℝ (Fin N))
    (a : Fin (D + 1)) :
    nonEuclideanInscribedJacobian gradH gradG (Sum.inr ()) (Sum.inl a) = -1 := by
  unfold nonEuclideanInscribedJacobian; rfl

@[simp]
theorem nonEuclideanInscribedJacobian_apply_inr_inr {N D : ℕ}
    (gradH : Fin (D + 1) → EuclideanSpace ℝ (Fin N))
    (gradG : Fin (N - D) → EuclideanSpace ℝ (Fin N))
    (i : Fin (N - D)) :
    nonEuclideanInscribedJacobian gradH gradG (Sum.inr ()) (Sum.inr i) = 0 := by
  unfold nonEuclideanInscribedJacobian; rfl

/-- Canonical row equivalence `Fin N ⊕ Unit ≃ Fin (N + 1)`. -/
noncomputable def nonEuclideanInscribedRowEquiv (N : ℕ) : Fin N ⊕ Unit ≃ Fin (N + 1) :=
  (Equiv.sumCongr (Equiv.refl (Fin N))
    (Fintype.equivFinOfCardEq (by simp : Fintype.card Unit = 1))).trans finSumFinEquiv

/-- Canonical column equivalence `Fin (D + 1) ⊕ Fin (N - D) ≃ Fin (N + 1)` when `D ≤ N`. -/
def nonEuclideanInscribedColEquiv {N D : ℕ} (hDN : D ≤ N) :
    Fin (D + 1) ⊕ Fin (N - D) ≃ Fin (N + 1) :=
  finSumFinEquiv.trans (finCongr (by omega : D + 1 + (N - D) = N + 1))

/-- Square `(N + 1) × (N + 1)` non-Euclidean inscribed Jacobian matrix when `D ≤ N`
(Section 3.4, Eq. 16). -/
noncomputable def nonEuclideanInscribedSquareMatrix {N D : ℕ} (hDN : D ≤ N)
    (gradH : Fin (D + 1) → EuclideanSpace ℝ (Fin N))
    (gradG : Fin (N - D) → EuclideanSpace ℝ (Fin N)) :
    Matrix (Fin (N + 1)) (Fin (N + 1)) ℝ :=
  (nonEuclideanInscribedJacobian gradH gradG).reindex
    (nonEuclideanInscribedRowEquiv N) (nonEuclideanInscribedColEquiv hDN)

/-- Quadratic form of `M * Mᵀ` for the non-Euclidean bordered inscribed Jacobian
(Section 3.4, Eq. 16 & Section 3.5, Eq. 19):
`wᵀ (M Mᵀ) w = (D + 1) s₀² + ∑_{a=1}^{D+1} (⟪s, ∇h^{σ_a}⟫² - 2 s₀ ⟪s, ∇h^{σ_a}⟫) +`
`∑_{i=1}^{N-D} ⟪s, ∇g_i⟫²`. -/
theorem quadForm_nonEuclideanInscribedJacobian {N D : ℕ}
    (gradH : Fin (D + 1) → EuclideanSpace ℝ (Fin N))
    (gradG : Fin (N - D) → EuclideanSpace ℝ (Fin N))
    (s : EuclideanSpace ℝ (Fin N)) (s₀ : ℝ) :
    let w : Fin N ⊕ Unit → ℝ := Sum.elim (fun k ↦ s k) (fun _ ↦ s₀)
    ∑ r : Fin N ⊕ Unit, ∑ c : Fin N ⊕ Unit,
      w r * (nonEuclideanInscribedJacobian gradH gradG *
        (nonEuclideanInscribedJacobian gradH gradG)ᵀ) r c * w c =
      ((D : ℝ) + 1) * s₀ ^ 2 +
        (∑ a : Fin (D + 1), ((@inner ℝ _ _ s (gradH a)) ^ 2 - 2 * s₀ * @inner ℝ _ _ s (gradH a))) +
        (∑ i : Fin (N - D), (@inner ℝ _ _ s (gradG i)) ^ 2) := by
  intro w
  have hinnerH : ∀ a : Fin (D + 1), @inner ℝ _ _ s (gradH a) = ∑ k : Fin N, s k * gradH a k := by
    intro a
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  have hinnerG : ∀ i : Fin (N - D), @inner ℝ _ _ s (gradG i) = ∑ k : Fin N, s k * gradG i k := by
    intro i
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp [mul_comm]
  set M := nonEuclideanInscribedJacobian gradH gradG
  have hquad :
      ∑ r : Fin N ⊕ Unit, ∑ c : Fin N ⊕ Unit, w r * (M * Mᵀ) r c * w c =
        ∑ col : Fin (D + 1) ⊕ Fin (N - D), (∑ r : Fin N ⊕ Unit, w r * M r col) ^ 2 := by
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    have hswap : ∀ c : Fin N ⊕ Unit,
        ∑ r : Fin N ⊕ Unit, ∑ col : Fin (D + 1) ⊕ Fin (N - D),
          w r * (M r col * M c col) * w c =
        ∑ col : Fin (D + 1) ⊕ Fin (N - D), ∑ r : Fin N ⊕ Unit,
          w r * (M r col * M c col) * w c :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun col _ ↦ ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun r _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    ring
  rw [hquad, Fintype.sum_sum_type]
  have hleft :
      ∑ a : Fin (D + 1), (∑ r : Fin N ⊕ Unit, w r * M r (Sum.inl a)) ^ 2 =
        ((D : ℝ) + 1) * s₀ ^ 2 +
          ∑ a : Fin (D + 1),
            ((@inner ℝ _ _ s (gradH a)) ^ 2 - 2 * s₀ * @inner ℝ _ _ s (gradH a)) := by
    have hrow : ∀ a : Fin (D + 1),
        ∑ r : Fin N ⊕ Unit, w r * M r (Sum.inl a) = @inner ℝ _ _ s (gradH a) - s₀ := by
      intro a
      rw [Fintype.sum_sum_type]
      simp [M, w, hinnerH]
      ring
    simp_rw [hrow]
    have hsq : ∀ a : Fin (D + 1),
        (@inner ℝ _ _ s (gradH a) - s₀) ^ 2 =
          s₀ ^ 2 + ((@inner ℝ _ _ s (gradH a)) ^ 2 - 2 * s₀ * @inner ℝ _ _ s (gradH a)) := by
      intro a; ring
    simp only [hsq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
      Nat.cast_add, Nat.cast_one, nsmul_eq_mul]
  have hright :
      ∑ i : Fin (N - D), (∑ r : Fin N ⊕ Unit, w r * M r (Sum.inr i)) ^ 2 =
        ∑ i : Fin (N - D), (@inner ℝ _ _ s (gradG i)) ^ 2 := by
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [Fintype.sum_sum_type]
    simp [M, w, hinnerG]
  rw [hleft, hright]

/-- Spherical perceptron specialization of the bordered inscribed-sphere Jacobian quadratic form
(`1 ≤ N`, `D = N - 1`, `D + 1 = N`, `∇g(x) = x`; Section 4, Eq. 26):
`wᵀ (M Mᵀ) w = N s₀² + ∑_{a=1}^N (⟪s, ξ^a⟫² - 2 s₀ ⟪s, ξ^a⟫) + ⟪s, x⟫²`. -/
theorem quadForm_sphericalPerceptronInscribedJacobian {N : ℕ} (hN : 1 ≤ N)
    (ξ : Fin ((N - 1) + 1) → EuclideanSpace ℝ (Fin N))
    (x s : EuclideanSpace ℝ (Fin N)) (s₀ : ℝ) :
    let w : Fin N ⊕ Unit → ℝ := Sum.elim (fun k ↦ s k) (fun _ ↦ s₀)
    ∑ r : Fin N ⊕ Unit, ∑ c : Fin N ⊕ Unit,
      w r * (nonEuclideanInscribedJacobian ξ (fun _ : Fin (N - (N - 1)) ↦ x) *
        (nonEuclideanInscribedJacobian ξ (fun _ : Fin (N - (N - 1)) ↦ x))ᵀ) r c * w c =
      (N : ℝ) * s₀ ^ 2 +
        (∑ a : Fin ((N - 1) + 1), ((@inner ℝ _ _ s (ξ a)) ^ 2 - 2 * s₀ * @inner ℝ _ _ s (ξ a))) +
        (@inner ℝ _ _ s x) ^ 2 := by
  intro w
  rw [quadForm_nonEuclideanInscribedJacobian]
  have hND : N - (N - 1) = 1 := by omega
  have hD1 : ((N - 1 : ℕ) : ℝ) + 1 = (N : ℝ) := by
    have : (N - 1) + 1 = N := by omega
    exact_mod_cast this
  rw [hD1]
  simp [hND]

/-! ### Determinant & Gram Quadratic Form Identities (Section 3.5, Eqs. 17–19) -/

/-- For any real square matrix `M`, `|det M| = √(det (M * Mᵀ))` (Section 3.5, Eq. 17). -/
theorem abs_det_eq_sqrt_det_mul_transpose {n : ℕ} (M : Matrix (Fin n) (Fin n) ℝ) :
    |M.det| = Real.sqrt (M * Mᵀ).det := by
  rw [Matrix.det_mul, Matrix.det_transpose, ← sq, Real.sqrt_sq_eq_abs]

private noncomputable def colMatrixOfVecs {D d : ℕ}
    (v : Fin d → EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin d) ℝ :=
  Matrix.of fun i μ ↦ v μ i

/-- The `D × D` Gram matrix `(M Mᵀ)_{i j} = ∑_{μ=1}^d v^μ_i v^μ_j` formed by `d` vectors
`v^μ ∈ EuclideanSpace ℝ (Fin D)` (Section 3.5, Eq. 18). -/
noncomputable def gramMatrixOfCols {D d : ℕ}
    (v : Fin d → EuclideanSpace ℝ (Fin D)) : Matrix (Fin D) (Fin D) ℝ :=
  Matrix.of fun i j ↦ ∑ μ : Fin d, v μ i * v μ j

@[simp]
theorem gramMatrixOfCols_apply {D d : ℕ}
    (v : Fin d → EuclideanSpace ℝ (Fin D)) (i j : Fin D) :
    gramMatrixOfCols v i j = ∑ μ : Fin d, v μ i * v μ j := by
  unfold gramMatrixOfCols; rfl

private theorem gramMatrixOfCols_eq_colMatrix_mul_transpose {D d : ℕ}
    (v : Fin d → EuclideanSpace ℝ (Fin D)) :
    gramMatrixOfCols v = colMatrixOfVecs v * (colMatrixOfVecs v)ᵀ := by
  ext i j
  simp [colMatrixOfVecs, Matrix.mul_apply]

/-- Quadratic form of the Gram matrix:
`sᵀ (∑_μ v^μ (v^μ)ᵀ) s = ∑_μ ⟪s, v^μ⟫²` (Section 3.5, Eq. 18). -/
theorem quadForm_gramMatrixOfCols {D d : ℕ}
    (v : Fin d → EuclideanSpace ℝ (Fin D)) (s : EuclideanSpace ℝ (Fin D)) :
    ∑ i : Fin D, ∑ j : Fin D, s i * gramMatrixOfCols v i j * s j =
      ∑ μ : Fin d, (@inner ℝ _ _ s (v μ)) ^ 2 := by
  have hinner : ∀ μ : Fin d, @inner ℝ _ _ s (v μ) = ∑ i : Fin D, s i * v μ i := by
    intro μ
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  simp_rw [hinner, gramMatrixOfCols_apply, Finset.mul_sum, Finset.sum_mul]
  conv_lhs => rw [Finset.sum_comm]
  have hswap : ∀ j : Fin D,
      ∑ i : Fin D, ∑ μ : Fin d, s i * (v μ i * v μ j) * s j =
      ∑ μ : Fin d, ∑ i : Fin D, s i * (v μ i * v μ j) * s j :=
    fun _ ↦ Finset.sum_comm
  simp_rw [hswap]
  conv_lhs => rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun μ _ ↦ ?_
  rw [sq, Finset.sum_mul]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun j _ ↦ ?_
  ring

/-- The `(D + 1) × (D + 1)` bordered Jacobian matrix for Euclidean inscribed spheres, whose
top `D` rows are the gradient coordinates `v μ i` and whose bottom row (`Fin.last D`) is `-1`
(Section 3.4 Eq. 16 with `N = D`, and Section 3.5 Eq. 19). -/
noncomputable def inscribedBorderedMatrix {D : ℕ}
    (v : Fin (D + 1) → EuclideanSpace ℝ (Fin D)) :
    Matrix (Fin (D + 1)) (Fin (D + 1)) ℝ :=
  Matrix.of fun a μ ↦ Fin.lastCases (-1 : ℝ) (fun i ↦ v μ i) a

@[simp]
theorem inscribedBorderedMatrix_apply_castSucc {D : ℕ}
    (v : Fin (D + 1) → EuclideanSpace ℝ (Fin D)) (i : Fin D) (μ : Fin (D + 1)) :
    inscribedBorderedMatrix v i.castSucc μ = v μ i := by
  unfold inscribedBorderedMatrix; simp

@[simp]
theorem inscribedBorderedMatrix_apply_last {D : ℕ}
    (v : Fin (D + 1) → EuclideanSpace ℝ (Fin D)) (μ : Fin (D + 1)) :
    inscribedBorderedMatrix v (Fin.last D) μ = -1 := by
  unfold inscribedBorderedMatrix; simp

/-- Quadratic form of `M * Mᵀ` for the bordered inscribed-sphere Jacobian `M` with vector
`w = (s, s₀) ∈ ℝ^{D+1}`:
`wᵀ M Mᵀ w = (D + 1) s₀² + ∑_{μ=1}^{D+1} (⟪s, v^μ⟫² - 2 s₀ ⟪s, v^μ⟫)` (Section 3.5, Eq. 19). -/
theorem quadForm_inscribedBordered_mul_transpose {D : ℕ}
    (v : Fin (D + 1) → EuclideanSpace ℝ (Fin D))
    (s : EuclideanSpace ℝ (Fin D)) (s₀ : ℝ) :
    let w : Fin (D + 1) → ℝ := Fin.lastCases s₀ (fun i ↦ s i)
    ∑ a : Fin (D + 1), ∑ b : Fin (D + 1),
      w a * (inscribedBorderedMatrix v * (inscribedBorderedMatrix v)ᵀ) a b * w b =
      ((D : ℝ) + 1) * s₀ ^ 2 +
        ∑ μ : Fin (D + 1), ((@inner ℝ _ _ s (v μ)) ^ 2 - 2 * s₀ * @inner ℝ _ _ s (v μ)) := by
  intro w
  have hinner : ∀ μ : Fin (D + 1), @inner ℝ _ _ s (v μ) = ∑ i : Fin D, s i * v μ i := by
    intro μ
    rw [PiLp.inner_apply]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    simp [mul_comm]
  have hquad :
      ∑ a : Fin (D + 1), ∑ b : Fin (D + 1),
        w a * (inscribedBorderedMatrix v * (inscribedBorderedMatrix v)ᵀ) a b * w b =
      ∑ μ : Fin (D + 1), (∑ a : Fin (D + 1), w a * inscribedBorderedMatrix v a μ) ^ 2 := by
    simp_rw [Matrix.mul_apply, Matrix.transpose_apply, Finset.mul_sum, Finset.sum_mul]
    conv_lhs => rw [Finset.sum_comm]
    have hswap : ∀ b : Fin (D + 1),
        ∑ a : Fin (D + 1), ∑ μ : Fin (D + 1),
          w a * (inscribedBorderedMatrix v a μ * inscribedBorderedMatrix v b μ) * w b =
        ∑ μ : Fin (D + 1), ∑ a : Fin (D + 1),
          w a * (inscribedBorderedMatrix v a μ * inscribedBorderedMatrix v b μ) * w b :=
      fun _ ↦ Finset.sum_comm
    simp_rw [hswap]
    conv_lhs => rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun μ _ ↦ ?_
    rw [sq, Finset.sum_mul]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ ↦ ?_
    ring
  rw [hquad]
  have hrow : ∀ μ : Fin (D + 1),
      ∑ a : Fin (D + 1), w a * inscribedBorderedMatrix v a μ = @inner ℝ _ _ s (v μ) - s₀ := by
    intro μ
    rw [Fin.sum_univ_castSucc]
    simp only [w, Fin.lastCases_castSucc, Fin.lastCases_last,
      inscribedBorderedMatrix_apply_castSucc, inscribedBorderedMatrix_apply_last, hinner]
    ring
  simp_rw [hrow]
  have hsq : ∀ μ : Fin (D + 1),
      (@inner ℝ _ _ s (v μ) - s₀) ^ 2 =
        s₀ ^ 2 + ((@inner ℝ _ _ s (v μ)) ^ 2 - 2 * s₀ * @inner ℝ _ _ s (v μ)) := by
    intro μ; ring
  simp only [hsq, Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    Nat.cast_add, Nat.cast_one, nsmul_eq_mul]

/-! ### Berezin Integral & Gaussian Grassmann Determinant (Section 3.5, Eq. 17) -/

/-- Conjugate Grassmann generator `η̄_i` (`i : Fin D`) in `ExteriorAlgebra ℝ (Fin D ⊕ₗ Fin D → ℝ)`
(Section 3.5, Eq. 17). -/
noncomputable def grassmannBar {D : ℕ} (i : Fin D) :
    ExteriorAlgebra ℝ (Fin D ⊕ₗ Fin D → ℝ) :=
  ExteriorAlgebra.ι ℝ (Pi.single (toLex (Sum.inl i)) (1 : ℝ))

theorem grassmannBar_def {D : ℕ} (i : Fin D) :
    grassmannBar i = ExteriorAlgebra.ι ℝ (Pi.single (toLex (Sum.inl i)) (1 : ℝ)) := by
  unfold grassmannBar; rfl

/-- Grassmann generator `η_j` (`j : Fin D`) in `ExteriorAlgebra ℝ (Fin D ⊕ₗ Fin D → ℝ)`
(Section 3.5, Eq. 17). -/
noncomputable def grassmannVar {D : ℕ} (j : Fin D) :
    ExteriorAlgebra ℝ (Fin D ⊕ₗ Fin D → ℝ) :=
  ExteriorAlgebra.ι ℝ (Pi.single (toLex (Sum.inr j)) (1 : ℝ))

theorem grassmannVar_def {D : ℕ} (j : Fin D) :
    grassmannVar j = ExteriorAlgebra.ι ℝ (Pi.single (toLex (Sum.inr j)) (1 : ℝ)) := by
  unfold grassmannVar; rfl

/-- Grassmann anticommutation `η̄_i η_j = - η_j η̄_i`. -/
theorem grassmannBar_mul_grassmannVar_swap {D : ℕ} (i j : Fin D) :
    grassmannBar i * grassmannVar j = -(grassmannVar j * grassmannBar i) := by
  rw [grassmannBar_def, grassmannVar_def]
  exact eq_neg_of_add_eq_zero_left (ExteriorAlgebra.ι_add_mul_swap _ _)

/-- Nilpotency `η̄_i² = 0`. -/
theorem grassmannBar_sq {D : ℕ} (i : Fin D) :
    grassmannBar i * grassmannBar i = 0 := by
  rw [grassmannBar_def]; exact ExteriorAlgebra.ι_sq_zero _

/-- Nilpotency `η_j² = 0`. -/
theorem grassmannVar_sq {D : ℕ} (j : Fin D) :
    grassmannVar j * grassmannVar j = 0 := by
  rw [grassmannVar_def]; exact ExteriorAlgebra.ι_sq_zero _

/-- The Berezin (Grassmann) integral `∫ dη̄ dη` on `ExteriorAlgebra ℝ (Fin D ⊕ₗ Fin D → ℝ)`,
normalized by `∫ dη̄ dη ∏_{i=0}^{D-1} (-η̄_i η_i) = 1` and vanishing on all lower-degree forms
(Section 3.5, Eq. 17). -/
noncomputable def berezinIntegral (D : ℕ) :
    ExteriorAlgebra ℝ (Fin D ⊕ₗ Fin D → ℝ) →ₗ[ℝ] ℝ :=
  (Pi.basisFun ℝ (Fin D ⊕ₗ Fin D)).ExteriorAlgebra.constr ℝ fun s ↦
    if s = Finset.univ then (-1 : ℝ) ^ (D * (D - 1) / 2 + D * D) else 0

@[simp]
theorem berezinIntegral_basis_univ (D : ℕ) :
    berezinIntegral D ((Pi.basisFun ℝ (Fin D ⊕ₗ Fin D)).ExteriorAlgebra Finset.univ) =
      (-1 : ℝ) ^ (D * (D - 1) / 2 + D * D) := by
  unfold berezinIntegral
  simp

@[simp]
theorem berezinIntegral_basis_of_ne_univ (D : ℕ) {s : Finset (Fin D ⊕ₗ Fin D)}
    (hs : s ≠ Finset.univ) :
    berezinIntegral D ((Pi.basisFun ℝ (Fin D ⊕ₗ Fin D)).ExteriorAlgebra s) = 0 := by
  unfold berezinIntegral
  simp [hs]

/-- The quadratic Berezin exponential
`exp(-η̄ᵀ A η) = ∏_{i=0}^{D-1} (1 - ∑_{j=0}^{D-1} A_{i j} η̄_i η_j)`
as an ordered product over `i : Fin D` in `ExteriorAlgebra ℝ (Fin D ⊕ₗ Fin D → ℝ)`
(Section 3.5, Eq. 17). -/
noncomputable def berezinExpQuad {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) :
    ExteriorAlgebra ℝ (Fin D ⊕ₗ Fin D → ℝ) :=
  (List.ofFn fun i : Fin D ↦
    1 - ∑ j : Fin D, A i j • (grassmannBar i * grassmannVar j)).prod

theorem berezinExpQuad_def {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) :
    berezinExpQuad A =
      (List.ofFn fun i : Fin D ↦
        1 - ∑ j : Fin D, A i j • (grassmannBar i * grassmannVar j)).prod := by
  unfold berezinExpQuad; rfl

private theorem grassmannBar_mul_list_prod_var {D : ℕ} (f : Fin D → Fin D) (a : Fin D)
    (m : List (Fin D)) :
    grassmannBar a * (m.map fun i ↦ grassmannVar (f i)).prod =
      ((-1 : ℝ) ^ m.length) •
        ((m.map fun i ↦ grassmannVar (f i)).prod * grassmannBar a) := by
  induction m with
  | nil => simp
  | cons b m ihm =>
    simp only [List.map_cons, List.prod_cons, List.length_cons, pow_succ']
    calc
      grassmannBar a * (grassmannVar (f b) * (m.map fun i ↦ grassmannVar (f i)).prod)
        = (grassmannBar a * grassmannVar (f b)) *
            (m.map fun i ↦ grassmannVar (f i)).prod := by rw [mul_assoc]
      _ = (-(grassmannVar (f b) * grassmannBar a)) *
            (m.map fun i ↦ grassmannVar (f i)).prod := by rw [grassmannBar_mul_grassmannVar_swap]
      _ = -(grassmannVar (f b) *
            (grassmannBar a * (m.map fun i ↦ grassmannVar (f i)).prod)) := by
            rw [neg_mul, mul_assoc]
      _ = -(grassmannVar (f b) *
            (((-1 : ℝ) ^ m.length) •
              ((m.map fun i ↦ grassmannVar (f i)).prod * grassmannBar a))) := by rw [ihm]
      _ = (-1 * (-1 : ℝ) ^ m.length) •
            ((grassmannVar (f b) * (m.map fun i ↦ grassmannVar (f i)).prod) * grassmannBar a) := by
            rw [Algebra.mul_smul_comm, ← neg_smul, neg_one_mul, mul_assoc]

private theorem list_prod_neg_grassmannBar_mul_grassmannVar {D : ℕ} (f : Fin D → Fin D) :
    (List.ofFn fun i : Fin D ↦ -(grassmannBar i * grassmannVar (f i))).prod =
      ((-1 : ℝ) ^ (D * (D - 1) / 2)) •
        (ExteriorAlgebra.ιMulti ℝ D (fun i ↦ Pi.single (toLex (Sum.inr (f i))) (1 : ℝ)) *
          ExteriorAlgebra.ιMulti ℝ D (fun i ↦ Pi.single (toLex (Sum.inl i)) (1 : ℝ))) := by
  have haux : ∀ l : List (Fin D),
      (l.map fun i ↦ -(grassmannBar i * grassmannVar (f i))).prod =
        ((-1 : ℝ) ^ (l.length * (l.length - 1) / 2)) •
          ((l.map fun i ↦ grassmannVar (f i)).prod * (l.map fun i ↦ grassmannBar i).prod) := by
    intro l
    induction l with
    | nil => simp
    | cons a l ih =>
      have hterm : -(grassmannBar a * grassmannVar (f a)) =
          grassmannVar (f a) * grassmannBar a := by
        rw [grassmannBar_mul_grassmannVar_swap, neg_neg]
      have htri : l.length + l.length * (l.length - 1) / 2 = (l.length + 1) * l.length / 2 := by
        cases hlen : l.length with
        | zero => simp
        | succ n =>
          simp only [Nat.add_sub_cancel]
          have hmul : (n + 1 + 1) * (n + 1) = 2 * (n + 1) + (n + 1) * n := by ring
          omega
      simp only [List.map_cons, List.prod_cons, List.length_cons, Nat.add_sub_cancel, hterm, ih]
      calc
        grassmannVar (f a) * grassmannBar a *
            (((-1 : ℝ) ^ (l.length * (l.length - 1) / 2)) •
              ((l.map fun i ↦ grassmannVar (f i)).prod * (l.map fun i ↦ grassmannBar i).prod))
          = ((-1 : ℝ) ^ (l.length * (l.length - 1) / 2)) •
              (grassmannVar (f a) * (grassmannBar a * (l.map fun i ↦ grassmannVar (f i)).prod) *
                (l.map fun i ↦ grassmannBar i).prod) := by
              rw [Algebra.mul_smul_comm]
              simp only [mul_assoc]
        _ = ((-1 : ℝ) ^ (l.length * (l.length - 1) / 2)) •
              (((-1 : ℝ) ^ l.length) •
                ((grassmannVar (f a) * (l.map fun i ↦ grassmannVar (f i)).prod) *
                  (grassmannBar a * (l.map fun i ↦ grassmannBar i).prod))) := by
              rw [grassmannBar_mul_list_prod_var, Algebra.mul_smul_comm, smul_mul_assoc]
              simp only [mul_assoc]
        _ = ((-1 : ℝ) ^ ((l.length + 1) * l.length / 2)) •
              ((grassmannVar (f a) * (l.map fun i ↦ grassmannVar (f i)).prod) *
                (grassmannBar a * (l.map fun i ↦ grassmannBar i).prod)) := by
              rw [smul_smul, ← pow_add, add_comm (l.length * (l.length - 1) / 2), htri]
  rw [List.ofFn_eq_map, haux, List.length_finRange, ← List.ofFn_eq_map, ← List.ofFn_eq_map,
    ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply]
  simp [grassmannVar_def, grassmannBar_def]

private theorem basis_univ_eq_ιMulti_mul_ιMulti (D : ℕ) :
    (Pi.basisFun ℝ (Fin D ⊕ₗ Fin D)).ExteriorAlgebra Finset.univ =
      ExteriorAlgebra.ιMulti ℝ D (fun i ↦ Pi.single (toLex (Sum.inl i)) (1 : ℝ)) *
        ExteriorAlgebra.ιMulti ℝ D (fun j ↦ Pi.single (toLex (Sum.inr j)) (1 : ℝ)) := by
  rw [Module.Basis.exteriorAlgebra_eq_prod_map_sort]
  have hpw_finRange : List.Pairwise (· < ·) (List.finRange D) := by
    rw [List.pairwise_iff_getElem]
    intro i j hi hj hij
    simpa using hij
  have hsort :
      (Finset.univ : Finset (Fin D ⊕ₗ Fin D)).sort =
        (List.finRange D).map (fun i ↦ toLex (Sum.inl i)) ++
          (List.finRange D).map (fun j ↦ toLex (Sum.inr j)) := by
    refine List.Perm.eq_of_pairwise (fun _ _ _ _ h1 h2 ↦ le_antisymm h1 h2)
      (Finset.pairwise_sort _ _) ?_ ?_
    · rw [List.pairwise_append]
      refine ⟨?_, ?_, ?_⟩
      · exact hpw_finRange.map _ (fun a b hab ↦ le_of_lt (Sum.Lex.inl_lt_inl_iff.mpr hab))
      · exact hpw_finRange.map _ (fun a b hab ↦ le_of_lt (Sum.Lex.inr_lt_inr_iff.mpr hab))
      · intro x hx y hy
        rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
        rcases List.mem_map.mp hy with ⟨j, _, rfl⟩
        exact le_of_lt (Sum.Lex.inl_lt_inr i j)
    · rw [List.perm_ext_iff_of_nodup (Finset.sort_nodup _ _)]
      · intro k
        simp only [Finset.mem_sort, Finset.mem_univ, true_iff, List.mem_append, List.mem_map,
          List.mem_finRange, true_and]
        rcases k with i | j
        · exact Or.inl ⟨i, rfl⟩
        · exact Or.inr ⟨j, rfl⟩
      · rw [List.nodup_append]
        refine ⟨(List.nodup_finRange D).map (fun _ _ h ↦ Sum.inl.inj (toLex.injective h)),
          (List.nodup_finRange D).map (fun _ _ h ↦ Sum.inr.inj (toLex.injective h)), ?_⟩
        intro x hx y hy hxy
        rcases List.mem_map.mp hx with ⟨i, _, rfl⟩
        rcases List.mem_map.mp hy with ⟨j, _, rfl⟩
        cases hxy
  rw [hsort, List.map_append, List.map_append, List.prod_append, List.map_map, List.map_map,
    ExteriorAlgebra.ιMulti_apply, ExteriorAlgebra.ιMulti_apply, List.ofFn_eq_map,
    List.ofFn_eq_map]
  simp [Function.comp_def]

private theorem list_prod_basis_eq_zero_or_basis (D : ℕ) (ks : List (Fin D ⊕ₗ Fin D)) :
    (ks.map fun k ↦ ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin D ⊕ₗ Fin D) k)).prod = 0 ∨
      ∃ (u : ℤˣ) (s : Finset (Fin D ⊕ₗ Fin D)),
        s.card = ks.length ∧
          (ks.map fun k ↦ ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin D ⊕ₗ Fin D) k)).prod =
            u • (Pi.basisFun ℝ (Fin D ⊕ₗ Fin D)).ExteriorAlgebra s := by
  induction ks with
  | nil =>
    refine Or.inr ⟨1, ∅, rfl, ?_⟩
    rw [Module.Basis.exteriorAlgebra_eq_prod_map_sort]
    simp
  | cons k ks ih =>
    simp only [List.map_cons, List.prod_cons, List.length_cons]
    rcases ih with h0 | ⟨u, s, hcard, heq⟩
    · exact Or.inl (by rw [h0, mul_zero])
    · rw [heq, Units.smul_def, mul_smul_comm, TauCeti.ExteriorAlgebra.ι_mul_basis]
      split_ifs with hk
      · exact Or.inl (by simp)
      · refine Or.inr ⟨u * TauCeti.ExteriorAlgebra.basisEraseSign k (insert k s),
          insert k s, ?_, ?_⟩
        · rw [Finset.card_insert_of_notMem hk, hcard]
        · rw [Units.smul_def, Units.smul_def, Units.val_mul, mul_smul]
          rfl

private theorem berezinIntegral_list_prod_basis_eq_zero_of_length_lt (D : ℕ)
    (ks : List (Fin D ⊕ₗ Fin D)) (hks : ks.length < Fintype.card (Fin D ⊕ₗ Fin D)) :
    berezinIntegral D
      ((ks.map fun k ↦ ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin D ⊕ₗ Fin D) k)).prod) = 0 := by
  rcases list_prod_basis_eq_zero_or_basis D ks with h0 | ⟨u, s, hcard, heq⟩
  · rw [h0, map_zero]
  · rw [heq, Units.smul_def, map_zsmul, berezinIntegral_basis_of_ne_univ, zsmul_zero]
    intro huniv
    rw [huniv, Finset.card_univ] at hcard
    omega

private noncomputable def berezinPairProd {D : ℕ} (ps : List (Fin D × Fin D)) :
    ExteriorAlgebra ℝ (Fin D ⊕ₗ Fin D → ℝ) :=
  (ps.map fun p ↦ -(grassmannBar p.1 * grassmannVar p.2)).prod

private def flattenBerezinPairs {D : ℕ} : List (Fin D × Fin D) → List (Fin D ⊕ₗ Fin D)
  | [] => []
  | p :: ps => toLex (Sum.inl p.1) :: toLex (Sum.inr p.2) :: flattenBerezinPairs ps

private theorem flattenBerezinPairs_length {D : ℕ} (ps : List (Fin D × Fin D)) :
    (flattenBerezinPairs ps).length = 2 * ps.length := by
  induction ps with
  | nil => rfl
  | cons p ps ih =>
    simp only [flattenBerezinPairs, List.length_cons, ih]
    omega

private theorem berezinPairProd_eq_smul_flatten {D : ℕ} (ps : List (Fin D × Fin D)) :
    berezinPairProd ps =
      ((-1 : ℤˣ) ^ ps.length) •
        ((flattenBerezinPairs ps).map fun k ↦
          ExteriorAlgebra.ι ℝ (Pi.basisFun ℝ (Fin D ⊕ₗ Fin D) k)).prod := by
  induction ps with
  | nil => simp [berezinPairProd, flattenBerezinPairs]
  | cons p ps ih =>
    simp only [berezinPairProd, List.map_cons, List.prod_cons, flattenBerezinPairs,
      List.length_cons, pow_succ'] at ih ⊢
    rw [ih, grassmannBar_def, grassmannVar_def, Pi.basisFun_apply, Pi.basisFun_apply,
      ← mul_assoc, neg_mul, Units.smul_def, mul_smul_comm, Units.smul_def, Units.val_mul,
      Units.val_neg, Units.val_one, mul_smul, neg_one_zsmul]

private theorem berezinIntegral_berezinPairProd_eq_zero_of_length_lt {D : ℕ}
    (ps : List (Fin D × Fin D)) (hps : ps.length < D) :
    berezinIntegral D (berezinPairProd ps) = 0 := by
  have hlen : (flattenBerezinPairs ps).length < Fintype.card (Fin D ⊕ₗ Fin D) := by
    have hcard : Fintype.card (Fin D ⊕ₗ Fin D) = D + D := by
      change Fintype.card (Fin D ⊕ Fin D) = D + D
      simp
    rw [flattenBerezinPairs_length, hcard]
    omega
  rw [berezinPairProd_eq_smul_flatten, Units.smul_def, map_zsmul,
    berezinIntegral_list_prod_basis_eq_zero_of_length_lt D _ hlen, zsmul_zero]

private theorem berezin_row_prod_expand {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ)
    (l : List (Fin D)) :
    ∃ short : ExteriorAlgebra ℝ (Fin D ⊕ₗ Fin D → ℝ),
      (∀ φ : ExteriorAlgebra ℝ (Fin D ⊕ₗ Fin D → ℝ) →ₗ[ℝ] ℝ,
        (∀ ps : List (Fin D × Fin D), ps.length < l.length → φ (berezinPairProd ps) = 0) →
        φ short = 0) ∧
      (l.map fun i ↦ 1 - ∑ j : Fin D, A i j • (grassmannBar i * grassmannVar j)).prod =
        short + ∑ g : Fin l.length → Fin D,
          (∏ k : Fin l.length, A (l.get k) (g k)) •
            berezinPairProd (List.ofFn fun k : Fin l.length ↦ (l.get k, g k)) := by
  induction l with
  | nil =>
    refine ⟨0, fun _ _ ↦ map_zero _, ?_⟩
    simp [berezinPairProd]
  | cons i l ih =>
    rcases ih with ⟨short, hshort, heq⟩
    have hrow :
        (1 : ExteriorAlgebra ℝ (Fin D ⊕ₗ Fin D → ℝ)) -
            ∑ j : Fin D, A i j • (grassmannBar i * grassmannVar j) =
          1 + ∑ j : Fin D, A i j • (-(grassmannBar i * grassmannVar j)) := by
      rw [sub_eq_add_neg, ← Finset.sum_neg_distrib]
      congr 1
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [smul_neg]
    let mainSum : ExteriorAlgebra ℝ (Fin D ⊕ₗ Fin D → ℝ) :=
      ∑ g : Fin l.length → Fin D,
        (∏ k : Fin l.length, A (l.get k) (g k)) •
          berezinPairProd (List.ofFn fun k : Fin l.length ↦ (l.get k, g k))
    let rowSum : ExteriorAlgebra ℝ (Fin D ⊕ₗ Fin D → ℝ) :=
      ∑ j : Fin D, A i j • (-(grassmannBar i * grassmannVar j))
    refine ⟨short + mainSum + rowSum * short, ?_, ?_⟩
    · intro φ hφ
      have h1 : φ short = 0 := hshort φ fun ps hps ↦ hφ ps (Nat.lt_succ_of_lt hps)
      have h2 : φ mainSum = 0 := by
        simp only [mainSum, map_sum]
        refine Finset.sum_eq_zero fun g _ ↦ ?_
        rw [map_smul, hφ, smul_zero]
        simp [List.length_ofFn]
      have h3 : φ (rowSum * short) = 0 := by
        simp only [rowSum, Finset.sum_mul, map_sum]
        refine Finset.sum_eq_zero fun j _ ↦ ?_
        rw [smul_mul_assoc, map_smul]
        let ψ : ExteriorAlgebra ℝ (Fin D ⊕ₗ Fin D → ℝ) →ₗ[ℝ] ℝ :=
          φ.comp (LinearMap.mulLeft ℝ (-(grassmannBar i * grassmannVar j)))
        have hψ : ψ short = 0 := by
          refine hshort ψ fun ps hps ↦ ?_
          change φ (-(grassmannBar i * grassmannVar j) * berezinPairProd ps) = 0
          have hcons :
              -(grassmannBar i * grassmannVar j) * berezinPairProd ps =
                berezinPairProd ((i, j) :: ps) := by
            simp [berezinPairProd]
          rw [hcons]
          exact hφ ((i, j) :: ps) (Nat.succ_lt_succ hps)
        change A i j • ψ short = 0
        rw [hψ, smul_zero]
      rw [map_add, map_add, h1, h2, h3, add_zero, add_zero]
    · simp only [List.map_cons, List.prod_cons, hrow, heq]
      change (1 + rowSum) * (short + mainSum) = _
      have hexp :
          (1 + rowSum) * (short + mainSum) =
            (short + mainSum + rowSum * short) + rowSum * mainSum := by
        rw [one_add_mul, mul_add]
        abel
      rw [hexp]
      congr 1
      simp only [rowSum, mainSum, Finset.sum_mul, Finset.mul_sum]
      rw [← Fintype.sum_prod_type_right']
      refine Fintype.sum_equiv (Fin.consEquiv fun _ : Fin (l.length + 1) ↦ Fin D) _ _ fun p ↦ ?_
      rcases p with ⟨j, g⟩
      rw [smul_mul_assoc, Algebra.mul_smul_comm, smul_smul]
      congr 1
      · symm
        exact Fin.prod_univ_succ
          (fun k : Fin (l.length + 1) ↦
            A ((i :: l).get k) ((Fin.consEquiv fun _ : Fin (l.length + 1) ↦ Fin D) (j, g) k))
      · simp [Fin.consEquiv_apply, berezinPairProd]

/-- Gaussian Grassmann / Berezin integral determinant identity:
`∫ dη̄ dη exp(-η̄ᵀ A η) = det A` for any `D × D` real matrix `A` (Section 3.5, Eq. 17). -/
theorem berezinIntegral_berezinExpQuad {D : ℕ} (A : Matrix (Fin D) (Fin D) ℝ) :
    berezinIntegral D (berezinExpQuad A) = A.det := by
  rw [berezinExpQuad_def, List.ofFn_eq_map]
  rcases berezin_row_prod_expand A (List.finRange D) with ⟨short, hshort, heq⟩
  rw [heq, map_add,
    hshort (berezinIntegral D) fun ps hps ↦
      berezinIntegral_berezinPairProd_eq_zero_of_length_lt ps (by simpa using hps),
    zero_add, map_sum]
  have hlen : (List.finRange D).length = D := List.length_finRange
  let e : (Fin (List.finRange D).length → Fin D) ≃ (Fin D → Fin D) :=
    Equiv.piCongrLeft' (fun _ ↦ Fin D) (finCongr hlen)
  let F : (Fin D → Fin D) → ℝ := fun g ↦
    (∏ i : Fin D, A i (g i)) *
      berezinIntegral D
        (List.ofFn fun i : Fin D ↦ -(grassmannBar i * grassmannVar (g i))).prod
  have hsum_eq :
      (∑ k : Fin (List.finRange D).length → Fin D,
        berezinIntegral D
          ((∏ j : Fin (List.finRange D).length, A ((List.finRange D).get j) (k j)) •
            berezinPairProd
              (List.ofFn fun j : Fin (List.finRange D).length ↦
                ((List.finRange D).get j, k j)))) =
      ∑ k : Fin (List.finRange D).length → Fin D, F (e k) := by
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    simp only [F, map_smul, smul_eq_mul]
    congr 1
    · refine Fintype.prod_equiv (finCongr hlen) _ _ fun j ↦ ?_
      simp [e]
    · congr 1
      simp only [berezinPairProd]
      rw [List.ofFn_eq_map, List.map_map, ← List.ofFn_eq_map]
      congr 1
      exact List.ext_getElem (by simp [hlen]) fun n hn1 hn2 ↦ by simp [e]
  rw [hsum_eq, Equiv.sum_comp e F]
  simp only [F]
  have hperm_term : ∀ g : Fin D → Fin D,
      (∏ i : Fin D, A i (g i)) *
          berezinIntegral D
            (List.ofFn fun i : Fin D ↦ -(grassmannBar i * grassmannVar (g i))).prod =
        if hg : Function.Bijective g then
          (Equiv.Perm.sign (Equiv.ofBijective g hg) : ℝ) * ∏ i : Fin D, A i (g i)
        else 0 := by
    intro g
    rw [list_prod_neg_grassmannBar_mul_grassmannVar]
    by_cases hg : Function.Bijective g
    · simp only [hg, ↓reduceDIte]
      set σ : Equiv.Perm (Fin D) := Equiv.ofBijective g hg
      have hvec :
          (fun i : Fin D ↦ (Pi.single (toLex (Sum.inr (g i))) (1 : ℝ) : Fin D ⊕ₗ Fin D → ℝ)) =
            (fun j : Fin D ↦ (Pi.single (toLex (Sum.inr j)) (1 : ℝ) : Fin D ⊕ₗ Fin D → ℝ)) ∘ σ := by
        ext i; simp [σ]
      rw [map_smul, hvec, AlternatingMap.map_perm, Units.smul_def, smul_mul_assoc,
        ExteriorAlgebra.ιMulti_mul_ιMulti_anticomm, Units.smul_def, smul_smul,
        ← basis_univ_eq_ιMulti_mul_ιMulti, map_zsmul, berezinIntegral_basis_univ, zsmul_eq_mul,
        smul_eq_mul]
      have hsign_sq :
          ((-1 : ℝ) ^ (D * (D - 1) / 2)) * ((-1 : ℝ) ^ (D * D)) *
            ((-1 : ℝ) ^ (D * (D - 1) / 2 + D * D)) = 1 := by
        rw [← pow_add, ← pow_add, ← two_mul]
        exact (even_two_mul _).neg_one_pow
      push_cast
      calc
        (∏ i : Fin D, A i (g i)) *
            ((-1 : ℝ) ^ (D * (D - 1) / 2) *
              ((Equiv.Perm.sign σ : ℝ) * (-1 : ℝ) ^ (D * D) *
                (-1 : ℝ) ^ (D * (D - 1) / 2 + D * D)))
          = (Equiv.Perm.sign σ : ℝ) * (∏ i : Fin D, A i (g i)) *
              ((-1 : ℝ) ^ (D * (D - 1) / 2) * ((-1 : ℝ) ^ (D * D)) *
                ((-1 : ℝ) ^ (D * (D - 1) / 2 + D * D))) := by ring
        _ = (Equiv.Perm.sign σ : ℝ) * ∏ i : Fin D, A i (g i) := by rw [hsign_sq, mul_one]
    · simp only [hg, ↓reduceDIte]
      have hnotinj :
          ¬Function.Injective
            (fun i : Fin D ↦ (Pi.single (toLex (Sum.inr (g i))) (1 : ℝ) : Fin D ⊕ₗ Fin D → ℝ)) := by
        intro hinj
        apply hg
        rw [Fintype.bijective_iff_injective_and_card]
        refine ⟨fun i₁ i₂ hgi ↦ hinj ?_, rfl⟩
        simp [hgi]
      rw [ExteriorAlgebra.ιMulti_eq_zero_of_not_inj hnotinj, zero_mul, smul_zero, map_zero,
        mul_zero]
  simp_rw [hperm_term]
  have hfilter :
      (∑ g : Fin D → Fin D,
        if hg : Function.Bijective g then
          (Equiv.Perm.sign (Equiv.ofBijective g hg) : ℝ) * ∏ i : Fin D, A i (g i)
        else 0) =
      ∑ g ∈ Finset.univ.filter (fun g : Fin D → Fin D ↦ Function.Bijective g),
        if hg : Function.Bijective g then
          (Equiv.Perm.sign (Equiv.ofBijective g hg) : ℝ) * ∏ i : Fin D, A i (g i)
        else 0 := by
    symm
    refine Finset.sum_subset (Finset.filter_subset _ _) fun g _ hg ↦ ?_
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    simp only [hg, ↓reduceDIte]
  rw [hfilter, ← Matrix.det_transpose, Matrix.det_apply]
  symm
  refine Finset.sum_nbij' (fun σ : Equiv.Perm (Fin D) ↦ (σ : Fin D → Fin D))
    (fun g : Fin D → Fin D ↦ if hg : Function.Bijective g then Equiv.ofBijective g hg else 1)
    ?_ ?_ ?_ ?_ ?_
  · intro σ _
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    exact σ.bijective
  · intro g _; exact Finset.mem_univ _
  · intro σ _
    simp only [σ.bijective, ↓reduceDIte]
    ext i; rfl
  · intro g hg
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hg
    simp only [hg, ↓reduceDIte, Equiv.coe_ofBijective]
  · intro σ _
    have hbij : Function.Bijective (σ : Fin D → Fin D) := σ.bijective
    have heqσ : Equiv.ofBijective (σ : Fin D → Fin D) hbij = σ := by ext i; rfl
    simp only [hbij, ↓reduceDIte, heqσ, Matrix.transpose_apply, Units.smul_def, zsmul_eq_mul]

/-! ### Rank-Deficiency Vanishing & `ω`-Regularization Limits (Section 3.5, Eqs. 20–22) -/

/-- If `d < D`, the `D × D` Gram matrix formed by `d` vectors in `EuclideanSpace ℝ (Fin D)` is
singular: `det (∑_{μ=1}^d v^μ (v^μ)ᵀ) = 0` (Section 3.5, line 757). -/
theorem det_gramMatrixOfCols_eq_zero_of_lt {D d : ℕ} (hd : d < D)
    (v : Fin d → EuclideanSpace ℝ (Fin D)) :
    (gramMatrixOfCols v).det = 0 := by
  rw [gramMatrixOfCols_eq_colMatrix_mul_transpose]
  refine Matrix.det_mul_eq_zero_of_card_lt (colMatrixOfVecs v) (colMatrixOfVecs v)ᵀ ?_
  simpa using hd

/-- Subset-cardinality expansion of the `ω`-regularized product over `M` constraints:
```
  ∏_{μ=1}^M (ω a_μ + ω^{1 - M/D} b_μ)
    = ∑_{d=0}^M ω^{M(1 - d/D)} ∑_{|σ|=d} (∏_{μ ∉ σ} a_μ) (∏_{μ ∈ σ} b_μ)
```
for `0 < D` and `0 < ω` (Section 3.5, Eqs. 20–21). -/
theorem prod_omega_weighted_add_eq {M D : ℕ} (hD : 0 < D) {ω : ℝ} (hω : 0 < ω)
    (a b : Fin M → ℝ) :
    ∏ μ : Fin M, (ω * a μ + ω ^ (1 - (M : ℝ) / (D : ℝ)) * b μ) =
      ∑ d ∈ Finset.range (M + 1),
        ω ^ ((M : ℝ) * (1 - (d : ℝ) / (D : ℝ))) *
          ∑ σ ∈ (Finset.univ : Finset (Fin M)).powersetCard d,
            (∏ μ ∈ Finset.univ \ σ, a μ) * (∏ μ ∈ σ, b μ) := by
  simp_rw [add_comm (ω * a _) (ω ^ (1 - (M : ℝ) / (D : ℝ)) * b _)]
  rw [Finset.prod_add]
  have huniv_card : (Finset.univ : Finset (Fin M)).card = M := Finset.card_fin M
  rw [Finset.sum_powerset, huniv_card]
  refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mem_range, Nat.lt_succ_iff] at hd
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun σ hσ ↦ ?_
  rw [Finset.mem_powersetCard] at hσ
  have hcompl_card : (Finset.univ \ σ).card = M - d := by
    rw [Finset.card_sdiff_of_subset hσ.1, huniv_card, hσ.2]
  rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib, Finset.prod_const, Finset.prod_const,
    hσ.2, hcompl_card]
  have hexp :
      ω ^ (M - d) * (ω ^ (1 - (M : ℝ) / (D : ℝ))) ^ d =
        ω ^ ((M : ℝ) * (1 - (d : ℝ) / (D : ℝ))) := by
    rw [← Real.rpow_natCast ω (M - d), ← Real.rpow_natCast (ω ^ (1 - (M : ℝ) / (D : ℝ))) d,
      ← Real.rpow_mul hω.le, ← Real.rpow_add hω, Nat.cast_sub hd]
    congr 1
    have hD_ne : (D : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
    field_simp
    ring
  calc
    ((ω ^ (1 - (M : ℝ) / (D : ℝ))) ^ d * ∏ x ∈ σ, b x) *
        (ω ^ (M - d) * ∏ x ∈ Finset.univ \ σ, a x)
      = (ω ^ (M - d) * (ω ^ (1 - (M : ℝ) / (D : ℝ))) ^ d) *
          ((∏ x ∈ Finset.univ \ σ, a x) * (∏ x ∈ σ, b x)) := by ring
    _ = ω ^ ((M : ℝ) * (1 - (d : ℝ) / (D : ℝ))) *
          ((∏ x ∈ Finset.univ \ σ, a x) * (∏ x ∈ σ, b x)) := by rw [hexp]

/-- Asymptotic `ω → ∞` limit of the `ω`-regularized sum when all sub-dimensional sectors
`d < D` vanish (`∀ d < D, C d = 0`): all `d > D` terms decay as negative powers of `ω` and the
`d = D` term carries weight `ω^0 = 1`, recovering `C D` (Section 3.5, Eq. 22). -/
theorem tendsto_omega_regularized_sum {M D : ℕ} (hM : 0 < M) (hD : 0 < D) (hDM : D ≤ M)
    (C : ℕ → ℝ) (hvanish : ∀ d < D, C d = 0) :
    Filter.Tendsto
      (fun ω : ℝ ↦ ∑ d ∈ Finset.range (M + 1), ω ^ ((M : ℝ) * (1 - (d : ℝ) / (D : ℝ))) * C d)
      Filter.atTop (nhds (C D)) := by
  have htarget :
      (∑ d ∈ Finset.range (M + 1), if d = D then C D else 0) = C D := by
    rw [Finset.sum_ite_eq' (Finset.range (M + 1)) D (fun _ ↦ C D)]
    simp [Nat.lt_succ_of_le hDM]
  rw [← htarget]
  have hterm : ∀ d : ℕ,
      Filter.Tendsto
        (fun ω : ℝ ↦ ω ^ ((M : ℝ) * (1 - (d : ℝ) / (D : ℝ))) * C d)
        Filter.atTop (nhds (if d = D then C D else 0)) := by
    intro d
    by_cases hd_eq : d = D
    · subst hd_eq
      simp only [↓reduceIte]
      have hexp : (M : ℝ) * (1 - (d : ℝ) / (d : ℝ)) = 0 := by
        have hd_ne : (d : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hD.ne'
        simp [div_self hd_ne]
      simp_rw [hexp, Real.rpow_zero, one_mul]
      exact tendsto_const_nhds
    · simp only [hd_eq, ↓reduceIte]
      rcases Nat.lt_or_gt_of_ne hd_eq with hd_lt | hd_gt
      · simp_rw [hvanish d hd_lt, mul_zero]
        exact tendsto_const_nhds
      · have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
        have hD_pos : (0 : ℝ) < (D : ℝ) := Nat.cast_pos.mpr hD
        have hd_gt' : (D : ℝ) < (d : ℝ) := Nat.cast_lt.mpr hd_gt
        have hone_lt : (1 : ℝ) < (d : ℝ) / (D : ℝ) := (one_lt_div hD_pos).mpr hd_gt'
        have hy_pos : 0 < -((M : ℝ) * (1 - (d : ℝ) / (D : ℝ))) := by nlinarith
        have hpow : Filter.Tendsto (fun ω : ℝ ↦ ω ^ (-(-((M : ℝ) * (1 - (d : ℝ) / (D : ℝ))))))
            Filter.atTop (nhds 0) :=
          tendsto_rpow_neg_atTop hy_pos
        have hpow' : Filter.Tendsto (fun ω : ℝ ↦ ω ^ ((M : ℝ) * (1 - (d : ℝ) / (D : ℝ))))
            Filter.atTop (nhds 0) := by
          simpa only [neg_neg] using hpow
        simpa using hpow'.mul_const (C d)
  have hsum : ∀ s : Finset ℕ,
      Filter.Tendsto
        (fun ω : ℝ ↦ ∑ d ∈ s, ω ^ ((M : ℝ) * (1 - (d : ℝ) / (D : ℝ))) * C d)
        Filter.atTop (nhds (∑ d ∈ s, if d = D then C D else 0)) := by
    intro s
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s ha ih =>
      simp_rw [Finset.sum_insert ha]
      exact (hterm a).add ih
  exact hsum (Finset.range (M + 1))

attribute [nolint defsWithUnderscore]
  nonEuclideanWedgedJacobian nonEuclideanWedgedColEquiv nonEuclideanWedgedSquareMatrix
  nonEuclideanInscribedJacobian nonEuclideanInscribedRowEquiv nonEuclideanInscribedColEquiv
  nonEuclideanInscribedSquareMatrix gramMatrixOfCols inscribedBorderedMatrix
  grassmannBar grassmannVar berezinIntegral berezinExpQuad

end Papers.arxiv_2510_12926
