module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arieh Iserles,
   "On semi-separability and differentiation matrices", arXiv:2512.07365,
   https://arxiv.org/abs/2512.07365 (2025-12-08). Original paper copyright (c) 2025
   Arieh Iserles, licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4;
   no endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2512_07365.SemiSeparable

import Mathlib.Analysis.PSeries
import Mathlib.Topology.Algebra.InfiniteSum.NatInt
import Mathlib.Topology.Algebra.InfiniteSum.Ring
import TauCeti.LinearAlgebra.Matrix.Rank

/-!
# Products of Finite and Infinite-Dimensional Semi-Separable Matrices

Formalizes the finite-dimensional and infinite-dimensional (`ℕ`-indexed) matrix product theorems
for semi-separable matrices from Section 3 and Section 4 of Arieh Iserles,
*On semi-separability and differentiation matrices* (`arXiv:2512.07365v1`), showing that the
product of a semi-separable matrix of rank `s` and a semi-separable matrix of rank `r` is
semi-separable of rank at most `r + s`, with explicit compressed `(r + s)`-generators.

## Main declarations

- `Papers.arxiv_2512_07365.IsSemiSeparableRankLe.mul`,
  `Papers.arxiv_2512_07365.semiSeparableSetLe_mul_subset`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.mulFin`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.toMatrix_mulFin`,
  `Papers.arxiv_2512_07365.isOffDiagSemiseparable_mul`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.mulRankOneFin`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.toMatrix_mulRankOneFin`: finite-dimensional
  submatrix-rank, canonical off-diagonal semiseparable, and explicit generator product theorems
  (`s` times `r` gives `r + s`).
- `Papers.arxiv_2512_07365.PartialSumConverges`,
  `Papers.arxiv_2512_07365.partialSumLimit`,
  `Papers.arxiv_2512_07365.infMatrixMul`, `Papers.arxiv_2512_07365.infMatrixMul_def`,
  `Papers.arxiv_2512_07365.infMatrixMul_apply`,
  `Papers.arxiv_2512_07365.InfMatrixMulConverges`,
  `Papers.arxiv_2512_07365.InfMatrixMulSummable`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.mulNat`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.infMatrixMulConverges_of_semiSeparableGen`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.infMatrixMulSummable_of_semiSeparableGen`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.toMatrix_mulNat`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.isSemiSeparableRankLe_infMatrixMul`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.isOffDiagSemiseparable_infMatrixMul`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.mulRankOneNat`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.infMatrixMulConverges_of_rankOne`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.infMatrixMulSummable_of_rankOne`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.toMatrix_mulRankOneNat`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.isSemiSeparableRankLe_infMatrixMul_rankOne`,
  `Papers.arxiv_2512_07365.SemiSeparableGen.isOffDiagSemiseparable_infMatrixMul_rankOne`:
  infinite-dimensional (`ℕ`-indexed) semi-separable matrix products and compressed
  `(r + s)`-generators under conditional partial-sum convergence (Eq. `(3.3)`) as well as
  unconditional summability bridges.

## Source correspondence

- Lemma 3.2 and Eqs. `(3.2)`–`(3.3)` (`SemiSeparability_paper.tex`, lines 350–394):
  `SemiSeparableGen.mulRankOneFin`, `SemiSeparableGen.toMatrix_mulRankOneFin`,
  `PartialSumConverges`, `partialSumLimit`, `infMatrixMul`, `InfMatrixMulConverges`,
  `SemiSeparableGen.mulRankOneNat`, `SemiSeparableGen.infMatrixMulConverges_of_rankOne`,
  `SemiSeparableGen.toMatrix_mulRankOneNat`,
  `SemiSeparableGen.isSemiSeparableRankLe_infMatrixMul_rankOne`,
  `SemiSeparableGen.isOffDiagSemiseparable_infMatrixMul_rankOne`.
- Theorem 3.3 (`SemiSeparability_paper.tex`, lines 396–422) and Section 4 (line 463):
  `IsSemiSeparableRankLe.mul`, `semiSeparableSetLe_mul_subset`, `SemiSeparableGen.mulFin`,
  `SemiSeparableGen.toMatrix_mulFin`, `isOffDiagSemiseparable_mul`, `SemiSeparableGen.mulNat`,
  `SemiSeparableGen.infMatrixMulConverges_of_semiSeparableGen`, `SemiSeparableGen.toMatrix_mulNat`,
  `SemiSeparableGen.isSemiSeparableRankLe_infMatrixMul`,
  `SemiSeparableGen.isOffDiagSemiseparable_infMatrixMul`.

## Formalization Notes

- In Lemma 3.2 (`SemiSeparability_paper.tex`, line 352), the prose states that $\mathcal{A}$ and
  $\mathcal{B}$ are skew-symmetric, whereas display Eq. `(3.2)` and the explicit rank-2 generator
  formulas (lines 373–379, later invoked on general summands in the proof of Theorem 3.3 at lines
  402–418) hold without skew-symmetry; we formalize both `SemiSeparableGen.mulRankOneFin` and
  `SemiSeparableGen.mulRankOneNat` for general rank-1 generators.
- In Eq. `(3.3)` (line 369), $|\sum_{k=0}^\infty \mathbf{b}_k \mathbf{s}_k| < \infty$ is
  formalized directly via conditional partial-sum convergence `PartialSumConverges` and
  `partialSumLimit` (strictly generalizing unconditional `Summable`/`tsum` in `ℝ`, as witnessed
  by the conditionally convergent alternating-harmonic product `altHarmonicRankOneLeft`,
  `altHarmonicRankOneRight`), while preserving unconditional `InfMatrixMulSummable` bridges.
-/

public section

namespace Papers.arxiv_2512_07365

open Filter Matrix
open scoped Matrix Pointwise Topology

/-! ### 1. Algebraic Grouping Helpers -/

section ProductAlgebraHelpers

private lemma sum_finset_mul_sum {I R : Type*} [CommSemiring R] {s r : ℕ} (S : Finset I)
    (a : Fin s → R) (b : Fin s → I → R) (p : Fin r → I → R) (q : Fin r → R) :
    ∑ u ∈ S, (∑ k : Fin s, a k * b k u) * (∑ ℓ : Fin r, p ℓ u * q ℓ) =
      ∑ k : Fin s, ∑ ℓ : Fin r, a k * q ℓ * (∑ u ∈ S, b k u * p ℓ u) := by
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [Finset.sum_comm]
  exact Finset.sum_congr rfl fun ℓ _ ↦ Finset.sum_congr rfl fun u _ ↦ by ring

private lemma sum_fin_add_elim {I R : Type*} [CommSemiring R] {r s : ℕ}
    (U₁ : Fin r → I → R) (U₂ : Fin s → I → R) (V₁ : Fin r → I → R) (V₂ : Fin s → I → R)
    (m n : I) :
    ∑ i : Fin (r + s),
      (Sum.elim U₁ U₂ (finSumFinEquiv.symm i) m) *
        (Sum.elim V₁ V₂ (finSumFinEquiv.symm i) n) =
      (∑ ℓ : Fin r, U₁ ℓ m * V₁ ℓ n) + (∑ k : Fin s, U₂ k m * V₂ k n) := by
  rw [← (finSumFinEquiv (m := r) (n := s)).sum_comp, Fintype.sum_sum_type]
  simp

private lemma upper_five_split_identity {R : Type*} [CommRing R] {s r : ℕ}
    (a d b_n : Fin s → R) (f r₀ : R) (p_m q t : Fin r → R)
    (ep_m bp_m bp_n bs_n : Fin s → Fin r → R) :
    (∑ k : Fin s, ∑ ℓ : Fin r, d k * q ℓ * ep_m k ℓ) +
      f * (∑ ℓ : Fin r, p_m ℓ * q ℓ) +
      (∑ k : Fin s, ∑ ℓ : Fin r, a k * q ℓ * (bp_n k ℓ - bp_m k ℓ)) +
      (∑ k : Fin s, a k * b_n k) * r₀ +
      (∑ k : Fin s, ∑ ℓ : Fin r, a k * t ℓ * bs_n k ℓ) =
    (∑ ℓ : Fin r, ((∑ k : Fin s, d k * ep_m k ℓ) + f * p_m ℓ -
        (∑ k : Fin s, a k * bp_m k ℓ)) * q ℓ) +
      (∑ k : Fin s, a k * ((∑ ℓ : Fin r, q ℓ * bp_n k ℓ) + b_n k * r₀ +
        (∑ ℓ : Fin r, t ℓ * bs_n k ℓ))) := by
  simp only [sub_eq_add_neg, mul_add, add_mul, mul_neg, neg_mul, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun ℓ k ↦ d k * ep_m k ℓ * q ℓ),
    Finset.sum_comm (f := fun ℓ k ↦ a k * bp_m k ℓ * q ℓ)]
  simp only [mul_left_comm, mul_comm]
  abel

private lemma lower_five_split_identity {R : Type*} [CommRing R] {s r : ℕ}
    (a d e_n : Fin s → R) (f r₀ : R) (s_m q t : Fin r → R)
    (ep_n es_n es_m bs_m : Fin s → Fin r → R) :
    (∑ k : Fin s, ∑ ℓ : Fin r, d k * q ℓ * ep_n k ℓ) +
      (∑ k : Fin s, d k * e_n k) * r₀ +
      (∑ k : Fin s, ∑ ℓ : Fin r, d k * t ℓ * (es_m k ℓ - es_n k ℓ)) +
      f * (∑ ℓ : Fin r, s_m ℓ * t ℓ) +
      (∑ k : Fin s, ∑ ℓ : Fin r, a k * t ℓ * bs_m k ℓ) =
    (∑ ℓ : Fin r, ((∑ k : Fin s, d k * es_m k ℓ) + f * s_m ℓ +
        (∑ k : Fin s, a k * bs_m k ℓ)) * t ℓ) +
      (∑ k : Fin s, d k * ((∑ ℓ : Fin r, q ℓ * ep_n k ℓ) + e_n k * r₀ -
        (∑ ℓ : Fin r, t ℓ * es_n k ℓ))) := by
  simp only [sub_eq_add_neg, mul_add, add_mul, mul_neg, Finset.mul_sum, Finset.sum_mul,
    Finset.sum_add_distrib, Finset.sum_neg_distrib]
  rw [Finset.sum_comm (f := fun ℓ k ↦ d k * es_m k ℓ * t ℓ),
    Finset.sum_comm (f := fun ℓ k ↦ a k * bs_m k ℓ * t ℓ)]
  simp only [mul_left_comm, mul_comm]
  abel

end ProductAlgebraHelpers

/-! ### 2. Finite-Dimensional Products of Semi-Separable Matrices -/

section FiniteProducts

private lemma rank_submatrix_mul_le_of_lt {I K : Type*} [LinearOrder I] [Fintype I] [Field K]
    {s r m n : ℕ} {A B : Matrix I I K} (hA : IsSemiSeparableRankLe s A)
    (hB : IsSemiSeparableRankLe r B) (rows : Fin m → I) (cols : Fin n → I)
    (hlt : ∀ i j, rows i < cols j) :
    ((A * B).submatrix rows cols).rank ≤ r + s := by
  rcases m with _ | m
  · exact (Matrix.rank_le_card_height _).trans (by simp)
  rcases n with _ | n
  · exact (Matrix.rank_le_card_width _).trans (by simp)
  let M : I := Finset.univ.sup' Finset.univ_nonempty rows
  have hle : ∀ i, rows i ≤ M := fun i ↦ Finset.le_sup' rows (Finset.mem_univ i)
  have hMlt : ∀ j, M < cols j := fun j ↦
    (Finset.sup'_lt_iff Finset.univ_nonempty).mpr fun i _ ↦ hlt i j
  let A₁ : Matrix (Fin (m + 1)) {k : I // k ≤ M} K := A.submatrix rows Subtype.val
  let B₁ : Matrix {k : I // k ≤ M} (Fin (n + 1)) K := B.submatrix Subtype.val cols
  let A₂ : Matrix (Fin (m + 1)) {k : I // ¬ k ≤ M} K := A.submatrix rows Subtype.val
  let B₂ : Matrix {k : I // ¬ k ≤ M} (Fin (n + 1)) K := B.submatrix Subtype.val cols
  have hsplit : (A * B).submatrix rows cols = A₁ * B₁ + A₂ * B₂ := by
    ext i j
    simp only [submatrix_apply, Matrix.add_apply, Matrix.mul_apply, A₁, B₁, A₂, B₂]
    exact (Fintype.sum_subtype_add_sum_subtype (· ≤ M) fun k ↦ A (rows i) k * B k (cols j)).symm
  rw [hsplit]
  have hB₁ : B₁.rank ≤ r :=
    hB.rank_submatrix_le Subtype.val cols (Or.inl fun k j ↦ k.prop.trans_lt (hMlt j))
  have hA₂ : A₂.rank ≤ s :=
    hA.rank_submatrix_le rows Subtype.val
      (Or.inl fun i k ↦ (hle i).trans_lt (not_le.mp k.prop))
  exact (Matrix.rank_add_le _ _).trans
    (Nat.add_le_add ((Matrix.rank_mul_le_right A₁ B₁).trans hB₁)
      ((Matrix.rank_mul_le_left A₂ B₂).trans hA₂))

/-- On a finite linearly ordered index set over a field, if `A` has semi-separable submatrix rank
at most `s` and `B` has semi-separable submatrix rank at most `r`, then `A * B` has semi-separable
submatrix rank at most `r + s`. -/
theorem IsSemiSeparableRankLe.mul {I K : Type*} [LinearOrder I] [Fintype I] [Field K]
    {s r : ℕ} {A B : Matrix I I K} (hA : IsSemiSeparableRankLe s A)
    (hB : IsSemiSeparableRankLe r B) :
    IsSemiSeparableRankLe (r + s) (A * B) := by
  intro m n rows cols hsep
  rcases hsep with hlt | hgt
  · exact rank_submatrix_mul_le_of_lt hA hB rows cols hlt
  · have htr : ((A * B).submatrix rows cols).rank = ((Bᵀ * Aᵀ).submatrix cols rows).rank := by
      rw [← Matrix.rank_transpose ((A * B).submatrix rows cols)]
      congr 1
      ext i j
      simp [Matrix.mul_apply, mul_comm]
    rw [htr, Nat.add_comm]
    exact rank_submatrix_mul_le_of_lt hB.transpose hA.transpose cols rows fun j i ↦ hgt i j

/-- Pointwise set multiplication satisfies
$\mathbf{T}_{I, s} \cdot \mathbf{T}_{I, r} \subseteq \mathbf{T}_{I, r + s}$ on finite linearly
ordered index sets over a field. -/
theorem semiSeparableSetLe_mul_subset (I K : Type*) [LinearOrder I] [Fintype I] [Field K]
    (s r : ℕ) :
    semiSeparableSetLe I K s * semiSeparableSetLe I K r ⊆ semiSeparableSetLe I K (r + s) := by
  rintro _ ⟨A, hA, B, hB, rfl⟩
  exact hA.mul hB

private lemma sum_univ_split_diag {I α : Type*} [LinearOrder I] [Fintype I] [AddCommMonoid α]
    (n : I) (φ : I → α) :
    ∑ k : I, φ k =
      (∑ k ∈ Finset.univ.filter (· < n), φ k) + φ n +
      (∑ k ∈ Finset.univ.filter (n < ·), φ k) := by
  rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (· ≤ n)]
  congr 1
  · have hpart : Finset.univ.filter (· ≤ n) =
        Finset.univ.filter (· < n) ∪ {n} := by
      ext k
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
        Finset.mem_singleton, le_iff_lt_or_eq]
    rw [hpart, Finset.sum_union]
    · simp
    · simp
  · congr 1
    ext k
    simp [not_le]

private lemma sum_univ_split_of_lt {I α : Type*} [LinearOrder I] [Fintype I] [AddCommMonoid α]
    {x y : I} (hxy : x < y) (φ : I → α) :
    ∑ k : I, φ k =
      (∑ k ∈ Finset.univ.filter (· < x), φ k) + φ x +
      (∑ k ∈ Finset.univ.filter (fun k ↦ x < k ∧ k < y), φ k) + φ y +
      (∑ k ∈ Finset.univ.filter (y < ·), φ k) := by
  rw [sum_univ_split_diag y φ]
  have hsub : Finset.univ.filter (· < y) =
      (Finset.univ.filter (· < x) ∪ {x}) ∪
        Finset.univ.filter (fun k ↦ x < k ∧ k < y) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union,
      Finset.mem_singleton]
    refine ⟨fun hky ↦ ?_, ?_⟩
    · rcases lt_trichotomy k x with hkx | rfl | hxk
      · exact Or.inl (Or.inl hkx)
      · exact Or.inl (Or.inr rfl)
      · exact Or.inr ⟨hxk, hky⟩
    · rintro ((hkx | rfl) | ⟨_, hky⟩)
      · exact hkx.trans hxy
      · exact hxy
      · exact hky
  have hdisj₁ : Disjoint (Finset.univ.filter (· < x) ∪ {x})
      (Finset.univ.filter (fun k ↦ x < k ∧ k < y)) := by
    rw [Finset.disjoint_left]
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_singleton]
    rintro k (hkx | rfl) ⟨hxk, _⟩
    · exact hkx.not_gt hxk
    · exact hxk.false
  rw [hsub, Finset.sum_union hdisj₁, Finset.sum_union (by simp)]
  simp [add_assoc]

private lemma sum_filter_Ioo_eq_sub {I α : Type*} [LinearOrder I] [Fintype I] [AddCommGroup α]
    {x y : I} (hxy : x < y) (ψ : I → α) :
    ∑ k ∈ Finset.univ.filter (fun k ↦ x < k ∧ k < y), ψ k =
      (∑ k ∈ Finset.univ.filter (· < y), ψ k) -
      (∑ k ∈ Finset.univ.filter (· ≤ x), ψ k) := by
  have hpart : Finset.univ.filter (· < y) =
      Finset.univ.filter (· ≤ x) ∪ Finset.univ.filter (fun k ↦ x < k ∧ k < y) := by
    ext k
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_union]
    exact ⟨fun hky ↦ (le_or_gt k x).imp id (fun hxk ↦ ⟨hxk, hky⟩),
      fun h ↦ h.elim (fun hkx ↦ hkx.trans_lt hxy) And.right⟩
  have hdisj : Disjoint (Finset.univ.filter (· ≤ x))
      (Finset.univ.filter (fun k ↦ x < k ∧ k < y)) := by
    rw [Finset.disjoint_left]
    intro k hk₁ hk₂
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hk₁ hk₂
    exact hk₁.not_gt hk₂.1
  rw [hpart, Finset.sum_union hdisj, add_sub_cancel_left]

/-- Compressed `(r + s)`-generator for the product `G₁.toMatrix * G₂.toMatrix` of finite
semi-separable generators `G₁ : SemiSeparableGen I R s` and `G₂ : SemiSeparableGen I R r`,
grouping the `s * r` pairwise rank-2 products via `finSumFinEquiv` along shared left/right
factors. -/
@[nolint defsWithUnderscore]
def SemiSeparableGen.mulFin {I R : Type*} [LinearOrder I] [Fintype I] [CommRing R] {s r : ℕ}
    (G₁ : SemiSeparableGen I R s) (G₂ : SemiSeparableGen I R r) :
    SemiSeparableGen I R (r + s) where
  upperRow := Sum.elim
    (fun ℓ m ↦
      (∑ k : Fin s, G₁.lowerRow k m *
        (∑ u ∈ Finset.univ.filter (· < m), G₁.lowerCol k u * G₂.upperRow ℓ u)) +
      G₁.diag m * G₂.upperRow ℓ m -
      (∑ k : Fin s, G₁.upperRow k m *
        (∑ u ∈ Finset.univ.filter (· ≤ m), G₁.upperCol k u * G₂.upperRow ℓ u)))
    G₁.upperRow ∘ finSumFinEquiv.symm
  upperCol := Sum.elim
    G₂.upperCol
    (fun k n ↦
      (∑ ℓ : Fin r, G₂.upperCol ℓ n *
        (∑ u ∈ Finset.univ.filter (· < n), G₁.upperCol k u * G₂.upperRow ℓ u)) +
      G₁.upperCol k n * G₂.diag n +
      (∑ ℓ : Fin r, G₂.lowerCol ℓ n *
        (∑ u ∈ Finset.univ.filter (n < ·), G₁.upperCol k u * G₂.lowerRow ℓ u))) ∘
      finSumFinEquiv.symm
  diag := fun n ↦
    (∑ k : Fin s, ∑ ℓ : Fin r, G₁.lowerRow k n * G₂.upperCol ℓ n *
      (∑ u ∈ Finset.univ.filter (· < n), G₁.lowerCol k u * G₂.upperRow ℓ u)) +
    G₁.diag n * G₂.diag n +
    (∑ k : Fin s, ∑ ℓ : Fin r, G₁.upperRow k n * G₂.lowerCol ℓ n *
      (∑ u ∈ Finset.univ.filter (n < ·), G₁.upperCol k u * G₂.lowerRow ℓ u))
  lowerRow := Sum.elim
    (fun ℓ m ↦
      (∑ k : Fin s, G₁.lowerRow k m *
        (∑ u ∈ Finset.univ.filter (· < m), G₁.lowerCol k u * G₂.lowerRow ℓ u)) +
      G₁.diag m * G₂.lowerRow ℓ m +
      (∑ k : Fin s, G₁.upperRow k m *
        (∑ u ∈ Finset.univ.filter (m < ·), G₁.upperCol k u * G₂.lowerRow ℓ u)))
    G₁.lowerRow ∘ finSumFinEquiv.symm
  lowerCol := Sum.elim
    G₂.lowerCol
    (fun k n ↦
      (∑ ℓ : Fin r, G₂.upperCol ℓ n *
        (∑ u ∈ Finset.univ.filter (· < n), G₁.lowerCol k u * G₂.upperRow ℓ u)) +
      G₁.lowerCol k n * G₂.diag n -
      (∑ ℓ : Fin r, G₂.lowerCol ℓ n *
        (∑ u ∈ Finset.univ.filter (· ≤ n), G₁.lowerCol k u * G₂.lowerRow ℓ u))) ∘
      finSumFinEquiv.symm

/-- The matrix assembled from `G₁.mulFin G₂` equals `G₁.toMatrix * G₂.toMatrix` for all
`s, r : ℕ`. -/
theorem SemiSeparableGen.toMatrix_mulFin {I R : Type*} [LinearOrder I] [Fintype I] [CommRing R]
    {s r : ℕ} (G₁ : SemiSeparableGen I R s) (G₂ : SemiSeparableGen I R r) :
    (G₁.mulFin G₂).toMatrix = G₁.toMatrix * G₂.toMatrix := by
  ext m n
  rw [Matrix.mul_apply]
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · rw [SemiSeparableGen.toMatrix_apply_of_lt _ hmn, sum_univ_split_of_lt hmn]
    have h₁ : ∑ u ∈ Finset.univ.filter (· < m), G₁.toMatrix m u * G₂.toMatrix u n =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.lowerRow k m * G₂.upperCol ℓ n *
          (∑ u ∈ Finset.univ.filter (· < m), G₁.lowerCol k u * G₂.upperRow ℓ u) := by
      rw [← sum_finset_mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        have hum : u < m := (Finset.mem_filter.mp hu).2
        rw [G₁.toMatrix_apply_of_gt hum, G₂.toMatrix_apply_of_lt (hum.trans hmn)]
    have h₂ : ∑ u ∈ Finset.univ.filter (fun u ↦ m < u ∧ u < n),
          G₁.toMatrix m u * G₂.toMatrix u n =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.upperRow k m * G₂.upperCol ℓ n *
          ((∑ u ∈ Finset.univ.filter (· < n), G₁.upperCol k u * G₂.upperRow ℓ u) -
           (∑ u ∈ Finset.univ.filter (· ≤ m), G₁.upperCol k u * G₂.upperRow ℓ u)) := by
      simp_rw [← sum_filter_Ioo_eq_sub hmn]
      rw [← sum_finset_mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        obtain ⟨hmu, hun⟩ := (Finset.mem_filter.mp hu).2
        rw [G₁.toMatrix_apply_of_lt hmu, G₂.toMatrix_apply_of_lt hun]
    have h₃ : ∑ u ∈ Finset.univ.filter (n < ·), G₁.toMatrix m u * G₂.toMatrix u n =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.upperRow k m * G₂.lowerCol ℓ n *
          (∑ u ∈ Finset.univ.filter (n < ·), G₁.upperCol k u * G₂.lowerRow ℓ u) := by
      rw [← sum_finset_mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        have hnu : n < u := (Finset.mem_filter.mp hu).2
        rw [G₁.toMatrix_apply_of_lt (hmn.trans hnu), G₂.toMatrix_apply_of_gt hnu]
    rw [h₁, h₂, h₃, G₁.toMatrix_apply_diag, G₂.toMatrix_apply_of_lt hmn,
      G₁.toMatrix_apply_of_lt hmn, G₂.toMatrix_apply_diag, SemiSeparableGen.mulFin]
    exact (sum_fin_add_elim _ _ _ _ m n).trans
      (upper_five_split_identity _ _ _ _ _ _ _ _ _ _ _ _).symm
  · rw [SemiSeparableGen.toMatrix_apply_diag, sum_univ_split_diag m]
    have h₁ : ∑ u ∈ Finset.univ.filter (· < m), G₁.toMatrix m u * G₂.toMatrix u m =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.lowerRow k m * G₂.upperCol ℓ m *
          (∑ u ∈ Finset.univ.filter (· < m), G₁.lowerCol k u * G₂.upperRow ℓ u) := by
      rw [← sum_finset_mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        have hum : u < m := (Finset.mem_filter.mp hu).2
        rw [G₁.toMatrix_apply_of_gt hum, G₂.toMatrix_apply_of_lt hum]
    have h₃ : ∑ u ∈ Finset.univ.filter (m < ·), G₁.toMatrix m u * G₂.toMatrix u m =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.upperRow k m * G₂.lowerCol ℓ m *
          (∑ u ∈ Finset.univ.filter (m < ·), G₁.upperCol k u * G₂.lowerRow ℓ u) := by
      rw [← sum_finset_mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        have hmu : m < u := (Finset.mem_filter.mp hu).2
        rw [G₁.toMatrix_apply_of_lt hmu, G₂.toMatrix_apply_of_gt hmu]
    rw [h₁, h₃, G₁.toMatrix_apply_diag, G₂.toMatrix_apply_diag, SemiSeparableGen.mulFin]
  · rw [SemiSeparableGen.toMatrix_apply_of_gt _ hnm, sum_univ_split_of_lt hnm]
    have h₁ : ∑ u ∈ Finset.univ.filter (· < n), G₁.toMatrix m u * G₂.toMatrix u n =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.lowerRow k m * G₂.upperCol ℓ n *
          (∑ u ∈ Finset.univ.filter (· < n), G₁.lowerCol k u * G₂.upperRow ℓ u) := by
      rw [← sum_finset_mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        have hun : u < n := (Finset.mem_filter.mp hu).2
        rw [G₁.toMatrix_apply_of_gt (hun.trans hnm), G₂.toMatrix_apply_of_lt hun]
    have h₂ : ∑ u ∈ Finset.univ.filter (fun u ↦ n < u ∧ u < m),
          G₁.toMatrix m u * G₂.toMatrix u n =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.lowerRow k m * G₂.lowerCol ℓ n *
          ((∑ u ∈ Finset.univ.filter (· < m), G₁.lowerCol k u * G₂.lowerRow ℓ u) -
           (∑ u ∈ Finset.univ.filter (· ≤ n), G₁.lowerCol k u * G₂.lowerRow ℓ u)) := by
      simp_rw [← sum_filter_Ioo_eq_sub hnm]
      rw [← sum_finset_mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        obtain ⟨hnu, hum⟩ := (Finset.mem_filter.mp hu).2
        rw [G₁.toMatrix_apply_of_gt hum, G₂.toMatrix_apply_of_gt hnu]
    have h₃ : ∑ u ∈ Finset.univ.filter (m < ·), G₁.toMatrix m u * G₂.toMatrix u n =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.upperRow k m * G₂.lowerCol ℓ n *
          (∑ u ∈ Finset.univ.filter (m < ·), G₁.upperCol k u * G₂.lowerRow ℓ u) := by
      rw [← sum_finset_mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        have hmu : m < u := (Finset.mem_filter.mp hu).2
        rw [G₁.toMatrix_apply_of_lt hmu, G₂.toMatrix_apply_of_gt (hnm.trans hmu)]
    rw [h₁, h₂, h₃, G₁.toMatrix_apply_of_gt hnm, G₂.toMatrix_apply_diag,
      G₁.toMatrix_apply_diag, G₂.toMatrix_apply_of_gt hnm, SemiSeparableGen.mulFin]
    exact (sum_fin_add_elim _ _ _ _ m n).trans
      (lower_five_split_identity _ _ _ _ _ _ _ _ _ _ _ _).symm

/-- On a finite linearly ordered index set over a commutative ring, the product of an
off-diagonal semiseparable matrix of rank `s` and an off-diagonal semiseparable matrix of rank
`r` is off-diagonal semiseparable of rank `r + s`. -/
theorem isOffDiagSemiseparable_mul {I R : Type*} [LinearOrder I] [Fintype I] [CommRing R]
    {s r : ℕ} {A B : Matrix I I R} (hA : Matrix.IsOffDiagSemiseparable s A)
    (hB : Matrix.IsOffDiagSemiseparable r B) :
    Matrix.IsOffDiagSemiseparable (r + s) (A * B) := by
  obtain ⟨G₁, rfl⟩ := (exists_semiSeparableGen_iff_isOffDiagSemiseparable s A).mpr hA
  obtain ⟨G₂, rfl⟩ := (exists_semiSeparableGen_iff_isOffDiagSemiseparable r B).mpr hB
  rw [← G₁.toMatrix_mulFin G₂]
  exact (G₁.mulFin G₂).isOffDiagSemiseparable_toMatrix

/-- Explicit rank-2 semi-separable generator for the product of two rank-1 semi-separable
generators `G₁, G₂ : SemiSeparableGen I R 1` on a finite linearly ordered index set. -/
@[nolint defsWithUnderscore]
def SemiSeparableGen.mulRankOneFin {I R : Type*} [LinearOrder I] [Fintype I] [CommRing R]
    (G₁ G₂ : SemiSeparableGen I R 1) : SemiSeparableGen I R 2 where
  upperRow := ![
    fun m ↦
      G₁.lowerRow 0 m * (∑ k ∈ Finset.univ.filter (· < m), G₁.lowerCol 0 k * G₂.upperRow 0 k) +
      G₁.diag m * G₂.upperRow 0 m -
      G₁.upperRow 0 m * (∑ k ∈ Finset.univ.filter (· ≤ m), G₁.upperCol 0 k * G₂.upperRow 0 k),
    G₁.upperRow 0]
  upperCol := ![
    G₂.upperCol 0,
    fun n ↦
      G₂.upperCol 0 n * (∑ k ∈ Finset.univ.filter (· < n), G₁.upperCol 0 k * G₂.upperRow 0 k) +
      G₁.upperCol 0 n * G₂.diag n +
      G₂.lowerCol 0 n * (∑ k ∈ Finset.univ.filter (n < ·), G₁.upperCol 0 k * G₂.lowerRow 0 k)]
  diag := fun n ↦
    G₁.lowerRow 0 n * G₂.upperCol 0 n *
      (∑ k ∈ Finset.univ.filter (· < n), G₁.lowerCol 0 k * G₂.upperRow 0 k) +
    G₁.diag n * G₂.diag n +
    G₁.upperRow 0 n * G₂.lowerCol 0 n *
      (∑ k ∈ Finset.univ.filter (n < ·), G₁.upperCol 0 k * G₂.lowerRow 0 k)
  lowerRow := ![
    G₁.lowerRow 0,
    fun m ↦
      G₁.lowerRow 0 m * (∑ k ∈ Finset.univ.filter (· < m), G₁.lowerCol 0 k * G₂.lowerRow 0 k) +
      G₁.diag m * G₂.lowerRow 0 m +
      G₁.upperRow 0 m * (∑ k ∈ Finset.univ.filter (m < ·), G₁.upperCol 0 k * G₂.lowerRow 0 k)]
  lowerCol := ![
    fun n ↦
      G₂.upperCol 0 n * (∑ k ∈ Finset.univ.filter (· < n), G₁.lowerCol 0 k * G₂.upperRow 0 k) +
      G₁.lowerCol 0 n * G₂.diag n -
      G₂.lowerCol 0 n * (∑ k ∈ Finset.univ.filter (· ≤ n), G₁.lowerCol 0 k * G₂.lowerRow 0 k),
    G₂.lowerCol 0]

/-- The matrix assembled from `G₁.mulRankOneFin G₂` equals the matrix product
`G₁.toMatrix * G₂.toMatrix`. -/
theorem SemiSeparableGen.toMatrix_mulRankOneFin {I R : Type*} [LinearOrder I] [Fintype I]
    [CommRing R] (G₁ G₂ : SemiSeparableGen I R 1) :
    (G₁.mulRankOneFin G₂).toMatrix = G₁.toMatrix * G₂.toMatrix := by
  rw [← G₁.toMatrix_mulFin G₂]
  ext m n
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · rw [SemiSeparableGen.toMatrix_apply_of_lt _ hmn, SemiSeparableGen.toMatrix_apply_of_lt _ hmn,
      Fin.sum_univ_two, SemiSeparableGen.mulFin]
    dsimp only [Function.comp_apply]
    rw [sum_fin_add_elim]
    simp [SemiSeparableGen.mulRankOneFin]
  · simp [SemiSeparableGen.mulRankOneFin, SemiSeparableGen.mulFin]
  · rw [SemiSeparableGen.toMatrix_apply_of_gt _ hnm, SemiSeparableGen.toMatrix_apply_of_gt _ hnm,
      Fin.sum_univ_two, SemiSeparableGen.mulFin]
    dsimp only [Function.comp_apply]
    rw [sum_fin_add_elim]
    simp [SemiSeparableGen.mulRankOneFin, add_comm]

end FiniteProducts

/-! ### 3. Infinite-Dimensional (`ℕ`-Indexed) Products of Semi-Separable Matrices -/

section InfiniteProducts

/-- Conditional (partial-sum) convergence of a real series `∑_{k=0}^∞ f k`: there exists `L : ℝ`
such that the partial sums `N ↦ ∑ k ∈ Finset.range N, f k` tend to `L` as `N → ∞`. -/
@[expose, nolint defsWithUnderscore]
def PartialSumConverges (f : ℕ → ℝ) : Prop :=
  ∃ L : ℝ, Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f k) Filter.atTop (𝓝 L)

theorem partialSumConverges_def (f : ℕ → ℝ) :
    PartialSumConverges f ↔
      ∃ L : ℝ, Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f k) Filter.atTop (𝓝 L) :=
  Iff.rfl

/-- Conditional partial-sum limit `lim_{N → ∞} ∑_{k=0}^{N-1} f k` of `f : ℕ → ℝ` (equal to the
unique limit whenever `PartialSumConverges f` holds). -/
@[expose, nolint defsWithUnderscore]
noncomputable def partialSumLimit (f : ℕ → ℝ) : ℝ :=
  limUnder Filter.atTop fun N : ℕ ↦ ∑ k ∈ Finset.range N, f k

theorem partialSumLimit_def (f : ℕ → ℝ) :
    partialSumLimit f = limUnder Filter.atTop fun N : ℕ ↦ ∑ k ∈ Finset.range N, f k :=
  rfl

/-- Uniqueness characterization of `partialSumLimit`: if the partial sums converge to `L`, then
`partialSumLimit f = L`. -/
theorem partialSumLimit_eq_of_tendsto {f : ℕ → ℝ} {L : ℝ}
    (hL : Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f k) Filter.atTop (𝓝 L)) :
    partialSumLimit f = L :=
  hL.limUnder_eq

/-- Whenever `PartialSumConverges f` holds, the partial sums tend to `partialSumLimit f`. -/
theorem PartialSumConverges.tendsto_partialSumLimit {f : ℕ → ℝ} (hf : PartialSumConverges f) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, f k) Filter.atTop
      (𝓝 (partialSumLimit f)) := by
  obtain ⟨L, hL⟩ := hf
  simpa [partialSumLimit_eq_of_tendsto hL] using hL

/-- Unconditional summability in `ℝ` implies conditional partial-sum convergence. -/
theorem partialSumConverges_of_summable {f : ℕ → ℝ} (hf : Summable f) :
    PartialSumConverges f :=
  ⟨∑' k : ℕ, f k, hf.hasSum.tendsto_sum_nat⟩

/-- For any unconditionally summable series in `ℝ`, `partialSumLimit f` equals `∑' k, f k`. -/
theorem partialSumLimit_eq_tsum_of_summable {f : ℕ → ℝ} (hf : Summable f) :
    partialSumLimit f = ∑' k : ℕ, f k :=
  partialSumLimit_eq_of_tendsto hf.hasSum.tendsto_sum_nat

/-- For a nonnegative real series, conditional partial-sum convergence is equivalent to
unconditional summability. -/
theorem partialSumConverges_iff_summable_of_nonneg {f : ℕ → ℝ} (hf : ∀ k : ℕ, 0 ≤ f k) :
    PartialSumConverges f ↔ Summable f := by
  refine ⟨fun ⟨L, hL⟩ ↦ ?_, partialSumConverges_of_summable⟩
  refine summable_of_sum_range_le (c := L) hf fun N ↦ ?_
  have hmono : Monotone fun M : ℕ ↦ ∑ k ∈ Finset.range M, f k :=
    monotone_nat_of_le_succ fun M ↦ by
      rw [Finset.sum_range_succ]
      linarith [hf M]
  exact ge_of_tendsto hL (Filter.eventually_atTop.mpr ⟨N, fun M hNM ↦ hmono hNM⟩)

/-- For a nonpositive real series, conditional partial-sum convergence is equivalent to
unconditional summability. -/
theorem partialSumConverges_iff_summable_of_nonpos {f : ℕ → ℝ} (hf : ∀ k : ℕ, f k ≤ 0) :
    PartialSumConverges f ↔ Summable f := by
  have hneg : PartialSumConverges (fun k ↦ -f k) ↔ Summable (fun k ↦ -f k) :=
    partialSumConverges_iff_summable_of_nonneg fun k ↦ neg_nonneg.mpr (hf k)
  rw [← summable_neg_iff]
  refine ⟨fun ⟨L, hL⟩ ↦ hneg.mp ⟨-L, ?_⟩, fun h ↦
    partialSumConverges_of_summable (summable_neg_iff.mp h)⟩
  simpa [Finset.sum_neg_distrib] using hL.neg

private lemma sum_range_add_eq (f : ℕ → ℝ) (N M : ℕ) :
    ∑ j ∈ Finset.range M, f (j + N) =
      (∑ u ∈ Finset.range (M + N), f u) - ∑ u ∈ Finset.range N, f u := by
  have h := Finset.sum_range_add f N M
  simp only [add_comm N] at h
  linarith

/-- Shifting a series by `N` preserves conditional partial-sum convergence. -/
theorem partialSumConverges_nat_add_iff {f : ℕ → ℝ} (N : ℕ) :
    PartialSumConverges (fun j : ℕ ↦ f (j + N)) ↔ PartialSumConverges f := by
  constructor
  · rintro ⟨L, hL⟩
    refine ⟨L + ∑ u ∈ Finset.range N, f u, ?_⟩
    have hshift : Filter.Tendsto (fun M : ℕ ↦ ∑ u ∈ Finset.range (M + N), f u)
        Filter.atTop (𝓝 (L + ∑ u ∈ Finset.range N, f u)) := by
      refine (hL.add_const (∑ u ∈ Finset.range N, f u)).congr fun M ↦ ?_
      rw [sum_range_add_eq, sub_add_cancel]
    exact (Filter.tendsto_add_atTop_iff_nat N).mp hshift
  · rintro ⟨L, hL⟩
    refine ⟨L - ∑ u ∈ Finset.range N, f u, ?_⟩
    have hshift : Filter.Tendsto (fun M : ℕ ↦ ∑ u ∈ Finset.range (M + N), f u)
        Filter.atTop (𝓝 L) :=
      (Filter.tendsto_add_atTop_iff_nat N).mpr hL
    exact (hshift.sub_const _).congr fun M ↦ (sum_range_add_eq f N M).symm

/-- Tail splitting of `partialSumLimit` at index `N` under `PartialSumConverges f`. -/
theorem partialSumLimit_eq_sum_add_partialSumLimit_nat_add {f : ℕ → ℝ}
    (hf : PartialSumConverges f) (N : ℕ) :
    partialSumLimit f =
      (∑ u ∈ Finset.range N, f u) + partialSumLimit (fun j : ℕ ↦ f (j + N)) := by
  have hL := hf.tendsto_partialSumLimit
  have hshift : Filter.Tendsto (fun M : ℕ ↦ ∑ u ∈ Finset.range (M + N), f u)
      Filter.atTop (𝓝 (partialSumLimit f)) :=
    (Filter.tendsto_add_atTop_iff_nat N).mpr hL
  have htail : Filter.Tendsto (fun M : ℕ ↦ ∑ j ∈ Finset.range M, f (j + N))
      Filter.atTop (𝓝 (partialSumLimit f - ∑ u ∈ Finset.range N, f u)) :=
    (hshift.sub_const _).congr fun M ↦ (sum_range_add_eq f N M).symm
  rw [partialSumLimit_eq_of_tendsto htail]
  ring

private lemma partialSumConverges_const_mul {f : ℕ → ℝ} (c : ℝ)
    (hf : PartialSumConverges f) :
    PartialSumConverges (fun k : ℕ ↦ c * f k) := by
  refine ⟨c * partialSumLimit f, ?_⟩
  simpa [Finset.mul_sum] using tendsto_const_nhds.mul hf.tendsto_partialSumLimit

private lemma partialSumLimit_const_mul {f : ℕ → ℝ} (c : ℝ)
    (hf : PartialSumConverges f) :
    partialSumLimit (fun k : ℕ ↦ c * f k) = c * partialSumLimit f :=
  partialSumLimit_eq_of_tendsto (by
    simpa [Finset.mul_sum] using tendsto_const_nhds.mul hf.tendsto_partialSumLimit)

private lemma tendsto_sum_finset_partialSums {ι : Type*} (S : Finset ι) (F : ι → ℕ → ℝ)
    (hF : ∀ i ∈ S, PartialSumConverges (F i)) :
    Filter.Tendsto (fun N : ℕ ↦ ∑ k ∈ Finset.range N, ∑ i ∈ S, F i k) Filter.atTop
      (𝓝 (∑ i ∈ S, partialSumLimit (F i))) := by
  induction S using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih =>
    have ha' : PartialSumConverges (F a) := hF a (Finset.mem_cons_self a s)
    have hs' : ∀ i ∈ s, PartialSumConverges (F i) :=
      fun i hi ↦ hF i (Finset.mem_cons_of_mem hi)
    have hsum := ha'.tendsto_partialSumLimit.add (ih hs')
    simp only [Finset.sum_cons]
    refine hsum.congr fun N ↦ ?_
    simp only [Finset.sum_add_distrib]

private lemma partialSumConverges_finset_sum {ι : Type*} (S : Finset ι) (F : ι → ℕ → ℝ)
    (hF : ∀ i ∈ S, PartialSumConverges (F i)) :
    PartialSumConverges (fun k : ℕ ↦ ∑ i ∈ S, F i k) :=
  ⟨∑ i ∈ S, partialSumLimit (F i), tendsto_sum_finset_partialSums S F hF⟩

private lemma partialSumLimit_finset_sum {ι : Type*} (S : Finset ι) (F : ι → ℕ → ℝ)
    (hF : ∀ i ∈ S, PartialSumConverges (F i)) :
    partialSumLimit (fun k : ℕ ↦ ∑ i ∈ S, F i k) = ∑ i ∈ S, partialSumLimit (F i) :=
  partialSumLimit_eq_of_tendsto (tendsto_sum_finset_partialSums S F hF)

private lemma partialSumLimit_congr {f g : ℕ → ℝ} (h : ∀ j : ℕ, f j = g j) :
    partialSumLimit f = partialSumLimit g := by
  have hfun : f = g := funext h
  rw [hfun]

/-- Entrywise infinite-dimensional product of `ℕ`-indexed real matrices via conditional
partial-sum limits: `(infMatrixMul A B) m n = lim_{N → ∞} ∑_{k=0}^{N-1} A m k * B k n`
whenever `InfMatrixMulConverges A B` holds. -/
@[expose, nolint defsWithUnderscore]
noncomputable def infMatrixMul (A B : Matrix ℕ ℕ ℝ) : Matrix ℕ ℕ ℝ :=
  Matrix.of fun m n ↦ partialSumLimit fun k : ℕ ↦ A m k * B k n

theorem infMatrixMul_def (A B : Matrix ℕ ℕ ℝ) :
    infMatrixMul A B = Matrix.of fun m n ↦ partialSumLimit fun k : ℕ ↦ A m k * B k n :=
  rfl

@[simp, grind =]
theorem infMatrixMul_apply (A B : Matrix ℕ ℕ ℝ) (m n : ℕ) :
    infMatrixMul A B m n = partialSumLimit fun k : ℕ ↦ A m k * B k n :=
  rfl

/-- Conditional entrywise partial-sum convergence of the infinite-dimensional matrix product
`infMatrixMul A B`: for every `m, n : ℕ`, the partial sums `N ↦ ∑ k ∈ Finset.range N, A m k * B k n`
converge in `ℝ`. -/
@[nolint defsWithUnderscore]
def InfMatrixMulConverges (A B : Matrix ℕ ℕ ℝ) : Prop :=
  ∀ m n : ℕ, PartialSumConverges fun k : ℕ ↦ A m k * B k n

theorem infMatrixMulConverges_def (A B : Matrix ℕ ℕ ℝ) :
    InfMatrixMulConverges A B ↔
      ∀ m n : ℕ, PartialSumConverges fun k : ℕ ↦ A m k * B k n :=
  Iff.rfl

@[simp, grind =]
theorem infMatrixMulConverges_iff {A B : Matrix ℕ ℕ ℝ} :
    InfMatrixMulConverges A B ↔
      ∀ m n : ℕ, PartialSumConverges fun k : ℕ ↦ A m k * B k n :=
  Iff.rfl

/-- Unconditional entrywise summability of the infinite-dimensional matrix product
`infMatrixMul A B`: for every `m, n : ℕ`, the series `k ↦ A m k * B k n` is summable in `ℝ`. -/
@[nolint defsWithUnderscore]
def InfMatrixMulSummable (A B : Matrix ℕ ℕ ℝ) : Prop :=
  ∀ m n : ℕ, Summable fun k : ℕ ↦ A m k * B k n

theorem infMatrixMulSummable_def (A B : Matrix ℕ ℕ ℝ) :
    InfMatrixMulSummable A B ↔ ∀ m n : ℕ, Summable fun k : ℕ ↦ A m k * B k n :=
  Iff.rfl

@[simp, grind =]
theorem infMatrixMulSummable_iff {A B : Matrix ℕ ℕ ℝ} :
    InfMatrixMulSummable A B ↔ ∀ m n : ℕ, Summable fun k : ℕ ↦ A m k * B k n :=
  Iff.rfl

/-- Unconditional entrywise summability implies conditional entrywise partial-sum convergence. -/
theorem InfMatrixMulSummable.infMatrixMulConverges {A B : Matrix ℕ ℕ ℝ}
    (h : InfMatrixMulSummable A B) : InfMatrixMulConverges A B :=
  fun m n ↦ partialSumConverges_of_summable (h m n)

/-- Whenever `k ↦ A m k * B k n` is unconditionally summable in `ℝ`, `infMatrixMul A B m n`
equals the `tsum` `∑' k : ℕ, A m k * B k n`. -/
theorem infMatrixMul_apply_of_summable {A B : Matrix ℕ ℕ ℝ} {m n : ℕ}
    (h : Summable fun k : ℕ ↦ A m k * B k n) :
    infMatrixMul A B m n = ∑' k : ℕ, A m k * B k n :=
  partialSumLimit_eq_tsum_of_summable h

private lemma sum_range_succ_split_of_lt {α : Type*} [AddCommMonoid α] {x y : ℕ} (hxy : x < y)
    (φ : ℕ → α) :
    ∑ k ∈ Finset.range (y + 1), φ k =
      (∑ k ∈ Finset.range x, φ k) + φ x +
      (∑ k ∈ Finset.Ico (x + 1) y, φ k) + φ y := by
  rw [Finset.sum_range_succ, ← Finset.sum_range_add_sum_Ico φ (Nat.succ_le_of_lt hxy),
    Finset.sum_range_succ]

private lemma sum_Ico_eq_sub_range {α : Type*} [AddCommGroup α] {x y : ℕ} (hxy : x < y)
    (ψ : ℕ → α) :
    ∑ k ∈ Finset.Ico (x + 1) y, ψ k =
      (∑ k ∈ Finset.range y, ψ k) - (∑ k ∈ Finset.range (x + 1), ψ k) := by
  rw [← Finset.sum_range_add_sum_Ico ψ (Nat.succ_le_of_lt hxy), add_sub_cancel_left]

private lemma partialSumLimit_tail_mul_sum {s r : ℕ} (N : ℕ)
    (a : Fin s → ℝ) (b : Fin s → ℕ → ℝ) (s_row : Fin r → ℕ → ℝ) (t : Fin r → ℝ)
    (h : ∀ (k : Fin s) (ℓ : Fin r), PartialSumConverges fun n : ℕ ↦ b k n * s_row ℓ n) :
    partialSumLimit (fun j : ℕ ↦ (∑ k : Fin s, a k * b k (j + N)) *
        (∑ ℓ : Fin r, s_row ℓ (j + N) * t ℓ)) =
      ∑ k : Fin s, ∑ ℓ : Fin r, a k * t ℓ *
        partialSumLimit (fun j : ℕ ↦ b k (j + N) * s_row ℓ (j + N)) := by
  have hsum : ∀ (k : Fin s) (ℓ : Fin r),
      PartialSumConverges fun j : ℕ ↦ a k * t ℓ * (b k (j + N) * s_row ℓ (j + N)) :=
    fun k ℓ ↦ partialSumConverges_const_mul (a k * t ℓ)
      ((partialSumConverges_nat_add_iff N).mpr (h k ℓ))
  have hcongr : (fun j : ℕ ↦ (∑ k : Fin s, a k * b k (j + N)) *
        (∑ ℓ : Fin r, s_row ℓ (j + N) * t ℓ)) =
      fun j : ℕ ↦ ∑ k : Fin s, ∑ ℓ : Fin r,
        a k * t ℓ * (b k (j + N) * s_row ℓ (j + N)) := by
    ext j
    simp_rw [Finset.sum_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl fun k _ ↦ Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [hcongr, partialSumLimit_finset_sum Finset.univ _ fun k _ ↦
    partialSumConverges_finset_sum Finset.univ _ fun ℓ _ ↦ hsum k ℓ]
  refine Finset.sum_congr rfl fun k _ ↦ ?_
  rw [partialSumLimit_finset_sum Finset.univ _ fun ℓ _ ↦ hsum k ℓ]
  refine Finset.sum_congr rfl fun ℓ _ ↦ ?_
  exact partialSumLimit_const_mul (a k * t ℓ) ((partialSumConverges_nat_add_iff N).mpr (h k ℓ))

/-- Compressed `(r + s)`-generator for the infinite-dimensional product
`infMatrixMul G₁.toMatrix G₂.toMatrix` of `G₁ : SemiSeparableGen ℕ ℝ s` and
`G₂ : SemiSeparableGen ℕ ℝ r`, valid whenever `n ↦ G₁.upperCol k n * G₂.lowerRow ℓ n` converges
conditionally (in the sense of partial sums) for every `k` and `ℓ`. -/
@[nolint defsWithUnderscore]
noncomputable def SemiSeparableGen.mulNat {s r : ℕ}
    (G₁ : SemiSeparableGen ℕ ℝ s) (G₂ : SemiSeparableGen ℕ ℝ r) :
    SemiSeparableGen ℕ ℝ (r + s) where
  upperRow := Sum.elim
    (fun ℓ m ↦
      (∑ k : Fin s, G₁.lowerRow k m *
        (∑ u ∈ Finset.range m, G₁.lowerCol k u * G₂.upperRow ℓ u)) +
      G₁.diag m * G₂.upperRow ℓ m -
      (∑ k : Fin s, G₁.upperRow k m *
        (∑ u ∈ Finset.range (m + 1), G₁.upperCol k u * G₂.upperRow ℓ u)))
    G₁.upperRow ∘ finSumFinEquiv.symm
  upperCol := Sum.elim
    G₂.upperCol
    (fun k n ↦
      (∑ ℓ : Fin r, G₂.upperCol ℓ n *
        (∑ u ∈ Finset.range n, G₁.upperCol k u * G₂.upperRow ℓ u)) +
      G₁.upperCol k n * G₂.diag n +
      (∑ ℓ : Fin r, G₂.lowerCol ℓ n *
        partialSumLimit fun j : ℕ ↦ G₁.upperCol k (j + n + 1) * G₂.lowerRow ℓ (j + n + 1))) ∘
      finSumFinEquiv.symm
  diag := fun n ↦
    (∑ k : Fin s, ∑ ℓ : Fin r, G₁.lowerRow k n * G₂.upperCol ℓ n *
      (∑ u ∈ Finset.range n, G₁.lowerCol k u * G₂.upperRow ℓ u)) +
    G₁.diag n * G₂.diag n +
    (∑ k : Fin s, ∑ ℓ : Fin r, G₁.upperRow k n * G₂.lowerCol ℓ n *
      partialSumLimit fun j : ℕ ↦ G₁.upperCol k (j + n + 1) * G₂.lowerRow ℓ (j + n + 1))
  lowerRow := Sum.elim
    (fun ℓ m ↦
      (∑ k : Fin s, G₁.lowerRow k m *
        (∑ u ∈ Finset.range m, G₁.lowerCol k u * G₂.lowerRow ℓ u)) +
      G₁.diag m * G₂.lowerRow ℓ m +
      (∑ k : Fin s, G₁.upperRow k m *
        partialSumLimit fun j : ℕ ↦ G₁.upperCol k (j + m + 1) * G₂.lowerRow ℓ (j + m + 1)))
    G₁.lowerRow ∘ finSumFinEquiv.symm
  lowerCol := Sum.elim
    G₂.lowerCol
    (fun k n ↦
      (∑ ℓ : Fin r, G₂.upperCol ℓ n *
        (∑ u ∈ Finset.range n, G₁.lowerCol k u * G₂.upperRow ℓ u)) +
      G₁.lowerCol k n * G₂.diag n -
      (∑ ℓ : Fin r, G₂.lowerCol ℓ n *
        (∑ u ∈ Finset.range (n + 1), G₁.lowerCol k u * G₂.lowerRow ℓ u))) ∘
      finSumFinEquiv.symm

/-- Pairwise conditional partial-sum convergence of `n ↦ G₁.upperCol k n * G₂.lowerRow ℓ n`
implies entrywise conditional convergence `InfMatrixMulConverges G₁.toMatrix G₂.toMatrix`. -/
theorem SemiSeparableGen.infMatrixMulConverges_of_semiSeparableGen {s r : ℕ}
    {G₁ : SemiSeparableGen ℕ ℝ s} {G₂ : SemiSeparableGen ℕ ℝ r}
    (h : ∀ (k : Fin s) (ℓ : Fin r),
      PartialSumConverges fun n : ℕ ↦ G₁.upperCol k n * G₂.lowerRow ℓ n) :
    InfMatrixMulConverges G₁.toMatrix G₂.toMatrix := by
  intro m n
  let N := max m n + 1
  rw [← partialSumConverges_nat_add_iff N]
  have htail : (fun j : ℕ ↦ G₁.toMatrix m (j + N) * G₂.toMatrix (j + N) n) =
      fun j : ℕ ↦ ∑ k : Fin s, ∑ ℓ : Fin r,
        (G₁.upperRow k m * G₂.lowerCol ℓ n) *
          (G₁.upperCol k (j + N) * G₂.lowerRow ℓ (j + N)) := by
    ext j
    have hm : m < j + N := by omega
    have hn : n < j + N := by omega
    rw [G₁.toMatrix_apply_of_lt hm, G₂.toMatrix_apply_of_gt hn, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [htail]
  exact partialSumConverges_finset_sum Finset.univ _ fun k _ ↦
    partialSumConverges_finset_sum Finset.univ _ fun ℓ _ ↦
      partialSumConverges_const_mul _ ((partialSumConverges_nat_add_iff N).mpr (h k ℓ))

/-- Pairwise unconditional summability of `n ↦ G₁.upperCol k n * G₂.lowerRow ℓ n` implies
entrywise unconditional summability `InfMatrixMulSummable G₁.toMatrix G₂.toMatrix`. -/
theorem SemiSeparableGen.infMatrixMulSummable_of_semiSeparableGen {s r : ℕ}
    {G₁ : SemiSeparableGen ℕ ℝ s} {G₂ : SemiSeparableGen ℕ ℝ r}
    (h : ∀ (k : Fin s) (ℓ : Fin r),
      Summable fun n : ℕ ↦ G₁.upperCol k n * G₂.lowerRow ℓ n) :
    InfMatrixMulSummable G₁.toMatrix G₂.toMatrix := by
  intro m n
  let N := max m n + 1
  rw [← summable_nat_add_iff N]
  have htail : (fun j : ℕ ↦ G₁.toMatrix m (j + N) * G₂.toMatrix (j + N) n) =
      fun j : ℕ ↦ ∑ k : Fin s, ∑ ℓ : Fin r,
        (G₁.upperRow k m * G₂.lowerCol ℓ n) *
          (G₁.upperCol k (j + N) * G₂.lowerRow ℓ (j + N)) := by
    ext j
    have hm : m < j + N := by omega
    have hn : n < j + N := by omega
    rw [G₁.toMatrix_apply_of_lt hm, G₂.toMatrix_apply_of_gt hn, Finset.sum_mul]
    refine Finset.sum_congr rfl fun k _ ↦ ?_
    rw [Finset.mul_sum]
    exact Finset.sum_congr rfl fun ℓ _ ↦ by ring
  rw [htail]
  exact summable_sum fun k _ ↦ summable_sum fun ℓ _ ↦
    ((summable_nat_add_iff N).mpr (h k ℓ)).mul_left _

/-- Under pairwise conditional partial-sum convergence of
`n ↦ G₁.upperCol k n * G₂.lowerRow ℓ n` (Eq. `(3.3)`), the matrix assembled from `G₁.mulNat G₂`
equals `infMatrixMul G₁.toMatrix G₂.toMatrix` (Theorem 3.3). -/
theorem SemiSeparableGen.toMatrix_mulNat {s r : ℕ}
    {G₁ : SemiSeparableGen ℕ ℝ s} {G₂ : SemiSeparableGen ℕ ℝ r}
    (h : ∀ (k : Fin s) (ℓ : Fin r),
      PartialSumConverges fun n : ℕ ↦ G₁.upperCol k n * G₂.lowerRow ℓ n) :
    (G₁.mulNat G₂).toMatrix = infMatrixMul G₁.toMatrix G₂.toMatrix := by
  ext m n
  rw [infMatrixMul_apply]
  have hconv := G₁.infMatrixMulConverges_of_semiSeparableGen h m n
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · rw [SemiSeparableGen.toMatrix_apply_of_lt _ hmn,
      partialSumLimit_eq_sum_add_partialSumLimit_nat_add hconv (n + 1),
      sum_range_succ_split_of_lt hmn]
    have h₁ : ∑ u ∈ Finset.range m, G₁.toMatrix m u * G₂.toMatrix u n =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.lowerRow k m * G₂.upperCol ℓ n *
          (∑ u ∈ Finset.range m, G₁.lowerCol k u * G₂.upperRow ℓ u) := by
      rw [← sum_finset_mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        have hum : u < m := Finset.mem_range.mp hu
        rw [G₁.toMatrix_apply_of_gt hum, G₂.toMatrix_apply_of_lt (hum.trans hmn)]
    have h₂ : ∑ u ∈ Finset.Ico (m + 1) n, G₁.toMatrix m u * G₂.toMatrix u n =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.upperRow k m * G₂.upperCol ℓ n *
          ((∑ u ∈ Finset.range n, G₁.upperCol k u * G₂.upperRow ℓ u) -
           (∑ u ∈ Finset.range (m + 1), G₁.upperCol k u * G₂.upperRow ℓ u)) := by
      simp_rw [← sum_Ico_eq_sub_range hmn]
      rw [← sum_finset_mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        obtain ⟨hmu, hun⟩ := Finset.mem_Ico.mp hu
        rw [G₁.toMatrix_apply_of_lt (Nat.lt_of_succ_le hmu), G₂.toMatrix_apply_of_lt hun]
    have h₃ : partialSumLimit (fun j : ℕ ↦ G₁.toMatrix m (j + (n + 1)) *
          G₂.toMatrix (j + (n + 1)) n) =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.upperRow k m * G₂.lowerCol ℓ n *
          partialSumLimit (fun j : ℕ ↦ G₁.upperCol k (j + n + 1) *
            G₂.lowerRow ℓ (j + n + 1)) := by
      have heq := partialSumLimit_tail_mul_sum (n + 1) (fun k ↦ G₁.upperRow k m) G₁.upperCol
        G₂.lowerRow (fun ℓ ↦ G₂.lowerCol ℓ n) h
      simp_rw [← Nat.add_assoc] at heq
      refine (partialSumLimit_congr fun j ↦ ?_).trans heq
      have hnu : n < j + n + 1 := by omega
      have hj : j + (n + 1) = j + n + 1 := by omega
      rw [hj, G₁.toMatrix_apply_of_lt (hmn.trans hnu), G₂.toMatrix_apply_of_gt hnu]
    rw [h₁, h₂, h₃, G₁.toMatrix_apply_diag, G₂.toMatrix_apply_of_lt hmn,
      G₁.toMatrix_apply_of_lt hmn, G₂.toMatrix_apply_diag, SemiSeparableGen.mulNat]
    exact (sum_fin_add_elim _ _ _ _ m n).trans
      (upper_five_split_identity _ _ _ _ _ _ _ _ _ _ _ _).symm
  · rw [SemiSeparableGen.toMatrix_apply_diag,
      partialSumLimit_eq_sum_add_partialSumLimit_nat_add hconv (m + 1),
      Finset.sum_range_succ]
    have h₁ : ∑ u ∈ Finset.range m, G₁.toMatrix m u * G₂.toMatrix u m =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.lowerRow k m * G₂.upperCol ℓ m *
          (∑ u ∈ Finset.range m, G₁.lowerCol k u * G₂.upperRow ℓ u) := by
      rw [← sum_finset_mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        have hum : u < m := Finset.mem_range.mp hu
        rw [G₁.toMatrix_apply_of_gt hum, G₂.toMatrix_apply_of_lt hum]
    have h₃ : partialSumLimit (fun j : ℕ ↦ G₁.toMatrix m (j + (m + 1)) *
          G₂.toMatrix (j + (m + 1)) m) =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.upperRow k m * G₂.lowerCol ℓ m *
          partialSumLimit (fun j : ℕ ↦ G₁.upperCol k (j + m + 1) *
            G₂.lowerRow ℓ (j + m + 1)) := by
      have heq := partialSumLimit_tail_mul_sum (m + 1) (fun k ↦ G₁.upperRow k m) G₁.upperCol
        G₂.lowerRow (fun ℓ ↦ G₂.lowerCol ℓ m) h
      simp_rw [← Nat.add_assoc] at heq
      refine (partialSumLimit_congr fun j ↦ ?_).trans heq
      have hmu : m < j + m + 1 := by omega
      have hj : j + (m + 1) = j + m + 1 := by omega
      rw [hj, G₁.toMatrix_apply_of_lt hmu, G₂.toMatrix_apply_of_gt hmu]
    rw [h₁, h₃, G₁.toMatrix_apply_diag, G₂.toMatrix_apply_diag, SemiSeparableGen.mulNat]
  · rw [SemiSeparableGen.toMatrix_apply_of_gt _ hnm,
      partialSumLimit_eq_sum_add_partialSumLimit_nat_add hconv (m + 1),
      sum_range_succ_split_of_lt hnm]
    have h₁ : ∑ u ∈ Finset.range n, G₁.toMatrix m u * G₂.toMatrix u n =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.lowerRow k m * G₂.upperCol ℓ n *
          (∑ u ∈ Finset.range n, G₁.lowerCol k u * G₂.upperRow ℓ u) := by
      rw [← sum_finset_mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        have hun : u < n := Finset.mem_range.mp hu
        rw [G₁.toMatrix_apply_of_gt (hun.trans hnm), G₂.toMatrix_apply_of_lt hun]
    have h₂ : ∑ u ∈ Finset.Ico (n + 1) m, G₁.toMatrix m u * G₂.toMatrix u n =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.lowerRow k m * G₂.lowerCol ℓ n *
          ((∑ u ∈ Finset.range m, G₁.lowerCol k u * G₂.lowerRow ℓ u) -
           (∑ u ∈ Finset.range (n + 1), G₁.lowerCol k u * G₂.lowerRow ℓ u)) := by
      simp_rw [← sum_Ico_eq_sub_range hnm]
      rw [← sum_finset_mul_sum]
      exact Finset.sum_congr rfl fun u hu ↦ by
        obtain ⟨hnu, hum⟩ := Finset.mem_Ico.mp hu
        rw [G₁.toMatrix_apply_of_gt hum, G₂.toMatrix_apply_of_gt (Nat.lt_of_succ_le hnu)]
    have h₃ : partialSumLimit (fun j : ℕ ↦ G₁.toMatrix m (j + (m + 1)) *
          G₂.toMatrix (j + (m + 1)) n) =
        ∑ k : Fin s, ∑ ℓ : Fin r, G₁.upperRow k m * G₂.lowerCol ℓ n *
          partialSumLimit (fun j : ℕ ↦ G₁.upperCol k (j + m + 1) *
            G₂.lowerRow ℓ (j + m + 1)) := by
      have heq := partialSumLimit_tail_mul_sum (m + 1) (fun k ↦ G₁.upperRow k m) G₁.upperCol
        G₂.lowerRow (fun ℓ ↦ G₂.lowerCol ℓ n) h
      simp_rw [← Nat.add_assoc] at heq
      refine (partialSumLimit_congr fun j ↦ ?_).trans heq
      have hmu : m < j + m + 1 := by omega
      have hj : j + (m + 1) = j + m + 1 := by omega
      rw [hj, G₁.toMatrix_apply_of_lt hmu, G₂.toMatrix_apply_of_gt (hnm.trans hmu)]
    rw [h₁, h₂, h₃, G₁.toMatrix_apply_of_gt hnm, G₂.toMatrix_apply_diag,
      G₁.toMatrix_apply_diag, G₂.toMatrix_apply_of_gt hnm, SemiSeparableGen.mulNat]
    exact (sum_fin_add_elim _ _ _ _ m n).trans
      (lower_five_split_identity _ _ _ _ _ _ _ _ _ _ _ _).symm

/-- Under pairwise conditional partial-sum convergence of `n ↦ G₁.upperCol k n * G₂.lowerRow ℓ n`,
the infinite-dimensional product `infMatrixMul G₁.toMatrix G₂.toMatrix` is semi-separable of
submatrix rank at most `r + s`. -/
theorem SemiSeparableGen.isSemiSeparableRankLe_infMatrixMul {s r : ℕ}
    {G₁ : SemiSeparableGen ℕ ℝ s} {G₂ : SemiSeparableGen ℕ ℝ r}
    (h : ∀ (k : Fin s) (ℓ : Fin r),
      PartialSumConverges fun n : ℕ ↦ G₁.upperCol k n * G₂.lowerRow ℓ n) :
    IsSemiSeparableRankLe (r + s) (infMatrixMul G₁.toMatrix G₂.toMatrix) := by
  rw [← G₁.toMatrix_mulNat h]
  exact (G₁.mulNat G₂).isSemiSeparableRankLe_toMatrix

/-- Under pairwise conditional partial-sum convergence of `n ↦ G₁.upperCol k n * G₂.lowerRow ℓ n`,
the infinite-dimensional product `infMatrixMul G₁.toMatrix G₂.toMatrix` is off-diagonal
semiseparable of rank `r + s`. -/
theorem SemiSeparableGen.isOffDiagSemiseparable_infMatrixMul {s r : ℕ}
    {G₁ : SemiSeparableGen ℕ ℝ s} {G₂ : SemiSeparableGen ℕ ℝ r}
    (h : ∀ (k : Fin s) (ℓ : Fin r),
      PartialSumConverges fun n : ℕ ↦ G₁.upperCol k n * G₂.lowerRow ℓ n) :
    Matrix.IsOffDiagSemiseparable (r + s) (infMatrixMul G₁.toMatrix G₂.toMatrix) := by
  rw [← G₁.toMatrix_mulNat h]
  exact (G₁.mulNat G₂).isOffDiagSemiseparable_toMatrix

/-- Explicit rank-2 semi-separable generator for the infinite-dimensional product of two rank-1
generators `G₁, G₂ : SemiSeparableGen ℕ ℝ 1` under conditional partial-sum convergence of
`k ↦ G₁.upperCol 0 k * G₂.lowerRow 0 k` (Lemma 3.2, Eq. `(3.3)`). -/
@[nolint defsWithUnderscore]
noncomputable def SemiSeparableGen.mulRankOneNat
    (G₁ G₂ : SemiSeparableGen ℕ ℝ 1) : SemiSeparableGen ℕ ℝ 2 where
  upperRow := ![
    fun m ↦ G₁.lowerRow 0 m * (∑ k ∈ Finset.range m, G₁.lowerCol 0 k * G₂.upperRow 0 k) +
      G₁.diag m * G₂.upperRow 0 m -
      G₁.upperRow 0 m * (∑ k ∈ Finset.range (m + 1), G₁.upperCol 0 k * G₂.upperRow 0 k),
    G₁.upperRow 0]
  upperCol := ![
    G₂.upperCol 0,
    fun n ↦ G₂.upperCol 0 n * (∑ k ∈ Finset.range n, G₁.upperCol 0 k * G₂.upperRow 0 k) +
      G₁.upperCol 0 n * G₂.diag n +
      G₂.lowerCol 0 n *
        partialSumLimit fun j : ℕ ↦ G₁.upperCol 0 (j + n + 1) * G₂.lowerRow 0 (j + n + 1)]
  diag := fun n ↦
    G₁.lowerRow 0 n * G₂.upperCol 0 n *
      (∑ k ∈ Finset.range n, G₁.lowerCol 0 k * G₂.upperRow 0 k) +
    G₁.diag n * G₂.diag n +
    G₁.upperRow 0 n * G₂.lowerCol 0 n *
      partialSumLimit fun j : ℕ ↦ G₁.upperCol 0 (j + n + 1) * G₂.lowerRow 0 (j + n + 1)
  lowerRow := ![
    G₁.lowerRow 0,
    fun m ↦ G₁.lowerRow 0 m * (∑ k ∈ Finset.range m, G₁.lowerCol 0 k * G₂.lowerRow 0 k) +
      G₁.diag m * G₂.lowerRow 0 m +
      G₁.upperRow 0 m *
        partialSumLimit fun j : ℕ ↦ G₁.upperCol 0 (j + m + 1) * G₂.lowerRow 0 (j + m + 1)]
  lowerCol := ![
    fun n ↦ G₂.upperCol 0 n * (∑ k ∈ Finset.range n, G₁.lowerCol 0 k * G₂.upperRow 0 k) +
      G₁.lowerCol 0 n * G₂.diag n -
      G₂.lowerCol 0 n * (∑ k ∈ Finset.range (n + 1), G₁.lowerCol 0 k * G₂.lowerRow 0 k),
    G₂.lowerCol 0]

/-- Conditional partial-sum convergence of `k ↦ G₁.upperCol 0 k * G₂.lowerRow 0 k` implies
entrywise conditional convergence `InfMatrixMulConverges G₁.toMatrix G₂.toMatrix`. -/
theorem SemiSeparableGen.infMatrixMulConverges_of_rankOne
    {G₁ G₂ : SemiSeparableGen ℕ ℝ 1}
    (h : PartialSumConverges fun k : ℕ ↦ G₁.upperCol 0 k * G₂.lowerRow 0 k) :
    InfMatrixMulConverges G₁.toMatrix G₂.toMatrix :=
  G₁.infMatrixMulConverges_of_semiSeparableGen fun k ℓ ↦ by
    simpa [Fin.eq_zero k, Fin.eq_zero ℓ] using h

/-- Unconditional summability of `k ↦ G₁.upperCol 0 k * G₂.lowerRow 0 k` implies entrywise
unconditional summability `InfMatrixMulSummable G₁.toMatrix G₂.toMatrix`. -/
theorem SemiSeparableGen.infMatrixMulSummable_of_rankOne
    {G₁ G₂ : SemiSeparableGen ℕ ℝ 1}
    (h : Summable fun k : ℕ ↦ G₁.upperCol 0 k * G₂.lowerRow 0 k) :
    InfMatrixMulSummable G₁.toMatrix G₂.toMatrix :=
  G₁.infMatrixMulSummable_of_semiSeparableGen fun k ℓ ↦ by
    simpa [Fin.eq_zero k, Fin.eq_zero ℓ] using h

/-- Under conditional partial-sum convergence of `k ↦ G₁.upperCol 0 k * G₂.lowerRow 0 k`
(Eq. `(3.3)`), the matrix assembled from `G₁.mulRankOneNat G₂` equals
`infMatrixMul G₁.toMatrix G₂.toMatrix` (Lemma 3.2). -/
theorem SemiSeparableGen.toMatrix_mulRankOneNat
    {G₁ G₂ : SemiSeparableGen ℕ ℝ 1}
    (h : PartialSumConverges fun k : ℕ ↦ G₁.upperCol 0 k * G₂.lowerRow 0 k) :
    (G₁.mulRankOneNat G₂).toMatrix = infMatrixMul G₁.toMatrix G₂.toMatrix := by
  rw [← G₁.toMatrix_mulNat fun k ℓ ↦ by simpa [Fin.eq_zero k, Fin.eq_zero ℓ] using h]
  ext m n
  rcases lt_trichotomy m n with hmn | rfl | hnm
  · rw [SemiSeparableGen.toMatrix_apply_of_lt _ hmn, SemiSeparableGen.toMatrix_apply_of_lt _ hmn,
      Fin.sum_univ_two, SemiSeparableGen.mulNat]
    dsimp only [Function.comp_apply]
    rw [sum_fin_add_elim]
    simp [SemiSeparableGen.mulRankOneNat]
  · simp [SemiSeparableGen.mulRankOneNat, SemiSeparableGen.mulNat]
  · rw [SemiSeparableGen.toMatrix_apply_of_gt _ hnm, SemiSeparableGen.toMatrix_apply_of_gt _ hnm,
      Fin.sum_univ_two, SemiSeparableGen.mulNat]
    dsimp only [Function.comp_apply]
    rw [sum_fin_add_elim]
    simp [SemiSeparableGen.mulRankOneNat, add_comm]

/-- Under conditional partial-sum convergence of `k ↦ G₁.upperCol 0 k * G₂.lowerRow 0 k`, the
infinite-dimensional product `infMatrixMul G₁.toMatrix G₂.toMatrix` is semi-separable of submatrix
rank at most `2`. -/
theorem SemiSeparableGen.isSemiSeparableRankLe_infMatrixMul_rankOne
    {G₁ G₂ : SemiSeparableGen ℕ ℝ 1}
    (h : PartialSumConverges fun k : ℕ ↦ G₁.upperCol 0 k * G₂.lowerRow 0 k) :
    IsSemiSeparableRankLe 2 (infMatrixMul G₁.toMatrix G₂.toMatrix) := by
  rw [← G₁.toMatrix_mulRankOneNat h]
  exact (G₁.mulRankOneNat G₂).isSemiSeparableRankLe_toMatrix

/-- Under conditional partial-sum convergence of `k ↦ G₁.upperCol 0 k * G₂.lowerRow 0 k`, the
infinite-dimensional product `infMatrixMul G₁.toMatrix G₂.toMatrix` is off-diagonal
semiseparable of rank `2`. -/
theorem SemiSeparableGen.isOffDiagSemiseparable_infMatrixMul_rankOne
    {G₁ G₂ : SemiSeparableGen ℕ ℝ 1}
    (h : PartialSumConverges fun k : ℕ ↦ G₁.upperCol 0 k * G₂.lowerRow 0 k) :
    Matrix.IsOffDiagSemiseparable 2 (infMatrixMul G₁.toMatrix G₂.toMatrix) := by
  rw [← G₁.toMatrix_mulRankOneNat h]
  exact (G₁.mulRankOneNat G₂).isOffDiagSemiseparable_toMatrix

private lemma altHarmonic_partialSumConverges :
    PartialSumConverges fun k : ℕ ↦ (-1 : ℝ) ^ k / ((k : ℝ) + 1) := by
  let f : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k / ((k : ℝ) + 1)
  let S : ℕ → ℝ := fun N ↦ ∑ k ∈ Finset.range N, f k
  have hpow_even : ∀ k : ℕ, (-1 : ℝ) ^ (2 * k) = 1 := fun k ↦ by
    rw [pow_mul, neg_one_sq, one_pow]
  have hpow_odd : ∀ k : ℕ, (-1 : ℝ) ^ (2 * k + 1) = -1 := fun k ↦ by
    rw [pow_succ, hpow_even k, one_mul]
  have hterm : ∀ k : ℕ, f (2 * k) + f (2 * k + 1) =
      1 / (((2 * k : ℕ) : ℝ) + 1) - 1 / (((2 * k + 1 : ℕ) : ℝ) + 1) := fun k ↦ by
    simp only [f, hpow_even k, hpow_odd k]
    push_cast
    ring
  have hpair_nonneg : ∀ k : ℕ, 0 ≤ f (2 * k) + f (2 * k + 1) := fun k ↦ by
    rw [hterm k, sub_nonneg]
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have heven_mono : Monotone fun m : ℕ ↦ S (2 * m) :=
    monotone_nat_of_le_succ fun m ↦ by
      have hm : 2 * (m + 1) = (2 * m + 1) + 1 := by omega
      change S (2 * m) ≤ S (2 * (m + 1))
      dsimp only [S]
      rw [hm, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
      linarith [hpair_nonneg m]
  have hpair_odd_nonpos : ∀ k : ℕ, f (2 * k + 1) + f (2 * k + 2) ≤ 0 := fun k ↦ by
    have h2 : (-1 : ℝ) ^ (2 * k + 2) = 1 := by
      rw [show 2 * k + 2 = 2 * (k + 1) by omega, hpow_even]
    dsimp only [f]
    rw [hpow_odd k, h2, neg_div, add_comm, ← sub_eq_add_neg, sub_nonpos]
    exact one_div_le_one_div_of_le (by positivity) (by push_cast; linarith)
  have hodd_anti : Antitone fun m : ℕ ↦ S (2 * m + 1) :=
    antitone_nat_of_succ_le fun m ↦ by
      have hm : 2 * (m + 1) + 1 = (2 * m + 2) + 1 := by omega
      change S (2 * (m + 1) + 1) ≤ S (2 * m + 1)
      dsimp only [S]
      rw [hm, Finset.sum_range_succ, Finset.sum_range_succ, add_assoc]
      linarith [hpair_odd_nonpos m]
  have heven_le_odd : ∀ m : ℕ, S (2 * m) ≤ S (2 * m + 1) := fun m ↦ by
    simp only [S, Finset.sum_range_succ, le_add_iff_nonneg_right, f, hpow_even m]
    positivity
  have hbdd : BddAbove (Set.range fun m : ℕ ↦ S (2 * m)) := ⟨S 1, by
    rintro _ ⟨m, rfl⟩
    exact (heven_le_odd m).trans (hodd_anti (Nat.zero_le m))⟩
  have heven_tend : Filter.Tendsto (fun m : ℕ ↦ S (2 * m)) Filter.atTop
      (𝓝 (⨆ m : ℕ, S (2 * m))) :=
    tendsto_atTop_ciSup heven_mono hbdd
  have hinv_tend : Filter.Tendsto (fun m : ℕ ↦ 1 / ((2 * (m : ℝ)) + 1)) Filter.atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop
      ((tendsto_natCast_atTop_atTop.const_mul_atTop zero_lt_two).atTop_add tendsto_const_nhds)
  have hodd_tend : Filter.Tendsto (fun m : ℕ ↦ S (2 * m + 1)) Filter.atTop
      (𝓝 (⨆ m : ℕ, S (2 * m))) := by
    have hsum := heven_tend.add hinv_tend
    rw [add_zero] at hsum
    refine hsum.congr fun m ↦ ?_
    simp only [S, Finset.sum_range_succ, f, hpow_even m]
    push_cast
    ring
  refine ⟨⨆ m : ℕ, S (2 * m), ?_⟩
  rw [Metric.tendsto_atTop] at heven_tend hodd_tend ⊢
  intro ε hε
  obtain ⟨N₁, hN₁⟩ := heven_tend ε hε
  obtain ⟨N₂, hN₂⟩ := hodd_tend ε hε
  refine ⟨2 * max N₁ N₂ + 1, fun n hn ↦ ?_⟩
  rcases Nat.even_or_odd' n with ⟨m, rfl | rfl⟩
  · exact hN₁ m (by omega)
  · exact hN₂ m (by omega)

/-- Left rank-1 skew-symmetric generator for the conditionally convergent alternating-harmonic
product witness. -/
@[nolint defsWithUnderscore]
noncomputable def altHarmonicRankOneLeft : SemiSeparableGen ℕ ℝ 1 :=
  SemiSeparableGen.skewSymm
    (fun _ _ ↦ 1)
    (fun _ n ↦ (-1 : ℝ) ^ n / Real.sqrt ((n : ℝ) + 1))

/-- Right rank-1 skew-symmetric generator for the conditionally convergent alternating-harmonic
product witness. -/
@[nolint defsWithUnderscore]
noncomputable def altHarmonicRankOneRight : SemiSeparableGen ℕ ℝ 1 :=
  SemiSeparableGen.skewSymm
    (fun _ _ ↦ 1)
    (fun _ n ↦ 1 / Real.sqrt ((n : ℝ) + 1))

/-- The alternating-harmonic generator pair satisfies Eq. `(3.3)` under conditional partial-sum
convergence, so `infMatrixMul` is conditionally convergent and rank-2 semi-separable even though
the series is not unconditionally `Summable`. -/
theorem altHarmonicRankOne_cond_not_summable :
    PartialSumConverges (fun n : ℕ ↦
      altHarmonicRankOneLeft.upperCol 0 n * altHarmonicRankOneRight.lowerRow 0 n) ∧
    ¬ Summable (fun n : ℕ ↦
      altHarmonicRankOneLeft.upperCol 0 n * altHarmonicRankOneRight.lowerRow 0 n) ∧
    InfMatrixMulConverges altHarmonicRankOneLeft.toMatrix altHarmonicRankOneRight.toMatrix ∧
    (altHarmonicRankOneLeft.mulRankOneNat altHarmonicRankOneRight).toMatrix =
      infMatrixMul altHarmonicRankOneLeft.toMatrix altHarmonicRankOneRight.toMatrix ∧
    Matrix.IsOffDiagSemiseparable 2
      (infMatrixMul altHarmonicRankOneLeft.toMatrix altHarmonicRankOneRight.toMatrix) := by
  have hprod : (fun n : ℕ ↦
      altHarmonicRankOneLeft.upperCol 0 n * altHarmonicRankOneRight.lowerRow 0 n) =
      fun n : ℕ ↦ (-1 : ℝ) ^ n / ((n : ℝ) + 1) := by
    ext n
    simp only [altHarmonicRankOneLeft, altHarmonicRankOneRight,
      SemiSeparableGen.skewSymm_upperCol, SemiSeparableGen.skewSymm_lowerRow]
    rw [div_mul_div_comm, mul_one, ← Real.sqrt_mul (by positivity),
      Real.sqrt_mul_self (by positivity)]
  have hconv : PartialSumConverges (fun n : ℕ ↦
      altHarmonicRankOneLeft.upperCol 0 n * altHarmonicRankOneRight.lowerRow 0 n) := by
    rw [hprod]
    exact altHarmonic_partialSumConverges
  have hnsum : ¬ Summable (fun n : ℕ ↦
      altHarmonicRankOneLeft.upperCol 0 n * altHarmonicRankOneRight.lowerRow 0 n) := by
    rw [hprod]
    intro hs
    have habs : Summable fun n : ℕ ↦ (1 : ℝ) / ((n : ℝ) + 1) :=
      hs.abs.congr fun n ↦ by
        rw [abs_div, abs_pow, abs_neg, abs_one, one_pow,
          abs_of_pos (by positivity : (0 : ℝ) < (n : ℝ) + 1)]
    have hrpow : Summable fun n : ℕ ↦ (n : ℝ) ^ (-1 : ℝ) := by
      rw [← summable_nat_add_iff 1]
      refine habs.congr fun n ↦ ?_
      rw [Nat.cast_add, Nat.cast_one, Real.rpow_neg_one, one_div]
    have hlt : (-1 : ℝ) < -1 := Real.summable_nat_rpow.mp hrpow
    linarith
  exact ⟨hconv, hnsum,
    SemiSeparableGen.infMatrixMulConverges_of_rankOne hconv,
    SemiSeparableGen.toMatrix_mulRankOneNat hconv,
    SemiSeparableGen.isOffDiagSemiseparable_infMatrixMul_rankOne hconv⟩

end InfiniteProducts

end Papers.arxiv_2512_07365
