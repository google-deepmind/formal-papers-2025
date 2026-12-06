module

/-
Source paper attribution (adapted work):
Adapted (AI-generated Lean 4 formalization) from: Gavin Robertson, "Spectral Properties of the
Gramian of Finite Ultrametric Spaces", arXiv:2504.14840 (v1), https://arxiv.org/abs/2504.14840v1.
Original paper copyright (c) 2025 Gavin Robertson, licensed under CC BY 4.0
(https://creativecommons.org/licenses/by/4.0/), provided without warranties (see Section 5 of
https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements and
proofs translated and formalized in Lean 4; no endorsement by the original author is implied.
See README.md.
-/

public import Mathlib.Data.Matrix.Mul
public import Mathlib.LinearAlgebra.Dimension.Finrank
public import Papers.arxiv_2504_14840.Ultrametric

import Mathlib.LinearAlgebra.Dimension.Constructions

/-!
# Zero-Sum Hyperplane, Coterie-Balanced Subspace, Basis, and Dimension Formulas

Formalizes the zero-sum hyperplane $\Pi_0 \subseteq \mathbb{R}^{n + 1}$, the coordinate projection
linear isomorphism $\pi : \Pi_0 \simeq_{\mathbb{R}} \mathbb{R}^n$, the coterie-balanced subspace
$F \le \Pi_0$ and its projected image $\pi(F) \le \mathbb{R}^n$, the explicit basis construction and
dimension formulas for $F$ and $\pi(F)$, and the concrete three-element basis of $\pi(F)$ for the
seven-point ultrametric space from Gavin Robertson, *Spectral Properties Of The Gramian Of Finite
Ultrametric Spaces* (`arXiv:2504.14840v1`).

## Main declarations

- **Zero-sum hyperplane and projection isomorphism**: `zeroSumHyperplane`,
  `zeroSumHyperplane_def`, `mem_zeroSumHyperplane`,
  `zeroSumHyperplane_sum_eq_zero`, `zeroSumHyperplane_apply_zero`,
  `zeroSumProjEquiv`, `zeroSumProjEquiv_def`, `zeroSumProjEquiv_apply`,
  `zeroSumProjEquiv_symm_coe`, `zeroSumProjEquiv_symm_apply_zero`,
  `zeroSumProjEquiv_symm_apply_succ`, `sum_sq_succ_zeroSumProjEquiv_symm`,
  `finrank_zeroSumHyperplane`.
- **Index partition by non-coterie points and coteries**:
  `pairwiseDisjoint_indexSet_coteries`,
  `disjoint_indexSet_nonCoterieSet_biUnion_coteries`,
  `indexSet_nonCoterieSet_union_biUnion_coteries`,
  `sum_fin_eq_sum_nonCoterieSet_add_sum_coteries`,
  `sum_eq_zero_of_coterie_balance`.
- **Coterie-balanced subspace and projected subspace**: `coterieZeroSubspace`,
  `coterieZeroSubspace_def`, `mem_coterieZeroSubspace`,
  `mem_coterieZeroSubspace_iff`, `coterieProjSubspace`,
  `coterieProjSubspace_def`, `mem_coterieProjSubspace_iff`,
  `mem_coterieProjSubspace_iff_cons_zero`, `finrank_coterieProjSubspace_eq`.
- **Explicit basis and dimension formulas**: `erase_zero_indexSet_nonempty`,
  `coterieAnchor`, `coterieAnchor_def`, `coterieAnchor_mem_erase_zero`,
  `coterieAnchor_mem_indexSet`, `coterieAnchor_ne_zero`,
  `CoterieBasisIndex`, `coterieZeroBasisVec`, `coe_coterieZeroBasisVec`,
  `coterieZeroBasis`, `coterieZeroBasis_apply`, `coe_coterieZeroBasis`,
  `coterieProjBasis`, `coterieProjBasis_apply`,
  `card_coteries_lt_sum_ncard`,
  `card_coteries_add_one_lt_sum_ncard_of_isNondegenerate`,
  `finrank_coterieZeroSubspace_of_mem_nonCoterieSet`,
  `finrank_coterieZeroSubspace_of_mem_biUnion_coteries`,
  `finrank_coterieProjSubspace_of_mem_nonCoterieSet`,
  `finrank_coterieProjSubspace_of_mem_biUnion_coteries`,
  `finrank_coterieZeroSubspace_pos`, `finrank_coterieProjSubspace_pos`.
- **Concrete basis on the seven-point example**:
  `mem_coterieProjSubspace_robertsonLabelling_iff`, `robertsonBasisVec`,
  `robertsonBasisVec_def`, `robertsonBasisVec_zero`,
  `robertsonBasisVec_one`, `robertsonBasisVec_two`,
  `robertsonBasisVec_mem`, `robertsonProjBasis`,
  `coe_robertsonProjBasis`, `finrank_coterieProjSubspace_robertsonLabelling`,
  `robertsonZeroCounterexample_not_mem`.

## Source correspondence

- `main.tex` (`arXiv:2504.14840v1`):
  - Section 5: line 266 (`zeroSumHyperplane`),
    lines 269–271 (`coterieZeroSubspace`, `zeroSumProjEquiv`,
    `coterieProjSubspace`), and Corollary 5.3 (lines 294–302,
    `coterieAnchor`, `CoterieBasisIndex`, `coterieZeroBasis`,
    `finrank_coterieZeroSubspace_of_mem_nonCoterieSet`,
    `finrank_coterieZeroSubspace_of_mem_biUnion_coteries`,
    `finrank_coterieProjSubspace_of_mem_nonCoterieSet`,
    `finrank_coterieProjSubspace_of_mem_biUnion_coteries`).
  - Section 6: lines 311–313 (`robertsonBasisVec`,
    `robertsonProjBasis`, `finrank_coterieProjSubspace_robertsonLabelling`,
    `robertsonZeroCounterexample_not_mem`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2504_14840

/-! ### 1. Zero-Sum Hyperplane and Coordinate Projection Isomorphism -/

section ZeroSumHyperplane

/-- The zero-sum hyperplane `Π₀ = {ξ ∈ ℝ^{n + 1} | ∑ i, ξ i = 0}`. -/
@[expose]
def zeroSumHyperplane (n : ℕ) : Submodule ℝ (Fin (n + 1) → ℝ) where
  carrier := {ξ | ∑ i, ξ i = 0}
  add_mem' {ξ₁ ξ₂} h₁ h₂ := by
    rw [Set.mem_ofPred_eq] at h₁ h₂ ⊢
    simp [Finset.sum_add_distrib, h₁, h₂]
  zero_mem' := by
    simp
  smul_mem' c {ξ} h := by
    rw [Set.mem_ofPred_eq] at h ⊢
    simp [← Finset.mul_sum, h]

/-- Explicit unfolding of `zeroSumHyperplane` via its underlying set. -/
theorem zeroSumHyperplane_def (n : ℕ) :
    (zeroSumHyperplane n : Set (Fin (n + 1) → ℝ)) = {ξ | ∑ i, ξ i = 0} :=
  rfl

@[simp, grind =]
theorem mem_zeroSumHyperplane {n : ℕ} {ξ : Fin (n + 1) → ℝ} :
    ξ ∈ zeroSumHyperplane n ↔ ∑ i, ξ i = 0 :=
  Iff.rfl

/-- Every vector `ξ` in `zeroSumHyperplane n` has total coordinate sum equal to `0`. -/
theorem zeroSumHyperplane_sum_eq_zero {n : ℕ} (ξ : zeroSumHyperplane n) :
    ∑ i : Fin (n + 1), ξ.1 i = 0 :=
  ξ.2

/-- For `ξ ∈ zeroSumHyperplane n`, the zeroth coordinate equals the negated sum of the remaining
coordinates. -/
theorem zeroSumHyperplane_apply_zero {n : ℕ} (ξ : zeroSumHyperplane n) :
    ξ.1 0 = -∑ i : Fin n, ξ.1 i.succ := by
  have hsum : ∑ j : Fin (n + 1), ξ.1 j = 0 := ξ.2
  rw [Fin.sum_univ_succ] at hsum
  exact eq_neg_of_add_eq_zero_left hsum

/-- The linear isomorphism `π : zeroSumHyperplane n ≃ₗ[ℝ] (Fin n → ℝ)` projecting
`(ξ₀, ξ₁, ..., ξₙ)` onto `(ξ₁, ..., ξₙ)`, with inverse prepending `-∑ i, η i`. -/
@[expose]
def zeroSumProjEquiv (n : ℕ) : zeroSumHyperplane n ≃ₗ[ℝ] (Fin n → ℝ) where
  toFun ξ i := ξ.1 i.succ
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  invFun η :=
    ⟨Fin.cons (-∑ i, η i) η, by
      rw [mem_zeroSumHyperplane, Fin.sum_univ_succ, Fin.cons_zero]
      simp⟩
  left_inv ξ := by
    ext j
    refine Fin.cases ?_ (fun i ↦ ?_) j
    · simp [zeroSumHyperplane_apply_zero]
    · simp
  right_inv η := by
    ext i
    simp

/-- Explicit unfolding of `zeroSumProjEquiv` on vectors. -/
theorem zeroSumProjEquiv_def (n : ℕ) (ξ : zeroSumHyperplane n) :
    zeroSumProjEquiv n ξ = fun i ↦ ξ.1 i.succ :=
  rfl

@[simp, grind =]
theorem zeroSumProjEquiv_apply {n : ℕ} (ξ : zeroSumHyperplane n) (i : Fin n) :
    zeroSumProjEquiv n ξ i = ξ.1 i.succ :=
  rfl

/-- Explicit unfolding of the inverse of `zeroSumProjEquiv` as a vector in
`Fin (n + 1) → ℝ`. -/
theorem zeroSumProjEquiv_symm_coe {n : ℕ} (η : Fin n → ℝ) :
    ((zeroSumProjEquiv n).symm η).1 = Fin.cons (-∑ i, η i) η :=
  rfl

@[simp, grind =]
theorem zeroSumProjEquiv_symm_apply_zero {n : ℕ} (η : Fin n → ℝ) :
    ((zeroSumProjEquiv n).symm η).1 0 = -∑ i, η i :=
  rfl

@[simp, grind =]
theorem zeroSumProjEquiv_symm_apply_succ {n : ℕ} (η : Fin n → ℝ) (i : Fin n) :
    ((zeroSumProjEquiv n).symm η).1 i.succ = η i := by
  simp [zeroSumProjEquiv_symm_coe]

/-- The sum of squares of the positive-index coordinates of `(zeroSumProjEquiv n).symm η` equals
`η ⬝ᵥ η`. -/
theorem sum_sq_succ_zeroSumProjEquiv_symm {n : ℕ} (η : Fin n → ℝ) :
    ∑ i : Fin n, ((zeroSumProjEquiv n).symm η).1 i.succ ^ 2 = η ⬝ᵥ η := by
  simp [dotProduct, sq]

/-- The zero-sum hyperplane in `ℝ^{n + 1}` has dimension `n`. -/
theorem finrank_zeroSumHyperplane (n : ℕ) :
    Module.finrank ℝ (zeroSumHyperplane n) = n :=
  (zeroSumProjEquiv n).finrank_eq.trans (Module.finrank_fin_fun ℝ)

end ZeroSumHyperplane

/-! ### 2. Index Partition by Non-Coterie Points and Coteries -/

section IndexPartition

section IndexPartitionGeneral

variable {X : Type*} [Fintype X] [MetricSpace X] [Nontrivial X]

/-- The index set of `nonCoterieSet X` is disjoint from the union of the index sets of all
coteries. -/
theorem disjoint_indexSet_nonCoterieSet_biUnion_coteries {n : ℕ} (x : Fin (n + 1) ≃ X) :
    Disjoint (indexSet x (nonCoterieSet X)) ((coteries X).biUnion (indexSet x)) := by
  rw [Finset.disjoint_left]
  intro i hi₀ hiB
  rw [Finset.mem_biUnion] at hiB
  obtain ⟨B, hB, hiB⟩ := hiB
  exact (mem_nonCoterieSet.mp (mem_indexSet.mp hi₀)) B (mem_coteries.mp hB) (mem_indexSet.mp hiB)

end IndexPartitionGeneral

section IndexPartitionUltra

variable {X : Type*} [Fintype X] [MetricSpace X] [IsUltrametricDist X] [Nontrivial X]

/-- Distinct coteries in `coteries X` have pairwise disjoint index sets under any labelling
`x : Fin (n + 1) ≃ X`. -/
theorem pairwiseDisjoint_indexSet_coteries {n : ℕ} (x : Fin (n + 1) ≃ X) :
    (coteries X : Set (Set X)).PairwiseDisjoint (indexSet x) := by
  intro B₁ h₁ B₂ h₂ hne
  exact disjoint_indexSet_of_disjoint x (pairwiseDisjoint_coteries X h₁ h₂ hne)

/-- Every index in `Fin (n + 1)` belongs either to `indexSet x (nonCoterieSet X)` or to
`indexSet x B` for some `B ∈ coteries X`. -/
theorem indexSet_nonCoterieSet_union_biUnion_coteries {n : ℕ} (x : Fin (n + 1) ≃ X) :
    indexSet x (nonCoterieSet X) ∪ (coteries X).biUnion (indexSet x) = Finset.univ := by
  ext i
  simp only [Finset.mem_union, Finset.mem_biUnion, mem_indexSet, mem_coteries, Finset.mem_univ,
    iff_true]
  rcases mem_nonCoterieSet_or_existsUnique_coterie X (x i) with hi₀ | ⟨B, ⟨hB, hiB⟩, _⟩
  · exact Or.inl hi₀
  · exact Or.inr ⟨B, hB, hiB⟩

/-- Decomposition of any sum over `Fin (n + 1)` into the sum over `indexSet x (nonCoterieSet X)`
plus the iterated sum over `indexSet x B` for `B ∈ coteries X`. -/
theorem sum_fin_eq_sum_nonCoterieSet_add_sum_coteries {n : ℕ} (x : Fin (n + 1) ≃ X)
    (f : Fin (n + 1) → ℝ) :
    ∑ i : Fin (n + 1), f i =
      (∑ i ∈ indexSet x (nonCoterieSet X), f i) +
        ∑ B ∈ coteries X, ∑ i ∈ indexSet x B, f i := by
  rw [← indexSet_nonCoterieSet_union_biUnion_coteries x,
    Finset.sum_union (disjoint_indexSet_nonCoterieSet_biUnion_coteries x),
    Finset.sum_biUnion (pairwiseDisjoint_indexSet_coteries x)]

/-- Any vector `ξ : Fin (n + 1) → ℝ` vanishing on `indexSet x (nonCoterieSet X)` and summing to `0`
on `indexSet x B` for every `B ∈ coteries X` has total sum `∑ i, ξ i = 0`. -/
theorem sum_eq_zero_of_coterie_balance {n : ℕ} {x : Fin (n + 1) ≃ X} {ξ : Fin (n + 1) → ℝ}
    (h₀ : ∀ i ∈ indexSet x (nonCoterieSet X), ξ i = 0)
    (hB : ∀ B ∈ coteries X, ∑ i ∈ indexSet x B, ξ i = 0) :
    ∑ i, ξ i = 0 := by
  rw [sum_fin_eq_sum_nonCoterieSet_add_sum_coteries x ξ, Finset.sum_eq_zero h₀,
    Finset.sum_eq_zero hB, add_zero]

end IndexPartitionUltra

end IndexPartition

/-! ### 3. Coterie-Balanced Subspace and Projected Subspace -/

section CoterieSubspaceDef

variable {X : Type*} [Fintype X] [MetricSpace X] [Nontrivial X]

/-- The coterie-balanced subspace `F ≤ zeroSumHyperplane n` of vectors `ξ ∈ Π₀` satisfying
`ξ i = 0` for all `i ∈ indexSet x (nonCoterieSet X) ∪ {0}` and `∑ i ∈ indexSet x B, ξ i = 0`
for all `B ∈ coteries X`. -/
@[expose]
noncomputable def coterieZeroSubspace {n : ℕ} (x : Fin (n + 1) ≃ X) :
    Submodule ℝ (zeroSumHyperplane n) where
  carrier := {ξ | (∀ i ∈ indexSet x (nonCoterieSet X) ∪ {0}, ξ.1 i = 0) ∧
    ∀ B ∈ coteries X, ∑ i ∈ indexSet x B, ξ.1 i = 0}
  add_mem' {ξ₁ ξ₂} h₁ h₂ := by
    refine ⟨fun i hi ↦ ?_, fun B hB ↦ ?_⟩
    · simp [h₁.1 i hi, h₂.1 i hi]
    · simp [Finset.sum_add_distrib, h₁.2 B hB, h₂.2 B hB]
  zero_mem' := by
    simp
  smul_mem' c {ξ} h := by
    refine ⟨fun i hi ↦ ?_, fun B hB ↦ ?_⟩
    · simp [h.1 i hi]
    · simp [← Finset.mul_sum, h.2 B hB]

/-- Explicit unfolding of `coterieZeroSubspace` via its carrier set. -/
theorem coterieZeroSubspace_def {n : ℕ} (x : Fin (n + 1) ≃ X) :
    (coterieZeroSubspace x : Set (zeroSumHyperplane n)) =
      {ξ | (∀ i ∈ indexSet x (nonCoterieSet X) ∪ {0}, ξ.1 i = 0) ∧
        ∀ B ∈ coteries X, ∑ i ∈ indexSet x B, ξ.1 i = 0} :=
  rfl

@[simp, grind =]
theorem mem_coterieZeroSubspace {n : ℕ} {x : Fin (n + 1) ≃ X} {ξ : zeroSumHyperplane n} :
    ξ ∈ coterieZeroSubspace x ↔
      (∀ i ∈ indexSet x (nonCoterieSet X) ∪ {0}, ξ.1 i = 0) ∧
        ∀ B ∈ coteries X, ∑ i ∈ indexSet x B, ξ.1 i = 0 :=
  Iff.rfl

/-- Simplified membership characterization of `coterieZeroSubspace` separating `ξ.1 0 = 0`
from vanishing on `indexSet x (nonCoterieSet X)`. -/
theorem mem_coterieZeroSubspace_iff {n : ℕ} {x : Fin (n + 1) ≃ X} {ξ : zeroSumHyperplane n} :
    ξ ∈ coterieZeroSubspace x ↔
      (ξ.1 0 = 0 ∧ ∀ i ∈ indexSet x (nonCoterieSet X), ξ.1 i = 0) ∧
        ∀ B ∈ coteries X, ∑ i ∈ indexSet x B, ξ.1 i = 0 := by
  rw [mem_coterieZeroSubspace]
  refine and_congr_left' ⟨fun h ↦ ⟨h 0 (by simp), fun i hi ↦ h i (by simp [hi])⟩, fun h i hi ↦ ?_⟩
  rcases Finset.mem_union.mp hi with hiX | hi0
  · exact h.2 i hiX
  · rw [Finset.mem_singleton.mp hi0]
    exact h.1

/-- The projected coterie-balanced subspace `π(F) ≤ (Fin n → ℝ)`, defined as the image of
`coterieZeroSubspace x` under `zeroSumProjEquiv n`. -/
@[expose]
noncomputable def coterieProjSubspace {n : ℕ} (x : Fin (n + 1) ≃ X) :
    Submodule ℝ (Fin n → ℝ) :=
  (coterieZeroSubspace x).map (zeroSumProjEquiv n).toLinearMap

/-- Explicit unfolding of `coterieProjSubspace`. -/
theorem coterieProjSubspace_def {n : ℕ} (x : Fin (n + 1) ≃ X) :
    coterieProjSubspace x = (coterieZeroSubspace x).map (zeroSumProjEquiv n).toLinearMap :=
  rfl

/-- A vector `η : Fin n → ℝ` belongs to `coterieProjSubspace x` if and only if its zero-sum lift
`(zeroSumProjEquiv n).symm η` belongs to `coterieZeroSubspace x`. -/
theorem mem_coterieProjSubspace_iff {n : ℕ} {x : Fin (n + 1) ≃ X} {η : Fin n → ℝ} :
    η ∈ coterieProjSubspace x ↔ (zeroSumProjEquiv n).symm η ∈ coterieZeroSubspace x := by
  rw [coterieProjSubspace_def, Submodule.mem_map]
  refine ⟨fun ⟨ξ, hξ, hη⟩ ↦ ?_, fun h ↦ ⟨(zeroSumProjEquiv n).symm η, h, ?_⟩⟩
  · rwa [← hη, LinearEquiv.coe_coe, LinearEquiv.symm_apply_apply]
  · exact LinearEquiv.apply_symm_apply (zeroSumProjEquiv n) η

/-- The projected subspace `coterieProjSubspace x` and `coterieZeroSubspace x` have equal
dimension. -/
theorem finrank_coterieProjSubspace_eq {n : ℕ} (x : Fin (n + 1) ≃ X) :
    Module.finrank ℝ (coterieProjSubspace x) = Module.finrank ℝ (coterieZeroSubspace x) :=
  LinearEquiv.finrank_map_eq (zeroSumProjEquiv n) (coterieZeroSubspace x)

end CoterieSubspaceDef

section CoterieSubspaceUltra

variable {X : Type*} [Fintype X] [MetricSpace X] [IsUltrametricDist X] [Nontrivial X]

/-- In a finite ultrametric space, `η ∈ coterieProjSubspace x` holds if and only if the zero-padded
vector `Fin.cons 0 η : Fin (n + 1) → ℝ` vanishes on `indexSet x (nonCoterieSet X)` and sums to `0`
on `indexSet x B` for every `B ∈ coteries X`. -/
theorem mem_coterieProjSubspace_iff_cons_zero {n : ℕ} {x : Fin (n + 1) ≃ X} {η : Fin n → ℝ} :
    η ∈ coterieProjSubspace x ↔
      (∀ i ∈ indexSet x (nonCoterieSet X), (Fin.cons 0 η : Fin (n + 1) → ℝ) i = 0) ∧
        ∀ B ∈ coteries X, ∑ i ∈ indexSet x B, (Fin.cons 0 η : Fin (n + 1) → ℝ) i = 0 := by
  rw [mem_coterieProjSubspace_iff, mem_coterieZeroSubspace_iff]
  refine ⟨fun ⟨⟨h0, hX⟩, hB⟩ ↦ ?_, fun ⟨hX, hB⟩ ↦ ?_⟩
  · have hcons : ((zeroSumProjEquiv n).symm η).1 = Fin.cons 0 η := by
      rw [zeroSumProjEquiv_symm_coe]
      rw [zeroSumProjEquiv_symm_apply_zero] at h0
      rw [h0]
    rw [hcons] at hX hB
    exact ⟨hX, hB⟩
  · have hsum : ∑ j : Fin (n + 1), (Fin.cons 0 η : Fin (n + 1) → ℝ) j = 0 :=
      sum_eq_zero_of_coterie_balance hX hB
    simp only [Fin.sum_univ_succ, Fin.cons_zero, Fin.cons_succ, zero_add] at hsum
    have hcons : ((zeroSumProjEquiv n).symm η).1 = Fin.cons 0 η := by
      rw [zeroSumProjEquiv_symm_coe, hsum, neg_zero]
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · rw [zeroSumProjEquiv_symm_apply_zero, hsum, neg_zero]
    · rwa [hcons]
    · rwa [hcons]

end CoterieSubspaceUltra

/-! ### 4. Explicit Basis Construction and Dimension Formulas -/

section BasisAndDimension

section AnchorDef

variable {X : Type*} [Fintype X] [MetricSpace X] [Nontrivial X]

/-- Every coterie `B` contains at least one nonzero index under any labelling `x : Fin (n + 1) ≃ X`,
so `(indexSet x B).erase 0` is nonempty. -/
theorem erase_zero_indexSet_nonempty {n : ℕ} (x : Fin (n + 1) ≃ X) {B : Set X} (hB : IsCoterie B) :
    ((indexSet x B).erase 0).Nonempty := by
  have hcard : 2 ≤ (indexSet x B).card := by
    rw [card_indexSet]
    exact hB.two_le_ncard
  have herase : (indexSet x B).card - 1 ≤ ((indexSet x B).erase 0).card :=
    Finset.pred_card_le_card_erase
  exact Finset.card_pos.mp (by omega)

/-- Canonical nonzero anchor index `k_B ∈ (indexSet x B).erase 0` of a coterie `B ∈ coteries X`,
chosen as the minimum element of `(indexSet x B).erase 0`. -/
@[expose]
noncomputable def coterieAnchor {n : ℕ} (x : Fin (n + 1) ≃ X)
    (B : {B : Set X // B ∈ coteries X}) : Fin (n + 1) :=
  ((indexSet x B.1).erase 0).min' (erase_zero_indexSet_nonempty x (mem_coteries.mp B.2))

/-- Explicit unfolding of `coterieAnchor`. -/
theorem coterieAnchor_def {n : ℕ} (x : Fin (n + 1) ≃ X) (B : {B : Set X // B ∈ coteries X}) :
    coterieAnchor x B =
      ((indexSet x B.1).erase 0).min' (erase_zero_indexSet_nonempty x (mem_coteries.mp B.2)) :=
  rfl

/-- The anchor `coterieAnchor x B` belongs to `(indexSet x B.1).erase 0`. -/
theorem coterieAnchor_mem_erase_zero {n : ℕ} (x : Fin (n + 1) ≃ X)
    (B : {B : Set X // B ∈ coteries X}) :
    coterieAnchor x B ∈ (indexSet x B.1).erase 0 :=
  Finset.min'_mem _ _

/-- The anchor `coterieAnchor x B` belongs to `indexSet x B.1`. -/
theorem coterieAnchor_mem_indexSet {n : ℕ} (x : Fin (n + 1) ≃ X)
    (B : {B : Set X // B ∈ coteries X}) :
    coterieAnchor x B ∈ indexSet x B.1 :=
  Finset.mem_of_mem_erase (coterieAnchor_mem_erase_zero x B)

/-- The anchor `coterieAnchor x B` is nonzero. -/
theorem coterieAnchor_ne_zero {n : ℕ} (x : Fin (n + 1) ≃ X)
    (B : {B : Set X // B ∈ coteries X}) :
    coterieAnchor x B ≠ 0 :=
  Finset.ne_of_mem_erase (coterieAnchor_mem_erase_zero x B)

/-- Index type for the canonical basis of `coterieZeroSubspace x`, consisting of pairs `(B, i)`
with `B ∈ coteries X` and `i ∈ ((indexSet x B).erase 0).erase (coterieAnchor x B)`. -/
abbrev CoterieBasisIndex {n : ℕ} (x : Fin (n + 1) ≃ X) : Type _ :=
  Σ B : {B : Set X // B ∈ coteries X},
    {i : Fin (n + 1) // i ∈ ((indexSet x B.1).erase 0).erase (coterieAnchor x B)}

variable (X) in
/-- Every nontrivial finite metric space has strictly fewer coteries than the sum of their
cardinalities, ensuring `(∑ B ∈ coteries X, B.ncard) - (coteries X).card` does not underflow. -/
theorem card_coteries_lt_sum_ncard :
    (coteries X).card < ∑ B ∈ coteries X, B.ncard := by
  have hpos : 0 < (coteries X).card := Finset.card_pos.mpr (coteries_nonempty X)
  have hle : ∑ B ∈ coteries X, 2 ≤ ∑ B ∈ coteries X, B.ncard :=
    Finset.sum_le_sum fun B hB ↦ (mem_coteries.mp hB).two_le_ncard
  rw [Finset.sum_const, smul_eq_mul] at hle
  omega

/-- Under a nondegenerate labelling `x` whose basepoint `x 0` lies in a coterie,
`(coteries X).card + 1 < ∑ B ∈ coteries X, B.ncard`, ensuring that
`(∑ B ∈ coteries X, B.ncard) - (coteries X).card - 1` is strictly positive and does not
underflow. -/
theorem card_coteries_add_one_lt_sum_ncard_of_isNondegenerate {n : ℕ} {x : Fin (n + 1) ≃ X}
    (hx : IsNondegenerate x) (h0 : x 0 ∈ ⋃ B ∈ coteries X, B) :
    (coteries X).card + 1 < ∑ B ∈ coteries X, B.ncard := by
  classical
  simp only [Set.mem_iUnion, exists_prop] at h0
  obtain ⟨B₀, hB₀, hx0B₀⟩ := h0
  have hB₀_cot : IsCoterie B₀ := mem_coteries.mp hB₀
  by_cases huniq : ∀ B' : Set X, IsCoterie B' → B' = B₀
  · have hne2 : B₀.ncard ≠ 2 := fun h2 ↦
      (isNondegenerate_iff x).mp hx B₀ hB₀_cot huniq h2 hx0B₀
    have hge3 : 3 ≤ B₀.ncard := by
      have h2 := hB₀_cot.two_le_ncard
      omega
    have hle_rest :
        ((coteries X).erase B₀).card ≤ ∑ B ∈ (coteries X).erase B₀, B.ncard := by
      rw [Finset.card_eq_sum_ones]
      exact Finset.sum_le_sum fun B hB ↦
        one_le_two.trans (mem_coteries.mp (Finset.mem_of_mem_erase hB)).two_le_ncard
    have hcard_erase : ((coteries X).erase B₀).card + 1 = (coteries X).card :=
      Finset.card_erase_add_one hB₀
    rw [← Finset.add_sum_erase _ _ hB₀]
    omega
  · push Not at huniq
    obtain ⟨B₁, hB₁_cot, hne⟩ := huniq
    have h2card : 2 ≤ (coteries X).card :=
      Finset.one_lt_card.mpr ⟨B₁, mem_coteries.mpr hB₁_cot, B₀, hB₀, hne⟩
    have hle : ∑ B ∈ coteries X, 2 ≤ ∑ B ∈ coteries X, B.ncard :=
      Finset.sum_le_sum fun B hB ↦ (mem_coteries.mp hB).two_le_ncard
    rw [Finset.sum_const, smul_eq_mul] at hle
    omega

private lemma coterieBasisIndex_mem_indexSet {n : ℕ} {x : Fin (n + 1) ≃ X}
    (p : CoterieBasisIndex x) : p.2.1 ∈ indexSet x p.1.1 :=
  Finset.mem_of_mem_erase (Finset.mem_of_mem_erase p.2.2)

private lemma coterieBasisIndex_ne_zero {n : ℕ} {x : Fin (n + 1) ≃ X}
    (p : CoterieBasisIndex x) : p.2.1 ≠ 0 :=
  Finset.ne_of_mem_erase (Finset.mem_of_mem_erase p.2.2)

private lemma coterieBasisIndex_ne_anchor {n : ℕ} {x : Fin (n + 1) ≃ X}
    (p : CoterieBasisIndex x) : p.2.1 ≠ coterieAnchor x p.1 :=
  Finset.ne_of_mem_erase p.2.2

private lemma coterieZeroSubspace_sum_eval {n : ℕ} {x : Fin (n + 1) ≃ X} {ι : Type*}
    (s : Finset ι) (f : ι → coterieZeroSubspace x) (j : Fin (n + 1)) :
    (∑ q ∈ s, f q).1.1 j = ∑ q ∈ s, (f q).1.1 j :=
  map_sum (AddMonoidHom.mk' (fun u : coterieZeroSubspace x ↦ u.1.1 j) fun _ _ ↦ rfl) f s

end AnchorDef

section BasisUltra

variable {X : Type*} [Fintype X] [MetricSpace X] [IsUltrametricDist X] [Nontrivial X]

private lemma single_sub_single_mem_zeroSumHyperplane {n : ℕ} (i k : Fin (n + 1)) :
    (Pi.single i (1 : ℝ) - Pi.single k (1 : ℝ)) ∈ zeroSumHyperplane n := by
  rw [mem_zeroSumHyperplane]
  simp [Finset.sum_sub_distrib]

private lemma single_sub_single_mem_coterieZeroSubspace {n : ℕ} (x : Fin (n + 1) ≃ X)
    (p : CoterieBasisIndex x) :
    (⟨Pi.single p.2.1 (1 : ℝ) - Pi.single (coterieAnchor x p.1) (1 : ℝ),
      single_sub_single_mem_zeroSumHyperplane p.2.1 (coterieAnchor x p.1)⟩ :
        zeroSumHyperplane n) ∈ coterieZeroSubspace x := by
  rw [mem_coterieZeroSubspace_iff]
  have hi_mem : p.2.1 ∈ indexSet x p.1.1 := coterieBasisIndex_mem_indexSet p
  have hk_mem : coterieAnchor x p.1 ∈ indexSet x p.1.1 := coterieAnchor_mem_indexSet x p.1
  refine ⟨⟨?_, fun j hj ↦ ?_⟩, fun B hB ↦ ?_⟩
  · simp [Pi.single_eq_of_ne (coterieBasisIndex_ne_zero p).symm,
      Pi.single_eq_of_ne (coterieAnchor_ne_zero x p.1).symm]
  · have hdisj : Disjoint (indexSet x (nonCoterieSet X)) (indexSet x p.1.1) := by
      refine disjoint_indexSet_of_disjoint x (Set.disjoint_left.mpr fun z hz₀ hzB ↦ ?_)
      exact (mem_nonCoterieSet.mp hz₀) p.1.1 (mem_coteries.mp p.1.2) hzB
    have hji : j ≠ p.2.1 := fun h ↦ Finset.disjoint_left.mp hdisj hj (h ▸ hi_mem)
    have hjk : j ≠ coterieAnchor x p.1 := fun h ↦ Finset.disjoint_left.mp hdisj hj (h ▸ hk_mem)
    simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hjk]
  · by_cases hBB : B = p.1.1
    · subst hBB
      simp [Finset.sum_sub_distrib, hi_mem, hk_mem]
    · have hdisj : Disjoint (indexSet x B) (indexSet x p.1.1) :=
        pairwiseDisjoint_indexSet_coteries x hB p.1.2 hBB
      refine Finset.sum_eq_zero fun j hj ↦ ?_
      have hji : j ≠ p.2.1 := fun h ↦ Finset.disjoint_left.mp hdisj hj (h ▸ hi_mem)
      have hjk : j ≠ coterieAnchor x p.1 := fun h ↦ Finset.disjoint_left.mp hdisj hj (h ▸ hk_mem)
      simp [Pi.single_eq_of_ne hji, Pi.single_eq_of_ne hjk]

/-- The basis vector `e_i - e_{k_B} ∈ coterieZeroSubspace x` associated with `p = (B, i)` in
`CoterieBasisIndex x`. -/
noncomputable def coterieZeroBasisVec {n : ℕ} (x : Fin (n + 1) ≃ X)
    (p : CoterieBasisIndex x) : coterieZeroSubspace x :=
  ⟨⟨Pi.single p.2.1 (1 : ℝ) - Pi.single (coterieAnchor x p.1) (1 : ℝ),
      single_sub_single_mem_zeroSumHyperplane p.2.1 (coterieAnchor x p.1)⟩,
    single_sub_single_mem_coterieZeroSubspace x p⟩

@[simp, grind =]
theorem coe_coterieZeroBasisVec {n : ℕ} (x : Fin (n + 1) ≃ X) (p : CoterieBasisIndex x) :
    (coterieZeroBasisVec x p).1.1 =
      Pi.single p.2.1 (1 : ℝ) - Pi.single (coterieAnchor x p.1) (1 : ℝ) := by
  rfl

private lemma coterieZeroBasisVec_eval_index {n : ℕ} (x : Fin (n + 1) ≃ X)
    [DecidableEq (CoterieBasisIndex x)] (p q : CoterieBasisIndex x) :
    (coterieZeroBasisVec x q).1.1 p.2.1 = if p = q then 1 else 0 := by
  rw [coe_coterieZeroBasisVec, Pi.sub_apply]
  have hne_anchor : p.2.1 ≠ coterieAnchor x q.1 := by
    by_cases hB : p.1 = q.1
    · rw [← hB]
      exact coterieBasisIndex_ne_anchor p
    · have hdisj : Disjoint (indexSet x p.1.1) (indexSet x q.1.1) :=
        pairwiseDisjoint_indexSet_coteries x p.1.2 q.1.2 fun heq ↦ hB (Subtype.ext heq)
      exact fun heq ↦ Finset.disjoint_left.mp hdisj (coterieBasisIndex_mem_indexSet p)
        (heq ▸ coterieAnchor_mem_indexSet x q.1)
  rw [Pi.single_eq_of_ne hne_anchor, sub_zero]
  split_ifs with hpq
  · subst hpq
    exact Pi.single_eq_same p.2.1 1
  · have hij_ne : p.2.1 ≠ q.2.1 := fun hij ↦ hpq <| by
      have hB_eq : p.1.1 = q.1.1 := by
        by_contra hne
        have hdisj : Disjoint (indexSet x p.1.1) (indexSet x q.1.1) :=
          pairwiseDisjoint_indexSet_coteries x p.1.2 q.1.2 hne
        exact Finset.disjoint_left.mp hdisj (coterieBasisIndex_mem_indexSet p)
          (hij ▸ coterieBasisIndex_mem_indexSet q)
      rcases p with ⟨Bp, ip, hip⟩
      rcases q with ⟨Bq, iq, hiq⟩
      have hBp : Bp = Bq := Subtype.ext hB_eq
      subst hBp
      have hipq : (⟨ip, hip⟩ : {i // i ∈ _}) = ⟨iq, hiq⟩ := Subtype.ext hij
      rw [hipq]
    simp [Pi.single_eq_of_ne hij_ne]

private lemma linearIndependent_coterieZeroBasisVec {n : ℕ} (x : Fin (n + 1) ≃ X) :
    LinearIndependent ℝ (coterieZeroBasisVec x) := by
  classical
  rw [Fintype.linearIndependent_iff]
  intro c hc p
  have heval : (∑ q : CoterieBasisIndex x, c q • coterieZeroBasisVec x q).1.1 p.2.1 = 0 := by
    rw [hc]
    rfl
  rw [coterieZeroSubspace_sum_eval] at heval
  simp only [SetLike.val_smul, Pi.smul_apply, smul_eq_mul, coterieZeroBasisVec_eval_index, mul_ite,
    mul_one, mul_zero, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte] at heval
  exact heval

private lemma eq_zero_of_mem_coterieZeroSubspace_of_eval_zero {n : ℕ} {x : Fin (n + 1) ≃ X}
    {δ : coterieZeroSubspace x} (hδ : ∀ p : CoterieBasisIndex x, δ.1.1 p.2.1 = 0) :
    δ = 0 := by
  obtain ⟨⟨h0, hX⟩, hB⟩ := mem_coterieZeroSubspace_iff.mp δ.2
  have h_nonanchor : ∀ (B : {B : Set X // B ∈ coteries X})
      (m : Fin (n + 1)), m ∈ (indexSet x B.1).erase (coterieAnchor x B) → δ.1.1 m = 0 := by
    intro B m hm
    by_cases hm0 : m = 0
    · exact hm0 ▸ h0
    · have hm' : m ∈ ((indexSet x B.1).erase 0).erase (coterieAnchor x B) := by
        rw [Finset.mem_erase, Finset.mem_erase]
        exact ⟨Finset.ne_of_mem_erase hm, hm0, Finset.mem_of_mem_erase hm⟩
      exact hδ ⟨B, ⟨m, hm'⟩⟩
  have h_all_B : ∀ B ∈ coteries X, ∀ j ∈ indexSet x B, δ.1.1 j = 0 := by
    intro B hB_mem j hj
    let Bs : {B : Set X // B ∈ coteries X} := ⟨B, hB_mem⟩
    by_cases hjk : j = coterieAnchor x Bs
    · rw [hjk]
      have hsumB := hB B hB_mem
      rw [← Finset.add_sum_erase _ _ (coterieAnchor_mem_indexSet x Bs),
        Finset.sum_eq_zero (h_nonanchor Bs), add_zero] at hsumB
      exact hsumB
    · exact h_nonanchor Bs j (Finset.mem_erase.mpr ⟨hjk, hj⟩)
  ext j
  change δ.1.1 j = 0
  have hj_univ : j ∈ indexSet x (nonCoterieSet X) ∪ (coteries X).biUnion (indexSet x) := by
    rw [indexSet_nonCoterieSet_union_biUnion_coteries]
    exact Finset.mem_univ j
  rcases Finset.mem_union.mp hj_univ with hjX | hjB
  · exact hX j hjX
  · obtain ⟨B, hB_mem, hjB⟩ := Finset.mem_biUnion.mp hjB
    exact h_all_B B hB_mem j hjB

private lemma top_le_span_coterieZeroBasisVec {n : ℕ} (x : Fin (n + 1) ≃ X) :
    (⊤ : Submodule ℝ (coterieZeroSubspace x)) ≤
      Submodule.span ℝ (Set.range (coterieZeroBasisVec x)) := by
  classical
  intro ξ _
  let w : coterieZeroSubspace x :=
    ∑ q : CoterieBasisIndex x, (ξ.1.1 q.2.1) • coterieZeroBasisVec x q
  have hw_mem : w ∈ Submodule.span ℝ (Set.range (coterieZeroBasisVec x)) :=
    Submodule.sum_mem _ fun q _ ↦
      Submodule.smul_mem _ _ (Submodule.subset_span ⟨q, rfl⟩)
  have hdiff : w - ξ = 0 := by
    refine eq_zero_of_mem_coterieZeroSubspace_of_eval_zero fun p ↦ ?_
    have hw_eval : w.1.1 p.2.1 = ξ.1.1 p.2.1 := by
      simp only [w, coterieZeroSubspace_sum_eval, SetLike.val_smul, Pi.smul_apply, smul_eq_mul,
        coterieZeroBasisVec_eval_index, mul_ite, mul_one, mul_zero, Finset.sum_ite_eq,
        Finset.mem_univ, ↓reduceIte]
    change w.1.1 p.2.1 - ξ.1.1 p.2.1 = 0
    rw [hw_eval, sub_self]
  rwa [← sub_eq_zero.mp hdiff]

/-- Explicit basis `{e_i - e_{k_B}}` of `coterieZeroSubspace x` indexed by `CoterieBasisIndex x`. -/
noncomputable def coterieZeroBasis {n : ℕ} (x : Fin (n + 1) ≃ X) :
    Module.Basis (CoterieBasisIndex x) ℝ (coterieZeroSubspace x) :=
  Module.Basis.mk (linearIndependent_coterieZeroBasisVec x) (top_le_span_coterieZeroBasisVec x)

@[simp, grind =]
theorem coterieZeroBasis_apply {n : ℕ} (x : Fin (n + 1) ≃ X) (p : CoterieBasisIndex x) :
    coterieZeroBasis x p = coterieZeroBasisVec x p := by
  rw [coterieZeroBasis, Module.Basis.mk_apply]

/-- Coordinate evaluation of `coterieZeroBasis x p` in `Fin (n + 1) → ℝ`. -/
theorem coe_coterieZeroBasis {n : ℕ} (x : Fin (n + 1) ≃ X) (p : CoterieBasisIndex x) :
    (coterieZeroBasis x p).1.1 =
      Pi.single p.2.1 (1 : ℝ) - Pi.single (coterieAnchor x p.1) (1 : ℝ) := by
  rw [coterieZeroBasis_apply, coe_coterieZeroBasisVec]

/-- Explicit basis of `coterieProjSubspace x` obtained by transporting `coterieZeroBasis x` across
the linear isomorphism induced by `zeroSumProjEquiv n`. -/
noncomputable def coterieProjBasis {n : ℕ} (x : Fin (n + 1) ≃ X) :
    Module.Basis (CoterieBasisIndex x) ℝ (coterieProjSubspace x) :=
  (coterieZeroBasis x).map
    (Submodule.equivMapOfInjective (zeroSumProjEquiv n).toLinearMap (zeroSumProjEquiv n).injective
      (coterieZeroSubspace x))

@[simp, grind =]
theorem coterieProjBasis_apply {n : ℕ} (x : Fin (n + 1) ≃ X) (p : CoterieBasisIndex x) :
    (coterieProjBasis x p).1 = zeroSumProjEquiv n (coterieZeroBasisVec x p).1 := by
  change
    (((coterieZeroBasis x).map
        (Submodule.equivMapOfInjective (zeroSumProjEquiv n).toLinearMap
          (zeroSumProjEquiv n).injective (coterieZeroSubspace x))
        p : Submodule.map (zeroSumProjEquiv n).toLinearMap (coterieZeroSubspace x))).1 = _
  simp [coterieZeroBasis_apply]

private lemma finrank_coterieZeroSubspace_add_card_coteries {n : ℕ} (x : Fin (n + 1) ≃ X) :
    Module.finrank ℝ (coterieZeroSubspace x) + (coteries X).card =
      ∑ B ∈ coteries X, ((indexSet x B).erase 0).card := by
  rw [Module.finrank_eq_card_basis (coterieZeroBasis x), Fintype.card_sigma]
  have hsum_attach :
      (∑ B : {B : Set X // B ∈ coteries X},
          Fintype.card
            {i : Fin (n + 1) // i ∈ ((indexSet x B.1).erase 0).erase (coterieAnchor x B)}) =
        ∑ B ∈ (coteries X).attach, (((indexSet x B.1).erase 0).card - 1) := by
    rw [Finset.univ_eq_attach]
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    rw [Fintype.card_coe, Finset.card_erase_of_mem (coterieAnchor_mem_erase_zero x B)]
  rw [hsum_attach]
  have hcard_eq : (coteries X).card = ∑ _B ∈ (coteries X).attach, 1 := by
    simp
  rw [hcard_eq, ← Finset.sum_add_distrib]
  have hattach_simp :
      (∑ B ∈ (coteries X).attach, ((((indexSet x B.1).erase 0).card - 1) + 1)) =
        ∑ B ∈ (coteries X).attach, ((indexSet x B.1).erase 0).card := by
    refine Finset.sum_congr rfl fun B _ ↦ ?_
    have hpos : 0 < ((indexSet x B.1).erase 0).card :=
      Finset.card_pos.mpr (erase_zero_indexSet_nonempty x (mem_coteries.mp B.2))
    omega
  rw [hattach_simp]
  exact Finset.sum_attach (coteries X) fun B ↦ ((indexSet x B).erase 0).card

/-- When `x 0 ∈ nonCoterieSet X`, the dimension of `coterieZeroSubspace x` equals
`(∑ B ∈ coteries X, B.ncard) - (coteries X).card`. -/
theorem finrank_coterieZeroSubspace_of_mem_nonCoterieSet {n : ℕ} {x : Fin (n + 1) ≃ X}
    (h0 : x 0 ∈ nonCoterieSet X) :
    Module.finrank ℝ (coterieZeroSubspace x) =
      (∑ B ∈ coteries X, B.ncard) - (coteries X).card := by
  have hadd := finrank_coterieZeroSubspace_add_card_coteries x
  have hsum_eq :
      (∑ B ∈ coteries X, ((indexSet x B).erase 0).card) = ∑ B ∈ coteries X, B.ncard := by
    refine Finset.sum_congr rfl fun B hB ↦ ?_
    have hnot0 : 0 ∉ indexSet x B := by
      rw [mem_indexSet]
      exact (mem_nonCoterieSet.mp h0) B (mem_coteries.mp hB)
    rw [Finset.erase_eq_of_notMem hnot0, card_indexSet]
  rw [hsum_eq] at hadd
  omega

/-- When `x 0 ∈ ⋃ B ∈ coteries X, B`, the dimension of `coterieZeroSubspace x` equals
`(∑ B ∈ coteries X, B.ncard) - (coteries X).card - 1`. -/
theorem finrank_coterieZeroSubspace_of_mem_biUnion_coteries {n : ℕ} {x : Fin (n + 1) ≃ X}
    (h0 : x 0 ∈ ⋃ B ∈ coteries X, B) :
    Module.finrank ℝ (coterieZeroSubspace x) =
      (∑ B ∈ coteries X, B.ncard) - (coteries X).card - 1 := by
  classical
  simp only [Set.mem_iUnion, exists_prop] at h0
  obtain ⟨B₀, hB₀, hx0B₀⟩ := h0
  have hadd := finrank_coterieZeroSubspace_add_card_coteries x
  have hsum_eq :
      (∑ B ∈ coteries X, ((indexSet x B).erase 0).card) + 1 = ∑ B ∈ coteries X, B.ncard := by
    rw [← Finset.add_sum_erase _ _ hB₀, ← Finset.add_sum_erase _ (fun B ↦ B.ncard) hB₀]
    have h0_mem : (0 : Fin (n + 1)) ∈ indexSet x B₀ := mem_indexSet.mpr hx0B₀
    have hB₀_card : ((indexSet x B₀).erase 0).card + 1 = B₀.ncard := by
      rw [Finset.card_erase_add_one h0_mem, card_indexSet]
    have hrest :
        (∑ B ∈ (coteries X).erase B₀, ((indexSet x B).erase 0).card) =
          ∑ B ∈ (coteries X).erase B₀, B.ncard := by
      refine Finset.sum_congr rfl fun B hB ↦ ?_
      have hne : B ≠ B₀ := Finset.ne_of_mem_erase hB
      have hB_mem : B ∈ coteries X := Finset.mem_of_mem_erase hB
      have hdisj : Disjoint B B₀ := pairwiseDisjoint_coteries X hB_mem hB₀ hne
      have hnot0 : (0 : Fin (n + 1)) ∉ indexSet x B := by
        rw [mem_indexSet]
        exact fun hxB ↦ Set.disjoint_left.mp hdisj hxB hx0B₀
      rw [Finset.erase_eq_of_notMem hnot0, card_indexSet]
    rw [hrest]
    omega
  omega

/-- When `x 0 ∈ nonCoterieSet X`, the dimension of `coterieProjSubspace x` equals
`(∑ B ∈ coteries X, B.ncard) - (coteries X).card`. -/
theorem finrank_coterieProjSubspace_of_mem_nonCoterieSet {n : ℕ} {x : Fin (n + 1) ≃ X}
    (h0 : x 0 ∈ nonCoterieSet X) :
    Module.finrank ℝ (coterieProjSubspace x) =
      (∑ B ∈ coteries X, B.ncard) - (coteries X).card := by
  rw [finrank_coterieProjSubspace_eq, finrank_coterieZeroSubspace_of_mem_nonCoterieSet h0]

/-- When `x 0 ∈ ⋃ B ∈ coteries X, B`, the dimension of `coterieProjSubspace x` equals
`(∑ B ∈ coteries X, B.ncard) - (coteries X).card - 1`. -/
theorem finrank_coterieProjSubspace_of_mem_biUnion_coteries {n : ℕ} {x : Fin (n + 1) ≃ X}
    (h0 : x 0 ∈ ⋃ B ∈ coteries X, B) :
    Module.finrank ℝ (coterieProjSubspace x) =
      (∑ B ∈ coteries X, B.ncard) - (coteries X).card - 1 := by
  rw [finrank_coterieProjSubspace_eq, finrank_coterieZeroSubspace_of_mem_biUnion_coteries h0]

/-- Under a nondegenerate labelling `x`, `coterieZeroSubspace x` has strictly positive dimension. -/
theorem finrank_coterieZeroSubspace_pos {n : ℕ} {x : Fin (n + 1) ≃ X}
    (hx : IsNondegenerate x) : 0 < Module.finrank ℝ (coterieZeroSubspace x) := by
  by_cases h0 : x 0 ∈ nonCoterieSet X
  · rw [finrank_coterieZeroSubspace_of_mem_nonCoterieSet h0]
    have hlt := card_coteries_lt_sum_ncard X
    omega
  · have h0' : x 0 ∈ ⋃ B ∈ coteries X, B := by
      rw [nonCoterieSet_def, Set.mem_sdiff] at h0
      push Not at h0
      exact h0 (Set.mem_univ _)
    rw [finrank_coterieZeroSubspace_of_mem_biUnion_coteries h0']
    have hlt := card_coteries_add_one_lt_sum_ncard_of_isNondegenerate hx h0'
    omega

/-- Under a nondegenerate labelling `x`, `coterieProjSubspace x` has strictly positive dimension. -/
theorem finrank_coterieProjSubspace_pos {n : ℕ} {x : Fin (n + 1) ≃ X}
    (hx : IsNondegenerate x) : 0 < Module.finrank ℝ (coterieProjSubspace x) := by
  rw [finrank_coterieProjSubspace_eq]
  exact finrank_coterieZeroSubspace_pos hx

end BasisUltra

end BasisAndDimension

/-! ### 5. Concrete Basis on `RobertsonExample` -/

section RobertsonExampleBasis

private lemma indexSet_nonCoterieSet_robertsonExample :
    indexSet robertsonLabelling (nonCoterieSet RobertsonExample) = {0} := by
  ext i
  rw [mem_indexSet, nonCoterieSet_robertsonExample, Set.mem_singleton_iff,
    robertsonLabelling.injective.eq_iff, Finset.mem_singleton]

private lemma indexSet_robertsonCoterie₁ :
    indexSet robertsonLabelling robertsonCoterie₁ = {1, 2} := by
  ext i
  rw [mem_indexSet, robertsonLabelling_apply, robertsonCoterie₁_def]
  fin_cases i <;> simp [RobertsonExample.ext_iff]

private lemma indexSet_robertsonCoterie₂ :
    indexSet robertsonLabelling robertsonCoterie₂ = {3, 4} := by
  ext i
  rw [mem_indexSet, robertsonLabelling_apply, robertsonCoterie₂_def]
  fin_cases i <;> simp [RobertsonExample.ext_iff]

private lemma indexSet_robertsonCoterie₃ :
    indexSet robertsonLabelling robertsonCoterie₃ = {5, 6} := by
  ext i
  rw [mem_indexSet, robertsonLabelling_apply, robertsonCoterie₃_def]
  fin_cases i <;> simp [RobertsonExample.ext_iff]

/-- Explicit coordinate characterization of membership in
`coterieProjSubspace robertsonLabelling`. -/
theorem mem_coterieProjSubspace_robertsonLabelling_iff (η : Fin 6 → ℝ) :
    η ∈ coterieProjSubspace robertsonLabelling ↔
      η 0 + η 1 = 0 ∧ η 2 + η 3 = 0 ∧ η 4 + η 5 = 0 := by
  rw [mem_coterieProjSubspace_iff_cons_zero, indexSet_nonCoterieSet_robertsonExample,
    coteries_robertsonExample]
  simp only [Finset.mem_singleton, forall_eq, Fin.cons_zero, true_and, Finset.mem_insert,
    forall_eq_or_imp]
  rw [indexSet_robertsonCoterie₁, indexSet_robertsonCoterie₂, indexSet_robertsonCoterie₃]
  have h12 : (∑ i ∈ ({1, 2} : Finset (Fin 7)), (Fin.cons 0 η : Fin 7 → ℝ) i) = η 0 + η 1 := by
    rw [Finset.sum_pair (by decide)]
    rfl
  have h34 : (∑ i ∈ ({3, 4} : Finset (Fin 7)), (Fin.cons 0 η : Fin 7 → ℝ) i) = η 2 + η 3 := by
    rw [Finset.sum_pair (by decide)]
    rfl
  have h56 : (∑ i ∈ ({5, 6} : Finset (Fin 7)), (Fin.cons 0 η : Fin 7 → ℝ) i) = η 4 + η 5 := by
    rw [Finset.sum_pair (by decide)]
    rfl
  rw [h12, h34, h56]

/-- The three explicit basis vectors `(-1, 1, 0, 0, 0, 0)`, `(0, 0, -1, 1, 0, 0)`, and
`(0, 0, 0, 0, -1, 1)` of `coterieProjSubspace robertsonLabelling`. -/
@[expose]
def robertsonBasisVec : Fin 3 → (Fin 6 → ℝ)
  | 0 => ![-1, 1, 0, 0, 0, 0]
  | 1 => ![0, 0, -1, 1, 0, 0]
  | 2 => ![0, 0, 0, 0, -1, 1]

/-- Explicit unfolding of `robertsonBasisVec`. -/
theorem robertsonBasisVec_def :
    robertsonBasisVec =
      fun k : Fin 3 ↦
        match k with
        | 0 => ![-1, 1, 0, 0, 0, 0]
        | 1 => ![0, 0, -1, 1, 0, 0]
        | 2 => ![0, 0, 0, 0, -1, 1] :=
  rfl

@[simp, grind =]
theorem robertsonBasisVec_zero :
    robertsonBasisVec 0 = ![-1, 1, 0, 0, 0, 0] :=
  rfl

@[simp, grind =]
theorem robertsonBasisVec_one :
    robertsonBasisVec 1 = ![0, 0, -1, 1, 0, 0] :=
  rfl

@[simp, grind =]
theorem robertsonBasisVec_two :
    robertsonBasisVec 2 = ![0, 0, 0, 0, -1, 1] :=
  rfl

/-- Every vector `robertsonBasisVec k` belongs to `coterieProjSubspace robertsonLabelling`. -/
theorem robertsonBasisVec_mem (k : Fin 3) :
    robertsonBasisVec k ∈ coterieProjSubspace robertsonLabelling := by
  rw [mem_coterieProjSubspace_robertsonLabelling_iff]
  fin_cases k <;> norm_num

private lemma linearIndependent_robertsonBasisSub :
    LinearIndependent ℝ
      (fun k : Fin 3 ↦
        (⟨robertsonBasisVec k, robertsonBasisVec_mem k⟩ :
          coterieProjSubspace robertsonLabelling)) := by
  rw [Fintype.linearIndependent_iff]
  intro g hg k
  rw [Fin.sum_univ_three] at hg
  have heval (j : Fin 6) :
      g 0 * robertsonBasisVec 0 j + g 1 * robertsonBasisVec 1 j +
        g 2 * robertsonBasisVec 2 j = 0 := by
    have hj := congrArg (fun u : coterieProjSubspace robertsonLabelling ↦ u.1 j) hg
    simpa only [Submodule.coe_add, Submodule.coe_smul_of_tower, ZeroMemClass.coe_zero, Pi.add_apply,
      Pi.smul_apply, Pi.zero_apply, smul_eq_mul] using hj
  fin_cases k
  · have h1 := heval 1; norm_num at h1; exact h1
  · have h3 := heval 3; norm_num at h3; exact h3
  · have h5 := heval 5; norm_num at h5; exact h5

private lemma top_le_span_robertsonBasisSub :
    (⊤ : Submodule ℝ (coterieProjSubspace robertsonLabelling)) ≤
      Submodule.span ℝ
        (Set.range fun k : Fin 3 ↦
          (⟨robertsonBasisVec k, robertsonBasisVec_mem k⟩ :
            coterieProjSubspace robertsonLabelling)) := by
  intro u _
  let v : Fin 3 → coterieProjSubspace robertsonLabelling :=
    fun k ↦ ⟨robertsonBasisVec k, robertsonBasisVec_mem k⟩
  obtain ⟨h01, h23, h45⟩ := (mem_coterieProjSubspace_robertsonLabelling_iff u.1).mp u.2
  have hu_eq : u = u.1 1 • v 0 + u.1 3 • v 1 + u.1 5 • v 2 := by
    ext j
    simp only [Submodule.coe_add, Submodule.coe_smul_of_tower, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, v]
    fin_cases j <;> simp <;> linarith
  rw [hu_eq]
  refine Submodule.add_mem _ (Submodule.add_mem _ ?_ ?_) ?_
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨0, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨1, rfl⟩)
  · exact Submodule.smul_mem _ _ (Submodule.subset_span ⟨2, rfl⟩)

/-- Explicit three-element `ℝ`-basis of `coterieProjSubspace robertsonLabelling` formed by
`robertsonBasisVec 0`, `robertsonBasisVec 1`, and `robertsonBasisVec 2`. -/
noncomputable def robertsonProjBasis :
    Module.Basis (Fin 3) ℝ (coterieProjSubspace robertsonLabelling) :=
  Module.Basis.mk linearIndependent_robertsonBasisSub top_le_span_robertsonBasisSub

@[simp, grind =]
theorem coe_robertsonProjBasis (k : Fin 3) :
    (robertsonProjBasis k : Fin 6 → ℝ) = robertsonBasisVec k := by
  rw [robertsonProjBasis, Module.Basis.mk_apply]

/-- The projected coterie-balanced subspace `coterieProjSubspace robertsonLabelling` is
`3`-dimensional. -/
theorem finrank_coterieProjSubspace_robertsonLabelling :
    Module.finrank ℝ (coterieProjSubspace robertsonLabelling) = 3 :=
  (Module.finrank_eq_card_basis robertsonProjBasis).trans (Fintype.card_fin 3)

/-- The vector `(1, 0, -1, 0, 0, 0)` has total coordinate sum `0` across coteries as a whole, yet
fails to balance on `B₁ = {x₁, x₂}` and `B₂ = {x₃, x₄}` individually, and therefore does not lie
in `coterieProjSubspace robertsonLabelling`. -/
theorem robertsonZeroCounterexample_not_mem :
    (![1, 0, -1, 0, 0, 0] : Fin 6 → ℝ) ∉ coterieProjSubspace robertsonLabelling := by
  rw [mem_coterieProjSubspace_robertsonLabelling_iff]
  norm_num

end RobertsonExampleBasis

end Papers.arxiv_2504_14840
