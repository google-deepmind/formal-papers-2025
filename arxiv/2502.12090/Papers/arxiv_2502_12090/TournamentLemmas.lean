module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shohei Satake, "On cyclotomic
   nearly-doubly-regular tournaments", arXiv:2502.12090v2, https://arxiv.org/abs/2502.12090v2.
   Original paper copyright (c) 2025 Shohei Satake, licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_12090.Defs

import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring

/-!
# Characterizations, Isomorphisms, and Concrete Examples of Nearly-Doubly-Regular Tournaments

This module formalizes the structural characterizations, Cayley isomorphism remarks, and concrete
small-order verifications for nearly-doubly-regular tournaments ($NDR_n$) from Sections 2, 3, and 4
of Shohei Satake, *On cyclotomic nearly-doubly-regular tournaments* (`arXiv:2502.12090v2`):

1. **Induced neighborhood cardinalities and degree identities in regular tournaments**:
   - In a regular tournament `T` on `V`, `Fintype.card (T.outNeighborSet u)` and
     `Fintype.card (T.inNeighborSet u)` both equal `(Fintype.card V - 1) / 2`.
   - When `Fintype.card V % 4 = 1`, both induced neighborhoods have even cardinality, with half
     cardinalities `(Fintype.card V - 1) / 4` and `(Fintype.card V - 5) / 4`.
   - Connection between induced out-degrees in `T.induce (T.outNeighborSet u)` and
     `T.induce (T.inNeighborSet u)` and `commonOutNeighborCount T u v.1`.
2. **Lemma 6 (`\label{lem-ND1}`, `main.tex:169-177`)**:
   - `lem_ND1` and `lem_ND1_iff`: a regular tournament `T` of order `n ≡ 1 (mod 4)` is an $NDR_n$
     if and only if for every pair of distinct vertices `u ≠ v`,
     `commonOutNeighborCount T u v ∈ {(n - 1) / 4, (n - 5) / 4}`.
3. **Lemma 7 (`\label{lem-ND2}`, `main.tex:180-192`)**:
   - `lem_ND2`: for a finite abelian group `G` of order `n ≡ 1 (mod 4)` and a skew partition
     `D ⊆ G \ {0}`, `cayleyDigraph G D` is an $NDR_n$ if and only if `D` is an
     `(n, (n - 1) / 2, (n - 5) / 4)`-almost difference set of `G`.
4. **Remark 9 (`main.tex:217-220`) and Section 4 Remark (1) (`main.tex:402`)**:
   - `cyclotomicCoset_four_union_succ` and `cayleyDigraphCyclotomicCosetIso`:
     $C_i^{(4)} \cup C_{i+1}^{(4)} = g^i (C_0^{(4)} \cup C_1^{(4)})$ and the explicit digraph
     isomorphism $x \mapsto g^i x$ between the corresponding Cayley digraphs.
   - `cyclotomicTournamentAffineIso`: for $a \in C_0^{(4)}$ and $b \in F$, the affine map
     $\sigma_{a, b}(x) = a x + b$ is a digraph automorphism of $CT_q = \mathrm{Cay}(F, D)$.
5. **Example 10 (`\label{eg:1}`, `main.tex:222-228`), Example 14 (`main.tex:268-272`), and
   Section 4 Remark (3) (`main.tex:411-413`)**:
   - Concrete verifications on `ZMod 13` ($q = 13$, $g = 2$), `ZMod 29` ($q = 29$, $g = 2$), and
     `ZMod 9` (Tabib's rotational $NDR_9$ `{1, 2, 3, 5}` and Szekeres's `{3, 5, 7, 8}` related by
     `x ↦ 4 * x`).
-/

public section

open Finset Function
open scoped Pointwise

namespace Papers.arxiv_2502_12090

/-! ### 1. Induced Neighborhood Cardinalities and Degrees in Regular Tournaments -/

section InducedNeighborhoods

variable {V : Type*} [Fintype V] {T : Digraph V}

/-- In a regular tournament `T`, the out-neighborhood `T.outNeighborSet u` of every vertex `u` has
cardinality `(Fintype.card V - 1) / 2`. -/
theorem IsRegularTournament.card_outNeighborSet (hreg : IsRegularTournament T) (u : V)
    [Fintype (T.outNeighborSet u)] :
    Fintype.card (T.outNeighborSet u) = (Fintype.card V - 1) / 2 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← Digraph.outDegree_eq_ncard,
    hreg.outDegree_eq u]

/-- In a regular tournament `T`, the in-neighborhood `T.inNeighborSet u` of every vertex `u` has
cardinality `(Fintype.card V - 1) / 2`. -/
theorem IsRegularTournament.card_inNeighborSet (hreg : IsRegularTournament T) (u : V)
    [Fintype (T.inNeighborSet u)] :
    Fintype.card (T.inNeighborSet u) = (Fintype.card V - 1) / 2 := by
  rw [← Nat.card_eq_fintype_card, Nat.card_coe_set_eq, ← Digraph.inDegree_eq_ncard,
    hreg.inDegree_eq u]

/-- When `Fintype.card V % 4 = 1`, the out-neighborhood of any vertex `u` in a regular tournament
`T` has even cardinality. -/
theorem IsRegularTournament.even_card_outNeighborSet (hreg : IsRegularTournament T)
    (hmod : Fintype.card V % 4 = 1) (u : V) [Fintype (T.outNeighborSet u)] :
    Even (Fintype.card (T.outNeighborSet u)) := by
  rw [hreg.card_outNeighborSet u]
  exact ⟨(Fintype.card V - 1) / 4, by omega⟩

/-- When `Fintype.card V % 4 = 1`, the in-neighborhood of any vertex `u` in a regular tournament
`T` has even cardinality. -/
theorem IsRegularTournament.even_card_inNeighborSet (hreg : IsRegularTournament T)
    (hmod : Fintype.card V % 4 = 1) (u : V) [Fintype (T.inNeighborSet u)] :
    Even (Fintype.card (T.inNeighborSet u)) := by
  rw [hreg.card_inNeighborSet u]
  exact ⟨(Fintype.card V - 1) / 4, by omega⟩

/-- Half the cardinality of `T.outNeighborSet u` in a regular tournament `T` is
`(Fintype.card V - 1) / 4`. -/
theorem IsRegularTournament.card_outNeighborSet_div_two (hreg : IsRegularTournament T)
    (u : V) [Fintype (T.outNeighborSet u)] :
    Fintype.card (T.outNeighborSet u) / 2 = (Fintype.card V - 1) / 4 := by
  rw [hreg.card_outNeighborSet u]
  omega

/-- When `Fintype.card V % 4 = 1`, one less than half the cardinality of `T.outNeighborSet u` in a
regular tournament `T` is `(Fintype.card V - 5) / 4`. -/
theorem IsRegularTournament.card_outNeighborSet_div_two_sub_one (hreg : IsRegularTournament T)
    (hmod : Fintype.card V % 4 = 1) (u : V) [Fintype (T.outNeighborSet u)] :
    Fintype.card (T.outNeighborSet u) / 2 - 1 = (Fintype.card V - 5) / 4 := by
  rw [hreg.card_outNeighborSet u]
  omega

/-- Half the cardinality of `T.inNeighborSet u` in a regular tournament `T` is
`(Fintype.card V - 1) / 4`. -/
theorem IsRegularTournament.card_inNeighborSet_div_two (hreg : IsRegularTournament T)
    (u : V) [Fintype (T.inNeighborSet u)] :
    Fintype.card (T.inNeighborSet u) / 2 = (Fintype.card V - 1) / 4 := by
  rw [hreg.card_inNeighborSet u]
  omega

/-- When `Fintype.card V % 4 = 1`, one less than half the cardinality of `T.inNeighborSet u` in a
regular tournament `T` is `(Fintype.card V - 5) / 4`. -/
theorem IsRegularTournament.card_inNeighborSet_div_two_sub_one (hreg : IsRegularTournament T)
    (hmod : Fintype.card V % 4 = 1) (u : V) [Fintype (T.inNeighborSet u)] :
    Fintype.card (T.inNeighborSet u) / 2 - 1 = (Fintype.card V - 5) / 4 := by
  rw [hreg.card_inNeighborSet u]
  omega

/-- Every out-neighbor `v : T.outNeighborSet u` in a regular tournament `T` is distinct from `u`. -/
theorem IsRegularTournament.val_ne_of_mem_outNeighborSet (hreg : IsRegularTournament T)
    {u : V} (v : T.outNeighborSet u) : v.1 ≠ u :=
  (hreg.isTournament.isLoopless.ne_of_adj (Digraph.mem_outNeighborSet_iff.mp v.2)).symm

/-- Every in-neighbor `v : T.inNeighborSet u` in a regular tournament `T` is distinct from `u`. -/
theorem IsRegularTournament.val_ne_of_mem_inNeighborSet (hreg : IsRegularTournament T)
    {u : V} (v : T.inNeighborSet u) : v.1 ≠ u :=
  hreg.isTournament.isLoopless.ne_of_adj (Digraph.mem_inNeighborSet_iff.mp v.2)

/-- For an out-neighbor `v : T.outNeighborSet u` in a regular tournament `T`, `v.1 ≠ u` and the
induced out-degree of `v` in `T.induce (T.outNeighborSet u)` equals
`commonOutNeighborCount T u v.1`. -/
theorem IsRegularTournament.val_ne_and_outDegree_induce_outNeighborSet
    (hreg : IsRegularTournament T) (u : V) [Fintype (T.outNeighborSet u)]
    (v : T.outNeighborSet u) :
    v.1 ≠ u ∧ (T.induce (T.outNeighborSet u)).outDegree v = commonOutNeighborCount T u v.1 :=
  ⟨hreg.val_ne_of_mem_outNeighborSet v, outDegree_induce_outNeighborSet T u v⟩

/-- In a regular tournament `T`, for every in-neighbor `v : T.inNeighborSet u`, the induced
out-degree of `v` in `T.induce (T.inNeighborSet u)` satisfies
`outDegree v + 1 + commonOutNeighborCount T u v.1 = (Fintype.card V - 1) / 2`. -/
theorem IsRegularTournament.outDegree_induce_inNeighborSet_add_commonOutNeighborCount
    (hreg : IsRegularTournament T) (u : V) [Fintype (T.inNeighborSet u)]
    (v : T.inNeighborSet u) :
    (T.induce (T.inNeighborSet u)).outDegree v + 1 + commonOutNeighborCount T u v.1 =
      (Fintype.card V - 1) / 2 := by
  rw [_root_.Papers.arxiv_2502_12090.outDegree_induce_inNeighborSet_add_commonOutNeighborCount
    hreg.isTournament u v, hreg.outDegree_eq v.1]

/-- Combined distinctness and degree-sum identity for `v : T.inNeighborSet u` in a regular
tournament `T`. -/
theorem IsRegularTournament.val_ne_and_outDegree_induce_inNeighborSet
    (hreg : IsRegularTournament T) (u : V) [Fintype (T.inNeighborSet u)]
    (v : T.inNeighborSet u) :
    v.1 ≠ u ∧
      (T.induce (T.inNeighborSet u)).outDegree v + 1 + commonOutNeighborCount T u v.1 =
        (Fintype.card V - 1) / 2 :=
  ⟨hreg.val_ne_of_mem_inNeighborSet v,
    hreg.outDegree_induce_inNeighborSet_add_commonOutNeighborCount u v⟩

end InducedNeighborhoods

/-! ### 2. Lemma 6: Common Out-Neighborhood Characterization of $NDR_n$ -/

section Lemma6

variable {V : Type*} [Fintype V] {T : Digraph V}

/-- Lemma 6 (`\label{lem-ND1}`, `main.tex:169-177`): a regular tournament `T` on
`n = Fintype.card V` vertices with `n % 4 = 1` is a nearly-doubly-regular tournament ($NDR_n$) if
for every pair of distinct vertices `u ≠ v`, `commonOutNeighborCount T u v` is `(n - 1) / 4` or
`(n - 5) / 4`. -/
theorem lem_ND1 (hreg : IsRegularTournament T) (hmod : Fintype.card V % 4 = 1)
    (hcommon : ∀ u v : V, u ≠ v →
      commonOutNeighborCount T u v = (Fintype.card V - 1) / 4 ∨
        commonOutNeighborCount T u v = (Fintype.card V - 5) / 4) :
    IsNearlyDoublyRegularTournament T := by
  let _ : ∀ v : V, Fintype (T.outNeighborSet v) := fun _ ↦ Fintype.ofFinite _
  let _ : ∀ v : V, Fintype (T.inNeighborSet v) := fun _ ↦ Fintype.ofFinite _
  rw [isNearlyDoublyRegularTournament_iff]
  refine ⟨hreg, hmod, fun u ↦ ⟨?_, ?_⟩⟩
  · rw [isNearRegularTournament_iff]
    refine ⟨hreg.isTournament.induce _, hreg.even_card_outNeighborSet hmod u, fun v ↦ ?_⟩
    rw [outDegree_induce_outNeighborSet, hreg.card_outNeighborSet_div_two_sub_one hmod u,
      hreg.card_outNeighborSet_div_two u]
    exact hcommon u v.1 (hreg.val_ne_of_mem_outNeighborSet v).symm
  · rw [isNearRegularTournament_iff]
    refine ⟨hreg.isTournament.induce _, hreg.even_card_inNeighborSet hmod u, fun v ↦ ?_⟩
    have hne : u ≠ v.1 := (hreg.val_ne_of_mem_inNeighborSet v).symm
    have hcard_ge : 2 ≤ Fintype.card V := by
      have : Nontrivial V := ⟨⟨u, v.1, hne⟩⟩
      exact Fintype.one_lt_card
    have hsum := hreg.outDegree_induce_inNeighborSet_add_commonOutNeighborCount u v
    rw [hreg.card_inNeighborSet_div_two_sub_one hmod u,
      hreg.card_inNeighborSet_div_two u]
    rcases hcommon u v.1 hne with h1 | h2
    · right
      omega
    · left
      omega

/-- Full equivalence form of Lemma 6 (`\label{lem-ND1}`, `main.tex:169-177`): for a regular
tournament `T` of order `n ≡ 1 (mod 4)`, `T` is nearly-doubly-regular if and only if every pair of
distinct vertices `u ≠ v` has `(n - 1) / 4` or `(n - 5) / 4` common out-neighbors. -/
theorem lem_ND1_iff (hreg : IsRegularTournament T) (hmod : Fintype.card V % 4 = 1) :
    IsNearlyDoublyRegularTournament T ↔
      ∀ u v : V, u ≠ v →
        commonOutNeighborCount T u v = (Fintype.card V - 1) / 4 ∨
          commonOutNeighborCount T u v = (Fintype.card V - 5) / 4 := by
  refine ⟨fun hndr u v huv ↦ ?_, lem_ND1 hreg hmod⟩
  let _ : ∀ w : V, Fintype (T.outNeighborSet w) := fun _ ↦ Fintype.ofFinite _
  let _ : ∀ w : V, Fintype (T.inNeighborSet w) := fun _ ↦ Fintype.ofFinite _
  rw [isNearlyDoublyRegularTournament_iff] at hndr
  rcases hreg.isTournament.adj_or_adj huv with huv_adj | hvu_adj
  · have hnear := (hndr.2.2 u).1
    have hdeg := hnear.outDegree_eq_or ⟨v, Digraph.mem_outNeighborSet_iff.mpr huv_adj⟩
    rwa [outDegree_induce_outNeighborSet, hreg.card_outNeighborSet_div_two_sub_one hmod u,
      hreg.card_outNeighborSet_div_two u] at hdeg
  · have hnear := (hndr.2.2 v).1
    have hdeg := hnear.outDegree_eq_or ⟨u, Digraph.mem_outNeighborSet_iff.mpr hvu_adj⟩
    rwa [outDegree_induce_outNeighborSet, commonOutNeighborCount_comm,
      hreg.card_outNeighborSet_div_two_sub_one hmod v,
      hreg.card_outNeighborSet_div_two v] at hdeg

end Lemma6

/-! ### 3. Lemma 7: Almost Difference Set Characterization of Cayley $NDR_n$ -/

section Lemma7

/-- Lemma 7 (`\label{lem-ND2}`, `main.tex:180-192`): let `G` be a finite abelian group of order
`n ≡ 1 (mod 4)` and let `D ⊆ G \ {0}` be a skew partition of `G \ {0}`. Then the Cayley digraph
`cayleyDigraph G D` is a nearly-doubly-regular tournament ($NDR_n$) if and only if `D` is an
`(n, (n - 1) / 2, (n - 5) / 4)`-almost difference set of `G`. -/
theorem lem_ND2 {G : Type*} [AddCommGroup G] [Fintype G] [DecidableEq G]
    {n : ℕ} {D : Finset G} (hcard : Fintype.card G = n) (hmod : n % 4 = 1)
    (hskew : IsSkewPartition D) :
    IsNearlyDoublyRegularTournament (cayleyDigraph G D) ↔
      IsAlmostDifferenceSet n ((n - 1) / 2) ((n - 5) / 4) D := by
  have hreg : IsRegularTournament (cayleyDigraph G D) := hskew.isRegularTournament_cayleyDigraph
  have hmodG : Fintype.card G % 4 = 1 := hcard ▸ hmod
  rw [lem_ND1_iff hreg hmodG]
  constructor
  · intro hcommon
    refine isAlmostDifferenceSet_of_addDiffCount_eq_or hcard hmod
      (hcard ▸ hskew.card_eq) hskew.zero_notMem fun a ha ↦ ?_
    have h1 := hcommon a 0 (by simpa using ha)
    rw [commonOutNeighborCount_cayleyDigraph, sub_zero, hcard] at h1
    exact h1.symm
  · intro hads u v huv
    have hne : u - v ≠ 0 := sub_ne_zero.mpr huv
    have hcard_ge : 2 ≤ n := by
      have : Nontrivial G := ⟨⟨u, v, huv⟩⟩
      have : 1 < Fintype.card G := Fintype.one_lt_card
      omega
    have hl1 : (n - 5) / 4 + 1 = (n - 1) / 4 := by omega
    rw [commonOutNeighborCount_cayleyDigraph, hcard]
    rcases hads.addDiffCount_eq_or hne with h1 | h2
    · exact Or.inr h1
    · exact Or.inl (h2.trans hl1)

end Lemma7

/-! ### 4. Remark 9 and Section 4 Remark (1): Cyclotomic Coset Shifts and Automorphisms -/

section CyclotomicIsomorphisms

variable {F : Type*} [Field F] [Fintype F] [DecidableEq F]

/-- Shifting the index of a cyclotomic coset by `i` multiplies every element by `g ^ i`. -/
theorem cyclotomicCoset_add (g : F) (e i j : ℕ) :
    cyclotomicCoset g e (i + j) = (cyclotomicCoset g e j).image (fun x : F ↦ g ^ i * x) := by
  ext x
  simp only [mem_cyclotomicCoset_iff, mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact ⟨g ^ j * y, ⟨y, hy, rfl⟩, by ring⟩
  · rintro ⟨_, ⟨y, hy, rfl⟩, rfl⟩
    exact ⟨y, hy, by ring⟩

/-- Remark 9 (`main.tex:217-220`): for any `i : ℕ`,
$C_i^{(4)} \cup C_{i+1}^{(4)} = g^i (C_0^{(4)} \cup C_1^{(4)})$. -/
theorem cyclotomicCoset_four_union_succ (g : F) (i : ℕ) :
    cyclotomicCoset g 4 i ∪ cyclotomicCoset g 4 (i + 1) =
      (cyclotomicCoset g 4 0 ∪ cyclotomicCoset g 4 1).image (fun x : F ↦ g ^ i * x) := by
  rw [image_union, ← cyclotomicCoset_add g 4 i 0, ← cyclotomicCoset_add g 4 i 1, add_zero]

/-- Remark 9 (`main.tex:217-220`): for any `g ≠ 0` in a finite field `F` and any `i : ℕ`, the map
`x ↦ g ^ i * x` is a digraph isomorphism from
`cayleyDigraph F (cyclotomicCoset g 4 0 ∪ cyclotomicCoset g 4 1)` to
`cayleyDigraph F (cyclotomicCoset g 4 i ∪ cyclotomicCoset g 4 (i + 1))`. -/
def cayleyDigraphCyclotomicCosetIso {g : F} (hg : g ≠ 0) (i : ℕ) :
    (cayleyDigraph F (cyclotomicCoset g 4 0 ∪ cyclotomicCoset g 4 1)).Iso
      (cayleyDigraph F (cyclotomicCoset g 4 i ∪ cyclotomicCoset g 4 (i + 1))) where
  toFun x := g ^ i * x
  invFun x := (g ^ i)⁻¹ * x
  left_inv x := inv_mul_cancel_left₀ (pow_ne_zero i hg) x
  right_inv x := mul_inv_cancel_left₀ (pow_ne_zero i hg) x
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, cayleyDigraph_adj, cyclotomicCoset_four_union_succ g i, mem_image]
    rw [← mul_sub]
    constructor
    · rintro ⟨z, hz, heq⟩
      have hzx : z = x - y := mul_left_cancel₀ (pow_ne_zero i hg) heq
      exact hzx ▸ hz
    · intro hxy
      exact ⟨x - y, hxy, rfl⟩

@[simp]
theorem cayleyDigraphCyclotomicCosetIso_apply {g : F} (hg : g ≠ 0) (i : ℕ) (x : F) :
    cayleyDigraphCyclotomicCosetIso hg i x = g ^ i * x := by
  rfl

/-- Every element of `cyclotomicSubgroup F e` is non-zero. -/
theorem ne_zero_of_mem_cyclotomicSubgroup {e : ℕ} {a : F}
    (ha : a ∈ cyclotomicSubgroup F e) : a ≠ 0 := by
  intro h0
  exact zero_notMem_cyclotomicSubgroup e (h0 ▸ ha)

/-- `cyclotomicSubgroup F e` is closed under multiplication. -/
theorem mul_mem_cyclotomicSubgroup {e : ℕ} {a b : F}
    (ha : a ∈ cyclotomicSubgroup F e) (hb : b ∈ cyclotomicSubgroup F e) :
    a * b ∈ cyclotomicSubgroup F e := by
  rcases mem_cyclotomicSubgroup_iff.mp ha with ⟨u, hu, rfl⟩
  rcases mem_cyclotomicSubgroup_iff.mp hb with ⟨v, hv, rfl⟩
  exact mem_cyclotomicSubgroup_iff.mpr ⟨u * v, mul_ne_zero hu hv, mul_pow u v e⟩

/-- `cyclotomicSubgroup F e` is closed under multiplicative inversion. -/
theorem inv_mem_cyclotomicSubgroup {e : ℕ} {a : F}
    (ha : a ∈ cyclotomicSubgroup F e) :
    a⁻¹ ∈ cyclotomicSubgroup F e := by
  rcases mem_cyclotomicSubgroup_iff.mp ha with ⟨u, hu, rfl⟩
  exact mem_cyclotomicSubgroup_iff.mpr ⟨u⁻¹, inv_ne_zero hu, inv_pow u e⟩

/-- Multiplication by `a ∈ cyclotomicSubgroup F e` preserves membership in any cyclotomic coset
`cyclotomicCoset g e i`. -/
theorem mul_mem_cyclotomicCoset_iff {g a : F} {e : ℕ}
    (ha : a ∈ cyclotomicSubgroup F e) (i : ℕ) (x : F) :
    a * x ∈ cyclotomicCoset g e i ↔ x ∈ cyclotomicCoset g e i := by
  have ha0 : a ≠ 0 := ne_zero_of_mem_cyclotomicSubgroup ha
  constructor
  · intro hax
    rcases mem_cyclotomicCoset_iff.mp hax with ⟨y, hy, heq⟩
    refine mem_cyclotomicCoset_iff.mpr ⟨a⁻¹ * y,
      mul_mem_cyclotomicSubgroup (inv_mem_cyclotomicSubgroup ha) hy, ?_⟩
    calc
      g ^ i * (a⁻¹ * y) = a⁻¹ * (g ^ i * y) := by ring
      _ = a⁻¹ * (a * x) := by rw [heq]
      _ = x := inv_mul_cancel_left₀ ha0 x
  · intro hx
    rcases mem_cyclotomicCoset_iff.mp hx with ⟨y, hy, rfl⟩
    refine mem_cyclotomicCoset_iff.mpr ⟨a * y, mul_mem_cyclotomicSubgroup ha hy, by ring⟩

/-- Section 4 Remark (1) (`main.tex:402`) and Lemma 12 proof (`main.tex:259`): for
`a ∈ cyclotomicSubgroup F 4`, multiplication by `a` maps `cyclotomicCoset g 4 i` onto itself. -/
theorem image_mul_cyclotomicCoset {g a : F} {e : ℕ}
    (ha : a ∈ cyclotomicSubgroup F e) (i : ℕ) :
    (cyclotomicCoset g e i).image (fun x : F ↦ a * x) = cyclotomicCoset g e i := by
  have ha0 : a ≠ 0 := ne_zero_of_mem_cyclotomicSubgroup ha
  ext x
  simp only [mem_image]
  constructor
  · rintro ⟨y, hy, rfl⟩
    exact (mul_mem_cyclotomicCoset_iff ha i y).mpr hy
  · intro hx
    refine ⟨a⁻¹ * x, ?_, mul_inv_cancel_left₀ ha0 x⟩
    exact (mul_mem_cyclotomicCoset_iff (inv_mem_cyclotomicSubgroup ha) i x).mpr hx

/-- Multiplication by `a ∈ cyclotomicSubgroup F 4` preserves membership in
`cyclotomicConnSet g 2`. -/
theorem mul_mem_cyclotomicConnSet_two_iff {g a : F}
    (ha : a ∈ cyclotomicSubgroup F 4) (x : F) :
    a * x ∈ cyclotomicConnSet g 2 ↔ x ∈ cyclotomicConnSet g 2 := by
  rw [cyclotomicConnSet_two, mem_union, mem_union,
    mul_mem_cyclotomicCoset_iff ha 0 x, mul_mem_cyclotomicCoset_iff ha 1 x]

/-- Section 4 Remark (1) (`main.tex:402`) and Lemma 12 proof (`main.tex:259`): for
`a ∈ cyclotomicSubgroup F 4`, multiplication by `a` maps `cyclotomicConnSet g 2` onto itself. -/
theorem image_mul_cyclotomicConnSet_two {g a : F}
    (ha : a ∈ cyclotomicSubgroup F 4) :
    (cyclotomicConnSet g 2).image (fun x : F ↦ a * x) = cyclotomicConnSet g 2 := by
  rw [cyclotomicConnSet_two, image_union, image_mul_cyclotomicCoset ha 0,
    image_mul_cyclotomicCoset ha 1]

/-- Section 4 Remark (1) (`main.tex:402`): for any `a ∈ cyclotomicSubgroup F 4` and `b : F`, the
affine transformation `σ_{a, b}(x) = a * x + b` is a digraph automorphism of the cyclotomic
tournament `cyclotomicTournament g 2`. -/
def cyclotomicTournamentAffineIso (g : F) {a : F}
    (ha : a ∈ cyclotomicSubgroup F 4) (b : F) :
    (cyclotomicTournament g 2).Iso (cyclotomicTournament g 2) where
  toFun x := a * x + b
  invFun y := a⁻¹ * (y - b)
  left_inv x := by
    have ha0 : a ≠ 0 := ne_zero_of_mem_cyclotomicSubgroup ha
    simp [ha0]
  right_inv y := by
    have ha0 : a ≠ 0 := ne_zero_of_mem_cyclotomicSubgroup ha
    calc
      a * (a⁻¹ * (y - b)) + b = y - b + b := by rw [mul_inv_cancel_left₀ ha0]
      _ = y := sub_add_cancel y b
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, cyclotomicTournament_adj]
    have hsub : (a * x + b) - (a * y + b) = a * (x - y) := by ring
    rw [hsub, mul_mem_cyclotomicConnSet_two_iff ha]

@[simp]
theorem cyclotomicTournamentAffineIso_apply (g : F) {a : F}
    (ha : a ∈ cyclotomicSubgroup F 4) (b x : F) :
    cyclotomicTournamentAffineIso g ha b x = a * x + b := by
  rfl

end CyclotomicIsomorphisms

/-! ### 5. Examples 10 and 14 (`ZMod 13` and `ZMod 29`) and Section 4 Remark (3) (`ZMod 9`) -/

section ConcreteExamples

scoped instance instFactPrime13 : Fact (Nat.Prime 13) := ⟨by decide⟩
scoped instance instFactPrime29 : Fact (Nat.Prime 29) := ⟨by decide⟩

/-- Example 10 (`\label{eg:1}`, `main.tex:224`): `(2 : ZMod 13)` is a primitive element of
`ZMod 13`. -/
theorem isPrimitiveElement_two_zmod13 : IsPrimitiveElement (2 : ZMod 13) := by
  rw [isPrimitiveElement_iff, ZMod.card 13, orderOf_eq_iff (by decide)]
  refine ⟨by decide, by decide, fun m hm1 hm2 ↦ ?_⟩
  decide +revert

/-- Example 10 (`\label{eg:1}`, `main.tex:224`): in `ZMod 13` with primitive element `2`,
$C_0^{(4)} \cup C_1^{(4)} = \{1, 2, 3, 5, 6, 9\}$. -/
theorem cyclotomicConnSet_two_zmod13 :
    cyclotomicConnSet (2 : ZMod 13) 2 = {1, 2, 3, 5, 6, 9} := by
  rw [cyclotomicConnSet_two, cyclotomicCoset_def, cyclotomicCoset_def, cyclotomicSubgroup_def]
  decide

/-- Example 10 (`\label{eg:1}`, `main.tex:224-225`): `cyclotomicConnSet (2 : ZMod 13) 2` forms a
skew partition of `(ZMod 13) \ {0}`. -/
theorem isSkewPartition_cyclotomicConnSet_two_zmod13 :
    IsSkewPartition (cyclotomicConnSet (2 : ZMod 13) 2) := by
  rw [cyclotomicConnSet_two_zmod13, isSkewPartition_iff]
  decide

/-- Example 10 (`\label{eg:1}`, `main.tex:224`): `cyclotomicConnSet (2 : ZMod 13) 2` is a
`(13, 6, 2)`-almost difference set of `ZMod 13`. -/
theorem isAlmostDifferenceSet_cyclotomicConnSet_two_zmod13 :
    IsAlmostDifferenceSet 13 6 2 (cyclotomicConnSet (2 : ZMod 13) 2) := by
  rw [cyclotomicConnSet_two_zmod13, isAlmostDifferenceSet_iff, almostDiffBaseSet_def,
    ZMod.card 13]
  refine ⟨rfl, ⟨6, rfl⟩, by decide, by decide, by decide, ?_⟩
  decide

/-- Example 10 (`\label{eg:1}`, `main.tex:225`): the cyclotomic tournament
`cyclotomicTournament (2 : ZMod 13) 2` is an $NDR_{13}$. -/
theorem isNearlyDoublyRegularTournament_cyclotomicTournament_zmod13 :
    IsNearlyDoublyRegularTournament (cyclotomicTournament (2 : ZMod 13) 2) := by
  rw [cyclotomicTournament_def]
  exact (lem_ND2 (ZMod.card 13) rfl isSkewPartition_cyclotomicConnSet_two_zmod13).mpr
    isAlmostDifferenceSet_cyclotomicConnSet_two_zmod13

/-- Example 14 (`main.tex:269-270`): for the `(13, 6, 2)`-almost difference set
`D = cyclotomicConnSet (2 : ZMod 13) 2`, $S_D = \{2, 5, 6, 7, 8, 11\} = C_1^{(2)}$. -/
theorem almostDiffBaseSet_cyclotomicConnSet_two_zmod13 :
    almostDiffBaseSet 2 (cyclotomicConnSet (2 : ZMod 13) 2) = {2, 5, 6, 7, 8, 11} ∧
      almostDiffBaseSet 2 (cyclotomicConnSet (2 : ZMod 13) 2) =
        cyclotomicCoset (2 : ZMod 13) 2 1 := by
  have h1 : almostDiffBaseSet 2 (cyclotomicConnSet (2 : ZMod 13) 2) = {2, 5, 6, 7, 8, 11} := by
    rw [cyclotomicConnSet_two_zmod13, almostDiffBaseSet_def]
    decide
  refine ⟨h1, h1.trans ?_⟩
  rw [cyclotomicCoset_def, cyclotomicSubgroup_def]
  decide

/-- Example 10 (`\label{eg:1}`, `main.tex:226`): `(2 : ZMod 29)` is a primitive element of
`ZMod 29`. -/
theorem isPrimitiveElement_two_zmod29 : IsPrimitiveElement (2 : ZMod 29) := by
  rw [isPrimitiveElement_iff, ZMod.card 29, orderOf_eq_iff (by decide)]
  refine ⟨by decide, by decide, fun m hm1 hm2 ↦ ?_⟩
  decide +revert

/-- Example 10 (`\label{eg:1}`, `main.tex:226`): in `ZMod 29` with primitive element `2`,
$C_0^{(4)} \cup C_1^{(4)} = \{1, 2, 3, 7, 11, 14, 16, 17, 19, 20, 21, 23, 24, 25\}$. -/
theorem cyclotomicConnSet_two_zmod29 :
    cyclotomicConnSet (2 : ZMod 29) 2 =
      {1, 2, 3, 7, 11, 14, 16, 17, 19, 20, 21, 23, 24, 25} := by
  rw [cyclotomicConnSet_two, cyclotomicCoset_def, cyclotomicCoset_def, cyclotomicSubgroup_def]
  decide

/-- Example 10 (`\label{eg:1}`, `main.tex:226-227`): `cyclotomicConnSet (2 : ZMod 29) 2` forms a
skew partition of `(ZMod 29) \ {0}`. -/
theorem isSkewPartition_cyclotomicConnSet_two_zmod29 :
    IsSkewPartition (cyclotomicConnSet (2 : ZMod 29) 2) := by
  rw [cyclotomicConnSet_two_zmod29, isSkewPartition_iff]
  decide

/-- Example 10 (`\label{eg:1}`, `main.tex:226`): `cyclotomicConnSet (2 : ZMod 29) 2` is a
`(29, 14, 6)`-almost difference set of `ZMod 29`. -/
theorem isAlmostDifferenceSet_cyclotomicConnSet_two_zmod29 :
    IsAlmostDifferenceSet 29 14 6 (cyclotomicConnSet (2 : ZMod 29) 2) := by
  rw [cyclotomicConnSet_two_zmod29, isAlmostDifferenceSet_iff, almostDiffBaseSet_def,
    ZMod.card 29]
  refine ⟨rfl, ⟨14, rfl⟩, by decide, by decide, by decide, ?_⟩
  decide

/-- Example 10 (`\label{eg:1}`, `main.tex:227`): the cyclotomic tournament
`cyclotomicTournament (2 : ZMod 29) 2` is an $NDR_{29}$. -/
theorem isNearlyDoublyRegularTournament_cyclotomicTournament_zmod29 :
    IsNearlyDoublyRegularTournament (cyclotomicTournament (2 : ZMod 29) 2) := by
  rw [cyclotomicTournament_def]
  exact (lem_ND2 (ZMod.card 29) rfl isSkewPartition_cyclotomicConnSet_two_zmod29).mpr
    isAlmostDifferenceSet_cyclotomicConnSet_two_zmod29

/-- Example 14 (`main.tex:271`): for the `(29, 14, 6)`-almost difference set
`D = cyclotomicConnSet (2 : ZMod 29) 2`,
$S_D = \{2, 3, 8, 10, 11, 12, 14, 15, 17, 18, 19, 21, 26, 27\} = C_1^{(2)}$. -/
theorem almostDiffBaseSet_cyclotomicConnSet_two_zmod29 :
    almostDiffBaseSet 6 (cyclotomicConnSet (2 : ZMod 29) 2) =
        {2, 3, 8, 10, 11, 12, 14, 15, 17, 18, 19, 21, 26, 27} ∧
      almostDiffBaseSet 6 (cyclotomicConnSet (2 : ZMod 29) 2) =
        cyclotomicCoset (2 : ZMod 29) 2 1 := by
  have h1 :
      almostDiffBaseSet 6 (cyclotomicConnSet (2 : ZMod 29) 2) =
        {2, 3, 8, 10, 11, 12, 14, 15, 17, 18, 19, 21, 26, 27} := by
    rw [cyclotomicConnSet_two_zmod29, almostDiffBaseSet_def]
    decide
  refine ⟨h1, h1.trans ?_⟩
  rw [cyclotomicCoset_def, cyclotomicSubgroup_def]
  decide

/-- Section 4 Remark (3) (`main.tex:411`): Tabib's connection set `{1, 2, 3, 5}` in `ZMod 9`
forms a skew partition of `(ZMod 9) \ {0}`. -/
theorem isSkewPartition_tabibNine :
    IsSkewPartition ({1, 2, 3, 5} : Finset (ZMod 9)) := by
  rw [isSkewPartition_iff]
  decide

/-- Section 4 Remark (3) (`main.tex:411`): Tabib's connection set `{1, 2, 3, 5}` is a
`(9, 4, 1)`-almost difference set of `ZMod 9`. -/
theorem isAlmostDifferenceSet_tabibNine :
    IsAlmostDifferenceSet 9 4 1 ({1, 2, 3, 5} : Finset (ZMod 9)) := by
  rw [isAlmostDifferenceSet_iff, almostDiffBaseSet_def, ZMod.card 9]
  refine ⟨rfl, ⟨4, rfl⟩, by decide, by decide, by decide, ?_⟩
  decide

/-- Section 4 Remark (3) (`main.tex:411`): Tabib's rotational tournament
`cayleyDigraph (ZMod 9) {1, 2, 3, 5}` is an $NDR_9$. -/
theorem isNearlyDoublyRegularTournament_tabibNine :
    IsNearlyDoublyRegularTournament
      (cayleyDigraph (ZMod 9) ({1, 2, 3, 5} : Finset (ZMod 9))) :=
  (lem_ND2 (ZMod.card 9) rfl isSkewPartition_tabibNine).mpr isAlmostDifferenceSet_tabibNine

/-- Section 4 Remark (3) (`main.tex:411`): Szekeres's subset `{3, 5, 7, 8}` in `ZMod 9` forms a
skew partition of `(ZMod 9) \ {0}`. -/
theorem isSkewPartition_szekeresNine :
    IsSkewPartition ({3, 5, 7, 8} : Finset (ZMod 9)) := by
  rw [isSkewPartition_iff]
  decide

/-- Section 4 Remark (3) (`main.tex:411`): Szekeres's subset `{3, 5, 7, 8}` is a
`(9, 4, 1)`-almost difference set of `ZMod 9`. -/
theorem isAlmostDifferenceSet_szekeresNine :
    IsAlmostDifferenceSet 9 4 1 ({3, 5, 7, 8} : Finset (ZMod 9)) := by
  rw [isAlmostDifferenceSet_iff, almostDiffBaseSet_def, ZMod.card 9]
  refine ⟨rfl, ⟨4, rfl⟩, by decide, by decide, by decide, ?_⟩
  decide

/-- Section 4 Remark (3) (`main.tex:411-412`): the Cayley digraph
`cayleyDigraph (ZMod 9) {3, 5, 7, 8}` is an $NDR_9$. -/
theorem isNearlyDoublyRegularTournament_szekeresNine :
    IsNearlyDoublyRegularTournament
      (cayleyDigraph (ZMod 9) ({3, 5, 7, 8} : Finset (ZMod 9))) :=
  (lem_ND2 (ZMod.card 9) rfl isSkewPartition_szekeresNine).mpr isAlmostDifferenceSet_szekeresNine

/-- Section 4 Remark (3) (`main.tex:411-412`): the group automorphism `x ↦ 4 * x` of `ZMod 9`
maps `{3, 5, 7, 8}` onto `{1, 2, 3, 5}` and defines an explicit isomorphism of Cayley digraphs
`cayleyDigraph (ZMod 9) {3, 5, 7, 8} ≃r cayleyDigraph (ZMod 9) {1, 2, 3, 5}`. -/
def tabibSzekeresNineIso :
    (cayleyDigraph (ZMod 9) ({3, 5, 7, 8} : Finset (ZMod 9))).Iso
      (cayleyDigraph (ZMod 9) ({1, 2, 3, 5} : Finset (ZMod 9))) where
  toFun x := 4 * x
  invFun x := 7 * x
  left_inv := by decide
  right_inv := by decide
  map_rel_iff' := by
    intro x y
    simp only [Equiv.coe_fn_mk, cayleyDigraph_adj]
    revert x y
    decide

@[simp]
theorem tabibSzekeresNineIso_apply (x : ZMod 9) :
    tabibSzekeresNineIso x = 4 * x := by
  rfl

end ConcreteExamples

end Papers.arxiv_2502_12090
