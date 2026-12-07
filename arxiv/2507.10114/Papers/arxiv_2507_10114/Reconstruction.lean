module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Stijn Cambie, Carla Groenland, "Note on
   extremal problems about connected subgraph sums", arXiv:2507.10114,
   https://arxiv.org/abs/2507.10114v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Additive.Sidon
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2507_10114.Defs

import Mathlib.Algebra.Ring.GeomSum
import Mathlib.Combinatorics.Colex
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.NumberTheory.Bertrand

/-!
# Graph Reconstruction from Connected Subgraph Sums

This module formalizes the graph reconstruction results of Cambie and Groenland
(`arXiv:2507.10114v1`), resolving Solomon Lo's conjecture in strong form and establishing cubic
optimality up to constants.

## Main declarations

* `Papers.arxiv_2507_10114.connectedSubgraphSums_powersOfTwo_iso`: if $G$ is connected on $n$
  vertices with weights $c(v_i) = 2^{i-1}$ and $S(G, c) = S(G', c')$ for an $n$-vertex graph $G'$,
  then $G \cong G'$.
* `Papers.arxiv_2507_10114.exists_weight_sum_eq_two_pow_sub_one_reconstructs`: every connected
  $n$-vertex graph admits a weighting with $c(v) \le 2^n - 1$ and $c(G) = 2^n - 1$ that uniquely
  determines $G$ among $n$-vertex graphs from $S(G, c)$.
* `Papers.arxiv_2507_10114.subgraphSumCollections_two_pow_sub_one_ne`: Solomon Lo's conjecture,
  $S(G_1; 2^n - 1) \neq S(G_2; 2^n - 1)$ for non-isomorphic connected $n$-vertex graphs $G_1, G_2$.
* `Papers.arxiv_2507_10114.exists_disconnected_same_connectedSubgraphSums_not_iso`: disconnected
  counterexample showing connectedness cannot be dropped in the power-of-two reconstruction lemma.
* `Papers.arxiv_2507_10114.connected_non_iso_same_connectedSubgraphSums`:
  $S(K_n, c) = S(P_{2^n - 1}, 1)$ showing that the order constraint $|V(G')| = |V(G)|$ is
  necessary in the power-of-two lemma.
* `Papers.arxiv_2507_10114.exists_finset_Icc_card_eq_isAddSidon`: Erdős–Turán Sidon subset of
  $\{1, \dots, 4n^2\}$ of cardinality $n$.
* `Papers.arxiv_2507_10114.finite_of_connected_of_bddAbove_connectedSubgraphSums`: bounded
  connected subgraph sums on a connected graph force finiteness of the vertex set.
* `Papers.arxiv_2507_10114.exists_weight_le_twelve_mul_sq_reconstructs`: every $n$-vertex graph
  admits a weighting $c : V \to \{1, \dots, 12n^2\}$ (hence $c(G) \le 12n^3$) reconstructing $G$
  among all $n$-vertex graphs, and among all connected graphs when $G$ is connected.
* `Papers.arxiv_2507_10114.subgraphSumCollections_top_subset_deleteEdge`,
  `Papers.arxiv_2507_10114.exists_not_iso_same_connectedSubgraphSums_of_sum_lt`: cubic optimality
  $S(K_n; N) \subseteq S(K_n^-; N)$ whenever $100 N < n^3$.

## Source correspondence

Compiled Sections 1, 2, and 4 of `arXiv:2507.10114v1`:
* Section 1, Conjecture 1.1: `Papers.arxiv_2507_10114.subgraphSumCollections_two_pow_sub_one_ne`
* Section 1, Theorem 1.2:
  `Papers.arxiv_2507_10114.exists_weight_sum_eq_two_pow_sub_one_reconstructs`
* Section 1, Theorem 1.3:
  `Papers.arxiv_2507_10114.exists_weight_le_twelve_mul_sq_reconstructs`
* Section 2, Lemma 2.1:
  `Papers.arxiv_2507_10114.connectedSubgraphSums_powersOfTwo_iso`
* Section 2, Figure 1:
  `Papers.arxiv_2507_10114.exists_disconnected_same_connectedSubgraphSums_not_iso`
* Section 2, $S(K_n, c) = S(P_{2^n - 1}, 1)$ example:
  `Papers.arxiv_2507_10114.connectedSubgraphSums_top_powersOfTwo`,
  `Papers.arxiv_2507_10114.connectedSubgraphSums_pathGraph_ones`,
  `Papers.arxiv_2507_10114.connected_non_iso_same_connectedSubgraphSums`
* Section 2, Claim 2.2: `Papers.arxiv_2507_10114.exists_finset_Icc_card_eq_isAddSidon`
* Section 4, cubic optimality:
  `Papers.arxiv_2507_10114.subgraphSumCollections_top_subset_deleteEdge`,
  `Papers.arxiv_2507_10114.exists_not_iso_same_connectedSubgraphSums_of_sum_lt`,
  `Papers.arxiv_2507_10114.nonempty_subgraphSumCollections_top_eleven`

## Formalization notes

None in Sections 1, 2, and 4.
-/

public section

namespace Papers.arxiv_2507_10114

open SimpleGraph

universe u v

section HelperLemmas

private lemma geom_sum_two_pow (n : ℕ) : ∑ i ∈ Finset.range n, 2 ^ i = 2 ^ n - 1 := by
  have h := geom_sum_mul_add (1 : ℕ) n
  simp only [one_add_one_eq_two, mul_one] at h
  omega

private lemma adj_of_connected_induce_pair {V : Type*} {G : SimpleGraph V} {u v : V}
    (hne : u ≠ v) (h : (G.induce ({u, v} : Set V)).Connected) : G.Adj u v := by
  have hreach : (G.induce ({u, v} : Set V)).Reachable ⟨u, by simp⟩ ⟨v, by simp⟩ :=
    h.preconnected ⟨u, by simp⟩ ⟨v, by simp⟩
  obtain ⟨w⟩ := hreach
  obtain ⟨⟨x, hx⟩, hadj, _⟩ := w.exists_eq_cons_of_ne (by simp [hne])
  rcases hx with rfl | rfl
  · exact absurd rfl (G.ne_of_adj hadj)
  · exact hadj

private lemma connected_induce_starGraph_of_center_mem {V : Type*} {r : V} {U : Finset V}
    (hr : r ∈ U) : ((starGraph r).induce (U : Set V)).Connected := by
  refine Connected.of_isUniversal (v := ⟨r, hr⟩) fun ⟨v, _⟩ hne ↦ ?_
  have hne' : r ≠ v := fun h ↦ hne (Subtype.ext h)
  simpa [induce_adj] using starGraph_center_adj hne'

private lemma connected_induce_singleton {V : Type*} (G : SimpleGraph V) (v : V) :
    (G.induce (({v} : Finset V) : Set V)).Connected := by
  have : Nonempty (({v} : Finset V) : Set V) := ⟨⟨v, Finset.mem_singleton_self v⟩⟩
  have : Subsingleton (({v} : Finset V) : Set V) :=
    ⟨fun a b ↦ Subtype.ext ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)⟩
  exact ⟨Preconnected.of_subsingleton⟩

end HelperLemmas

section PowersOfTwoReconstruction

/-- Power-of-two reconstruction: if `G` is a connected graph on `n` vertices enumerated by
`e : Fin n ≃ V` with weights `c (e i) = 2 ^ i`, and `G'` is another `n`-vertex graph with
positive integer weighting `c'` satisfying `S(G, c) = S(G', c')`, then `G ≃g G'`. -/
theorem connectedSubgraphSums_powersOfTwo_iso
    {V : Type*} {V' : Type*} [Fintype V] [Fintype V']
    {G : SimpleGraph V} {G' : SimpleGraph V'}
    (hG : G.Connected) (e : Fin (Fintype.card V) ≃ V)
    (hcard : Fintype.card V' = Fintype.card V) (c' : V' → ℕ+)
    (hS : connectedSubgraphSums G (fun v ↦ ⟨2 ^ (e.symm v).val, Nat.pow_pos (by decide)⟩) =
      connectedSubgraphSums G' c') :
    Nonempty (G ≃g G') := by
  classical
  let n := Fintype.card V
  let c : V → ℕ+ := fun v ↦ ⟨2 ^ (e.symm v).val, Nat.pow_pos (by decide)⟩
  let f₀ : Fin n ≃ V' := (Fintype.equivFinOfCardEq hcard).symm
  let σ := Tuple.sort (fun i : Fin n ↦ (c' (f₀ i) : ℕ))
  let w : Fin n ≃ V' := σ.trans f₀
  have hwMono : Monotone (fun i : Fin n ↦ (c' (w i) : ℕ)) := by
    simpa [w, σ, Function.comp_def] using Tuple.monotone_sort (fun i : Fin n ↦ (c' (f₀ i) : ℕ))
  have hw_le : ∀ k : Fin n, (c' (w k) : ℕ) ≤ 2 ^ k.val := by
    rintro ⟨k, hk⟩
    induction k using Nat.strongRecOn with
    | ind k ih =>
      have hmem : (2 ^ k : ℕ) ∈ connectedSubgraphSums G' c' := by
        rw [← hS]
        simpa [c] using weight_mem_connectedSubgraphSums G c (e ⟨k, hk⟩)
      rw [mem_connectedSubgraphSums_iff] at hmem
      rcases hmem with ⟨U, -, hUsum⟩
      have hex : ∃ u ∈ U, k ≤ (w.symm u).val := by
        by_contra hlt
        push Not at hlt
        let I : Finset ℕ := (U.map w.symm.toEmbedding).map ⟨Fin.val, Fin.val_injective⟩
        have hIsub : I ⊆ Finset.range k := by
          intro j hj
          rw [Finset.mem_map] at hj
          rcases hj with ⟨a, ha, rfl⟩
          rw [Finset.mem_map] at ha
          rcases ha with ⟨u, hu, rfl⟩
          exact Finset.mem_range.mpr (hlt u hu)
        have hsum_le : ∑ u ∈ U, (c' u : ℕ) ≤ ∑ j ∈ I, 2 ^ j := by
          rw [Finset.sum_map, Finset.sum_map]
          refine Finset.sum_le_sum fun u hu ↦ ?_
          have hu_lt : (w.symm u).val < k := hlt u hu
          simpa using ih (w.symm u).val hu_lt (w.symm u).isLt
        have hsum_lt : ∑ j ∈ I, 2 ^ j ≤ 2 ^ k - 1 := by
          calc
            ∑ j ∈ I, 2 ^ j ≤ ∑ j ∈ Finset.range k, 2 ^ j :=
              Finset.sum_le_sum_of_subset hIsub
            _ = 2 ^ k - 1 := geom_sum_two_pow k
        have hpow_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
        omega
      rcases hex with ⟨u, hu, hle⟩
      have hmono_u : (c' (w ⟨k, hk⟩) : ℕ) ≤ (c' u : ℕ) := by
        simpa using hwMono (show (⟨k, hk⟩ : Fin n) ≤ w.symm u from hle)
      have hu_sum : (c' u : ℕ) ≤ ∑ x ∈ U, (c' x : ℕ) :=
        Finset.single_le_sum (f := fun x ↦ (c' x : ℕ)) (fun _ _ ↦ Nat.zero_le _) hu
      exact hmono_u.trans (hu_sum.trans hUsum.le)
  have hsum_c : ∑ v : V, (c v : ℕ) = 2 ^ n - 1 := by
    rw [show (∑ v : V, (c v : ℕ)) = ∑ i : Fin n, 2 ^ i.val from by
      simpa [c] using e.symm.sum_comp (fun i : Fin n ↦ 2 ^ i.val), Fin.sum_univ_eq_sum_range,
      geom_sum_two_pow]
  have hsum_ge : ∑ i : Fin n, 2 ^ i.val ≤ ∑ i : Fin n, (c' (w i) : ℕ) := by
    have hmem : (2 ^ n - 1) ∈ connectedSubgraphSums G' c' := by
      rw [← hS, ← hsum_c]
      exact sum_mem_connectedSubgraphSums hG c
    have hle := le_sum_of_mem_connectedSubgraphSums hmem
    have hw_sum : ∑ v' : V', (c' v' : ℕ) = ∑ i : Fin n, (c' (w i) : ℕ) :=
      (w.sum_comp (fun v' ↦ (c' v' : ℕ))).symm
    have hpow_sum : ∑ i : Fin n, 2 ^ i.val = 2 ^ n - 1 := by
      rw [Fin.sum_univ_eq_sum_range, geom_sum_two_pow]
    omega
  have hw_eq : ∀ i : Fin n, (c' (w i) : ℕ) = 2 ^ i.val := fun i ↦
    (Finset.sum_eq_sum_iff_of_le (fun j _ ↦ hw_le j)).mp
      (le_antisymm (Finset.sum_le_sum fun j _ ↦ hw_le j) hsum_ge) i (Finset.mem_univ i)
  let φ : V ≃ V' := e.symm.trans w
  have hφ_c : ∀ v : V, (c' (φ v) : ℕ) = (c v : ℕ) := fun v ↦ by
    simpa [φ, c] using hw_eq (e.symm v)
  refine ⟨⟨φ, ?_⟩⟩
  intro u v
  constructor
  · intro huv
    have hne : u ≠ v := fun h ↦ G'.ne_of_adj huv (congrArg φ h)
    have hmem : (c u : ℕ) + (c v : ℕ) ∈ connectedSubgraphSums G c := by
      rw [hS, ← hφ_c u, ← hφ_c v]
      exact add_mem_connectedSubgraphSums_of_adj huv
    rw [mem_connectedSubgraphSums_iff] at hmem
    rcases hmem with ⟨U, hU, hUsum⟩
    let g : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    have hpow : ∑ j ∈ (U.map e.symm.toEmbedding).map g, 2 ^ j =
        ∑ j ∈ (({u, v} : Finset V).map e.symm.toEmbedding).map g, 2 ^ j := by
      rw [Finset.sum_map, Finset.sum_map, Finset.sum_map, Finset.sum_map]
      simpa [c, g, Finset.sum_pair hne] using hUsum
    have hUeq : U = {u, v} := Finset.map_injective e.symm.toEmbedding
      (Finset.map_injective g (Finset.geomSum_injective (by decide) hpow))
    rw [hUeq, Finset.coe_insert, Finset.coe_singleton] at hU
    exact adj_of_connected_induce_pair hne hU
  · intro huv
    have hne : u ≠ v := G.ne_of_adj huv
    have hmem : (c u : ℕ) + (c v : ℕ) ∈ connectedSubgraphSums G' c' := by
      rw [← hS]
      exact add_mem_connectedSubgraphSums_of_adj huv
    rw [mem_connectedSubgraphSums_iff] at hmem
    rcases hmem with ⟨U, hU, hUsum⟩
    let g : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
    have hpow : ∑ j ∈ ((U.map φ.symm.toEmbedding).map e.symm.toEmbedding).map g, 2 ^ j =
        ∑ j ∈ (({u, v} : Finset V).map e.symm.toEmbedding).map g, 2 ^ j := by
      rw [Finset.sum_map, Finset.sum_map, Finset.sum_map, Finset.sum_map, Finset.sum_map]
      simp only [g, Function.Embedding.coeFn_mk]
      have hL : ∑ x ∈ U, 2 ^ (e.symm (φ.symm x)).val = ∑ x ∈ U, (c' x : ℕ) := by
        refine Finset.sum_congr rfl fun x _ ↦ ?_
        have hx := hw_eq (e.symm (φ.symm x))
        have hxeq : w (e.symm (φ.symm x)) = x := by simp [φ]
        rw [hxeq] at hx
        exact hx.symm
      rw [hL, hUsum, Finset.sum_pair hne]
      rfl
    have heq := Finset.map_injective e.symm.toEmbedding
      (Finset.map_injective g (Finset.geomSum_injective (by decide) hpow))
    have hUeq : U = {φ u, φ v} := by
      have hU' := congrArg (Finset.map φ.toEmbedding) heq
      simpa [Finset.map_map, Finset.map_insert, Finset.map_singleton] using hU'
    rw [hUeq, Finset.coe_insert, Finset.coe_singleton] at hU
    exact adj_of_connected_induce_pair (fun h ↦ hne (φ.injective h)) hU

/-- Every connected `n`-vertex graph admits a weighting `c : V → {1, ..., 2 ^ n - 1}` with total
sum `2 ^ n - 1` that determines `G` up to isomorphism among all `n`-vertex graphs from
`connectedSubgraphSums G c`. -/
theorem exists_weight_sum_eq_two_pow_sub_one_reconstructs
    {V : Type u} [Fintype V] {G : SimpleGraph V} (hG : G.Connected) :
    ∃ c : V → ℕ+,
      (∀ v : V, (c v : ℕ) ≤ 2 ^ Fintype.card V - 1) ∧
      ∑ v : V, (c v : ℕ) = 2 ^ Fintype.card V - 1 ∧
      ∀ {V' : Type v} [Fintype V'] {G' : SimpleGraph V'} (c' : V' → ℕ+),
        Fintype.card V' = Fintype.card V →
        connectedSubgraphSums G c = connectedSubgraphSums G' c' →
        Nonempty (G ≃g G') := by
  classical
  let e : Fin (Fintype.card V) ≃ V := (Fintype.equivFin V).symm
  let c : V → ℕ+ := fun v ↦ ⟨2 ^ (e.symm v).val, Nat.pow_pos (by decide)⟩
  refine ⟨c, ?_, ?_, ?_⟩
  · intro v
    have h1 : 2 ^ (e.symm v).val < 2 ^ Fintype.card V :=
      (Nat.pow_lt_pow_iff_right (by decide : 1 < 2)).mpr (e.symm v).isLt
    dsimp [c]
    omega
  · rw [show (∑ v : V, (c v : ℕ)) = ∑ i : Fin (Fintype.card V), 2 ^ i.val from by
      simpa [c] using e.symm.sum_comp (fun i : Fin (Fintype.card V) ↦ 2 ^ i.val),
      Fin.sum_univ_eq_sum_range, geom_sum_two_pow]
  · intro V' _ G' c' hcard hS
    exact connectedSubgraphSums_powersOfTwo_iso hG e hcard c' hS

/-- Solomon Lo's conjecture (generalized to arbitrary `n`-vertex `G₂`): if `G₁` is connected and
not isomorphic to `G₂` on `n` vertices, then `G₁` and `G₂` have distinct realizable families
`subgraphSumCollections _ (2 ^ n - 1)`. -/
theorem subgraphSumCollections_two_pow_sub_one_ne
    {V₁ : Type*} {V₂ : Type*} [Fintype V₁] [Fintype V₂]
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂}
    (h₁ : G₁.Connected)
    (hcard : Fintype.card V₁ = Fintype.card V₂) (hne : IsEmpty (G₁ ≃g G₂)) :
    subgraphSumCollections G₁ (2 ^ Fintype.card V₁ - 1) ≠
      subgraphSumCollections G₂ (2 ^ Fintype.card V₁ - 1) := by
  obtain ⟨c₁, -, hsum, hrec⟩ := exists_weight_sum_eq_two_pow_sub_one_reconstructs h₁
  intro heq
  have hmem₁ : connectedSubgraphSums G₁ c₁ ∈
      subgraphSumCollections G₁ (2 ^ Fintype.card V₁ - 1) :=
    mem_subgraphSumCollections_iff.mpr ⟨c₁, hsum, rfl⟩
  rw [heq, mem_subgraphSumCollections_iff] at hmem₁
  rcases hmem₁ with ⟨c₂, -, hSeq⟩
  exact hne.false (hrec c₂ hcard.symm hSeq.symm).some

end PowersOfTwoReconstruction

section Counterexamples

/-- Disconnected counterexample to power-of-two reconstruction: the disconnected graph
`K₃ ⊕ K₁` with weights `(1, 2, 4; 8)` and the star `S₄` with center weight `2` and leaf weights
`(1, 2, 3)` have the same vertex count `4` and the same connected subgraph sum set `{1, ..., 8}`,
yet are not isomorphic. -/
theorem exists_disconnected_same_connectedSubgraphSums_not_iso :
    ∃ (e : Fin 4 ≃ Fin 3 ⊕ Unit) (c₂ : Fin 4 → ℕ+),
      let c₁ : Fin 3 ⊕ Unit → ℕ+ :=
        fun v ↦ ⟨2 ^ (e.symm v).val, Nat.pow_pos (by decide)⟩
      connectedSubgraphSums ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph Unit)) c₁ =
        Set.Icc 1 8 ∧
      connectedSubgraphSums (starGraph (0 : Fin 4)) c₂ = Set.Icc 1 8 ∧
      Fintype.card (Fin 3 ⊕ Unit) = Fintype.card (Fin 4) ∧
      IsEmpty (((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph Unit)) ≃g starGraph (0 : Fin 4)) := by
  let e : Fin 4 ≃ Fin 3 ⊕ Unit :=
    { toFun := Fin.cases (Sum.inl 0) (Fin.cases (Sum.inl 1) (Fin.cases (Sum.inl 2)
        (fun _ ↦ Sum.inr ())))
      invFun := Sum.elim (Fin.castLE (by decide)) (fun _ ↦ 3)
      left_inv := fun i ↦ by fin_cases i <;> rfl
      right_inv := by
        rintro (i | ⟨⟩)
        · fin_cases i <;> rfl
        · rfl }
  let c₂ : Fin 4 → ℕ+ := ![2, 1, 2, 3]
  refine ⟨e, c₂, ?_, ?_, ?_, ?_⟩
  · let cL : Fin 3 → ℕ+ := fun i ↦ ⟨2 ^ i.val, Nat.pow_pos (by decide)⟩
    let cR : Unit → ℕ+ := fun _ ↦ ⟨8, by decide⟩
    have hc_elim :
        (fun v : Fin 3 ⊕ Unit ↦ (⟨2 ^ (e.symm v).val, Nat.pow_pos (by decide)⟩ : ℕ+)) =
          Sum.elim cL cR := by
      ext x
      cases x with
      | inl i => rfl
      | inr u => cases u; rfl
    change connectedSubgraphSums ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph Unit)) _ = _
    rw [hc_elim, connectedSubgraphSums_sum]
    ext s
    simp only [Set.mem_union, connectedSubgraphSums_top, Set.mem_ofPred_eq, Set.mem_Icc]
    constructor
    · rintro (⟨U, hU, rfl⟩ | ⟨U, hU, rfl⟩)
      · obtain ⟨v, hv⟩ := hU
        have hpos : 1 ≤ ∑ i ∈ U, (cL i : ℕ) :=
          le_trans (cL v).pos (Finset.single_le_sum (f := fun i ↦ (cL i : ℕ))
            (fun _ _ ↦ Nat.zero_le _) hv)
        have hle : ∑ i ∈ U, (cL i : ℕ) ≤ ∑ i : Fin 3, (cL i : ℕ) :=
          Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
        have h7 : ∑ i : Fin 3, (cL i : ℕ) = 7 := by decide
        omega
      · have hUeq : U = Finset.univ := Finset.eq_univ_of_forall fun () ↦ hU.choose_spec
        subst hUeq
        simp [cR]
    · rintro ⟨hs1, hs8⟩
      rcases eq_or_lt_of_le hs8 with rfl | hlt
      · exact Or.inr ⟨Finset.univ, ⟨(), Finset.mem_univ ()⟩, by simp [cR]⟩
      · let I := s.bitIndices.toFinset
        let U : Finset (Fin 3) := Finset.univ.filter fun i : Fin 3 ↦ i.val ∈ I
        have hIU : ∑ i ∈ U, (cL i : ℕ) = s := by
          have hsub : I ⊆ Finset.range 3 := by
            intro j hj
            rw [Finset.mem_range]
            have hpow : 2 ^ j ≤ ∑ k ∈ I, 2 ^ k :=
              Finset.single_le_sum (f := fun k ↦ 2 ^ k) (fun _ _ ↦ Nat.zero_le _) hj
            rw [Finset.sum_toFinset_bitIndices_two_pow] at hpow
            by_contra hge
            have hpow_ge : 2 ^ 3 ≤ 2 ^ j := Nat.pow_le_pow_right (by decide) (by omega)
            omega
          have hmap : U.map ⟨Fin.val, Fin.val_injective⟩ = I := by
            ext j
            simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
              Function.Embedding.coeFn_mk, U]
            exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi,
              fun hj ↦ ⟨⟨j, Finset.mem_range.mp (hsub hj)⟩, hj, rfl⟩⟩
          have hs_bit : ∑ k ∈ I, 2 ^ k = s := Finset.sum_toFinset_bitIndices_two_pow s
          rw [← hs_bit, ← hmap, Finset.sum_map]
          rfl
        have hUne : U.Nonempty := by
          by_contra hemp
          rw [Finset.not_nonempty_iff_eq_empty] at hemp
          simp [hemp] at hIU
          omega
        exact Or.inl ⟨U, hUne, hIU⟩
  · ext s
    simp only [mem_connectedSubgraphSums_iff, Set.mem_Icc]
    constructor
    · rintro ⟨U, hU, rfl⟩
      obtain ⟨⟨v, hv⟩⟩ := hU.nonempty
      have hpos : 1 ≤ ∑ i ∈ U, (c₂ i : ℕ) :=
        le_trans (c₂ v).pos (Finset.single_le_sum (f := fun i ↦ (c₂ i : ℕ))
          (fun _ _ ↦ Nat.zero_le _) hv)
      have hle : ∑ i ∈ U, (c₂ i : ℕ) ≤ ∑ i : Fin 4, (c₂ i : ℕ) :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
      have h8 : ∑ i : Fin 4, (c₂ i : ℕ) = 8 := by decide
      omega
    · rintro ⟨hs1, hs8⟩
      interval_cases s
      · exact ⟨{1}, connected_induce_singleton (starGraph 0) 1, by decide⟩
      · exact ⟨{0}, connected_induce_starGraph_of_center_mem (by simp), by decide⟩
      · exact ⟨{3}, connected_induce_singleton (starGraph 0) 3, by decide⟩
      · exact ⟨{0, 2}, connected_induce_starGraph_of_center_mem (by simp), by decide⟩
      · exact ⟨{0, 3}, connected_induce_starGraph_of_center_mem (by simp), by decide⟩
      · exact ⟨{0, 1, 3}, connected_induce_starGraph_of_center_mem (by simp), by decide⟩
      · exact ⟨{0, 2, 3}, connected_induce_starGraph_of_center_mem (by simp), by decide⟩
      · exact ⟨Finset.univ, connected_induce_starGraph_of_center_mem (by simp), by decide⟩
  · decide
  · refine ⟨fun iso ↦ ?_⟩
    have hconn : ((⊤ : SimpleGraph (Fin 3)) ⊕g (⊤ : SimpleGraph Unit)).Connected :=
      (Iso.connected_iff iso).mpr (connected_starGraph 0)
    exact not_reachable_sum_inl_inr (0 : Fin 3) () (hconn.preconnected (Sum.inl 0) (Sum.inr ()))

/-- The complete graph `⊤ : SimpleGraph (Fin n)` with weights `2 ^ i` realizes every sum in
`Set.Icc 1 (2 ^ n - 1)`. -/
theorem connectedSubgraphSums_top_powersOfTwo (n : ℕ) :
    connectedSubgraphSums (⊤ : SimpleGraph (Fin n))
      (fun i : Fin n ↦ ⟨2 ^ i.val, Nat.pow_pos (by decide)⟩) = Set.Icc 1 (2 ^ n - 1) := by
  let c : Fin n → ℕ+ := fun i ↦ ⟨2 ^ i.val, Nat.pow_pos (by decide)⟩
  change connectedSubgraphSums (⊤ : SimpleGraph (Fin n)) c = Set.Icc 1 (2 ^ n - 1)
  rw [connectedSubgraphSums_top]
  ext s
  simp only [Set.mem_ofPred_eq, Set.mem_Icc]
  constructor
  · rintro ⟨U, ⟨v, hv⟩, rfl⟩
    refine ⟨le_trans (c v).pos (Finset.single_le_sum (f := fun i ↦ (c i : ℕ))
      (fun _ _ ↦ Nat.zero_le _) hv), ?_⟩
    calc
      ∑ i ∈ U, (c i : ℕ) ≤ ∑ i : Fin n, 2 ^ i.val :=
        Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)
      _ = 2 ^ n - 1 := by rw [Fin.sum_univ_eq_sum_range, geom_sum_two_pow]
  · rintro ⟨hs1, hsn⟩
    have hlt : s < 2 ^ n := by
      rcases Nat.eq_zero_or_pos n with rfl | hn
      · simp at hs1 hsn; omega
      · have hpos : 0 < 2 ^ n := Nat.pow_pos (by decide)
        omega
    let I := s.bitIndices.toFinset
    let U : Finset (Fin n) := Finset.univ.filter fun i : Fin n ↦ i.val ∈ I
    have hsub : I ⊆ Finset.range n := by
      intro j hj
      rw [Finset.mem_range]
      have hpow : 2 ^ j ≤ ∑ k ∈ I, 2 ^ k :=
        Finset.single_le_sum (f := fun k ↦ 2 ^ k) (fun _ _ ↦ Nat.zero_le _) hj
      rw [Finset.sum_toFinset_bitIndices_two_pow] at hpow
      by_contra hge
      have hpow_ge : 2 ^ n ≤ 2 ^ j :=
        (Nat.pow_le_pow_iff_right (by decide : 1 < 2)).mpr (by omega)
      omega
    have hmap : U.map ⟨Fin.val, Fin.val_injective⟩ = I := by
      ext j
      simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
        Function.Embedding.coeFn_mk, U]
      exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi,
        fun hj ↦ ⟨⟨j, Finset.mem_range.mp (hsub hj)⟩, hj, rfl⟩⟩
    have hsumU : ∑ i ∈ U, (c i : ℕ) = s := by
      have hs_bit : ∑ k ∈ I, 2 ^ k = s := Finset.sum_toFinset_bitIndices_two_pow s
      rw [← hs_bit, ← hmap, Finset.sum_map]
      rfl
    have hUne : U.Nonempty := by
      by_contra hemp
      rw [Finset.not_nonempty_iff_eq_empty] at hemp
      simp [hemp] at hsumU
      omega
    exact ⟨U, hUne, hsumU⟩

/-- The path graph `pathGraph m` with all-`1` weights realizes `Set.Icc 1 m`. -/
theorem connectedSubgraphSums_pathGraph_ones (m : ℕ) :
    connectedSubgraphSums (pathGraph m) (fun _ : Fin m ↦ 1) = Set.Icc 1 m := by
  ext s
  simp only [mem_connectedSubgraphSums_iff, Set.mem_Icc]
  constructor
  · rintro ⟨U, hU, rfl⟩
    obtain ⟨⟨v, hv⟩⟩ := hU.nonempty
    have hv1 : 1 ≤ U.card := Finset.one_le_card.mpr ⟨v, hv⟩
    have hm : U.card ≤ m := by simpa using U.card_le_univ
    simpa using And.intro hv1 hm
  · rintro ⟨hs1, hsm⟩
    let U : Finset (Fin m) := Finset.univ.filter fun i : Fin m ↦ i.val < s
    have hUcard : U.card = s := by
      have hmap : U.map ⟨Fin.val, Fin.val_injective⟩ = Finset.range s := by
        ext j
        simp only [Finset.mem_map, Finset.mem_filter, Finset.mem_univ, true_and,
          Function.Embedding.coeFn_mk, Finset.mem_range, U]
        exact ⟨by rintro ⟨i, hi, rfl⟩; exact hi,
          fun hj ↦ ⟨⟨j, hj.trans_le hsm⟩, hj, rfl⟩⟩
      rw [← Finset.card_map (f := ⟨Fin.val, Fin.val_injective⟩), hmap, Finset.card_range]
    refine ⟨U, ?_, by simpa using hUcard⟩
    have hm0 : 0 < m := by omega
    have hs0 : 0 < s := by omega
    have h0 : ⟨0, hm0⟩ ∈ U := by simpa [U] using hs0
    have hreach : ∀ k (hk : k < m) (hks : k < s),
        ((pathGraph m).induce (U : Set (Fin m))).Reachable
          ⟨⟨0, hm0⟩, h0⟩ ⟨⟨k, hk⟩, by simpa [U] using hks⟩ := by
      intro k
      induction k with
      | zero => intro _ _; exact Reachable.refl _
      | succ k ih =>
        intro hk1 hks
        refine (ih (by omega) (by omega)).trans (Adj.reachable ?_)
        simp [pathGraph_adj]
    have : Nonempty (U : Set (Fin m)) := ⟨⟨⟨0, hm0⟩, h0⟩⟩
    refine ⟨fun ⟨a, ha⟩ ⟨b, hb⟩ ↦ ?_⟩
    have ha' : a.val < s := (Finset.mem_filter.mp ha).2
    have hb' : b.val < s := (Finset.mem_filter.mp hb).2
    exact (hreach a.val a.isLt ha').symm.trans (hreach b.val b.isLt hb')

/-- For `n ≥ 2`, `K_n` with weights `2 ^ i` and `P_{2 ^ n - 1}` with constant weight `1` are
connected, non-isomorphic graphs with identical connected subgraph sum sets, showing that the
same-order condition cannot be dropped from power-of-two reconstruction. -/
theorem connected_non_iso_same_connectedSubgraphSums {n : ℕ} (hn : 2 ≤ n) :
    ∃ (c₁ : Fin n → ℕ+) (c₂ : Fin (2 ^ n - 1) → ℕ+),
      (⊤ : SimpleGraph (Fin n)).Connected ∧
      (pathGraph (2 ^ n - 1)).Connected ∧
      connectedSubgraphSums (⊤ : SimpleGraph (Fin n)) c₁ =
        connectedSubgraphSums (pathGraph (2 ^ n - 1)) c₂ ∧
      IsEmpty ((⊤ : SimpleGraph (Fin n)) ≃g pathGraph (2 ^ n - 1)) := by
  have hpow_gt : n < 2 ^ n - 1 := by
    have h2n : n + 1 < 2 ^ n := by
      induction n, hn using Nat.le_induction with
      | base => decide
      | succ k hk ih =>
        calc
          k + 1 + 1 < 2 ^ k + 2 ^ k := by omega
          _ = 2 ^ (k + 1) := by ring
    omega
  let c₁ : Fin n → ℕ+ := fun i ↦ ⟨2 ^ i.val, Nat.pow_pos (by decide)⟩
  let c₂ : Fin (2 ^ n - 1) → ℕ+ := fun _ ↦ 1
  have : Nonempty (Fin n) := ⟨⟨0, by omega⟩⟩
  refine ⟨c₁, c₂, connected_top, ?_, ?_, ?_⟩
  · rw [connected_pathGraph]
    omega
  · rw [connectedSubgraphSums_top_powersOfTwo, connectedSubgraphSums_pathGraph_ones]
  · refine ⟨fun e ↦ ?_⟩
    have hcard := Fintype.card_congr e.toEquiv
    simp only [Fintype.card_fin] at hcard
    omega

end Counterexamples

section ErdősTuranSidonTheorem

/-- Erdős–Turán Sidon construction: for every `n : ℕ`, there exists an additive Sidon subset
`S ⊆ {1, ..., 4 * n ^ 2}` of cardinality `n`. -/
theorem exists_finset_Icc_card_eq_isAddSidon (n : ℕ) :
    ∃ S : Finset ℕ, S ⊆ Finset.Icc 1 (4 * n ^ 2) ∧ S.card = n ∧ Set.IsAddSidon (S : Set ℕ) := by
  rcases Nat.lt_trichotomy n 1 with hn0 | rfl | hn2
  · have : n = 0 := by omega
    subst this
    exact ⟨∅, Finset.empty_subset _, rfl, by simp⟩
  · exact ⟨{1}, by decide, by decide, by simp⟩
  · obtain ⟨p, hp, hnlt, hp2n⟩ := Nat.exists_prime_lt_and_le_two_mul n (by omega)
    have hp2 : p ≠ 2 := by omega
    have hp_lt : p < 2 * n := by
      refine lt_of_le_of_ne hp2n ?_
      intro heq
      have hdvd : 2 ∣ p := ⟨n, heq⟩
      rcases (Nat.dvd_prime hp).mp hdvd with h21 | h2p
      · norm_num at h21
      · exact hp2 h2p.symm
    have hFact : Fact p.Prime := ⟨hp⟩
    let f : ℕ → ℕ := fun i ↦ 2 * p * i + i ^ 2 % p
    let S : Finset ℕ := (Finset.Icc 1 n).image f
    refine ⟨S, ?_, ?_, ?_⟩
    · intro x hx
      rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
      rw [Finset.mem_Icc] at hi ⊢
      have hmod : i ^ 2 % p < p := Nat.mod_lt _ hp.pos
      have h1 : 1 ≤ 2 * p * i := by nlinarith [hi.1, hp.two_le]
      have h2 : f i ≤ 4 * n ^ 2 := by
        dsimp [f]
        nlinarith [hi.2, hp_lt, hmod]
      exact ⟨by dsimp [f]; omega, by omega⟩
    · rw [Finset.card_image_of_injOn, Nat.card_Icc]
      · omega
      · intro i hi j hj hij
        rw [Finset.coe_Icc, Set.mem_Icc] at hi hj
        dsimp [f] at hij
        have him : i ^ 2 % p < p := Nat.mod_lt _ hp.pos
        have hjm : j ^ 2 % p < p := Nat.mod_lt _ hp.pos
        rcases lt_trichotomy i j with hlt | rfl | hgt
        · have hle : 2 * p * i + 2 * p ≤ 2 * p * j := by
            have h1 : i + 1 ≤ j := hlt
            nlinarith
          omega
        · rfl
        · have hle : 2 * p * j + 2 * p ≤ 2 * p * i := by
            have h1 : j + 1 ≤ i := hgt
            nlinarith
          omega
    · have hsub : S ⊆ Finset.erdosParabolaSidon p := by
        intro x hx
        rcases Finset.mem_image.mp hx with ⟨i, hi, rfl⟩
        rw [Finset.mem_Icc] at hi
        rw [Finset.mem_erdosParabolaSidon_iff]
        exact ⟨i, by omega, rfl⟩
      exact (Finset.isAddSidon_erdosParabolaSidon hp2).mono (Finset.coe_subset.mpr hsub)

/-- If `G'` is connected and `connectedSubgraphSums G' c'` is bounded above, then `V'` must be
finite. -/
theorem finite_of_connected_of_bddAbove_connectedSubgraphSums
    {V' : Type*} {G' : SimpleGraph V'} (hG' : G'.Connected) (c' : V' → ℕ+) {N : ℕ}
    (hbdd : ∀ s ∈ connectedSubgraphSums G' c', s ≤ N) : Finite V' := by
  classical
  by_contra hnot
  rw [not_finite_iff_infinite] at hnot
  have hex : ∀ k : ℕ, ∃ U : Finset V', (G'.induce (U : Set V')).Connected ∧ k + 1 ≤ U.card := by
    intro k
    induction k with
    | zero =>
      obtain ⟨v₀⟩ := hG'.nonempty
      exact ⟨{v₀}, connected_induce_singleton G' v₀, by simp⟩
    | succ k ih =>
      rcases ih with ⟨U, hU, hUcard⟩
      obtain ⟨x, hx⟩ := Infinite.exists_notMem_finset U
      obtain ⟨⟨u, hu⟩⟩ := hU.nonempty
      obtain ⟨w⟩ := hG'.preconnected u x
      obtain ⟨d, -, hda, hdb⟩ := w.exists_boundary_dart (U : Set V') hu hx
      refine ⟨insert d.snd U, ?_, ?_⟩
      · rw [Finset.coe_insert, Set.insert_eq, Set.union_comm]
        have hsing : (G'.induce ({d.snd} : Set V')).Preconnected := by
          have : Subsingleton ({d.snd} : Set V') :=
            ⟨fun a b ↦ Subtype.ext (a.2.trans b.2.symm)⟩
          exact Preconnected.of_subsingleton
        exact G'.connected_induce_union hU.preconnected hsing hda rfl d.adj
      · have hnotU : d.snd ∉ U := hdb
        rw [Finset.card_insert_of_notMem hnotU]
        omega
  obtain ⟨U, hU, hUcard⟩ := hex N
  have hmem : (∑ v ∈ U, (c' v : ℕ)) ∈ connectedSubgraphSums G' c' :=
    mem_connectedSubgraphSums_iff.mpr ⟨U, hU, rfl⟩
  have hle := hbdd _ hmem
  have hge : U.card ≤ ∑ v ∈ U, (c' v : ℕ) := by
    calc
      U.card = ∑ _ ∈ U, 1 := by simp
      _ ≤ ∑ v ∈ U, (c' v : ℕ) := Finset.sum_le_sum fun v _ ↦ (c' v).pos
  omega

private lemma adj_of_add_mem_connectedSubgraphSums
    {A : Type*} {H : SimpleGraph A} {n M : ℕ} {s : Fin n → ℕ}
    (hsSidon : Set.IsAddSidon (Set.range s)) (hsInj : Function.Injective s)
    (hsBdd : ∀ i : Fin n, 1 ≤ s i ∧ s i ≤ M) (e : A ≃ Fin n) (cA : A → ℕ+)
    (hcA : ∀ a : A, (cA a : ℕ) = 2 * M + s (e a)) {u v : A} (hne : u ≠ v)
    (hmem : (cA u : ℕ) + (cA v : ℕ) ∈ connectedSubgraphSums H cA) : H.Adj u v := by
  classical
  rw [mem_connectedSubgraphSums_iff] at hmem
  rcases hmem with ⟨U, hU, hUsum⟩
  have ha_bnd : ∀ a : A, 2 * M + 1 ≤ (cA a : ℕ) ∧ (cA a : ℕ) ≤ 3 * M := fun a ↦ by
    have hb := hsBdd (e a)
    rw [hcA a]
    omega
  have hsum_lo : 4 * M + 2 ≤ ∑ a ∈ U, (cA a : ℕ) := by
    rw [hUsum]
    have hu := ha_bnd u
    have hv := ha_bnd v
    omega
  have hsum_hi : ∑ a ∈ U, (cA a : ℕ) ≤ 6 * M := by
    rw [hUsum]
    have hu := ha_bnd u
    have hv := ha_bnd v
    omega
  have hcard_ge : 2 ≤ U.card := by
    by_contra hlt
    have hcard1 : U.card ≤ 1 := by omega
    obtain ⟨⟨a, ha⟩⟩ := hU.nonempty
    have hUeq : U = {a} := Finset.eq_singleton_iff_unique_mem.mpr
      ⟨ha, fun x hx ↦ Finset.card_le_one.mp hcard1 x hx a ha⟩
    rw [hUeq, Finset.sum_singleton] at hsum_lo
    have ha' := ha_bnd a
    omega
  have hcard_le : U.card ≤ 2 := by
    by_contra hgt
    have h3 : 3 ≤ U.card := by omega
    have hge : 3 * (2 * M + 1) ≤ ∑ a ∈ U, (cA a : ℕ) := by
      calc
        3 * (2 * M + 1) ≤ U.card * (2 * M + 1) := Nat.mul_le_mul_right _ h3
        _ = ∑ _ ∈ U, (2 * M + 1) := by simp
        _ ≤ ∑ a ∈ U, (cA a : ℕ) := Finset.sum_le_sum fun a _ ↦ (ha_bnd a).1
    omega
  have hcard2 : U.card = 2 := le_antisymm hcard_le hcard_ge
  rcases Finset.card_eq_two.mp hcard2 with ⟨a, b, hab, rfl⟩
  rw [Finset.sum_pair hab, hcA a, hcA b, hcA u, hcA v] at hUsum
  have hs_sum : s (e a) + s (e b) = s (e u) + s (e v) := by omega
  rcases hsSidon ⟨e a, rfl⟩ ⟨e b, rfl⟩ ⟨e u, rfl⟩ ⟨e v, rfl⟩ hs_sum with
    ⟨h1, h2⟩ | ⟨h1, h2⟩
  · have hau : a = u := e.injective (hsInj h1)
    have hbv : b = v := e.injective (hsInj h2)
    rw [hau, hbv, Finset.coe_insert, Finset.coe_singleton] at hU
    exact adj_of_connected_induce_pair hne hU
  · have hav : a = v := e.injective (hsInj h1)
    have hbu : b = u := e.injective (hsInj h2)
    rw [hav, hbu, Finset.coe_insert, Finset.coe_singleton, Set.pair_comm] at hU
    exact adj_of_connected_induce_pair hne hU

private theorem reconstruct_of_equiv_weights
    {V : Type*} {V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {n M : ℕ} {s : Fin n → ℕ}
    (hsSidon : Set.IsAddSidon (Set.range s)) (hsInj : Function.Injective s)
    (hsBdd : ∀ i : Fin n, 1 ≤ s i ∧ s i ≤ M)
    (e : V ≃ Fin n) (c : V → ℕ+) (c' : V' → ℕ+)
    (hc : ∀ v : V, (c v : ℕ) = 2 * M + s (e v))
    (hS : connectedSubgraphSums G c = connectedSubgraphSums G' c')
    (φ : V ≃ V') (hφ : ∀ v : V, (c' (φ v) : ℕ) = (c v : ℕ)) :
    Nonempty (G ≃g G') := by
  refine ⟨⟨φ, ?_⟩⟩
  intro u v
  have hc' : ∀ w : V', (c' w : ℕ) = 2 * M + s ((φ.symm.trans e) w) := fun w ↦ by
    have h := hφ (φ.symm w)
    rw [Equiv.apply_symm_apply] at h
    simpa [Equiv.trans_apply] using h.trans (hc (φ.symm w))
  constructor
  · intro huv
    have hne : u ≠ v := fun h ↦ G'.ne_of_adj huv (congrArg φ h)
    have hmem : (c u : ℕ) + (c v : ℕ) ∈ connectedSubgraphSums G c := by
      rw [hS, ← hφ u, ← hφ v]
      exact add_mem_connectedSubgraphSums_of_adj huv
    exact adj_of_add_mem_connectedSubgraphSums hsSidon hsInj hsBdd e c hc hne hmem
  · intro huv
    have hne : φ u ≠ φ v := fun h ↦ G.ne_of_adj huv (φ.injective h)
    have hmem : (c' (φ u) : ℕ) + (c' (φ v) : ℕ) ∈ connectedSubgraphSums G' c' := by
      rw [hφ u, hφ v, ← hS]
      exact add_mem_connectedSubgraphSums_of_adj huv
    exact adj_of_add_mem_connectedSubgraphSums hsSidon hsInj hsBdd (φ.symm.trans e) c' hc' hne hmem

private lemma exists_inj_weight_match
    {V : Type*} {V' : Type*} {G : SimpleGraph V} {G' : SimpleGraph V'}
    {n M : ℕ} {s : Fin n → ℕ}
    (hsBdd : ∀ i : Fin n, 1 ≤ s i ∧ s i ≤ M) (e : V ≃ Fin n)
    (c : V → ℕ+) (c' : V' → ℕ+) (hc : ∀ v : V, (c v : ℕ) = 2 * M + s (e v))
    (hc_inj : Function.Injective (fun v : V ↦ (c v : ℕ)))
    (hS : connectedSubgraphSums G c = connectedSubgraphSums G' c') :
    ∃ f : V → V', Function.Injective f ∧ ∀ v : V, (c' (f v) : ℕ) = (c v : ℕ) := by
  have hc'_lo : ∀ w : V', 2 * M + 1 ≤ (c' w : ℕ) := fun w ↦ by
    have hmem : (c' w : ℕ) ∈ connectedSubgraphSums G c := by
      rw [hS]
      exact weight_mem_connectedSubgraphSums G' c' w
    rw [mem_connectedSubgraphSums_iff] at hmem
    rcases hmem with ⟨U, hU, hUsum⟩
    obtain ⟨⟨v, hv⟩⟩ := hU.nonempty
    have hv1 := (hsBdd (e v)).1
    have hv_le : (c v : ℕ) ≤ ∑ u ∈ U, (c u : ℕ) :=
      Finset.single_le_sum (f := fun u ↦ (c u : ℕ)) (fun _ _ ↦ Nat.zero_le _) hv
    rw [hc v] at hv_le
    omega
  have hex_match : ∀ v : V, ∃ w : V', (c' w : ℕ) = (c v : ℕ) := by
    intro v
    have hmem : (c v : ℕ) ∈ connectedSubgraphSums G' c' := by
      rw [← hS]
      exact weight_mem_connectedSubgraphSums G c v
    rw [mem_connectedSubgraphSums_iff] at hmem
    rcases hmem with ⟨U', hU', hU'sum⟩
    have hcardU' : U'.card = 1 := by
      by_contra hne1
      obtain ⟨⟨w₀, hw₀⟩⟩ := hU'.nonempty
      have h1 : 1 ≤ U'.card := Finset.one_le_card.mpr ⟨w₀, hw₀⟩
      have h2 : 2 ≤ U'.card := by omega
      have hsum_ge : 2 * (2 * M + 1) ≤ ∑ w ∈ U', (c' w : ℕ) := by
        calc
          2 * (2 * M + 1) ≤ U'.card * (2 * M + 1) := Nat.mul_le_mul_right _ h2
          _ = ∑ _ ∈ U', (2 * M + 1) := by simp
          _ ≤ ∑ w ∈ U', (c' w : ℕ) := Finset.sum_le_sum fun w _ ↦ hc'_lo w
      have hcv : (c v : ℕ) ≤ 3 * M := by
        have := (hsBdd (e v)).2
        rw [hc v]
        omega
      omega
    rcases Finset.card_eq_one.mp hcardU' with ⟨w, rfl⟩
    exact ⟨w, by simpa using hU'sum⟩
  let f : V → V' := fun v ↦ (hex_match v).choose
  have hf_spec : ∀ v : V, (c' (f v) : ℕ) = (c v : ℕ) := fun v ↦ (hex_match v).choose_spec
  refine ⟨f, fun u v huv ↦ ?_, hf_spec⟩
  exact hc_inj (by dsimp; rw [← hf_spec u, ← hf_spec v, huv])

/-- Polynomial-weight reconstruction: every `n`-vertex graph `G` admits a vertex weighting
`c : V → {1, ..., 12 * n ^ 2}` (hence total weight `≤ 12 * n ^ 3`) such that:
1. For any `n`-vertex graph `G'` and `c' : V' → ℕ+`, `S(G, c) = S(G', c')` implies `G ≃g G'`.
2. When `G` is connected, for any connected graph `G'` (without assuming finiteness or equal
   vertex count beforehand) and `c' : V' → ℕ+`, `S(G, c) = S(G', c')` implies `G ≃g G'`. -/
theorem exists_weight_le_twelve_mul_sq_reconstructs
    {V : Type u} [Fintype V] (G : SimpleGraph V) :
    ∃ c : V → ℕ+,
      (∀ v : V, (c v : ℕ) ≤ 12 * (Fintype.card V) ^ 2) ∧
      ∑ v : V, (c v : ℕ) ≤ 12 * (Fintype.card V) ^ 3 ∧
      (∀ {V' : Type v} [Fintype V'] {G' : SimpleGraph V'} (c' : V' → ℕ+),
        Fintype.card V' = Fintype.card V →
        connectedSubgraphSums G c = connectedSubgraphSums G' c' →
        Nonempty (G ≃g G')) ∧
      (G.Connected → ∀ {V' : Type v} {G' : SimpleGraph V'} (c' : V' → ℕ+),
        G'.Connected →
        connectedSubgraphSums G c = connectedSubgraphSums G' c' →
        Nonempty (G ≃g G')) := by
  classical
  let n := Fintype.card V
  let M := 4 * n ^ 2
  obtain ⟨S, hSM, hScard, hSidon⟩ := exists_finset_Icc_card_eq_isAddSidon n
  let sOrd : Fin n ≃o S := S.orderIsoOfFin hScard
  let s : Fin n → ℕ := fun i ↦ (sOrd i).1
  have hsInj : Function.Injective s := fun i j hij ↦
    sOrd.injective (Subtype.ext hij)
  have hsSidon : Set.IsAddSidon (Set.range s) := by
    have hrange : Set.range s = (S : Set ℕ) := by
      ext x
      simp only [Set.mem_range, Finset.mem_coe, s]
      exact ⟨by rintro ⟨i, rfl⟩; exact (sOrd i).2,
        fun hx ↦ ⟨sOrd.symm ⟨x, hx⟩, congrArg Subtype.val (sOrd.apply_symm_apply ⟨x, hx⟩)⟩⟩
    rwa [hrange]
  have hsBdd : ∀ i : Fin n, 1 ≤ s i ∧ s i ≤ M := fun i ↦
    Finset.mem_Icc.mp (hSM (sOrd i).2)
  let e := Fintype.equivFin V
  let c : V → ℕ+ := fun v ↦ ⟨2 * M + s (e v), by have := (hsBdd (e v)).1; omega⟩
  have hc_eq : ∀ v : V, (c v : ℕ) = 2 * M + s (e v) := fun _ ↦ rfl
  have hcbnd : ∀ v : V, (c v : ℕ) ≤ 12 * n ^ 2 := fun v ↦ by
    have hb := (hsBdd (e v)).2
    change 2 * (4 * n ^ 2) + s (e v) ≤ 12 * n ^ 2
    omega
  have hc_inj : Function.Injective (fun v : V ↦ (c v : ℕ)) := fun u v huv ↦ by
    apply e.injective
    apply hsInj
    dsimp [c] at huv
    omega
  refine ⟨c, hcbnd, ?_, ?_, ?_⟩
  · calc
      ∑ v : V, (c v : ℕ) ≤ ∑ _ : V, 12 * n ^ 2 := Finset.sum_le_sum fun v _ ↦ hcbnd v
      _ = n * (12 * n ^ 2) := by simp [n]
      _ = 12 * n ^ 3 := by ring
  · intro V' _ G' c' hcard hS
    rcases Nat.eq_zero_or_pos n with hn0 | hn1
    · have hEmpV : IsEmpty V := Fintype.card_eq_zero_iff.mp hn0
      have hEmpV' : IsEmpty V' := Fintype.card_eq_zero_iff.mp (hcard.trans hn0)
      exact ⟨{ toEquiv := Equiv.equivOfIsEmpty V V', map_rel_iff' := fun {a} ↦ isEmptyElim a }⟩
    · obtain ⟨f, hf_inj, hf_spec⟩ :=
        exists_inj_weight_match hsBdd e c c' hc_eq hc_inj hS
      have hf_bij : Function.Bijective f :=
        (Fintype.bijective_iff_injective_and_card f).mpr ⟨hf_inj, hcard.symm⟩
      exact reconstruct_of_equiv_weights hsSidon hsInj hsBdd e c c' hc_eq hS
        (Equiv.ofBijective f hf_bij) hf_spec
  · intro hG V' G' c' hG' hS
    have hbdd : ∀ t ∈ connectedSubgraphSums G' c', t ≤ ∑ v : V, (c v : ℕ) := fun t ht ↦ by
      rw [← hS] at ht
      exact le_sum_of_mem_connectedSubgraphSums ht
    have hFin' : Finite V' := finite_of_connected_of_bddAbove_connectedSubgraphSums hG' c' hbdd
    have : Fintype V' := Fintype.ofFinite V'
    obtain ⟨f, hf_inj, hf_spec⟩ :=
      exists_inj_weight_match hsBdd e c c' hc_eq hc_inj hS
    have hsum_le : ∑ w : V', (c' w : ℕ) ≤ ∑ v : V, (c v : ℕ) :=
      hbdd _ (sum_mem_connectedSubgraphSums hG' c')
    have hf_surj : Function.Surjective f := by
      let img : Finset V' := Finset.univ.map ⟨f, hf_inj⟩
      have hsplit : ∑ w ∈ Finset.univ \ img, (c' w : ℕ) + ∑ w ∈ img, (c' w : ℕ) =
          ∑ w : V', (c' w : ℕ) := Finset.sum_sdiff (Finset.subset_univ img)
      have himg_sum : ∑ w ∈ img, (c' w : ℕ) = ∑ v : V, (c v : ℕ) := by
        rw [Finset.sum_map]
        exact Finset.sum_congr rfl fun v _ ↦ hf_spec v
      have hrem0 : ∑ w ∈ Finset.univ \ img, (c' w : ℕ) = 0 := by omega
      intro w
      by_contra hnot
      have hw : w ∈ Finset.univ \ img := by
        simp only [Finset.mem_sdiff, Finset.mem_univ, true_and, Finset.mem_map,
          Function.Embedding.coeFn_mk, not_exists, img]
        exact fun v hfv ↦ hnot ⟨v, hfv⟩
      have hw_le : (c' w : ℕ) ≤ ∑ x ∈ Finset.univ \ img, (c' x : ℕ) :=
        Finset.single_le_sum (f := fun x ↦ (c' x : ℕ)) (fun _ _ ↦ Nat.zero_le _) hw
      have hw_pos : 0 < (c' w : ℕ) := (c' w).pos
      omega
    exact reconstruct_of_equiv_weights hsSidon hsInj hsBdd e c c' hc_eq hS
      (Equiv.ofBijective f ⟨hf_inj, hf_surj⟩) hf_spec

end ErdősTuranSidonTheorem

section CubicOptimality

private lemma exists_distinct_edges_same_sum
    {n N : ℕ} (hN : 100 * N < n ^ 3) (c : Fin n → ℕ+) (hsum : ∑ v : Fin n, (c v : ℕ) = N) :
    ∃ e₁ e₂ : Finset (Fin n), e₁.card = 2 ∧ e₂.card = 2 ∧ e₁ ≠ e₂ ∧
      ∑ v ∈ e₁, (c v : ℕ) = ∑ v ∈ e₂, (c v : ℕ) := by
  have hn_le_N : n ≤ N := by
    calc
      n = ∑ _ : Fin n, 1 := by simp
      _ ≤ ∑ v : Fin n, (c v : ℕ) := Finset.sum_le_sum fun v _ ↦ (c v).pos
      _ = N := hsum
  have hn11 : 11 ≤ n := by
    by_contra hlt
    have hn10 : n ≤ 10 := by omega
    have hn2_le : n ^ 2 ≤ 100 := by nlinarith
    have h100 : 100 * n < n ^ 3 := lt_of_le_of_lt (Nat.mul_le_mul_left 100 hn_le_N) hN
    nlinarith
  let L : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ 10 * (c v : ℕ) < n ^ 2
  let H : Finset (Fin n) := Finset.univ.filter fun v : Fin n ↦ n ^ 2 ≤ 10 * (c v : ℕ)
  have hdisj : Disjoint L H := Finset.disjoint_filter.mpr fun v _ h1 h2 ↦ by omega
  have hunion : L ∪ H = Finset.univ := by
    ext v
    simp only [Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true, L, H]
    exact lt_or_ge (10 * (c v : ℕ)) (n ^ 2)
  have hcard_sum : L.card + H.card = n := by
    rw [← Finset.card_union_of_disjoint hdisj, hunion, Finset.card_univ, Fintype.card_fin]
  have hH_bnd : H.card * n ^ 2 ≤ 10 * N := by
    calc
      H.card * n ^ 2 = ∑ _ ∈ H, n ^ 2 := by simp
      _ ≤ ∑ v ∈ H, 10 * (c v : ℕ) := Finset.sum_le_sum fun v hv ↦ (Finset.mem_filter.mp hv).2
      _ = 10 * ∑ v ∈ H, (c v : ℕ) := by rw [Finset.mul_sum]
      _ ≤ 10 * ∑ v : Fin n, (c v : ℕ) :=
        Nat.mul_le_mul_left 10 (Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _))
      _ = 10 * N := by rw [hsum]
  have hH10 : 10 * H.card < n := by
    have h100H : 10 * H.card * n ^ 2 < n * n ^ 2 := by
      calc
        10 * H.card * n ^ 2 = 10 * (H.card * n ^ 2) := by ring
        _ ≤ 10 * (10 * N) := Nat.mul_le_mul_left 10 hH_bnd
        _ = 100 * N := by ring
        _ < n ^ 3 := hN
        _ = n * n ^ 2 := by ring
    have hn2 : 0 < n ^ 2 := by nlinarith
    exact Nat.lt_of_mul_lt_mul_right h100H
  have hL10 : 9 * n + 1 ≤ 10 * L.card := by omega
  let M : ℕ := (n ^ 2 - 1) / 10
  let P : Finset (Finset (Fin n)) := L.powersetCard 2
  let T : Finset ℕ := Finset.Icc 2 (2 * M)
  have hmaps : ∀ e ∈ P, (∑ v ∈ e, (c v : ℕ)) ∈ T := by
    intro e he
    rw [Finset.mem_powersetCard] at he
    rcases Finset.card_eq_two.mp he.2 with ⟨a, b, hab, rfl⟩
    have haL : 10 * (c a : ℕ) < n ^ 2 := (Finset.mem_filter.mp (he.1 (by simp))).2
    have hbL : 10 * (c b : ℕ) < n ^ 2 := (Finset.mem_filter.mp (he.1 (by simp))).2
    have haM : (c a : ℕ) ≤ M := Nat.le_div_iff_mul_le (by decide) |>.mpr (by omega)
    have hbM : (c b : ℕ) ≤ M := Nat.le_div_iff_mul_le (by decide) |>.mpr (by omega)
    rw [Finset.mem_Icc, Finset.sum_pair hab]
    have ha1 : 1 ≤ (c a : ℕ) := (c a).pos
    have hb1 : 1 ≤ (c b : ℕ) := (c b).pos
    omega
  have hT_lt_P : T.card < P.card := by
    have hP : P.card = L.card.choose 2 := Finset.card_powersetCard 2 L
    have h2P : 2 * P.card = L.card * (L.card - 1) := by
      rw [hP, Nat.choose_two_right]
      exact Nat.mul_div_cancel' (Nat.even_mul_pred_self L.card).two_dvd
    have hT : T.card ≤ 2 * M := by
      dsimp [T]
      rw [Nat.card_Icc]
      omega
    have h10M : 10 * M ≤ n ^ 2 - 1 := Nat.mul_div_le (n ^ 2 - 1) 10
    have h_ineq : 200 * T.card < 100 * (2 * P.card) := by
      have hL1 : 1 ≤ L.card := by omega
      have h100_2P : (9 * n + 1) * (9 * n - 9) ≤ 100 * (2 * P.card) := by
        calc
          (9 * n + 1) * (9 * n - 9) ≤ (10 * L.card) * (10 * L.card - 10) :=
            Nat.mul_le_mul hL10 (by omega)
          _ = 100 * (L.card * (L.card - 1)) := by
            have : 10 * L.card - 10 = 10 * (L.card - 1) := by omega
            rw [this]; ring
          _ = 100 * (2 * P.card) := by rw [h2P]
      have h200T : 200 * T.card ≤ 40 * (n ^ 2 - 1) := by
        calc
          200 * T.card ≤ 200 * (2 * M) := Nat.mul_le_mul_left 200 hT
          _ = 40 * (10 * M) := by ring
          _ ≤ 40 * (n ^ 2 - 1) := Nat.mul_le_mul_left 40 h10M
      have hgap : 40 * (n ^ 2 - 1) < (9 * n + 1) * (9 * n - 9) := by
        zify [show 1 ≤ n ^ 2 by nlinarith, show 9 ≤ 9 * n by omega]
        nlinarith
      omega
    omega
  obtain ⟨e₁, he₁, e₂, he₂, hene, hesum⟩ :=
    Finset.exists_ne_map_eq_of_card_lt_of_maps_to hT_lt_P (fun e he ↦ hmaps e he)
  exact ⟨e₁, e₂, (Finset.mem_powersetCard.mp he₁).2,
    (Finset.mem_powersetCard.mp he₂).2, hene, hesum⟩

private lemma connectedSubgraphSums_top_deleteEdge_eq_of_same_sum
    {n : ℕ} (c : Fin n → ℕ+) {a b : Fin n} (hab : a ≠ b)
    {e₂ : Finset (Fin n)} (he₂ : e₂.card = 2) (hene : ({a, b} : Finset (Fin n)) ≠ e₂)
    (hesum : ∑ v ∈ ({a, b} : Finset (Fin n)), (c v : ℕ) = ∑ v ∈ e₂, (c v : ℕ)) :
    connectedSubgraphSums ((⊤ : SimpleGraph (Fin n)).deleteEdges {s(a, b)}) c =
      connectedSubgraphSums (⊤ : SimpleGraph (Fin n)) c := by
  let G_ab : SimpleGraph (Fin n) := (⊤ : SimpleGraph (Fin n)).deleteEdges {s(a, b)}
  refine subset_antisymm (connectedSubgraphSums_mono (deleteEdges_le _) c) ?_
  intro t ht
  rw [mem_connectedSubgraphSums_iff] at ht ⊢
  rcases ht with ⟨U, hU, rfl⟩
  by_cases hUeq : U = {a, b}
  · refine ⟨e₂, ?_, ?_⟩
    · rcases Finset.card_eq_two.mp he₂ with ⟨x, y, hxy, rfl⟩
      have hadj : G_ab.Adj x y := by
        simp only [G_ab, deleteEdges_adj, top_adj, Set.mem_singleton_iff]
        refine ⟨hxy, ?_⟩
        intro hpair
        rw [Sym2.eq_iff] at hpair
        apply hene
        rcases hpair with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
        · rfl
        · exact (Finset.pair_comm x y).symm
      have hset : (({x, y} : Finset (Fin n)) : Set (Fin n)) = {x, y} := by ext; simp
      rw [hset]
      exact G_ab.induce_pair_connected_of_adj hadj
    · rw [hUeq, hesum]
  · refine ⟨U, ?_, rfl⟩
    obtain ⟨⟨v₀, hv₀⟩⟩ := hU.nonempty
    rcases eq_or_lt_of_le (Finset.one_le_card.mpr ⟨v₀, hv₀⟩) with hcard1 | hcard2
    · rcases Finset.card_eq_one.mp hcard1.symm with ⟨v, rfl⟩
      exact connected_induce_singleton G_ab v
    · have hex_z : ∃ z ∈ U, z ≠ a ∧ z ≠ b := by
        by_contra hsub
        push Not at hsub
        have hUsub : U ⊆ {a, b} := fun z hz ↦ by
          by_cases hza : z = a
          · simp [hza]
          · simp [hsub z hz hza]
        have h2card : U.card = 2 := by
          have hcard_le := Finset.card_le_card hUsub
          rw [Finset.card_pair hab] at hcard_le
          omega
        exact hUeq (Finset.eq_of_subset_of_card_le hUsub (by rw [Finset.card_pair hab, h2card]))
      rcases hex_z with ⟨z, hz, hza, hzb⟩
      refine Connected.of_isUniversal (v := ⟨z, hz⟩) fun ⟨y, hy⟩ hyz ↦ ?_
      have hyzne : z ≠ y := fun h ↦ hyz (Subtype.ext h)
      simp only [induce_adj, deleteEdges_adj, top_adj, Set.mem_singleton_iff]
      refine ⟨hyzne, ?_⟩
      intro hs
      rw [Sym2.eq_iff] at hs
      rcases hs with ⟨hza', _⟩ | ⟨hzb', _⟩
      · exact hza hza'
      · exact hzb hzb'

/-- Cubic optimality bound: for `K_n` and `K_n^-` (the complete graph on `Fin n` minus one edge
`{u₀, v₀}` with `u₀ ≠ v₀`), whenever `100 * N < n ^ 3`, `K_n` and `K_n^-` are not isomorphic yet
`S(K_n; N) ⊆ S(K_n^-; N)`. -/
theorem subgraphSumCollections_top_subset_deleteEdge
    {n N : ℕ} {u₀ v₀ : Fin n} (hne : u₀ ≠ v₀) (hN : 100 * N < n ^ 3) :
    IsEmpty ((⊤ : SimpleGraph (Fin n)) ≃g
      (⊤ : SimpleGraph (Fin n)).deleteEdges {s(u₀, v₀)}) ∧
    subgraphSumCollections (⊤ : SimpleGraph (Fin n)) N ⊆
      subgraphSumCollections ((⊤ : SimpleGraph (Fin n)).deleteEdges {s(u₀, v₀)}) N := by
  classical
  let G : SimpleGraph (Fin n) := ⊤
  let G' : SimpleGraph (Fin n) := (⊤ : SimpleGraph (Fin n)).deleteEdges {s(u₀, v₀)}
  constructor
  · refine ⟨fun e ↦ ?_⟩
    have hadj : G.Adj (e.symm u₀) (e.symm v₀) := by simp [G, hne]
    have hadj' : G'.Adj u₀ v₀ := by simpa using e.map_rel_iff.mpr hadj
    simp [G'] at hadj'
  · intro S hS
    rw [mem_subgraphSumCollections_iff] at hS
    rcases hS with ⟨c, hsum, rfl⟩
    obtain ⟨e₁, e₂, he₁, he₂, hene, hesum⟩ := exists_distinct_edges_same_sum hN c hsum
    rcases Finset.card_eq_two.mp he₁ with ⟨a, b, hab, rfl⟩
    let G_ab : SimpleGraph (Fin n) := (⊤ : SimpleGraph (Fin n)).deleteEdges {s(a, b)}
    have hS_ab : connectedSubgraphSums G_ab c = connectedSubgraphSums G c :=
      connectedSubgraphSums_top_deleteEdge_eq_of_same_sum c hab he₂ hene hesum
    let π₁ : Equiv.Perm (Fin n) := Equiv.swap a u₀
    let π₂ : Equiv.Perm (Fin n) :=
      if π₁ b = v₀ then π₁ else π₁.trans (Equiv.swap (π₁ b) v₀)
    have hπ₁a : π₁ a = u₀ := Equiv.swap_apply_left a u₀
    have hπ₂a : π₂ a = u₀ := by
      by_cases h1 : π₁ b = v₀
      · simp [π₂, h1, hπ₁a]
      · simp only [π₂, h1, ite_false, Equiv.trans_apply, hπ₁a]
        exact Equiv.swap_apply_of_ne_of_ne
          (fun heq ↦ hab (π₁.injective (hπ₁a.trans heq))) hne
    have hπ₂b : π₂ b = v₀ := by
      by_cases h1 : π₁ b = v₀
      · simp [π₂, h1]
      · simp [π₂, h1, Equiv.swap_apply_left]
    have eIso : G_ab ≃g G' :=
      { toEquiv := π₂
        map_rel_iff' := fun {x y} ↦ by
          simp only [G_ab, G', deleteEdges_adj, top_adj, Set.mem_singleton_iff, Sym2.eq_iff]
          rw [π₂.injective.ne_iff]
          constructor
          · rintro ⟨hxy, hnot⟩
            refine ⟨hxy, ?_⟩
            rintro (⟨rfl, rfl⟩ | ⟨rfl, rfl⟩)
            · exact hnot (Or.inl ⟨hπ₂a, hπ₂b⟩)
            · exact hnot (Or.inr ⟨hπ₂b, hπ₂a⟩)
          · rintro ⟨hxy, hnot⟩
            refine ⟨hxy, ?_⟩
            rintro (⟨hx, hy⟩ | ⟨hx, hy⟩)
            · exact hnot (Or.inl ⟨π₂.injective (hx.trans hπ₂a.symm),
                π₂.injective (hy.trans hπ₂b.symm)⟩)
            · exact hnot (Or.inr ⟨π₂.injective (hx.trans hπ₂b.symm),
                π₂.injective (hy.trans hπ₂a.symm)⟩) }
    rw [← subgraphSumCollections_eq_of_iso eIso N, mem_subgraphSumCollections_iff]
    exact ⟨c, hsum, hS_ab⟩

/-- Pointwise cubic-optimality corollary: for any vertex weighting `c : Fin n → ℕ+` with
`100 * ∑ v, (c v : ℕ) < n ^ 3` and `u₀ ≠ v₀`, `K_n` and `K_n^-` are not isomorphic, yet there
exists a weighting `c' : Fin n → ℕ+` of the same total weight with identical connected subgraph
sum sets. -/
theorem exists_not_iso_same_connectedSubgraphSums_of_sum_lt
    {n : ℕ} {u₀ v₀ : Fin n} (hne : u₀ ≠ v₀) (c : Fin n → ℕ+)
    (hsum : 100 * (∑ v : Fin n, (c v : ℕ)) < n ^ 3) :
    IsEmpty ((⊤ : SimpleGraph (Fin n)) ≃g
      (⊤ : SimpleGraph (Fin n)).deleteEdges {s(u₀, v₀)}) ∧
    ∃ c' : Fin n → ℕ+,
      ∑ v : Fin n, (c' v : ℕ) = ∑ v : Fin n, (c v : ℕ) ∧
      connectedSubgraphSums (⊤ : SimpleGraph (Fin n)) c =
        connectedSubgraphSums ((⊤ : SimpleGraph (Fin n)).deleteEdges {s(u₀, v₀)}) c' := by
  obtain ⟨hiso, hsub⟩ := subgraphSumCollections_top_subset_deleteEdge hne hsum
  refine ⟨hiso, ?_⟩
  have hmem : connectedSubgraphSums (⊤ : SimpleGraph (Fin n)) c ∈
      subgraphSumCollections ((⊤ : SimpleGraph (Fin n)).deleteEdges {s(u₀, v₀)})
        (∑ v : Fin n, (c v : ℕ)) :=
    hsub (mem_subgraphSumCollections_iff.mpr ⟨c, rfl, rfl⟩)
  rcases mem_subgraphSumCollections_iff.mp hmem with ⟨c', hsum', hS⟩
  exact ⟨c', hsum', hS.symm⟩

/-- Non-vacuity witness for the cubic-optimality bound `100 * N < n ^ 3`: for `n = 11` and
`N = 11`, `100 * N < n ^ 3` holds and `subgraphSumCollections (⊤ : SimpleGraph (Fin 11)) 11` is
inhabited. -/
theorem nonempty_subgraphSumCollections_top_eleven :
    100 * 11 < 11 ^ 3 ∧ (subgraphSumCollections (⊤ : SimpleGraph (Fin 11)) 11).Nonempty := by
  refine ⟨by decide, Set.Icc 1 11, mem_subgraphSumCollections_iff.mpr ⟨fun _ ↦ 1, by simp, ?_⟩⟩
  refine subset_antisymm ?_ ?_
  · intro s hs
    rw [mem_connectedSubgraphSums_iff] at hs
    rcases hs with ⟨U, hU, rfl⟩
    obtain ⟨⟨v, hv⟩⟩ := hU.nonempty
    have hv1 : 1 ≤ U.card := Finset.one_le_card.mpr ⟨v, hv⟩
    have hle : U.card ≤ 11 := by simpa using U.card_le_univ
    simpa using And.intro hv1 hle
  · rw [← connectedSubgraphSums_pathGraph_ones 11]
    exact connectedSubgraphSums_mono le_top (fun _ ↦ 1)

end CubicOptimality

end Papers.arxiv_2507_10114
