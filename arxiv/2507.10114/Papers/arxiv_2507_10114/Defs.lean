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

public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Subgraph
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.Sum
public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Card

import Mathlib.Combinatorics.Colex
import Mathlib.Combinatorics.SetFamily.LYM
import Mathlib.Data.Fintype.Card

/-!
# Connected Subgraph Sums and Subgraph-Sum-Distinct Weightings

This module introduces the foundational definitions and structural APIs for connected subgraph
sums $S(G, c)$, graph-realizable collections of subgraph sums $S(G; N)$, subgraph sumset-distinct
(SSD) vertex weightings, and the extremal parameters $M(G)$ and $m(G)$ studied by Cambie and
Groenland.

## Main declarations

* `Papers.arxiv_2507_10114.connectedSubgraphSums`: the set $S(G, c)$ of positive vertex-weight
  sums over all nonempty finite connected induced subgraphs of `G`.
* `Papers.arxiv_2507_10114.connectedSubgraphSums_eq_subgraph`,
  `Papers.arxiv_2507_10114.connectedSubgraphSums_eq_isInduced_subgraph`: equivalence with
  Mathlib's `SimpleGraph.Subgraph.Connected` formulation (induced or not).
* `Papers.arxiv_2507_10114.connectedSubgraphSums_top`,
  `Papers.arxiv_2507_10114.connectedSubgraphSums_sum`,
  `Papers.arxiv_2507_10114.connectedSubgraphSums_sum_self`: complete-graph subset-sum formula
  and disjoint union invariance $S(G \oplus_g G, c \sqcup c) = S(G, c)$.
* `Papers.arxiv_2507_10114.ncard_connected_sum_mem_le_choose`,
  `Papers.arxiv_2507_10114.ncard_connectedSubgraphSums_inter_le_choose`: Sperner upper bound
  $\binom{n}{\lfloor n/2 \rfloor}$ on the number of connected subsets and distinct subgraph sums in
  any interval of length less than $\min_v c(v)$.
* `Papers.arxiv_2507_10114.subgraphSumCollections`: the family $S(G; N)$ of sets $S(G, c)$
  realized by positive integer weightings of total weight $N$.
* `Papers.arxiv_2507_10114.IsSSD`, `Papers.arxiv_2507_10114.minSSDTotal`,
  `Papers.arxiv_2507_10114.minSSDMax`: SSD assignments, minimum total weight $M(G)$, and minimum
  maximum vertex weight $m(G)$, with monotonicity along `SimpleGraph.Copy` / `⊑` / `≤` and exact
  evaluation $M(K_n) = 2^n - 1$.

## Source correspondence

Compiled Sections 1 and 3 of `arXiv:2507.10114v1`:
* Section 1, eq. (1): `Papers.arxiv_2507_10114.connectedSubgraphSums`,
  `Papers.arxiv_2507_10114.connectedSubgraphSums_eq_subgraph`,
  `Papers.arxiv_2507_10114.connectedSubgraphSums_eq_isInduced_subgraph`,
  `Papers.arxiv_2507_10114.connectedSubgraphSums_top`
* Section 1, Sperner bound: `Papers.arxiv_2507_10114.ncard_connected_sum_mem_le_choose`,
  `Papers.arxiv_2507_10114.ncard_connectedSubgraphSums_inter_le_choose`
* Section 1, $\mathcal{S}(G; N)$: `Papers.arxiv_2507_10114.subgraphSumCollections`
* Section 1, disjoint union remark: `Papers.arxiv_2507_10114.connectedSubgraphSums_sum`,
  `Papers.arxiv_2507_10114.connectedSubgraphSums_sum_self`
* Section 3, SSD definition & $M(G), m(G)$: `Papers.arxiv_2507_10114.IsSSD`,
  `Papers.arxiv_2507_10114.minSSDTotal`, `Papers.arxiv_2507_10114.minSSDMax`,
  `Papers.arxiv_2507_10114.minSSDTotal_top`,
  `Papers.arxiv_2507_10114.minSSDTotal_le_of_isContained`,
  `Papers.arxiv_2507_10114.minSSDMax_le_of_isContained`

## Formalization notes

None in this foundational definitions module.
-/

public section

namespace Papers.arxiv_2507_10114

open SimpleGraph

section ConnectedSubgraphSums

variable {V : Type*} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- The set `S(G, c)` of positive weight sums over all nonempty finite connected induced subgraphs
of `G` with respect to a positive integer vertex weighting `c : V → ℕ+`. -/
def connectedSubgraphSums (G : SimpleGraph V) (c : V → ℕ+) : Set ℕ :=
  {s | ∃ U : Finset V, (G.induce (U : Set V)).Connected ∧ ∑ v ∈ U, (c v : ℕ) = s}

/-- Definitional unfolding of `connectedSubgraphSums`. -/
theorem connectedSubgraphSums_def (G : SimpleGraph V) (c : V → ℕ+) :
    connectedSubgraphSums G c =
      {s | ∃ U : Finset V, (G.induce (U : Set V)).Connected ∧ ∑ v ∈ U, (c v : ℕ) = s} := by
  rfl

/-- Membership characterization for `connectedSubgraphSums`. -/
@[simp, grind =]
theorem mem_connectedSubgraphSums_iff {G : SimpleGraph V} {c : V → ℕ+} {s : ℕ} :
    s ∈ connectedSubgraphSums G c ↔
      ∃ U : Finset V, (G.induce (U : Set V)).Connected ∧ ∑ v ∈ U, (c v : ℕ) = s := by
  rfl

/-- Every element of `connectedSubgraphSums G c` is strictly positive. -/
theorem pos_of_mem_connectedSubgraphSums {c : V → ℕ+} {s : ℕ}
    (hs : s ∈ connectedSubgraphSums G c) : 0 < s := by
  rcases hs with ⟨U, hU, rfl⟩
  obtain ⟨⟨v, hv⟩⟩ := hU.nonempty
  have hle : (c v : ℕ) ≤ ∑ u ∈ U, (c u : ℕ) :=
    Finset.single_le_sum (f := fun u ↦ (c u : ℕ)) (fun _ _ ↦ Nat.zero_le _) hv
  exact lt_of_lt_of_le (c v).pos hle

/-- Every vertex weight `(c v : ℕ)` belongs to `connectedSubgraphSums G c`. -/
theorem weight_mem_connectedSubgraphSums (G : SimpleGraph V) (c : V → ℕ+) (v : V) :
    (c v : ℕ) ∈ connectedSubgraphSums G c := by
  refine ⟨{v}, ?_, by simp⟩
  have : Nonempty (({v} : Finset V) : Set V) := ⟨⟨v, Finset.mem_singleton_self v⟩⟩
  have : Subsingleton (({v} : Finset V) : Set V) :=
    ⟨fun a b ↦ Subtype.ext ((Finset.mem_singleton.mp a.2).trans (Finset.mem_singleton.mp b.2).symm)⟩
  exact ⟨Preconnected.of_subsingleton⟩

/-- The sum of weights of two adjacent vertices belongs to `connectedSubgraphSums G c`. -/
theorem add_mem_connectedSubgraphSums_of_adj {c : V → ℕ+} {u v : V} (huv : G.Adj u v) :
    (c u : ℕ) + (c v : ℕ) ∈ connectedSubgraphSums G c := by
  classical
  refine ⟨{u, v}, ?_, ?_⟩
  · have hset : (({u, v} : Finset V) : Set V) = {u, v} := by ext; simp
    rw [hset]
    exact G.induce_pair_connected_of_adj huv
  · rw [Finset.sum_pair huv.ne]

/-- Connected subgraph sums are monotone with respect to subgraph inclusion `≤` on a fixed vertex
type. -/
theorem connectedSubgraphSums_mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) (c : V → ℕ+) :
    connectedSubgraphSums G₁ c ⊆ connectedSubgraphSums G₂ c := by
  rintro s ⟨U, hU, rfl⟩
  refine ⟨U, hU.mono (fun _ _ hadj ↦ hle hadj), rfl⟩

/-- An injective graph homomorphism preserves connected subsets under `Finset.map` and therefore
maps connected subgraph sums into the target graph. -/
theorem connectedSubgraphSums_subset_of_copy (f : H.Copy G) (c : V → ℕ+) :
    connectedSubgraphSums H (c ∘ f) ⊆ connectedSubgraphSums G c := by
  rintro s ⟨U, hU, rfl⟩
  refine ⟨U.map f.toEmbedding, ?_, ?_⟩
  · let hm : H.induce (U : Set W) →g G.induce ((U.map f.toEmbedding : Finset V) : Set V) :=
      { toFun := fun ⟨w, hw⟩ ↦ ⟨f w, by simpa using ⟨w, hw, rfl⟩⟩
        map_rel' := fun hadj ↦ f.toHom.map_adj hadj }
    have hsurj : Function.Surjective hm := by
      rintro ⟨v, hv⟩
      rcases Finset.mem_map.mp (by simpa using hv) with ⟨w, hw, rfl⟩
      exact ⟨⟨w, hw⟩, Subtype.ext rfl⟩
    exact hU.map hm hsurj
  · rw [Finset.sum_map]
    rfl

/-- Graph isomorphisms preserve connected subgraph sums. -/
theorem connectedSubgraphSums_eq_of_iso (e : H ≃g G) (c : V → ℕ+) :
    connectedSubgraphSums H (c ∘ e) = connectedSubgraphSums G c := by
  refine subset_antisymm (connectedSubgraphSums_subset_of_copy e.toCopy c) ?_
  have hsub := connectedSubgraphSums_subset_of_copy e.symm.toCopy (c ∘ e)
  simpa [Function.comp_def] using hsub

/-- On a finite graph, every connected subgraph sum is at most the total vertex weight. -/
theorem le_sum_of_mem_connectedSubgraphSums [Fintype V] {c : V → ℕ+} {s : ℕ}
    (hs : s ∈ connectedSubgraphSums G c) : s ≤ ∑ v : V, (c v : ℕ) := by
  rcases hs with ⟨U, -, rfl⟩
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)

/-- On a finite connected graph, the total vertex weight belongs to `connectedSubgraphSums G c`. -/
theorem sum_mem_connectedSubgraphSums [Fintype V] (hG : G.Connected) (c : V → ℕ+) :
    (∑ v : V, (c v : ℕ)) ∈ connectedSubgraphSums G c := by
  refine ⟨Finset.univ, ?_, rfl⟩
  have e : G ≃g G.induce ((Finset.univ : Finset V) : Set V) :=
    { toFun := fun v ↦ ⟨v, by simp⟩
      invFun := fun v ↦ v.1
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl
      map_rel_iff' := Iff.rfl }
  exact (Iso.connected_iff e).mp hG

/-- `connectedSubgraphSums G c` equals the set of vertex-weight sums over all finite connected
subgraphs `K : G.Subgraph` (not necessarily induced). -/
theorem connectedSubgraphSums_eq_subgraph (G : SimpleGraph V) (c : V → ℕ+) :
    connectedSubgraphSums G c =
      {s | ∃ K : G.Subgraph, K.Connected ∧ ∃ U : Finset V, K.verts = (U : Set V) ∧
        ∑ v ∈ U, (c v : ℕ) = s} := by
  ext s
  constructor
  · rintro ⟨U, hU, rfl⟩
    refine ⟨(⊤ : G.Subgraph).induce (U : Set V), ?_, U, rfl, rfl⟩
    rwa [← connected_induce_iff]
  · rintro ⟨K, hK, U, hKU, rfl⟩
    refine ⟨U, ?_, rfl⟩
    rw [← hKU]
    exact hK.induce_verts

/-- `connectedSubgraphSums G c` equals the set of vertex-weight sums over all finite connected
induced subgraphs `K : G.Subgraph`. -/
theorem connectedSubgraphSums_eq_isInduced_subgraph (G : SimpleGraph V) (c : V → ℕ+) :
    connectedSubgraphSums G c =
      {s | ∃ K : G.Subgraph, K.Connected ∧ K.IsInduced ∧
        ∃ U : Finset V, K.verts = (U : Set V) ∧ ∑ v ∈ U, (c v : ℕ) = s} := by
  ext s
  constructor
  · rintro ⟨U, hU, rfl⟩
    refine ⟨(⊤ : G.Subgraph).induce (U : Set V), ?_, ?_, U, rfl, rfl⟩
    · rwa [← connected_induce_iff]
    · exact (Subgraph.isInduced_iff_exists_eq_induce_top _).mpr ⟨_, rfl⟩
  · rintro ⟨K, hK, -, U, hKU, rfl⟩
    refine ⟨U, ?_, rfl⟩
    rw [← hKU]
    exact hK.induce_verts

/-- For the complete graph `⊤` on `V`, `connectedSubgraphSums ⊤ c` is the set of nonempty subset
sums of `c`. -/
theorem connectedSubgraphSums_top (V : Type*) (c : V → ℕ+) :
    connectedSubgraphSums (⊤ : SimpleGraph V) c =
      {s | ∃ U : Finset V, U.Nonempty ∧ ∑ v ∈ U, (c v : ℕ) = s} := by
  ext s
  simp only [mem_connectedSubgraphSums_iff, Set.mem_ofPred_eq]
  constructor
  · rintro ⟨U, hU, rfl⟩
    obtain ⟨⟨v, hv⟩⟩ := hU.nonempty
    exact ⟨U, ⟨v, hv⟩, rfl⟩
  · rintro ⟨U, hU, rfl⟩
    refine ⟨U, ?_, rfl⟩
    have : Nonempty (U : Set V) := hU.coe_sort
    have htop : (⊤ : SimpleGraph V).induce (U : Set V) = ⊤ := by
      ext ⟨a, _⟩ ⟨b, _⟩
      simp
    rw [htop]
    exact connected_top

/-- Connected subgraph sums of a disjoint union `G ⊕g H` equal the union of the connected subgraph
sums of `G` and `H`. -/
@[simp]
theorem connectedSubgraphSums_sum (G : SimpleGraph V) (H : SimpleGraph W)
    (c : V → ℕ+) (d : W → ℕ+) :
    connectedSubgraphSums (G ⊕g H) (Sum.elim c d) =
      connectedSubgraphSums G c ∪ connectedSubgraphSums H d := by
  classical
  ext s
  constructor
  · rintro ⟨U, hU, rfl⟩
    obtain ⟨⟨x, hx⟩⟩ := hU.nonempty
    cases x with
    | inl v₀ =>
      have hinl : ∀ y ∈ U, ∃ v : V, y = Sum.inl v := by
        intro y hy
        have hreach := (hU.preconnected ⟨Sum.inl v₀, hx⟩ ⟨y, hy⟩).map
          (Embedding.induce (U : Set (V ⊕ W))).toHom
        cases y with
        | inl v => exact ⟨v, rfl⟩
        | inr w => exact False.elim (not_reachable_sum_inl_inr v₀ w hreach)
      let U₁ : Finset V := U.preimage Sum.inl Sum.inl_injective.injOn
      have hmap : U₁.map ⟨Sum.inl, Sum.inl_injective⟩ = U := by
        ext x
        simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk, U₁]
        constructor
        · rintro ⟨v, hv, rfl⟩; exact hv
        · intro hxU
          obtain ⟨v, rfl⟩ := hinl x hxU
          exact ⟨v, hxU, rfl⟩
      refine Or.inl ⟨U₁, ?_, ?_⟩
      · have e : (G ⊕g H).induce (U : Set (V ⊕ W)) ≃g G.induce (U₁ : Set V) :=
          { toFun := fun ⟨x, hxU⟩ ↦
              ⟨(hinl x (by simpa using hxU)).choose, by
                have hc := (hinl x (by simpa using hxU)).choose_spec
                simpa [U₁, ← hc] using hxU⟩
            invFun := fun ⟨v, hv⟩ ↦
              ⟨Sum.inl v, by simpa [U₁] using hv⟩
            left_inv := fun ⟨x, hxU⟩ ↦ by
              ext; exact (hinl x (by simpa using hxU)).choose_spec.symm
            right_inv := fun ⟨v, hv⟩ ↦ by
              ext
              apply Sum.inl_injective
              exact (hinl (Sum.inl v) (by simpa [U₁] using hv)).choose_spec.symm
            map_rel_iff' := by
              rintro ⟨a, ha⟩ ⟨b, hb⟩
              have ha' := (hinl a (by simpa using ha)).choose_spec
              have hb' := (hinl b (by simpa using hb)).choose_spec
              simp only [induce_adj, Equiv.coe_fn_mk]
              conv_rhs => rw [ha', hb', sum_adj_inl] }
        exact (Iso.connected_iff e).mp hU
      · rw [← hmap, Finset.sum_map]
        rfl
    | inr w₀ =>
      have hinr : ∀ y ∈ U, ∃ w : W, y = Sum.inr w := by
        intro y hy
        have hreach := (hU.preconnected ⟨Sum.inr w₀, hx⟩ ⟨y, hy⟩).map
          (Embedding.induce (U : Set (V ⊕ W))).toHom
        cases y with
        | inl v => exact False.elim (not_reachable_sum_inl_inr v w₀ hreach.symm)
        | inr w => exact ⟨w, rfl⟩
      let U₂ : Finset W := U.preimage Sum.inr Sum.inr_injective.injOn
      have hmap : U₂.map ⟨Sum.inr, Sum.inr_injective⟩ = U := by
        ext x
        simp only [Finset.mem_map, Finset.mem_preimage, Function.Embedding.coeFn_mk, U₂]
        constructor
        · rintro ⟨w, hw, rfl⟩; exact hw
        · intro hxU
          obtain ⟨w, rfl⟩ := hinr x hxU
          exact ⟨w, hxU, rfl⟩
      refine Or.inr ⟨U₂, ?_, ?_⟩
      · have e : (G ⊕g H).induce (U : Set (V ⊕ W)) ≃g H.induce (U₂ : Set W) :=
          { toFun := fun ⟨x, hxU⟩ ↦
              ⟨(hinr x (by simpa using hxU)).choose, by
                have hc := (hinr x (by simpa using hxU)).choose_spec
                simpa [U₂, ← hc] using hxU⟩
            invFun := fun ⟨w, hw⟩ ↦
              ⟨Sum.inr w, by simpa [U₂] using hw⟩
            left_inv := fun ⟨x, hxU⟩ ↦ by
              ext; exact (hinr x (by simpa using hxU)).choose_spec.symm
            right_inv := fun ⟨w, hw⟩ ↦ by
              ext
              apply Sum.inr_injective
              exact (hinr (Sum.inr w) (by simpa [U₂] using hw)).choose_spec.symm
            map_rel_iff' := by
              rintro ⟨a, ha⟩ ⟨b, hb⟩
              have ha' := (hinr a (by simpa using ha)).choose_spec
              have hb' := (hinr b (by simpa using hb)).choose_spec
              simp only [induce_adj, Equiv.coe_fn_mk]
              conv_rhs => rw [ha', hb', sum_adj_inr] }
        exact (Iso.connected_iff e).mp hU
      · rw [← hmap, Finset.sum_map]
        rfl
  · rintro (hs | hs)
    · have hc : c = Sum.elim c d ∘ Embedding.sumInl (G := G) (H := H) := rfl
      rw [hc] at hs
      exact connectedSubgraphSums_subset_of_copy (Embedding.sumInl (G := G) (H := H)).toCopy _ hs
    · have hd : d = Sum.elim c d ∘ Embedding.sumInr (G := G) (H := H) := rfl
      rw [hd] at hs
      exact connectedSubgraphSums_subset_of_copy (Embedding.sumInr (G := G) (H := H)).toCopy _ hs

/-- Taking the disjoint union of two identical copies of `(G, c)` preserves `connectedSubgraphSums`.
-/
theorem connectedSubgraphSums_sum_self (G : SimpleGraph V) (c : V → ℕ+) :
    connectedSubgraphSums (G ⊕g G) (Sum.elim c c) = connectedSubgraphSums G c := by
  simp

end ConnectedSubgraphSums

section SpernerBound

variable {V : Type*} [Fintype V] [Nonempty V] (G : SimpleGraph V) (c : V → ℕ+)

/-- In any set `I` of natural numbers of diameter strictly less than `min_v c(v)`, the family of
nonempty connected induced vertex subsets whose weight sum lies in `I` has cardinality at most
`n.choose (n / 2)` by Sperner's theorem (the multiset bound). -/
theorem ncard_connected_sum_mem_le_choose {I : Set ℕ}
    (hI : ∀ ⦃x y⦄, x ∈ I → y ∈ I →
      x < y + Finset.univ.inf' Finset.univ_nonempty (fun v ↦ (c v : ℕ))) :
    Set.ncard {U : Finset V | (G.induce (U : Set V)).Connected ∧ (∑ v ∈ U, (c v : ℕ)) ∈ I} ≤
      (Fintype.card V).choose (Fintype.card V / 2) := by
  classical
  let m := Finset.univ.inf' Finset.univ_nonempty (fun v ↦ (c v : ℕ))
  let 𝒜 : Finset (Finset V) :=
    Finset.univ.filter fun U ↦ (G.induce (U : Set V)).Connected ∧ (∑ v ∈ U, (c v : ℕ)) ∈ I
  have hAnti : IsAntichain (· ⊆ ·) (𝒜 : Set (Finset V)) := by
    intro U₁ hU₁ U₂ hU₂ hne hsub
    simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, 𝒜] at hU₁ hU₂
    have hnot : ¬ U₂ ⊆ U₁ := fun h ↦ hne (hsub.antisymm h)
    obtain ⟨v, hv⟩ := Finset.sdiff_nonempty.mpr hnot
    have hm : m ≤ (c v : ℕ) := Finset.inf'_le (fun u ↦ (c u : ℕ)) (Finset.mem_univ v)
    have hsplit : ∑ u ∈ U₂, (c u : ℕ) =
        ∑ u ∈ U₁, (c u : ℕ) + ∑ u ∈ U₂ \ U₁, (c u : ℕ) := by
      rw [← Finset.sum_union Finset.disjoint_sdiff, Finset.union_sdiff_of_subset hsub]
    have hge : ∑ u ∈ U₁, (c u : ℕ) + m ≤ ∑ u ∈ U₂, (c u : ℕ) := by
      have hv_le : (c v : ℕ) ≤ ∑ u ∈ U₂ \ U₁, (c u : ℕ) :=
        Finset.single_le_sum (f := fun u ↦ (c u : ℕ)) (fun _ _ ↦ Nat.zero_le _) hv
      omega
    exact absurd (hI hU₂.2 hU₁.2) (not_lt_of_ge hge)
  have hsperner := hAnti.sperner
  have hcoe : (𝒜 : Set (Finset V)) =
      {U : Finset V | (G.induce (U : Set V)).Connected ∧ (∑ v ∈ U, (c v : ℕ)) ∈ I} := by
    ext U
    simp [𝒜]
  rw [← hcoe, Set.ncard_coe_finset]
  exact hsperner

/-- In any half-open interval `[a, a + min_v c(v))`, at most `n.choose (n / 2)` connected induced
subsets have their weight sum in the interval. -/
theorem ncard_connected_sum_mem_Ico_le_choose (a : ℕ) :
    Set.ncard
      {U : Finset V | (G.induce (U : Set V)).Connected ∧
        (∑ v ∈ U, (c v : ℕ)) ∈
          Set.Ico a (a + Finset.univ.inf' Finset.univ_nonempty (fun v ↦ (c v : ℕ)))} ≤
      (Fintype.card V).choose (Fintype.card V / 2) := by
  refine ncard_connected_sum_mem_le_choose G c fun x y hx hy ↦ ?_
  have hx' : x < a + Finset.univ.inf' Finset.univ_nonempty (fun v ↦ (c v : ℕ)) := hx.2
  have hy' : a ≤ y := hy.1
  omega

/-- No more than `n.choose (n / 2)` distinct values of `connectedSubgraphSums G c` can lie in a
set of natural numbers of diameter strictly less than `min_v c(v)`. -/
theorem ncard_connectedSubgraphSums_inter_le_choose {I : Set ℕ}
    (hI : ∀ ⦃x y⦄, x ∈ I → y ∈ I →
      x < y + Finset.univ.inf' Finset.univ_nonempty (fun v ↦ (c v : ℕ))) :
    Set.ncard (connectedSubgraphSums G c ∩ I) ≤ (Fintype.card V).choose (Fintype.card V / 2) := by
  let S : Set (Finset V) :=
    {U : Finset V | (G.induce (U : Set V)).Connected ∧ (∑ v ∈ U, (c v : ℕ)) ∈ I}
  have himg : (fun U : Finset V ↦ ∑ v ∈ U, (c v : ℕ)) '' S = connectedSubgraphSums G c ∩ I := by
    ext s
    simp only [Set.mem_image, Set.mem_inter_iff, mem_connectedSubgraphSums_iff, Set.mem_ofPred_eq,
      S]
    constructor
    · rintro ⟨U, ⟨hU, hUI⟩, rfl⟩
      exact ⟨⟨U, hU, rfl⟩, hUI⟩
    · rintro ⟨⟨U, hU, rfl⟩, hsI⟩
      exact ⟨U, ⟨hU, hsI⟩, rfl⟩
  rw [← himg]
  exact (Set.ncard_image_le S.toFinite).trans (ncard_connected_sum_mem_le_choose G c hI)

/-- No more than `n.choose (n / 2)` distinct values of `connectedSubgraphSums G c` can lie in any
half-open interval `[a, a + min_v c(v))`. -/
theorem ncard_connectedSubgraphSums_inter_Ico_le_choose (a : ℕ) :
    Set.ncard
      (connectedSubgraphSums G c ∩
        Set.Ico a (a + Finset.univ.inf' Finset.univ_nonempty (fun v ↦ (c v : ℕ)))) ≤
      (Fintype.card V).choose (Fintype.card V / 2) := by
  refine ncard_connectedSubgraphSums_inter_le_choose G c fun x y hx hy ↦ ?_
  have hx' : x < a + Finset.univ.inf' Finset.univ_nonempty (fun v ↦ (c v : ℕ)) := hx.2
  have hy' : a ≤ y := hy.1
  omega

end SpernerBound

section SubgraphSumCollections

variable {V : Type*} {W : Type*} [Fintype V] [Fintype W] {G : SimpleGraph V} {H : SimpleGraph W}

/-- The family `S(G; N)` of all connected subgraph sum sets `connectedSubgraphSums G c` arising
from positive integer vertex weightings `c : V → ℕ+` of total weight `N`. -/
def subgraphSumCollections (G : SimpleGraph V) (N : ℕ) : Set (Set ℕ) :=
  {S | ∃ c : V → ℕ+, ∑ v : V, (c v : ℕ) = N ∧ connectedSubgraphSums G c = S}

/-- Definitional unfolding of `subgraphSumCollections`. -/
theorem subgraphSumCollections_def (G : SimpleGraph V) (N : ℕ) :
    subgraphSumCollections G N =
      {S | ∃ c : V → ℕ+, ∑ v : V, (c v : ℕ) = N ∧ connectedSubgraphSums G c = S} := by
  rfl

/-- Membership characterization for `subgraphSumCollections`. -/
@[simp, grind =]
theorem mem_subgraphSumCollections_iff {G : SimpleGraph V} {N : ℕ} {S : Set ℕ} :
    S ∈ subgraphSumCollections G N ↔
      ∃ c : V → ℕ+, ∑ v : V, (c v : ℕ) = N ∧ connectedSubgraphSums G c = S := by
  rfl

/-- Isomorphic graphs have the same family `subgraphSumCollections G N`. -/
theorem subgraphSumCollections_eq_of_iso (e : H ≃g G) (N : ℕ) :
    subgraphSumCollections H N = subgraphSumCollections G N := by
  ext S
  simp only [mem_subgraphSumCollections_iff]
  constructor
  · rintro ⟨c, hsum, rfl⟩
    refine ⟨c ∘ e.symm, ?_, ?_⟩
    · rw [← hsum]
      exact e.symm.toEquiv.sum_comp (fun w ↦ (c w : ℕ))
    · exact connectedSubgraphSums_eq_of_iso e.symm c
  · rintro ⟨c, hsum, rfl⟩
    refine ⟨c ∘ e, ?_, connectedSubgraphSums_eq_of_iso e c⟩
    rw [← hsum]
    exact e.toEquiv.sum_comp (fun v ↦ (c v : ℕ))

end SubgraphSumCollections

section SSD

variable {V : Type*} {W : Type*} {G : SimpleGraph V} {H : SimpleGraph W}

/-- A positive integer vertex weighting `c : V → ℕ+` is *subgraph sumset-distinct* (SSD) for `G`
if distinct nonempty finite connected induced subgraphs of `G` have distinct weight sums. -/
def IsSSD (G : SimpleGraph V) (c : V → ℕ+) : Prop :=
  ∀ ⦃U₁ U₂ : Finset V⦄, (G.induce (U₁ : Set V)).Connected →
    (G.induce (U₂ : Set V)).Connected →
    ∑ v ∈ U₁, (c v : ℕ) = ∑ v ∈ U₂, (c v : ℕ) → U₁ = U₂

/-- Definitional unfolding of `IsSSD`. -/
theorem isSSD_def (G : SimpleGraph V) (c : V → ℕ+) :
    IsSSD G c =
      (∀ ⦃U₁ U₂ : Finset V⦄, (G.induce (U₁ : Set V)).Connected →
        (G.induce (U₂ : Set V)).Connected →
        ∑ v ∈ U₁, (c v : ℕ) = ∑ v ∈ U₂, (c v : ℕ) → U₁ = U₂) := by
  rfl

/-- Characterization of `IsSSD` as injectivity of the weight sum on nonempty finite connected
induced subgraphs. -/
@[simp, grind =]
theorem isSSD_iff {G : SimpleGraph V} {c : V → ℕ+} :
    IsSSD G c ↔
      ∀ ⦃U₁ U₂ : Finset V⦄, (G.induce (U₁ : Set V)).Connected →
        (G.induce (U₂ : Set V)).Connected →
        ∑ v ∈ U₁, (c v : ℕ) = ∑ v ∈ U₂, (c v : ℕ) → U₁ = U₂ := by
  rfl

/-- An SSD assignment restricts to a subgraph on the same vertex type. -/
theorem IsSSD.mono {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) {c : V → ℕ+} (hc : IsSSD G₂ c) :
    IsSSD G₁ c :=
  fun _ _ h₁ h₂ hsum ↦ hc (h₁.mono (fun _ _ hadj ↦ hle hadj))
    (h₂.mono (fun _ _ hadj ↦ hle hadj)) hsum

/-- An SSD assignment pulls back along any graph copy `f : H.Copy G`. -/
theorem isSSD_comp_of_copy (f : H.Copy G) {c : V → ℕ+} (hc : IsSSD G c) : IsSSD H (c ∘ f) := by
  intro U₁ U₂ h₁ h₂ hsum
  have hmap (U : Finset W) (hU : (H.induce (U : Set W)).Connected) :
      (G.induce ((U.map f.toEmbedding : Finset V) : Set V)).Connected := by
    let hm : H.induce (U : Set W) →g G.induce ((U.map f.toEmbedding : Finset V) : Set V) :=
      { toFun := fun ⟨w, hw⟩ ↦ ⟨f w, by simpa using ⟨w, hw, rfl⟩⟩
        map_rel' := fun hadj ↦ f.toHom.map_adj hadj }
    refine hU.map hm ?_
    rintro ⟨v, hv⟩
    rcases Finset.mem_map.mp (by simpa using hv) with ⟨w, hw, rfl⟩
    exact ⟨⟨w, hw⟩, Subtype.ext rfl⟩
  have hsum' : ∑ v ∈ U₁.map f.toEmbedding, (c v : ℕ) =
      ∑ v ∈ U₂.map f.toEmbedding, (c v : ℕ) := by
    rw [Finset.sum_map, Finset.sum_map]
    exact hsum
  exact Finset.map_injective f.toEmbedding (hc (hmap U₁ h₁) (hmap U₂ h₂) hsum')

/-- A graph isomorphism preserves SSD assignments. -/
theorem isSSD_comp_iff_of_iso (e : H ≃g G) {c : V → ℕ+} : IsSSD H (c ∘ e) ↔ IsSSD G c := by
  refine ⟨fun h ↦ ?_, fun h ↦ isSSD_comp_of_copy e.toCopy h⟩
  simpa [Function.comp_def] using isSSD_comp_of_copy e.symm.toCopy h

/-- Characterization of `IsSSD G c` using Mathlib's `SimpleGraph.Subgraph` and
`Subgraph.IsInduced`. -/
theorem isSSD_iff_subgraph (G : SimpleGraph V) (c : V → ℕ+) :
    IsSSD G c ↔
      ∀ ⦃K₁ K₂ : G.Subgraph⦄ ⦃U₁ U₂ : Finset V⦄,
        K₁.Connected → K₂.Connected → K₁.IsInduced → K₂.IsInduced →
        K₁.verts = (U₁ : Set V) → K₂.verts = (U₂ : Set V) →
        ∑ v ∈ U₁, (c v : ℕ) = ∑ v ∈ U₂, (c v : ℕ) → K₁ = K₂ := by
  constructor
  · intro hc K₁ K₂ U₁ U₂ hK₁ hK₂ hi₁ hi₂ hU₁ hU₂ hsum
    have hc₁ : (G.induce (U₁ : Set V)).Connected := by
      rw [← hU₁]
      exact hK₁.induce_verts
    have hc₂ : (G.induce (U₂ : Set V)).Connected := by
      rw [← hU₂]
      exact hK₂.induce_verts
    have hverts : U₁ = U₂ := hc hc₁ hc₂ hsum
    have hset : K₁.verts = K₂.verts := by rw [hU₁, hU₂, hverts]
    rw [← hi₁.induce_top_verts, ← hi₂.induce_top_verts, hset]
  · intro h U₁ U₂ h₁ h₂ hsum
    let K₁ : G.Subgraph := (⊤ : G.Subgraph).induce (U₁ : Set V)
    let K₂ : G.Subgraph := (⊤ : G.Subgraph).induce (U₂ : Set V)
    have hK₁ : K₁.Connected := connected_induce_iff.mp h₁
    have hK₂ : K₂.Connected := connected_induce_iff.mp h₂
    have hi₁ : K₁.IsInduced := (Subgraph.isInduced_iff_exists_eq_induce_top _).mpr ⟨_, rfl⟩
    have hi₂ : K₂.IsInduced := (Subgraph.isInduced_iff_exists_eq_induce_top _).mpr ⟨_, rfl⟩
    have hKeq := h hK₁ hK₂ hi₁ hi₂ rfl rfl hsum
    have hv : K₁.verts = K₂.verts := congrArg Subgraph.verts hKeq
    exact Finset.coe_injective hv

private lemma powersOfTwo_isSSD {n : ℕ} (G : SimpleGraph V) (e : V ≃ Fin n) :
    IsSSD G (fun v ↦ ⟨2 ^ (e v).val, Nat.pow_pos (by decide)⟩) := by
  intro U₁ U₂ _ _ hsum
  let g : Fin n ↪ ℕ := ⟨Fin.val, Fin.val_injective⟩
  have hpow : ∑ i ∈ (U₁.map e.toEmbedding).map g, 2 ^ i =
      ∑ i ∈ (U₂.map e.toEmbedding).map g, 2 ^ i := by
    rw [Finset.sum_map, Finset.sum_map, Finset.sum_map, Finset.sum_map]
    exact hsum
  have heq : (U₁.map e.toEmbedding).map g = (U₂.map e.toEmbedding).map g :=
    Finset.geomSum_injective (by decide) hpow
  exact Finset.map_injective e.toEmbedding (Finset.map_injective g heq)

/-- Every finite simple graph admits an SSD assignment, given by powers of two along any
enumeration of the vertex set. -/
theorem exists_isSSD [Finite V] (G : SimpleGraph V) : ∃ c : V → ℕ+, IsSSD G c := by
  have : Fintype V := Fintype.ofFinite V
  exact ⟨_, powersOfTwo_isSSD G (Fintype.equivFin V)⟩

/-- The minimum total weight `M(G)` among all SSD assignments for a finite simple graph `G`. -/
noncomputable def minSSDTotal [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {N | ∃ c : V → ℕ+, IsSSD G c ∧ ∑ v : V, (c v : ℕ) = N}

/-- The minimum maximum vertex weight `m(G)` among all SSD assignments for a finite simple graph
`G`. -/
noncomputable def minSSDMax [Fintype V] (G : SimpleGraph V) : ℕ :=
  sInf {M | ∃ c : V → ℕ+, IsSSD G c ∧ Finset.univ.sup (fun v ↦ (c v : ℕ)) = M}

/-- Definitional unfolding of `minSSDTotal`. -/
theorem minSSDTotal_def [Fintype V] (G : SimpleGraph V) :
    minSSDTotal G = sInf {N | ∃ c : V → ℕ+, IsSSD G c ∧ ∑ v : V, (c v : ℕ) = N} := by
  rfl

/-- Definitional unfolding of `minSSDMax`. -/
theorem minSSDMax_def [Fintype V] (G : SimpleGraph V) :
    minSSDMax G = sInf {M | ∃ c : V → ℕ+, IsSSD G c ∧ Finset.univ.sup (fun v ↦ (c v : ℕ)) = M} := by
  rfl

/-- Every finite graph has an SSD assignment attaining `minSSDTotal G`. -/
theorem exists_isSSD_sum_eq_minSSDTotal [Fintype V] (G : SimpleGraph V) :
    ∃ c : V → ℕ+, IsSSD G c ∧ ∑ v : V, (c v : ℕ) = minSSDTotal G := by
  obtain ⟨c₀, hc₀⟩ := exists_isSSD G
  exact Nat.sInf_mem (s := {N | ∃ c : V → ℕ+, IsSSD G c ∧ ∑ v : V, (c v : ℕ) = N})
    ⟨_, c₀, hc₀, rfl⟩

/-- Every finite graph has an SSD assignment attaining `minSSDMax G`. -/
theorem exists_isSSD_sup_eq_minSSDMax [Fintype V] (G : SimpleGraph V) :
    ∃ c : V → ℕ+, IsSSD G c ∧ Finset.univ.sup (fun v ↦ (c v : ℕ)) = minSSDMax G := by
  obtain ⟨c₀, hc₀⟩ := exists_isSSD G
  exact Nat.sInf_mem
    (s := {M | ∃ c : V → ℕ+, IsSSD G c ∧ Finset.univ.sup (fun v ↦ (c v : ℕ)) = M})
    ⟨_, c₀, hc₀, rfl⟩

/-- Any SSD assignment `c` satisfies `minSSDTotal G ≤ ∑ v, (c v : ℕ)`. -/
theorem IsSSD.minSSDTotal_le [Fintype V] {c : V → ℕ+} (hc : IsSSD G c) :
    minSSDTotal G ≤ ∑ v : V, (c v : ℕ) :=
  Nat.sInf_le ⟨c, hc, rfl⟩

/-- Any SSD assignment `c` satisfies `minSSDMax G ≤ Finset.univ.sup (fun v ↦ (c v : ℕ))`. -/
theorem IsSSD.minSSDMax_le [Fintype V] {c : V → ℕ+} (hc : IsSSD G c) :
    minSSDMax G ≤ Finset.univ.sup (fun v ↦ (c v : ℕ)) :=
  Nat.sInf_le ⟨c, hc, rfl⟩

/-- If an SSD assignment `c` has every vertex weight at most `M`, then `minSSDMax G ≤ M`. -/
theorem IsSSD.minSSDMax_le_of_forall_le [Fintype V] {c : V → ℕ+} (hc : IsSSD G c) {M : ℕ}
    (hM : ∀ v : V, (c v : ℕ) ≤ M) : minSSDMax G ≤ M :=
  hc.minSSDMax_le.trans (Finset.sup_le fun v _ ↦ hM v)

/-- If every SSD assignment on `G` has total weight at least `N`, then `N ≤ minSSDTotal G`. -/
theorem le_minSSDTotal_of_forall [Fintype V] {N : ℕ}
    (h : ∀ c : V → ℕ+, IsSSD G c → N ≤ ∑ v : V, (c v : ℕ)) : N ≤ minSSDTotal G := by
  obtain ⟨c, hc, hsum⟩ := exists_isSSD_sum_eq_minSSDTotal G
  exact hsum ▸ h c hc

/-- If every SSD assignment on `G` has maximum weight at least `M`, then `M ≤ minSSDMax G`. -/
theorem le_minSSDMax_of_forall [Fintype V] {M : ℕ}
    (h : ∀ c : V → ℕ+, IsSSD G c → M ≤ Finset.univ.sup (fun v ↦ (c v : ℕ))) :
    M ≤ minSSDMax G := by
  obtain ⟨c, hc, hsup⟩ := exists_isSSD_sup_eq_minSSDMax G
  exact hsup ▸ h c hc

/-- On a nonempty finite graph, `0 < minSSDMax G`. -/
theorem minSSDMax_pos [Fintype V] [Nonempty V] (G : SimpleGraph V) : 0 < minSSDMax G := by
  obtain ⟨c, -, hsup⟩ := exists_isSSD_sup_eq_minSSDMax G
  obtain ⟨v⟩ := ‹Nonempty V›
  rw [← hsup]
  have hv : (c v : ℕ) ≤ Finset.univ.sup (fun u ↦ (c u : ℕ)) :=
    Finset.le_sup (f := fun u ↦ (c u : ℕ)) (Finset.mem_univ v)
  exact lt_of_lt_of_le (c v).pos hv

/-- On any finite graph, `minSSDMax G ≤ minSSDTotal G`. -/
theorem minSSDMax_le_minSSDTotal [Fintype V] (G : SimpleGraph V) :
    minSSDMax G ≤ minSSDTotal G := by
  obtain ⟨c, hc, hsum⟩ := exists_isSSD_sum_eq_minSSDTotal G
  refine hc.minSSDMax_le_of_forall_le fun v ↦ ?_
  rw [← hsum]
  exact Finset.single_le_sum (f := fun u ↦ (c u : ℕ)) (fun _ _ ↦ Nat.zero_le _) (Finset.mem_univ v)

/-- Along any copy `f : H.Copy G`, `minSSDTotal H ≤ minSSDTotal G`. -/
theorem minSSDTotal_le_of_copy [Fintype V] [Fintype W] (f : H.Copy G) :
    minSSDTotal H ≤ minSSDTotal G := by
  obtain ⟨c, hc, hsum⟩ := exists_isSSD_sum_eq_minSSDTotal G
  refine (isSSD_comp_of_copy f hc).minSSDTotal_le.trans ?_
  change ∑ w : W, (c (f.toEmbedding w) : ℕ) ≤ minSSDTotal G
  rw [← hsum, ← Finset.sum_map Finset.univ f.toEmbedding (fun v ↦ (c v : ℕ))]
  exact Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)

/-- Along any copy `f : H.Copy G`, `minSSDMax H ≤ minSSDMax G`. -/
theorem minSSDMax_le_of_copy [Fintype V] [Fintype W] (f : H.Copy G) :
    minSSDMax H ≤ minSSDMax G := by
  obtain ⟨c, hc, hsup⟩ := exists_isSSD_sup_eq_minSSDMax G
  refine (isSSD_comp_of_copy f hc).minSSDMax_le.trans ?_
  rw [← hsup]
  exact Finset.sup_le fun w _ ↦ Finset.le_sup (f := fun v ↦ (c v : ℕ)) (Finset.mem_univ (f w))

/-- If `H ⊑ G`, then `minSSDTotal H ≤ minSSDTotal G`. -/
theorem minSSDTotal_le_of_isContained [Fintype V] [Fintype W] (h : H ⊑ G) :
    minSSDTotal H ≤ minSSDTotal G :=
  let ⟨f⟩ := h
  minSSDTotal_le_of_copy f

/-- If `H ⊑ G`, then `minSSDMax H ≤ minSSDMax G`. -/
theorem minSSDMax_le_of_isContained [Fintype V] [Fintype W] (h : H ⊑ G) :
    minSSDMax H ≤ minSSDMax G :=
  let ⟨f⟩ := h
  minSSDMax_le_of_copy f

/-- Monotonicity of `minSSDTotal` with respect to `≤` on a fixed finite vertex type. -/
theorem minSSDTotal_mono [Fintype V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    minSSDTotal G₁ ≤ minSSDTotal G₂ :=
  minSSDTotal_le_of_isContained (IsContained.of_le hle)

/-- Monotonicity of `minSSDMax` with respect to `≤` on a fixed finite vertex type. -/
theorem minSSDMax_mono [Fintype V] {G₁ G₂ : SimpleGraph V} (hle : G₁ ≤ G₂) :
    minSSDMax G₁ ≤ minSSDMax G₂ :=
  minSSDMax_le_of_isContained (IsContained.of_le hle)

/-- Graph isomorphisms preserve `minSSDTotal`. -/
theorem minSSDTotal_eq_of_iso [Fintype V] [Fintype W] (e : H ≃g G) :
    minSSDTotal H = minSSDTotal G :=
  le_antisymm (minSSDTotal_le_of_isContained e.isContained)
    (minSSDTotal_le_of_isContained e.isContained')

/-- Graph isomorphisms preserve `minSSDMax`. -/
theorem minSSDMax_eq_of_iso [Fintype V] [Fintype W] (e : H ≃g G) :
    minSSDMax H = minSSDMax G :=
  le_antisymm (minSSDMax_le_of_isContained e.isContained)
    (minSSDMax_le_of_isContained e.isContained')

/-- For the complete graph on `n` vertices, `minSSDTotal (⊤ : SimpleGraph V) = 2 ^ n - 1`. -/
theorem minSSDTotal_top (V : Type*) [Fintype V] :
    minSSDTotal (⊤ : SimpleGraph V) = 2 ^ Fintype.card V - 1 := by
  classical
  let e := Fintype.equivFin V
  refine le_antisymm ?_ ?_
  · let c : V → ℕ+ := fun v ↦ ⟨2 ^ (e v).val, Nat.pow_pos (by decide)⟩
    have hc : IsSSD (⊤ : SimpleGraph V) c := powersOfTwo_isSSD ⊤ e
    have hsum : ∑ v : V, (c v : ℕ) = 2 ^ Fintype.card V - 1 := by
      have hs : ∑ v : V, (c v : ℕ) = ∑ i ∈ Finset.range (Fintype.card V), 2 ^ i := by
        rw [show (∑ v : V, (c v : ℕ)) = ∑ i : Fin (Fintype.card V), 2 ^ i.val from
          e.sum_comp (fun i : Fin (Fintype.card V) ↦ 2 ^ i.val), Fin.sum_univ_eq_sum_range]
      have hgeom := geom_sum_mul_add (1 : ℕ) (Fintype.card V)
      simp only [one_add_one_eq_two, mul_one] at hgeom
      omega
    exact hsum ▸ hc.minSSDTotal_le
  · refine le_minSSDTotal_of_forall fun c hc ↦ ?_
    let S := ∑ v : V, (c v : ℕ)
    let P : Finset (Finset V) := Finset.univ.filter Finset.Nonempty
    have hinj : (P : Set (Finset V)).InjOn (fun U ↦ ∑ v ∈ U, (c v : ℕ)) := by
      intro U₁ hU₁ U₂ hU₂ hsum
      simp only [Finset.coe_filter, Finset.mem_univ, true_and, Set.mem_ofPred_eq, P] at hU₁ hU₂
      have hconn (U : Finset V) (hU : U.Nonempty) :
          ((⊤ : SimpleGraph V).induce (U : Set V)).Connected := by
        have : Nonempty (U : Set V) := hU.coe_sort
        have htop : (⊤ : SimpleGraph V).induce (U : Set V) = ⊤ := by ext ⟨a, _⟩ ⟨b, _⟩; simp
        exact htop ▸ connected_top
      exact hc (hconn U₁ hU₁) (hconn U₂ hU₂) hsum
    have himg : P.image (fun U ↦ ∑ v ∈ U, (c v : ℕ)) ⊆ Finset.Icc 1 S := by
      intro x hx
      rcases Finset.mem_image.mp hx with ⟨U, hU, rfl⟩
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, P] at hU
      obtain ⟨v, hv⟩ := hU
      rw [Finset.mem_Icc]
      have hv_le : (c v : ℕ) ≤ ∑ u ∈ U, (c u : ℕ) :=
        Finset.single_le_sum (f := fun u ↦ (c u : ℕ)) (fun _ _ ↦ Nat.zero_le _) hv
      exact ⟨le_trans (c v).pos hv_le,
        Finset.sum_le_univ_sum_of_nonneg (fun _ ↦ Nat.zero_le _)⟩
    have hcard : P.card ≤ S := by
      simpa [Finset.card_image_of_injOn hinj, Nat.card_Icc] using Finset.card_le_card himg
    have hP : P.card = 2 ^ Fintype.card V - 1 := by
      have hdisj : insert (∅ : Finset V) P = Finset.univ := by
        ext U
        by_cases hU : U = ∅ <;> simp [P, hU, Finset.nonempty_iff_ne_empty]
      have hnot : (∅ : Finset V) ∉ P := by simp [P]
      have hadd := Finset.card_insert_of_notMem hnot
      rw [hdisj, Finset.card_univ, Fintype.card_finset, Fintype.card_eq_nat_card,
        Nat.card_eq_fintype_card] at hadd
      omega
    exact hP ▸ hcard

end SSD

end Papers.arxiv_2507_10114
