module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Shamil Asgarli, Sara Krehbiel, Simon
   MacLean, "Bell coloring graphs: realizability and reconstruction", arXiv:2512.10177 (v1),
   https://arxiv.org/abs/2512.10177. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/
public import Mathlib.Combinatorics.SimpleGraph.DegreeSum
public import Mathlib.Data.Set.Card
public import Papers.arxiv_2512_10177.Defs
import Papers.arxiv_2512_10177.DoubleEdgesAndExamples

/-!
# Totally-Doubled Partitions and Max-Degree Automorphisms in Bell Multigraphs

This module formalizes Section 6.1 (`sec:reconstruction-multigraph`, `bell-graph.tex:1643-1763`)
of `arXiv:2512.10177v1`: `singletonPartition` (`Q`), `IsTotallyDoubled` (`𝒟(G)`),
`encard_part_le_two_of_isTotallyDoubled` (`lem:D-max-two`), `AreDominatingTwins` and
`areDominatingTwins_of_max_degree_isTotallyDoubled` (`lem:pair-dominating-twins-max`), and
`exists_bellMultigraph_aut_apply_eq_singletonPartition` (`lem:involution-max-degree`).
All results are proved under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2512_10177

open SimpleGraph

/-! ### Internal Multiset, Cardinality, and Double-Edge Helpers -/

private theorem partOf_encard_le_two_of_double_edge {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {a b : V} {P Q : StablePartition G k} (ha : AdjAt G k a P Q) (hb : AdjAt G k b P Q)
    (hab : a ≠ b) : (P.partOf a).encard ≤ 2 ∧ (Q.partOf a).encard ≤ 2 := by
  obtain ⟨_, _, _, _, _, _, hd⟩ := adjAt_double_edge_decomp ha hb hab
  have hle : ({a, b} : Set V).encard ≤ 2 :=
    (Set.encard_insert_le {b} a).trans (by rw [Set.encard_singleton]; rfl)
  rcases hd with ⟨hP, hQ⟩ | ⟨hQ, hP⟩
  · have hpP := P.partOf_eq_of_mem (hP ▸ Multiset.mem_cons_self _ _) (Set.mem_insert a {b})
    have hpQ := Q.partOf_eq_of_mem (hQ ▸ Multiset.mem_cons_self _ _) rfl
    exact ⟨hpP ▸ hle, hpQ ▸ by simp⟩
  · have hpP := P.partOf_eq_of_mem (hP ▸ Multiset.mem_cons_self _ _) rfl
    have hpQ := Q.partOf_eq_of_mem (hQ ▸ Multiset.mem_cons_self _ _) (Set.mem_insert a {b})
    exact ⟨hpP ▸ by simp, hpQ ▸ hle⟩

private theorem eraseVertex_eq_iff_forall_ne {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P Q : StablePartition G k} {x : V} :
    P.eraseVertex x = Q.eraseVertex x ↔
      ∀ u : V, u ≠ x → P.partOf u \ {x} = Q.partOf u \ {x} := by
  classical
  refine ⟨fun h u hux ↦ StablePartition.partOf_sdiff_singleton_eq_of_eraseVertex_eq h hux, ?_⟩
  intro hne
  have hnodup : ∀ S : StablePartition G k, ((S.eraseVertex x).filter Set.Nonempty).Nodup :=
    fun S ↦ Multiset.nodup_iff_count_le_one.mpr fun s ↦ by
      by_cases hs : s ∈ (S.eraseVertex x).filter Set.Nonempty
      · obtain ⟨hs_mem, u, hux⟩ := Multiset.mem_filter.mp hs
        obtain ⟨t, ht, rfl⟩ := Multiset.mem_map.mp (S.eraseVertex_def x ▸ hs_mem)
        obtain ⟨R, hS, _, hR⟩ := S.exists_cons_of_mem_nonempty ht ⟨u, hux.1⟩
        have hSparts : S.parts = t ::ₘ R := hS
        have her : S.eraseVertex x = (t \ {x}) ::ₘ R.map (· \ {x}) := by
          rw [StablePartition.eraseVertex_def, hSparts, Multiset.map_cons]
        have hnotmem : t \ {x} ∉ R.map (· \ {x}) := by
          rintro hmem; obtain ⟨r, hr, hreq⟩ := Multiset.mem_map.mp hmem
          have hd := disjoint_self.mp (hreq ▸ Disjoint.mono Set.sdiff_subset Set.sdiff_subset
            (hR r hr))
          exact (Set.Nonempty.ne_empty ⟨u, hux⟩) hd
        rw [Multiset.count_filter_of_pos ⟨u, hux⟩, her, Multiset.count_cons_self,
          Multiset.count_eq_zero.mpr hnotmem]
      · simp [Multiset.count_eq_zero.mpr hs]
  have hmem : ∀ (S : StablePartition G k) (s : Set V),
      s ∈ (S.eraseVertex x).filter Set.Nonempty ↔ ∃ u : V, u ≠ x ∧ S.partOf u \ {x} = s :=
    fun S s ↦ by
      rw [Multiset.mem_filter, S.eraseVertex_def, Multiset.mem_map]
      constructor
      · rintro ⟨⟨t, ht, hts⟩, u, hu⟩
        have hu' : u ∈ t \ {x} := hts ▸ hu
        exact ⟨u, hu'.2, by rw [S.partOf_eq_of_mem ht hu'.1, hts]⟩
      · rintro ⟨u, hux, hus⟩
        exact ⟨⟨S.partOf u, S.partOf_mem u, hus⟩, u, hus ▸ ⟨S.mem_partOf_self u, hux⟩⟩
  have hfilt : (P.eraseVertex x).filter Set.Nonempty = (Q.eraseVertex x).filter Set.Nonempty :=
    (Multiset.Nodup.ext (hnodup P) (hnodup Q)).mpr fun s ↦ by
      simp only [hmem]
      exact ⟨fun ⟨u, hux, hu⟩ ↦ ⟨u, hux, (hne u hux).symm.trans hu⟩,
        fun ⟨u, hux, hu⟩ ↦ ⟨u, hux, (hne u hux).trans hu⟩⟩
  have hempty : ∀ S : StablePartition G k,
      (S.eraseVertex x).filter (fun s : Set V ↦ ¬ s.Nonempty) =
        Multiset.replicate (k - ((S.eraseVertex x).filter Set.Nonempty).card) ∅ := fun S ↦ by
    have hc := congr_arg Multiset.card (Multiset.filter_add_not Set.Nonempty (S.eraseVertex x))
    rw [Multiset.card_add, S.card_eraseVertex] at hc
    have hc' : ((S.eraseVertex x).filter (fun s : Set V ↦ ¬ s.Nonempty)).card =
        k - ((S.eraseVertex x).filter Set.Nonempty).card := by omega
    rw [← hc', Multiset.eq_replicate]
    exact ⟨rfl, fun s hs ↦ Set.not_nonempty_iff_eq_empty.mp (Multiset.mem_filter.mp hs).2⟩
  rw [← Multiset.filter_add_not Set.Nonempty (P.eraseVertex x),
    ← Multiset.filter_add_not Set.Nonempty (Q.eraseVertex x), hempty P, hempty Q, hfilt]

private noncomputable def stablePartitionOfDisjointFinset {V : Type*} [Fintype V]
    (G : SimpleGraph V) (S : Finset (Set V)) (hne : ∀ s ∈ S, s.Nonempty)
    (hdisj : ∀ s₁ ∈ S, ∀ s₂ ∈ S, s₁ ≠ s₂ → Disjoint s₁ s₂)
    (hcov : ∀ v : V, ∃ s ∈ S, v ∈ s) (hind : ∀ s ∈ S, G.IsIndepSet s) :
    StablePartition G (Fintype.card V) :=
  have hle : S.card ≤ Fintype.card V := by
    rw [← Fintype.card_coe S]
    refine Fintype.card_le_of_injective (fun s ↦ (hne s.1 s.2).some) fun s₁ s₂ heq ↦ ?_
    refine Subtype.ext (by_contra fun hne' ↦ ?_)
    have heq' : (hne s₁.1 s₁.2).some = (hne s₂.1 s₂.2).some := heq
    exact Set.disjoint_left.mp (hdisj s₁.1 s₁.2 s₂.1 s₂.2 hne')
      (hne s₁.1 s₁.2).some_mem (by rw [heq']; exact (hne s₂.1 s₂.2).some_mem)
  { parts := ↑(S.toList ++ List.replicate (Fintype.card V - S.card) (∅ : Set V))
    card_parts := by simp only [Multiset.coe_card, List.length_append, Finset.length_toList,
      List.length_replicate]; omega
    pairwise_disjoint := by
      refine ⟨S.toList ++ List.replicate (Fintype.card V - S.card) (∅ : Set V), rfl, ?_⟩
      rw [List.pairwise_append]
      refine ⟨List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ ?_,
        List.pairwise_replicate.mpr (Or.inr disjoint_bot_left),
        fun _ _ _ hb ↦ (List.mem_replicate.mp hb).2 ▸ disjoint_bot_right⟩
      exact hdisj _ (Finset.mem_toList.mp (List.getElem_mem hi))
        _ (Finset.mem_toList.mp (List.getElem_mem hj))
        (S.nodup_toList.getElem_inj_iff.not.mpr (Nat.ne_of_lt hij))
    exists_mem := fun v ↦ let ⟨s, hs, hvs⟩ := hcov v
      ⟨s, Multiset.mem_coe.mpr (List.mem_append_left _ (Finset.mem_toList.mpr hs)), hvs⟩
    isIndepSet_of_mem := fun {s} hs ↦ by
      rcases List.mem_append.mp (Multiset.mem_coe.mp hs) with hs | hs
      · exact hind s (Finset.mem_toList.mp hs)
      · rw [(List.mem_replicate.mp hs).2]; exact fun _ hx ↦ False.elim hx }

/-! ### The Singleton Partition (`Q`) -/

/-- The singleton `n`-partition `Q = {{v} : v ∈ V}` of a finite graph `G`. -/
def singletonPartition {V : Type*} (G : SimpleGraph V) [Fintype V] :
    StablePartition G (Fintype.card V) where
  parts := Finset.univ.val.map fun v : V ↦ ({v} : Set V)
  card_parts := by rw [Multiset.card_map]; rfl
  pairwise_disjoint := by
    let l := (Finset.univ : Finset V).toList
    refine ⟨l.map fun v : V ↦ ({v} : Set V),
      by rw [← Multiset.map_coe]; dsimp only [l]; rw [Finset.coe_toList], ?_⟩
    exact (List.pairwise_iff_getElem.mpr fun i j hi hj hij ↦ Set.disjoint_singleton.mpr
      ((Finset.univ : Finset V).nodup_toList.getElem_inj_iff.not.mpr (Nat.ne_of_lt hij))).map
        _ (fun _ _ h ↦ h)
  exists_mem v := ⟨{v}, Multiset.mem_map.mpr ⟨v, Finset.mem_univ v, rfl⟩, Set.mem_singleton v⟩
  isIndepSet_of_mem s hs := by
    obtain ⟨v, _, rfl⟩ := Multiset.mem_map.mp hs
    exact fun _ hx _ hy hne ↦ False.elim (hne (hx.trans hy.symm))

/-- Underlying multiset of parts of `singletonPartition G`. -/
@[simp]
theorem parts_singletonPartition {V : Type*} (G : SimpleGraph V) [Fintype V] :
    (singletonPartition G).parts = Finset.univ.val.map fun v : V ↦ ({v} : Set V) := by rfl

/-- Membership characterization for parts of `singletonPartition G`. -/
theorem mem_parts_singletonPartition_iff {V : Type*} {G : SimpleGraph V} [Fintype V]
    {s : Set V} : s ∈ (singletonPartition G).parts ↔ ∃ v : V, s = {v} := by
  rw [parts_singletonPartition, Multiset.mem_map]
  exact ⟨fun ⟨v, _, hv⟩ ↦ ⟨v, hv.symm⟩, fun ⟨v, hv⟩ ↦ ⟨v, Finset.mem_univ v, hv.symm⟩⟩

/-- In `singletonPartition G`, every vertex `v` lies in the singleton part `{v}`. -/
@[simp]
theorem partOf_singletonPartition {V : Type*} (G : SimpleGraph V) [Fintype V] (v : V) :
    (singletonPartition G).partOf v = {v} :=
  StablePartition.partOf_eq_of_mem _
    (mem_parts_singletonPartition_iff.mpr ⟨v, rfl⟩) (Set.mem_singleton v)

/-- Any stable `n`-partition whose `partOf` values are all singletons equals
`singletonPartition G`. -/
theorem singletonPartition_eq_of_forall_partOf_singleton {V : Type*} {G : SimpleGraph V}
    [Fintype V] {P : StablePartition G (Fintype.card V)} (h : ∀ v : V, P.partOf v = {v}) :
    singletonPartition G = P :=
  StablePartition.eq_of_forall_partOf_eq fun v ↦ (partOf_singletonPartition G v).trans (h v).symm

/-- Every edge incident to `singletonPartition G` in `bellGraph G n` is realized by exactly `2`
vertices (`encard = 2`). -/
theorem encard_adjAt_singletonPartition {V : Type*} [Fintype V] (G : SimpleGraph V)
    {P' : StablePartition G (Fintype.card V)}
    (h : (bellGraph G (Fintype.card V)).Adj (singletonPartition G) P') :
    {v : V | AdjAt G (Fintype.card V) v (singletonPartition G) P'}.encard = 2 := by
  obtain ⟨v, hv⟩ := bellGraph_adj.mp h
  obtain ⟨V₁, V₂, R, -, hv₁, hv₂, hQ, hP'⟩ := adjAt_iff_exists_parts.mp hv
  have hQpv : (singletonPartition G).partOf v = insert v V₁ :=
    (singletonPartition G).partOf_eq_of_mem (hQ ▸ Multiset.mem_cons_self _ _) (Set.mem_insert v V₁)
  have hV₁ : V₁ = ∅ := by
    simpa [partOf_singletonPartition, Set.insert_sdiff_self_of_notMem hv₁] using
      congr_arg (· \ {v}) hQpv.symm
  obtain ⟨w, rfl⟩ := mem_parts_singletonPartition_iff.mp
    (hQ ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _))
  have hvw : v ≠ w := fun heq ↦ hv₂ (heq ▸ Set.mem_singleton v)
  have hQ' : (singletonPartition G).parts = ({v} : Set V) ::ₘ ({w} : Set V) ::ₘ R := by
    simpa [hV₁] using hQ
  have hP'' : P'.parts = ({v, w} : Set V) ::ₘ ∅ ::ₘ R := by rw [hP', hV₁, Multiset.cons_swap]
  have hpair := (adjAt_and_adjAt_iff_decomp hvw).mpr ⟨R, Or.inr ⟨hP'', hQ'⟩⟩
  have hsub : ({v, w} : Set V) ⊆ {u : V | AdjAt G (Fintype.card V) u (singletonPartition G) P'} :=
    fun u hu ↦ (Set.mem_insert_iff.mp hu).elim (fun h ↦ h ▸ hpair.1)
      (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hpair.2)
  have hge : (2 : ℕ∞) ≤ {u : V | AdjAt G (Fintype.card V) u (singletonPartition G) P'}.encard :=
    calc (2 : ℕ∞) = ({w} : Set V).encard + 1 := by rw [Set.encard_singleton]; rfl
      _ = ({v, w} : Set V).encard := (Set.encard_insert_of_notMem (by simp [hvw])).symm
      _ ≤ _ := Set.encard_le_encard hsub
  exact le_antisymm (encard_adjAt_le_two (singletonPartition G) P') hge

/-! ### Totally-Doubled Partitions and Lemma `lem:D-max-two` -/

/-- A stable `k`-partition `P` is *totally doubled* if every edge incident to `P` in
`bellGraph G k` is realized by exactly two responsible vertices. -/
def IsTotallyDoubled {V : Type*} (G : SimpleGraph V) (k : ℕ) (P : StablePartition G k) : Prop :=
  ∀ P' : StablePartition G k, (bellGraph G k).Adj P P' → {v : V | AdjAt G k v P P'}.encard = 2

/-- Unfolded propositional equality for `IsTotallyDoubled`. -/
theorem isTotallyDoubled_def {V : Type*} (G : SimpleGraph V) (k : ℕ) (P : StablePartition G k) :
    IsTotallyDoubled G k P =
      (∀ P' : StablePartition G k, (bellGraph G k).Adj P P' →
        {v : V | AdjAt G k v P P'}.encard = 2) := by rfl

/-- Characterization of `IsTotallyDoubled`. -/
@[simp]
theorem isTotallyDoubled_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P : StablePartition G k} :
    IsTotallyDoubled G k P ↔
      ∀ P' : StablePartition G k, (bellGraph G k).Adj P P' →
        {v : V | AdjAt G k v P P'}.encard = 2 := Iff.rfl

/-- The set `𝒟(G)` of totally-doubled stable `k`-partitions of `G`. -/
def totallyDoubledSet {V : Type*} (G : SimpleGraph V) (k : ℕ) : Set (StablePartition G k) :=
  {P : StablePartition G k | IsTotallyDoubled G k P}

/-- Unfolded definition of `totallyDoubledSet`. -/
theorem totallyDoubledSet_def {V : Type*} (G : SimpleGraph V) (k : ℕ) :
    totallyDoubledSet G k = {P : StablePartition G k | IsTotallyDoubled G k P} := by rfl

/-- Membership characterization for `totallyDoubledSet`. -/
@[simp, grind =]
theorem mem_totallyDoubledSet {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P : StablePartition G k} :
    P ∈ totallyDoubledSet G k ↔ IsTotallyDoubled G k P := Iff.rfl

/-- The singleton partition `singletonPartition G` is totally doubled. -/
theorem singletonPartition_isTotallyDoubled {V : Type*} (G : SimpleGraph V) [Fintype V] :
    IsTotallyDoubled G (Fintype.card V) (singletonPartition G) :=
  fun _ h ↦ encard_adjAt_singletonPartition G h

/-- Multigraph isomorphisms preserve the `IsTotallyDoubled` property. -/
theorem isTotallyDoubled_bellMultigraphIso_iff {V₁ V₂ : Type*}
    {G₁ : SimpleGraph V₁} {G₂ : SimpleGraph V₂} {k₁ k₂ : ℕ}
    (Φ : (bellMultigraph G₁ k₁).Iso (bellMultigraph G₂ k₂)) (P : StablePartition G₁ k₁) :
    IsTotallyDoubled G₁ k₁ P ↔
      IsTotallyDoubled G₂ k₂ (bellMultigraphIsoToBellGraphIso Φ P) := by
  let φ := bellMultigraphIsoToBellGraphIso Φ
  constructor
  · intro hP Q' hQ'
    rw [← φ.apply_symm_apply Q'] at hQ' ⊢
    rw [← encard_adjAt_bellMultigraphIso Φ P (φ.symm Q')]
    exact hP (φ.symm Q') (φ.map_rel_iff.mp hQ')
  · intro hQ P' hP'
    rw [encard_adjAt_bellMultigraphIso Φ P P']
    exact hQ (φ P') (φ.map_rel_iff.mpr hP')

/-- If a stable `n`-partition on `n` vertices has a part of size at least `2`, then it contains an
empty part `∅`. -/
theorem exists_empty_mem_of_two_le_ncard {V : Type*} [Fintype V] {G : SimpleGraph V}
    {P : StablePartition G (Fintype.card V)} {s : Set V} (hs : s ∈ P.parts) (h2 : 2 ≤ s.ncard) :
    (∅ : Set V) ∈ P.parts := by
  classical
  let F : Finset (Set V) := (P.parts.filter Set.Nonempty).toFinset
  have hnodup : (P.parts.filter Set.Nonempty).Nodup :=
    Multiset.nodup_iff_count_le_one.mpr fun t ↦ by
      by_cases ht : t ∈ P.parts.filter Set.Nonempty
      · rw [Multiset.mem_filter] at ht
        rw [Multiset.count_filter_of_pos ht.2, P.count_eq_one_of_nonempty ht.1 ht.2]
      · simp [Multiset.count_eq_zero.mpr ht]
  have hFcard : F.card = (P.parts.filter Set.Nonempty).card :=
    Multiset.toFinset_card_of_nodup hnodup
  have hsF : s ∈ F := Multiset.mem_toFinset.mpr
    (Multiset.mem_filter.mpr ⟨hs, Set.nonempty_of_ncard_ne_zero (by omega)⟩)
  have hdisj : (F : Set (Set V)).PairwiseDisjoint fun t ↦ t.toFinset := by
    intro t₁ ht₁ t₂ ht₂ hne
    change Disjoint t₁.toFinset t₂.toFinset
    rw [← Finset.disjoint_coe, Set.coe_toFinset, Set.coe_toFinset]
    exact P.disjoint_of_mem_of_ne
      (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp ht₁)).1
      (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp ht₂)).1 hne
  have huniv : F.biUnion (fun t ↦ t.toFinset) = Finset.univ := by
    ext v; simp only [Finset.mem_biUnion, Finset.mem_univ, iff_true, Set.mem_toFinset, F,
      Multiset.mem_toFinset, Multiset.mem_filter]
    exact ⟨P.partOf v, ⟨P.partOf_mem v, P.partOf_nonempty v⟩, P.mem_partOf_self v⟩
  have hsum_V : ∑ t ∈ F, t.toFinset.card = Fintype.card V := by
    rw [← Finset.card_biUnion hdisj, huniv, Finset.card_univ]
  have hlt : F.card < ∑ t ∈ F, t.toFinset.card := by
    rw [Finset.card_eq_sum_ones]
    exact Finset.sum_lt_sum (fun t ht ↦ Finset.card_pos.mpr (Set.toFinset_nonempty.mpr
      (Multiset.mem_filter.mp (Multiset.mem_toFinset.mp ht)).2))
      ⟨s, hsF, by rw [← Set.ncard_eq_toFinset_card' s]; omega⟩
  have hsplit := congr_arg Multiset.card (Multiset.filter_add_not Set.Nonempty P.parts)
  rw [Multiset.card_add, P.card_parts, ← hFcard] at hsplit
  obtain ⟨t, ht⟩ := Multiset.card_pos_iff_exists_mem.mp (by omega :
    0 < (P.parts.filter (fun t : Set V ↦ ¬ t.Nonempty)).card)
  obtain ⟨ht_mem, ht_not⟩ := Multiset.mem_filter.mp ht
  rwa [Set.not_nonempty_iff_eq_empty.mp ht_not] at ht_mem

/-- If a stable `n`-partition on `n` vertices has a part with `3 ≤ s.encard`, then it contains an
empty part `∅`. -/
theorem exists_empty_mem_of_three_le_encard {V : Type*} [Fintype V] {G : SimpleGraph V}
    {P : StablePartition G (Fintype.card V)} {s : Set V} (hs : s ∈ P.parts)
    (h3 : 3 ≤ s.encard) : (∅ : Set V) ∈ P.parts := by
  have h3' : 3 ≤ s.ncard := by
    rw [← Nat.cast_le (α := ℕ∞), (Set.toFinite s).cast_ncard_eq]
    exact h3
  exact exists_empty_mem_of_two_le_ncard hs (by omega)

/-- Lemma `lem:D-max-two` (`ncard` version): every part of a totally-doubled `n`-partition on `n`
vertices has cardinality at most `2`. -/
theorem ncard_part_le_two_of_isTotallyDoubled {V : Type*} [Fintype V] {G : SimpleGraph V}
    {P : StablePartition G (Fintype.card V)} (hP : IsTotallyDoubled G (Fintype.card V) P)
    {s : Set V} (hs : s ∈ P.parts) : s.ncard ≤ 2 := by
  by_contra hlt
  have h3 : 3 ≤ s.ncard := by omega
  have hemp : (∅ : Set V) ∈ P.parts := exists_empty_mem_of_two_le_ncard hs (by omega)
  obtain ⟨w, hw⟩ := Set.nonempty_of_ncard_ne_zero (by omega : s.ncard ≠ 0)
  have hind : G.IsIndepSet (insert w (∅ : Set V)) := by simp
  let P' := P.moveVertex w ∅ hemp (Set.notMem_empty w) hind
  have hpw : P.partOf w = s := P.partOf_eq_of_mem hs hw
  have hne : P.partOf w \ {w} ≠ ∅ := fun heq ↦ by
    have hle1 : s.ncard ≤ 1 :=
      (Set.ncard_le_ncard (hpw ▸ Set.sdiff_eq_empty.mp heq)).trans (by simp)
    omega
  have hadjw : AdjAt G (Fintype.card V) w P P' :=
    (P.adjAt_moveVertex_iff w ∅ hemp (Set.notMem_empty w) hind).mpr hne
  have hc2 : {v : V | AdjAt G (Fintype.card V) v P P'}.encard = 2 := hP P' hadjw.adj
  have hne_sing : {v : V | AdjAt G (Fintype.card V) v P P'} ≠ {w} := fun heq ↦ by
    have := congr_arg Set.encard heq; rw [hc2, Set.encard_singleton] at this; contradiction
  obtain ⟨b, hb⟩ := Set.exists_of_ssubset
    (ssubset_of_ne_of_subset hne_sing.symm (Set.singleton_subset_iff.mpr hadjw))
  have hle2 := (partOf_encard_le_two_of_double_edge hadjw hb.1
    (Ne.symm (Set.mem_singleton_iff.not.mp hb.2))).1
  rw [hpw, ← (Set.toFinite s).cast_ncard_eq] at hle2
  have hle2' : s.ncard ≤ 2 := Nat.cast_le.mp hle2
  omega

/-- Lemma `lem:D-max-two` (`encard` version): every part of a totally-doubled `n`-partition on `n`
vertices has cardinality at most `2`. -/
theorem encard_part_le_two_of_isTotallyDoubled {V : Type*} [Fintype V] {G : SimpleGraph V}
    {P : StablePartition G (Fintype.card V)} (hP : IsTotallyDoubled G (Fintype.card V) P)
    {s : Set V} (hs : s ∈ P.parts) : s.encard ≤ 2 := by
  rw [← (Set.toFinite s).cast_ncard_eq]
  exact Nat.cast_le.mpr (ncard_part_le_two_of_isTotallyDoubled hP hs)

/-! ### Dominating Twins and `lem:pair-dominating-twins-max` -/

/-- Two distinct vertices `u` and `w` of `G` are *dominating twins* if they are nonadjacent and
every vertex `x ∉ {u, w}` is adjacent to both `u` and `w`. -/
def AreDominatingTwins {V : Type*} (G : SimpleGraph V) (u w : V) : Prop :=
  u ≠ w ∧ ¬ G.Adj u w ∧ ∀ x : V, x ≠ u → x ≠ w → G.Adj u x ∧ G.Adj w x

/-- Unfolded propositional equality for `AreDominatingTwins`. -/
theorem areDominatingTwins_def {V : Type*} (G : SimpleGraph V) (u w : V) :
    AreDominatingTwins G u w =
      (u ≠ w ∧ ¬ G.Adj u w ∧ ∀ x : V, x ≠ u → x ≠ w → G.Adj u x ∧ G.Adj w x) := by rfl

/-- Characterization of `AreDominatingTwins`. -/
@[simp, grind =]
theorem areDominatingTwins_iff {V : Type*} {G : SimpleGraph V} {u w : V} :
    AreDominatingTwins G u w ↔
      u ≠ w ∧ ¬ G.Adj u w ∧ ∀ x : V, x ≠ u → x ≠ w → G.Adj u x ∧ G.Adj w x := Iff.rfl

/-- Symmetry of `AreDominatingTwins`. -/
@[symm]
theorem AreDominatingTwins.symm {V : Type*} {G : SimpleGraph V} {u w : V}
    (h : AreDominatingTwins G u w) : AreDominatingTwins G w u :=
  ⟨h.1.symm, fun hadj ↦ h.2.1 hadj.symm, fun x hxw hxu ↦ (h.2.2 x hxu hxw).symm⟩

/-- Dominating twins are distinct. -/
theorem AreDominatingTwins.ne {V : Type*} {G : SimpleGraph V} {u w : V}
    (h : AreDominatingTwins G u w) : u ≠ w := h.1

/-- Dominating twins are nonadjacent in `G`. -/
theorem AreDominatingTwins.not_adj {V : Type*} {G : SimpleGraph V} {u w : V}
    (h : AreDominatingTwins G u w) : ¬ G.Adj u w := h.2.1

/-- Any vertex outside `{u, w}` is adjacent to `u` when `u` and `w` are dominating twins. -/
theorem AreDominatingTwins.adj_left {V : Type*} {G : SimpleGraph V} {u w : V}
    (h : AreDominatingTwins G u w) {x : V} (hxu : x ≠ u) (hxw : x ≠ w) : G.Adj u x :=
  (h.2.2 x hxu hxw).1

/-- Any vertex outside `{u, w}` is adjacent to `w` when `u` and `w` are dominating twins. -/
theorem AreDominatingTwins.adj_right {V : Type*} {G : SimpleGraph V} {u w : V}
    (h : AreDominatingTwins G u w) {x : V} (hxu : x ≠ u) (hxw : x ≠ w) : G.Adj w x :=
  (h.2.2 x hxu hxw).2

/-- In any stable partition `R`, a dominating twin `u` of `w` has part `R.partOf u ⊆ {u, w}`. -/
theorem AreDominatingTwins.partOf_subset_pair {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {u w : V} (h : AreDominatingTwins G u w) (R : StablePartition G k) :
    R.partOf u ⊆ {u, w} := fun x hx ↦ by
  by_contra hnot
  have hxu : x ≠ u := fun heq ↦ hnot (heq ▸ Set.mem_insert u {w})
  have hxw : x ≠ w := fun heq ↦ hnot (heq ▸ Set.mem_insert_of_mem u rfl)
  exact R.not_adj_of_mem_same_part (R.partOf_mem u) (R.mem_partOf_self u) hx (h.adj_left hxu hxw)

/-- The set `S(P) ⊆ E(Gᶜ)` of nonedges `ab` of `G` such that either `{a, b} ∈ P.parts` or both
`{a} ∈ P.parts` and `{b} ∈ P.parts`. -/
def totallyDoubledEdgeSet {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (P : StablePartition G k) : Set (Sym2 V) :=
  {e : Sym2 V | e ∈ Gᶜ.edgeSet ∧ ∃ a b : V, e = s(a, b) ∧
    ((({a, b} : Set V) ∈ P.parts) ∨ (({a} : Set V) ∈ P.parts ∧ ({b} : Set V) ∈ P.parts))}

/-- Unfolded definition of `totallyDoubledEdgeSet`. -/
theorem totallyDoubledEdgeSet_def {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (P : StablePartition G k) :
    totallyDoubledEdgeSet G P =
      {e : Sym2 V | e ∈ Gᶜ.edgeSet ∧ ∃ a b : V, e = s(a, b) ∧
        ((({a, b} : Set V) ∈ P.parts) ∨ (({a} : Set V) ∈ P.parts ∧ ({b} : Set V) ∈ P.parts))} := by
  exact (rfl : totallyDoubledEdgeSet G P = _)

/-- Membership characterization for `totallyDoubledEdgeSet`. -/
theorem mem_totallyDoubledEdgeSet {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P : StablePartition G k} {e : Sym2 V} :
    e ∈ totallyDoubledEdgeSet G P ↔
      e ∈ Gᶜ.edgeSet ∧ ∃ a b : V, e = s(a, b) ∧
        ((({a, b} : Set V) ∈ P.parts) ∨ (({a} : Set V) ∈ P.parts ∧ ({b} : Set V) ∈ P.parts)) :=
  Iff.rfl

/-- Every element of `totallyDoubledEdgeSet G P` is a nonedge of `G`. -/
theorem totallyDoubledEdgeSet_subset_compl_edgeSet {V : Type*} (G : SimpleGraph V) {k : ℕ}
    (P : StablePartition G k) : totallyDoubledEdgeSet G P ⊆ Gᶜ.edgeSet :=
  fun _ h ↦ (mem_totallyDoubledEdgeSet (P := P).mp h).1

/-- For the singleton partition `Q = singletonPartition G`, `S(Q) = E(Gᶜ)`. -/
@[simp]
theorem totallyDoubledEdgeSet_singletonPartition {V : Type*} [Fintype V] (G : SimpleGraph V) :
    totallyDoubledEdgeSet G (singletonPartition G) = Gᶜ.edgeSet := by
  refine Set.Subset.antisymm (totallyDoubledEdgeSet_subset_compl_edgeSet G _) fun e he ↦ ?_
  induction e using Sym2.ind with
  | _ a b => exact ⟨he, a, b, rfl, Or.inr ⟨mem_parts_singletonPartition_iff.mpr ⟨a, rfl⟩,
      mem_parts_singletonPartition_iff.mpr ⟨b, rfl⟩⟩⟩

private theorem unique_neighbor_of_double_adjAt {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P Q₁ Q₂ : StablePartition G k} {a b : V} (hab : a ≠ b)
    (ha₁ : AdjAt G k a P Q₁) (hb₁ : AdjAt G k b P Q₁)
    (ha₂ : AdjAt G k a P Q₂) (hb₂ : AdjAt G k b P Q₂) : Q₁ = Q₂ := by
  obtain ⟨R₁, ⟨hP₁, hQ₁⟩ | ⟨hQ₁, hP₁⟩⟩ := (adjAt_and_adjAt_iff_decomp hab).mp ⟨ha₁, hb₁⟩ <;>
    obtain ⟨R₂, ⟨hP₂, hQ₂⟩ | ⟨hQ₂, hP₂⟩⟩ := (adjAt_and_adjAt_iff_decomp hab).mp ⟨ha₂, hb₂⟩
  · exact StablePartition.ext (by rw [hQ₁, hQ₂, (Multiset.cons_inj_right ∅).mp
      ((Multiset.cons_inj_right ({a, b} : Set V)).mp (hP₁.symm.trans hP₂))])
  · exfalso
    have h1 := P.partOf_eq_of_mem (hP₁ ▸ Multiset.mem_cons_self _ _) (Set.mem_insert a {b})
    have h2 := P.partOf_eq_of_mem (hP₂ ▸ Multiset.mem_cons_self _ _) rfl
    exact hab (Set.mem_singleton_iff.mp (by rw [← h2, h1]; exact Set.mem_insert_of_mem a rfl)).symm
  · exfalso
    have h1 := P.partOf_eq_of_mem (hP₁ ▸ Multiset.mem_cons_self _ _) rfl
    have h2 := P.partOf_eq_of_mem (hP₂ ▸ Multiset.mem_cons_self _ _) (Set.mem_insert a {b})
    exact hab (Set.mem_singleton_iff.mp (by rw [← h1, h2]; exact Set.mem_insert_of_mem a rfl)).symm
  · exact StablePartition.ext (by rw [hQ₁, hQ₂, (Multiset.cons_inj_right ({b} : Set V)).mp
      ((Multiset.cons_inj_right ({a} : Set V)).mp (hP₁.symm.trans hP₂))])

/-- For any totally-doubled `n`-partition `P`, the degree of `P` in `B_n(G)` equals `|S(P)|`. -/
theorem ncard_neighborSet_eq_ncard_totallyDoubledEdgeSet {V : Type*} [Fintype V]
    {G : SimpleGraph V} {P : StablePartition G (Fintype.card V)}
    (hP : IsTotallyDoubled G (Fintype.card V) P) :
    ((bellGraph G (Fintype.card V)).neighborSet P).ncard = (totallyDoubledEdgeSet G P).ncard := by
  classical
  have hpair : ∀ P' ∈ (bellGraph G (Fintype.card V)).neighborSet P,
      ∃ a b : V, a ≠ b ∧ {v : V | AdjAt G (Fintype.card V) v P P'} = {a, b} := fun P' hP' ↦
    Set.encard_eq_two.mp (hP P' hP')
  let f : ∀ P' ∈ (bellGraph G (Fintype.card V)).neighborSet P, Sym2 V :=
    fun P' hP' ↦ s((hpair P' hP').choose, (hpair P' hP').choose_spec.choose)
  refine Set.ncard_congr f ?_ ?_ ?_
  · intro P' hP'
    set a := (hpair P' hP').choose; set b := (hpair P' hP').choose_spec.choose
    have hab := (hpair P' hP').choose_spec.choose_spec.1
    have hset := (hpair P' hP').choose_spec.choose_spec.2
    have ha : AdjAt G (Fintype.card V) a P P' := by
      have : a ∈ ({a, b} : Set V) := Set.mem_insert a {b}; rwa [← hset] at this
    have hb : AdjAt G (Fintype.card V) b P P' := by
      have : b ∈ ({a, b} : Set V) := Set.mem_insert_of_mem a rfl; rwa [← hset] at this
    obtain ⟨hnotadj, _, _, _, _, _, hd⟩ := adjAt_double_edge_decomp ha hb hab
    refine ⟨Gᶜ.mem_edgeSet.mpr ((G.compl_adj a b).mpr ⟨hab, hnotadj⟩), a, b, rfl, ?_⟩
    rcases hd with ⟨h1, _⟩ | ⟨_, h2⟩
    · exact Or.inl (h1 ▸ Multiset.mem_cons_self _ _)
    · exact Or.inr ⟨h2 ▸ Multiset.mem_cons_self _ _,
        h2 ▸ Multiset.mem_cons_of_mem (Multiset.mem_cons_self _ _)⟩
  · intro P₁ P₂ h₁ h₂ heq
    set a₁ := (hpair P₁ h₁).choose; set b₁ := (hpair P₁ h₁).choose_spec.choose
    set a₂ := (hpair P₂ h₂).choose; set b₂ := (hpair P₂ h₂).choose_spec.choose
    have hab₁ := (hpair P₁ h₁).choose_spec.choose_spec.1
    have hset₁ := (hpair P₁ h₁).choose_spec.choose_spec.2
    have hset₂ := (hpair P₂ h₂).choose_spec.choose_spec.2
    have hcoe : (s(a₁, b₁) : Set V) = (s(a₂, b₂) : Set V) :=
      congr_arg (fun e : Sym2 V ↦ (e : Set V)) heq
    have hs12 : ({a₁, b₁} : Set V) = {a₂, b₂} := by simpa only [Sym2.coe_mk] using hcoe
    have ha₁ : AdjAt G (Fintype.card V) a₁ P P₁ := by
      have : a₁ ∈ ({a₁, b₁} : Set V) := Set.mem_insert a₁ {b₁}; rwa [← hset₁] at this
    have hb₁ : AdjAt G (Fintype.card V) b₁ P P₁ := by
      have : b₁ ∈ ({a₁, b₁} : Set V) := Set.mem_insert_of_mem a₁ rfl; rwa [← hset₁] at this
    have ha₂ : AdjAt G (Fintype.card V) a₁ P P₂ := by
      have : a₁ ∈ ({a₂, b₂} : Set V) := hs12 ▸ Set.mem_insert a₁ {b₁}; rwa [← hset₂] at this
    have hb₂ : AdjAt G (Fintype.card V) b₁ P P₂ := by
      have : b₁ ∈ ({a₂, b₂} : Set V) := hs12 ▸ Set.mem_insert_of_mem a₁ rfl; rwa [← hset₂] at this
    exact unique_neighbor_of_double_adjAt hab₁ ha₁ hb₁ ha₂ hb₂
  · intro e he
    obtain ⟨he_edge, a, b, rfl, hmem⟩ := he
    have hadj_c : Gᶜ.Adj a b := Gᶜ.mem_edgeSet.mp he_edge
    have hab : a ≠ b := hadj_c.ne
    have hnotadj : ¬ G.Adj a b := ((G.compl_adj a b).mp hadj_c).2
    have hex_pair : ∃ P' : StablePartition G (Fintype.card V),
        AdjAt G (Fintype.card V) a P P' ∧ AdjAt G (Fintype.card V) b P P' := by
      rcases hmem with h2 | ⟨ha1, hb1⟩
      · have hemp : (∅ : Set V) ∈ P.parts :=
          exists_empty_mem_of_two_le_ncard h2 (by simp [hab])
        have hind : G.IsIndepSet (insert a (∅ : Set V)) := by simp
        let P' := P.moveVertex a ∅ hemp (Set.notMem_empty a) hind
        have hpa : P.partOf a = {a, b} := P.partOf_eq_of_mem h2 (Set.mem_insert a {b})
        have h1 : P.partOf a \ {a} = {b} := by
          rw [hpa]; ext x; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨hx, hxa⟩ ↦ hx.resolve_left hxa, fun hx ↦ ⟨Or.inr hx, hx ▸ hab.symm⟩⟩
        have haP' : AdjAt G (Fintype.card V) a P P' :=
          (P.adjAt_moveVertex_iff a ∅ hemp (Set.notMem_empty a) hind).mpr
            (by rw [h1]; exact Set.singleton_ne_empty b)
        refine ⟨P', haP', adjAt_iff.mpr ⟨haP'.ne, eraseVertex_eq_iff_forall_ne.mpr fun u hub ↦ ?_⟩⟩
        by_cases hua : u = a
        · subst hua; have hP'a : P'.partOf u = {u} := by simp [P']
          rw [hpa, hP'a]; ext x
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨hx, hxb⟩ ↦ ⟨hx.resolve_right hxb, hxb⟩, fun ⟨hx, hxb⟩ ↦ ⟨Or.inl hx, hxb⟩⟩
        · have huP : u ∉ P.partOf a := by rw [hpa]; simp [hua, hub]
          rw [P.partOf_moveVertex_of_notMem a ∅ hemp (Set.notMem_empty a) hind huP
            (Set.notMem_empty u)]
      · have ha_not : a ∉ ({b} : Set V) := Set.mem_singleton_iff.not.mpr hab
        have hind : G.IsIndepSet (insert a ({b} : Set V)) := fun x hx y hy hne hadj ↦ by
          rcases Set.mem_insert_iff.mp hx with rfl | hx' <;>
            rcases Set.mem_insert_iff.mp hy with rfl | hy'
          · exact hne rfl
          · exact hnotadj (hy' ▸ hadj)
          · exact hnotadj (hx' ▸ hadj.symm)
          · exact hne (hx'.trans hy'.symm)
        let P' := P.moveVertex a {b} hb1 ha_not hind
        have hpa : P.partOf a = {a} := P.partOf_eq_of_mem ha1 rfl
        have haP' : AdjAt G (Fintype.card V) a P P' :=
          (P.adjAt_moveVertex_iff a {b} hb1 ha_not hind).mpr
            (by rw [hpa, sdiff_self]; exact (Set.singleton_ne_empty b).symm)
        refine ⟨P', haP', adjAt_iff.mpr ⟨haP'.ne, eraseVertex_eq_iff_forall_ne.mpr fun u hub ↦ ?_⟩⟩
        by_cases hua : u = a
        · subst hua; have hP'a : P'.partOf u = {u, b} := by simp [P']
          rw [hpa, hP'a]; ext x
          simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
          exact ⟨fun ⟨hx, hxb⟩ ↦ ⟨Or.inl hx, hxb⟩, fun ⟨hx, hxb⟩ ↦ ⟨hx.resolve_right hxb, hxb⟩⟩
        · rw [P.partOf_moveVertex_of_notMem a {b} hb1 ha_not hind (by rw [hpa]; simp [hua])
            (Set.mem_singleton_iff.not.mpr hub)]
    obtain ⟨P', haP', hbP'⟩ := hex_pair
    refine ⟨P', haP'.adj, ?_⟩
    have hset' : {v : V | AdjAt G (Fintype.card V) v P P'} = {a, b} := by
      ext v; simp only [Set.mem_ofPred_eq, Set.mem_insert_iff, Set.mem_singleton_iff]
      exact ⟨fun hv ↦ eq_or_eq_of_adjAt_three haP' hbP' hv hab,
        fun hv ↦ hv.elim (fun h ↦ h ▸ haP') (fun h ↦ h ▸ hbP')⟩
    have hset_eq : ({(hpair P' haP'.adj).choose,
        (hpair P' haP'.adj).choose_spec.choose} : Set V) = {a, b} :=
      (hpair P' haP'.adj).choose_spec.choose_spec.2.symm.trans hset'
    have hne12 := (hpair P' haP'.adj).choose_spec.choose_spec.1
    change s((hpair P' haP'.adj).choose, (hpair P' haP'.adj).choose_spec.choose) = s(a, b)
    rcases Set.mem_insert_iff.mp (hset_eq ▸ Set.mem_insert _ _) with h1 | h1 <;>
      rcases Set.mem_insert_iff.mp (hset_eq ▸ Set.mem_insert_of_mem _ rfl) with h2 | h2
    · exact False.elim (hne12 (h1.trans h2.symm))
    · exact Sym2.eq_iff.mpr (Or.inl ⟨h1, Set.mem_singleton_iff.mp h2⟩)
    · exact Sym2.eq_iff.mpr (Or.inr ⟨Set.mem_singleton_iff.mp h1, h2⟩)
    · exact False.elim (hne12 ((Set.mem_singleton_iff.mp h1).trans
        (Set.mem_singleton_iff.mp h2).symm))

/-- For any totally-doubled `n`-partition `P`, `(bellGraph G n).degree P = |S(P)|`. -/
theorem degree_eq_ncard_totallyDoubledEdgeSet {V : Type*} [Fintype V] {G : SimpleGraph V}
    {P : StablePartition G (Fintype.card V)} (hP : IsTotallyDoubled G (Fintype.card V) P)
    [Fintype ((bellGraph G (Fintype.card V)).neighborSet P)] :
    (bellGraph G (Fintype.card V)).degree P = (totallyDoubledEdgeSet G P).ncard := by
  rw [← SimpleGraph.ncard_neighborSet]
  exact ncard_neighborSet_eq_ncard_totallyDoubledEdgeSet hP

/-- The `ncard` degree of `singletonPartition G` in `bellGraph G n` equals `E(Gᶜ).ncard`. -/
theorem ncard_neighborSet_singletonPartition {V : Type*} [Fintype V] (G : SimpleGraph V) :
    ((bellGraph G (Fintype.card V)).neighborSet (singletonPartition G)).ncard =
      Gᶜ.edgeSet.ncard := by
  rw [ncard_neighborSet_eq_ncard_totallyDoubledEdgeSet (singletonPartition_isTotallyDoubled G),
    totallyDoubledEdgeSet_singletonPartition]

/-- The degree of `singletonPartition G` in `bellGraph G n` equals `Gᶜ.edgeFinset.card`. -/
theorem degree_singletonPartition {V : Type*} [Fintype V] (G : SimpleGraph V)
    [Fintype ((bellGraph G (Fintype.card V)).neighborSet (singletonPartition G))]
    [Fintype Gᶜ.edgeSet] :
    (bellGraph G (Fintype.card V)).degree (singletonPartition G) = Gᶜ.edgeFinset.card := by
  rw [← SimpleGraph.ncard_neighborSet, ncard_neighborSet_singletonPartition,
    ← Gᶜ.coe_edgeFinset, Set.ncard_coe_finset]

private theorem notMem_totallyDoubledEdgeSet_of_pair_mem {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P : StablePartition G k} {a y x : V} (hay : a ≠ y) (hmem : ({a, y} : Set V) ∈ P.parts)
    (hxa : x ≠ a) (hxy : x ≠ y) : s(x, y) ∉ totallyDoubledEdgeSet G P := by
  rintro ⟨_, c, d, heq, hcd⟩
  have heq' := Sym2.eq_iff.mp heq
  have hy_pair : y ∈ ({c, d} : Set V) :=
    heq'.elim (fun ⟨_, hyd⟩ ↦ by rw [hyd]; exact Set.mem_insert_of_mem c rfl)
      (fun ⟨_, hyc⟩ ↦ by rw [hyc]; exact Set.mem_insert c {d})
  rcases hcd with h2 | ⟨hc1, hd1⟩
  · have hEq := P.eq_of_mem_of_mem h2 hmem hy_pair (Set.mem_insert_of_mem a rfl)
    have hx_in : x ∈ ({c, d} : Set V) :=
      heq'.elim (fun ⟨hxc, _⟩ ↦ by rw [hxc]; exact Set.mem_insert c {d})
        (fun ⟨hxd, _⟩ ↦ by rw [hxd]; exact Set.mem_insert_of_mem c rfl)
    exact (Set.mem_insert_iff.mp (hEq ▸ hx_in)).elim hxa (fun h ↦ hxy (Set.mem_singleton_iff.mp h))
  · have hy1 : ({y} : Set V) ∈ P.parts :=
      heq'.elim (fun ⟨_, hyd⟩ ↦ by rw [hyd]; exact hd1)
        (fun ⟨_, hyc⟩ ↦ by rw [hyc]; exact hc1)
    have hEq := P.eq_of_mem_of_mem hy1 hmem rfl (Set.mem_insert_of_mem a rfl)
    exact hay (Set.mem_singleton_iff.mp (hEq ▸ Set.mem_insert a {y}))

/-- Lemma `lem:pair-dominating-twins-max`: in a totally-doubled `n`-partition `P` of maximum
degree in `bellGraph G n` among totally-doubled partitions, any `2`-element part `{u, w}` forms a
pair of dominating twins. -/
theorem areDominatingTwins_of_max_degree_isTotallyDoubled {V : Type*} [Fintype V]
    {G : SimpleGraph V} {P : StablePartition G (Fintype.card V)}
    (hP : IsTotallyDoubled G (Fintype.card V) P)
    [∀ Q', Fintype ((bellGraph G (Fintype.card V)).neighborSet Q')]
    (hmax : ∀ Q' : StablePartition G (Fintype.card V),
      IsTotallyDoubled G (Fintype.card V) Q' →
        (bellGraph G (Fintype.card V)).degree Q' ≤ (bellGraph G (Fintype.card V)).degree P)
    {u w : V} (huw : u ≠ w) (hmem : ({u, w} : Set V) ∈ P.parts) :
    AreDominatingTwins G u w := by
  have hnotadj : ¬ G.Adj u w :=
    P.not_adj_of_mem_same_part hmem (Set.mem_insert u {w}) (Set.mem_insert_of_mem u rfl)
  refine ⟨huw, hnotadj, fun x hxu hxw ↦ ?_⟩
  -- Step 1 (dominance): `x` cannot be nonadjacent to both `u` and `w`.
  have hdom : G.Adj u x ∨ G.Adj w x := by
    by_contra hnone; rw [not_or] at hnone
    have hx_notMem : x ∉ ({u, w} : Set V) := by simp [hxu, hxw]
    have hind : G.IsIndepSet (insert x ({u, w} : Set V)) := fun a ha b hb hne hadj ↦ by
      rcases Set.mem_insert_iff.mp ha with rfl | ha' <;>
        rcases Set.mem_insert_iff.mp hb with rfl | hb'
      · exact hne rfl
      · exact (Set.mem_insert_iff.mp hb').elim (fun h ↦ hnone.1 (h ▸ hadj.symm))
          (fun h ↦ hnone.2 ((Set.mem_singleton_iff.mp h) ▸ hadj.symm))
      · exact (Set.mem_insert_iff.mp ha').elim (fun h ↦ hnone.1 (h ▸ hadj))
          (fun h ↦ hnone.2 ((Set.mem_singleton_iff.mp h) ▸ hadj))
      · exact P.not_adj_of_mem_same_part hmem ha' hb' hadj
    let P' := P.moveVertex x {u, w} hmem hx_notMem hind
    have hne : P.partOf x \ {x} ≠ {u, w} := fun heq ↦ by
      have hu_in : u ∈ P.partOf x \ {x} := heq ▸ Set.mem_insert u {w}
      have hpx : P.partOf x = {u, w} :=
        (P.mem_partOf_iff.mp hu_in.1).symm.trans (P.partOf_eq_of_mem hmem (Set.mem_insert u {w}))
      exact hx_notMem (hpx ▸ P.mem_partOf_self x)
    have hadjx : AdjAt G (Fintype.card V) x P P' :=
      (P.adjAt_moveVertex_iff x {u, w} hmem hx_notMem hind).mpr hne
    have hc2 : {v : V | AdjAt G (Fintype.card V) v P P'}.encard = 2 := hP P' hadjx.adj
    have hne_sing : {v : V | AdjAt G (Fintype.card V) v P P'} ≠ {x} := fun heq ↦ by
      have := congr_arg Set.encard heq; rw [hc2, Set.encard_singleton] at this; contradiction
    obtain ⟨b, hb⟩ := Set.exists_of_ssubset
      (ssubset_of_ne_of_subset hne_sing.symm (Set.singleton_subset_iff.mpr hadjx))
    have hle2 := (partOf_encard_le_two_of_double_edge hadjx hb.1
      (Ne.symm (Set.mem_singleton_iff.not.mp hb.2))).2
    have hP'x : P'.partOf x = insert x {u, w} := by simp [P']
    have hnc3 : (insert x ({u, w} : Set V)).ncard = 3 := by
      rw [Set.ncard_insert_of_notMem hx_notMem, Set.ncard_pair huw]
    rw [hP'x, ← (Set.toFinite (insert x ({u, w} : Set V))).cast_ncard_eq, hnc3] at hle2
    have hle2' : 3 ≤ 2 := Nat.cast_le.mp hle2
    omega
  -- Step 2 (twins): `x` cannot be adjacent to one of `{u, w}` and nonadjacent to the other.
  have hle_deg := hmax (singletonPartition G) (singletonPartition_isTotallyDoubled G)
  rw [← SimpleGraph.ncard_neighborSet, ← SimpleGraph.ncard_neighborSet,
    ncard_neighborSet_singletonPartition, ncard_neighborSet_eq_ncard_totallyDoubledEdgeSet hP]
    at hle_deg
  have hadj_of_pair : ∀ {a y : V}, a ≠ y → ({a, y} : Set V) ∈ P.parts → x ≠ a → x ≠ y →
      G.Adj y x := fun {a y} hay hpay hxa hxy ↦ by
    by_contra hnyx
    have hnotmem := notMem_totallyDoubledEdgeSet_of_pair_mem hay hpay hxa hxy
    have hmem_c : s(x, y) ∈ Gᶜ.edgeSet :=
      Gᶜ.mem_edgeSet.mpr ((G.compl_adj x y).mpr ⟨hxy, fun h ↦ hnyx h.symm⟩)
    have hlt := Set.ncard_lt_ncard
      ⟨totallyDoubledEdgeSet_subset_compl_edgeSet G P, fun hsub ↦ hnotmem (hsub hmem_c)⟩
      (Set.toFinite Gᶜ.edgeSet)
    omega
  exact ⟨hadj_of_pair huw.symm (by simpa [Set.pair_comm] using hmem) hxw hxu,
    hadj_of_pair huw hmem hxu hxw⟩

/-- Corollary of `lem:pair-dominating-twins-max` formulated for an arbitrary `2`-element part
`s ∈ P.parts` with `s.ncard = 2`. -/
theorem areDominatingTwins_of_part_ncard_eq_two {V : Type*} [Fintype V]
    {G : SimpleGraph V} {P : StablePartition G (Fintype.card V)}
    (hP : IsTotallyDoubled G (Fintype.card V) P)
    [∀ Q', Fintype ((bellGraph G (Fintype.card V)).neighborSet Q')]
    (hmax : ∀ Q' : StablePartition G (Fintype.card V),
      IsTotallyDoubled G (Fintype.card V) Q' →
        (bellGraph G (Fintype.card V)).degree Q' ≤ (bellGraph G (Fintype.card V)).degree P)
    {s : Set V} (hs : s ∈ P.parts) (hcard : s.ncard = 2) :
    ∃ u w : V, u ≠ w ∧ s = {u, w} ∧ AreDominatingTwins G u w := by
  obtain ⟨u, w, huw, rfl⟩ := Set.ncard_eq_two.mp hcard
  exact ⟨u, w, huw, rfl, areDominatingTwins_of_max_degree_isTotallyDoubled hP hmax huw hs⟩

/-! ### Involution for Max-Degree Totally-Doubled Partitions (`lem:involution-max-degree`) -/

private noncomputable def flipPart {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P R : StablePartition G k) (v : V) : Set V :=
  if (P.partOf v).ncard = 2 then
    if R.partOf v = P.partOf v then {v} else P.partOf v
  else R.partOf v

private theorem mem_flipPart_self {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P R : StablePartition G k) (v : V) : v ∈ flipPart P R v := by
  dsimp only [flipPart]; split_ifs
  exacts [Set.mem_singleton v, P.mem_partOf_self v, R.mem_partOf_self v]

private theorem isIndepSet_flipPart {V : Type*} {G : SimpleGraph V} {k : ℕ}
    (P R : StablePartition G k) (v : V) : G.IsIndepSet (flipPart P R v) := by
  dsimp only [flipPart]; split_ifs
  · exact fun _ hx _ hy hne ↦ False.elim (hne (hx.trans hy.symm))
  · exact P.isIndepSet_partOf v
  · exact R.isIndepSet_partOf v

private theorem pair_twins_of_partOf_ncard_eq_two {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P : StablePartition G k}
    (htwins : ∀ {u w : V}, u ≠ w → ({u, w} : Set V) ∈ P.parts → AreDominatingTwins G u w)
    {v : V} (h2 : (P.partOf v).ncard = 2) :
    ∃ w : V, w ≠ v ∧ P.partOf v = {v, w} ∧ AreDominatingTwins G v w := by
  obtain ⟨a, b, hab, hset⟩ := Set.ncard_eq_two.mp h2
  rcases Set.mem_insert_iff.mp (hset ▸ P.mem_partOf_self v) with rfl | hv_b
  · exact ⟨b, hab.symm, hset, htwins hab (hset ▸ P.partOf_mem v)⟩
  · have hvb : v = b := Set.mem_singleton_iff.mp hv_b; subst hvb
    have hset' : P.partOf v = {v, a} := hset.trans (Set.pair_comm a v)
    exact ⟨a, hab, hset', htwins hab.symm (hset' ▸ P.partOf_mem v)⟩

private theorem partOf_eq_or_eq_singleton_of_partOf_ncard_eq_two {V : Type*} {G : SimpleGraph V}
    {k : ℕ} {P : StablePartition G k}
    (htwins : ∀ {u w : V}, u ≠ w → ({u, w} : Set V) ∈ P.parts → AreDominatingTwins G u w)
    (R : StablePartition G k) {v : V} (h2 : (P.partOf v).ncard = 2) :
    R.partOf v = P.partOf v ∨ R.partOf v = {v} := by
  obtain ⟨w, _, hP, htw⟩ := pair_twins_of_partOf_ncard_eq_two htwins h2
  have hsub : R.partOf v ⊆ {v, w} := htw.partOf_subset_pair R
  by_cases hwR : w ∈ R.partOf v
  · exact Or.inl (hP.symm ▸ Set.Subset.antisymm hsub fun x hx ↦
      (Set.mem_insert_iff.mp hx).elim (fun h ↦ h ▸ R.mem_partOf_self v)
        (fun h ↦ (Set.mem_singleton_iff.mp h) ▸ hwR))
  · refine Or.inr (Set.Subset.antisymm (fun x hx ↦ ?_)
      (Set.singleton_subset_iff.mpr (R.mem_partOf_self v)))
    exact Set.mem_singleton_iff.mpr ((Set.mem_insert_iff.mp (hsub hx)).resolve_right
      fun h ↦ hwR ((Set.mem_singleton_iff.mp h) ▸ hx))

private theorem partOf_ncard_ne_two_of_mem_partOf {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P : StablePartition G k}
    (htwins : ∀ {u w : V}, u ≠ w → ({u, w} : Set V) ∈ P.parts → AreDominatingTwins G u w)
    (R : StablePartition G k) {v u : V} (hv : (P.partOf v).ncard ≠ 2) (hu : u ∈ R.partOf v) :
    (P.partOf u).ncard ≠ 2 := fun hu2 ↦ by
  obtain ⟨_, _, hP, htw⟩ := pair_twins_of_partOf_ncard_eq_two htwins hu2
  have hvR : v ∈ R.partOf u := (R.mem_partOf_iff.mp hu).symm ▸ R.mem_partOf_self v
  have heq : P.partOf v = P.partOf u := P.mem_partOf_iff.mp (hP ▸ htw.partOf_subset_pair R hvR)
  exact hv (heq ▸ hu2)

private theorem mem_flipPart_iff {V : Type*} {G : SimpleGraph V} {k : ℕ}
    {P : StablePartition G k}
    (htwins : ∀ {u w : V}, u ≠ w → ({u, w} : Set V) ∈ P.parts → AreDominatingTwins G u w)
    (R : StablePartition G k) {u v : V} :
    u ∈ flipPart P R v ↔ flipPart P R u = flipPart P R v := by
  refine ⟨fun hu ↦ ?_, fun heq ↦ heq ▸ mem_flipPart_self P R u⟩
  by_cases hv2 : (P.partOf v).ncard = 2
  · by_cases hRP : R.partOf v = P.partOf v
    · dsimp only [flipPart] at hu; rw [ite_eq_left hv2, ite_eq_left hRP] at hu
      rcases Set.mem_singleton_iff.mp hu with rfl; rfl
    · dsimp only [flipPart] at hu ⊢; rw [ite_eq_left hv2, ite_eq_right hRP] at hu ⊢
      have huP : P.partOf u = P.partOf v := P.mem_partOf_iff.mp hu
      have hu2 : (P.partOf u).ncard = 2 := huP ▸ hv2
      have hRu : R.partOf u ≠ P.partOf u := fun hRu_eq ↦ by
        have hv_in : v ∈ R.partOf u := hRu_eq ▸ huP ▸ P.mem_partOf_self v
        exact hRP ((R.mem_partOf_iff.mp hv_in).trans (hRu_eq.trans huP))
      rw [ite_eq_left hu2, ite_eq_right hRu, huP]
  · dsimp only [flipPart] at hu ⊢; rw [ite_eq_right hv2] at hu ⊢
    rw [ite_eq_right (partOf_ncard_ne_two_of_mem_partOf htwins R hv2 hu)]
    exact R.mem_partOf_iff.mp hu

private noncomputable def flipPartition {V : Type*} [Fintype V] {G : SimpleGraph V}
    (P : StablePartition G (Fintype.card V))
    (htwins : ∀ {u w : V}, u ≠ w → ({u, w} : Set V) ∈ P.parts → AreDominatingTwins G u w)
    (R : StablePartition G (Fintype.card V)) : StablePartition G (Fintype.card V) :=
  let _ := Classical.decEq (Set V)
  stablePartitionOfDisjointFinset G (Finset.univ.image (flipPart P R))
    (fun _ hs ↦ let ⟨v, _, hv⟩ := Finset.mem_image.mp hs; hv ▸ ⟨v, mem_flipPart_self P R v⟩)
    (fun _ hs₁ _ hs₂ hne ↦ Set.disjoint_left.mpr fun _ hx₁ hx₂ ↦ by
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hs₁
      obtain ⟨_, _, rfl⟩ := Finset.mem_image.mp hs₂
      exact hne (((mem_flipPart_iff htwins R).mp hx₁).symm.trans
        ((mem_flipPart_iff htwins R).mp hx₂)))
    (fun v ↦ ⟨flipPart P R v, Finset.mem_image_of_mem _ (Finset.mem_univ v),
      mem_flipPart_self P R v⟩)
    (fun _ hs ↦ let ⟨v, _, hv⟩ := Finset.mem_image.mp hs; hv ▸ isIndepSet_flipPart P R v)

private theorem partOf_flipPartition {V : Type*} [Fintype V] {G : SimpleGraph V}
    (P : StablePartition G (Fintype.card V))
    (htwins : ∀ {u w : V}, u ≠ w → ({u, w} : Set V) ∈ P.parts → AreDominatingTwins G u w)
    (R : StablePartition G (Fintype.card V)) (v : V) :
    (flipPartition P htwins R).partOf v = flipPart P R v := by
  classical
  exact StablePartition.partOf_eq_of_mem _ (Multiset.mem_coe.mpr (List.mem_append_left _
    (Finset.mem_toList.mpr (Finset.mem_image_of_mem _ (Finset.mem_univ v)))))
    (mem_flipPart_self P R v)

private theorem flipPartition_involutive {V : Type*} [Fintype V] {G : SimpleGraph V}
    (P : StablePartition G (Fintype.card V))
    (htwins : ∀ {u w : V}, u ≠ w → ({u, w} : Set V) ∈ P.parts → AreDominatingTwins G u w)
    (R : StablePartition G (Fintype.card V)) :
    flipPartition P htwins (flipPartition P htwins R) = R := by
  refine StablePartition.eq_of_forall_partOf_eq fun v ↦ ?_
  rw [partOf_flipPartition]
  by_cases hv2 : (P.partOf v).ncard = 2
  · rcases partOf_eq_or_eq_singleton_of_partOf_ncard_eq_two htwins R hv2 with hRP | hRs
    · have h1 : (flipPartition P htwins R).partOf v = {v} := by
        rw [partOf_flipPartition]; dsimp only [flipPart]
        rw [ite_eq_left hv2, ite_eq_left hRP]
      have hne : ({v} : Set V) ≠ P.partOf v := fun h ↦ by
        have := congr_arg Set.ncard h; simp [hv2] at this
      dsimp only [flipPart]; rw [ite_eq_left hv2, h1, ite_eq_right hne, hRP]
    · have hRP : R.partOf v ≠ P.partOf v := fun h ↦ by
        have := congr_arg Set.ncard (hRs.symm.trans h); simp [hv2] at this
      have h1 : (flipPartition P htwins R).partOf v = P.partOf v := by
        rw [partOf_flipPartition]; dsimp only [flipPart]
        rw [ite_eq_left hv2, ite_eq_right hRP]
      dsimp only [flipPart]; rw [ite_eq_left hv2, ite_eq_left h1, hRs]
  · have h1 : (flipPartition P htwins R).partOf v = R.partOf v := by
      rw [partOf_flipPartition]; dsimp only [flipPart]; rw [ite_eq_right hv2]
    dsimp only [flipPart]; rw [ite_eq_right hv2, h1]

private theorem flipPartition_self {V : Type*} [Fintype V] {G : SimpleGraph V}
    {P : StablePartition G (Fintype.card V)} (hle2 : ∀ s ∈ P.parts, s.ncard ≤ 2)
    (htwins : ∀ {u w : V}, u ≠ w → ({u, w} : Set V) ∈ P.parts → AreDominatingTwins G u w) :
    flipPartition P htwins P = singletonPartition G := by
  symm; refine singletonPartition_eq_of_forall_partOf_singleton fun v ↦ ?_
  rw [partOf_flipPartition]
  by_cases hv2 : (P.partOf v).ncard = 2
  · dsimp only [flipPart]; rw [ite_eq_left hv2, ite_eq_left rfl]
  · have hle : (P.partOf v).ncard ≤ 2 := hle2 _ (P.partOf_mem v)
    have hpos : 0 < (P.partOf v).ncard := (P.partOf_nonempty v).ncard_pos
    obtain ⟨a, ha⟩ := Set.ncard_eq_one.mp (by omega : (P.partOf v).ncard = 1)
    have hva : v = a := Set.mem_singleton_iff.mp (ha ▸ P.mem_partOf_self v)
    rw [← hva] at ha
    dsimp only [flipPart]; rw [ite_eq_right hv2, ha]

private theorem adjAt_flipPartition_iff {V : Type*} [Fintype V] {G : SimpleGraph V}
    (P : StablePartition G (Fintype.card V))
    (htwins : ∀ {u w : V}, u ≠ w → ({u, w} : Set V) ∈ P.parts → AreDominatingTwins G u w)
    (x : V) (R R' : StablePartition G (Fintype.card V)) :
    AdjAt G (Fintype.card V) x (flipPartition P htwins R) (flipPartition P htwins R') ↔
      AdjAt G (Fintype.card V) x R R' := by
  have hfwd : ∀ S S' : StablePartition G (Fintype.card V),
      AdjAt G (Fintype.card V) x S S' →
        AdjAt G (Fintype.card V) x (flipPartition P htwins S) (flipPartition P htwins S') := by
    intro S S' hSS'
    obtain ⟨hne, her⟩ := adjAt_iff.mp hSS'
    have hne' : flipPartition P htwins S ≠ flipPartition P htwins S' := fun h ↦ hne <| by
      have := congr_arg (flipPartition P htwins) h
      rwa [flipPartition_involutive, flipPartition_involutive] at this
    refine adjAt_iff.mpr ⟨hne', eraseVertex_eq_iff_forall_ne.mpr fun u hux ↦ ?_⟩
    rw [partOf_flipPartition, partOf_flipPartition]
    have her_u := eraseVertex_eq_iff_forall_ne.mp her u hux
    by_cases hu2 : (P.partOf u).ncard = 2
    · obtain ⟨w, _, hP, htw⟩ := pair_twins_of_partOf_ncard_eq_two htwins hu2
      by_cases hxP : x ∈ P.partOf u
      · have hxw : x = w := (Set.mem_insert_iff.mp (hP ▸ hxP)).resolve_left hux.symm
        subst hxw
        have hs : ∀ T : StablePartition G (Fintype.card V), flipPart P T u \ {x} = {u} := fun T ↦ by
          dsimp only [flipPart]; rw [ite_eq_left hu2]; split_ifs
          · exact sdiff_eq_left.mpr (Set.disjoint_singleton.mpr hux)
          · rw [hP]; ext y; simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
            exact ⟨fun ⟨hy, hyx⟩ ↦ hy.resolve_right hyx, fun hy ↦ ⟨Or.inl hy, hy ▸ hux⟩⟩
        exact (hs S).trans (hs S').symm
      · have hxS : x ∉ S.partOf u := fun h ↦ hxP (hP ▸ htw.partOf_subset_pair S h)
        have hxS' : x ∉ S'.partOf u := fun h ↦ hxP (hP ▸ htw.partOf_subset_pair S' h)
        have hSS' : S.partOf u = S'.partOf u := by
          rw [← sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hxS),
            ← sdiff_eq_left.mpr (Set.disjoint_singleton_right.mpr hxS'), her_u]
        simp [flipPart, hu2, hSS']
    · simpa [flipPart, hu2] using her_u
  exact ⟨fun h ↦ by have h' := hfwd _ _ h; rwa [flipPartition_involutive,
    flipPartition_involutive] at h', hfwd R R'⟩

private theorem sym2_map_involutive_eq_iff {α : Type*} {f : α → α} (hf : Function.Involutive f)
    (p : Sym2 α) (a b : α) : p.map f = s(f a, f b) ↔ p = s(a, b) :=
  ⟨fun h ↦ by
    have h' := congr_arg (Sym2.map f) h
    rw [Sym2.map_map, Sym2.map_mk] at h'
    have hid : f ∘ f = id := funext hf
    rw [hid] at h'; simpa [congr_fun Sym2.map_id', hf a, hf b] using h',
  fun h ↦ h ▸ rfl⟩

private noncomputable def flipBellMultigraphAut {V : Type*} [Fintype V] {G : SimpleGraph V}
    (P : StablePartition G (Fintype.card V))
    (htwins : ∀ {u w : V}, u ≠ w → ({u, w} : Set V) ∈ P.parts → AreDominatingTwins G u w) :
    (bellMultigraph G (Fintype.card V)).Iso (bellMultigraph G (Fintype.card V)) where
  vertexEquiv :=
    { toFun R := ⟨flipPartition P htwins R.1, mem_bellMultigraph_vertexSet _⟩
      invFun R := ⟨flipPartition P htwins R.1, mem_bellMultigraph_vertexSet _⟩
      left_inv R := Subtype.ext (flipPartition_involutive P htwins R.1)
      right_inv R := Subtype.ext (flipPartition_involutive P htwins R.1) }
  edgeEquiv :=
    { toFun x := ⟨(x.1.1.map (flipPartition P htwins), x.1.2), by
        obtain ⟨R, R', hp, hv⟩ := mem_bellMultigraph_edgeSet_iff.mp x.2
        exact mem_bellMultigraph_edgeSet_iff.mpr ⟨flipPartition P htwins R,
          flipPartition P htwins R', hp ▸ rfl,
          (adjAt_flipPartition_iff P htwins x.1.2 R R').mpr hv⟩⟩
      invFun y := ⟨(y.1.1.map (flipPartition P htwins), y.1.2), by
        obtain ⟨R, R', hp, hv⟩ := mem_bellMultigraph_edgeSet_iff.mp y.2
        exact mem_bellMultigraph_edgeSet_iff.mpr ⟨flipPartition P htwins R,
          flipPartition P htwins R', hp ▸ rfl,
          (adjAt_flipPartition_iff P htwins y.1.2 R R').mpr hv⟩⟩
      left_inv x := Subtype.ext (Prod.ext (by
        dsimp only
        rw [Sym2.map_map]
        have hid : (flipPartition P htwins ∘ flipPartition P htwins) = id :=
          funext (flipPartition_involutive P htwins)
        rw [hid]; exact congr_fun Sym2.map_id' x.1.1) rfl)
      right_inv y := Subtype.ext (Prod.ext (by
        dsimp only
        rw [Sym2.map_map]
        have hid : (flipPartition P htwins ∘ flipPartition P htwins) = id :=
          funext (flipPartition_involutive P htwins)
        rw [hid]; exact congr_fun Sym2.map_id' y.1.1) rfl) }
  map_isLink_iff x R R' := by
    rw [bellMultigraph_isLink, bellMultigraph_isLink]
    exact and_congr (sym2_map_involutive_eq_iff (flipPartition_involutive P htwins) x.1.1 R.1 R'.1)
      (adjAt_flipPartition_iff P htwins x.1.2 R.1 R'.1)

/-- Lemma `lem:involution-max-degree`: for any totally-doubled `n`-partition `P` maximizing
degree in `B_n(G)` among totally-doubled partitions, there exists an involutive automorphism
`Ψ : (bellMultigraph G n).Iso (bellMultigraph G n)` sending `P` to `singletonPartition G`. -/
theorem exists_bellMultigraph_aut_apply_eq_singletonPartition {V : Type*} [Fintype V]
    {G : SimpleGraph V} {P : StablePartition G (Fintype.card V)}
    (hP : IsTotallyDoubled G (Fintype.card V) P)
    [∀ Q', Fintype ((bellGraph G (Fintype.card V)).neighborSet Q')]
    (hmax : ∀ Q' : StablePartition G (Fintype.card V),
      IsTotallyDoubled G (Fintype.card V) Q' →
        (bellGraph G (Fintype.card V)).degree Q' ≤ (bellGraph G (Fintype.card V)).degree P) :
    ∃ Ψ : (bellMultigraph G (Fintype.card V)).Iso (bellMultigraph G (Fintype.card V)),
      Ψ.vertexEquiv ⟨P, mem_bellMultigraph_vertexSet P⟩ =
        ⟨singletonPartition G, mem_bellMultigraph_vertexSet (singletonPartition G)⟩ := by
  have hle2 : ∀ s ∈ P.parts, s.ncard ≤ 2 :=
    fun _ hs ↦ ncard_part_le_two_of_isTotallyDoubled hP hs
  have htwins : ∀ {u w : V}, u ≠ w → ({u, w} : Set V) ∈ P.parts → AreDominatingTwins G u w :=
    fun huw hmem ↦ areDominatingTwins_of_max_degree_isTotallyDoubled hP hmax huw hmem
  exact ⟨flipBellMultigraphAut P htwins, Subtype.ext (flipPartition_self hle2 htwins)⟩

end Papers.arxiv_2512_10177
