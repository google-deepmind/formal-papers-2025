module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Arun Anil, Manoj Changat, Tanja Dravec,
   Jeny Jacob, Lekshmi Kamal K. Sheela, Iztok Peterin, Polona Repolusk, Rishi Ranjan Singh, "On
   the stress transit function", arXiv:2502.09153, https://arxiv.org/abs/2502.09153. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_09153.Basic
public import PaperLib.Combinatorics.SimpleGraph.PartialCube.Wiener
public import PaperLib.Combinatorics.TravelGroupoid.Existence

/-!
# Stress-Extreme Vertices, Isometric Subgraphs, Geodetic Graphs, and Underlying Graphs

Formalizes the second half of Section 2 of Arun Anil, Manoj Changat, Tanja Dravec, Jeny Jacob,
Lekshmi Kamal K. Sheela, Iztok Peterin, Polona Repolusk, and Rishi Ranjan Singh,
*On the stress transit function* (`arXiv:2502.09153`), under standard Lean axioms:

1. **Neighbor sandwich & stress-extreme vertices (Lemma 11 & Theorem 12)**:
   `exists_adj_mem_stressInterval`, `isStressExtremeIn_imp_edist_le_two`,
   `isStressExtreme_iff_edist_le_two`,
   `isStressExtremeIn_iff_edist_le_two_of_isGeodesicallyConvexSet`,
   `isStressExtreme_of_forall_adj_adj_or_common`, `isStressExtremeIn_of_forall_adj`, and a
   `5`-vertex counterexample `exists_isStressConvex_not_isStressExtremeIn_of_edist_le_two`
   showing that the converse of Theorem 12 holds when `K = V(G)` or `K` is geodesically convex,
   whereas mere `s`-convexity of `K` does not force the Lemma 11 neighbors to lie in `K`.
2. **Isometric subgraphs are `s`-convex (Proposition 13)**:
   `Subgraph.IsIsometric.isStressConvex` and `IsIsometricSet.isStressConvex`.
3. **Geodetic graphs and `S_G = I_G` (Proposition 14)**:
   `isGeodetic_iff_stressInterval_eq_geodesicInterval`.
4. **Underlying graph `G_S` of the stress transit function (Proposition 15)**:
   `stressUnderlyingGraph`, `le_stressUnderlyingGraph`, `stressUnderlyingGraph_eq_of_isGeodetic`,
   and `nonempty_iso_stressUnderlyingGraph_iff_isGeodetic`.

## Source correspondence

- `main.tex`, Section 2: Lemma 11 (`\label{l:neighbors}`),
  Theorem 12 (`\label{thm: extreme}`), Proposition 13 (`\label{l:isometricISconvex}`),
  Proposition 14 (`\label{p:S eq I}`), and Proposition 15 (`\label{p:underlyingIsomorphic}`).

## Formalization notes

- Theorem 12 (`\label{thm: extreme}`, line 249 of `arXiv:2502.09153v1`): the necessity
  direction holds for every `s`-convex set `K`, and the full equivalence holds when `K = V(G)`
  or when `K` is geodesically convex, whereas for an arbitrary `s`-convex subset `K` the
  neighbors `x, y` produced by Lemma 11 need not lie in `K` (witnessed by `G` on `Fin 5` with
  edges `{0,1}, {0,2}, {1,3}, {2,3}, {3,4}`, `K = {0, 3, 4}`, and `v = 3`).
-/

@[expose] public section

namespace Papers.arxiv_2502_09153

open SimpleGraph

/-! ### 1. Neighbor Sandwich and Stress-Extreme Vertices (Lemma 11 & Theorem 12) -/

section ExtremeVertices

variable {V : Type*}

/-- **Lemma 11**: if an interior vertex `a ∈ S_G(u, v) \ {u, v}` lies on every shortest `u,v`-walk,
then `a` has two neighbors `x, y` in `G` such that `a ∈ S_G(x, y)`. -/
theorem exists_adj_mem_stressInterval {G : SimpleGraph V} {u v a : V}
    (ha : a ∈ stressInterval G u v) (hau : a ≠ u) (hav : a ≠ v) :
    ∃ x y : V, G.Adj a x ∧ G.Adj a y ∧ a ∈ stressInterval G x y := by
  obtain ⟨huv, ha_all⟩ := mem_stressInterval.mp ha
  obtain ⟨p, hp⟩ := huv.exists_walk_length_eq_dist
  obtain ⟨p₁, p₂, hp_eq⟩ := Walk.mem_support_iff_exists_append.mp (ha_all p hp)
  have hp' : (p₁.append p₂).IsGeodesic := hp_eq ▸ hp
  cases p₁ using Walk.concatRec with
  | Hnil => exact absurd rfl hau
  | @Hconcat _ x _ p₁' hx_a =>
    cases p₂ with
    | nil => exact absurd rfl hav
    | @cons _ y _ ha_y p₂' =>
      refine ⟨x, y, hx_a.symm, ha_y, hx_a.reachable.trans ha_y.reachable, fun q hq ↦ ?_⟩
      let s : G.Walk x y := Walk.cons hx_a (Walk.cons ha_y Walk.nil)
      have hg_split :
          p₁'.append (s.append p₂') = (p₁'.concat hx_a).append (Walk.cons ha_y p₂') := by
        rw [Walk.concat_append]
        rfl
      have hs_geo : s.IsGeodesic := by
        have hsub : s.IsSubwalk (p₁'.append (s.append p₂')) :=
          (Walk.isSubwalk_of_append_left rfl).trans (Walk.isSubwalk_of_append_right rfl)
        exact (hg_split ▸ hp').of_isSubwalk hsub
      by_contra haq
      let g' : G.Walk u v := p₁'.append (q.append p₂')
      have hg'_geo : g'.IsGeodesic := by
        change g'.length = G.dist u v
        have hglen : (p₁'.append (s.append p₂')).length = G.dist u v := hg_split ▸ hp'
        have hqlen : q.length = s.length := hq.trans hs_geo.symm
        simpa [g', Walk.length_append, hqlen] using hglen
      have ha_in_g' : a ∈ g'.support := ha_all g' hg'_geo
      have hnodup : (p₁'.append (s.append p₂')).support.Nodup :=
        (hg_split ▸ hp').isPath.support_nodup
      rw [Walk.support_append, List.nodup_append'] at hnodup
      have ha_not_p₁' : a ∉ p₁'.support := fun ha₁ ↦
        hnodup.2.2 ha₁ (by simp [s])
      have ha_not_p₂' : a ∉ p₂'.support := by
        intro ha₂
        have hnodup₂ : (s.append p₂').support.Nodup :=
          ((hg_split ▸ hp').of_isSubwalk
            (Walk.isSubwalk_of_append_right rfl)).isPath.support_nodup
        rw [Walk.support_append, List.nodup_append'] at hnodup₂
        by_cases hay : a = y
        · subst hay; exact ha_y.ne rfl
        · have ha_tail : a ∈ p₂'.support.tail :=
            (List.mem_cons.mp (by simpa using ha₂)).resolve_left hay
          exact hnodup₂.2.2 (by simp [s]) ha_tail
      simp only [g', Walk.mem_support_append_iff] at ha_in_g'
      rcases ha_in_g' with ha₁ | haq' | ha₂
      · exact ha_not_p₁' ha₁
      · exact haq haq'
      · exact ha_not_p₂' ha₂

private lemma walk_induce_length {G : SimpleGraph V} (s : Set V) :
    ∀ {u v : V} (q : G.Walk u v) (hq : ∀ z ∈ q.support, z ∈ s),
      (q.induce s hq).length = q.length
  | _, _, .nil, _ => rfl
  | _, _, .cons _ w, hq => by
    simp [Walk.induce, walk_induce_length s w]

private lemma mem_stressInterval_of_edist_induce_compl_gt_two {G : SimpleGraph V} {v x y : V}
    (hx : G.Adj v x) (hy : G.Adj v y)
    (hgt : ¬(G.induce ({v}ᶜ : Set V)).edist ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ ≤ 2) :
    v ∈ stressInterval G x y := by
  let p₀ : G.Walk x y := Walk.cons hx.symm (Walk.cons hy Walk.nil)
  refine ⟨⟨p₀⟩, fun q hq ↦ ?_⟩
  by_contra hvq
  have hsub : ∀ z ∈ q.support, z ∈ ({v}ᶜ : Set V) := fun z hz hzv ↦ hvq (hzv ▸ hz)
  let q' : (G.induce ({v}ᶜ : Set V)).Walk ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ := q.induce ({v}ᶜ : Set V) hsub
  have hq'_len : q'.length ≤ 2 := by
    have hq_le : q.length ≤ p₀.length := hq.le.trans (dist_le p₀)
    dsimp [q']
    rw [walk_induce_length]
    exact hq_le.trans (by simp [p₀])
  have hed : (G.induce ({v}ᶜ : Set V)).edist ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ ≤ 2 := by
    calc (G.induce ({v}ᶜ : Set V)).edist ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ ≤ q'.length := edist_le q'
      _ ≤ 2 := by exact_mod_cast hq'_len
  exact hgt hed

/-- **Theorem 12 (necessity)**: if `v` is an `s`-extreme vertex of `K` in `G`, then `v ∈ K` and
every two neighbors `x, y` of `v` in `K` have extended distance at most `2` in `G - {v}`. -/
theorem isStressExtremeIn_imp_edist_le_two {G : SimpleGraph V} {K : Set V} {v : V}
    (hv : IsStressExtremeIn G K v) :
    v ∈ K ∧
      ∀ x ∈ K, ∀ (hx : G.Adj v x), ∀ y ∈ K, ∀ (hy : G.Adj v y),
        (G.induce ({v}ᶜ : Set V)).edist ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ ≤ 2 := by
  obtain ⟨hvK, hKv⟩ := isStressExtremeIn_iff.mp hv
  refine ⟨hvK, fun x hxK hx y hyK hy ↦ ?_⟩
  by_contra hgt
  have hv_mem : v ∈ stressInterval G x y :=
    mem_stressInterval_of_edist_induce_compl_gt_two hx hy hgt
  have hxKv : x ∈ K \ {v} := ⟨hxK, hx.ne'⟩
  have hyKv : y ∈ K \ {v} := ⟨hyK, hy.ne'⟩
  exact (hKv hxKv hyKv hv_mem).2 rfl

/-- **Theorem 12 (global `s`-extreme characterization)**: a vertex `v` of `G` is `s`-extreme
(`V(G) \ {v}` is `s`-convex) if and only if every two neighbors `x, y` of `v` have extended
distance at most `2` in `G - {v}`. -/
theorem isStressExtreme_iff_edist_le_two (G : SimpleGraph V) (v : V) :
    IsStressExtreme G v ↔
      ∀ (x : V) (hx : G.Adj v x) (y : V) (hy : G.Adj v y),
        (G.induce ({v}ᶜ : Set V)).edist ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ ≤ 2 := by
  constructor
  · intro hv x hx y hy
    exact (isStressExtremeIn_imp_edist_le_two hv).2 x (Set.mem_univ x) hx y (Set.mem_univ y) hy
  · intro hall
    rw [isStressExtreme_iff]
    intro a b ha hb z hz hzv
    subst hzv
    obtain ⟨x, y, hx, hy, hv_xy⟩ := exists_adj_mem_stressInterval hz (Ne.symm ha) (Ne.symm hb)
    obtain ⟨_, hv_all⟩ := mem_stressInterval.mp hv_xy
    have hed : (G.induce ({z}ᶜ : Set V)).edist ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ ≤ 2 := hall x hx y hy
    have hreach : (G.induce ({z}ᶜ : Set V)).Reachable ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ :=
      edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (by simp) hed)
    obtain ⟨q', hq'⟩ := hreach.exists_walk_length_eq_dist
    have hdist_le : (G.induce ({z}ᶜ : Set V)).dist ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ ≤ 2 := by
      simpa [SimpleGraph.dist] using ENat.toNat_le_toNat hed (by simp)
    have hq'_le : q'.length ≤ 2 := hq'.le.trans hdist_le
    let q : G.Walk x y := q'.map (Embedding.induce ({z}ᶜ : Set V)).toHom
    let p₀ : G.Walk x y := Walk.cons hx.symm (Walk.cons hy Walk.nil)
    have hdist_xy : G.dist x y = 2 := by
      apply le_antisymm
      · simpa [p₀] using dist_le p₀
      · by_contra hlt
        have hle1 : G.dist x y ≤ 1 := by omega
        rcases Nat.le_one_iff_eq_zero_or_eq_one.mp hle1 with hd0 | hd1
        · obtain rfl : x = y := (Reachable.dist_eq_zero_iff ⟨p₀⟩).mp hd0
          have hv_nil := hv_all Walk.nil (by simp)
          simp at hv_nil
          exact hx.ne' hv_nil.symm
        · have hadj_xy : G.Adj x y := G.dist_eq_one_iff_adj.mp hd1
          have hv_edge := hv_all hadj_xy.toWalk (Walk.isGeodesic_cons_nil hadj_xy)
          simp only [Adj.toWalk, Walk.support_cons, Walk.support_nil, List.mem_cons,
            List.not_mem_nil, or_false] at hv_edge
          rcases hv_edge with rfl | rfl
          · exact hx.ne rfl
          · exact hy.ne rfl
    have hq_geo : q.IsGeodesic := by
      change q.length = G.dist x y
      apply le_antisymm
      · have hmap_len : (q'.map (Embedding.induce ({z}ᶜ : Set V)).toHom).length ≤ G.dist x y := by
          rw [Walk.length_map]
          omega
        exact hmap_len
      · exact dist_le q
    have hv_in_q : z ∈ (q'.map (Embedding.induce ({z}ᶜ : Set V)).toHom).support := hv_all q hq_geo
    rw [Walk.support_map, List.mem_map] at hv_in_q
    obtain ⟨w, _, hwz⟩ := hv_in_q
    exact w.2 hwz

/-- **Theorem 12 (geodesically convex sets)**: when `K` is geodesically convex in `G`, a vertex
`v` is `s`-extreme in `K` if and only if `v ∈ K` and every two neighbors `x, y` of `v` in `K` have
extended distance at most `2` in `G - {v}`. -/
theorem isStressExtremeIn_iff_edist_le_two_of_isGeodesicallyConvexSet {G : SimpleGraph V}
    {K : Set V} (hK : PaperLib.SimpleGraph.IsGeodesicallyConvexSet G K) (v : V) :
    IsStressExtremeIn G K v ↔
      v ∈ K ∧
        ∀ x ∈ K, ∀ (hx : G.Adj v x), ∀ y ∈ K, ∀ (hy : G.Adj v y),
          (G.induce ({v}ᶜ : Set V)).edist ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ ≤ 2 := by
  refine ⟨isStressExtremeIn_imp_edist_le_two, fun ⟨hvK, hall⟩ ↦ ⟨hvK, fun a b ha hb z hz ↦ ?_⟩⟩
  obtain ⟨hab, hz_all⟩ := mem_stressInterval.mp hz
  obtain ⟨p, hp⟩ := hab.exists_walk_length_eq_dist
  have hzK : z ∈ K :=
    (PaperLib.SimpleGraph.isGeodesicallyConvexSet_iff_walk_length_eq_dist.mp hK)
      ha.1 hb.1 p hp z (hz_all p hp)
  refine ⟨hzK, fun hzv ↦ ?_⟩
  subst hzv
  obtain ⟨p₁, p₂, hp_eq⟩ := Walk.mem_support_iff_exists_append.mp (hz_all p hp)
  have hp' : (p₁.append p₂).IsGeodesic := hp_eq ▸ hp
  cases p₁ using Walk.concatRec with
  | Hnil => exact ha.2 rfl
  | @Hconcat _ x _ p₁' hx_z =>
    cases p₂ with
    | nil => exact hb.2 rfl
    | @cons _ y _ hz_y p₂' =>
      have hx_in_p : x ∈ p.support := by
        rw [hp_eq, Walk.mem_support_append_iff]
        exact Or.inl (by simp)
      have hy_in_p : y ∈ p.support := by
        rw [hp_eq, Walk.mem_support_append_iff]
        exact Or.inr (by simp)
      have hxK : x ∈ K :=
        (PaperLib.SimpleGraph.isGeodesicallyConvexSet_iff_walk_length_eq_dist.mp hK)
          ha.1 hb.1 p hp x hx_in_p
      have hyK : y ∈ K :=
        (PaperLib.SimpleGraph.isGeodesicallyConvexSet_iff_walk_length_eq_dist.mp hK)
          ha.1 hb.1 p hp y hy_in_p
      have hed : (G.induce ({z}ᶜ : Set V)).edist ⟨x, hx_z.ne⟩ ⟨y, hz_y.ne'⟩ ≤ 2 :=
        hall x hxK hx_z.symm y hyK hz_y
      have hreach : (G.induce ({z}ᶜ : Set V)).Reachable ⟨x, hx_z.ne⟩ ⟨y, hz_y.ne'⟩ :=
        edist_ne_top_iff_reachable.mp (ne_top_of_le_ne_top (by simp) hed)
      obtain ⟨q', hq'⟩ := hreach.exists_walk_length_eq_dist
      have hdist_le : (G.induce ({z}ᶜ : Set V)).dist ⟨x, hx_z.ne⟩ ⟨y, hz_y.ne'⟩ ≤ 2 := by
        simpa [SimpleGraph.dist] using ENat.toNat_le_toNat hed (by simp)
      have hq'_le : q'.length ≤ 2 := hq'.le.trans hdist_le
      let s : G.Walk x y := Walk.cons hx_z (Walk.cons hz_y Walk.nil)
      have hg_split :
          p₁'.append (s.append p₂') = (p₁'.concat hx_z).append (Walk.cons hz_y p₂') := by
        rw [Walk.concat_append]
        rfl
      have hs_geo : s.IsGeodesic := by
        have hsub : s.IsSubwalk (p₁'.append (s.append p₂')) :=
          (Walk.isSubwalk_of_append_left rfl).trans (Walk.isSubwalk_of_append_right rfl)
        exact (hg_split ▸ hp').of_isSubwalk hsub
      let q : G.Walk x y := q'.map (Embedding.induce ({z}ᶜ : Set V)).toHom
      have hq_geo : q.IsGeodesic := by
        change q.length = G.dist x y
        apply le_antisymm
        · have hmap_len : (q'.map (Embedding.induce ({z}ᶜ : Set V)).toHom).length ≤ G.dist x y := by
            rw [Walk.length_map]
            have hs_dist : s.length = G.dist x y := hs_geo
            simp only [s, Walk.length_cons, Walk.length_nil] at hs_dist
            omega
          exact hmap_len
        · exact dist_le q
      let g' : G.Walk a b := p₁'.append (q.append p₂')
      have hg'_geo : g'.IsGeodesic := by
        change g'.length = G.dist a b
        have hglen : (p₁'.append (s.append p₂')).length = G.dist a b := hg_split ▸ hp'
        have hqlen : q.length = s.length := hq_geo.trans hs_geo.symm
        simpa [g', Walk.length_append, hqlen] using hglen
      have hz_in_g' : z ∈ g'.support := hz_all g' hg'_geo
      have hnodup : (p₁'.append (s.append p₂')).support.Nodup :=
        (hg_split ▸ hp').isPath.support_nodup
      rw [Walk.support_append, List.nodup_append'] at hnodup
      have hz_not_p₁' : z ∉ p₁'.support := fun hz₁ ↦
        hnodup.2.2 hz₁ (by simp [s])
      have hz_not_p₂' : z ∉ p₂'.support := by
        intro hz₂
        have hnodup₂ : (s.append p₂').support.Nodup :=
          ((hg_split ▸ hp').of_isSubwalk
            (Walk.isSubwalk_of_append_right rfl)).isPath.support_nodup
        rw [Walk.support_append, List.nodup_append'] at hnodup₂
        by_cases hzy : z = y
        · subst hzy; exact hz_y.ne rfl
        · have hz_tail : z ∈ p₂'.support.tail :=
            (List.mem_cons.mp (by simpa using hz₂)).resolve_left hzy
          exact hnodup₂.2.2 (by simp [s]) hz_tail
      have hz_not_q : z ∉ q.support := by
        intro hzq
        have hzq' : z ∈ (q'.map (Embedding.induce ({z}ᶜ : Set V)).toHom).support := hzq
        rw [Walk.support_map, List.mem_map] at hzq'
        obtain ⟨w, _, hwz⟩ := hzq'
        exact w.2 hwz
      simp only [g', Walk.mem_support_append_iff] at hz_in_g'
      rcases hz_in_g' with hz₁ | hzq | hz₂
      · exact hz_not_p₁' hz₁
      · exact hz_not_q hzq
      · exact hz_not_p₂' hz₂

/-- Sufficient condition for a vertex `v` to be globally `s`-extreme in `G`: every two neighbors
`x, y` of `v` are equal, adjacent, or share a common neighbor `w ≠ v`. -/
theorem isStressExtreme_of_forall_adj_adj_or_common {G : SimpleGraph V} {v : V}
    (hall : ∀ x y : V, G.Adj v x → G.Adj v y → x = y ∨ G.Adj x y ∨ ∃ w ≠ v, G.Adj x w ∧ G.Adj w y) :
    IsStressExtreme G v := by
  rw [isStressExtreme_iff_edist_le_two]
  intro x hx y hy
  rcases hall x y hx hy with rfl | hxy | ⟨w, hwv, hxw, hwy⟩
  · simp
  · let p : (G.induce ({v}ᶜ : Set V)).Walk ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ :=
      Walk.cons (by exact hxy) Walk.nil
    calc (G.induce ({v}ᶜ : Set V)).edist ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ ≤ p.length := edist_le p
      _ = (1 : ℕ) := rfl
      _ ≤ 2 := by decide
  · let p : (G.induce ({v}ᶜ : Set V)).Walk ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ :=
      Walk.cons (v := ⟨w, Set.mem_compl_singleton_iff.mpr hwv⟩)
        (by exact hxw) (Walk.cons (by exact hwy) Walk.nil)
    calc (G.induce ({v}ᶜ : Set V)).edist ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ ≤ p.length := edist_le p
      _ = (2 : ℕ) := rfl
      _ ≤ 2 := le_rfl

/-- Sufficient condition for `v ∈ K` to be `s`-extreme in an `s`-convex set `K`: every two
`G`-neighbors `x, y` of `v` are equal, adjacent, or share a common neighbor `w ≠ v`. -/
theorem isStressExtremeIn_of_forall_adj {G : SimpleGraph V} {K : Set V} (hK : IsStressConvex G K)
    {v : V} (hvK : v ∈ K)
    (hall : ∀ x y : V, G.Adj v x → G.Adj v y → x = y ∨ G.Adj x y ∨ ∃ w ≠ v, G.Adj x w ∧ G.Adj w y) :
    IsStressExtremeIn G K v := by
  have hv_univ : IsStressExtreme G v := isStressExtreme_of_forall_adj_adj_or_common hall
  refine ⟨hvK, fun a b ha hb z hz ↦ ⟨hK ha.1 hb.1 hz, fun hzv ↦ ?_⟩⟩
  exact (isStressExtreme_iff.mp hv_univ (fun h ↦ ha.2 h) (fun h ↦ hb.2 h) hz) hzv

private def thm12CounterexampleGraph : SimpleGraph (Fin 5) where
  Adj u v :=
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    (v = 0 ∧ (u = 1 ∨ u = 2)) ∨
    (u = 3 ∧ (v = 1 ∨ v = 2 ∨ v = 4)) ∨
    (v = 3 ∧ (u = 1 ∨ u = 2 ∨ u = 4))
  symm := ⟨by decide⟩
  loopless := ⟨by decide⟩

private instance instDecidableRelThm12Counterexample :
    DecidableRel thm12CounterexampleGraph.Adj :=
  inferInstanceAs (DecidableRel fun u v : Fin 5 ↦
    (u = 0 ∧ (v = 1 ∨ v = 2)) ∨
    (v = 0 ∧ (u = 1 ∨ u = 2)) ∨
    (u = 3 ∧ (v = 1 ∨ v = 2 ∨ v = 4)) ∨
    (v = 3 ∧ (u = 1 ∨ u = 2 ∨ u = 4)))

private lemma thm12Counterexample_dist_zero_three :
    thm12CounterexampleGraph.dist 0 3 = 2 := by
  let p : thm12CounterexampleGraph.Walk 0 3 :=
    Walk.cons (u := 0) (v := 1) (w := 3) (by decide) (Walk.cons (by decide) Walk.nil)
  have hreach : thm12CounterexampleGraph.Reachable 0 3 := ⟨p⟩
  apply le_antisymm
  · simpa [p] using dist_le p
  · have hne0 : thm12CounterexampleGraph.dist 0 3 ≠ 0 := fun h ↦
      absurd (hreach.dist_eq_zero_iff.mp h) (by decide)
    have hne1 : thm12CounterexampleGraph.dist 0 3 ≠ 1 := fun h ↦
      absurd (thm12CounterexampleGraph.dist_eq_one_iff_adj.mp h) (by decide)
    omega

private lemma thm12Counterexample_dist_zero_four :
    thm12CounterexampleGraph.dist 0 4 = 3 := by
  let p : thm12CounterexampleGraph.Walk 0 4 :=
    Walk.cons (u := 0) (v := 1) (w := 4) (by decide)
      (Walk.cons (u := 1) (v := 3) (w := 4) (by decide) (Walk.cons (by decide) Walk.nil))
  have hreach : thm12CounterexampleGraph.Reachable 0 4 := ⟨p⟩
  apply le_antisymm
  · simpa [p] using dist_le p
  · by_contra hlt
    obtain ⟨g, hg⟩ := hreach.exists_walk_length_eq_dist
    have hglen : g.length ≤ 2 := by omega
    cases g with
    | @cons _ w₁ _ h01 g₁ =>
      cases g₁ with
      | nil => exact absurd h01 (by decide)
      | @cons _ w₂ _ h12 g₂ =>
        cases g₂ with
        | nil =>
          clear hg hglen
          fin_cases w₁ <;> revert h01 h12 <;> decide
        | cons _ _ =>
          simp at hglen

/-- **Counterexample to the unguarded converse of Theorem 12**: on the `5`-vertex graph `G` with
edges `{0,1}, {0,2}, {1,3}, {2,3}, {3,4}`, the subset `K = {0, 3, 4}` is `s`-convex and `v = 3 ∈ K`
satisfies `d_{G - {v}}(x, y) ≤ 2` for all `x, y ∈ N_{G[K]}(v)` (since `N_{G[K]}(3) = {4}`), yet `3`
is not `s`-extreme in `K` because `3 ∈ S_G(0, 4)`. -/
theorem exists_isStressConvex_not_isStressExtremeIn_of_edist_le_two :
    ∃ (G : SimpleGraph (Fin 5)) (K : Set (Fin 5)) (v : Fin 5),
      IsStressConvex G K ∧
      (v ∈ K ∧ ∀ x ∈ K, ∀ (hx : G.Adj v x), ∀ y ∈ K, ∀ (hy : G.Adj v y),
        (G.induce ({v}ᶜ : Set (Fin 5))).edist ⟨x, hx.ne'⟩ ⟨y, hy.ne'⟩ ≤ 2) ∧
      ¬IsStressExtremeIn G K v := by
  let G := thm12CounterexampleGraph
  let K : Set (Fin 5) := {0, 3, 4}
  refine ⟨G, K, 3, ?_, ?_, ?_⟩
  · have h03 : stressInterval G 0 3 ⊆ K := by
      intro z ⟨_, hz⟩
      let p₁ : G.Walk 0 3 :=
        Walk.cons (u := 0) (v := 1) (w := 3) (by decide) (Walk.cons (by decide) Walk.nil)
      let p₂ : G.Walk 0 3 :=
        Walk.cons (u := 0) (v := 2) (w := 3) (by decide) (Walk.cons (by decide) Walk.nil)
      have hp₁_geo : p₁.IsGeodesic := by
        rw [Walk.isGeodesic_iff, thm12Counterexample_dist_zero_three]
        simp [p₁]
      have hp₂_geo : p₂.IsGeodesic := by
        rw [Walk.isGeodesic_iff, thm12Counterexample_dist_zero_three]
        simp [p₂]
      have hzp₁ := hz p₁ hp₁_geo
      have hzp₂ := hz p₂ hp₂_geo
      simp only [p₁, p₂, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hzp₁ hzp₂
      fin_cases z <;> simp_all [K]
    have h04 : stressInterval G 0 4 ⊆ K := by
      intro z ⟨_, hz⟩
      let p₁ : G.Walk 0 4 :=
        Walk.cons (u := 0) (v := 1) (w := 4) (by decide)
          (Walk.cons (u := 1) (v := 3) (w := 4) (by decide) (Walk.cons (by decide) Walk.nil))
      let p₂ : G.Walk 0 4 :=
        Walk.cons (u := 0) (v := 2) (w := 4) (by decide)
          (Walk.cons (u := 2) (v := 3) (w := 4) (by decide) (Walk.cons (by decide) Walk.nil))
      have hp₁_geo : p₁.IsGeodesic := by
        rw [Walk.isGeodesic_iff, thm12Counterexample_dist_zero_four]
        simp [p₁]
      have hp₂_geo : p₂.IsGeodesic := by
        rw [Walk.isGeodesic_iff, thm12Counterexample_dist_zero_four]
        simp [p₂]
      have hzp₁ := hz p₁ hp₁_geo
      have hzp₂ := hz p₂ hp₂_geo
      simp only [p₁, p₂, Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
        or_false] at hzp₁ hzp₂
      fin_cases z <;> simp_all [K]
    intro a b ha hb
    simp only [K, Set.mem_insert_iff, Set.mem_singleton_iff] at ha hb
    rcases ha with rfl | rfl | rfl <;> rcases hb with rfl | rfl | rfl
    · simp [K]
    · exact h03
    · exact h04
    · rw [stressInterval_comm]; exact h03
    · simp [K]
    · rw [stressInterval_of_adj (by decide)]
      intro z hz; fin_cases z <;> simp_all [K]
    · rw [stressInterval_comm]; exact h04
    · rw [stressInterval_of_adj (by decide)]
      intro z hz; fin_cases z <;> simp_all [K]
    · simp [K]
  · refine ⟨by simp [K], fun x hxK hx y hyK hy ↦ ?_⟩
    have hx4 : x = 4 := by
      simp only [K, Set.mem_insert_iff, Set.mem_singleton_iff] at hxK
      rcases hxK with rfl | rfl | rfl
      · exact absurd hx (by decide)
      · exact absurd hx (by decide)
      · rfl
    have hy4 : y = 4 := by
      simp only [K, Set.mem_insert_iff, Set.mem_singleton_iff] at hyK
      rcases hyK with rfl | rfl | rfl
      · exact absurd hy (by decide)
      · exact absurd hy (by decide)
      · rfl
    subst hx4 hy4
    simp
  · intro hExt
    have h3_in_04 : (3 : Fin 5) ∈ stressInterval G 0 4 := by
      let p₀ : G.Walk 0 4 :=
        Walk.cons (u := 0) (v := 1) (w := 4) (by decide)
          (Walk.cons (u := 1) (v := 3) (w := 4) (by decide) (Walk.cons (by decide) Walk.nil))
      refine ⟨⟨p₀⟩, fun q hq ↦ ?_⟩
      have hqlen : q.length = 3 := hq.trans thm12Counterexample_dist_zero_four
      cases q with
      | @cons _ w₁ _ h01 q₁ =>
        cases q₁ with
        | nil => simp at hqlen
        | @cons _ w₂ _ h12 q₂ =>
          cases q₂ with
          | nil => simp at hqlen
          | @cons _ w₃ _ h23 q₃ =>
            cases q₃ with
            | cons _ _ => simp at hqlen
            | nil =>
              clear hq hqlen
              simp only [Walk.support_cons, Walk.support_nil, List.mem_cons, List.not_mem_nil,
                or_false]
              fin_cases w₁ <;> fin_cases w₂ <;> dsimp only <;> revert h01 h12 h23 <;> decide
    have h0Kv : (0 : Fin 5) ∈ K \ {3} := by simp [K]
    have h4Kv : (4 : Fin 5) ∈ K \ {3} := by simp [K]
    exact (hExt.2 h0Kv h4Kv h3_in_04).2 rfl

end ExtremeVertices

/-! ### 2. Isometric Subgraphs are Stress Convex (Proposition 13) -/

section IsometricSubgraphs

variable {V : Type*}

/-- **Proposition 13**: the vertex set of every isometric subgraph `H : G.Subgraph` is stress
convex in `G`. -/
theorem Subgraph.IsIsometric.isStressConvex {G : SimpleGraph V} {H : G.Subgraph}
    (hH : PaperLib.SimpleGraph.Subgraph.IsIsometric H) : IsStressConvex G H.verts := by
  intro u v hu hv x hx
  obtain ⟨huv, hx_all⟩ := mem_stressInterval.mp hx
  have hed_eq : H.coe.edist ⟨u, hu⟩ ⟨v, hv⟩ = G.edist u v := hH ⟨u, hu⟩ ⟨v, hv⟩
  have hne_top : H.coe.edist ⟨u, hu⟩ ⟨v, hv⟩ ≠ ⊤ := by
    rw [hed_eq, edist_ne_top_iff_reachable]
    exact huv
  obtain ⟨pH, hpH⟩ := (edist_ne_top_iff_reachable.mp hne_top).exists_walk_length_eq_dist
  let p : G.Walk u v := pH.map H.hom
  have hp_geo : p.IsGeodesic := by
    change (pH.map H.hom).length = G.dist u v
    rw [Walk.length_map, hpH, hH.dist_eq ⟨u, hu⟩ ⟨v, hv⟩]
  have hxp : x ∈ (pH.map H.hom).support := hx_all p hp_geo
  rw [Walk.support_map, List.mem_map] at hxp
  obtain ⟨y, _, hyx⟩ := hxp
  exact hyx ▸ y.2

/-- **Proposition 13 (vertex-subset form)**: every isometric subset `S : Set V` of `G` is stress
convex in `G`. -/
theorem IsIsometricSet.isStressConvex {G : SimpleGraph V} {S : Set V}
    (hS : PaperLib.SimpleGraph.IsIsometricSet G S) : IsStressConvex G S := by
  have hH : PaperLib.SimpleGraph.Subgraph.IsIsometric ((⊤ : G.Subgraph).induce S) :=
    PaperLib.SimpleGraph.Subgraph.isIsometric_induce_top_iff.mpr hS
  simpa using Subgraph.IsIsometric.isStressConvex hH

end IsometricSubgraphs

/-! ### 3. Geodetic Graphs and Equality of `S_G` and `I_G` (Proposition 14) -/

section GeodeticCharacterization

variable {V : Type*}

private lemma getVert_dist_eq_of_isGeodesic_aux {G : SimpleGraph V} {u v x : V} {p : G.Walk u v}
    (hp : p.IsGeodesic) (hx : x ∈ p.support) :
    p.getVert (G.dist u x) = x := by
  obtain ⟨q₁, q₂, rfl⟩ := Walk.mem_support_iff_exists_append.mp hx
  have hd : G.dist u x = q₁.length := hp.of_append_left.symm
  rw [hd, Walk.getVert_append]
  simp

private lemma walk_drop_length_le {G : SimpleGraph V} :
    ∀ {u v : V} (p : G.Walk u v) (d : ℕ), (p.drop d).length ≤ p.length - d
  | _, _, .nil, 0 => le_rfl
  | _, _, .nil, _ + 1 => by simp [Walk.drop]
  | _, _, .cons _ _, 0 => le_rfl
  | _, _, .cons _ q, d + 1 => by
    simp only [Walk.drop, Walk.length_cons, Nat.add_sub_add_right]
    exact walk_drop_length_le q d

private lemma dist_getVert_of_isGeodesic_aux {G : SimpleGraph V} {u v : V} (p : G.Walk u v)
    (hp : p.IsGeodesic) {d : ℕ} (hd : d ≤ p.length) :
    G.dist u (p.getVert d) = d := by
  have hle : G.dist u (p.getVert d) ≤ d := by
    simpa [Walk.take_length, Nat.min_eq_left hd] using dist_le (p.take d)
  have hge : d ≤ G.dist u (p.getVert d) := by
    have hr₁ : G.Reachable u (p.getVert d) := ⟨p.take d⟩
    have hr₂ : G.Reachable (p.getVert d) v := ⟨p.drop d⟩
    have h1 : G.dist u v ≤ G.dist u (p.getVert d) + G.dist (p.getVert d) v := by
      obtain ⟨r₁, hr₁'⟩ := hr₁.exists_walk_length_eq_dist
      obtain ⟨r₂, hr₂'⟩ := hr₂.exists_walk_length_eq_dist
      calc G.dist u v ≤ (r₁.append r₂).length := dist_le (r₁.append r₂)
        _ = G.dist u (p.getVert d) + G.dist (p.getVert d) v := by
          rw [Walk.length_append, hr₁', hr₂']
    have h2 : G.dist (p.getVert d) v ≤ p.length - d :=
      (dist_le (p.drop d)).trans (walk_drop_length_le p d)
    have hplen : p.length = G.dist u v := hp
    omega
  exact Nat.le_antisymm hle hge

private lemma stressInterval_eq_pair_of_internallyDisjoint {G : SimpleGraph V} {u v : V}
    {p q : G.Walk u v} (hp : p.IsGeodesic) (hq : q.IsGeodesic)
    (hdisj : p.InternallyDisjoint q) :
    stressInterval G u v = {u, v} := by
  apply Set.Subset.antisymm
  · intro x ⟨_, hx⟩
    exact Walk.internallyDisjoint_def.mp hdisj x (hx p hp) (hx q hq)
  · intro x hx
    rcases hx with rfl | rfl
    · exact left_mem_stressInterval ⟨p⟩
    · exact right_mem_stressInterval ⟨p⟩

private lemma adj_of_geodesicInterval_eq_pair {G : SimpleGraph V} {u v : V} (huv : u ≠ v)
    (hI : geodesicInterval G u v = {u, v}) : G.Adj u v := by
  by_contra hnadj
  have hu_mem : u ∈ geodesicInterval G u v := hI.symm ▸ Set.mem_insert u {v}
  obtain ⟨p, hp, _⟩ := mem_geodesicInterval.mp hu_mem
  obtain ⟨z, hzp, hzu, hzv⟩ := p.exists_mem_support_ne_ne huv hnadj
  have hzI : z ∈ ({u, v} : Set V) := hI ▸ ⟨p, hp, hzp⟩
  rcases hzI with rfl | rfl
  · exact hzu rfl
  · exact hzv rfl

private lemma isGeodetic_of_adj_of_stressInterval_eq_pair {G : SimpleGraph V}
    (hconn : G.Connected)
    (hpair : ∀ u v : V, u ≠ v → stressInterval G u v = {u, v} → G.Adj u v) :
    G.IsGeodetic := by
  refine ⟨hconn, fun u₀ v₀ ↦ ?_⟩
  obtain ⟨p₀, hp₀⟩ := (hconn u₀ v₀).exists_walk_length_eq_dist
  refine ⟨p₀, hp₀, fun q₀ hq₀ ↦ ?_⟩
  by_contra hne₀
  let D : Set ℕ :=
    {d : ℕ | ∃ u v : V, ∃ p q : G.Walk u v, p.IsGeodesic ∧ q.IsGeodesic ∧ p ≠ q ∧ G.dist u v = d}
  have hD_ne : D.Nonempty := ⟨G.dist u₀ v₀, u₀, v₀, q₀, p₀, hq₀, hp₀, hne₀, rfl⟩
  let d := sInf D
  obtain ⟨u, v, p, q, hp, hq, hpq, hd⟩ := Nat.sInf_mem hD_ne
  have hmin : ∀ {u' v' : V} {p' q' : G.Walk u' v'},
      p'.IsGeodesic → q'.IsGeodesic → G.dist u' v' < d → p' = q' := by
    intro u' v' p' q' hp' hq' hlt
    by_contra hne'
    have hle : d ≤ G.dist u' v' := Nat.sInf_le ⟨u', v', p', q', hp', hq', hne', rfl⟩
    omega
  have huv : u ≠ v := by
    rintro rfl
    have hplen : p.length = 0 := hp.trans SimpleGraph.dist_self
    have hqlen : q.length = 0 := hq.trans SimpleGraph.dist_self
    cases p with
    | nil =>
      cases q with
      | nil => exact hpq rfl
      | cons _ _ => simp at hqlen
    | cons _ _ => simp at hplen
  cases p with
  | nil => exact absurd rfl huv
  | @cons _ w₁ _ hadj₁ p_tail =>
    cases q with
    | nil => exact absurd rfl huv
    | @cons _ w₂ _ hadj₂ q_tail =>
      have hp_tail : p_tail.IsGeodesic := hp.of_isSubwalk (Walk.isSubwalk_cons p_tail hadj₁)
      have hq_tail : q_tail.IsGeodesic := hq.of_isSubwalk (Walk.isSubwalk_cons q_tail hadj₂)
      have hw₁₂ : w₁ ≠ w₂ := by
        rintro rfl
        have hdw : G.dist w₁ v < d := by
          have hp_len : (Walk.cons hadj₁ p_tail).length = d := hp.trans hd
          have hpt_len : p_tail.length = G.dist w₁ v := hp_tail
          simp only [Walk.length_cons] at hp_len
          omega
        have htail_eq : p_tail = q_tail := hmin hp_tail hq_tail hdw
        subst htail_eq
        exact hpq rfl
      let P : ℕ → Prop := fun i ↦ 1 ≤ i ∧ i ≤ d ∧ (Walk.cons hadj₁ p_tail).getVert i ∈
        (Walk.cons hadj₂ q_tail).support
      have hP_ex : ∃ i, P i := by
        refine ⟨d, ?_, le_rfl, ?_⟩
        · have hp_len : (Walk.cons hadj₁ p_tail).length = d := hp.trans hd
          simp only [Walk.length_cons] at hp_len
          omega
        · have hp_len : (Walk.cons hadj₁ p_tail).length = d := hp.trans hd
          rw [← hp_len, Walk.getVert_length]
          exact Walk.end_mem_support _
      classical
      let k := Nat.find hP_ex
      have hk : P k := Nat.find_spec hP_ex
      have hk_min : ∀ j < k, ¬P j := fun j hj ↦ Nat.find_min hP_ex hj
      let p_full := Walk.cons hadj₁ p_tail
      let q_full := Walk.cons hadj₂ q_tail
      obtain ⟨x, hx_eq⟩ : ∃ x, p_full.getVert k = x := ⟨_, rfl⟩
      have hk_le_p : k ≤ p_full.length := by
        have hp_len : p_full.length = d := hp.trans hd
        omega
      have hk_le_q : k ≤ q_full.length := by
        have hq_len : q_full.length = d := hq.trans hd
        omega
      have hdux : G.dist u x = k := hx_eq ▸ dist_getVert_of_isGeodesic_aux p_full hp hk_le_p
      have hq_get : q_full.getVert k = x := by
        rw [← hdux]
        exact getVert_dist_eq_of_isGeodesic_aux hq (hx_eq ▸ hk.2.2)
      let p' : G.Walk u x := (p_full.take k).copy rfl hx_eq
      let q' : G.Walk u x := (q_full.take k).copy rfl hq_get
      have hp'_geo : p'.IsGeodesic := by
        change p'.length = G.dist u x
        rw [Walk.length_copy, Walk.take_length, Nat.min_eq_left hk_le_p, hdux]
      have hq'_geo : q'.IsGeodesic := by
        change q'.length = G.dist u x
        rw [Walk.length_copy, Walk.take_length, Nat.min_eq_left hk_le_q, hdux]
      have hux : u ≠ x := by
        rintro rfl
        rw [SimpleGraph.dist_self] at hdux
        omega
      have hp'q'_ne : p' ≠ q' := by
        intro heq
        have h1 : p'.getVert 1 = q'.getVert 1 := congrArg (fun r ↦ r.getVert 1) heq
        rw [Walk.getVert_copy, Walk.take_getVert, Nat.min_eq_right hk.1,
          Walk.getVert_copy, Walk.take_getVert, Nat.min_eq_right hk.1] at h1
        exact hw₁₂ (by simpa [p_full, q_full] using h1)
      have hp'q'_disj : p'.InternallyDisjoint q' := by
        rw [Walk.internallyDisjoint_def]
        intro z hzp hzq
        have hzp_geo : p'.IsGeodesic := hp'_geo
        have hzq_geo : q'.IsGeodesic := hq'_geo
        let j := G.dist u z
        have hj_le_p' : j ≤ p'.length := by
          obtain ⟨r₁, r₂, hr_eq⟩ := Walk.mem_support_iff_exists_append.mp hzp
          have hr₁_geo : r₁.IsGeodesic := (hr_eq ▸ hzp_geo).of_append_left
          have hlen : p'.length = r₁.length + r₂.length := by rw [hr_eq, Walk.length_append]
          have hd_eq : j = r₁.length := hr₁_geo.symm
          omega
        have hj_le_k : j ≤ k := by
          rw [Walk.length_copy, Walk.take_length, Nat.min_eq_left hk_le_p] at hj_le_p'
          exact hj_le_p'
        have hp_get_j : p_full.getVert j = z := by
          have hp_take : p'.getVert j = z := getVert_dist_eq_of_isGeodesic_aux hzp_geo hzp
          rwa [Walk.getVert_copy, Walk.take_getVert, Nat.min_eq_right hj_le_k] at hp_take
        have hq_get_j : q_full.getVert j = z := by
          have hq_take : q'.getVert j = z := getVert_dist_eq_of_isGeodesic_aux hzq_geo hzq
          rwa [Walk.getVert_copy, Walk.take_getVert, Nat.min_eq_right hj_le_k] at hq_take
        by_cases hj0 : j = 0
        · left
          rw [← hp_get_j, hj0]
          rfl
        · by_cases hjk : j = k
          · right
            rw [← hp_get_j, hjk, hx_eq]
          · exfalso
            refine hk_min j (by omega) ⟨by omega, by omega, ?_⟩
            rw [hp_get_j, ← hq_get_j]
            exact Walk.getVert_mem_support q_full j
      have hnadj_ux : ¬G.Adj u x := by
        intro hadj_ux
        have hdux1 : G.dist u x = 1 := G.dist_eq_one_iff_adj.mpr hadj_ux
        obtain ⟨p_raw, hp_raw⟩ : ∃ r : G.Walk u x, r = p' := ⟨p', rfl⟩
        obtain ⟨q_raw, hq_raw⟩ : ∃ r : G.Walk u x, r = q' := ⟨q', rfl⟩
        have hp_raw_len : p_raw.length = 1 := by rw [hp_raw]; exact hp'_geo.trans hdux1
        have hq_raw_len : q_raw.length = 1 := by rw [hq_raw]; exact hq'_geo.trans hdux1
        cases p_raw with
        | nil => simp at hp_raw_len
        | @cons _ a₁ _ ha₁ p'' =>
          cases p'' with
          | cons _ _ => simp at hp_raw_len
          | nil =>
            cases q_raw with
            | nil => simp at hq_raw_len
            | @cons _ b₁ _ hb₁ q'' =>
              cases q'' with
              | cons _ _ => simp at hq_raw_len
              | nil => exact hp'q'_ne (hp_raw.symm.trans hq_raw)
      have hS_ux : stressInterval G u x = {u, x} :=
        stressInterval_eq_pair_of_internallyDisjoint hp'_geo hq'_geo hp'q'_disj
      exact hnadj_ux (hpair u x hux hS_ux)

/-- **Proposition 14**: a connected simple graph `G` is geodetic if and only if its stress transit
function coincides with its geodesic interval function (`S_G(u, v) = I_G(u, v)` for all
`u, v : V`). -/
theorem isGeodetic_iff_stressInterval_eq_geodesicInterval {G : SimpleGraph V}
    (hconn : G.Connected) :
    G.IsGeodetic ↔ ∀ u v : V, stressInterval G u v = geodesicInterval G u v := by
  constructor
  · intro hG u v
    apply Set.Subset.antisymm (stressInterval_subset_geodesicInterval G u v)
    intro x hx
    obtain ⟨p, hp, hxp⟩ := mem_geodesicInterval.mp hx
    refine ⟨hconn u v, fun q hq ↦ ?_⟩
    exact (hG.2 u v).unique hq hp ▸ hxp
  · intro hall
    refine isGeodetic_of_adj_of_stressInterval_eq_pair hconn fun u v huv hS ↦ ?_
    exact adj_of_geodesicInterval_eq_pair huv (hall u v ▸ hS)

end GeodeticCharacterization

/-! ### 4. Underlying Graph `G_S` of the Stress Transit Function (Proposition 15) -/

section UnderlyingGraph

variable {V : Type*}

/-- The **underlying graph** `G_S` of the stress transit function `S_G`: distinct vertices `u` and
`v` are adjacent in `G_S` if and only if `|S_G(u, v)| = 2`. -/
def stressUnderlyingGraph (G : SimpleGraph V) : SimpleGraph V where
  Adj u v := u ≠ v ∧ (stressInterval G u v).ncard = 2
  symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [stressInterval_comm]; exact h.2⟩⟩
  loopless := ⟨fun _ h ↦ h.1 rfl⟩

lemma stressUnderlyingGraph_def (G : SimpleGraph V) :
    stressUnderlyingGraph G =
      { Adj := fun u v ↦ u ≠ v ∧ (stressInterval G u v).ncard = 2
        symm := ⟨fun _ _ h ↦ ⟨h.1.symm, by rw [stressInterval_comm]; exact h.2⟩⟩
        loopless := ⟨fun _ h ↦ h.1 rfl⟩ } := rfl

@[simp, grind =]
lemma stressUnderlyingGraph_adj {G : SimpleGraph V} {u v : V} :
    (stressUnderlyingGraph G).Adj u v ↔ u ≠ v ∧ (stressInterval G u v).ncard = 2 := Iff.rfl

/-- Every simple graph `G` is a spanning subgraph of `G_S`. -/
theorem le_stressUnderlyingGraph (G : SimpleGraph V) : G ≤ stressUnderlyingGraph G := by
  intro u v hadj
  refine ⟨hadj.ne, ?_⟩
  rw [stressInterval_of_adj hadj, Set.ncard_pair hadj.ne]

/-- If `G` is geodetic, then `G = G_S`. -/
theorem stressUnderlyingGraph_eq_of_isGeodetic {G : SimpleGraph V} (hG : G.IsGeodetic) :
    stressUnderlyingGraph G = G := by
  apply le_antisymm _ (le_stressUnderlyingGraph G)
  intro u v ⟨huv, hcard⟩
  by_contra hnadj
  obtain ⟨p, hp⟩ := (hG.1 u v).exists_walk_length_eq_dist
  obtain ⟨z, hzp, hzu, hzv⟩ := p.exists_mem_support_ne_ne huv hnadj
  have hzS : z ∈ stressInterval G u v := by
    refine ⟨hG.1 u v, fun q hq ↦ ?_⟩
    exact (hG.2 u v).unique hq hp ▸ hzp
  have huS : u ∈ stressInterval G u v := left_mem_stressInterval (hG.1 u v)
  have hvS : v ∈ stressInterval G u v := right_mem_stressInterval (hG.1 u v)
  have hsub : ({u, v, z} : Set V) ⊆ stressInterval G u v := by
    rintro w (rfl | rfl | rfl)
    · exact huS
    · exact hvS
    · exact hzS
  have hfin : (stressInterval G u v).Finite :=
    Set.finite_of_ncard_ne_zero (by omega)
  have hncard3 : ({u, v, z} : Set V).ncard = 3 := by
    rw [Set.ncard_insert_of_notMem, Set.ncard_pair hzv.symm]
    simp [huv, hzu.symm]
  have hle3 : 3 ≤ (stressInterval G u v).ncard :=
    hncard3 ▸ Set.ncard_le_ncard hsub hfin
  omega

/-- **Proposition 15**: a connected finite simple graph `G` is isomorphic to the underlying graph
`G_S` of its stress transit function if and only if `G` is geodetic. -/
theorem nonempty_iso_stressUnderlyingGraph_iff_isGeodetic [Finite V] {G : SimpleGraph V}
    (hconn : G.Connected) :
    Nonempty (G ≃g stressUnderlyingGraph G) ↔ G.IsGeodetic := by
  constructor
  · rintro ⟨e⟩
    classical
    let _ := Fintype.ofFinite V
    have hsub : G.edgeFinset ⊆ (stressUnderlyingGraph G).edgeFinset :=
      edgeFinset_mono (le_stressUnderlyingGraph G)
    have hcard_eq : G.edgeFinset.card = (stressUnderlyingGraph G).edgeFinset.card :=
      Finset.card_bij (fun s _ ↦ Sym2.map e s)
        (fun s hs ↦ by
          induction s using Sym2.ind with
          | _ a b =>
            simp only [mem_edgeFinset, mem_edgeSet] at hs ⊢
            exact e.map_adj_iff.mpr hs)
        (fun s₁ _ s₂ _ h ↦ Sym2.map.injective e.injective h)
        (fun t ht ↦ by
          induction t using Sym2.ind with
          | _ a b =>
            simp only [mem_edgeFinset, mem_edgeSet] at ht ⊢
            refine ⟨s(e.symm a, e.symm b), ?_, by simp⟩
            rw [mem_edgeSet, ← e.map_adj_iff]
            simpa using ht)
    have hedge_eq : G.edgeFinset = (stressUnderlyingGraph G).edgeFinset :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hG_eq : G = stressUnderlyingGraph G := edgeFinset_inj.mp hedge_eq
    refine isGeodetic_of_adj_of_stressInterval_eq_pair hconn fun u v huv hS ↦ ?_
    have hadj_GS : (stressUnderlyingGraph G).Adj u v := by
      refine ⟨huv, ?_⟩
      rw [hS, Set.ncard_pair huv]
    rwa [hG_eq]
  · intro hG
    rw [stressUnderlyingGraph_eq_of_isGeodetic hG]
    exact ⟨Iso.refl⟩

end UnderlyingGraph

end Papers.arxiv_2502_09153
