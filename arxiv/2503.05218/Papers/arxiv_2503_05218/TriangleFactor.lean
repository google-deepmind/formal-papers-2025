module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyang Guo, Klas Markström, "Density
   Conditions for k Vertex‐Disjoint Triangles in Tripartite Graphs", arXiv:2503.05218v1,
   https://arxiv.org/abs/2503.05218, DOI: https://doi.org/10.1002/jgt.70079. Original paper
   copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Combinatorics.Hall.BipartiteMatching
public import Papers.arxiv_2503_05218.Defs
public import Papers.arxiv_2503_05218.Preliminaries

import Mathlib.Data.Set.Card
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Section 4 Preliminaries: `Proposition 4.1` and Small-Degree Vertex Cover

Formalization of the first half of Section 4 of Mingyang Guo and Klas Markström, *Density
conditions for $k$ vertex-disjoint triangles in tripartite graphs* (`arXiv:2503.05218v1`,
DOI `10.1002/jgt.70079`), strictly under standard Lean axioms (see `TriangleFactorMain.lean` for
the main Section 4 theorem, `Theorem 1.5`, the Section 1 `Remark`, and literal counterexamples).

## Main declarations

- `exists_bijOn_matching_of_hall_degree`: Hall-type perfect bijection under `≥ m / 2` degrees.
- `exists_perfectMatching_between_of_interedges_gt`: perfect matching from `> n * (n - 1)` edges.
- `sum_crossDegree_eq_card_interedges`, `edgeDensity_real_eq`: cross-degree sum and real edge
  density helpers.
- `triangleFactor_of_complete_and_perfectMatchings`: `Proposition 4.1`
  (`arxiv.tex:597-602`).
- `mem_triangle_of_factorDensityCond`: `Claim 3` (`arxiv.tex:635-642`).
- `smallCrossDegreeVerts`: `S_{ij} := {v ∈ V_i ∪ V_j : d_{ij}(v) < n / 2}`.
- `exists_disjoint_triangles_cover_small_degree`: `Claim 4`
  (`arxiv.tex:645-670`).

## Source correspondence

- `arxiv.tex:597-602, 635-670`: matches `Proposition 4.1`,
  `Claim 3`, and `Claim 4` (`Claim` proof
  handles `d_{23}(y_3) ≥ n - 1` at `arxiv.tex:655`, opposite-part non-adjacency at `661`/`669`,
  and `y ∈ T₁, z ∉ T₁`).
-/

public section

namespace Papers.arxiv_2503_05218

open Finset

section BipartiteHallAndCounting

variable {V : Type*}

private lemma hall_of_half_card_le_degree {G : SimpleGraph V} {U W : Finset V} {m : ℕ}
    (hUcard : U.card = m) (hWcard : W.card = m)
    (hU : ∀ u ∈ U, m ≤ 2 * (G.neighborsIn W {u}).card)
    (hW : ∀ w ∈ W, m ≤ 2 * (G.neighborsIn U {w}).card) :
    ∀ S ⊆ U, S.card ≤ (G.neighborsIn W S).card := by
  classical
  intro S hSU; rcases S.eq_empty_or_nonempty with rfl | ⟨u, huS⟩; · simp
  by_cases hhalf : 2 * S.card ≤ m
  · have := Finset.card_le_card (SimpleGraph.neighborsIn_mono_right
      (Finset.singleton_subset_iff.mpr huS) : G.neighborsIn W {u} ⊆ G.neighborsIn W S)
    have := hU u (hSU huS); omega
  · by_cases hNW : G.neighborsIn W S = W
    · rw [hNW, hWcard, ← hUcard]; exact Finset.card_le_card hSU
    · obtain ⟨w, hwW, hwN⟩ := Finset.exists_of_ssubset
        (Finset.ssubset_iff_subset_ne.mpr ⟨SimpleGraph.neighborsIn_subset G W S, hNW⟩)
      have hcard := Finset.card_le_card (fun x hx ↦ by
        obtain ⟨hxU, y, hy, hyx⟩ := SimpleGraph.mem_neighborsIn.mp hx
        rw [Finset.mem_singleton] at hy; subst hy
        exact Finset.mem_sdiff.mpr ⟨hxU, fun hxS ↦ hwN
          (SimpleGraph.mem_neighborsIn.mpr ⟨hwW, x, hxS, hyx.symm⟩)⟩
        : G.neighborsIn U {w} ⊆ U \ S)
      rw [Finset.card_sdiff_of_subset hSU, hUcard] at hcard
      have := hUcard ▸ Finset.card_le_card hSU; have := hW w hwW; omega

/-- Hall-type perfect bijection between equal-sized disjoint finsets when every cross-degree is
at least `m / 2`. -/
lemma exists_bijOn_matching_of_hall_degree {G : SimpleGraph V} {U W : Finset V} {m : ℕ}
    (hdisj : Disjoint U W) (hUcard : U.card = m) (hWcard : W.card = m)
    (hU : ∀ u ∈ U, m ≤ 2 * (G.neighborsIn W {u}).card)
    (hW : ∀ w ∈ W, m ≤ 2 * (G.neighborsIn U {w}).card) :
    ∃ f : V → V, (∀ u ∈ U, f u ∈ W ∧ G.Adj u (f u)) ∧ Set.BijOn f (U : Set V) (W : Set V) := by
  classical
  let B : SimpleGraph V := G.between (U : Set V) (W : Set V)
  have hbip := SimpleGraph.between_isBipartiteWith (G := G) (Finset.disjoint_coe.mpr hdisj)
  have hBU : ∀ u ∈ U, B.neighborsIn W {u} = G.neighborsIn W {u} := fun u hu ↦ by
    ext w; simp only [SimpleGraph.mem_neighborsIn, Finset.mem_singleton, exists_eq_left, B,
      SimpleGraph.between_adj]
    exact ⟨fun ⟨hw, h, _⟩ ↦ ⟨hw, h⟩, fun ⟨hw, h⟩ ↦ ⟨hw, h, Or.inl ⟨hu, hw⟩⟩⟩
  have hBW : ∀ w ∈ W, B.neighborsIn U {w} = G.neighborsIn U {w} := fun w hw ↦ by
    ext u; simp only [SimpleGraph.mem_neighborsIn, Finset.mem_singleton, exists_eq_left, B,
      SimpleGraph.between_adj]
    exact ⟨fun ⟨hu, h, _⟩ ↦ ⟨hu, h⟩, fun ⟨hu, h⟩ ↦ ⟨hu, h, Or.inr ⟨hw, hu⟩⟩⟩
  obtain ⟨f, hf⟩ := hbip.exists_isMatching_iff_exists_isOneToRMasterMap_one.mp
    (hbip.exists_isMatching_iff_hall.mpr (hall_of_half_card_le_degree hUcard hWcard
      (fun u hu ↦ hBU u hu ▸ hU u hu) (fun w hw ↦ hBW w hw ▸ hW w hw)))
  obtain ⟨hmap, hinj⟩ := (B.isOneToRMasterMap_one_iff U W f).mp hf
  have hf_map : ∀ u ∈ U, f u ∈ W ∧ G.Adj u (f u) := fun u hu ↦
    ⟨(hmap u hu).1, (SimpleGraph.between_adj.mp (hmap u hu).2).1⟩
  refine ⟨f, hf_map, fun u hu ↦ (hf_map u hu).1, hinj, fun w hw ↦ ?_⟩
  have heq : U.image f = W := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr fun u hu ↦ (hf_map u hu).1)
    (by rw [Finset.card_image_of_injOn hinj, hUcard, hWcard])
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (heq ▸ hw); exact ⟨u, hu, rfl⟩

/-- Any balanced bipartite graph on parts `U, W` of size `n ≥ 1` with more than `n * (n - 1)`
interedges contains a perfect matching. -/
lemma exists_perfectMatching_between_of_interedges_gt
    {G : SimpleGraph V} [DecidableRel G.Adj] {U W : Finset V} {n : ℕ}
    (hdisj : Disjoint U W) (hU : U.card = n) (hW : W.card = n) (hn : 1 ≤ n)
    (hedges : n * (n - 1) < (G.interedges U W).card) :
    ∃ M : (G.between (U : Set V) (W : Set V)).Subgraph,
      M.IsMatching ∧ M.verts = (U : Set V) ∪ (W : Set V) := by
  classical
  let toEdge : V × V → Set V := fun p ↦ {p.1, p.2}
  have htoEdge_inj : Set.InjOn toEdge (G.interedges U W : Set (V × V)) := by
    rintro ⟨u₁, w₁⟩ h₁ ⟨u₂, w₂⟩ h₂ heq
    rw [Finset.mem_coe, SimpleGraph.mk_mem_interedges_iff] at h₁ h₂
    have hu₁ : u₁ = u₂ ∨ u₁ = w₂ := by
      have hm : u₁ ∈ toEdge (u₂, w₂) := heq ▸ Set.mem_insert u₁ {w₁}; simpa [toEdge] using hm
    have hw₁ : w₁ = u₂ ∨ w₁ = w₂ := by
      have hm : w₁ ∈ toEdge (u₂, w₂) := heq ▸ Set.mem_insert_of_mem u₁ (Set.mem_singleton w₁)
      simpa [toEdge] using hm
    rcases hu₁ with rfl | rfl
    · exact hw₁.elim (fun h ↦ absurd (h ▸ h₁.2.1) (Finset.disjoint_left.mp hdisj h₁.1))
        (congrArg (u₁, ·))
    · exact absurd h₂.2.1 (Finset.disjoint_left.mp hdisj h₁.1)
  let H : Hypergraph V :=
    { vertexSet := (U : Set V) ∪ (W : Set V)
      edgeSet := toEdge '' (G.interedges U W : Set (V × V))
      subset_vertexSet_of_mem_edgeSet' := fun _ ⟨p, hm, he⟩ x hx ↦ by
        rw [Finset.mem_coe, SimpleGraph.mk_mem_interedges_iff] at hm
        exact (by simpa [toEdge, ← he] using hx : x = p.1 ∨ x = p.2).elim
          (fun h ↦ Or.inl (h ▸ hm.1)) (fun h ↦ Or.inr (h ▸ hm.2.1)) }
  have hbal : IsBalancedPartite H 2 n := by
    rw [isBalancedPartite_def]
    refine ⟨![U, W], fun i j hij ↦ by fin_cases i <;> fin_cases j <;>
        simp [Function.onFun, hdisj, hdisj.symm] at hij ⊢,
      by ext x; simp only [Set.mem_iUnion, Finset.mem_coe, H, Set.mem_union]
         exact ⟨fun ⟨i, hi⟩ ↦ by fin_cases i <;> [exact Or.inl hi; exact Or.inr hi],
           fun h ↦ h.elim (fun hx ↦ ⟨0, hx⟩) (fun hx ↦ ⟨1, hx⟩)⟩,
      fun i ↦ by fin_cases i <;> simp [hU, hW], fun e ⟨⟨u, w⟩, hmem, he⟩ i ↦ ?_⟩
    rw [Finset.mem_coe, SimpleGraph.mk_mem_interedges_iff] at hmem; subst he
    fin_cases i
    · refine ⟨u, ⟨Set.mem_insert u {w}, hmem.1⟩, fun v ⟨hv, hvU⟩ ↦
        (Set.mem_insert_iff.mp hv).elim id fun h ↦ ?_⟩
      have hvw : v = w := Set.mem_singleton_iff.mp h
      exact absurd hmem.2.1 (Finset.disjoint_left.mp hdisj (hvw ▸ hvU))
    · refine ⟨w, ⟨Set.mem_insert_of_mem u (Set.mem_singleton w), hmem.2.1⟩, fun v ⟨hv, hvW⟩ ↦
        (Set.mem_insert_iff.mp hv).elim
          (fun h ↦ absurd hvW (Finset.disjoint_left.mp hdisj (h ▸ hmem.1)))
          Set.mem_singleton_iff.mp⟩
  have hEcard : H.edgeSet.ncard = (G.interedges U W).card := by
    change (toEdge '' (G.interedges U W : Set (V × V))).ncard = (G.interedges U W).card
    rw [Set.InjOn.ncard_image htoEdge_inj, Set.ncard_coe_finset]
  have hmatch := aharoni_howard_balanced_partite_matching (by decide : 1 ≤ 2) hn hbal
    (by simpa [hEcard, mul_comm] using hedges)
  obtain ⟨M_H, hMH_match, hMH_card⟩ := Hypergraph.exists_finset_matching_encard_eq_matchingNum
    (Hypergraph.matchingNum_lt_top hbal.finite_vertexSet)
  have hMH_ge : n ≤ M_H.card := Nat.cast_le.mp (hMH_card.symm ▸ hmatch)
  have hMH_sub := (Hypergraph.isMatching_iff.mp hMH_match).1
  have hMH_disj := (Hypergraph.isMatching_iff.mp hMH_match).2
  have hpair : ∀ e ∈ M_H, ∃ u ∈ U, ∃ w ∈ W, G.Adj u w ∧ e = toEdge (u, w) := fun e he ↦ by
    obtain ⟨⟨u, w⟩, huw, rfl⟩ := hMH_sub he
    rw [Finset.mem_coe, SimpleGraph.mk_mem_interedges_iff] at huw
    exact ⟨u, huw.1, w, huw.2.1, huw.2.2, rfl⟩
  let φ : M_H → U := fun ⟨e, he⟩ ↦ ⟨(hpair e he).choose, (hpair e he).choose_spec.1⟩
  have hφ_inj : Function.Injective φ := fun ⟨e₁, he₁⟩ ⟨e₂, he₂⟩ heq ↦ Subtype.ext <| by
    by_contra hne
    have hveq : (hpair e₁ he₁).choose = (hpair e₂ he₂).choose := congrArg Subtype.val heq
    have h1 := (hpair e₁ he₁).choose_spec.2.choose_spec.2.2
    have h2 := (hpair e₂ he₂).choose_spec.2.choose_spec.2.2
    have hu₁ : (hpair e₁ he₁).choose ∈ e₁ := Eq.mpr (congrArg (_ ∈ ·) h1) (Set.mem_insert _ _)
    have hu₂ : (hpair e₁ he₁).choose ∈ e₂ :=
      Eq.mpr (congrArg (· ∈ e₂) hveq) (Eq.mpr (congrArg (_ ∈ ·) h2) (Set.mem_insert _ _))
    exact Set.disjoint_left.mp (hMH_disj he₁ he₂ hne) hu₁ hu₂
  have hcard_eq : M_H.card = U.card :=
    le_antisymm (by simpa using Fintype.card_le_of_injective φ hφ_inj) (by omega)
  have hφ_surj := ((Fintype.bijective_iff_injective_and_card φ).mpr ⟨hφ_inj, by simp [hcard_eq]⟩).2
  let m : V → V := fun u ↦ if hu : u ∈ U then
    (hpair _ (hφ_surj ⟨u, hu⟩).choose.2).choose_spec.2.choose else u
  have hm_spec : ∀ u (hu : u ∈ U), m u ∈ W ∧ G.Adj u (m u) ∧
      (hφ_surj ⟨u, hu⟩).choose.1 = toEdge (u, m u) := fun u hu ↦ by
    set e := (hφ_surj ⟨u, hu⟩).choose
    have heu : (hpair e.1 e.2).choose = u := congrArg Subtype.val (hφ_surj ⟨u, hu⟩).choose_spec
    simpa [m, hu, heu] using (hpair e.1 e.2).choose_spec.2.choose_spec
  have hm_inj : Set.InjOn m (U : Set V) := fun u₁ hu₁ u₂ hu₂ heq ↦ by
    have hs₁ := hm_spec u₁ hu₁; have hs₂ := hm_spec u₂ hu₂
    have he_eq : (hφ_surj ⟨u₁, hu₁⟩).choose.1 = (hφ_surj ⟨u₂, hu₂⟩).choose.1 := by
      by_contra hne
      exact Set.disjoint_left.mp (hMH_disj (hφ_surj ⟨u₁, hu₁⟩).choose.2
        (hφ_surj ⟨u₂, hu₂⟩).choose.2 hne)
        (by rw [hs₁.2.2]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
        (by rw [hs₂.2.2, heq]; exact Set.mem_insert_of_mem _ (Set.mem_singleton _))
    have hmem : u₁ ∈ toEdge (u₂, m u₂) :=
      hs₂.2.2 ▸ he_eq ▸ hs₁.2.2 ▸ Set.mem_insert u₁ {m u₁}
    exact (by simpa [toEdge] using hmem : u₁ = u₂ ∨ u₁ = m u₂).elim id
      fun h ↦ absurd (h ▸ hs₂.1) (Finset.disjoint_left.mp hdisj hu₁)
  obtain ⟨M, hM_match, hUsub, hMsub, hMbip⟩ :=
    (SimpleGraph.exists_isOneToRMasterMap_one_iff_exists_isMatching_of_disjoint hdisj).mp
      ⟨m, SimpleGraph.isOneToRMasterMap_one_of_injOn (G := G.between (U : Set V) (W : Set V))
        (fun u hu ↦ ⟨(hm_spec u hu).1,
          SimpleGraph.between_adj.mpr ⟨(hm_spec u hu).2.1, Or.inl ⟨hu, (hm_spec u hu).1⟩⟩⟩) hm_inj⟩
  refine ⟨M, hM_match, Set.Subset.antisymm hMsub (Set.union_subset hUsub fun w hw ↦ ?_)⟩
  let g : V → V := fun u ↦ if hu : u ∈ U then (hM_match (hUsub hu)).choose else u
  have hg_adj : ∀ u ∈ U, M.Adj u (g u) := fun u hu ↦ by
    simpa only [g, hu, ↓reduceDIte] using (hM_match (hUsub hu)).choose_spec.1
  have hg_mem : ∀ u ∈ U, g u ∈ W := fun u hu ↦
    (hMbip (hg_adj u hu)).elim And.right fun h ↦ absurd h.1 (Finset.disjoint_left.mp hdisj hu)
  have hg_inj : Set.InjOn g (U : Set V) := fun u₁ hu₁ u₂ hu₂ h ↦
    hM_match.eq_of_adj_right (hg_adj u₁ hu₁) (h ▸ hg_adj u₂ hu₂)
  have himg : U.image g = W := Finset.eq_of_subset_of_card_le
    (Finset.image_subset_iff.mpr hg_mem) (by rw [Finset.card_image_of_injOn hg_inj, hU, hW])
  obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp (himg ▸ hw)
  exact M.edge_vert (hg_adj u hu).symm

/-- Sum of `G.crossDegree W` over `U` equals `(G.interedges U W).card`. -/
lemma sum_crossDegree_eq_card_interedges (G : SimpleGraph V) [DecidableRel G.Adj]
    (U W : Finset V) : ∑ u ∈ U, G.crossDegree W u = (G.interedges U W).card := by
  rw [SimpleGraph.sum_crossDegree_eq_card_filter_product, SimpleGraph.interedges_def]

/-- Symmetry of `(G.interedges U W).card`. -/
lemma card_interedges_comm (G : SimpleGraph V) [DecidableRel G.Adj] (U W : Finset V) :
    (G.interedges U W).card = (G.interedges W U).card := by
  rw [← sum_crossDegree_eq_card_interedges, SimpleGraph.sum_crossDegree_comm,
    sum_crossDegree_eq_card_interedges]

private lemma sum_crossDegree_right_eq_card_interedges (G : SimpleGraph V) [DecidableRel G.Adj]
    (U W : Finset V) : ∑ w ∈ W, G.crossDegree U w = (G.interedges U W).card := by
  rw [card_interedges_comm, sum_crossDegree_eq_card_interedges]

/-- Upper bound on `(G.interedges U W).card` in terms of `G.crossDegree W u`. -/
lemma card_interedges_le_crossDegree_add (G : SimpleGraph V) [DecidableRel G.Adj]
    {U W : Finset V} {n : ℕ} (hU : U.card = n) (hW : W.card = n) {u : V} (hu : u ∈ U) :
    (G.interedges U W).card ≤ G.crossDegree W u + (n - 1) * n := by
  classical
  rw [← sum_crossDegree_eq_card_interedges, ← Finset.add_sum_erase U (G.crossDegree W) hu]
  have hsum : ∑ x ∈ U.erase u, G.crossDegree W x ≤ (n - 1) * n :=
    (Finset.sum_le_sum fun x _ ↦ hW ▸ G.crossDegree_le_card W x).trans
      (by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hu, hU])
  omega

/-- Upper bound on `(G.interedges U W).card` in terms of `partCrossDegree G U W v`. -/
lemma card_interedges_le_partCrossDegree_add [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {U W : Finset V} {n : ℕ} (hdisj : Disjoint U W)
    (hU : U.card = n) (hW : W.card = n) {v : V} (hv : v ∈ U ∪ W) :
    (G.interedges U W).card ≤ partCrossDegree G U W v + (n - 1) * n := by
  rcases Finset.mem_union.mp hv with hvU | hvW
  · rw [partCrossDegree_left G hvU]; exact card_interedges_le_crossDegree_add G hU hW hvU
  · rw [partCrossDegree_right G hdisj hvW, card_interedges_comm]
    exact card_interedges_le_crossDegree_add G hW hU hvW

private lemma card_interedges_le_two_crossDegrees (G : SimpleGraph V) [DecidableRel G.Adj]
    {U W : Finset V} {n : ℕ} (hU : U.card = n) (hW : W.card = n)
    {u₁ u₂ : V} (hu₁ : u₁ ∈ U) (hu₂ : u₂ ∈ U) (hne : u₁ ≠ u₂) :
    (G.interedges U W).card ≤ G.crossDegree W u₁ + G.crossDegree W u₂ + (n - 2) * n := by
  classical
  rw [← sum_crossDegree_eq_card_interedges, ← Finset.add_sum_erase U (G.crossDegree W) hu₁]
  have hu₂' : u₂ ∈ U.erase u₁ := Finset.mem_erase.mpr ⟨hne.symm, hu₂⟩
  rw [← Finset.add_sum_erase (U.erase u₁) (G.crossDegree W) hu₂']
  have hrest : ∑ x ∈ (U.erase u₁).erase u₂, G.crossDegree W x ≤ (n - 2) * n :=
    (Finset.sum_le_sum fun x _ ↦ hW ▸ G.crossDegree_le_card W x).trans
      (by rw [Finset.sum_const, smul_eq_mul, Finset.card_erase_of_mem hu₂',
        Finset.card_erase_of_mem hu₁, hU, show n - 1 - 1 = n - 2 by omega])
  omega

end BipartiteHallAndCounting

section DensityOneProposition

/-- If `G` is a balanced tripartite graph on parts `V₁, V₂, V₃` of size `n` such that `G[V₁, V₂]`
is complete bipartite and both `G[V₂, V₃]` and `G[V₁, V₃]` admit perfect matchings, then `G`
contains a triangle-factor. -/
theorem triangleFactor_of_complete_and_perfectMatchings
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) {V₁ V₂ V₃ : Finset V} {n : ℕ}
    (hG : G.IsTripartiteWith V₁ V₂ V₃)
    (_h1 : V₁.card = n) (_h2 : V₂.card = n) (h3 : V₃.card = n)
    (hcomp : ∀ x ∈ V₁, ∀ y ∈ V₂, G.Adj x y)
    (hM23 : ∃ M : (G.between (V₂ : Set V) (V₃ : Set V)).Subgraph,
      M.IsMatching ∧ M.verts = (V₂ : Set V) ∪ (V₃ : Set V))
    (hM13 : ∃ M : (G.between (V₁ : Set V) (V₃ : Set V)).Subgraph,
      M.IsMatching ∧ M.verts = (V₁ : Set V) ∪ (V₃ : Set V)) :
    HasTriangleFactor G n := by
  classical
  rw [hasTriangleFactor_iff, hasDisjointTriangles_def]
  rcases hM23 with ⟨M23, hM23_match, hM23_verts⟩; rcases hM13 with ⟨M13, hM13_match, hM13_verts⟩
  rcases (SimpleGraph.isTripartiteWith_iff G V₁ V₂ V₃).mp hG with ⟨h12, h13, h23, _, _, _, _⟩
  have extract : ∀ {U : Finset V}, Disjoint U V₃ →
      ∀ {M : (G.between (U : Set V) (V₃ : Set V)).Subgraph},
      M.IsMatching → M.verts = (U : Set V) ∪ (V₃ : Set V) →
      ∃ p : V → V, ∀ v ∈ V₃, M.Adj v (p v) ∧ p v ∈ U ∧ G.Adj v (p v) :=
      fun {U} hU3 {M} hMm hMv ↦ by
    let hb := SimpleGraph.between_isBipartiteWith (G := G) (Finset.disjoint_coe.mpr hU3)
    let p : V → V := fun v ↦
      if hv : v ∈ V₃ then (hMm (hMv.symm ▸ Set.mem_union_right _ hv)).choose else v
    refine ⟨p, fun v hv ↦ ?_⟩
    have hMp : M.Adj v (p v) := by
      simpa only [p, hv, ↓reduceDIte] using
        (hMm (hMv.symm ▸ Set.mem_union_right _ hv)).choose_spec.1
    exact ⟨hMp, hb.symm.mem_of_mem_adj hv (M.adj_sub hMp),
      (SimpleGraph.between_adj.mp (M.adj_sub hMp)).1⟩
  obtain ⟨p2, hp2⟩ := extract h23 hM23_match hM23_verts
  obtain ⟨p1, hp1⟩ := extract h13 hM13_match hM13_verts
  let tri : V → Finset V := fun v ↦ {p1 v, p2 v, v}
  have htri_inj : Set.InjOn tri (V₃ : Set V) := fun u hu v hv heq ↦ by
    have hm : u ∈ tri v := heq ▸ by simp [tri]
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with h | h | rfl
    · exact absurd (h ▸ (hp1 v hv).2.1) (Finset.disjoint_right.mp h13 hu)
    · exact absurd (h ▸ (hp2 v hv).2.1) (Finset.disjoint_right.mp h23 hu)
    · rfl
  refine ⟨V₃.image tri, by rw [Finset.card_image_of_injOn htri_inj, h3], fun T hT ↦ ?_,
    fun T₁ hT₁ T₂ hT₂ hne ↦ ?_⟩
  · obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hT
    exact SimpleGraph.is3Clique_triple_iff.mpr
      ⟨hcomp _ (hp1 v hv).2.1 _ (hp2 v hv).2.1, (hp1 v hv).2.2.symm, (hp2 v hv).2.2.symm⟩
  · obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hT₁
    obtain ⟨v, hv, rfl⟩ := Finset.mem_image.mp hT₂
    have huv : u ≠ v := fun h ↦ hne (congrArg tri h)
    refine Finset.disjoint_left.mpr fun x hx1 hx2 ↦ ?_
    simp only [tri, Finset.mem_insert, Finset.mem_singleton] at hx1 hx2
    rcases hx1 with rfl | rfl | rfl <;> rcases hx2 with h | h | h
    · exact huv (hM13_match.eq_of_adj_right (hp1 u hu).1 (h ▸ (hp1 v hv).1))
    · exact Finset.disjoint_left.mp h12 (hp1 u hu).2.1 (h ▸ (hp2 v hv).2.1)
    · exact Finset.disjoint_left.mp h13 (hp1 u hu).2.1 (h ▸ hv)
    · exact Finset.disjoint_left.mp h12 (h ▸ (hp1 v hv).2.1) (hp2 u hu).2.1
    · exact huv (hM23_match.eq_of_adj_right (hp2 u hu).1 (h ▸ (hp2 v hv).1))
    · exact Finset.disjoint_left.mp h23 (hp2 u hu).2.1 (h ▸ hv)
    · exact Finset.disjoint_left.mp h13 (h ▸ (hp1 v hv).2.1) hu
    · exact Finset.disjoint_left.mp h23 (h ▸ (hp2 v hv).2.1) hu
    · exact huv h

end DensityOneProposition

section FactorDensityBasicsAndTriangleCover

variable {V : Type*}

/-- Real edge density formula for equal-sized finsets `U, W` of cardinality `n`. -/
lemma edgeDensity_real_eq {G : SimpleGraph V} [DecidableRel G.Adj]
    {U W : Finset V} {n : ℕ} (hU : U.card = n) (hW : W.card = n) :
    (G.edgeDensity U W : ℝ) = ((G.interedges U W).card : ℝ) / ((n : ℝ) * (n : ℝ)) := by
  rw [SimpleGraph.edgeDensity_def]; push_cast; rw [hU, hW]

/-- Symmetry of `FactorDensityCond` in the first two density parameters. -/
lemma factorDensityCond_symm_ab {n : ℕ} {α β γ : ℝ} (h : FactorDensityCond n α β γ) :
    FactorDensityCond n β α γ := by
  rw [factorDensityCond_iff, literalFactorDensityCond_iff] at h ⊢
  exact ⟨⟨by linarith [h.1.1], h.1.2.2, h.1.2.1⟩, h.2.2.1, h.2.1, h.2.2.2⟩

/-- Symmetry of `FactorDensityCond` in the last two density parameters. -/
lemma factorDensityCond_symm_bc {n : ℕ} {α β γ : ℝ} (h : FactorDensityCond n α β γ) :
    FactorDensityCond n α γ β := by
  rw [factorDensityCond_iff, literalFactorDensityCond_iff] at h ⊢
  exact ⟨⟨h.1.2.1, h.1.1, by linarith [h.1.2.2]⟩, h.2.1, h.2.2.2, h.2.2.1⟩

/-- Cyclic rotation symmetry of `FactorDensityCond`. -/
lemma factorDensityCond_rotate_left {n : ℕ} {α β γ : ℝ} (h : FactorDensityCond n α β γ) :
    FactorDensityCond n γ β α := by
  rw [factorDensityCond_iff, literalFactorDensityCond_iff] at h ⊢
  exact ⟨⟨by linarith [h.1.2.2], by linarith [h.1.2.1], by linarith [h.1.1]⟩,
    h.2.2.2, h.2.2.1, h.2.1⟩

/-- `FactorDensityCond` is preserved when swapping parts `V₁` and `V₂`. -/
lemma factorDensityCond_graph_swap_xy (G : SimpleGraph V) [DecidableRel G.Adj]
    {V₁ V₂ V₃ : Finset V} {n : ℕ} (h : FactorDensityCond n (G.edgeDensity V₁ V₂ : ℝ)
      (G.edgeDensity V₁ V₃ : ℝ) (G.edgeDensity V₂ V₃ : ℝ)) :
    FactorDensityCond n (G.edgeDensity V₂ V₁ : ℝ) (G.edgeDensity V₂ V₃ : ℝ)
      (G.edgeDensity V₁ V₃ : ℝ) := by
  rw [SimpleGraph.edgeDensity_comm G V₂ V₁]; exact factorDensityCond_symm_bc h

/-- `FactorDensityCond` is preserved when swapping parts `V₂` and `V₃`. -/
lemma factorDensityCond_graph_swap_yz (G : SimpleGraph V) [DecidableRel G.Adj]
    {V₁ V₂ V₃ : Finset V} {n : ℕ} (h : FactorDensityCond n (G.edgeDensity V₁ V₂ : ℝ)
      (G.edgeDensity V₁ V₃ : ℝ) (G.edgeDensity V₂ V₃ : ℝ)) :
    FactorDensityCond n (G.edgeDensity V₁ V₃ : ℝ) (G.edgeDensity V₁ V₂ : ℝ)
      (G.edgeDensity V₃ V₂ : ℝ) := by
  rw [SimpleGraph.edgeDensity_comm G V₃ V₂]; exact factorDensityCond_symm_ab h

/-- `FactorDensityCond` is preserved under cyclic permutation `(V₂, V₃, V₁)`. -/
lemma factorDensityCond_graph_rot_left (G : SimpleGraph V) [DecidableRel G.Adj]
    {V₁ V₂ V₃ : Finset V} {n : ℕ} (h : FactorDensityCond n (G.edgeDensity V₁ V₂ : ℝ)
      (G.edgeDensity V₁ V₃ : ℝ) (G.edgeDensity V₂ V₃ : ℝ)) :
    FactorDensityCond n (G.edgeDensity V₂ V₃ : ℝ) (G.edgeDensity V₂ V₁ : ℝ)
      (G.edgeDensity V₃ V₁ : ℝ) := by
  rw [SimpleGraph.edgeDensity_comm G V₂ V₁, SimpleGraph.edgeDensity_comm G V₃ V₁]
  exact factorDensityCond_symm_bc (factorDensityCond_rotate_left h)

/-- `FactorDensityCond` is preserved under cyclic permutation `(V₃, V₁, V₂)`. -/
lemma factorDensityCond_graph_rot_right (G : SimpleGraph V) [DecidableRel G.Adj]
    {V₁ V₂ V₃ : Finset V} {n : ℕ} (h : FactorDensityCond n (G.edgeDensity V₁ V₂ : ℝ)
      (G.edgeDensity V₁ V₃ : ℝ) (G.edgeDensity V₂ V₃ : ℝ)) :
    FactorDensityCond n (G.edgeDensity V₃ V₁ : ℝ) (G.edgeDensity V₃ V₂ : ℝ)
      (G.edgeDensity V₁ V₂ : ℝ) := by
  rw [SimpleGraph.edgeDensity_comm G V₃ V₁, SimpleGraph.edgeDensity_comm G V₃ V₂]
  exact factorDensityCond_rotate_left (factorDensityCond_symm_bc h)

/-- Each bipartite subgraph has at least `n * (n - 1) + 1` edges under `FactorDensityCond`. -/
lemma interedges_ge_of_factorDensityCond
    {G : SimpleGraph V} [DecidableRel G.Adj] {V₁ V₂ V₃ : Finset V} {n : ℕ}
    (hn : 0 < n) (h1 : V₁.card = n) (h2 : V₂.card = n) (h3 : V₃.card = n)
    (hdens : FactorDensityCond n (G.edgeDensity V₁ V₂ : ℝ) (G.edgeDensity V₁ V₃ : ℝ)
      (G.edgeDensity V₂ V₃ : ℝ)) :
    n * (n - 1) + 1 ≤ (G.interedges V₁ V₂).card ∧
    n * (n - 1) + 1 ≤ (G.interedges V₁ V₃).card ∧
    n * (n - 1) + 1 ≤ (G.interedges V₂ V₃).card := by
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  have aux : ∀ {U W : Finset V} {ρ μ ν : ℝ}, U.card = n → W.card = n →
      FactorDensityCond n ρ μ ν → ρ = (G.edgeDensity U W : ℝ) → ν ≤ 1 →
      n * (n - 1) + 1 ≤ (G.interedges U W).card := fun {U W ρ μ ν} hU hW hfd hρeq hνle ↦ by
    rw [factorDensityCond_iff, literalFactorDensityCond_iff] at hfd
    rcases hfd with ⟨⟨h12, _, _⟩, hρge, _, _⟩
    have hρ_ed : ρ = ((G.interedges U W).card : ℝ) / ((n : ℝ) * (n : ℝ)) :=
      hρeq ▸ edgeDensity_real_eq hU hW
    have h1' : (n : ℝ) * ((n : ℝ) - 1) ≤ ((G.interedges U W).card : ℝ) := by
      have hm := mul_le_mul_of_nonneg_right hρge (by positivity : (0 : ℝ) ≤ (n : ℝ) * (n : ℝ))
      rw [hρ_ed] at hm; field_simp [hn_r.ne'] at hm ⊢; linarith
    have hne : ((G.interedges U W).card : ℝ) ≠ (n : ℝ) * ((n : ℝ) - 1) := fun heq ↦ by
      have hρ0 : ρ * (n : ℝ) - ((n : ℝ) - 1) = 0 := by rw [hρ_ed]; field_simp [hn_r.ne']; linarith
      rw [hρ0, zero_mul, zero_add] at h12; linarith
    have hcast : ((n * (n - 1) : ℕ) : ℝ) = (n : ℝ) * ((n : ℝ) - 1) := by
      rw [Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
    exact_mod_cast (hcast ▸ lt_of_le_of_ne h1' hne.symm)
  exact ⟨aux h1 h2 hdens rfl (by exact_mod_cast G.edgeDensity_le_one V₂ V₃),
    aux h1 h3 (factorDensityCond_symm_ab hdens) rfl (by exact_mod_cast G.edgeDensity_le_one V₂ V₃),
    aux h2 h3 (factorDensityCond_rotate_left hdens) rfl
      (by exact_mod_cast G.edgeDensity_le_one V₁ V₂)⟩

/-- Integer interedge surplus inequality implied by `FactorDensityCond`. -/
lemma factorDensityCond_interedges_ineq {G : SimpleGraph V} [DecidableRel G.Adj]
    {V₁ V₂ V₃ : Finset V} {n : ℕ} (hn : 0 < n)
    (h1 : V₁.card = n) (h2 : V₂.card = n) (h3 : V₃.card = n)
    (hdens : FactorDensityCond n (G.edgeDensity V₁ V₂ : ℝ) (G.edgeDensity V₁ V₃ : ℝ)
      (G.edgeDensity V₂ V₃ : ℝ))
    (h12 : n * (n - 1) ≤ (G.interedges V₁ V₂).card)
    (h13 : n * (n - 1) ≤ (G.interedges V₁ V₃).card) :
    n * n < ((G.interedges V₁ V₂).card - n * (n - 1)) *
      ((G.interedges V₁ V₃).card - n * (n - 1)) + (G.interedges V₂ V₃).card := by
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rw [factorDensityCond_iff, literalFactorDensityCond_iff] at hdens
  have hd : ∀ {U W : Finset V}, U.card = n → W.card = n → n * (n - 1) ≤ (G.interedges U W).card →
      (G.edgeDensity U W : ℝ) * n - (n - 1) =
        (((G.interedges U W).card - n * (n - 1) : ℕ) : ℝ) / n := fun hU hW he ↦ by
    rw [edgeDensity_real_eq hU hW, Nat.cast_sub he, Nat.cast_mul, Nat.cast_sub hn, Nat.cast_one]
    field_simp [hn_r.ne']
  have hineq := hdens.1.1; rw [hd h1 h2 h12, hd h1 h3 h13, edgeDensity_real_eq h2 h3] at hineq
  have hmul := mul_lt_mul_of_pos_right hineq (by positivity : (0 : ℝ) < (n : ℝ) * (n : ℝ))
  field_simp [hn_r.ne'] at hmul
  exact_mod_cast (by push_cast; linarith : ((n * n : ℕ) : ℝ) <
    ((((G.interedges V₁ V₂).card - n * (n - 1)) * ((G.interedges V₁ V₃).card - n * (n - 1)) +
      (G.interedges V₂ V₃).card : ℕ) : ℝ))

private lemma mem_triangle_ordered [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {A B C : Finset V} {n : ℕ} (hn : 0 < n)
    (hG : G.IsTripartiteWith A B C) (hA : A.card = n) (hB : B.card = n) (hC : C.card = n)
    (hdens : FactorDensityCond n (G.edgeDensity A B : ℝ) (G.edgeDensity A C : ℝ)
      (G.edgeDensity B C : ℝ)) {v : V} (hv : v ∈ A) :
    ∃ T : Finset V, G.IsNClique 3 T ∧ v ∈ T := by
  have hn_r : (0 : ℝ) < n := Nat.cast_pos.mpr hn
  rcases (SimpleGraph.isTripartiteWith_iff G A B C).mp hG with ⟨_, _, hBC, _, _, _, _⟩
  rw [factorDensityCond_iff, literalFactorDensityCond_iff] at hdens
  rcases hdens with ⟨⟨hineq, _, _⟩, _, hβge, _⟩
  let N₂ := G.crossNeighbors B v; let N₃ := G.crossNeighbors C v
  have hd_ge : ∀ {W : Finset V}, W.card = n →
      (G.edgeDensity A W : ℝ) * n - (n - 1) ≤ ((G.crossNeighbors W v).card : ℝ) / n :=
    fun {W} hW ↦ (le_div_iff₀ hn_r).mpr <| by
      have hle := card_interedges_le_crossDegree_add G hA hW hv
      have hle_r : ((G.interedges A W).card : ℝ) ≤
          ((G.crossNeighbors W v).card : ℝ) + ((n : ℝ) - 1) * n := by
        rw [← Nat.cast_one, ← Nat.cast_sub hn, ← G.crossDegree_def W v]; exact_mod_cast hle
      rw [edgeDensity_real_eq hA hW]; field_simp [hn_r.ne'] at *; linarith
  have hβ0 : 0 ≤ (G.edgeDensity A C : ℝ) * n - (n - 1) := by
    have : (1 - 1 / (n : ℝ)) * (n : ℝ) = (n : ℝ) - 1 := by field_simp [hn_r.ne']
    linarith [mul_le_mul_of_nonneg_right hβge hn_r.le]
  have hprod_lt : 1 < ((N₂.card : ℝ) / n) * ((N₃.card : ℝ) / n) + (G.edgeDensity B C : ℝ) := by
    linarith [mul_le_mul (hd_ge hB) (hd_ge hC) hβ0 (by positivity)]
  have hne : (G.interedges N₂ N₃).Nonempty := by
    by_contra hempty; rw [Finset.not_nonempty_iff_eq_empty] at hempty
    have hN₂_sub : N₂ ⊆ B := fun u hu ↦ ((SimpleGraph.mem_crossNeighbors_iff G B v u).mp hu).1
    have hN₃_sub : N₃ ⊆ C := fun u hu ↦ ((SimpleGraph.mem_crossNeighbors_iff G C v u).mp hu).1
    have hsum := SimpleGraph.card_interedges_add_card_interedges_compl G (hBC.mono hN₂_sub hN₃_sub)
    have hsum_BC := SimpleGraph.card_interedges_add_card_interedges_compl G hBC
    rw [hempty, Finset.card_empty, zero_add] at hsum; rw [hB, hC] at hsum_BC
    have := hsum ▸ Finset.card_le_card (Gᶜ.interedges_mono hN₂_sub hN₃_sub)
    have hcast : ((G.interedges B C).card : ℝ) + (N₂.card : ℝ) * (N₃.card : ℝ) ≤
        (n : ℝ) * (n : ℝ) := by exact_mod_cast (by omega : _ ≤ n * n)
    rw [edgeDensity_real_eq hB hC] at hprod_lt
    have := div_le_one_of_le₀ hcast (by positivity : (0 : ℝ) ≤ (n : ℝ) * (n : ℝ))
    field_simp [hn_r.ne'] at hprod_lt this; linarith
  obtain ⟨⟨u, w⟩, huw⟩ := hne; rw [SimpleGraph.mk_mem_interedges_iff] at huw
  exact ⟨{v, u, w}, SimpleGraph.is3Clique_triple_iff.mpr
    ⟨((SimpleGraph.mem_crossNeighbors_iff G B v u).mp huw.1).2,
     ((SimpleGraph.mem_crossNeighbors_iff G C v w).mp huw.2.1).2, huw.2.2⟩, by simp⟩

/-- Under `FactorDensityCond`, every vertex in a balanced tripartite graph lies in a triangle. -/
theorem mem_triangle_of_factorDensityCond
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {V₁ V₂ V₃ : Finset V} {n : ℕ} (hn : 0 < n) (hG : G.IsTripartiteWith V₁ V₂ V₃)
    (h1 : V₁.card = n) (h2 : V₂.card = n) (h3 : V₃.card = n)
    (hdens : FactorDensityCond n (G.edgeDensity V₁ V₂ : ℝ) (G.edgeDensity V₁ V₃ : ℝ)
      (G.edgeDensity V₂ V₃ : ℝ)) :
    ∀ v : V, ∃ T : Finset V, G.IsNClique 3 T ∧ v ∈ T := fun v ↦ by
  rcases hG.mem_parts v with hv1 | hv2 | hv3
  · exact mem_triangle_ordered G hn hG h1 h2 h3 hdens hv1
  · exact mem_triangle_ordered G hn hG.symm_xy h2 h1 h3
      (factorDensityCond_graph_swap_xy G hdens) hv2
  · exact mem_triangle_ordered G hn hG.rotate_right h3 h1 h2
      (factorDensityCond_graph_rot_right G hdens) hv3

end FactorDensityBasicsAndTriangleCover

section SmallDegreeCover

variable {V : Type*}

/-- Subset `S_{ij}` of `U ∪ W` consisting of vertices with cross-degree strictly less than `n / 2`
in `G[U, W]`. -/
def smallCrossDegreeVerts (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (U W : Finset V) (n : ℕ) : Finset V :=
  (U ∪ W).filter fun v ↦ 2 * partCrossDegree G U W v < n

/-- Definitional unfolding lemma for `smallCrossDegreeVerts`. -/
lemma smallCrossDegreeVerts_def (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (U W : Finset V) (n : ℕ) :
    smallCrossDegreeVerts G U W n = (U ∪ W).filter fun v ↦ 2 * partCrossDegree G U W v < n := by
  rfl

/-- Membership characterization for `smallCrossDegreeVerts`. -/
@[simp]
lemma mem_smallCrossDegreeVerts_iff (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (U W : Finset V) (n : ℕ) (v : V) :
    v ∈ smallCrossDegreeVerts G U W n ↔ v ∈ U ∪ W ∧ 2 * partCrossDegree G U W v < n := by
  simp [smallCrossDegreeVerts_def]

/-- Real-valued degree characterization for `smallCrossDegreeVerts`. -/
lemma mem_smallCrossDegreeVerts_real_iff (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    (U W : Finset V) (n : ℕ) (v : V) :
    v ∈ smallCrossDegreeVerts G U W n ↔
      v ∈ U ∪ W ∧ (partCrossDegree G U W v : ℝ) < (n : ℝ) / 2 := by
  rw [mem_smallCrossDegreeVerts_iff]; refine and_congr_right fun _ ↦ ?_
  have h : (2 * partCrossDegree G U W v : ℝ) < (n : ℝ) ↔
      (partCrossDegree G U W v : ℝ) < (n : ℝ) / 2 := by constructor <;> intro h <;> linarith
  rw [← h]; norm_cast

/-- Symmetry of `partCrossDegree` in disjoint parts `U, W`. -/
lemma partCrossDegree_comm (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    {U W : Finset V} (hdisj : Disjoint U W) (v : V) :
    partCrossDegree G W U v = partCrossDegree G U W v := by
  by_cases hvU : v ∈ U
  · rw [partCrossDegree_right G hdisj.symm hvU, partCrossDegree_left G hvU]
  · by_cases hvW : v ∈ W
    · rw [partCrossDegree_left G hvW, partCrossDegree_right G hdisj hvW]
    · simp [partCrossDegree_def, hvU, hvW]

/-- Symmetry of `smallCrossDegreeVerts` in disjoint parts `U, W`. -/
lemma smallCrossDegreeVerts_comm (G : SimpleGraph V) [DecidableRel G.Adj] [DecidableEq V]
    {U W : Finset V} (hdisj : Disjoint U W) (n : ℕ) :
    smallCrossDegreeVerts G W U n = smallCrossDegreeVerts G U W n := by
  ext v; simp only [mem_smallCrossDegreeVerts_iff, Finset.mem_union,
    partCrossDegree_comm G hdisj v, or_comm]

private lemma crossDegree_add_crossDegree_ge_of_interedges (G : SimpleGraph V)
    [DecidableRel G.Adj] {U W : Finset V} {n : ℕ} (hdisj : Disjoint U W)
    (hU : U.card = n) (hW : W.card = n) (hedges : n * (n - 1) + 1 ≤ (G.interedges U W).card)
    {u w : V} (hu : u ∈ U) (hw : w ∈ W) :
    n ≤ G.crossDegree W u + G.crossDegree U w ∧
      (G.Adj u w → n + 1 ≤ G.crossDegree W u + G.crossDegree U w) := by
  classical
  have hsum := SimpleGraph.card_interedges_add_card_interedges_compl G hdisj
  rw [hU, hW] at hsum
  have hn1 : 1 ≤ n := by have := Finset.card_pos.mpr ⟨u, hu⟩; omega
  have hcompl_le : (Gᶜ.interedges U W).card ≤ n - 1 := by
    have : n * n = n * (n - 1) + n := by zify [hn1]; ring
    omega
  let A := Gᶜ.interedges {u} W; let B := Gᶜ.interedges U {w}
  have hcard_union : (A ∪ B).card ≤ n - 1 := (Finset.card_le_card (Finset.union_subset
    (Gᶜ.interedges_mono (Finset.singleton_subset_iff.mpr hu) Finset.Subset.rfl)
    (Gᶜ.interedges_mono Finset.Subset.rfl (Finset.singleton_subset_iff.mpr hw)))).trans hcompl_le
  have hA_card : A.card = n - G.crossDegree W u := by
    have h := SimpleGraph.card_interedges_add_card_interedges_compl G
      (Finset.disjoint_singleton_left.mpr (Finset.disjoint_left.mp hdisj hu))
    change (G.interedges {u} W).card + A.card = ({u} : Finset V).card * W.card at h
    rw [Finset.card_singleton, one_mul, hW, ← sum_crossDegree_eq_card_interedges,
      Finset.sum_singleton] at h; omega
  have hB_card : B.card = n - G.crossDegree U w := by
    have h := SimpleGraph.card_interedges_add_card_interedges_compl G
      (Finset.disjoint_singleton_right.mpr (Finset.disjoint_right.mp hdisj hw))
    change (G.interedges U {w}).card + B.card = U.card * ({w} : Finset V).card at h
    rw [Finset.card_singleton, mul_one, hU, ← sum_crossDegree_right_eq_card_interedges,
      Finset.sum_singleton] at h; omega
  have hAB_inter : (A ∩ B).card ≤ 1 := (Finset.card_le_card (fun ⟨a, b⟩ hab ↦ by
    rw [Finset.mem_inter] at hab; rw [Finset.mem_singleton]
    exact Prod.ext (Finset.mem_singleton.mp ((SimpleGraph.mk_mem_interedges_iff Gᶜ).mp hab.1).1)
      (Finset.mem_singleton.mp ((SimpleGraph.mk_mem_interedges_iff Gᶜ).mp hab.2).2.1)
    : A ∩ B ⊆ {(u, w)})).trans (by simp)
  have := Finset.card_union_add_card_inter A B
  have := hW ▸ G.crossDegree_le_card W u; have := hU ▸ G.crossDegree_le_card U w
  refine ⟨by omega, fun hadj ↦ ?_⟩
  have hAB_disj : Disjoint A B := Finset.disjoint_left.mpr fun ⟨a, b⟩ ha hb ↦ by
    have ha' := (SimpleGraph.mk_mem_interedges_iff Gᶜ).mp ha
    have hb' := (SimpleGraph.mk_mem_interedges_iff Gᶜ).mp hb
    rw [Finset.mem_singleton] at ha' hb'
    rcases ha' with ⟨rfl, _⟩; rcases hb' with ⟨_, rfl, hnot⟩; exact hnot.2 hadj
  have := (Finset.card_union_of_disjoint hAB_disj) ▸ hcard_union; omega

private lemma card_smallCrossDegreeVerts_le_one [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {U W : Finset V} {n : ℕ} (hdisj : Disjoint U W)
    (hU : U.card = n) (hW : W.card = n) (hedges : n * (n - 1) + 1 ≤ (G.interedges U W).card) :
    (smallCrossDegreeVerts G U W n).card ≤ 1 := by
  have same : ∀ {A B : Finset V}, A.card = n → B.card = n →
      n * (n - 1) + 1 ≤ (G.interedges A B).card →
      ∀ {a b : V}, a ∈ A → b ∈ A → a ≠ b → 2 * G.crossDegree B a < n → 2 * G.crossDegree B b < n →
      False := fun {A B} hA hB he {a b} ha hb hne ha_d hb_d ↦ by
    have := card_interedges_le_two_crossDegrees G hA hB ha hb hne
    have hn2 : 2 ≤ n := by have := Finset.one_lt_card.mpr ⟨a, ha, b, hb, hne⟩; omega
    have : n - 1 + (n - 2) * n ≤ n * (n - 1) := by zify [hn2, (by omega : 1 ≤ n)]; nlinarith
    omega
  rw [Finset.card_le_one]; intro a ha b hb; by_contra hne
  rw [mem_smallCrossDegreeVerts_iff, Finset.mem_union] at ha hb
  rcases ha with ⟨haUW, ha_deg⟩; rcases hb with ⟨hbUW, hb_deg⟩
  rcases haUW with haU | haW <;> rcases hbUW with hbU | hbW
  · rw [partCrossDegree_left G haU] at ha_deg; rw [partCrossDegree_left G hbU] at hb_deg
    exact same hU hW hedges haU hbU hne ha_deg hb_deg
  · rw [partCrossDegree_left G haU] at ha_deg; rw [partCrossDegree_right G hdisj hbW] at hb_deg
    have := (crossDegree_add_crossDegree_ge_of_interedges G hdisj hU hW hedges haU hbW).1; omega
  · rw [partCrossDegree_right G hdisj haW] at ha_deg; rw [partCrossDegree_left G hbU] at hb_deg
    have := (crossDegree_add_crossDegree_ge_of_interedges G hdisj hU hW hedges hbU haW).1; omega
  · rw [partCrossDegree_right G hdisj haW] at ha_deg
    rw [partCrossDegree_right G hdisj hbW] at hb_deg
    exact same hW hU (card_interedges_comm G U W ▸ hedges) haW hbW hne ha_deg hb_deg

private lemma crossNeighbors_sdiff_card_ge_deg_sub [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {U T : Finset V} {k : ℕ} (hTU : (T ∩ U).card ≤ k) (w : V) :
    G.crossDegree U w - k ≤ (G.crossNeighbors U w \ T).card := by
  have hc := Finset.card_le_card (fun u hu ↦ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).2,
    ((SimpleGraph.mem_crossNeighbors_iff G U w u).mp (Finset.mem_inter.mp hu).1).1⟩ :
      G.crossNeighbors U w ∩ T ⊆ T ∩ U)
  have := Finset.card_sdiff_add_card_inter (G.crossNeighbors U w) T
  have := G.crossDegree_def U w; omega

private lemma crossNeighbors_sdiff_card_ge [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {U W T : Finset V} {n k : ℕ} (hdisj : Disjoint U W) (hU : U.card = n) (hW : W.card = n)
    (hn2 : 2 ≤ n) (hedges : n * (n - 1) + 1 ≤ (G.interedges U W).card)
    (hTU : (T ∩ U).card ≤ k) {x w : V} (hxUW : x ∈ U ∪ W) (hxT : x ∈ T) (hw : w ∈ W \ T) :
    n + 1 - partCrossDegree G U W x - k ≤ (G.crossNeighbors U w \ T).card := by
  have hwW := (Finset.mem_sdiff.mp hw).1
  have hxw : x ≠ w := fun heq ↦ (Finset.mem_sdiff.mp hw).2 (heq ▸ hxT)
  have hdeg := crossNeighbors_sdiff_card_ge_deg_sub G hTU w
  rcases Finset.mem_union.mp hxUW with hxU | hxW
  · rw [partCrossDegree_left G hxU]
    have hsum := crossDegree_add_crossDegree_ge_of_interedges G hdisj hU hW hedges hxU hwW
    by_cases hadj : G.Adj x w
    · have := hsum.2 hadj; omega
    · have hx_not : x ∉ G.crossNeighbors U w := fun hmem ↦
        hadj ((SimpleGraph.mem_crossNeighbors_iff G U w x).mp hmem).2.symm
      have := Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr
        ⟨fun u hu ↦ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hu).2,
          ((SimpleGraph.mem_crossNeighbors_iff G U w u).mp (Finset.mem_inter.mp hu).1).1⟩,
          fun heq ↦ hx_not (Finset.mem_inter.mp (heq ▸ Finset.mem_inter.mpr ⟨hxT, hxU⟩)).1⟩)
      have := Finset.card_sdiff_add_card_inter (G.crossNeighbors U w) T
      have := G.crossDegree_def U w; have := hsum.1; omega
  · rw [partCrossDegree_right G hdisj hxW]
    have hsum := card_interedges_le_two_crossDegrees G hW hU hwW hxW hxw.symm
    rw [← card_interedges_comm] at hsum
    have : (n - 2) * n + n + 1 = n * (n - 1) + 1 := by zify [hn2, (by omega : 1 ≤ n)]; ring
    have := hU ▸ G.crossDegree_le_card U x; omega

private lemma card_inter_triangle_eq_one [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {V₁ V₂ V₃ T : Finset V} (hG : G.IsTripartiteWith V₁ V₂ V₃) (hT : G.IsNClique 3 T) :
    (T ∩ V₁).card = 1 ∧ (T ∩ V₂).card = 1 ∧ (T ∩ V₃).card = 1 := by
  classical
  obtain ⟨⟨v₁, v₂, v₃⟩, ⟨hm, hTeq⟩, _⟩ :=
    hG.existsUnique_mem_tripartiteTriangleFinset (SimpleGraph.mem_cliqueFinset_iff.mpr hT)
  rw [SimpleGraph.mem_tripartiteTriangleFinset_iff] at hm
  rcases hm with ⟨hv₁, hv₂, hv₃, _, _, _⟩
  rcases (SimpleGraph.isTripartiteWith_iff G V₁ V₂ V₃).mp hG with ⟨h12, h13, h23, _, _, _, _⟩
  dsimp only at hv₁ hv₂ hv₃ hTeq
  have aux : ∀ {a b c : V} {A B C : Finset V}, a ∈ A → b ∈ B → c ∈ C →
      Disjoint A B → Disjoint A C → ({a, b, c} ∩ A).card = 1 :=
    fun {a b c A B C} ha hb hc hAB hAC ↦ by
      suffices ({a, b, c} : Finset V) ∩ A = {a} by rw [this, Finset.card_singleton]
      ext x; simp only [Finset.mem_inter, Finset.mem_insert, Finset.mem_singleton]
      refine ⟨fun ⟨hx, hxA⟩ ↦ ?_, fun h ↦ ⟨Or.inl h, h ▸ ha⟩⟩
      rcases hx with rfl | rfl | rfl
      · rfl
      · exact absurd hb (Finset.disjoint_left.mp hAB hxA)
      · exact absurd hc (Finset.disjoint_left.mp hAC hxA)
  have h2 : T = {v₂, v₁, v₃} := by rw [hTeq, Finset.insert_comm]
  have h3 : T = {v₃, v₁, v₂} := by rw [hTeq]; ext; simp [or_comm, or_left_comm]
  exact ⟨hTeq ▸ aux hv₁ hv₂ hv₃ h12 h13, h2 ▸ aux hv₂ hv₁ hv₃ h12.symm h23,
    h3 ▸ aux hv₃ hv₁ hv₂ h13.symm h23.symm⟩

private lemma card_inter_biUnion_triangles [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    {V₁ V₂ V₃ : Finset V} (hG : G.IsTripartiteWith V₁ V₂ V₃)
    {𝓣 : Finset (Finset V)} (hcl : ∀ T ∈ 𝓣, G.IsNClique 3 T)
    (hdisj : (𝓣 : Set (Finset V)).Pairwise Disjoint) :
    (𝓣.biUnion id ∩ V₁).card = 𝓣.card ∧
    (𝓣.biUnion id ∩ V₂).card = 𝓣.card ∧
    (𝓣.biUnion id ∩ V₃).card = 𝓣.card := by
  have aux : ∀ W : Finset V, (∀ T ∈ 𝓣, (T ∩ W).card = 1) → (𝓣.biUnion id ∩ W).card = 𝓣.card :=
    fun W hW ↦ by
      rw [Finset.biUnion_inter]
      change (𝓣.biUnion fun T ↦ T ∩ W).card = 𝓣.card
      rw [Finset.card_biUnion fun T₁ h1 T₂ h2 hne ↦
        (hdisj h1 h2 hne).mono Finset.inter_subset_left Finset.inter_subset_left]
      simp [Finset.sum_congr rfl fun T hT ↦ hW T hT]
  exact ⟨aux V₁ fun T hT ↦ (card_inter_triangle_eq_one hG (hcl T hT)).1,
    aux V₂ fun T hT ↦ (card_inter_triangle_eq_one hG (hcl T hT)).2.1,
    aux V₃ fun T hT ↦ (card_inter_triangle_eq_one hG (hcl T hT)).2.2⟩

private lemma exists_neighbor_sdiff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {W T : Finset V} {v : V} (hlt : (T ∩ W).card < G.crossDegree W v) :
    ∃ w ∈ W \ T, G.Adj v w := by
  have := (Finset.card_le_card (fun x hx ↦ Finset.mem_inter.mpr ⟨(Finset.mem_inter.mp hx).2,
    ((SimpleGraph.mem_crossNeighbors_iff G W v x).mp (Finset.mem_inter.mp hx).1).1⟩ :
      G.crossNeighbors W v ∩ T ⊆ T ∩ W)).trans_lt hlt
  have := G.crossDegree_def W v; have := Finset.card_sdiff_add_card_inter (G.crossNeighbors W v) T
  obtain ⟨w, hw⟩ := Finset.card_pos.mp (by omega : 0 < (G.crossNeighbors W v \ T).card)
  rw [Finset.mem_sdiff, SimpleGraph.mem_crossNeighbors_iff] at hw
  exact ⟨w, Finset.mem_sdiff.mpr ⟨hw.1.1, hw.2⟩, hw.1.2⟩

private lemma exists_common_neighbor_of_sdiff [DecidableEq V] {U T A B : Finset V}
    (hAU : A ⊆ U \ T) (hBU : B ⊆ U \ T) (hUT : (U \ T).card < A.card + B.card) :
    ∃ u ∈ U \ T, u ∈ A ∧ u ∈ B := by
  have := Finset.card_le_card (Finset.union_subset hAU hBU)
  have := Finset.card_union_add_card_inter A B
  obtain ⟨u, hu⟩ := Finset.card_pos.mp (by omega : 0 < (A ∩ B).card)
  exact ⟨u, hAU (Finset.mem_inter.mp hu).1, Finset.mem_inter.mp hu⟩

private lemma crossDegree_ge_sub_one_of_deg_one [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {U W : Finset V} {n : ℕ} (hU : U.card = n) (hW : W.card = n) (hn2 : 2 ≤ n)
    (hedges : n * (n - 1) + 1 ≤ (G.interedges U W).card)
    {x : V} (hx : x ∈ U) (hx1 : G.crossDegree W x = 1) :
    (∀ u ∈ U.erase x, G.crossDegree W u = n) ∧ (∀ w ∈ W, n - 1 ≤ G.crossDegree U w) := by
  classical
  have hall : ∀ u ∈ U.erase x, G.crossDegree W u = n := fun u hu ↦ by
    by_contra hne_n
    have := hW ▸ G.crossDegree_le_card W u
    have := card_interedges_le_two_crossDegrees G hU hW hx
      (Finset.mem_of_mem_erase hu) (Finset.ne_of_mem_erase hu).symm
    have : (n - 2) * n + n = n * (n - 1) := by zify [hn2, (by omega : 1 ≤ n)]; ring
    omega
  refine ⟨hall, fun w hw ↦ ?_⟩
  have hsub : U.erase x ⊆ G.crossNeighbors U w := fun u hu ↦ by
    have hfull : G.crossNeighbors W u = W := Finset.eq_of_subset_of_card_le
      (Finset.filter_subset _ _) (by rw [← SimpleGraph.crossDegree_def, hall u hu, hW])
    exact (SimpleGraph.mem_crossNeighbors_iff G U w u).mpr ⟨Finset.mem_of_mem_erase hu,
      ((SimpleGraph.mem_crossNeighbors_iff G W u w).mp (hfull.symm ▸ hw)).2.symm⟩
  simpa [Finset.card_erase_of_mem hx, hU, ← SimpleGraph.crossDegree_def] using
    Finset.card_le_card hsub

private lemma pairwise_disj_insert [DecidableEq V] {𝓣 : Finset (Finset V)} {T : Finset V}
    (hpw : (𝓣 : Set (Finset V)).Pairwise Disjoint) (hT : ∀ S ∈ 𝓣, Disjoint S T) :
    ((insert T 𝓣 : Finset (Finset V)) : Set (Finset V)).Pairwise Disjoint := by
  rw [Finset.coe_insert, Set.pairwise_insert_of_symm]; exact ⟨hpw, fun S hS _ ↦ (hT S hS).symm⟩

private lemma pairwise_disj_pair [DecidableEq V] {T₁ T₂ : Finset V} (h : Disjoint T₁ T₂) :
    (({T₁, T₂} : Finset (Finset V)) : Set (Finset V)).Pairwise Disjoint :=
  pairwise_disj_insert (by simp) fun _ hS ↦ (Finset.mem_singleton.mp hS) ▸ h.symm

private lemma exists_crossEdge_sdiff [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {A B F : Finset V} (hAB : Disjoint A B) {v : V} (hv : v ∈ A ∪ B) (hvF : v ∉ F)
    (hFA : (F ∩ A).card < partCrossDegree G A B v) (hFB : (F ∩ B).card < partCrossDegree G A B v) :
    ∃ a ∈ A \ F, ∃ b ∈ B \ F, G.Adj a b ∧ (v = a ∨ v = b) := by
  rcases Finset.mem_union.mp hv with hvA | hvB
  · rw [partCrossDegree_left G hvA] at hFB
    obtain ⟨b, hb, hvb⟩ := exists_neighbor_sdiff G hFB
    exact ⟨v, Finset.mem_sdiff.mpr ⟨hvA, hvF⟩, b, hb, hvb, Or.inl rfl⟩
  · rw [partCrossDegree_right G hAB hvB] at hFA
    obtain ⟨a, ha, hva⟩ := exists_neighbor_sdiff G hFA
    exact ⟨a, ha, v, Finset.mem_sdiff.mpr ⟨hvB, hvF⟩, hva.symm, Or.inr rfl⟩

private lemma exists_triangle_from_edge_sdiff [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (C : Finset V) {U : Finset V} {u w : V} (huU : u ∉ U) (hwU : w ∉ U)
    (huw : G.Adj u w)
    (hUC : (C \ U).card < (G.crossNeighbors C u \ U).card + (G.crossNeighbors C w \ U).card) :
    ∃ z ∈ C \ U, G.IsNClique 3 ({u, w, z} : Finset V) ∧ Disjoint U {u, w, z} := by
  have hsub : ∀ v, G.crossNeighbors C v \ U ⊆ C \ U := fun v z hz ↦
    Finset.mem_sdiff.mpr ⟨((SimpleGraph.mem_crossNeighbors_iff G C v z).mp
      (Finset.mem_sdiff.mp hz).1).1, (Finset.mem_sdiff.mp hz).2⟩
  obtain ⟨z, hz, hz1, hz2⟩ := exists_common_neighbor_of_sdiff (hsub u) (hsub w) hUC
  refine ⟨z, hz, SimpleGraph.is3Clique_triple_iff.mpr ⟨huw,
    ((SimpleGraph.mem_crossNeighbors_iff G C u z).mp (Finset.mem_sdiff.mp hz1).1).2,
    ((SimpleGraph.mem_crossNeighbors_iff G C w z).mp (Finset.mem_sdiff.mp hz2).1).2⟩, ?_⟩
  exact Finset.disjoint_right.mpr fun v hv ↦ (Finset.mem_insert.mp hv).elim (fun h ↦ h ▸ huU)
    fun hv' ↦ (Finset.mem_insert.mp hv').elim (fun h ↦ h ▸ hwU)
      fun h ↦ (Finset.mem_singleton.mp h) ▸ (Finset.mem_sdiff.mp hz).2

private def CoverSmallGoal {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (V₁ V₂ V₃ : Finset V) (n : ℕ) : Prop :=
  ∃ 𝓣 : Finset (Finset V), 𝓣.card ≤ 3 ∧ (∀ T ∈ 𝓣, G.IsNClique 3 T) ∧
    (𝓣 : Set (Finset V)).Pairwise Disjoint ∧
    smallCrossDegreeVerts G V₁ V₂ n ∪ smallCrossDegreeVerts G V₁ V₃ n ∪
      smallCrossDegreeVerts G V₂ V₃ n ⊆ 𝓣.biUnion id ∧
    𝓣.card ≤ (smallCrossDegreeVerts G V₁ V₂ n ∪ smallCrossDegreeVerts G V₁ V₃ n ∪
      smallCrossDegreeVerts G V₂ V₃ n).card

private lemma smallUnion_swap_xy [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {V₁ V₂ V₃ : Finset V} (h12 : Disjoint V₁ V₂) (n : ℕ) :
    smallCrossDegreeVerts G V₂ V₁ n ∪ smallCrossDegreeVerts G V₂ V₃ n ∪
      smallCrossDegreeVerts G V₁ V₃ n = smallCrossDegreeVerts G V₁ V₂ n ∪
      smallCrossDegreeVerts G V₁ V₃ n ∪ smallCrossDegreeVerts G V₂ V₃ n := by
  ext v; simp only [Finset.mem_union, smallCrossDegreeVerts_comm G h12 n]; tauto

private lemma smallUnion_swap_yz [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {V₁ V₂ V₃ : Finset V} (h23 : Disjoint V₂ V₃) (n : ℕ) :
    smallCrossDegreeVerts G V₁ V₃ n ∪ smallCrossDegreeVerts G V₁ V₂ n ∪
      smallCrossDegreeVerts G V₃ V₂ n = smallCrossDegreeVerts G V₁ V₂ n ∪
      smallCrossDegreeVerts G V₁ V₃ n ∪ smallCrossDegreeVerts G V₂ V₃ n := by
  ext v; simp only [Finset.mem_union, smallCrossDegreeVerts_comm G h23 n]; tauto

private lemma smallUnion_rot_right [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {V₁ V₂ V₃ : Finset V} (h13 : Disjoint V₁ V₃) (h23 : Disjoint V₂ V₃) (n : ℕ) :
    smallCrossDegreeVerts G V₃ V₁ n ∪ smallCrossDegreeVerts G V₃ V₂ n ∪
      smallCrossDegreeVerts G V₁ V₂ n = smallCrossDegreeVerts G V₁ V₂ n ∪
      smallCrossDegreeVerts G V₁ V₃ n ∪ smallCrossDegreeVerts G V₂ V₃ n := by
  ext v; simp only [Finset.mem_union, smallCrossDegreeVerts_comm G h13.symm n,
    smallCrossDegreeVerts_comm G h23.symm n]; tauto

private lemma smallUnion_swap_xz [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {V₁ V₂ V₃ : Finset V} (h12 : Disjoint V₁ V₂) (h13 : Disjoint V₁ V₃) (h23 : Disjoint V₂ V₃)
    (n : ℕ) :
    smallCrossDegreeVerts G V₃ V₂ n ∪ smallCrossDegreeVerts G V₃ V₁ n ∪
      smallCrossDegreeVerts G V₂ V₁ n = smallCrossDegreeVerts G V₁ V₂ n ∪
      smallCrossDegreeVerts G V₁ V₃ n ∪ smallCrossDegreeVerts G V₂ V₃ n := by
  ext v; simp only [Finset.mem_union, smallCrossDegreeVerts_comm G h12 n,
    smallCrossDegreeVerts_comm G h13 n, smallCrossDegreeVerts_comm G h23 n]; tauto

private lemma cover_small_degree_deg_one_case [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {V₁ V₂ V₃ : Finset V} {n : ℕ}
    (hn : 240 < n) (hG : G.IsTripartiteWith V₁ V₂ V₃)
    (h1 : V₁.card = n) (h2 : V₂.card = n) (h3 : V₃.card = n)
    (hdens : FactorDensityCond n (G.edgeDensity V₁ V₂ : ℝ) (G.edgeDensity V₁ V₃ : ℝ)
      (G.edgeDensity V₂ V₃ : ℝ))
    (he13 : n * (n - 1) + 2 ≤ (G.interedges V₁ V₃).card)
    (he23 : n * (n - 1) + 1 ≤ (G.interedges V₂ V₃).card)
    {x : V} (hxV : x ∈ V₂ ∪ V₃) (hx1 : partCrossDegree G V₂ V₃ x = 1)
    {y : V} (hyS : y ∈ smallCrossDegreeVerts G V₁ V₃ n) :
    CoverSmallGoal G V₁ V₂ V₃ n := by
  classical
  rcases (SimpleGraph.isTripartiteWith_iff G V₁ V₂ V₃).mp hG with ⟨h12, h13, h23, _, _, _, _⟩
  have hxS23 : x ∈ smallCrossDegreeVerts G V₂ V₃ n :=
    (mem_smallCrossDegreeVerts_iff G V₂ V₃ n x).mpr ⟨hxV, by omega⟩
  have hS23_eq : smallCrossDegreeVerts G V₂ V₃ n = {x} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hxS23, fun z hz ↦ Finset.card_le_one.mp
      (card_smallCrossDegreeVerts_le_one G h23 h2 h3 he23) z hz x hxS23⟩
  have hS13_eq : smallCrossDegreeVerts G V₁ V₃ n = {y} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hyS, fun z hz ↦ Finset.card_le_one.mp
      (card_smallCrossDegreeVerts_le_one G h13 h1 h3 (by omega)) z hz y hyS⟩
  have he23_eq : (G.interedges V₂ V₃).card = n * (n - 1) + 1 := by
    have := card_interedges_le_partCrossDegree_add G h23 h2 h3 hxV
    rw [hx1, Nat.mul_comm] at this; omega
  have hy_mem := (mem_smallCrossDegreeVerts_iff G V₁ V₃ n y).mp hyS
  have hd12_half : ∀ v ∈ V₁ ∪ V₂, n < 2 * partCrossDegree G V₁ V₂ v := fun v hv ↦ by
    have hdens' := factorDensityCond_rotate_left hdens
    rw [← SimpleGraph.edgeDensity_comm G V₃ V₂, ← SimpleGraph.edgeDensity_comm G V₃ V₁,
      ← SimpleGraph.edgeDensity_comm G V₂ V₁] at hdens'
    have hineq := factorDensityCond_interedges_ineq (by omega) h3 h2 h1 hdens'
      (by rw [card_interedges_comm]; omega) (by rw [card_interedges_comm]; omega)
    rw [card_interedges_comm G V₃ V₂, card_interedges_comm G V₃ V₁,
      card_interedges_comm G V₂ V₁, he23_eq, show n * (n - 1) + 1 - n * (n - 1) = 1 by omega,
      one_mul] at hineq
    have := card_interedges_le_partCrossDegree_add G h13 h1 h3 hy_mem.1
    have := card_interedges_le_partCrossDegree_add G h12 h1 h2 hv
    have : (n - 1) * n = n * (n - 1) := Nat.mul_comm _ _
    have : n * n = n * (n - 1) + n := by zify [(by omega : 1 ≤ n)]; ring
    omega
  have hS12_eq : smallCrossDegreeVerts G V₁ V₂ n = ∅ := by
    ext v; simp only [mem_smallCrossDegreeVerts_iff, Finset.notMem_empty, iff_false, not_and,
      not_lt]; exact fun hv ↦ (hd12_half v hv).le
  obtain ⟨T₁, hT₁_cl, hxT₁⟩ := mem_triangle_of_factorDensityCond G (by omega) hG h1 h2 h3 hdens x
  have hT₁_inter := card_inter_triangle_eq_one hG hT₁_cl
  by_cases hyT₁ : y ∈ T₁
  · refine ⟨{T₁}, by simp, fun T hT ↦ (Finset.mem_singleton.mp hT) ▸ hT₁_cl, by simp, ?_, ?_⟩
    · rw [hS12_eq, hS13_eq, hS23_eq]; intro z hz
      simp only [Finset.empty_union, Finset.mem_union, Finset.mem_singleton] at hz
      simpa using hz.elim (fun h ↦ h ▸ hyT₁) (fun h ↦ h ▸ hxT₁)
    · rw [Finset.card_singleton, hS12_eq, hS13_eq, hS23_eq]; exact Finset.card_pos.mpr ⟨x, by simp⟩
  have hyx : y ≠ x := fun h ↦ hyT₁ (h ▸ hxT₁)
  have hd13_y : 2 ≤ partCrossDegree G V₁ V₃ y := by
    have := card_interedges_le_partCrossDegree_add G h13 h1 h3 hy_mem.1
    rw [Nat.mul_comm] at this; omega
  obtain ⟨y₁, hy₁, y₃, hy₃, hy₁₃, hy_eq⟩ := exists_crossEdge_sdiff G h13 hy_mem.1 hyT₁
    (by omega) (by omega)
  have hy₁V₁ := (Finset.mem_sdiff.mp hy₁).1; have hy₃V₃ := (Finset.mem_sdiff.mp hy₃).1
  have hd23_y₃ : n - 1 ≤ G.crossDegree V₂ y₃ := by
    rcases Finset.mem_union.mp hxV with hx2 | hx3
    · rw [partCrossDegree_left G hx2] at hx1
      exact (crossDegree_ge_sub_one_of_deg_one G h2 h3 (by omega) he23 hx2 hx1).2 y₃ hy₃V₃
    · rw [partCrossDegree_right G h23 hx3] at hx1
      have := (crossDegree_ge_sub_one_of_deg_one G h3 h2 (by omega)
        (by rwa [← card_interedges_comm]) hx3 hx1).1 y₃
        (Finset.mem_erase.mpr ⟨fun h ↦ (Finset.mem_sdiff.mp hy₃).2 (h ▸ hxT₁), hy₃V₃⟩)
      omega
  have hd12_y₁ : n < 2 * G.crossDegree V₂ y₁ := by
    simpa [partCrossDegree_left G hy₁V₁] using hd12_half y₁ (Finset.mem_union_left _ hy₁V₁)
  have := crossNeighbors_sdiff_card_ge_deg_sub G hT₁_inter.2.1.le y₁
  have := crossNeighbors_sdiff_card_ge_deg_sub G hT₁_inter.2.1.le y₃
  have : (V₂ \ T₁).card = n - 1 := by
    have hs := Finset.card_sdiff_add_card_inter V₂ T₁; rw [Finset.inter_comm] at hs; omega
  obtain ⟨y₂, _, hT₂_cl, hT₁₂_disj⟩ := exists_triangle_from_edge_sdiff G V₂
    (Finset.mem_sdiff.mp hy₁).2 (Finset.mem_sdiff.mp hy₃).2 hy₁₃ (by omega)
  let T₂ : Finset V := {y₁, y₃, y₂}
  have hT₁_ne_T₂ : T₁ ≠ T₂ := fun h ↦ (Finset.mem_sdiff.mp hy₁).2 (h ▸ by simp [T₂])
  have hS_eq : smallCrossDegreeVerts G V₁ V₂ n ∪ smallCrossDegreeVerts G V₁ V₃ n ∪
      smallCrossDegreeVerts G V₂ V₃ n = {y, x} := by rw [hS12_eq, hS13_eq, hS23_eq]; ext; simp
  refine ⟨{T₁, T₂}, Finset.card_le_two.trans (by decide), fun T hT ↦ (Finset.mem_insert.mp hT).elim
      (fun h ↦ h ▸ hT₁_cl) (fun h ↦ (Finset.mem_singleton.mp h) ▸ hT₂_cl),
    pairwise_disj_pair hT₁₂_disj, ?_,
    by rw [hS_eq, Finset.card_pair hyx, Finset.card_pair hT₁_ne_T₂]⟩
  rw [hS_eq]; intro z hz
  simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id_eq] at hz ⊢
  exact hz.elim (fun h ↦ ⟨T₂, Or.inr rfl, h ▸ by rcases hy_eq with rfl | rfl <;> simp [T₂]⟩)
    (fun h ↦ ⟨T₁, Or.inl rfl, h ▸ hxT₁⟩)

private lemma exists_triangle_sdiff_cover_s23 [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {V₁ V₂ V₃ T₁ F : Finset V} {n : ℕ}
    (hG : G.IsTripartiteWith V₁ V₂ V₃) (h1 : V₁.card = n) (h2 : V₂.card = n)
    (hn2 : 2 ≤ n) (he12 : n * (n - 1) + 1 ≤ (G.interedges V₁ V₂).card)
    (hT₁_cl : G.IsNClique 3 T₁)
    {x y : V} (hxS : x ∈ smallCrossDegreeVerts G V₁ V₂ n) (hxT₁ : x ∈ T₁)
    (hyS : y ∈ smallCrossDegreeVerts G V₂ V₃ n) (hyT₁ : y ∉ T₁) (hyF : y ∉ F)
    (hF2 : ((T₁ ∪ F) ∩ V₂).card < partCrossDegree G V₂ V₃ y)
    (hF3 : ((T₁ ∪ F) ∩ V₃).card < partCrossDegree G V₂ V₃ y)
    (hnot13 : ∀ w ∈ V₃ \ (T₁ ∪ F), w ∉ smallCrossDegreeVerts G V₁ V₃ n) :
    ∃ T₂ : Finset V, G.IsNClique 3 T₂ ∧ Disjoint T₁ T₂ ∧ y ∈ T₂ := by
  rcases (SimpleGraph.isTripartiteWith_iff G V₁ V₂ V₃).mp hG with ⟨h12, h13, h23, _, _, _, _⟩
  have hT₁_inter := card_inter_triangle_eq_one hG hT₁_cl
  have hx_mem := (mem_smallCrossDegreeVerts_iff G V₁ V₂ n x).mp hxS
  have hy_mem := (mem_smallCrossDegreeVerts_iff G V₂ V₃ n y).mp hyS
  obtain ⟨y₂, hy₂, y₃, hy₃, hy₂₃, hy_eq⟩ := exists_crossEdge_sdiff G h23 hy_mem.1
    (fun h ↦ (Finset.mem_union.mp h).elim hyT₁ hyF) hF2 hF3
  have hy₂' : y₂ ∈ V₂ \ T₁ := Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp hy₂).1, fun h ↦ (Finset.mem_sdiff.mp hy₂).2 (Finset.mem_union_left _ h)⟩
  have hy₃' : y₃ ∈ V₃ \ T₁ := Finset.mem_sdiff.mpr
    ⟨(Finset.mem_sdiff.mp hy₃).1, fun h ↦ (Finset.mem_sdiff.mp hy₃).2 (Finset.mem_union_left _ h)⟩
  have hy₃_deg : n ≤ 2 * G.crossDegree V₁ y₃ := by
    have hnot := mt (fun h ↦ (mem_smallCrossDegreeVerts_iff G V₁ V₃ n y₃).mpr
      ⟨Finset.mem_union_right _ (Finset.mem_sdiff.mp hy₃).1, h⟩) (hnot13 y₃ hy₃)
    rw [partCrossDegree_right G h13 (Finset.mem_sdiff.mp hy₃).1] at hnot; omega
  have := crossNeighbors_sdiff_card_ge G h12 h1 h2 hn2 he12 hT₁_inter.1.le hx_mem.1 hxT₁ hy₂'
  have := crossNeighbors_sdiff_card_ge_deg_sub G hT₁_inter.1.le y₃
  have : (V₁ \ T₁).card = n - 1 := by
    have hs := Finset.card_sdiff_add_card_inter V₁ T₁; rw [Finset.inter_comm] at hs; omega
  have hlt : (V₁ \ T₁).card < (G.crossNeighbors V₁ y₂ \ T₁).card +
      (G.crossNeighbors V₁ y₃ \ T₁).card := by have := hx_mem.2; omega
  obtain ⟨y₁, _, hT₂_cl, hdisj⟩ := exists_triangle_from_edge_sdiff G V₁
    (Finset.mem_sdiff.mp hy₂').2 (Finset.mem_sdiff.mp hy₃').2 hy₂₃ hlt
  exact ⟨{y₂, y₃, y₁}, hT₂_cl, hdisj, by rcases hy_eq with rfl | rfl <;> simp⟩

private lemma exists_triangle_sdiff_cover_s13 [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {V₁ V₂ V₃ : Finset V} {n : ℕ}
    (hG : G.IsTripartiteWith V₁ V₂ V₃) (h1 : V₁.card = n) (h2 : V₂.card = n) (h3 : V₃.card = n)
    (hn3 : 3 ≤ n) (he12 : n * (n - 1) + 1 ≤ (G.interedges V₁ V₂).card)
    (he23 : n * (n - 1) + 1 ≤ (G.interedges V₂ V₃).card)
    {𝓣 : Finset (Finset V)} (hk : 𝓣.card ≤ 2) (hcl : ∀ T ∈ 𝓣, G.IsNClique 3 T)
    (hdisj : (𝓣 : Set (Finset V)).Pairwise Disjoint)
    {x y z : V} (hxS : x ∈ smallCrossDegreeVerts G V₁ V₂ n) (hxU : x ∈ 𝓣.biUnion id)
    (hyS : y ∈ smallCrossDegreeVerts G V₂ V₃ n) (hyU : y ∈ 𝓣.biUnion id)
    (hzS : z ∈ smallCrossDegreeVerts G V₁ V₃ n) (hzU : z ∉ 𝓣.biUnion id)
    (hz_deg : 𝓣.card < partCrossDegree G V₁ V₃ z) :
    ∃ T₃ : Finset V, G.IsNClique 3 T₃ ∧ (∀ T ∈ 𝓣, Disjoint T T₃) ∧ z ∈ T₃ := by
  rcases (SimpleGraph.isTripartiteWith_iff G V₁ V₂ V₃).mp hG with ⟨h12, h13, h23, _, _, _, _⟩
  have hU_inter := card_inter_biUnion_triangles hG hcl hdisj
  have hx_mem := (mem_smallCrossDegreeVerts_iff G V₁ V₂ n x).mp hxS
  have hy_mem := (mem_smallCrossDegreeVerts_iff G V₂ V₃ n y).mp hyS
  have hz_mem := (mem_smallCrossDegreeVerts_iff G V₁ V₃ n z).mp hzS
  obtain ⟨z₁, hz₁, z₃, hz₃, hz₁₃, hz_eq⟩ := exists_crossEdge_sdiff G h13 hz_mem.1 hzU
    (by omega) (by omega)
  have hA := crossNeighbors_sdiff_card_ge G h12.symm h2 h1 (by omega)
    (by rwa [← card_interedges_comm]) hU_inter.2.1.le (by simpa [Finset.union_comm] using hx_mem.1)
    hxU hz₁
  have := crossNeighbors_sdiff_card_ge G h23 h2 h3 (by omega) he23 hU_inter.2.1.le hy_mem.1 hyU hz₃
  rw [partCrossDegree_comm G h12] at hA
  have : (V₂ \ 𝓣.biUnion id).card = n - 𝓣.card := by
    have hs := Finset.card_sdiff_add_card_inter V₂ (𝓣.biUnion id)
    rw [Finset.inter_comm] at hs; omega
  have hlt : (V₂ \ 𝓣.biUnion id).card < (G.crossNeighbors V₂ z₁ \ 𝓣.biUnion id).card +
      (G.crossNeighbors V₂ z₃ \ 𝓣.biUnion id).card := by
    have := hx_mem.2; have := hy_mem.2; omega
  obtain ⟨z₂, _, hT₃_cl, hU_disj⟩ := exists_triangle_from_edge_sdiff G V₂
    (Finset.mem_sdiff.mp hz₁).2 (Finset.mem_sdiff.mp hz₃).2 hz₁₃ hlt
  exact ⟨{z₁, z₃, z₂}, hT₃_cl, fun T hT ↦ hU_disj.mono_left (Finset.subset_biUnion_of_mem id hT),
    by rcases hz_eq with rfl | rfl <;> simp⟩

private lemma cover_small_degree_case1_ordered [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {V₁ V₂ V₃ : Finset V} {n : ℕ}
    (hn : 240 < n) (hG : G.IsTripartiteWith V₁ V₂ V₃)
    (h1 : V₁.card = n) (h2 : V₂.card = n) (h3 : V₃.card = n)
    (hdens : FactorDensityCond n (G.edgeDensity V₁ V₂ : ℝ) (G.edgeDensity V₁ V₃ : ℝ)
      (G.edgeDensity V₂ V₃ : ℝ))
    (hdelta23 : ∀ v ∈ V₂ ∪ V₃, 2 ≤ partCrossDegree G V₂ V₃ v)
    (hScard : (smallCrossDegreeVerts G V₁ V₂ n ∪ smallCrossDegreeVerts G V₁ V₃ n ∪
      smallCrossDegreeVerts G V₂ V₃ n).card = 2)
    {x y : V} (hx : x ∈ smallCrossDegreeVerts G V₁ V₂ n)
    (hy : y ∈ smallCrossDegreeVerts G V₂ V₃ n)
    (hy_not12 : y ∉ smallCrossDegreeVerts G V₁ V₂ n)
    (hy_not13 : y ∉ smallCrossDegreeVerts G V₁ V₃ n) :
    CoverSmallGoal G V₁ V₂ V₃ n := by
  have hedge := interedges_ge_of_factorDensityCond (by omega) h1 h2 h3 hdens
  obtain ⟨T₁, hT₁_cl, hxT₁⟩ := mem_triangle_of_factorDensityCond G (by omega) hG h1 h2 h3 hdens x
  have hyx : y ≠ x := fun h ↦ hy_not12 (h ▸ hx)
  let S := smallCrossDegreeVerts G V₁ V₂ n ∪ smallCrossDegreeVerts G V₁ V₃ n ∪
    smallCrossDegreeVerts G V₂ V₃ n
  have hS_eq : S = {x, y} := (Finset.eq_of_subset_of_card_le (Finset.insert_subset_iff.mpr
    ⟨Finset.mem_union_left _ (Finset.mem_union_left _ hx), Finset.singleton_subset_iff.mpr
      (Finset.mem_union_right _ hy)⟩) (by rw [Finset.card_pair hyx.symm, hScard])).symm
  by_cases hyT₁ : y ∈ T₁
  · refine ⟨{T₁}, by simp, fun T hT ↦ (Finset.mem_singleton.mp hT) ▸ hT₁_cl, by simp, ?_,
      by rw [Finset.card_singleton, hScard]; decide⟩
    change S ⊆ ({T₁} : Finset (Finset V)).biUnion id; rw [hS_eq]; intro z hz
    simp only [Finset.mem_biUnion, Finset.mem_singleton, id_eq, exists_eq_left]
    exact (Finset.mem_insert.mp hz).elim (fun h ↦ h ▸ hxT₁)
      (fun h ↦ (Finset.mem_singleton.mp h) ▸ hyT₁)
  · have hT₁_inter := card_inter_triangle_eq_one hG hT₁_cl
    have hnot13 : ∀ w ∈ V₃ \ (T₁ ∪ ∅), w ∉ smallCrossDegreeVerts G V₁ V₃ n := fun w hw hw13 ↦ by
      have hwS : w ∈ S := Finset.mem_union_left _ (Finset.mem_union_right _ hw13)
      rw [hS_eq] at hwS
      exact (Finset.mem_insert.mp hwS).elim (fun h ↦ (Finset.mem_sdiff.mp hw).2
        (Finset.mem_union_left _ (h ▸ hxT₁)))
        (fun h ↦ hy_not13 ((Finset.mem_singleton.mp h) ▸ hw13))
    have := hdelta23 y ((mem_smallCrossDegreeVerts_iff G V₂ V₃ n y).mp hy).1
    obtain ⟨T₂, hT₂_cl, hT₁₂_disj, hyT₂⟩ := exists_triangle_sdiff_cover_s23 G hG h1 h2
      (by omega) hedge.1 hT₁_cl hx hxT₁ hy hyT₁ (Finset.notMem_empty y)
      (by simp [hT₁_inter.2.1]; omega) (by simp [hT₁_inter.2.2]; omega) hnot13
    have hcard2 : ({T₁, T₂} : Finset (Finset V)).card ≤ 2 := Finset.card_le_two
    refine ⟨{T₁, T₂}, by omega, fun T hT ↦ (Finset.mem_insert.mp hT).elim (fun h ↦ h ▸ hT₁_cl)
        (fun h ↦ (Finset.mem_singleton.mp h) ▸ hT₂_cl), pairwise_disj_pair hT₁₂_disj, ?_, by omega⟩
    change S ⊆ ({T₁, T₂} : Finset (Finset V)).biUnion id; rw [hS_eq]; intro w hw
    simp only [Finset.mem_biUnion, Finset.mem_insert, Finset.mem_singleton, id_eq]
    exact (Finset.mem_insert.mp hw).elim (fun h ↦ ⟨T₁, Or.inl rfl, h ▸ hxT₁⟩)
      (fun h ↦ ⟨T₂, Or.inr rfl, (Finset.mem_singleton.mp h) ▸ hyT₂⟩)

private lemma cover_small_degree_case2_ordered [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {V₁ V₂ V₃ : Finset V} {n : ℕ}
    (hn : 240 < n) (hG : G.IsTripartiteWith V₁ V₂ V₃)
    (h1 : V₁.card = n) (h2 : V₂.card = n) (h3 : V₃.card = n)
    (hdens : FactorDensityCond n (G.edgeDensity V₁ V₂ : ℝ) (G.edgeDensity V₁ V₃ : ℝ)
      (G.edgeDensity V₂ V₃ : ℝ))
    (hScard : (smallCrossDegreeVerts G V₁ V₂ n ∪ smallCrossDegreeVerts G V₁ V₃ n ∪
      smallCrossDegreeVerts G V₂ V₃ n).card = 3)
    (x y z : V) (hx : x ∈ smallCrossDegreeVerts G V₁ V₂ n)
    (hy : y ∈ smallCrossDegreeVerts G V₂ V₃ n) (hz : z ∈ smallCrossDegreeVerts G V₁ V₃ n)
    (hxy_deg : partCrossDegree G V₁ V₂ x ≤ partCrossDegree G V₂ V₃ y)
    (hyz_deg : partCrossDegree G V₂ V₃ y ≤ partCrossDegree G V₁ V₃ z) :
    CoverSmallGoal G V₁ V₂ V₃ n := by
  rcases (SimpleGraph.isTripartiteWith_iff G V₁ V₂ V₃).mp hG with ⟨h12, h13, h23, _, _, _, _⟩
  have hedge := interedges_ge_of_factorDensityCond (by omega) h1 h2 h3 hdens
  have uniq : ∀ {U W : Finset V}, Disjoint U W → U.card = n → W.card = n →
      n * (n - 1) + 1 ≤ (G.interedges U W).card → ∀ {v : V}, v ∈ smallCrossDegreeVerts G U W n →
      smallCrossDegreeVerts G U W n = {v} := fun {_ _} hUW hU hW he {_} hv ↦
    Finset.eq_singleton_iff_unique_mem.mpr ⟨hv, fun w hw ↦
      Finset.card_le_one.mp (card_smallCrossDegreeVerts_le_one G hUW hU hW he) w hw _ hv⟩
  have hS12 := uniq h12 h1 h2 hedge.1 hx
  have hS13 := uniq h13 h1 h3 hedge.2.1 hz
  have hS23 := uniq h23 h2 h3 hedge.2.2 hy
  have hS_sub : smallCrossDegreeVerts G V₁ V₂ n ∪ smallCrossDegreeVerts G V₁ V₃ n ∪
      smallCrossDegreeVerts G V₂ V₃ n ⊆ {x, y, z} := by
    rw [hS12, hS13, hS23]; intro w hw
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
  have hyz_ne : y ≠ z := fun heq ↦ by
    have hsub2 : ({x, y, z} : Finset V) ⊆ {x, z} := by
      rw [heq]; intro w hw; simp only [Finset.mem_insert, Finset.mem_singleton] at hw ⊢; tauto
    have := (Finset.card_le_card (hS_sub.trans hsub2)).trans Finset.card_le_two; omega
  have hx_mem := (mem_smallCrossDegreeVerts_iff G V₁ V₂ n x).mp hx
  have hy_mem := (mem_smallCrossDegreeVerts_iff G V₂ V₃ n y).mp hy
  have hz_mem := (mem_smallCrossDegreeVerts_iff G V₁ V₃ n z).mp hz
  have hd23_ge3 : 3 ≤ partCrossDegree G V₂ V₃ y := by
    by_contra hlt
    have hineq := factorDensityCond_interedges_ineq (by omega) h2 h1 h3
      (factorDensityCond_graph_swap_xy G hdens) (by rw [card_interedges_comm]; omega) (by omega)
    rw [card_interedges_comm G V₂ V₁] at hineq
    have h12l := card_interedges_le_partCrossDegree_add G h12 h1 h2 hx_mem.1
    have h23l := card_interedges_le_partCrossDegree_add G h23 h2 h3 hy_mem.1
    have h13l := card_interedges_le_partCrossDegree_add G h13 h1 h3 hz_mem.1
    have : (n - 1) * n = n * (n - 1) := Nat.mul_comm _ _
    have h12' : (G.interedges V₁ V₂).card - n * (n - 1) ≤ 2 := by omega
    have h23' : (G.interedges V₂ V₃).card - n * (n - 1) ≤ 2 := by omega
    have hg := (Nat.mul_le_mul h12' h23').trans (by decide : 2 * 2 ≤ 4)
    have : n * n = n * (n - 1) + n := by zify [(by omega : 1 ≤ n)]; ring
    omega
  obtain ⟨T₁, hT₁_cl, hxT₁⟩ := mem_triangle_of_factorDensityCond G (by omega) hG h1 h2 h3 hdens x
  have hT₁_inter := card_inter_triangle_eq_one hG hT₁_cl
  have h12_cov : ∃ 𝓣₂ : Finset (Finset V), 𝓣₂.card ≤ 2 ∧ (∀ T ∈ 𝓣₂, G.IsNClique 3 T) ∧
      (𝓣₂ : Set (Finset V)).Pairwise Disjoint ∧ x ∈ 𝓣₂.biUnion id ∧ y ∈ 𝓣₂.biUnion id := by
    by_cases hyT₁ : y ∈ T₁
    · exact ⟨{T₁}, by simp, fun T hT ↦ (Finset.mem_singleton.mp hT) ▸ hT₁_cl, by simp,
        by simpa using hxT₁, by simpa using hyT₁⟩
    · have hnot13 : ∀ w ∈ V₃ \ (T₁ ∪ {z}), w ∉ smallCrossDegreeVerts G V₁ V₃ n := fun w hw h ↦
        (Finset.mem_sdiff.mp hw).2 (Finset.mem_union_right _
          (by rw [hS13, Finset.mem_singleton] at h; simp [h]))
      have hF_le : ∀ {W : Finset V}, (T₁ ∩ W).card = 1 →
          ((T₁ ∪ {z}) ∩ W).card < partCrossDegree G V₂ V₃ y := fun {W} hTW ↦ by
        rw [Finset.union_inter_distrib_right]
        have : ({z} ∩ W).card ≤ 1 :=
          (Finset.card_le_card (Finset.inter_subset_left : {z} ∩ W ⊆ {z})).trans (by simp)
        have := Finset.card_union_le (T₁ ∩ W) ({z} ∩ W); omega
      obtain ⟨T₂, hT₂_cl, hT₁₂_disj, hyT₂⟩ := exists_triangle_sdiff_cover_s23 G hG h1 h2
        (by omega) hedge.1 hT₁_cl hx hxT₁ hy hyT₁ (Finset.mem_singleton.not.mpr hyz_ne)
        (hF_le hT₁_inter.2.1) (hF_le hT₁_inter.2.2) hnot13
      exact ⟨{T₁, T₂}, Finset.card_le_two, fun T hT ↦ (Finset.mem_insert.mp hT).elim
        (fun h ↦ h ▸ hT₁_cl) (fun h ↦ (Finset.mem_singleton.mp h) ▸ hT₂_cl),
        pairwise_disj_pair hT₁₂_disj, Finset.mem_biUnion.mpr ⟨T₁, by simp, hxT₁⟩,
        Finset.mem_biUnion.mpr ⟨T₂, by simp, hyT₂⟩⟩
  obtain ⟨𝓣₂, h2_card, h2_cl, h2_pw, hxU, hyU⟩ := h12_cov
  by_cases hzU : z ∈ 𝓣₂.biUnion id
  · refine ⟨𝓣₂, by omega, h2_cl, h2_pw, hS_sub.trans fun w hw ↦ ?_, by omega⟩
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact hxU
    · exact (Finset.mem_insert.mp hw').elim (fun h ↦ h ▸ hyU)
        (fun h ↦ (Finset.mem_singleton.mp h) ▸ hzU)
  · obtain ⟨T₃, hT₃_cl, hT₃_disj, hzT₃⟩ := exists_triangle_sdiff_cover_s13 G hG h1 h2 h3
      (by omega) hedge.1 hedge.2.2 h2_card h2_cl h2_pw hx hxU hy hyU hz hzU (by omega)
    refine ⟨insert T₃ 𝓣₂, (Finset.card_insert_le _ _).trans (by omega),
      fun T hT ↦ (Finset.mem_insert.mp hT).elim (fun h ↦ h ▸ hT₃_cl) (h2_cl T),
      pairwise_disj_insert h2_pw hT₃_disj, hS_sub.trans fun w hw ↦ ?_,
      (Finset.card_insert_le _ _).trans (by omega)⟩
    have lift : ∀ {v : V}, v ∈ 𝓣₂.biUnion id → v ∈ (insert T₃ 𝓣₂).biUnion id := fun hv ↦ by
      obtain ⟨T, hT, h⟩ := Finset.mem_biUnion.mp hv
      exact Finset.mem_biUnion.mpr ⟨T, Finset.mem_insert_of_mem hT, h⟩
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact lift hxU
    · exact (Finset.mem_insert.mp hw').elim (fun h ↦ h ▸ lift hyU)
        (fun h ↦ Finset.mem_biUnion.mpr ⟨T₃, Finset.mem_insert_self _ _,
          (Finset.mem_singleton.mp h) ▸ hzT₃⟩)

private lemma exists_unique_mem_three {α : Type*} [DecidableEq α] {A B C : Finset α}
    (hA : A.card ≤ 1) (hB : B.card ≤ 1) (hC : C.card ≤ 1) (hU : (A ∪ B ∪ C).card = 2) :
    ∃ y ∈ A ∪ B ∪ C, (y ∈ C ∧ y ∉ A ∧ y ∉ B) ∨ (y ∈ B ∧ y ∉ A ∧ y ∉ C) ∨
      (y ∈ A ∧ y ∉ B ∧ y ∉ C) := by
  classical
  by_contra! h
  let U := A ∪ B ∪ C
  have hle : ∀ S : Finset α, S.card ≤ 1 → ∑ y ∈ U, (if y ∈ S then 1 else 0) ≤ 1 := fun S hS ↦ by
    rw [← Finset.sum_filter, Finset.sum_const, smul_eq_mul, mul_one]
    exact (Finset.card_le_card (fun _ hx ↦ (Finset.mem_filter.mp hx).2 :
      U.filter (· ∈ S) ⊆ S)).trans hS
  have hge : ∑ y ∈ U, ((if y ∈ A then 1 else 0) + (if y ∈ B then 1 else 0) +
      (if y ∈ C then 1 else 0)) ≥ 2 * U.card := by
    calc 2 * U.card = ∑ _y ∈ U, 2 := by simp [mul_comm]
      _ ≤ _ := Finset.sum_le_sum fun y hy ↦ by
        have h' := h y hy
        by_cases ha : y ∈ A <;> by_cases hb : y ∈ B <;> by_cases hc : y ∈ C <;>
          simp only [ha, hb, hc, ↓reduceIte]
        all_goals first | omega |
          (exfalso; simp only [U, Finset.mem_union, ha, hb, hc] at hy h'; tauto)
  simp only [Finset.sum_add_distrib] at hge
  have hU2 : U.card = 2 := hU; have := hle A hA; have := hle B hB; have := hle C hC; omega

private lemma cover_small_degree_deg_one_bc [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {A B C : Finset V} {n : ℕ} (hn : 240 < n)
    (hG : G.IsTripartiteWith A B C) (hA : A.card = n) (hB : B.card = n) (hC : C.card = n)
    (hdens : FactorDensityCond n (G.edgeDensity A B : ℝ) (G.edgeDensity A C : ℝ)
      (G.edgeDensity B C : ℝ))
    (heAB : n * (n - 1) + 2 ≤ (G.interedges A B).card)
    (heAC : n * (n - 1) + 2 ≤ (G.interedges A C).card)
    (heBC : n * (n - 1) + 1 ≤ (G.interedges B C).card)
    (hSc : 2 ≤ (smallCrossDegreeVerts G A B n ∪ smallCrossDegreeVerts G A C n ∪
      smallCrossDegreeVerts G B C n).card)
    {x : V} (hxV : x ∈ B ∪ C) (hx1 : partCrossDegree G B C x = 1) :
    CoverSmallGoal G A B C n := by
  rcases (SimpleGraph.isTripartiteWith_iff G A B C).mp hG with ⟨_, _, hBC, _, _, _, _⟩
  have hxS : x ∈ smallCrossDegreeVerts G B C n :=
    (mem_smallCrossDegreeVerts_iff G B C n x).mpr ⟨hxV, by omega⟩
  have hS_BC : smallCrossDegreeVerts G B C n = {x} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hxS, fun w hw ↦
      Finset.card_le_one.mp (card_smallCrossDegreeVerts_le_one G hBC hB hC heBC) w hw x hxS⟩
  have hpos : 0 < ((smallCrossDegreeVerts G A B n ∪ smallCrossDegreeVerts G A C n ∪
      smallCrossDegreeVerts G B C n).erase x).card := by
    have := Finset.card_erase_of_mem (Finset.mem_union_right _ hxS :
      x ∈ smallCrossDegreeVerts G A B n ∪ smallCrossDegreeVerts G A C n ∪
        smallCrossDegreeVerts G B C n)
    omega
  obtain ⟨y, hy⟩ := Finset.card_pos.mp hpos
  have hy_or : y ∈ smallCrossDegreeVerts G A B n ∨ y ∈ smallCrossDegreeVerts G A C n := by
    rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hy) with h | h
    · exact Finset.mem_union.mp h
    · rw [hS_BC, Finset.mem_singleton] at h; exact absurd h (Finset.ne_of_mem_erase hy)
  rcases hy_or with hyAB | hyAC
  · simp only [CoverSmallGoal, ← smallUnion_swap_yz G hBC n]
    exact cover_small_degree_deg_one_case G hn hG.symm_yz hA hC hB
      (factorDensityCond_graph_swap_yz G hdens) heAB (by rwa [card_interedges_comm])
      (by simpa [Finset.union_comm] using hxV) (by rwa [partCrossDegree_comm G hBC]) hyAB
  · exact cover_small_degree_deg_one_case G hn hG hA hB hC hdens heAC heBC hxV hx1 hyAC

private lemma cover_small_degree_case1_bc [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {A B C : Finset V} {n : ℕ} (hn : 240 < n)
    (hG : G.IsTripartiteWith A B C) (hA : A.card = n) (hB : B.card = n) (hC : C.card = n)
    (hdens : FactorDensityCond n (G.edgeDensity A B : ℝ) (G.edgeDensity A C : ℝ)
      (G.edgeDensity B C : ℝ))
    (hBC2 : ∀ v ∈ B ∪ C, 2 ≤ partCrossDegree G B C v)
    (hSc : (smallCrossDegreeVerts G A B n ∪ smallCrossDegreeVerts G A C n ∪
      smallCrossDegreeVerts G B C n).card = 2)
    (heBC : n * (n - 1) + 1 ≤ (G.interedges B C).card)
    {y : V} (hy : y ∈ smallCrossDegreeVerts G B C n)
    (hyAB : y ∉ smallCrossDegreeVerts G A B n) (hyAC : y ∉ smallCrossDegreeVerts G A C n) :
    CoverSmallGoal G A B C n := by
  rcases (SimpleGraph.isTripartiteWith_iff G A B C).mp hG with ⟨_, _, hBC, _, _, _, _⟩
  have hS_BC : smallCrossDegreeVerts G B C n = {y} := Finset.eq_singleton_iff_unique_mem.mpr
    ⟨hy, fun w hw ↦
      Finset.card_le_one.mp (card_smallCrossDegreeVerts_le_one G hBC hB hC heBC) w hw y hy⟩
  have hpos : 0 < ((smallCrossDegreeVerts G A B n ∪ smallCrossDegreeVerts G A C n ∪
      smallCrossDegreeVerts G B C n).erase y).card := by
    have := Finset.card_erase_of_mem (Finset.mem_union_right _ hy :
      y ∈ smallCrossDegreeVerts G A B n ∪ smallCrossDegreeVerts G A C n ∪
        smallCrossDegreeVerts G B C n)
    omega
  obtain ⟨x, hx⟩ := Finset.card_pos.mp hpos
  have hx_or : x ∈ smallCrossDegreeVerts G A B n ∨ x ∈ smallCrossDegreeVerts G A C n := by
    rcases Finset.mem_union.mp (Finset.mem_of_mem_erase hx) with h | h
    · exact Finset.mem_union.mp h
    · rw [hS_BC, Finset.mem_singleton] at h; exact absurd h (Finset.ne_of_mem_erase hx)
  rcases hx_or with hxAB | hxAC
  · exact cover_small_degree_case1_ordered G hn hG hA hB hC hdens hBC2 hSc hxAB hy hyAB hyAC
  · simp only [CoverSmallGoal, ← smallUnion_swap_yz G hBC n]
    exact cover_small_degree_case1_ordered G hn hG.symm_yz hA hC hB
      (factorDensityCond_graph_swap_yz G hdens)
      (fun v hv ↦ by rw [partCrossDegree_comm G hBC]
                     exact hBC2 v (by simpa [Finset.union_comm] using hv))
      (by rw [smallUnion_swap_yz G hBC n]; exact hSc)
      hxAC (by rwa [smallCrossDegreeVerts_comm G hBC n]) hyAC hyAB

private lemma cover_small_degree_case2_max_xz [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {A B C : Finset V} {n : ℕ} (hn : 240 < n)
    (hG : G.IsTripartiteWith A B C) (hA : A.card = n) (hB : B.card = n) (hC : C.card = n)
    (hdens : FactorDensityCond n (G.edgeDensity A B : ℝ) (G.edgeDensity A C : ℝ)
      (G.edgeDensity B C : ℝ))
    (hSc : (smallCrossDegreeVerts G A B n ∪ smallCrossDegreeVerts G A C n ∪
      smallCrossDegreeVerts G B C n).card = 3)
    {x y z : V} (hx : x ∈ smallCrossDegreeVerts G A B n)
    (hy : y ∈ smallCrossDegreeVerts G B C n) (hz : z ∈ smallCrossDegreeVerts G A C n)
    (hxz : partCrossDegree G A B x ≤ partCrossDegree G A C z)
    (hyz : partCrossDegree G B C y ≤ partCrossDegree G A C z) :
    CoverSmallGoal G A B C n := by
  rcases le_total (partCrossDegree G A B x) (partCrossDegree G B C y) with hxy | hyx
  · exact cover_small_degree_case2_ordered G hn hG hA hB hC hdens hSc x y z hx hy hz hxy hyz
  · rcases (SimpleGraph.isTripartiteWith_iff G A B C).mp hG with ⟨hAB, hAC, hBC, _, _, _, _⟩
    simp only [CoverSmallGoal, ← smallUnion_swap_xz G hAB hAC hBC n]
    exact cover_small_degree_case2_ordered G hn hG.rotate_left.symm_xy hC hB hA
      (factorDensityCond_graph_swap_xy G (factorDensityCond_graph_rot_left G hdens))
      (by rw [smallUnion_swap_xz G hAB hAC hBC n]; exact hSc) y x z
      (by rwa [smallCrossDegreeVerts_comm G hBC n]) (by rwa [smallCrossDegreeVerts_comm G hAB n])
      (by rwa [smallCrossDegreeVerts_comm G hAC n])
      (by rw [partCrossDegree_comm G hBC, partCrossDegree_comm G hAB]; exact hyx)
      (by rw [partCrossDegree_comm G hAB, partCrossDegree_comm G hAC]; exact hxz)

/-- If `G` satisfies `FactorDensityCond` for `n > 240` and at least two bipartite subgraphs have
at least `n * (n - 1) + 2` edges, then `S₁₂ ∪ S₁₃ ∪ S₂₃` is covered by at most `3` pairwise
vertex-disjoint triangles (at most `|S₁₂ ∪ S₁₃ ∪ S₂₃|`). -/
theorem exists_disjoint_triangles_cover_small_degree
    {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {V₁ V₂ V₃ : Finset V} {n : ℕ} (hn : 240 < n) (hG : G.IsTripartiteWith V₁ V₂ V₃)
    (h1 : V₁.card = n) (h2 : V₂.card = n) (h3 : V₃.card = n)
    (hdens : FactorDensityCond n (G.edgeDensity V₁ V₂ : ℝ) (G.edgeDensity V₁ V₃ : ℝ)
      (G.edgeDensity V₂ V₃ : ℝ))
    (htwo : (n * (n - 1) + 2 ≤ (G.interedges V₁ V₂).card ∧
        n * (n - 1) + 2 ≤ (G.interedges V₁ V₃).card) ∨
      (n * (n - 1) + 2 ≤ (G.interedges V₁ V₂).card ∧
        n * (n - 1) + 2 ≤ (G.interedges V₂ V₃).card) ∨
      (n * (n - 1) + 2 ≤ (G.interedges V₁ V₃).card ∧
        n * (n - 1) + 2 ≤ (G.interedges V₂ V₃).card)) :
    ∃ 𝓣 : Finset (Finset V), 𝓣.card ≤ 3 ∧ (∀ T ∈ 𝓣, G.IsNClique 3 T) ∧
      (𝓣 : Set (Finset V)).Pairwise Disjoint ∧
      smallCrossDegreeVerts G V₁ V₂ n ∪ smallCrossDegreeVerts G V₁ V₃ n ∪
        smallCrossDegreeVerts G V₂ V₃ n ⊆ 𝓣.biUnion id ∧
      𝓣.card ≤ (smallCrossDegreeVerts G V₁ V₂ n ∪ smallCrossDegreeVerts G V₁ V₃ n ∪
        smallCrossDegreeVerts G V₂ V₃ n).card := by
  change CoverSmallGoal G V₁ V₂ V₃ n
  rcases (SimpleGraph.isTripartiteWith_iff G V₁ V₂ V₃).mp hG with ⟨h12, h13, h23, _, _, _, _⟩
  have hedge := interedges_ge_of_factorDensityCond (by omega) h1 h2 h3 hdens
  let S := smallCrossDegreeVerts G V₁ V₂ n ∪ smallCrossDegreeVerts G V₁ V₃ n ∪
    smallCrossDegreeVerts G V₂ V₃ n
  have h12_le := card_smallCrossDegreeVerts_le_one G h12 h1 h2 hedge.1
  have h13_le := card_smallCrossDegreeVerts_le_one G h13 h1 h3 hedge.2.1
  have h23_le := card_smallCrossDegreeVerts_le_one G h23 h2 h3 hedge.2.2
  have hS_le3 : S.card ≤ 3 := (Finset.card_union_le _ _).trans
    (Nat.add_le_add ((Finset.card_union_le _ _).trans (by omega)) h23_le)
  by_cases hS_le1 : S.card ≤ 1
  · rcases S.eq_empty_or_nonempty with hS_emp | ⟨v, hvS⟩
    · exact ⟨∅, by simp, fun _ h ↦ absurd h (Finset.notMem_empty _), by simp,
        by change S ⊆ ∅; rw [hS_emp], by simp⟩
    · obtain ⟨T, hT_cl, hvT⟩ := mem_triangle_of_factorDensityCond G (by omega) hG h1 h2 h3 hdens v
      have hS_eq : S = {v} := Finset.eq_singleton_iff_unique_mem.mpr
        ⟨hvS, fun w hw ↦ Finset.card_le_one.mp hS_le1 w hw v hvS⟩
      refine ⟨{T}, by simp, fun T' hT' ↦ (Finset.mem_singleton.mp hT') ▸ hT_cl, by simp,
        by change S ⊆ ({T} : Finset (Finset V)).biUnion id; rw [hS_eq]; simp [hvT],
        by rw [Finset.card_singleton]; exact Finset.card_pos.mpr ⟨v, hvS⟩⟩
  have hS_ge2 : 2 ≤ S.card := by omega
  by_cases hd1 : (∃ x ∈ V₁ ∪ V₂, partCrossDegree G V₁ V₂ x = 1) ∨
      (∃ x ∈ V₁ ∪ V₃, partCrossDegree G V₁ V₃ x = 1) ∨
      (∃ x ∈ V₂ ∪ V₃, partCrossDegree G V₂ V₃ x = 1)
  · rcases hd1 with ⟨x, hxV, hx1⟩ | ⟨x, hxV, hx1⟩ | ⟨x, hxV, hx1⟩
    · have := card_interedges_le_partCrossDegree_add G h12 h1 h2 hxV
      have := Nat.mul_comm (n - 1) n
      simp only [CoverSmallGoal, ← smallUnion_rot_right G h13 h23 n]
      exact cover_small_degree_deg_one_bc G hn hG.rotate_right h3 h1 h2
        (factorDensityCond_graph_rot_right G hdens) (by rw [card_interedges_comm]; omega)
        (by rw [card_interedges_comm]; omega) hedge.1
        (by rw [smallUnion_rot_right G h13 h23 n]; exact hS_ge2) hxV hx1
    · have := card_interedges_le_partCrossDegree_add G h13 h1 h3 hxV
      have := Nat.mul_comm (n - 1) n
      simp only [CoverSmallGoal, ← smallUnion_swap_xy G h12 n]
      exact cover_small_degree_deg_one_bc G hn hG.symm_xy h2 h1 h3
        (factorDensityCond_graph_swap_xy G hdens) (by rw [card_interedges_comm]; omega)
        (by omega) hedge.2.1 (by rw [smallUnion_swap_xy G h12 n]; exact hS_ge2) hxV hx1
    · have := card_interedges_le_partCrossDegree_add G h23 h2 h3 hxV
      have := Nat.mul_comm (n - 1) n
      exact cover_small_degree_deg_one_bc G hn hG h1 h2 h3 hdens
        (by omega) (by omega) hedge.2.2 hS_ge2 hxV hx1
  push Not at hd1
  have hd_ge2 : ∀ {U W : Finset V}, Disjoint U W → U.card = n → W.card = n →
      n * (n - 1) + 1 ≤ (G.interedges U W).card → (∀ v ∈ U ∪ W, partCrossDegree G U W v ≠ 1) →
      ∀ v ∈ U ∪ W, 2 ≤ partCrossDegree G U W v := fun hUW hU hW he hne v hv ↦ by
    have := card_interedges_le_partCrossDegree_add G hUW hU hW hv
    have := Nat.mul_comm (n - 1) n; have := hne v hv; omega
  have hd12 := hd_ge2 h12 h1 h2 hedge.1 hd1.1
  have hd13 := hd_ge2 h13 h1 h3 hedge.2.1 hd1.2.1
  have hd23 := hd_ge2 h23 h2 h3 hedge.2.2 hd1.2.2
  rcases Nat.eq_or_lt_of_le hS_ge2 with hS_eq2 | hS_gt2
  · obtain ⟨y, _, ⟨hy23, hy12, hy13⟩ | ⟨hy13, hy12, hy23⟩ | ⟨hy12, hy13, hy23⟩⟩ :=
      exists_unique_mem_three h12_le h13_le h23_le hS_eq2.symm
    · exact cover_small_degree_case1_bc G hn hG h1 h2 h3 hdens hd23 hS_eq2.symm hedge.2.2
        hy23 hy12 hy13
    · simp only [CoverSmallGoal, ← smallUnion_swap_xy G h12 n]
      exact cover_small_degree_case1_bc G hn hG.symm_xy h2 h1 h3
        (factorDensityCond_graph_swap_xy G hdens) hd13
        (by rw [smallUnion_swap_xy G h12 n]; exact hS_eq2.symm) hedge.2.1 hy13
        (by rwa [smallCrossDegreeVerts_comm G h12 n]) hy23
    · simp only [CoverSmallGoal, ← smallUnion_rot_right G h13 h23 n]
      exact cover_small_degree_case1_bc G hn hG.rotate_right h3 h1 h2
        (factorDensityCond_graph_rot_right G hdens) hd12
        (by rw [smallUnion_rot_right G h13 h23 n]; exact hS_eq2.symm) hedge.1 hy12
        (by rwa [← smallCrossDegreeVerts_comm G h13.symm n])
        (by rwa [← smallCrossDegreeVerts_comm G h23.symm n])
  · have hS_eq3 : S.card = 3 := by omega
    have ne_of : ∀ A B C : Finset V, A.card ≤ 1 → B.card ≤ 1 → (A ∪ B ∪ C).card = 3 →
        C.Nonempty := fun A B C hA hB hU ↦ by
      by_contra hC; rw [Finset.not_nonempty_iff_eq_empty] at hC
      rw [hC, Finset.union_empty] at hU; have := Finset.card_union_le A B; omega
    obtain ⟨x₀, hx₀⟩ := ne_of _ _ _ h13_le h23_le
      (by rw [show smallCrossDegreeVerts G V₁ V₃ n ∪ smallCrossDegreeVerts G V₂ V₃ n ∪
        smallCrossDegreeVerts G V₁ V₂ n = S by ext; simp only [S, Finset.mem_union]; tauto, hS_eq3])
    obtain ⟨z₀, hz₀⟩ := ne_of _ _ _ h12_le h23_le
      (by rw [show smallCrossDegreeVerts G V₁ V₂ n ∪ smallCrossDegreeVerts G V₂ V₃ n ∪
        smallCrossDegreeVerts G V₁ V₃ n = S by ext; simp only [S, Finset.mem_union]; tauto, hS_eq3])
    obtain ⟨y₀, hy₀⟩ := ne_of _ _ _ h12_le h13_le hS_eq3
    have hmax : (partCrossDegree G V₁ V₂ x₀ ≤ partCrossDegree G V₁ V₃ z₀ ∧
        partCrossDegree G V₂ V₃ y₀ ≤ partCrossDegree G V₁ V₃ z₀) ∨
        (partCrossDegree G V₁ V₂ x₀ ≤ partCrossDegree G V₂ V₃ y₀ ∧
        partCrossDegree G V₁ V₃ z₀ ≤ partCrossDegree G V₂ V₃ y₀) ∨
        (partCrossDegree G V₁ V₃ z₀ ≤ partCrossDegree G V₁ V₂ x₀ ∧
        partCrossDegree G V₂ V₃ y₀ ≤ partCrossDegree G V₁ V₂ x₀) := by omega
    rcases hmax with ⟨h12_13, h23_13⟩ | ⟨h12_23, h13_23⟩ | ⟨h13_12, h23_12⟩
    · exact cover_small_degree_case2_max_xz G hn hG h1 h2 h3 hdens hS_eq3 hx₀ hy₀ hz₀ h12_13 h23_13
    · simp only [CoverSmallGoal, ← smallUnion_swap_xy G h12 n]
      exact cover_small_degree_case2_max_xz G hn hG.symm_xy h2 h1 h3
        (factorDensityCond_graph_swap_xy G hdens)
        (by rw [smallUnion_swap_xy G h12 n]; exact hS_eq3)
        (by rwa [smallCrossDegreeVerts_comm G h12 n]) hz₀ hy₀
        (by rw [partCrossDegree_comm G h12]; exact h12_23) h13_23
    · simp only [CoverSmallGoal, ← smallUnion_swap_yz G h23 n]
      exact cover_small_degree_case2_max_xz G hn hG.symm_yz h1 h3 h2
        (factorDensityCond_graph_swap_yz G hdens)
        (by rw [smallUnion_swap_yz G h23 n]; exact hS_eq3)
        hz₀ (by rwa [smallCrossDegreeVerts_comm G h23 n]) hx₀
        h13_12 (by rw [partCrossDegree_comm G h23]; exact h23_12)

end SmallDegreeCover

end Papers.arxiv_2503_05218
