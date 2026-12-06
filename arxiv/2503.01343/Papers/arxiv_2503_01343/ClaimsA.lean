module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Gao, "Extremal graphs with maximum
   complementary second Zagreb index", arXiv:2503.01343, https://arxiv.org/abs/2503.01343.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01343.Operations

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part A): Claims 1–4 and Corollaries 1–2

Formalization (under standard Lean axioms) of Claims 1–4 and Corollaries 1–2
(`main.tex:248-380`) of Hui Gao, *Extremal graphs with maximum complementary second Zagreb index*
(`arXiv:2503.01343`):

1. **Claim 1 (`claim_1`)**: any nonadjacent pair `u, v ∈ X` has `d_G(u) = d_G(v)` and no third
   vertex `w ∈ X \ {u, v}` shares that degree.
2. **Corollary 1 (`corollary_1`)**: every vertex `u ∈ X` satisfies `d_{G[X]}(u) ≥ |X| - 2`.
3. **Claim 2 (`claim_2`)**: no edge inside `Y` is a digon in `F = degreeOrient G`.
4. **Claim 3 (`claim_3`)**: if `v ∈ Y` satisfies `N⁻_F(v) ⊆ X`, then every edge `uv` with `u ∈ X`
   is oriented `u → v` in `F`.
5. **Claim 4 (`claim_4`, `claim_4_induce_eq_bot`)**: `G[Y]` is empty.
6. **Corollary 2 (`corollary_2`)**: every edge between `X` and `Y` is oriented from `X` to `Y`.
-/

public section

namespace Papers.arxiv_2503_01343

/-! ### 1. Claim 1 and Corollary 1 (`main.tex:248-294`) -/

section Claim1

/-- Equality consequences of Operation A for an extremal graph `G`: any distinct nonadjacent
`u, v ∈ X` satisfy `d_G(u) = d_G(v)`, `d⁺_F(u) = d⁻_F(u)`, and `d⁺_F(v) = d⁻_F(v)`. -/
theorem claim_1_balanced {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hmax : IsMaxComplementarySecondZagreb G)
    {u v : V} (hu : u ∈ xFinset G) (hv : v ∈ xFinset G) (hne : u ≠ v) (hnot : ¬ G.Adj u v) :
    G.degree u = G.degree v ∧
      (degreeOrient G).outArcDegree u = (degreeOrient G).inArcDegree u ∧
      (degreeOrient G).outArcDegree v = (degreeOrient G).inArcDegree v := by
  classical
  have hle : G.complementarySecondZagrebIndex ≤ (addEdge G u v).complementarySecondZagrebIndex :=
    operation_A_le G hu hv hne hnot
  have heq : (addEdge G u v).complementarySecondZagrebIndex = G.complementarySecondZagrebIndex :=
    (hmax.eq_of_le hle).symm
  exact operation_A_eq G hu hv hne hnot heq

/-- **Claim 1** (`main.tex:248-250`): for any distinct nonadjacent vertices `u, v ∈ X` in an
extremal graph `G`, `d_G(u) = d_G(v)`, and every third vertex `w ∈ X \ {u, v}` satisfies
`d_G(w) ≠ d_G(u)`. -/
theorem claim_1 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hmax : IsMaxComplementarySecondZagreb G)
    {u v : V} (hu : u ∈ xFinset G) (hv : v ∈ xFinset G) (hne : u ≠ v) (hnot : ¬ G.Adj u v) :
    G.degree u = G.degree v ∧
      ∀ w ∈ xFinset G, w ≠ u → w ≠ v → G.degree w ≠ G.degree u := by
  classical
  obtain ⟨hdeg_uv, hbal_u, hbal_v⟩ := claim_1_balanced G hmax hu hv hne hnot
  refine ⟨hdeg_uv, fun w hw hwu hwv hdeg_wu ↦ ?_⟩
  let F := degreeOrient G
  by_cases huw : G.Adj u w
  · -- Case 2: `uw ∈ E(G)` and `d_G(u) = d_G(w)`, so `uw` is a digon in `F`.
    have hdig : F.digon.Adj u w := (degreeOrient_digon_adj G u w).mpr ⟨huw, hdeg_wu.symm⟩
    let F₁ := orientDigon F u w hdig
    have hF₁_ug : F₁.underlyingGraph = G := by
      rw [underlyingGraph_orientDigon F hdig, underlyingGraph_degreeOrient]
    have hnot₁ : ¬ F₁.underlyingGraph.Adj u v := by rwa [hF₁_ug]
    let F' := addArc F₁ u v hne hnot₁
    have hF'_ug : F'.underlyingGraph = addEdge G u v := by
      rw [underlyingGraph_addArc, hF₁_ug]
    have hbound := sub_complementarySecondZagrebIndex_ge_sum_of_agree_outside G (addEdge G u v)
      F' hF'_ug {u, v, w} (by
        intro x hx
        have hxu : x ≠ u := fun h ↦ hx (by simp [h])
        have hxv : x ≠ v := fun h ↦ hx (by simp [h])
        have hxw : x ≠ w := fun h ↦ hx (by simp [h])
        refine ⟨?_, ?_, ?_⟩
        · rw [outArcDegree_addArc F₁ hne hnot₁, outArcDegree_orientDigon F hdig]
          simp [F, hxu]
        · rw [inArcDegree_addArc F₁ hne hnot₁, inArcDegree_orientDigon F hdig]
          simp [F, hxv, hxw]
        · rw [degree_addArc F₁ hne hnot₁, degree_orientDigon F hdig]
          simp [F, hxu, hxv])
    have hu_not : u ∉ ({v, w} : Finset V) := by simp [hne, hwu.symm]
    have hv_not : v ∉ ({w} : Finset V) := by simp [hwv.symm]
    rw [Finset.sum_insert hu_not, Finset.sum_insert hv_not, Finset.sum_singleton] at hbound
    have hou : F'.outArcDegree u = F.outArcDegree u + 2 := by
      rw [outArcDegree_addArc F₁ hne hnot₁, outArcDegree_orientDigon F hdig]
      simp
    have hiu : F'.inArcDegree u = F.inArcDegree u := by
      rw [inArcDegree_addArc F₁ hne hnot₁, inArcDegree_orientDigon F hdig]
      simp [hne, hwu.symm]
    have hdu : F'.degree u = G.degree u + 1 := by
      rw [degree_addArc F₁ hne hnot₁, degree_orientDigon F hdig]
      simp [F]
    have hov : F'.outArcDegree v = F.outArcDegree v := by
      rw [outArcDegree_addArc F₁ hne hnot₁, outArcDegree_orientDigon F hdig]
      simp [hne.symm]
    have hiv : F'.inArcDegree v = F.inArcDegree v + 1 := by
      rw [inArcDegree_addArc F₁ hne hnot₁, inArcDegree_orientDigon F hdig]
      simp [hwv.symm]
    have hdv : F'.degree v = G.degree v + 1 := by
      rw [degree_addArc F₁ hne hnot₁, degree_orientDigon F hdig]
      simp [F]
    have how : F'.outArcDegree w = F.outArcDegree w := by
      rw [outArcDegree_addArc F₁ hne hnot₁, outArcDegree_orientDigon F hdig]
      simp [hwu]
    have hiw : F'.inArcDegree w = F.inArcDegree w + 1 := by
      rw [inArcDegree_addArc F₁ hne hnot₁, inArcDegree_orientDigon F hdig]
      simp [hwv]
    have hdw : F'.degree w = G.degree w := by
      rw [degree_addArc F₁ hne hnot₁, degree_orientDigon F hdig]
      simp [F, hwu, hwv]
    rw [hou, hiu, hdu, hov, hiv, hdv, how, hiw, hdw] at hbound
    simp only [degree_degreeOrient] at hbound
    have hdu0 : (0 : ℝ) ≤ (G.degree u : ℝ) := Nat.cast_nonneg _
    have hlt : G.complementarySecondZagrebIndex <
        (addEdge G u v).complementarySecondZagrebIndex := by
      have hb1 : (F.outArcDegree u : ℝ) = (F.inArcDegree u : ℝ) := by exact_mod_cast hbal_u
      have hb2 : (F.outArcDegree v : ℝ) = (F.inArcDegree v : ℝ) := by exact_mod_cast hbal_v
      have hd1 : (G.degree v : ℝ) = (G.degree u : ℝ) := by exact_mod_cast hdeg_uv.symm
      have hd2 : (G.degree w : ℝ) = (G.degree u : ℝ) := by exact_mod_cast hdeg_wu
      push_cast at hbound
      nlinarith
    exact hmax.not_lt (addEdge G u v) hlt
  · -- Case 1: `uw ∉ E(G)`. By Operation A, `d⁺_F(w) = d⁻_F(w)`; add arcs `u → v` and `u → w`.
    obtain ⟨_, _, hbal_w⟩ := claim_1_balanced G hmax hu hw hwu.symm huw
    have hnotF : ¬ F.underlyingGraph.Adj u v := by rwa [underlyingGraph_degreeOrient]
    let F₁ := addArc F u v hne hnotF
    have hF₁_ug : F₁.underlyingGraph = addEdge G u v := by
      rw [underlyingGraph_addArc, underlyingGraph_degreeOrient]
    have hnot₁ : ¬ F₁.underlyingGraph.Adj u w := by
      rw [hF₁_ug, addEdge_adj]
      rintro (h | ⟨⟨_, hvw⟩ | ⟨huv, _⟩, _⟩)
      · exact huw h
      · exact hwv hvw
      · exact hne huv
    let F' := addArc F₁ u w hwu.symm hnot₁
    have hF'_ug : F'.underlyingGraph = addEdge (addEdge G u v) u w := by
      rw [underlyingGraph_addArc, hF₁_ug]
    have hbound := sub_complementarySecondZagrebIndex_ge_sum_of_agree_outside G
      (addEdge (addEdge G u v) u w) F' hF'_ug {u, v, w} (by
        intro x hx
        have hxu : x ≠ u := fun h ↦ hx (by simp [h])
        have hxv : x ≠ v := fun h ↦ hx (by simp [h])
        have hxw : x ≠ w := fun h ↦ hx (by simp [h])
        refine ⟨?_, ?_, ?_⟩
        · rw [outArcDegree_addArc F₁ hwu.symm hnot₁, outArcDegree_addArc F hne hnotF]
          simp [F, hxu]
        · rw [inArcDegree_addArc F₁ hwu.symm hnot₁, inArcDegree_addArc F hne hnotF]
          simp [F, hxv, hxw]
        · rw [degree_addArc F₁ hwu.symm hnot₁, degree_addArc F hne hnotF]
          simp [F, hxu, hxv, hxw])
    have hu_not : u ∉ ({v, w} : Finset V) := by simp [hne, hwu.symm]
    have hv_not : v ∉ ({w} : Finset V) := by simp [hwv.symm]
    rw [Finset.sum_insert hu_not, Finset.sum_insert hv_not, Finset.sum_singleton] at hbound
    have hou : F'.outArcDegree u = F.outArcDegree u + 2 := by
      rw [outArcDegree_addArc F₁ hwu.symm hnot₁, outArcDegree_addArc F hne hnotF]
      simp
    have hiu : F'.inArcDegree u = F.inArcDegree u := by
      rw [inArcDegree_addArc F₁ hwu.symm hnot₁, inArcDegree_addArc F hne hnotF]
      simp [hne, hwu.symm]
    have hdu : F'.degree u = G.degree u + 2 := by
      rw [degree_addArc F₁ hwu.symm hnot₁, degree_addArc F hne hnotF]
      simp [F]
    have hov : F'.outArcDegree v = F.outArcDegree v := by
      rw [outArcDegree_addArc F₁ hwu.symm hnot₁, outArcDegree_addArc F hne hnotF]
      simp [hne.symm]
    have hiv : F'.inArcDegree v = F.inArcDegree v + 1 := by
      rw [inArcDegree_addArc F₁ hwu.symm hnot₁, inArcDegree_addArc F hne hnotF]
      simp [hwv.symm]
    have hdv : F'.degree v = G.degree v + 1 := by
      rw [degree_addArc F₁ hwu.symm hnot₁, degree_addArc F hne hnotF]
      simp [F, hne.symm, hwv.symm]
    have how : F'.outArcDegree w = F.outArcDegree w := by
      rw [outArcDegree_addArc F₁ hwu.symm hnot₁, outArcDegree_addArc F hne hnotF]
      simp [hwu]
    have hiw : F'.inArcDegree w = F.inArcDegree w + 1 := by
      rw [inArcDegree_addArc F₁ hwu.symm hnot₁, inArcDegree_addArc F hne hnotF]
      simp [hwv]
    have hdw : F'.degree w = G.degree w + 1 := by
      rw [degree_addArc F₁ hwu.symm hnot₁, degree_addArc F hne hnotF]
      simp [F, hwu, hwv]
    rw [hou, hiu, hdu, hov, hiv, hdv, how, hiw, hdw] at hbound
    simp only [degree_degreeOrient] at hbound
    have hdu0 : (0 : ℝ) ≤ (G.degree u : ℝ) := Nat.cast_nonneg _
    have hlt : G.complementarySecondZagrebIndex <
        (addEdge (addEdge G u v) u w).complementarySecondZagrebIndex := by
      have hb1 : (F.outArcDegree u : ℝ) = (F.inArcDegree u : ℝ) := by exact_mod_cast hbal_u
      have hb2 : (F.outArcDegree v : ℝ) = (F.inArcDegree v : ℝ) := by exact_mod_cast hbal_v
      have hb3 : (F.outArcDegree w : ℝ) = (F.inArcDegree w : ℝ) := by exact_mod_cast hbal_w
      have hd1 : (G.degree v : ℝ) = (G.degree u : ℝ) := by exact_mod_cast hdeg_uv.symm
      have hd2 : (G.degree w : ℝ) = (G.degree u : ℝ) := by exact_mod_cast hdeg_wu
      push_cast at hbound
      nlinarith
    exact hmax.not_lt (addEdge (addEdge G u v) u w) hlt

/-- The induced degree of `u ∈ X` in `G.induce (xFinset G)` equals the count of neighbors of `u`
in `xFinset G`. -/
theorem degree_induce_xFinset_eq_card_filter {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u : V} (hu : u ∈ xFinset G) :
    (G.induce (xFinset G : Set V)).degree ⟨u, hu⟩ = ((xFinset G).filter (G.Adj u)).card := by
  classical
  rw [← SimpleGraph.card_neighborFinset_eq_degree]
  refine Finset.card_bij (fun w _ ↦ w.1) (fun w hw ↦ ?_) (fun _ _ _ _ h ↦ Subtype.ext h)
    (fun v hv ↦ ?_)
  · rw [SimpleGraph.mem_neighborFinset] at hw
    exact Finset.mem_filter.mpr ⟨w.2, hw⟩
  · rw [Finset.mem_filter] at hv
    exact ⟨⟨v, hv.1⟩, (SimpleGraph.mem_neighborFinset _ _ _).mpr hv.2, rfl⟩

/-- **Corollary 1** (filter-card form, `main.tex:288-290`): for any `u ∈ X`, at least `|X| - 2`
vertices of `X` are adjacent to `u`. -/
theorem corollary_1_card {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hmax : IsMaxComplementarySecondZagreb G)
    {u : V} (hu : u ∈ xFinset G) :
    (xFinset G).card - 2 ≤ ((xFinset G).filter (G.Adj u)).card := by
  classical
  by_contra hlt
  push Not at hlt
  have hsub : ((xFinset G).filter (G.Adj u)) ⊆ (xFinset G).erase u := by
    intro w hw
    rw [Finset.mem_filter] at hw
    exact Finset.mem_erase.mpr ⟨hw.2.ne.symm, hw.1⟩
  have hcard_erase : ((xFinset G).erase u).card = (xFinset G).card - 1 :=
    Finset.card_erase_of_mem hu
  have hlt_erase : ((xFinset G).filter (G.Adj u)).card < ((xFinset G).erase u).card := by omega
  obtain ⟨v, hv_erase, hv_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_erase
  obtain ⟨hvu, hv⟩ := Finset.mem_erase.mp hv_erase
  have hnot_uv : ¬ G.Adj u v := fun h ↦ hv_not (Finset.mem_filter.mpr ⟨hv, h⟩)
  have huniq : ∀ w ∈ xFinset G, w ≠ u → w ≠ v → G.Adj u w := by
    intro w hw hwu hwv
    by_contra hnot_uw
    have hdeg1 := (claim_1 G hmax hu hv hvu.symm hnot_uv).2 w hw hwu hwv
    have hdeg2 := (claim_1 G hmax hu hw hwu.symm hnot_uw).1
    exact hdeg1 hdeg2.symm
  have hsup : ((xFinset G).erase u).erase v ⊆ (xFinset G).filter (G.Adj u) := by
    intro w hw
    rw [Finset.mem_erase, Finset.mem_erase] at hw
    exact Finset.mem_filter.mpr ⟨hw.2.2, huniq w hw.2.2 hw.2.1 hw.1⟩
  have hcard_two : (((xFinset G).erase u).erase v).card = (xFinset G).card - 2 := by
    rw [Finset.card_erase_of_mem hv_erase, hcard_erase]
    omega
  have hle := Finset.card_le_card hsup
  omega

/-- **Corollary 1** (`main.tex:288-290`): for any `u ∈ X`, `d_{G[X]}(u) ≥ |X| - 2`. -/
theorem corollary_1 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hmax : IsMaxComplementarySecondZagreb G)
    {u : V} (hu : u ∈ xFinset G) :
    (xFinset G).card - 2 ≤ (G.induce (xFinset G : Set V)).degree ⟨u, hu⟩ := by
  rw [degree_induce_xFinset_eq_card_filter G hu]
  exact corollary_1_card G hmax hu

end Claim1

/-! ### 2. Claim 2 (`main.tex:296-298`) -/

section Claim2

/-- **Claim 2** (`main.tex:296-298`): no edge `uv` with `u, v ∈ Y` belongs to the digon set `E(F)`
of `F = degreeOrient G`. -/
theorem claim_2 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hmax : IsMaxComplementarySecondZagreb G)
    {u v : V} (hu : u ∈ yFinset G) (hv : v ∈ yFinset G) (_hadj : G.Adj u v) :
    ¬ (degreeOrient G).digon.Adj u v := by
  classical
  intro hd
  let F := degreeOrient G
  have hne : u ≠ v := hd.ne
  let F' := delDigon F u v
  have hF'_ug : F'.underlyingGraph = delEdge G u v := by
    rw [underlyingGraph_delDigon F hd, underlyingGraph_degreeOrient]
  have hbound := sub_complementarySecondZagrebIndex_ge_sum_of_agree_outside G (delEdge G u v)
    F' hF'_ug {u, v} (by
      intro x hx
      have hxu : x ≠ u := fun h ↦ hx (by simp [h])
      have hxv : x ≠ v := fun h ↦ hx (by simp [h])
      refine ⟨?_, ?_, ?_⟩
      · exact outArcDegree_delDigon F u v x
      · exact inArcDegree_delDigon F u v x
      · rw [degree_delDigon F hd]; simp [F, hxu, hxv])
  rw [Finset.sum_pair hne] at hbound
  have hou : F'.outArcDegree u = F.outArcDegree u := outArcDegree_delDigon F u v u
  have hiu : F'.inArcDegree u = F.inArcDegree u := inArcDegree_delDigon F u v u
  have hdu : F'.degree u = F.degree u - 1 := by
    rw [degree_delDigon F hd]; simp
  have hov : F'.outArcDegree v = F.outArcDegree v := outArcDegree_delDigon F u v v
  have hiv : F'.inArcDegree v = F.inArcDegree v := inArcDegree_delDigon F u v v
  have hdv : F'.degree v = F.degree v - 1 := by
    rw [degree_delDigon F hd]; simp
  have h1u : 1 ≤ F.degree u := by
    rw [degree_degreeOrient, ← G.card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr _hadj⟩
  have h1v : 1 ≤ F.degree v := by
    rw [degree_degreeOrient, ← G.card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨u, (G.mem_neighborFinset v u).mpr _hadj.symm⟩
  have hdu_cast : (F'.degree u : ℝ) = (F.degree u : ℝ) - 1 := by
    rw [hdu, Nat.cast_sub h1u, Nat.cast_one]
  have hdv_cast : (F'.degree v : ℝ) = (F.degree v : ℝ) - 1 := by
    rw [hdv, Nat.cast_sub h1v, Nat.cast_one]
  rw [hou, hiu, hdu_cast, hov, hiv, hdv_cast] at hbound
  have hu_lt : (F.outArcDegree u : ℝ) < (F.inArcDegree u : ℝ) := by
    exact_mod_cast (mem_yFinset G u).mp hu
  have hv_lt : (F.outArcDegree v : ℝ) < (F.inArcDegree v : ℝ) := by
    exact_mod_cast (mem_yFinset G v).mp hv
  have h1uR : (1 : ℝ) ≤ (F.degree u : ℝ) := by exact_mod_cast h1u
  have h1vR : (1 : ℝ) ≤ (F.degree v : ℝ) := by exact_mod_cast h1v
  have hlt : G.complementarySecondZagrebIndex < (delEdge G u v).complementarySecondZagrebIndex := by
    nlinarith
  exact hmax.not_lt (delEdge G u v) hlt

end Claim2

/-! ### 3. Claim 3 (`main.tex:313-315`) -/

section Claim3

private lemma inArcDegree_le_of_deg_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hmax : IsMaxComplementarySecondZagreb G)
    {u v : V} (hu : u ∈ xFinset G)
    (hin : ∀ w : V, (degreeOrient G).arc w v → w ∈ xFinset G)
    (hdeg : G.degree u ≤ G.degree v) :
    (degreeOrient G).inArcDegree v ≤ (degreeOrient G).inArcDegree u := by
  rw [MixedGraph.inArcDegree_def, MixedGraph.inArcDegree_def]
  refine Finset.card_le_card fun w hw ↦ ?_
  rw [Finset.mem_filter] at hw ⊢
  refine ⟨Finset.mem_univ w, ?_⟩
  have hwX : w ∈ xFinset G := hin w hw.2
  have hdwv : G.degree v < G.degree w := ((degreeOrient_arc G w v).mp hw.2).2
  have hdwu : G.degree u < G.degree w := lt_of_le_of_lt hdeg hdwv
  have hne : w ≠ u := fun h ↦ by subst h; omega
  have hadj : G.Adj w u := by
    by_contra hnot
    have heq := (claim_1 G hmax hwX hu hne hnot).1
    omega
  exact (degreeOrient_arc G w u).mpr ⟨hadj, hdwu⟩

private lemma claim_3_not_digon {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hmax : IsMaxComplementarySecondZagreb G)
    {v : V} (hv : v ∈ yFinset G)
    (hin : ∀ w : V, (degreeOrient G).arc w v → w ∈ xFinset G)
    {u : V} (hu : u ∈ xFinset G) :
    ¬ (degreeOrient G).digon.Adj u v := by
  classical
  intro hd
  let F := degreeOrient G
  have hdeg_uv : G.degree u = G.degree v := ((degreeOrient_digon_adj G u v).mp hd).2
  have hin_le : F.inArcDegree v ≤ F.inArcDegree u :=
    inArcDegree_le_of_deg_le G hmax hu hin hdeg_uv.le
  have hu_le : F.inArcDegree u ≤ F.outArcDegree u := (mem_xFinset G u).mp hu
  have hv_lt : F.outArcDegree v < F.inArcDegree v := (mem_yFinset G v).mp hv
  have hsum_lt : F.outArcDegree v + F.inArcDegree v < F.outArcDegree u + F.inArcDegree u := by
    omega
  have hdegF_u := F.degree_eq_digonDegree_add_outArcDegree_add_inArcDegree u
  have hdegF_v := F.degree_eq_digonDegree_add_outArcDegree_add_inArcDegree v
  have hdegF_eq : F.degree u = F.degree v := by simp [F, hdeg_uv]
  have hdig_lt : F.digonDegree u < F.digonDegree v := by omega
  let Su : Finset V := (F.digon.neighborFinset u).erase v
  let Sv : Finset V := (F.digon.neighborFinset v).erase u
  have hv_mem : v ∈ F.digon.neighborFinset u := (F.digon.mem_neighborFinset u v).mpr hd
  have hu_mem : u ∈ F.digon.neighborFinset v := (F.digon.mem_neighborFinset v u).mpr hd.symm
  have hSu_card : Su.card = F.digonDegree u - 1 := by
    rw [Finset.card_erase_of_mem hv_mem, SimpleGraph.card_neighborFinset_eq_degree,
      MixedGraph.digonDegree_def]
  have hSv_card : Sv.card = F.digonDegree v - 1 := by
    rw [Finset.card_erase_of_mem hu_mem, SimpleGraph.card_neighborFinset_eq_degree,
      MixedGraph.digonDegree_def]
  have h1_dig_u : 1 ≤ F.digonDegree u := by
    rw [MixedGraph.digonDegree_def, ← SimpleGraph.card_neighborFinset_eq_degree]
    exact Finset.one_le_card.mpr ⟨v, hv_mem⟩
  have hcard_lt : Su.card < Sv.card := by omega
  obtain ⟨x, hxSv, hxnotSu⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_lt
  obtain ⟨hxu, hx_nb_v⟩ := Finset.mem_erase.mp hxSv
  have hdxv : F.digon.Adj x v := ((F.digon.mem_neighborFinset v x).mp hx_nb_v).symm
  have hxv : x ≠ v := hdxv.ne
  have hnot_dux : ¬ F.digon.Adj u x := by
    intro h
    exact hxnotSu (Finset.mem_erase.mpr ⟨hxv, (F.digon.mem_neighborFinset u x).mpr h⟩)
  have hdeg_xv : G.degree x = G.degree v := ((degreeOrient_digon_adj G x v).mp hdxv).2
  have hdeg_ux : G.degree u = G.degree x := hdeg_uv.trans hdeg_xv.symm
  have hnot_ux : ¬ G.Adj u x := by
    intro hadj
    exact hnot_dux ((degreeOrient_digon_adj G u x).mpr ⟨hadj, hdeg_ux⟩)
  have hxX : x ∈ xFinset G := by
    by_contra hxnotX
    have hxY : x ∈ yFinset G := by
      rw [mem_yFinset]
      exact (not_mem_xFinset_iff G x).mp hxnotX
    exact claim_2 G hmax hxY hv ((degreeOrient_digon_adj G x v).mp hdxv).1 hdxv
  obtain ⟨_, hbal_u, hbal_x⟩ := claim_1_balanced G hmax hu hxX hxu.symm hnot_ux
  let F₁ := orientDigon F u v hd
  have hF₁_ug : F₁.underlyingGraph = G := by
    rw [underlyingGraph_orientDigon F hd, underlyingGraph_degreeOrient]
  have hnot₁ : ¬ F₁.underlyingGraph.Adj u x := by rwa [hF₁_ug]
  let F' := addArc F₁ u x hxu.symm hnot₁
  have hF'_ug : F'.underlyingGraph = addEdge G u x := by
    rw [underlyingGraph_addArc, hF₁_ug]
  have huv : u ≠ v := hd.ne
  have hbound := sub_complementarySecondZagrebIndex_ge_sum_of_agree_outside G (addEdge G u x)
    F' hF'_ug {u, x, v} (by
      intro y hy
      have hyu : y ≠ u := fun h ↦ hy (by simp [h])
      have hyx : y ≠ x := fun h ↦ hy (by simp [h])
      have hyv : y ≠ v := fun h ↦ hy (by simp [h])
      refine ⟨?_, ?_, ?_⟩
      · rw [outArcDegree_addArc F₁ hxu.symm hnot₁, outArcDegree_orientDigon F hd]
        simp [F, hyu]
      · rw [inArcDegree_addArc F₁ hxu.symm hnot₁, inArcDegree_orientDigon F hd]
        simp [F, hyx, hyv]
      · rw [degree_addArc F₁ hxu.symm hnot₁, degree_orientDigon F hd]
        simp [F, hyu, hyx])
  have hu_not : u ∉ ({x, v} : Finset V) := by simp [hxu.symm, huv]
  have hx_not : x ∉ ({v} : Finset V) := by simp [hxv]
  rw [Finset.sum_insert hu_not, Finset.sum_insert hx_not, Finset.sum_singleton] at hbound
  have hou : F'.outArcDegree u = F.outArcDegree u + 2 := by
    rw [outArcDegree_addArc F₁ hxu.symm hnot₁, outArcDegree_orientDigon F hd]
    simp
  have hiu : F'.inArcDegree u = F.inArcDegree u := by
    rw [inArcDegree_addArc F₁ hxu.symm hnot₁, inArcDegree_orientDigon F hd]
    simp [hxu.symm, huv]
  have hdu : F'.degree u = G.degree u + 1 := by
    rw [degree_addArc F₁ hxu.symm hnot₁, degree_orientDigon F hd]
    simp [F]
  have hox : F'.outArcDegree x = F.outArcDegree x := by
    rw [outArcDegree_addArc F₁ hxu.symm hnot₁, outArcDegree_orientDigon F hd]
    simp [hxu]
  have hix : F'.inArcDegree x = F.inArcDegree x + 1 := by
    rw [inArcDegree_addArc F₁ hxu.symm hnot₁, inArcDegree_orientDigon F hd]
    simp [hxv]
  have hdx : F'.degree x = G.degree x + 1 := by
    rw [degree_addArc F₁ hxu.symm hnot₁, degree_orientDigon F hd]
    simp [F]
  have hov : F'.outArcDegree v = F.outArcDegree v := by
    rw [outArcDegree_addArc F₁ hxu.symm hnot₁, outArcDegree_orientDigon F hd]
    simp [huv.symm]
  have hiv : F'.inArcDegree v = F.inArcDegree v + 1 := by
    rw [inArcDegree_addArc F₁ hxu.symm hnot₁, inArcDegree_orientDigon F hd]
    simp [hxv.symm]
  have hdv : F'.degree v = G.degree v := by
    rw [degree_addArc F₁ hxu.symm hnot₁, degree_orientDigon F hd]
    simp [F, huv.symm, hxv.symm]
  rw [hou, hiu, hdu, hox, hix, hdx, hov, hiv, hdv] at hbound
  simp only [degree_degreeOrient] at hbound
  have hdu0 : (0 : ℝ) ≤ (G.degree u : ℝ) := Nat.cast_nonneg _
  have hlt : G.complementarySecondZagrebIndex < (addEdge G u x).complementarySecondZagrebIndex := by
    have hb1 : (F.outArcDegree u : ℝ) = (F.inArcDegree u : ℝ) := by exact_mod_cast hbal_u
    have hb2 : (F.outArcDegree x : ℝ) = (F.inArcDegree x : ℝ) := by exact_mod_cast hbal_x
    have hd1 : (G.degree x : ℝ) = (G.degree u : ℝ) := by exact_mod_cast hdeg_ux.symm
    have hd2 : (G.degree v : ℝ) = (G.degree u : ℝ) := by exact_mod_cast hdeg_uv.symm
    push_cast at hbound
    nlinarith
  exact hmax.not_lt (addEdge G u x) hlt

/-- **Claim 3** (`main.tex:313-315`): if `v ∈ Y` satisfies `N⁻_F(v) ⊆ X`, then every edge `uv`
with `u ∈ X` is oriented from `u` to `v` in `F = degreeOrient G`. -/
theorem claim_3 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hmax : IsMaxComplementarySecondZagreb G)
    {v : V} (hv : v ∈ yFinset G)
    (hin : ∀ w : V, (degreeOrient G).arc w v → w ∈ xFinset G)
    {u : V} (hu : u ∈ xFinset G) (hadj : G.Adj u v) :
    (degreeOrient G).arc u v := by
  let F := degreeOrient G
  rcases lt_trichotomy (G.degree u) (G.degree v) with hlt | heq | hgt
  · -- Case 2: `v → u` is an arc in `F`.
    have hin_le : F.inArcDegree v ≤ F.inArcDegree u :=
      inArcDegree_le_of_deg_le G hmax hu hin hlt.le
    have hu_le : F.inArcDegree u ≤ F.outArcDegree u := (mem_xFinset G u).mp hu
    have hv_lt : F.outArcDegree v < F.inArcDegree v := (mem_yFinset G v).mp hv
    have hsum_lt : F.outArcDegree v + F.inArcDegree v < F.outArcDegree u + F.inArcDegree u := by
      omega
    have hdig0 : F.digonDegree v = 0 := by
      rw [MixedGraph.digonDegree_def, ← SimpleGraph.card_neighborFinset_eq_degree,
        Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro w hw
      have hdw : F.digon.Adj w v := ((F.digon.mem_neighborFinset v w).mp hw).symm
      by_cases hwX : w ∈ xFinset G
      · exact claim_3_not_digon G hmax hv hin hwX hdw
      · have hwY : w ∈ yFinset G := by
          rw [mem_yFinset]
          exact (not_mem_xFinset_iff G w).mp hwX
        exact claim_2 G hmax hwY hv ((degreeOrient_digon_adj G w v).mp hdw).1 hdw
    have hdegF_u : G.degree u = F.digonDegree u + F.outArcDegree u + F.inArcDegree u := by
      rw [← degree_degreeOrient G u]
      exact F.degree_eq_digonDegree_add_outArcDegree_add_inArcDegree u
    have hdegF_v : G.degree v = F.digonDegree v + F.outArcDegree v + F.inArcDegree v := by
      rw [← degree_degreeOrient G v]
      exact F.degree_eq_digonDegree_add_outArcDegree_add_inArcDegree v
    omega
  · -- Case 1: `uv` is a digon in `F`.
    exact False.elim (claim_3_not_digon G hmax hv hin hu
      ((degreeOrient_digon_adj G u v).mpr ⟨hadj, heq⟩))
  · exact (degreeOrient_arc G u v).mpr ⟨hadj, hgt⟩

end Claim3

/-! ### 4. Claim 4 and Corollary 2 (`main.tex:348-379`) -/

section Claim4

/-- **Claim 4** (`main.tex:348-350`): no two vertices of `Y` are adjacent in `G`. -/
theorem claim_4 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hmax : IsMaxComplementarySecondZagreb G) :
    ∀ u ∈ yFinset G, ∀ v ∈ yFinset G, ¬ G.Adj u v := by
  classical
  by_contra hnot
  push Not at hnot
  obtain ⟨u₀, hu₀Y, v₀, hv₀Y, hadj₀⟩ := hnot
  let F := degreeOrient G
  have hnot_dig₀ : ¬ F.digon.Adj u₀ v₀ := claim_2 G hmax hu₀Y hv₀Y hadj₀
  have hdeg_ne₀ : G.degree u₀ ≠ G.degree v₀ := fun h ↦
    hnot_dig₀ ((degreeOrient_digon_adj G u₀ v₀).mpr ⟨hadj₀, h⟩)
  let S : Finset V := (yFinset G).filter fun u ↦ ∃ v ∈ yFinset G, F.arc u v
  have hS_ne : S.Nonempty := by
    rcases lt_or_gt_of_ne hdeg_ne₀ with hlt | hgt
    · exact ⟨v₀, Finset.mem_filter.mpr ⟨hv₀Y, u₀, hu₀Y,
        (degreeOrient_arc G v₀ u₀).mpr ⟨hadj₀.symm, hlt⟩⟩⟩
    · exact ⟨u₀, Finset.mem_filter.mpr ⟨hu₀Y, v₀, hv₀Y,
        (degreeOrient_arc G u₀ v₀).mpr ⟨hadj₀, hgt⟩⟩⟩
  obtain ⟨u, huS, humax⟩ := Finset.exists_max_image S (fun x ↦ G.degree x) hS_ne
  obtain ⟨huY, ⟨v₁, hv₁Y, huv₁⟩⟩ := Finset.mem_filter.mp huS
  have hin_u : ∀ w : V, F.arc w u → w ∈ xFinset G := by
    intro w hwu
    by_contra hw_notX
    have hwY : w ∈ yFinset G := by
      rw [mem_yFinset]; exact (not_mem_xFinset_iff G w).mp hw_notX
    have hwS : w ∈ S := Finset.mem_filter.mpr ⟨hwY, u, huY, hwu⟩
    have hle : G.degree w ≤ G.degree u := humax w hwS
    have hlt : G.degree u < G.degree w := ((degreeOrient_arc G w u).mp hwu).2
    omega
  have hout_Y : ∀ v : V, F.arc u v → v ∈ yFinset G := by
    intro v huv
    by_contra hv_notY
    have hvX : v ∈ xFinset G := by
      rw [mem_xFinset]; exact (not_mem_yFinset_iff G v).mp hv_notY
    have hvu : F.arc v u := claim_3 G hmax huY hin_u hvX ((degreeOrient_arc G u v).mp huv).1.symm
    exact F.arc_asymm huv hvu
  have hdig0 : F.digonDegree u = 0 := by
    rw [MixedGraph.digonDegree_def, ← SimpleGraph.card_neighborFinset_eq_degree,
      Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro w hw
    have hdw : F.digon.Adj w u := ((F.digon.mem_neighborFinset u w).mp hw).symm
    by_cases hwX : w ∈ xFinset G
    · exact claim_3_not_digon G hmax huY hin_u hwX hdw
    · have hwY : w ∈ yFinset G := by
        rw [mem_yFinset]; exact (not_mem_xFinset_iff G w).mp hwX
      exact claim_2 G hmax hwY huY ((degreeOrient_digon_adj G w u).mp hdw).1 hdw
  have hdeg_u_sum : F.degree u = F.outArcDegree u + F.inArcDegree u := by
    have h := F.degree_eq_digonDegree_add_outArcDegree_add_inArcDegree u
    omega
  let T : Finset V := Finset.univ.filter (F.arc u)
  have hT_card : T.card = F.outArcDegree u := by
    rw [MixedGraph.outArcDegree_def]
  have hT_arc : ∀ v ∈ T, F.arc u v := fun v hv ↦ (Finset.mem_filter.mp hv).2
  have hu_notT : u ∉ T := fun huT ↦ F.arc_irrefl u (hT_arc u huT)
  have hT_pos : 1 ≤ F.outArcDegree u := by
    rw [← hT_card]
    exact Finset.one_le_card.mpr ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv₁⟩⟩
  have hT_in_gt : ∀ v ∈ T, F.inArcDegree u < F.inArcDegree v := by
    intro v hvT
    have huv : F.arc u v := hT_arc v hvT
    have hsub : insert u (Finset.univ.filter fun x ↦ F.arc x u) ⊆
        Finset.univ.filter fun x ↦ F.arc x v := by
      intro x hx
      rw [Finset.mem_insert, Finset.mem_filter] at hx
      rw [Finset.mem_filter]
      refine ⟨Finset.mem_univ x, ?_⟩
      rcases hx with rfl | ⟨_, hxu⟩
      · exact huv
      · have hxv_adj : G.Adj x v := by
          by_contra hnot_xv
          exact hmax.not_lt _ (operation_B G huY hxu huv hnot_xv)
        have hdxu : G.degree u < G.degree x := ((degreeOrient_arc G x u).mp hxu).2
        have hduv : G.degree v < G.degree u := ((degreeOrient_arc G u v).mp huv).2
        exact (degreeOrient_arc G x v).mpr ⟨hxv_adj, lt_trans hduv hdxu⟩
    have hu_not_in : u ∉ Finset.univ.filter fun x ↦ F.arc x u := by
      simp
    have hle := Finset.card_le_card hsub
    rw [Finset.card_insert_of_notMem hu_not_in, ← MixedGraph.inArcDegree_def,
      ← MixedGraph.inArcDegree_def] at hle
    omega
  let F' := delOutArcs F u T
  have hF'_ug : F'.underlyingGraph = delEdgesFrom G u T := by
    rw [underlyingGraph_delOutArcs F hT_arc, underlyingGraph_degreeOrient]
  have hbound := sub_complementarySecondZagrebIndex_ge_sum_of_agree_outside G
    (delEdgesFrom G u T) F' hF'_ug (insert u T) (by
      intro x hx
      have hxu : x ≠ u := fun h ↦ hx (by simp [h])
      have hxT : x ∉ T := fun h ↦ hx (by simp [h])
      refine ⟨?_, ?_, ?_⟩
      · exact outArcDegree_delOutArcs_ne F hxu T
      · rw [inArcDegree_delOutArcs F hT_arc]; simp [F, hxT]
      · rw [degree_delOutArcs F hT_arc]; simp [F, hxu, hxT])
  rw [Finset.sum_insert hu_notT] at hbound
  have hou : F'.outArcDegree u = 0 := by
    rw [outArcDegree_delOutArcs_self F hT_arc, hT_card, Nat.sub_self]
  have hiu : F'.inArcDegree u = F.inArcDegree u := by
    rw [inArcDegree_delOutArcs F hT_arc]; simp [hu_notT]
  have hdu : F'.degree u = F.inArcDegree u := by
    rw [degree_delOutArcs F hT_arc]
    simp only [↓reduceIte, hT_card]
    omega
  have hterm_u :
      ((F'.outArcDegree u : ℝ) - (F'.inArcDegree u : ℝ)) * (F'.degree u : ℝ) ^ 2 -
        ((F.outArcDegree u : ℝ) - (F.inArcDegree u : ℝ)) * (F.degree u : ℝ) ^ 2 =
      -((F.outArcDegree u : ℝ) ^ 3) +
        ((F.inArcDegree u : ℝ) - (F.outArcDegree u : ℝ)) *
          (F.outArcDegree u : ℝ) * (F.inArcDegree u : ℝ) := by
    rw [hou, hiu, hdu, hdeg_u_sum]
    push_cast
    ring
  have hterm_T : ∀ v ∈ T,
      ((F.inArcDegree u : ℝ) ^ 2) <
        ((F'.outArcDegree v : ℝ) - (F'.inArcDegree v : ℝ)) * (F'.degree v : ℝ) ^ 2 -
          ((F.outArcDegree v : ℝ) - (F.inArcDegree v : ℝ)) * (F.degree v : ℝ) ^ 2 := by
    intro v hvT
    have huv : F.arc u v := hT_arc v hvT
    have hvu : v ≠ u := (F.ne_of_arc huv).symm
    have hvY : v ∈ yFinset G := hout_Y v huv
    have hv_lt : (F.outArcDegree v : ℝ) < (F.inArcDegree v : ℝ) := by
      exact_mod_cast (mem_yFinset G v).mp hvY
    have hin_v_gt : F.inArcDegree u < F.inArcDegree v := hT_in_gt v hvT
    have h1_in_v : 1 ≤ F.inArcDegree v := by omega
    have hdeg_v_ge : F.inArcDegree v ≤ F.degree v := by
      have h := F.degree_eq_digonDegree_add_outArcDegree_add_inArcDegree v
      omega
    have h1_deg_v : 1 ≤ F.degree v := by omega
    have hov : F'.outArcDegree v = F.outArcDegree v := outArcDegree_delOutArcs_ne F hvu T
    have hiv : F'.inArcDegree v = F.inArcDegree v - 1 := by
      rw [inArcDegree_delOutArcs F hT_arc]; simp [hvT]
    have hdv : F'.degree v = F.degree v - 1 := by
      rw [degree_delOutArcs F hT_arc]; simp [hvu, hvT]
    have hiv_cast : (F'.inArcDegree v : ℝ) = (F.inArcDegree v : ℝ) - 1 := by
      rw [hiv, Nat.cast_sub h1_in_v, Nat.cast_one]
    have hdv_cast : (F'.degree v : ℝ) = (F.degree v : ℝ) - 1 := by
      rw [hdv, Nat.cast_sub h1_deg_v, Nat.cast_one]
    have halg :
        ((F'.outArcDegree v : ℝ) - (F'.inArcDegree v : ℝ)) * (F'.degree v : ℝ) ^ 2 -
          ((F.outArcDegree v : ℝ) - (F.inArcDegree v : ℝ)) * (F.degree v : ℝ) ^ 2 =
        ((F.degree v : ℝ) - 1) ^ 2 +
          ((F.inArcDegree v : ℝ) - (F.outArcDegree v : ℝ)) * (2 * (F.degree v : ℝ) - 1) := by
      rw [hov, hiv_cast, hdv_cast]
      ring
    rw [halg]
    have hdv_ge_inu : (F.inArcDegree u : ℝ) ≤ (F.degree v : ℝ) - 1 := by
      have hN : F.inArcDegree u + 1 ≤ F.degree v := by omega
      have hR : (F.inArcDegree u : ℝ) + 1 ≤ (F.degree v : ℝ) := by exact_mod_cast hN
      linarith
    have hinu0 : (0 : ℝ) ≤ (F.inArcDegree u : ℝ) := Nat.cast_nonneg _
    have h1_dvR : (1 : ℝ) ≤ (F.degree v : ℝ) := by exact_mod_cast h1_deg_v
    nlinarith
  have hT_nonempty : T.Nonempty := ⟨v₁, Finset.mem_filter.mpr ⟨Finset.mem_univ _, huv₁⟩⟩
  have hsum_T_lt :
      ∑ _v ∈ T, ((F.inArcDegree u : ℝ) ^ 2) <
        ∑ v ∈ T,
          (((F'.outArcDegree v : ℝ) - (F'.inArcDegree v : ℝ)) * (F'.degree v : ℝ) ^ 2 -
            ((F.outArcDegree v : ℝ) - (F.inArcDegree v : ℝ)) * (F.degree v : ℝ) ^ 2) :=
    Finset.sum_lt_sum_of_nonempty hT_nonempty hterm_T
  rw [Finset.sum_const, nsmul_eq_mul, hT_card] at hsum_T_lt
  have hu_lt : (F.outArcDegree u : ℝ) < (F.inArcDegree u : ℝ) := by
    exact_mod_cast (mem_yFinset G u).mp huY
  have hT_posR : (1 : ℝ) ≤ (F.outArcDegree u : ℝ) := by exact_mod_cast hT_pos
  have hmid_nonneg :
      (0 : ℝ) ≤ ((F.inArcDegree u : ℝ) - (F.outArcDegree u : ℝ)) *
        (F.outArcDegree u : ℝ) * (F.inArcDegree u : ℝ) :=
    mul_nonneg (mul_nonneg (by linarith) (by linarith)) (Nat.cast_nonneg _)
  have hcub_pos :
      (0 : ℝ) < (F.outArcDegree u : ℝ) * ((F.inArcDegree u : ℝ) ^ 2 - (F.outArcDegree u : ℝ) ^ 2) :=
    mul_pos (by linarith) (by nlinarith)
  have hbound' :
      (((F'.outArcDegree u : ℝ) - (F'.inArcDegree u : ℝ)) * (F'.degree u : ℝ) ^ 2 -
        ((F.outArcDegree u : ℝ) - (F.inArcDegree u : ℝ)) * (F.degree u : ℝ) ^ 2) +
      ∑ v ∈ T,
        (((F'.outArcDegree v : ℝ) - (F'.inArcDegree v : ℝ)) * (F'.degree v : ℝ) ^ 2 -
          ((F.outArcDegree v : ℝ) - (F.inArcDegree v : ℝ)) * (F.degree v : ℝ) ^ 2) ≤
      (delEdgesFrom G u T).complementarySecondZagrebIndex - G.complementarySecondZagrebIndex :=
    hbound
  have hlt : G.complementarySecondZagrebIndex <
      (delEdgesFrom G u T).complementarySecondZagrebIndex := by
    have hcub :
        -((F.outArcDegree u : ℝ) ^ 3) + (F.outArcDegree u : ℝ) * (F.inArcDegree u : ℝ) ^ 2 =
        (F.outArcDegree u : ℝ) * ((F.inArcDegree u : ℝ) ^ 2 - (F.outArcDegree u : ℝ) ^ 2) := by
      ring
    linarith
  exact hmax.not_lt (delEdgesFrom G u T) hlt

/-- **Claim 4** (induced-subgraph form, `main.tex:348-350`): the induced subgraph `G[Y]` is
edgeless (`⊥`). -/
theorem claim_4_induce_eq_bot {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hmax : IsMaxComplementarySecondZagreb G) :
    G.induce (yFinset G : Set V) = ⊥ := by
  ext ⟨u, hu⟩ ⟨v, hv⟩
  simp only [SimpleGraph.induce_adj, SimpleGraph.bot_adj, iff_false]
  exact claim_4 G hmax u hu v hv

/-- **Corollary 2** (`main.tex:374-376`): for any `u ∈ X` and `v ∈ Y`, if `G.Adj u v`, then
`(degreeOrient G).arc u v`. -/
theorem corollary_2 {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hmax : IsMaxComplementarySecondZagreb G)
    {u v : V} (hu : u ∈ xFinset G) (hv : v ∈ yFinset G) (hadj : G.Adj u v) :
    (degreeOrient G).arc u v := by
  have hin : ∀ w : V, (degreeOrient G).arc w v → w ∈ xFinset G := by
    intro w hw
    by_contra hw_notX
    have hwY : w ∈ yFinset G := by
      rw [mem_yFinset]; exact (not_mem_xFinset_iff G w).mp hw_notX
    exact claim_4 G hmax w hwY v hv ((degreeOrient_arc G w v).mp hw).1
  exact claim_3 G hmax hv hin hu hadj

end Claim4

end Papers.arxiv_2503_01343
