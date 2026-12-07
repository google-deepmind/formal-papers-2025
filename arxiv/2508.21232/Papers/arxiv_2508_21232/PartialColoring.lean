module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Wayne Goddard, Sonwabile Mafunda, "A Note
   on Distance-Fall Colorings", arXiv:2508.21232v1, https://arxiv.org/abs/2508.21232v1. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Data.Real.Basic
public import Papers.arxiv_2508_21232.Basic

import Mathlib.Tactic.FinCases

/-!
# Distance-3 Fall Partial 3-Colorings of Connected Graphs

Formalization of the partial 3-coloring theorem (Theorem 2.3) and its
independent distance-3 domination corollaries from Section 2 of Goddard and Mafunda, *A Note on
Distance-Fall Colorings* (`arXiv:2508.21232v1`):

1. **Main theorem (Theorem 2.3)**: every finite connected graph of order at least
   `3` admits a distance-`3` fall partial `3`-coloring
   (`Papers.arxiv_2508_21232.exists_isDistFallPartialColoring_three_of_connected`).
2. **Independent distance-3 domination corollaries**: the independent distance-`3` domination
   number of any finite connected graph of order `n ≥ 3` is at most `n / 3`
   (`Papers.arxiv_2508_21232.three_mul_indepDistDomNum_three_le_card_of_connected`,
   `Papers.arxiv_2508_21232.exists_isIndepDistDominatingSet_three_three_mul_card_le`,
   `Papers.arxiv_2508_21232.indepDistDomNum_three_le_card_div_three_of_connected`).
3. **Non-3-colorable and sharpness witnesses**:
   - The complete graph `K_4` is connected and not `3`-colorable yet admits a distance-`3` fall
     partial `3`-coloring (`Papers.arxiv_2508_21232.not_colorable_three_top_fin_four`,
     `Papers.arxiv_2508_21232.isDistFallPartialColoring_three_top_fin_four`).
   - Sharpness of `3 ≤ Fintype.card V`: `K_2` is connected of order `2` and admits no
     distance-`3` fall partial `3`-coloring
     (`Papers.arxiv_2508_21232.not_exists_isDistFallPartialColoring_top_fin_two`).
   - Sharpness of connectedness: `K_1 ⊔ K_2` has order `3` and admits no distance-`3` fall
     partial `3`-coloring
     (`Papers.arxiv_2508_21232.not_exists_isDistFallPartialColoring_bot_sum_top`).

## Main declarations

All declarations live in `namespace Papers.arxiv_2508_21232`:

- `Papers.arxiv_2508_21232.exists_isDistFallPartialColoring_three_of_connected`
- `Papers.arxiv_2508_21232.three_mul_indepDistDomNum_three_le_card_of_connected`,
  `Papers.arxiv_2508_21232.exists_isIndepDistDominatingSet_three_three_mul_card_le`,
  `Papers.arxiv_2508_21232.indepDistDomNum_three_le_card_div_three_of_connected`
- `Papers.arxiv_2508_21232.not_colorable_three_top_fin_four`,
  `Papers.arxiv_2508_21232.isDistFallPartialColoring_three_top_fin_four`
- `Papers.arxiv_2508_21232.not_exists_isDistFallPartialColoring_top_fin_two`,
  `Papers.arxiv_2508_21232.not_exists_isDistFallPartialColoring_bot_sum_top`

## Source correspondence

Corresponds to Theorem 2.3 and its independent distance-`3` domination
corollary in Section 2 of
`A_Note_on_Distance-Fall_Colorings.tex` (`arXiv:2508.21232v1`).
-/

public section

namespace Papers.arxiv_2508_21232

open SimpleGraph

/-! ### 1. Proof of Theorem 2.3 -/

section ThreeGoodGeneral

variable {V : Type*}

private lemma third_color_spec_partial (x y : Fin 3) (hxy : x ≠ y) :
    let b : Fin 3 := -(x + y)
    b ≠ x ∧ b ≠ y ∧ ∀ z : Fin 3, z ≠ x → z ≠ y → z = b := by
  fin_cases x <;> fin_cases y <;> revert hxy <;> decide

private lemma fin_three_exhaust_partial {x a b k : Fin 3} (hab : a ≠ b) (hax : a ≠ x)
    (hbx : b ≠ x) (hkx : k ≠ x) (hka : k ≠ a) (hkb : k ≠ b) : False := by
  fin_cases x <;> fin_cases a <;> fin_cases b <;> fin_cases k <;>
    revert hab hax hbx hkx hka hkb <;> decide

private noncomputable def coloredCount [Fintype V] (c : V → Option (Fin 3)) : ℕ := by
  classical
  exact (Finset.univ.filter fun v : V ↦ (c v).isSome).card

private lemma coloredCount_update_of_none [Fintype V] [DecidableEq V] {c : V → Option (Fin 3)}
    {u : V} (hu : c u = none) (a : Fin 3) :
    coloredCount (Function.update c u (some a)) = coloredCount c + 1 := by
  classical
  simp only [coloredCount]
  have hmem : u ∉ Finset.univ.filter fun v : V ↦ (c v).isSome := by simp [hu]
  have heq : (Finset.univ.filter fun v : V ↦ (Function.update c u (some a) v).isSome) =
      insert u (Finset.univ.filter fun v : V ↦ (c v).isSome) := by
    ext v
    by_cases hv : v = u
    · subst hv
      simp
    · simp [hv]
  rw [heq, Finset.card_insert_of_notMem hmem]

private lemma coloredCount_update_of_isSome [Fintype V] [DecidableEq V] {c : V → Option (Fin 3)}
    {u : V} {old : Fin 3} (hu : c u = some old) (a : Fin 3) :
    coloredCount (Function.update c u (some a)) = coloredCount c := by
  classical
  simp only [coloredCount]
  congr 1
  ext v
  by_cases hv : v = u
  · subst hv
    simp [hu]
  · simp [hv]

private noncomputable def badTwoPartialCount [Fintype V] (G : SimpleGraph V)
    (c : V → Option (Fin 3)) : ℕ := by
  classical
  exact (Finset.univ.filter fun v : V ↦ ¬ IsDistGoodPartial G 2 c v).card

private lemma badTwoPartialCount_lt_of_better [Fintype V] {G : SimpleGraph V}
    {c c' : V → Option (Fin 3)} {v : V} (hv_bad : ¬ IsDistGoodPartial G 2 c v)
    (hv_good : IsDistGoodPartial G 2 c' v)
    (hmono : ∀ x : V, IsDistGoodPartial G 2 c x → IsDistGoodPartial G 2 c' x) :
    badTwoPartialCount G c' < badTwoPartialCount G c := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact fun hgood ↦ hx (hmono x hgood)
  · have hv_mem : v ∈ Finset.univ.filter fun u : V ↦ ¬ IsDistGoodPartial G 2 c u := by
      simp [hv_bad]
    rw [← heq] at hv_mem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
    exact hv_mem hv_good

private lemma isDistGoodPartial_two_three_of_witnesses {G : SimpleGraph V} (c : V → Option (Fin 3))
    {x : V} {cx a b : Fin 3} (hcx : c x = some cx) (hab : a ≠ b) (hca : a ≠ cx) (hcb : b ≠ cx)
    (u₁ : V) (hu₁ : c u₁ = some a) (hd₁ : G.edist x u₁ ≤ 2)
    (u₂ : V) (hu₂ : c u₂ = some b) (hd₂ : G.edist x u₂ ≤ 2) : IsDistGoodPartial G 2 c x := by
  rw [isDistGoodPartial_iff]
  intro k
  by_cases hkx : k = cx
  · exact ⟨x, hkx ▸ hcx, by simp⟩
  · by_cases hka : k = a
    · exact ⟨u₁, hka ▸ hu₁, hd₁⟩
    · by_cases hkb : k = b
      · exact ⟨u₂, hkb ▸ hu₂, hd₂⟩
      · exact (fin_three_exhaust_partial hab hca hcb hkx hka hkb).elim

private lemma isDistGoodPartial_one_of_none [Fintype V] {G : SimpleGraph V}
    {c : V → Option (Fin 3)} (hc_part : IsPartialColoring G c)
    (hc_max : ∀ c' : V → Option (Fin 3), IsPartialColoring G c' → coloredCount c' ≤ coloredCount c)
    {u : V} (hu : c u = none) : IsDistGoodPartial G 1 c u := by
  classical
  rw [isDistGoodPartial_iff]
  intro k
  by_contra hno
  push Not at hno
  have hadj_ne : ∀ w : V, G.Adj u w → c w ≠ some k := fun w huw hcw ↦
    not_lt_of_ge ((edist_eq_one_iff_adj.mpr huw).le) (hno w hcw)
  let c' : V → Option (Fin 3) := Function.update c u (some k)
  have hc'_part : IsPartialColoring G c' :=
    isPartialColoring_update_of_forall_adj_ne hc_part hadj_ne
  have hle := hc_max c' hc'_part
  rw [coloredCount_update_of_none hu k] at hle
  omega

private lemma exists_second_neighbor_of_degree_one_partial [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) {v w₁ : V}
    (hw₁_uniq : ∀ x : V, G.Adj w₁ x → x = v) :
    ∃ w₂ : V, G.Adj v w₂ ∧ w₂ ≠ w₁ := by
  classical
  have hlt2 : ({v, w₁} : Finset V).card < Fintype.card V :=
    (Finset.card_le_two).trans_lt (by omega)
  obtain ⟨z, _, hz⟩ := Finset.exists_mem_notMem_of_card_lt_card
    (s := ({v, w₁} : Finset V)) (t := Finset.univ) (by simpa using hlt2)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz
  obtain ⟨p, hp_path, _⟩ := hconn.exists_path_of_dist v z
  have hnp : ¬ p.Nil := Walk.not_nil_of_ne (Ne.symm hz.1)
  by_cases hsnd : p.snd = w₁
  · exfalso
    have hlen_pos : 0 < p.length := Walk.not_nil_iff_lt_length.mp hnp
    have hlen_ge2 : 2 ≤ p.length := by
      by_contra hlt
      have hlen1 : p.length = 1 := by omega
      have hz1 : z = p.snd := by
        have := p.getVert_length
        rw [hlen1] at this
        exact this.symm
      exact hz.2 (hz1.trans hsnd)
    have hadj2 : G.Adj w₁ (p.getVert 2) := by
      have := p.adj_getVert_succ (by omega : 1 < p.length)
      simpa [hsnd] using this
    have h2eq0 : p.getVert 2 = p.getVert 0 :=
      (hw₁_uniq _ hadj2).trans (Walk.getVert_zero p).symm
    have hinj := hp_path.getVert_injOn (by omega : 2 ≤ p.length) (by omega : 0 ≤ p.length) h2eq0
    omega
  · exact ⟨p.snd, p.adj_snd hnp, hsnd⟩

private lemma exists_better_partial_of_leaf_neighbor [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) {c : V → Option (Fin 3)}
    (hc_part : IsPartialColoring G c) {v : V} (hv_raw : ¬ IsDistGoodPartial G 2 c v)
    {cv a b : Fin 3} (hcv : c v = some cv) (hcva : cv ≠ a) (hbc : b ≠ cv) (hba : b ≠ a)
    (hN_color : ∀ w : V, G.Adj v w → c w = some b)
    {w₁ : V} (hvw₁ : G.Adj v w₁) (hw₁_uniq : ∀ x : V, G.Adj w₁ x → x = v) :
    ∃ c' : V → Option (Fin 3), IsPartialColoring G c' ∧ coloredCount c' = coloredCount c ∧
      badTwoPartialCount G c' < badTwoPartialCount G c := by
  classical
  obtain ⟨w₂, hvw₂, hw₂_ne⟩ := exists_second_neighbor_of_degree_one_partial hconn hcard hw₁_uniq
  let c' : V → Option (Fin 3) := Function.update c w₁ (some a)
  have hc'_part : IsPartialColoring G c' := by
    refine isPartialColoring_update_of_forall_adj_ne hc_part fun u hwu ↦ ?_
    rw [hw₁_uniq u hwu, hcv]
    exact fun heq ↦ hcva (Option.some.inj heq)
  have hc'_count : coloredCount c' = coloredCount c :=
    coloredCount_update_of_isSome (hN_color w₁ hvw₁) a
  have hv_good : IsDistGoodPartial G 2 c' v := by
    refine isDistGoodPartial_two_three_of_witnesses c' ?_ hba.symm hcva.symm hbc w₁ ?_ ?_ w₂ ?_ ?_
    · simp only [c', Function.update_of_ne hvw₁.ne, hcv]
    · simp only [c', Function.update_self]
    · exact (edist_eq_one_iff_adj.mpr hvw₁).le.trans (by norm_num)
    · simp only [c', Function.update_of_ne hw₂_ne, hN_color w₂ hvw₂]
    · exact (edist_eq_one_iff_adj.mpr hvw₂).le.trans (by norm_num)
  have hmono : ∀ x : V, IsDistGoodPartial G 2 c x → IsDistGoodPartial G 2 c' x := by
    intro x hx
    by_cases hxv : x = v
    · exact hxv ▸ hv_good
    · by_cases hxw : x = w₁
      · subst x
        refine isDistGoodPartial_two_three_of_witnesses c' ?_ hbc.symm hcva hba v ?_ ?_ w₂ ?_ ?_
        · simp only [c', Function.update_self]
        · simp only [c', Function.update_of_ne hvw₁.ne, hcv]
        · exact (edist_eq_one_iff_adj.mpr hvw₁.symm).le.trans (by norm_num)
        · simp only [c', Function.update_of_ne hw₂_ne, hN_color w₂ hvw₂]
        · exact G.edist_triangle.trans (by
            calc G.edist w₁ v + G.edist v w₂ ≤ 1 + 1 :=
                add_le_add (edist_eq_one_iff_adj.mpr hvw₁.symm).le
                  (edist_eq_one_iff_adj.mpr hvw₂).le
              _ = 2 := by norm_num)
      · rw [isDistGoodPartial_iff] at hx ⊢
        intro k
        obtain ⟨u, hcu, hed⟩ := hx k
        by_cases huw : u = w₁
        · subst u
          have hkb : k = b := Option.some.inj (hcu.symm.trans (hN_color w₁ hvw₁))
          have hed2 : G.edist x w₁ = 2 := by
            refine le_antisymm hed ?_
            by_contra hlt
            have hle1 : G.edist x w₁ ≤ 1 := Order.le_of_lt_add_one (lt_of_not_ge hlt)
            rcases edist_le_one_iff_adj_or_eq.mp hle1 with hadj | rfl
            · exact hxv (hw₁_uniq x hadj.symm)
            · exact hxw rfl
          obtain ⟨_, _, m, hm⟩ := edist_eq_two_iff.mp hed2
          rw [mem_commonNeighbors] at hm
          have hmv : m = v := hw₁_uniq m hm.2
          have hvx : G.Adj v x := hmv ▸ hm.1.symm
          refine ⟨x, ?_, by simp⟩
          simp only [c', Function.update_of_ne hxw, hN_color x hvx, hkb]
        · refine ⟨u, ?_, hed⟩
          simp only [c', Function.update_of_ne huw, hcu]
  exact ⟨c', hc'_part, hc'_count, badTwoPartialCount_lt_of_better hv_raw hv_good hmono⟩

private lemma exists_better_partial_of_no_leaf_neighbor [Fintype V] {G : SimpleGraph V}
    {c : V → Option (Fin 3)} (hc_part : IsPartialColoring G c) {v : V}
    (hv_raw : ¬ IsDistGoodPartial G 2 c v)
    (hball_some : ∀ u : V, G.edist v u ≤ 2 → ∃ cu : Fin 3, c u = some cu)
    {cv a b : Fin 3} (hcv : c v = some cv) (ha' : ∀ u : V, G.edist v u ≤ 2 → c u ≠ some a)
    (hcva : cv ≠ a) (hbc : b ≠ cv) (hba : b ≠ a)
    (hN_color : ∀ w : V, G.Adj v w → c w = some b)
    {w₀ : V} (hw₀_adj : G.Adj v w₀) (hdeg2 : ∀ w : V, G.Adj v w → ∃ u : V, G.Adj w u ∧ u ≠ v) :
    ∃ c' : V → Option (Fin 3), IsPartialColoring G c' ∧ coloredCount c' = coloredCount c ∧
      badTwoPartialCount G c' < badTwoPartialCount G c := by
  classical
  have hN2_color : ∀ {w u : V}, G.Adj v w → G.Adj w u → c u = some cv := by
    intro w u hvw hwu
    have hed2 : G.edist v u ≤ 2 := G.edist_triangle.trans (by
      calc G.edist v w + G.edist w u ≤ 1 + 1 :=
          add_le_add (edist_eq_one_iff_adj.mpr hvw).le (edist_eq_one_iff_adj.mpr hwu).le
        _ = 2 := by norm_num)
    obtain ⟨cu, hcu⟩ := hball_some u hed2
    have hua : cu ≠ a := fun heq ↦ ha' u hed2 (heq ▸ hcu)
    have hub : cu ≠ b := fun heq ↦
      (isPartialColoring_iff.mp hc_part) hwu (hN_color w hvw) (heq ▸ hcu) rfl
    have hucv : cu = cv := by
      by_contra huc
      exact fin_three_exhaust_partial hba.symm hcva.symm hbc huc hua hub
    rw [hcu, hucv]
  let c' : V → Option (Fin 3) := Function.update c v (some a)
  have hc'_part : IsPartialColoring G c' := by
    refine isPartialColoring_update_of_forall_adj_ne hc_part fun w hvw ↦ ?_
    rw [hN_color w hvw]
    exact fun heq ↦ hba (Option.some.inj heq)
  have hc'_count : coloredCount c' = coloredCount c := coloredCount_update_of_isSome hcv a
  obtain ⟨u₀, hwu₀, hu₀v⟩ := hdeg2 w₀ hw₀_adj
  have hv_good : IsDistGoodPartial G 2 c' v := by
    refine isDistGoodPartial_two_three_of_witnesses c' ?_ hbc hba hcva w₀ ?_ ?_ u₀ ?_ ?_
    · simp only [c', Function.update_self]
    · simp only [c', Function.update_of_ne hw₀_adj.ne.symm, hN_color w₀ hw₀_adj]
    · exact (edist_eq_one_iff_adj.mpr hw₀_adj).le.trans (by norm_num)
    · simp only [c', Function.update_of_ne hu₀v, hN2_color hw₀_adj hwu₀]
    · exact G.edist_triangle.trans (by
        calc G.edist v w₀ + G.edist w₀ u₀ ≤ 1 + 1 :=
            add_le_add (edist_eq_one_iff_adj.mpr hw₀_adj).le
              (edist_eq_one_iff_adj.mpr hwu₀).le
          _ = 2 := by norm_num)
  have hmono : ∀ x : V, IsDistGoodPartial G 2 c x → IsDistGoodPartial G 2 c' x := by
    intro x hx
    by_cases hxv : x = v
    · exact hxv ▸ hv_good
    · by_cases hvw : G.Adj v x
      · obtain ⟨u, hxu, huv⟩ := hdeg2 x hvw
        refine isDistGoodPartial_two_three_of_witnesses c' ?_ hcva.symm hba.symm hbc.symm
          v ?_ ?_ u ?_ ?_
        · simp only [c', Function.update_of_ne hxv, hN_color x hvw]
        · simp only [c', Function.update_self]
        · exact (edist_eq_one_iff_adj.mpr hvw.symm).le.trans (by norm_num)
        · simp only [c', Function.update_of_ne huv, hN2_color hvw hxu]
        · exact (edist_eq_one_iff_adj.mpr hxu).le.trans (by norm_num)
      · rw [isDistGoodPartial_iff] at hx ⊢
        intro k
        obtain ⟨u, hcu, hed⟩ := hx k
        by_cases huv : u = v
        · subst u
          have hkc : k = cv := Option.some.inj (hcu.symm.trans hcv)
          have hed2 : G.edist x v = 2 := by
            refine le_antisymm hed ?_
            by_contra hlt
            have hle1 : G.edist x v ≤ 1 := Order.le_of_lt_add_one (lt_of_not_ge hlt)
            rcases edist_le_one_iff_adj_or_eq.mp hle1 with hadj | rfl
            · exact hvw hadj.symm
            · exact hxv rfl
          obtain ⟨_, _, w, hw⟩ := edist_eq_two_iff.mp hed2
          rw [mem_commonNeighbors] at hw
          refine ⟨x, ?_, by simp⟩
          simp only [c', Function.update_of_ne hxv, hN2_color hw.2 hw.1.symm, hkc]
        · refine ⟨u, ?_, hed⟩
          simp only [c', Function.update_of_ne huv, hcu]
  exact ⟨c', hc'_part, hc'_count, badTwoPartialCount_lt_of_better hv_raw hv_good hmono⟩

private lemma exists_better_partial_of_not_isDistGoodThree [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) {c : V → Option (Fin 3)}
    (hc_part : IsPartialColoring G c)
    (hc_max : ∀ c' : V → Option (Fin 3), IsPartialColoring G c' → coloredCount c' ≤ coloredCount c)
    {v : V} (hv3 : ¬ IsDistGoodPartial G 3 c v) :
    ∃ c' : V → Option (Fin 3), IsPartialColoring G c' ∧ coloredCount c' = coloredCount c ∧
      badTwoPartialCount G c' < badTwoPartialCount G c := by
  classical
  have hv_raw : ¬ IsDistGoodPartial G 2 c v := fun h2 ↦ hv3 (h2.mono_dist (by decide))
  have hv2 := hv_raw
  rw [isDistGoodPartial_iff] at hv2
  push Not at hv2
  obtain ⟨a, ha⟩ := hv2
  have ha' : ∀ u : V, G.edist v u ≤ 2 → c u ≠ some a :=
    fun u hu heq ↦ not_lt_of_ge hu (ha u heq)
  have hball_some : ∀ u : V, G.edist v u ≤ 2 → ∃ cu : Fin 3, c u = some cu := by
    intro u hu
    by_contra hnone
    have hunone : c u = none := by
      cases hcu : c u with
      | none => rfl
      | some z => exact False.elim (hnone ⟨z, hcu⟩)
    have hu1 : IsDistGoodPartial G 1 c u := isDistGoodPartial_one_of_none hc_part hc_max hunone
    refine hv3 (isDistGoodPartial_iff.mpr fun k ↦ ?_)
    obtain ⟨z, hcz, hdz⟩ := isDistGoodPartial_iff.mp hu1 k
    refine ⟨z, hcz, ?_⟩
    calc G.edist v z ≤ G.edist v u + G.edist u z := G.edist_triangle
      _ ≤ 2 + 1 := add_le_add hu hdz
      _ = ((3 : ℕ) : ℕ∞) := by norm_num
  obtain ⟨cv, hcv⟩ := hball_some v (by simp)
  have hcva : cv ≠ a := fun heq ↦ ha' v (by simp) (heq ▸ hcv)
  let b : Fin 3 := -(cv + a)
  obtain ⟨hbc, hba, hbuniq⟩ := third_color_spec_partial cv a hcva
  have hN_color : ∀ w : V, G.Adj v w → c w = some b := by
    intro w hvw
    have hed1 : G.edist v w ≤ 2 := (edist_eq_one_iff_adj.mpr hvw).le.trans (by norm_num)
    obtain ⟨cw, hcw⟩ := hball_some w hed1
    have h1 : cw ≠ cv := fun heq ↦ (isPartialColoring_iff.mp hc_part) hvw hcv (heq ▸ hcw) rfl
    have h2 : cw ≠ a := fun heq ↦ ha' w hed1 (heq ▸ hcw)
    rw [hcw, hbuniq cw h1 h2]
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v', hv'⟩ := exists_ne v
  obtain ⟨pv⟩ := hconn v v'
  have hw₀_adj : G.Adj v pv.snd := pv.adj_snd (Walk.not_nil_of_ne hv'.symm)
  by_cases hleaf : ∃ w₁ : V, G.Adj v w₁ ∧ G.degree w₁ = 1
  · obtain ⟨w₁, hvw₁, hdeg1⟩ := hleaf
    have hw₁_uniq : ∀ x : V, G.Adj w₁ x → x = v := fun x hx ↦
      (G.degree_eq_one_iff_existsUnique_adj.mp hdeg1).unique hx hvw₁.symm
    exact exists_better_partial_of_leaf_neighbor hconn hcard hc_part hv_raw hcv hcva hbc hba
      hN_color hvw₁ hw₁_uniq
  · push Not at hleaf
    have hdeg2 : ∀ w : V, G.Adj v w → ∃ u : V, G.Adj w u ∧ u ≠ v := by
      intro w hvw
      have hv_mem : v ∈ G.neighborFinset w := (G.mem_neighborFinset w v).mpr hvw.symm
      have hdeg_pos : 1 ≤ G.degree w := by
        rw [← G.card_neighborFinset_eq_degree]
        exact Finset.card_pos.mpr ⟨v, hv_mem⟩
      have hdeg_ne : G.degree w ≠ 1 := hleaf w hvw
      have hcard2 : 2 ≤ (G.neighborFinset w).card := by
        rw [G.card_neighborFinset_eq_degree]
        omega
      have herase : 1 ≤ ((G.neighborFinset w).erase v).card := by
        rw [Finset.card_erase_of_mem hv_mem]
        omega
      obtain ⟨u, hu⟩ := Finset.card_pos.mp herase
      exact ⟨u, (G.mem_neighborFinset w u).mp (Finset.mem_of_mem_erase hu),
        (Finset.mem_erase.mp hu).1⟩
    exact exists_better_partial_of_no_leaf_neighbor hc_part hv_raw hball_some hcv ha' hcva hbc hba
      hN_color hw₀_adj hdeg2

/-- **Theorem 2.3**: Every finite connected graph of order at least `3` admits
a partial `3`-coloring such that every vertex lies within distance `3` of every color. -/
theorem exists_isDistFallPartialColoring_three_of_connected [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    ∃ c : V → Option (Fin 3), IsDistFallPartialColoring G 3 c := by
  classical
  let allPartial : Finset (V → Option (Fin 3)) := Finset.univ.filter (IsPartialColoring G)
  have hnone : (fun _ : V ↦ (none : Option (Fin 3))) ∈ allPartial := by
    simp only [allPartial, Finset.mem_filter, Finset.mem_univ, true_and]
    rw [isPartialColoring_iff]
    intro _ _ _ _ _ ha
    cases ha
  obtain ⟨c₀, hc₀_mem, hc₀_max⟩ := Finset.exists_max_image allPartial coloredCount ⟨_, hnone⟩
  let maxPartial : Finset (V → Option (Fin 3)) :=
    allPartial.filter fun c ↦ coloredCount c = coloredCount c₀
  have hc₀_max_mem : c₀ ∈ maxPartial := Finset.mem_filter.mpr ⟨hc₀_mem, rfl⟩
  obtain ⟨c, hc_mem, hc_min⟩ :=
    Finset.exists_min_image maxPartial (badTwoPartialCount G) ⟨c₀, hc₀_max_mem⟩
  simp only [maxPartial, allPartial, Finset.mem_filter, Finset.mem_univ, true_and] at hc_mem
  have hc_part : IsPartialColoring G c := hc_mem.1
  have hc_max : ∀ c' : V → Option (Fin 3), IsPartialColoring G c' →
      coloredCount c' ≤ coloredCount c := fun c' hc' ↦
    hc_mem.2 ▸ hc₀_max c' (Finset.mem_filter.mpr ⟨Finset.mem_univ c', hc'⟩)
  refine ⟨c, isDistFallPartialColoring_iff.mpr ⟨hc_part, fun v ↦ ?_⟩⟩
  by_contra hv3
  obtain ⟨c', hc'_part, hc'_count, hlt⟩ :=
    exists_better_partial_of_not_isDistGoodThree hconn hcard hc_part hc_max hv3
  have hc'_mem : c' ∈ maxPartial := by
    simp only [maxPartial, allPartial, Finset.mem_filter, Finset.mem_univ, true_and]
    exact ⟨hc'_part, hc'_count.trans hc_mem.2⟩
  exact Nat.not_lt.mpr (hc_min c' hc'_mem) hlt

end ThreeGoodGeneral

/-! ### 2. Corollaries: Independent Distance-3 Domination -/

section Corollaries

variable {V : Type*}

/-- Every finite connected graph of order `n ≥ 3` satisfies `3 * G.indepDistDomNum 3 ≤ n`
(strengthening the `k = 3` Beineke--Henning bound beyond trees and `3`-colorable graphs). -/
theorem three_mul_indepDistDomNum_three_le_card_of_connected [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    3 * G.indepDistDomNum 3 ≤ Fintype.card V := by
  obtain ⟨_, hc⟩ := exists_isDistFallPartialColoring_three_of_connected hconn hcard
  exact hc.mul_indepDistDomNum_le_card

/-- Every finite connected graph of order `n ≥ 3` contains an independent `3`-dominating set `S`
with `3 * S.card ≤ n`. -/
theorem exists_isIndepDistDominatingSet_three_three_mul_card_le [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    ∃ S : Finset V, G.IsIndepDistDominatingSet 3 (S : Set V) ∧ 3 * S.card ≤ Fintype.card V := by
  obtain ⟨_, hc⟩ := exists_isDistFallPartialColoring_three_of_connected hconn hcard
  exact hc.exists_isIndepDistDominatingSet_card_mul_le (by decide)

/-- Real-valued bound: `(G.indepDistDomNum 3 : ℝ) ≤ (Fintype.card V : ℝ) / 3` for every finite
connected graph of order at least `3`. -/
theorem indepDistDomNum_three_le_card_div_three_of_connected [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) :
    (G.indepDistDomNum 3 : ℝ) ≤ (Fintype.card V : ℝ) / 3 := by
  have hle : ((3 * G.indepDistDomNum 3 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) :=
    Nat.cast_le.mpr (three_mul_indepDistDomNum_three_le_card_of_connected hconn hcard)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hle
  linarith

end Corollaries

/-! ### 3. Non-3-Colorable and Sharpness Witnesses -/

section Witnesses

/-- `K_4` is not `3`-colorable, demonstrating that
`exists_isDistFallPartialColoring_three_of_connected` applies strictly beyond `3`-colorable
graphs. -/
theorem not_colorable_three_top_fin_four : ¬ (⊤ : SimpleGraph (Fin 4)).Colorable 3 := by
  intro hcol
  have hle : (⊤ : SimpleGraph (Fin 4)).chromaticNumber ≤ 3 := hcol.chromaticNumber_le
  rw [chromaticNumber_top] at hle
  exact absurd hle (by decide)

/-- Explicit witness on `K_4`: coloring `0, 1, 2` with `0, 1, 2` and leaving `3` uncolored gives a
distance-`3` fall partial `3`-coloring of `K_4`. -/
theorem isDistFallPartialColoring_three_top_fin_four :
    IsDistFallPartialColoring (⊤ : SimpleGraph (Fin 4)) 3
      (![some 0, some 1, some 2, none] : Fin 4 → Option (Fin 3)) := by
  have hed : ∀ x y : Fin 4, (⊤ : SimpleGraph (Fin 4)).edist x y ≤ 1 := fun x y ↦ by
    by_cases h : x = y
    · subst h; simp
    · simp [edist_top_of_ne h]
  rw [isDistFallPartialColoring_iff, isPartialColoring_iff]
  simp only [isDistGoodPartial_iff]
  refine ⟨fun u v a b huv ha hb heq ↦ ?_, fun v k ↦ ?_⟩
  · subst heq
    have hneq : ∀ x y : Fin 4, x ≠ y →
        (![some 0, some 1, some 2, none] : Fin 4 → Option (Fin 3)) x ≠
          ![some 0, some 1, some 2, none] y := by decide
    exact hneq u v huv (ha.trans hb.symm)
  · fin_cases k
    · exact ⟨0, rfl, (hed v 0).trans (by norm_num)⟩
    · exact ⟨1, rfl, (hed v 1).trans (by norm_num)⟩
    · exact ⟨2, rfl, (hed v 2).trans (by norm_num)⟩

/-- Sharpness of order `≥ 3`: `K_2` is connected of order `2` and admits no distance-`3` fall
partial `3`-coloring. -/
theorem not_exists_isDistFallPartialColoring_top_fin_two :
    ¬ ∃ c : Fin 2 → Option (Fin 3),
      IsDistFallPartialColoring (⊤ : SimpleGraph (Fin 2)) 3 c := by
  rintro ⟨c, hc⟩
  obtain ⟨-, hgood⟩ := isDistFallPartialColoring_iff.mp hc
  simp only [isDistGoodPartial_iff] at hgood
  have hsub : (Finset.univ : Finset (Fin 3)).image some ⊆ Finset.univ.image c := by
    intro x hx
    obtain ⟨a, -, rfl⟩ := Finset.mem_image.mp hx
    obtain ⟨u, hcu, _⟩ := hgood 0 a
    exact Finset.mem_image.mpr ⟨u, Finset.mem_univ u, hcu⟩
  have hcard3 : ((Finset.univ : Finset (Fin 3)).image some).card = 3 := by
    rw [Finset.card_image_of_injective _ (Option.some_injective _), Finset.card_fin]
  have hle := (Finset.card_le_card hsub).trans Finset.card_image_le
  rw [hcard3] at hle
  simp at hle

/-- Sharpness of connectedness: `K_1 ⊔ K_2` has order `3` and admits no distance-`3` fall
partial `3`-coloring. -/
theorem not_exists_isDistFallPartialColoring_bot_sum_top :
    ¬ ∃ c : Fin 1 ⊕ Fin 2 → Option (Fin 3),
      IsDistFallPartialColoring ((⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))) 3 c := by
  rintro ⟨c, hc⟩
  obtain ⟨-, hgood⟩ := isDistFallPartialColoring_iff.mp hc
  simp only [isDistGoodPartial_iff] at hgood
  let G := (⊥ : SimpleGraph (Fin 1)) ⊕g (⊤ : SimpleGraph (Fin 2))
  have hnot : ∀ y : Fin 1 ⊕ Fin 2, G.edist (Sum.inl 0) y ≤ 3 → y = Sum.inl 0 := by
    intro y hy
    have hne : G.edist (Sum.inl 0) y ≠ ⊤ := ne_top_of_le_ne_top (ENat.natCast_ne_top 3) hy
    obtain ⟨p, _⟩ := exists_walk_of_edist_ne_top hne
    rcases y with y | y
    · simp [Fin.eq_zero y]
    · exfalso
      obtain ⟨d, _, hl, hr⟩ :=
        p.exists_boundary_dart {w : Fin 1 ⊕ Fin 2 | Sum.isLeft w} rfl (by simp)
      cases hx : d.fst with
      | inl a =>
        cases hy' : d.snd with
        | inl b => simp [hy'] at hr
        | inr b =>
          have hadj := d.adj
          rw [hx, hy'] at hadj
          simp [G] at hadj
      | inr a => simp [hx] at hl
  have h1 : ∀ a : Fin 3, c (Sum.inl 0) = some a := by
    intro a
    obtain ⟨u, hcu, hle⟩ := hgood (Sum.inl 0) a
    rwa [hnot u hle] at hcu
  have hne : (some (0 : Fin 3)) ≠ some 1 := by decide
  exact hne ((h1 0).symm.trans (h1 1))

end Witnesses

end Papers.arxiv_2508_21232
