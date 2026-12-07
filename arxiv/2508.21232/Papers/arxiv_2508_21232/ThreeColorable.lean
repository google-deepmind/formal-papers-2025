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

import Mathlib.Combinatorics.SimpleGraph.Coloring.Constructions
import Mathlib.Tactic.FinCases

/-!
# Distance-2 Fall 3-Colorings of 3-Colorable Graphs

Formalization of the distance-2 fall 3-coloring theorem (Theorem 2.1) and its
consequences from Section 2 of Goddard and Mafunda, *A Note on Distance-Fall Colorings*
(`arXiv:2508.21232v1`):

1. **Main theorem (Theorem 2.1)**: every finite connected $3$-colorable graph of order
   at least $3$ admits a distance-$2$ fall $3$-coloring
   (`Papers.arxiv_2508_21232.distFallColorable_two_three_of_connected_of_colorable`).
2. **Consequences**: odd cycles of length $2m + 1 \ge 3$ admit distance-$2$ fall $3$-colorings
   (`Papers.arxiv_2508_21232.distFallColorable_two_three_cycleGraph_odd`), and the independent
   distance-$2$ domination number of any finite connected $3$-colorable graph of order $n \ge 3$ is
   at most $n / 3$
   (`Papers.arxiv_2508_21232.three_mul_indepDistDomNum_two_le_card_of_connected_of_colorable`,
   `Papers.arxiv_2508_21232.indepDistDomNum_two_le_card_div_three_of_connected_of_colorable`).
3. **Distance sharpness via path--complete graphs**:
   `Papers.arxiv_2508_21232.pathCompleteGraph m k` joins a path of order $m$ to $K_k$ by an
   edge; for $k \ge 3$ and $m \ge k - 2$ it is connected and $k$-chromatic yet admits no
   distance-$(k - 2)$ fall $k$-coloring (in particular at $k = 4$, `pathCompleteGraph 2 4` is
   $4$-chromatic of order $6$, admits no distance-$2$ fall $4$-coloring, and admits a
   distance-$3$ fall $4$-coloring).

## Main declarations

- `Papers.arxiv_2508_21232.distFallColorable_two_three_of_connected_of_colorable`
- `Papers.arxiv_2508_21232.distFallColorable_two_three_cycleGraph_odd`
- `Papers.arxiv_2508_21232.three_mul_indepDistDomNum_two_le_card_of_connected_of_colorable`
- `Papers.arxiv_2508_21232.exists_isIndepDistDominatingSet_two_three_mul_card_le`
- `Papers.arxiv_2508_21232.indepDistDomNum_two_le_card_div_three_of_connected_of_colorable`
- `Papers.arxiv_2508_21232.pathCompleteGraph`
- `Papers.arxiv_2508_21232.connected_pathCompleteGraph`
- `Papers.arxiv_2508_21232.colorable_pathCompleteGraph`
- `Papers.arxiv_2508_21232.chromaticNumber_pathCompleteGraph`
- `Papers.arxiv_2508_21232.not_distFallColorable_pathCompleteGraph`
- `Papers.arxiv_2508_21232.not_distFallColorable_two_four_pathCompleteGraph`
- `Papers.arxiv_2508_21232.distFallColorable_three_four_pathCompleteGraph`

## Source correspondence

Corresponds to Theorem 2.1, the odd-cycle remark in Section 1, the
independent distance-$2$ domination bound `≤ n/3`, and the path--complete graph sharpness remark in
Section 2 of `A_Note_on_Distance-Fall_Colorings.tex`
(`arXiv:2508.21232v1`).
-/

public section

namespace Papers.arxiv_2508_21232

open SimpleGraph

/-! ### 1. Proof of Theorem 2.1 -/

section ThreeGood

variable {V : Type*}

private lemma third_color_spec (x y : Fin 3) (hxy : x ≠ y) :
    let b : Fin 3 := -(x + y)
    b ≠ x ∧ b ≠ y ∧ ∀ z : Fin 3, z ≠ x → z ≠ y → z = b := by
  fin_cases x <;> fin_cases y <;> revert hxy <;> decide

private noncomputable def badTwoCount [Fintype V] (G : SimpleGraph V)
    (c : G.Coloring (Fin 3)) : ℕ := by
  classical
  exact (Finset.univ.filter fun v : V ↦ ¬ IsDistGood G 2 c v).card

private lemma badTwoCount_lt_of_better [Fintype V] {G : SimpleGraph V}
    {c c' : G.Coloring (Fin 3)} {v : V} (hv_bad : ¬ IsDistGood G 2 c v)
    (hv_good : IsDistGood G 2 c' v)
    (hmono : ∀ x : V, IsDistGood G 2 c x → IsDistGood G 2 c' x) :
    badTwoCount G c' < badTwoCount G c := by
  classical
  refine Finset.card_lt_card (Finset.ssubset_iff_subset_ne.mpr ⟨fun x hx ↦ ?_, fun heq ↦ ?_⟩)
  · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hx ⊢
    exact fun hgood ↦ hx (hmono x hgood)
  · have hv_mem : v ∈ Finset.univ.filter fun u : V ↦ ¬ IsDistGood G 2 c u := by
      simp [hv_bad]
    rw [← heq] at hv_mem
    simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hv_mem
    exact hv_mem hv_good

private lemma fin_three_exhaust {x a b k : Fin 3} (hab : a ≠ b) (hax : a ≠ x) (hbx : b ≠ x)
    (hkx : k ≠ x) (hka : k ≠ a) (hkb : k ≠ b) : False := by
  fin_cases x <;> fin_cases a <;> fin_cases b <;> fin_cases k <;>
    revert hab hax hbx hkx hka hkb <;> decide

private lemma isDistGood_two_three_of_witnesses {G : SimpleGraph V} (c : V → Fin 3) {x : V}
    {a b : Fin 3} (hab : a ≠ b) (hca : a ≠ c x) (hcb : b ≠ c x)
    (u₁ : V) (hu₁ : c u₁ = a) (hd₁ : G.edist x u₁ ≤ 2)
    (u₂ : V) (hu₂ : c u₂ = b) (hd₂ : G.edist x u₂ ≤ 2) : IsDistGood G 2 c x := by
  rw [isDistGood_iff]
  intro k
  by_cases hkx : k = c x
  · exact ⟨x, hkx.symm, by simp⟩
  · by_cases hka : k = a
    · exact ⟨u₁, hu₁.trans hka.symm, hd₁⟩
    · by_cases hkb : k = b
      · exact ⟨u₂, hu₂.trans hkb.symm, hd₂⟩
      · exact (fin_three_exhaust hab hca hcb hkx hka hkb).elim

private lemma exists_second_neighbor_of_degree_one [Fintype V] {G : SimpleGraph V}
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

private lemma exists_better_coloring_of_leaf_neighbor [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) (c : G.Coloring (Fin 3))
    {v : V} (hv_raw : ¬ IsDistGood G 2 c v) {a b : Fin 3} (hcva : c v ≠ a) (hbc : b ≠ c v)
    (hba : b ≠ a) (hN_color : ∀ w : V, G.Adj v w → c w = b)
    {w₁ : V} (hvw₁ : G.Adj v w₁) (hw₁_uniq : ∀ x : V, G.Adj w₁ x → x = v) :
    ∃ c' : G.Coloring (Fin 3), badTwoCount G c' < badTwoCount G c := by
  classical
  obtain ⟨w₂, hvw₂, hw₂_ne⟩ := exists_second_neighbor_of_degree_one hconn hcard hw₁_uniq
  let col' : V → Fin 3 := fun x ↦ if x = w₁ then a else c x
  let c' : G.Coloring (Fin 3) :=
    Coloring.mk col' fun {x y} hxy ↦ by
      by_cases hx : x = w₁
      · subst hx
        have hy : y = v := hw₁_uniq y hxy
        subst hy
        simp only [col', ite_eq_left rfl, ite_eq_right hvw₁.ne]
        exact hcva.symm
      · by_cases hy : y = w₁
        · subst hy
          have hxv : x = v := hw₁_uniq x hxy.symm
          subst hxv
          simp only [col', ite_eq_right hx, ite_eq_left rfl]
          exact hcva
        · simp only [col', ite_eq_right hx, ite_eq_right hy]
          exact c.valid hxy
  have hc'_eq : ∀ x : V, c' x = if x = w₁ then a else c x := fun _ ↦ rfl
  have hv_good : IsDistGood G 2 c' v := by
    refine isDistGood_two_three_of_witnesses c' hba.symm ?_ ?_ w₁ ?_ ?_ w₂ ?_ ?_
    · rw [hc'_eq, ite_eq_right hvw₁.ne]; exact hcva.symm
    · rw [hc'_eq, ite_eq_right hvw₁.ne]; exact hbc
    · rw [hc'_eq, ite_eq_left rfl]
    · exact (edist_eq_one_iff_adj.mpr hvw₁).le.trans (by norm_num)
    · rw [hc'_eq, ite_eq_right hw₂_ne, hN_color w₂ hvw₂]
    · exact (edist_eq_one_iff_adj.mpr hvw₂).le.trans (by norm_num)
  have hmono : ∀ x : V, IsDistGood G 2 c x → IsDistGood G 2 c' x := by
    intro x hx
    by_cases hxv : x = v
    · exact hxv ▸ hv_good
    · by_cases hxw : x = w₁
      · subst x
        refine isDistGood_two_three_of_witnesses c' hbc.symm ?_ ?_ v ?_ ?_ w₂ ?_ ?_
        · rw [hc'_eq, ite_eq_left rfl]; exact hcva
        · rw [hc'_eq, ite_eq_left rfl]; exact hba
        · rw [hc'_eq, ite_eq_right hvw₁.ne]
        · exact (edist_eq_one_iff_adj.mpr hvw₁.symm).le.trans (by norm_num)
        · rw [hc'_eq, ite_eq_right hw₂_ne, hN_color w₂ hvw₂]
        · exact G.edist_triangle.trans (by
            calc G.edist w₁ v + G.edist v w₂ ≤ 1 + 1 :=
                add_le_add (edist_eq_one_iff_adj.mpr hvw₁.symm).le
                  (edist_eq_one_iff_adj.mpr hvw₂).le
              _ = 2 := by norm_num)
      · rw [isDistGood_iff] at hx ⊢
        intro k
        obtain ⟨u, hcu, hed⟩ := hx k
        by_cases huw : u = w₁
        · subst u
          have hkb : k = b := hcu.symm.trans (hN_color w₁ hvw₁)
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
          rw [hc'_eq, ite_eq_right hxw, hN_color x hvx, hkb]
        · refine ⟨u, ?_, hed⟩
          rw [hc'_eq, ite_eq_right huw, hcu]
  exact ⟨c', badTwoCount_lt_of_better hv_raw hv_good hmono⟩

private lemma exists_better_coloring_of_no_leaf_neighbor [Fintype V] {G : SimpleGraph V}
    (c : G.Coloring (Fin 3)) {v : V} (hv_raw : ¬ IsDistGood G 2 c v)
    {a b : Fin 3} (ha' : ∀ u : V, G.edist v u ≤ 2 → c u ≠ a) (hcva : c v ≠ a) (hbc : b ≠ c v)
    (hba : b ≠ a) (hN_color : ∀ w : V, G.Adj v w → c w = b)
    {w₀ : V} (hw₀_adj : G.Adj v w₀) (hdeg2 : ∀ w : V, G.Adj v w → ∃ u : V, G.Adj w u ∧ u ≠ v) :
    ∃ c' : G.Coloring (Fin 3), badTwoCount G c' < badTwoCount G c := by
  classical
  have hN2_color : ∀ {w u : V}, G.Adj v w → G.Adj w u → c u = c v := by
    intro w u hvw hwu
    have hed2 : G.edist v u ≤ 2 := G.edist_triangle.trans (by
      calc G.edist v w + G.edist w u ≤ 1 + 1 :=
          add_le_add (edist_eq_one_iff_adj.mpr hvw).le (edist_eq_one_iff_adj.mpr hwu).le
        _ = 2 := by norm_num)
    have hua : c u ≠ a := ha' u hed2
    have hub : c u ≠ b := hN_color w hvw ▸ (c.valid hwu).symm
    by_contra huc
    exact fin_three_exhaust hba.symm hcva.symm hbc huc hua hub
  let col' : V → Fin 3 := fun x ↦ if x = v then a else c x
  let c' : G.Coloring (Fin 3) :=
    Coloring.mk col' fun {x y} hxy ↦ by
      by_cases hx : x = v
      · subst hx
        simp only [col', ite_eq_left rfl, ite_eq_right hxy.ne.symm]
        rw [hN_color y hxy]
        exact hba.symm
      · by_cases hy : y = v
        · subst hy
          simp only [col', ite_eq_right hx, ite_eq_left rfl]
          rw [hN_color x hxy.symm]
          exact hba
        · simp only [col', ite_eq_right hx, ite_eq_right hy]
          exact c.valid hxy
  have hc'_eq : ∀ x : V, c' x = if x = v then a else c x := fun _ ↦ rfl
  obtain ⟨u₀, hwu₀, hu₀v⟩ := hdeg2 w₀ hw₀_adj
  have hv_good : IsDistGood G 2 c' v := by
    refine isDistGood_two_three_of_witnesses c' hbc ?_ ?_ w₀ ?_ ?_ u₀ ?_ ?_
    · rw [hc'_eq, ite_eq_left rfl]; exact hba
    · rw [hc'_eq, ite_eq_left rfl]; exact hcva
    · rw [hc'_eq, ite_eq_right hw₀_adj.ne.symm, hN_color w₀ hw₀_adj]
    · exact (edist_eq_one_iff_adj.mpr hw₀_adj).le.trans (by norm_num)
    · rw [hc'_eq, ite_eq_right hu₀v, hN2_color hw₀_adj hwu₀]
    · exact G.edist_triangle.trans (by
        calc G.edist v w₀ + G.edist w₀ u₀ ≤ 1 + 1 :=
            add_le_add (edist_eq_one_iff_adj.mpr hw₀_adj).le
              (edist_eq_one_iff_adj.mpr hwu₀).le
          _ = 2 := by norm_num)
  have hmono : ∀ x : V, IsDistGood G 2 c x → IsDistGood G 2 c' x := by
    intro x hx
    by_cases hxv : x = v
    · exact hxv ▸ hv_good
    · by_cases hvw : G.Adj v x
      · obtain ⟨u, hxu, huv⟩ := hdeg2 x hvw
        refine isDistGood_two_three_of_witnesses c' hcva.symm ?_ ?_ v ?_ ?_ u ?_ ?_
        · rw [hc'_eq, ite_eq_right hxv, hN_color x hvw]; exact hba.symm
        · rw [hc'_eq, ite_eq_right hxv, hN_color x hvw]; exact hbc.symm
        · rw [hc'_eq, ite_eq_left rfl]
        · exact (edist_eq_one_iff_adj.mpr hvw.symm).le.trans (by norm_num)
        · rw [hc'_eq, ite_eq_right huv, hN2_color hvw hxu]
        · exact (edist_eq_one_iff_adj.mpr hxu).le.trans (by norm_num)
      · rw [isDistGood_iff] at hx ⊢
        intro k
        obtain ⟨u, hcu, hed⟩ := hx k
        by_cases huv : u = v
        · subst u
          have hkc : k = c v := hcu.symm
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
          rw [hc'_eq, ite_eq_right hxv, hN2_color hw.2 hw.1.symm, hkc]
        · refine ⟨u, ?_, hed⟩
          rw [hc'_eq, ite_eq_right huv, hcu]
  exact ⟨c', badTwoCount_lt_of_better hv_raw hv_good hmono⟩

private lemma exists_better_coloring_of_not_isDistGood [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) (c : G.Coloring (Fin 3)) {v : V}
    (hv : ¬ IsDistGood G 2 c v) :
    ∃ c' : G.Coloring (Fin 3), badTwoCount G c' < badTwoCount G c := by
  classical
  have hv_raw := hv
  rw [isDistGood_iff] at hv
  push Not at hv
  obtain ⟨a, ha⟩ := hv
  have ha' : ∀ u : V, G.edist v u ≤ 2 → c u ≠ a := fun u hu heq ↦ not_lt_of_ge hu (ha u heq)
  have hcva : c v ≠ a := ha' v (by simp)
  let b : Fin 3 := -(c v + a)
  obtain ⟨hbc, hba, hbuniq⟩ := third_color_spec (c v) a hcva
  have hN_color : ∀ w : V, G.Adj v w → c w = b := fun w hvw ↦
    hbuniq (c w) (c.valid hvw).symm (ha' w ((edist_eq_one_iff_adj.mpr hvw).le.trans (by norm_num)))
  have : Nontrivial V := Fintype.one_lt_card_iff_nontrivial.mp (by omega)
  obtain ⟨v', hv'⟩ := exists_ne v
  obtain ⟨pv⟩ := hconn v v'
  have hw₀_adj : G.Adj v pv.snd := pv.adj_snd (Walk.not_nil_of_ne hv'.symm)
  by_cases hleaf : ∃ w₁ : V, G.Adj v w₁ ∧ G.degree w₁ = 1
  · obtain ⟨w₁, hvw₁, hdeg1⟩ := hleaf
    have hw₁_uniq : ∀ x : V, G.Adj w₁ x → x = v := fun x hx ↦
      (G.degree_eq_one_iff_existsUnique_adj.mp hdeg1).unique hx hvw₁.symm
    exact exists_better_coloring_of_leaf_neighbor hconn hcard c hv_raw hcva hbc hba hN_color
      hvw₁ hw₁_uniq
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
    exact exists_better_coloring_of_no_leaf_neighbor c hv_raw ha' hcva hbc hba hN_color
      hw₀_adj hdeg2

/-- **Theorem 2.1**: Every finite connected `3`-colorable graph of order at least `3`
admits a distance-`2` fall `3`-coloring. -/
theorem distFallColorable_two_three_of_connected_of_colorable [Fintype V] {G : SimpleGraph V}
    (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V) (hcol : G.Colorable 3) :
    DistFallColorable G 2 3 := by
  classical
  have hne : (Finset.univ : Finset (G.Coloring (Fin 3))).Nonempty := ⟨hcol.some, Finset.mem_univ _⟩
  obtain ⟨c, -, hcmin⟩ := Finset.exists_min_image Finset.univ (badTwoCount G) hne
  refine distFallColorable_iff.mpr ⟨c, isDistFallColoring_iff.mpr fun v ↦ ?_⟩
  by_contra hbad
  have hbad' : ¬ IsDistGood G 2 c v := fun h ↦ hbad (isDistGood_iff.mp h)
  obtain ⟨c', hlt⟩ := exists_better_coloring_of_not_isDistGood hconn hcard c hbad'
  exact Nat.not_lt.mpr (hcmin c' (Finset.mem_univ _)) hlt

end ThreeGood

/-! ### 2. Corollaries: Odd Cycles and Independent Distance-2 Domination -/

section Corollaries

variable {V : Type*}

/-- Every odd cycle of length `2 * m + 1 ≥ 3` admits a distance-`2` fall `3`-coloring. -/
theorem distFallColorable_two_three_cycleGraph_odd {m : ℕ} (hm : 1 ≤ m) :
    DistFallColorable (cycleGraph (2 * m + 1)) 2 3 :=
  distFallColorable_two_three_of_connected_of_colorable
    connected_cycleGraph_add_one (by simp; omega)
    ⟨cycleGraph.tricoloring (2 * m + 1)⟩

/-- Every finite connected `3`-colorable graph of order `n ≥ 3` satisfies
`3 * G.indepDistDomNum 2 ≤ n`. -/
theorem three_mul_indepDistDomNum_two_le_card_of_connected_of_colorable [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V)
    (hcol : G.Colorable 3) : 3 * G.indepDistDomNum 2 ≤ Fintype.card V :=
  (distFallColorable_two_three_of_connected_of_colorable
    hconn hcard hcol).mul_indepDistDomNum_le_card

/-- Every finite connected `3`-colorable graph of order `n ≥ 3` contains an independent
`2`-dominating set `S` with `3 * S.card ≤ n`. -/
theorem exists_isIndepDistDominatingSet_two_three_mul_card_le [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V)
    (hcol : G.Colorable 3) :
    ∃ S : Finset V, G.IsIndepDistDominatingSet 2 (S : Set V) ∧ 3 * S.card ≤ Fintype.card V :=
  (distFallColorable_two_three_of_connected_of_colorable hconn hcard
    hcol).exists_isIndepDistDominatingSet_card_mul_le (by decide)

/-- Real-valued bound: `(G.indepDistDomNum 2 : ℝ) ≤ (Fintype.card V : ℝ) / 3` for every finite
connected `3`-colorable graph of order at least `3`. -/
theorem indepDistDomNum_two_le_card_div_three_of_connected_of_colorable [Fintype V]
    {G : SimpleGraph V} (hconn : G.Connected) (hcard : 3 ≤ Fintype.card V)
    (hcol : G.Colorable 3) : (G.indepDistDomNum 2 : ℝ) ≤ (Fintype.card V : ℝ) / 3 := by
  have hle : ((3 * G.indepDistDomNum 2 : ℕ) : ℝ) ≤ (Fintype.card V : ℝ) :=
    Nat.cast_le.mpr
      (three_mul_indepDistDomNum_two_le_card_of_connected_of_colorable hconn hcard hcol)
  rw [Nat.cast_mul, Nat.cast_ofNat] at hle
  linarith

end Corollaries

/-! ### 3. Path--Complete Graph Sharpness -/

section PathCompleteSharpness

/-- The **path--complete graph** `pathCompleteGraph m k`: a path `pathGraph m` on `Fin m` joined
to the complete graph `⊤` on `Fin k` by a single bridge edge between `m - 1` and `0`. -/
def pathCompleteGraph (m k : ℕ) : SimpleGraph (Fin m ⊕ Fin k) where
  Adj x y :=
    (∃ i j : Fin m, x = Sum.inl i ∧ y = Sum.inl j ∧ (pathGraph m).Adj i j) ∨
    (∃ i j : Fin k, x = Sum.inr i ∧ y = Sum.inr j ∧ i ≠ j) ∨
    (∃ (i : Fin m) (j : Fin k), i.val + 1 = m ∧ j.val = 0 ∧
      ((x = Sum.inl i ∧ y = Sum.inr j) ∨ (x = Sum.inr j ∧ y = Sum.inl i)))
  symm := ⟨fun x y h ↦ by
    rcases h with ⟨i, j, rfl, rfl, h⟩ | ⟨i, j, rfl, rfl, h⟩ |
        ⟨i, j, hi, hj, ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩⟩
    · exact Or.inl ⟨j, i, rfl, rfl, h.symm⟩
    · exact Or.inr (Or.inl ⟨j, i, rfl, rfl, h.symm⟩)
    · exact Or.inr (Or.inr ⟨i, j, hi, hj, Or.inr ⟨rfl, rfl⟩⟩)
    · exact Or.inr (Or.inr ⟨i, j, hi, hj, Or.inl ⟨rfl, rfl⟩⟩)⟩
  loopless := ⟨fun x h ↦ by
    rcases h with ⟨i, j, hx, hy, h⟩ | ⟨i, j, hx, hy, h⟩ | ⟨i, j, _, _, ⟨hx, hy⟩ | ⟨hx, hy⟩⟩
    · rw [hx] at hy; exact h.ne (Sum.inl.inj hy)
    · rw [hx] at hy; exact h (Sum.inr.inj hy)
    · exact Sum.inl_ne_inr (hx.symm.trans hy)
    · exact Sum.inl_ne_inr (hy.symm.trans hx)⟩

@[simp]
lemma pathCompleteGraph_adj_inl_inl {m k : ℕ} {i j : Fin m} :
    (pathCompleteGraph m k).Adj (Sum.inl i) (Sum.inl j) ↔ (pathGraph m).Adj i j := by
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inl ⟨i, j, rfl, rfl, h⟩⟩
  rcases h with ⟨i', j', hi, hj, h⟩ | ⟨_, _, h, _⟩ | ⟨_, _, _, _, ⟨_, h⟩ | ⟨h, _⟩⟩
  · exact Sum.inl.inj hi ▸ Sum.inl.inj hj ▸ h
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · exact absurd h (by simp)

@[simp]
lemma pathCompleteGraph_adj_inr_inr {m k : ℕ} {i j : Fin k} :
    (pathCompleteGraph m k).Adj (Sum.inr i) (Sum.inr j) ↔ i ≠ j := by
  refine ⟨fun h ↦ ?_, fun h ↦ Or.inr (Or.inl ⟨i, j, rfl, rfl, h⟩)⟩
  rcases h with ⟨_, _, h, _⟩ | ⟨i', j', hi, hj, h⟩ | ⟨_, _, _, _, ⟨h, _⟩ | ⟨_, h⟩⟩
  · exact absurd h (by simp)
  · exact Sum.inr.inj hi ▸ Sum.inr.inj hj ▸ h
  · exact absurd h (by simp)
  · exact absurd h (by simp)

@[simp]
lemma pathCompleteGraph_adj_inl_inr {m k : ℕ} {i : Fin m} {j : Fin k} :
    (pathCompleteGraph m k).Adj (Sum.inl i) (Sum.inr j) ↔ i.val + 1 = m ∧ j.val = 0 := by
  refine ⟨fun h ↦ ?_, fun ⟨hi, hj⟩ ↦ Or.inr (Or.inr ⟨i, j, hi, hj, Or.inl ⟨rfl, rfl⟩⟩)⟩
  rcases h with ⟨_, _, _, h, _⟩ | ⟨_, _, h, _⟩ | ⟨i', j', hi, hj, ⟨h1, h2⟩ | ⟨h1, _⟩⟩
  · exact absurd h (by simp)
  · exact absurd h (by simp)
  · rcases Sum.inl.inj h1 with rfl
    rcases Sum.inr.inj h2 with rfl
    exact ⟨hi, hj⟩
  · exact absurd h1 (by simp)

@[simp]
lemma pathCompleteGraph_adj_inr_inl {m k : ℕ} {i : Fin k} {j : Fin m} :
    (pathCompleteGraph m k).Adj (Sum.inr i) (Sum.inl j) ↔ j.val + 1 = m ∧ i.val = 0 := by
  rw [adj_comm, pathCompleteGraph_adj_inl_inr]

/-- For `1 ≤ m` and `1 ≤ k`, `pathCompleteGraph m k` is connected. -/
theorem connected_pathCompleteGraph {m k : ℕ} (hm : 1 ≤ m) (hk : 1 ≤ k) :
    (pathCompleteGraph m k).Connected := by
  obtain ⟨m', rfl⟩ := Nat.exists_eq_add_of_le' hm
  obtain ⟨k', rfl⟩ := Nat.exists_eq_add_of_le' hk
  let G := pathCompleteGraph (m' + 1) (k' + 1)
  have hL : G.Reachable (Sum.inl (Fin.last m')) (Sum.inr 0) :=
    Adj.reachable (by simp [G])
  have hL_all : ∀ i : Fin (m' + 1), G.Reachable (Sum.inl i) (Sum.inr 0) := by
    intro i
    obtain ⟨p⟩ := connected_pathGraph_add_one m' i (Fin.last m')
    let f : pathGraph (m' + 1) →g G := ⟨Sum.inl, fun h ↦ by simp [G, h]⟩
    exact (p.map f).reachable.trans hL
  have hR_all : ∀ j : Fin (k' + 1), G.Reachable (Sum.inr 0) (Sum.inr j) := by
    intro j
    obtain ⟨q⟩ := (connected_top (V := Fin (k' + 1))) 0 j
    let f : (⊤ : SimpleGraph (Fin (k' + 1))) →g G :=
      ⟨Sum.inr, fun {a b} h ↦ by simp only [G, pathCompleteGraph_adj_inr_inr]; exact h⟩
    exact (q.map f).reachable
  refine Connected.mk (fun x y ↦ ?_)
  have hx : G.Reachable x (Sum.inr 0) := by
    rcases x with i | j
    · exact hL_all i
    · exact (hR_all j).symm
  have hy : G.Reachable (Sum.inr 0) y := by
    rcases y with i | j
    · exact (hL_all i).symm
    · exact hR_all j
  exact hx.trans hy

/-- For `2 ≤ k`, `pathCompleteGraph m k` is `k`-colorable. -/
theorem colorable_pathCompleteGraph (m : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (pathCompleteGraph m k).Colorable k := by
  refine ⟨Coloring.mk (Sum.elim
    (fun i : Fin m ↦ if (m - i.val) % 2 = 1 then ⟨1, by omega⟩ else ⟨0, by omega⟩)
    (fun j : Fin k ↦ j)) fun {x y} hxy ↦ ?_⟩
  rcases x with i | i <;> rcases y with j | j
  · simp only [Sum.elim_inl]
    rw [pathCompleteGraph_adj_inl_inl, pathGraph_adj] at hxy
    have hi : i.val < m := i.isLt
    have hj : j.val < m := j.isLt
    have hpar : (m - i.val) % 2 ≠ (m - j.val) % 2 := by omega
    split_ifs with h1 h2
    · exact absurd (h1.trans h2.symm) hpar
    · exact Fin.ne_of_val_ne (by simp)
    · exact Fin.ne_of_val_ne (by simp)
    · exfalso; omega
  · simp only [Sum.elim_inl, Sum.elim_inr]
    rw [pathCompleteGraph_adj_inl_inr] at hxy
    rcases hxy with ⟨hi, hj⟩
    have h1 : (m - i.val) % 2 = 1 := by omega
    simp only [h1, ↓reduceIte]
    exact Fin.ne_of_val_ne (by dsimp; omega)
  · simp only [Sum.elim_inr, Sum.elim_inl]
    rw [pathCompleteGraph_adj_inr_inl] at hxy
    rcases hxy with ⟨hj, hi⟩
    have h1 : (m - j.val) % 2 = 1 := by omega
    simp only [h1, ↓reduceIte]
    exact Fin.ne_of_val_ne (by dsimp; omega)
  · simp only [Sum.elim_inr]
    rw [pathCompleteGraph_adj_inr_inr] at hxy
    exact hxy

/-- For `2 ≤ k`, the chromatic number of `pathCompleteGraph m k` is `k`. -/
theorem chromaticNumber_pathCompleteGraph (m : ℕ) {k : ℕ} (hk : 2 ≤ k) :
    (pathCompleteGraph m k).chromaticNumber = k := by
  refine le_antisymm (colorable_pathCompleteGraph m hk).chromaticNumber_le ?_
  have hpair : Pairwise fun i j : Fin k ↦
      (pathCompleteGraph m k).Adj (Sum.inr i) (Sum.inr j) := by
    intro i j hij
    rw [pathCompleteGraph_adj_inr_inr]
    exact hij
  exact le_chromaticNumber_of_pairwise_adj (by simp) Sum.inr hpair

private def pathCompleteRank (m : ℕ) {k : ℕ} : Fin m ⊕ Fin k → ℕ
  | Sum.inl i => i.val
  | Sum.inr j => if j.val = 0 then m else m + 1

private lemma pathCompleteRank_le_add_one {m k : ℕ} {x y : Fin m ⊕ Fin k}
    (h : (pathCompleteGraph m k).Adj x y) :
    pathCompleteRank m y ≤ pathCompleteRank m x + 1 := by
  rcases x with i | i <;> rcases y with j | j
  · rw [pathCompleteGraph_adj_inl_inl, pathGraph_adj] at h
    simp only [pathCompleteRank]; omega
  · rw [pathCompleteGraph_adj_inl_inr] at h
    simp only [pathCompleteRank, h.2, ↓reduceIte]; omega
  · rw [pathCompleteGraph_adj_inr_inl] at h
    simp only [pathCompleteRank, h.2, ↓reduceIte]; omega
  · simp only [pathCompleteRank]; split_ifs <;> omega

private lemma pathCompleteRank_le_add_length {m k : ℕ} {x y : Fin m ⊕ Fin k}
    (p : (pathCompleteGraph m k).Walk x y) :
    pathCompleteRank m y ≤ pathCompleteRank m x + p.length := by
  induction p with
  | nil => simp
  | cons h _ ih =>
    have h1 := pathCompleteRank_le_add_one h
    rw [Walk.length_cons]
    omega

/-- Sharpness of the distance bound `k - 1` for `k`-colorable graphs: for every `k ≥ 3` and
`m ≥ k - 2`, `pathCompleteGraph m k` has no distance-`(k - 2)` fall `k`-coloring. -/
theorem not_distFallColorable_pathCompleteGraph {m k : ℕ} (hk : 3 ≤ k) (hm : k - 2 ≤ m) :
    ¬ DistFallColorable (pathCompleteGraph m k) (k - 2) k := by
  simp only [distFallColorable_iff, isDistFallColoring_iff]
  rintro ⟨c, hc⟩
  have hm1 : 1 ≤ m := by omega
  let v₀ : Fin m ⊕ Fin k := Sum.inl ⟨0, by omega⟩
  let f : Fin (k - 1) → Fin m ⊕ Fin k := fun t ↦
    if h : t.val < m then Sum.inl ⟨t.val, h⟩ else Sum.inr ⟨0, by omega⟩
  let S : Finset (Fin m ⊕ Fin k) := Finset.univ.image f
  have hsub : (Finset.univ : Finset (Fin k)) ⊆ S.image c := by
    intro a _
    obtain ⟨u, rfl, hed⟩ := hc v₀ a
    refine Finset.mem_image.mpr ⟨u, ?_, rfl⟩
    have hne : (pathCompleteGraph m k).edist v₀ u ≠ ⊤ :=
      ne_top_of_le_ne_top (ENat.natCast_ne_top _) hed
    obtain ⟨p, hp⟩ := exists_walk_of_edist_ne_top hne
    have hlen : p.length ≤ k - 2 := by
      have hcast : (p.length : ℕ∞) ≤ ((k - 2 : ℕ) : ℕ∞) := hp ▸ hed
      exact Nat.cast_le.mp hcast
    have hrank := pathCompleteRank_le_add_length p
    have hv₀_rank : pathCompleteRank m v₀ = 0 := rfl
    rw [hv₀_rank, zero_add] at hrank
    have hurank : pathCompleteRank m u ≤ k - 2 := hrank.trans hlen
    refine Finset.mem_image.mpr ?_
    rcases u with i | j
    · refine ⟨⟨i.val, by simp [pathCompleteRank] at hurank; omega⟩, Finset.mem_univ _, ?_⟩
      simp [f, i.isLt]
    · simp only [pathCompleteRank] at hurank
      split_ifs at hurank with hj0
      · refine ⟨⟨m, by omega⟩, Finset.mem_univ _, ?_⟩
        have hj_eq : j = ⟨0, by omega⟩ := Fin.ext hj0
        simp [f, hj_eq]
      · exfalso; omega
  have hcard_le : Fintype.card (Fin k) ≤ Fintype.card (Fin (k - 1)) := by
    calc Fintype.card (Fin k) = (Finset.univ : Finset (Fin k)).card := Finset.card_univ.symm
      _ ≤ (S.image c).card := Finset.card_le_card hsub
      _ ≤ S.card := Finset.card_image_le
      _ ≤ (Finset.univ : Finset (Fin (k - 1))).card := Finset.card_image_le
      _ = Fintype.card (Fin (k - 1)) := Finset.card_univ
  simp only [Fintype.card_fin] at hcard_le
  omega

/-- Concrete `k = 4` sharpness witness: `pathCompleteGraph 2 4` is connected, `4`-chromatic,
has order `6 ≥ 4`, and admits no distance-`2` fall `4`-coloring. -/
theorem not_distFallColorable_two_four_pathCompleteGraph :
    (pathCompleteGraph 2 4).Connected ∧
      (pathCompleteGraph 2 4).chromaticNumber = 4 ∧
      ¬ DistFallColorable (pathCompleteGraph 2 4) 2 4 :=
  ⟨connected_pathCompleteGraph (by decide) (by decide),
    chromaticNumber_pathCompleteGraph 2 (by decide),
    not_distFallColorable_pathCompleteGraph (k := 4) (m := 2) (by decide) (by decide)⟩

/-- Positive witness complementing `not_distFallColorable_two_four_pathCompleteGraph`:
`pathCompleteGraph 2 4` admits a distance-`3` fall `4`-coloring via `Sum.inl 0 ↦ 2`,
`Sum.inl 1 ↦ 1`, and `Sum.inr j ↦ j`. -/
theorem distFallColorable_three_four_pathCompleteGraph :
    DistFallColorable (pathCompleteGraph 2 4) 3 4 := by
  let col : Fin 2 ⊕ Fin 4 → Fin 4 :=
    Sum.elim (fun i : Fin 2 ↦ if i = 0 then 2 else 1) (fun j : Fin 4 ↦ j)
  let c : (pathCompleteGraph 2 4).Coloring (Fin 4) :=
    Coloring.mk col fun {x y} hxy ↦ by
      rcases x with i | i <;> rcases y with j | j
      · rw [pathCompleteGraph_adj_inl_inl, pathGraph_adj] at hxy
        fin_cases i <;> fin_cases j <;> simp_all [col]
      · rw [pathCompleteGraph_adj_inl_inr] at hxy
        fin_cases i <;> simp_all [col]
      · rw [pathCompleteGraph_adj_inr_inl] at hxy
        fin_cases j <;> simp_all [col]
      · rw [pathCompleteGraph_adj_inr_inr] at hxy
        exact hxy
  have h01 : (pathCompleteGraph 2 4).Adj (Sum.inl 0) (Sum.inl 1) := by
    simp [pathGraph_adj]
  have h10 : (pathCompleteGraph 2 4).Adj (Sum.inl 1) (Sum.inr 0) := by simp
  have hrr : ∀ j a : Fin 4, (pathCompleteGraph 2 4).edist (Sum.inr j) (Sum.inr a) ≤ 1 := by
    intro j a
    by_cases hja : j = a
    · subst hja; simp
    · exact (edist_eq_one_iff_adj.mpr (by simp [hja])).le
  have h1r : ∀ a : Fin 4, (pathCompleteGraph 2 4).edist (Sum.inl 1) (Sum.inr a) ≤ 2 := by
    intro a
    calc (pathCompleteGraph 2 4).edist (Sum.inl 1) (Sum.inr a)
        ≤ (pathCompleteGraph 2 4).edist (Sum.inl 1) (Sum.inr 0) +
            (pathCompleteGraph 2 4).edist (Sum.inr 0) (Sum.inr a) := SimpleGraph.edist_triangle
      _ ≤ 1 + 1 := add_le_add (edist_eq_one_iff_adj.mpr h10).le (hrr 0 a)
      _ = 2 := by norm_num
  have h0r : ∀ a : Fin 4, (pathCompleteGraph 2 4).edist (Sum.inl 0) (Sum.inr a) ≤ 3 := by
    intro a
    calc (pathCompleteGraph 2 4).edist (Sum.inl 0) (Sum.inr a)
        ≤ (pathCompleteGraph 2 4).edist (Sum.inl 0) (Sum.inl 1) +
            (pathCompleteGraph 2 4).edist (Sum.inl 1) (Sum.inr a) := SimpleGraph.edist_triangle
      _ ≤ 1 + 2 := add_le_add (edist_eq_one_iff_adj.mpr h01).le (h1r a)
      _ = 3 := by norm_num
  refine distFallColorable_iff.mpr ⟨c, isDistFallColoring_iff.mpr fun v a ↦ ⟨Sum.inr a, rfl, ?_⟩⟩
  rcases v with i | j
  · fin_cases i
    · exact h0r a
    · exact (h1r a).trans (by norm_num)
  · exact (hrr j a).trans (by norm_num)

end PathCompleteSharpness

end Papers.arxiv_2508_21232
