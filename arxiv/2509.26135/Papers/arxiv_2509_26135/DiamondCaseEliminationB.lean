module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Maciej Demianowicz, "Progress in the study
   of the (non)existence of genuinely unextendible product bases", arXiv:2509.26135 (v3),
   https://arxiv.org/abs/2509.26135, DOI: https://doi.org/10.1007/s11128-026-05072-w. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_26135.DiamondCaseElimination

/-!
# Case 3(B) Remaining-6 Disjoint Cut Elimination (`|S₆ ∩ S_y| = 0, 1, 2`)

Eliminates Case 3(B) of the connected 13-vertex 4-regular `O_3`-free diamond analysis:
a 6-vertex remainder `R` receiving two edges from `p₆` (adjacent to `v₁`) and two edges
from `y` (`v₁ ≁ y`, `v₁ ≁ R`, `v₂ ≁ R`, `v₂ ~ y`, `v₂ ≁ p₆`) cannot avoid `{C_4, H_5, K_5}`.

## Main declarations

* `Papers.arxiv_2509_26135.case3b_disjoint_impossible`
* `Papers.arxiv_2509_26135.case3b_cut_impossible`

## Source correspondence

* Section III.C.2, Table 1 of `GUPB-forbidden-induced-arXiv-v2.tex`
  (`arXiv:2509.26135v3`).
-/

@[expose] public section

namespace Papers.arxiv_2509_26135

open Finset SimpleGraph

private lemma mem_of_card_sdiff_four {V : Type*} [DecidableEq V] {R : Finset V}
    (hR : R.card = 6) {a b c d : V} (ha : a ∈ R) (hb : b ∈ R) (hc : c ∈ R) (hd : d ∈ R)
    (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d) (hcd : c ≠ d) :
    ∃ w₁ w₂, w₁ ∈ R ∧ w₂ ∈ R ∧ w₁ ≠ a ∧ w₁ ≠ b ∧ w₁ ≠ c ∧ w₁ ≠ d ∧
      w₂ ≠ a ∧ w₂ ≠ b ∧ w₂ ≠ c ∧ w₂ ≠ d ∧ w₁ ≠ w₂ ∧
      R = {a, b, c, d, w₁, w₂} := by
  let S : Finset V := R \ {a, b, c, d}
  have hsub : ({a, b, c, d} : Finset V) ⊆ R := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ha
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hb
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hc
        · rw [Finset.mem_singleton.mp hz]; exact hd
  have h4 : ({a, b, c, d} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  have hS : S.card = 2 := by
    dsimp only [S]; rw [Finset.card_sdiff_of_subset hsub, h4, hR]
  obtain ⟨w₁, w₂, hw12, hS_eq⟩ := Finset.card_eq_two.mp hS
  have hw1S : w₁ ∈ S := hS_eq ▸ by simp
  have hw2S : w₂ ∈ S := hS_eq ▸ by simp
  have hw1R : w₁ ∈ R := (Finset.mem_sdiff.mp hw1S).1
  have hw2R : w₂ ∈ R := (Finset.mem_sdiff.mp hw2S).1
  have hw1n : w₁ ≠ a ∧ w₁ ≠ b ∧ w₁ ≠ c ∧ w₁ ≠ d := by
    simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using (Finset.mem_sdiff.mp hw1S).2
  have hw2n : w₂ ≠ a ∧ w₂ ≠ b ∧ w₂ ≠ c ∧ w₂ ≠ d := by
    simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using (Finset.mem_sdiff.mp hw2S).2
  refine ⟨w₁, w₂, hw1R, hw2R, hw1n.1, hw1n.2.1, hw1n.2.2.1, hw1n.2.2.2,
    hw2n.1, hw2n.2.1, hw2n.2.2.1, hw2n.2.2.2, hw12, ?_⟩
  symm
  apply Finset.eq_of_subset_of_card_le
  · intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz
    · exact ha
    · rcases Finset.mem_insert.mp hz with rfl | hz
      · exact hb
      · rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hc
        · rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hd
          · rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hw1R
            · rw [Finset.mem_singleton.mp hz]; exact hw2R
  · have hc5 : ({b, c, d, w₁, w₂} : Finset V).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hbc, hbd, hw1n.2.1.symm, hw2n.2.1.symm]),
        Finset.card_insert_of_notMem (by simp [hcd, hw1n.2.2.1.symm, hw2n.2.2.1.symm]),
        Finset.card_insert_of_notMem (by simp [hw1n.2.2.2.symm, hw2n.2.2.2.symm]),
        Finset.card_pair hw12]
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had, hw1n.1.symm, hw2n.1.symm]),
      hc5, hR]

private lemma kill_house_bwx {V : Type*} {G : SimpleGraph V} (ho3 : IsO3Free G)
    {R : Finset V} (p x' x'' w' y' : V)
    (hpR : p ∉ R) (hx'R : x' ∈ R) (hx''R : x'' ∈ R) (hw'R : w' ∈ R) (hy'R : y' ∈ R)
    (hx'x'' : x' ≠ x'') (hx'w' : x' ≠ w') (hx'y' : x' ≠ y')
    (hx''w' : x'' ≠ w') (hx''y' : x'' ≠ y') (hw'y' : w' ≠ y')
    (hx'x''_adj : G.Adj x' x'') (hpx' : G.Adj p x') (hpx'' : G.Adj p x'')
    (hnpw' : ¬ G.Adj p w') (hnpy' : ¬ G.Adj p y')
    (hx'w'_adj : G.Adj x' w') (hnx''w' : ¬ G.Adj x'' w')
    (hw'y'_adj : G.Adj w' y') (hx''y'_adj : G.Adj x'' y') (hnx'y' : ¬ G.Adj x' y') : False :=
  @diamond_no_house V G ho3 x' x'' p w' y' hx'x'' (fun h ↦ hpR (h ▸ hx'R)) hx'w' hx'y'
    (fun h ↦ hpR (h ▸ hx''R)) hx''w' hx''y' (fun h ↦ hpR (h.symm ▸ hw'R))
    (fun h ↦ hpR (h.symm ▸ hy'R)) hw'y'
    hx'x''_adj hpx'.symm hx'w'_adj hpx''.symm hx''y'_adj hw'y'_adj
    hnx'y' hnx''w' hnpw' hnpy'

private lemma kill_adj_pair_side {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ho3 : IsO3Free G) {R : Finset V} (hR : R.card = 6)
    {v p q x₁ x₂ y₁ y₂ w₁ w₂ : V}
    (hvR : v ∉ R) (hpR : p ∉ R) (hvp : G.Adj v p) (hv_nR : ∀ r ∈ R, ¬ G.Adj v r)
    (hx1R : x₁ ∈ R) (hx2R : x₂ ∈ R) (hy1R : y₁ ∈ R) (hy2R : y₂ ∈ R)
    (hw1R : w₁ ∈ R) (hw2R : w₂ ∈ R)
    (hx12 : x₁ ≠ x₂) (hy12 : y₁ ≠ y₂) (hw12 : w₁ ≠ w₂)
    (hx1y1 : x₁ ≠ y₁) (hx1y2 : x₁ ≠ y₂) (hx2y1 : x₂ ≠ y₁) (hx2y2 : x₂ ≠ y₂)
    (hw1x1 : w₁ ≠ x₁) (hw1x2 : w₁ ≠ x₂) (hw1y1 : w₁ ≠ y₁) (hw1y2 : w₁ ≠ y₂)
    (hw2x1 : w₂ ≠ x₁) (hw2x2 : w₂ ≠ x₂) (hw2y1 : w₂ ≠ y₁) (hw2y2 : w₂ ≠ y₂)
    (hp_R : ∀ r ∈ R, G.Adj p r ↔ r = x₁ ∨ r = x₂)
    (hq_R : ∀ r ∈ R, G.Adj q r ↔ r = y₁ ∨ r = y₂)
    (hdeg_R : ∀ r ∈ R, (G.neighborFinset r ∩ R).card =
      4 - (if G.Adj p r then 1 else 0) - (if G.Adj q r then 1 else 0))
    (hx12_adj : G.Adj x₁ x₂) : False := by
  have hx1_p : x₁ ≠ p := fun h ↦ hpR (h ▸ hx1R)
  have hx2_p : x₂ ≠ p := fun h ↦ hpR (h ▸ hx2R)
  have hx1_v : x₁ ≠ v := fun h ↦ hvR (h ▸ hx1R)
  have hx2_v : x₂ ≠ v := fun h ↦ hvR (h ▸ hx2R)
  have hpx1 : G.Adj p x₁ := (hp_R x₁ hx1R).mpr (Or.inl rfl)
  have hpx2 : G.Adj p x₂ := (hp_R x₂ hx2R).mpr (Or.inr rfl)
  have hnot_both : ∀ r ∈ R, r ≠ x₁ → r ≠ x₂ → ¬ (G.Adj r x₁ ∧ G.Adj r x₂) :=
    fun r hr hrx1 hrx2 ⟨hr1, hr2⟩ ↦ by
      have hrp : r ≠ p := fun h ↦ hpR (h ▸ hr)
      have hrv : r ≠ v := fun h ↦ hvR (h ▸ hr)
      have hpnr : ¬ G.Adj p r := (hp_R r hr).not.mpr fun h ↦ h.elim hrx1 hrx2
      exact @diamond_no_kite V G ho3 x₁ x₂ p r v hx12 hx1_p hrx1.symm hx1_v
        hx2_p hrx2.symm hx2_v hrp.symm hvp.ne.symm hrv
        hx12_adj hpx1.symm hr1.symm hpx2.symm hr2.symm hvp.symm
        hpnr (fun h ↦ hv_nR x₁ hx1R h.symm) (fun h ↦ hv_nR x₂ hx2R h.symm)
        (fun h ↦ hv_nR r hr h.symm)
  have hdw1 : (G.neighborFinset w₁ ∩ R).card = 4 := by
    have h1 : ¬ G.Adj p w₁ := (hp_R w₁ hw1R).not.mpr fun h ↦ h.elim hw1x1 hw1x2
    have h2 : ¬ G.Adj q w₁ := (hq_R w₁ hw1R).not.mpr fun h ↦ h.elim hw1y1 hw1y2
    have hd := hdeg_R w₁ hw1R; simp only [h1, h2, ite_false] at hd; exact hd
  have hdw2 : (G.neighborFinset w₂ ∩ R).card = 4 := by
    have h1 : ¬ G.Adj p w₂ := (hp_R w₂ hw2R).not.mpr fun h ↦ h.elim hw2x1 hw2x2
    have h2 : ¬ G.Adj q w₂ := (hq_R w₂ hw2R).not.mpr fun h ↦ h.elim hw2y1 hw2y2
    have hd := hdeg_R w₂ hw2R; simp only [h1, h2, ite_false] at hd; exact hd
  have hw1_hit_w2 : G.Adj w₁ w₂ := by
    rcases not_and_or.mp (hnot_both w₁ hw1R hw1x1 hw1x2) with hn1 | hn2
    · exact miss_le_one_all hR hw1R hdw1 hx1R hw1x1.symm hn1 hw2R hw12.symm hw2x1
    · exact miss_le_one_all hR hw1R hdw1 hx2R hw1x2.symm hn2 hw2R hw12.symm hw2x2
  have hw_hit_y : ∀ {w : V}, w ∈ R → w ≠ x₁ → w ≠ x₂ → w ≠ y₁ → w ≠ y₂ →
      (G.neighborFinset w ∩ R).card = 4 → G.Adj w y₁ ∧ G.Adj w y₂ := by
    intro w hwR hwx1 hwx2 hwy1 hwy2 hdw
    rcases not_and_or.mp (hnot_both w hwR hwx1 hwx2) with hn1 | hn2
    · exact ⟨miss_le_one_all hR hwR hdw hx1R hwx1.symm hn1 hy1R hwy1.symm hx1y1.symm,
        miss_le_one_all hR hwR hdw hx1R hwx1.symm hn1 hy2R hwy2.symm hx1y2.symm⟩
    · exact ⟨miss_le_one_all hR hwR hdw hx2R hwx2.symm hn2 hy1R hwy1.symm hx2y1.symm,
        miss_le_one_all hR hwR hdw hx2R hwx2.symm hn2 hy2R hwy2.symm hx2y2.symm⟩
  obtain ⟨hw1y1_a, hw1y2_a⟩ := hw_hit_y hw1R hw1x1 hw1x2 hw1y1 hw1y2 hdw1
  obtain ⟨hw2y1_a, hw2y2_a⟩ := hw_hit_y hw2R hw2x1 hw2x2 hw2y1 hw2y2 hdw2
  by_cases hy12_adj : G.Adj y₁ y₂
  · exact @diamond_no_c4 V G ho3 w₁ w₂ y₁ y₂ hw12 hw1y1_a.ne hw1y2_a.ne hw2y1_a.ne hw2y2_a.ne hy12
      hw1_hit_w2 hw1y1_a hw1y2_a hw2y1_a hw2y2_a hy12_adj
  · have hw1_hit_x : G.Adj w₁ x₁ ∨ G.Adj w₁ x₂ :=
      miss_le_one_or hR hw1R hdw1 hx1R hx2R hw1x1.symm hw1x2.symm hx12
    have hw2_hit_x : G.Adj w₂ x₁ ∨ G.Adj w₂ x₂ :=
      miss_le_one_or hR hw2R hdw2 hx1R hx2R hw2x1.symm hw2x2.symm hx12
    have hdy1 : (G.neighborFinset y₁ ∩ R).card = 3 := by
      have h1 : ¬ G.Adj p y₁ := (hp_R y₁ hy1R).not.mpr fun h ↦ h.elim hx1y1.symm hx2y1.symm
      have h2 := (hq_R y₁ hy1R).mpr (Or.inl rfl)
      have hd := hdeg_R y₁ hy1R; simp only [h1, h2, ite_false, ite_true] at hd; exact hd
    have hdx1 : (G.neighborFinset x₁ ∩ R).card = 3 := by
      have h1 := (hp_R x₁ hx1R).mpr (Or.inl rfl)
      have h2 : ¬ G.Adj q x₁ := (hq_R x₁ hx1R).not.mpr fun h ↦ h.elim hx1y1 hx1y2
      have hd := hdeg_R x₁ hx1R; simp only [h1, h2, ite_true, ite_false] at hd; exact hd
    have hdx2 : (G.neighborFinset x₂ ∩ R).card = 3 := by
      have h1 := (hp_R x₂ hx2R).mpr (Or.inr rfl)
      have h2 : ¬ G.Adj q x₂ := (hq_R x₂ hx2R).not.mpr fun h ↦ h.elim hx2y1 hx2y2
      have hd := hdeg_R x₂ hx2R; simp only [h1, h2, ite_true, ite_false] at hd; exact hd
    have hy1_hit_x : G.Adj y₁ x₁ ∨ G.Adj y₁ x₂ := by
      have h3 := miss_le_two_of_deg3 hR hy1R hdy1 hx1R hx2R hy2R hx1y1 hx2y1 hy12.symm
        hx12 hx1y2 hx2y2
      exact (or_assoc.mpr h3).resolve_right hy12_adj
    have kill_same : ∀ {x' x'' : V}, x' ∈ R → x'' ∈ R → x' ≠ x'' →
        x' ≠ w₁ → x' ≠ w₂ → x'' ≠ w₁ → x'' ≠ w₂ → x' ≠ y₁ → x'' ≠ y₁ →
        G.Adj x' x'' → G.Adj p x' → G.Adj p x'' →
        ¬ (G.Adj w₁ x' ∧ G.Adj w₁ x'') → ¬ (G.Adj w₂ x' ∧ G.Adj w₂ x'') →
        ¬ (G.Adj y₁ x' ∧ G.Adj y₁ x'') → (G.neighborFinset x'' ∩ R).card = 3 →
        G.Adj w₁ x' → G.Adj w₂ x' → False := by
      intro x' x'' hx'R hx''R hx'x'' hx'w1 hx'w2 hx''w1 hx''w2 hx'y1 hx''y1
        hxx_adj hpx' hpx'' hn1 hn2 hny1 hdx'' hw1x' hw2x'
      have hnx''w1 : ¬ G.Adj x'' w₁ := fun h ↦ hn1 ⟨hw1x', h.symm⟩
      have hnx''w2 : ¬ G.Adj x'' w₂ := fun h ↦ hn2 ⟨hw2x', h.symm⟩
      have hx''y1_a : G.Adj x'' y₁ :=
        ((miss_le_two_of_deg3 hR hx''R hdx'' hw1R hw2R hy1R hx''w1.symm hx''w2.symm hx''y1.symm
          hw12 hw1y1_a.ne hw2y1_a.ne).resolve_left hnx''w1).resolve_left hnx''w2
      have hy1nx' : ¬ G.Adj x' y₁ := fun h ↦ hny1 ⟨h.symm, hx''y1_a.symm⟩
      have hnpw1 : ¬ G.Adj p w₁ := (hp_R w₁ hw1R).not.mpr fun h ↦ h.elim hw1x1 hw1x2
      have hnpy1 : ¬ G.Adj p y₁ := (hp_R y₁ hy1R).not.mpr fun h ↦ h.elim hx1y1.symm hx2y1.symm
      exact kill_house_bwx ho3 p x' x'' w₁ y₁ hpR hx'R hx''R hw1R hy1R
        hx'x'' hx'w1 hx'y1 hx''w1 hx''y1 hw1y1_a.ne
        hxx_adj hpx' hpx'' hnpw1 hnpy1 hw1x'.symm hnx''w1 hw1y1_a hx''y1_a hy1nx'
    have kill_diff_1 : ∀ {y' w'' : V}, y' ∈ R → w'' ∈ R →
        y' ≠ x₁ → y' ≠ x₂ → w'' ≠ x₁ → w'' ≠ x₂ → y' ≠ w'' →
        ¬ G.Adj p y' → ¬ G.Adj p w'' →
        ¬ G.Adj w'' x₁ → G.Adj w'' x₂ → G.Adj y' x₁ → G.Adj y' w'' →
        ¬ G.Adj y' x₂ → False := by
      intro y' w'' hy'R hw''R hy'x1 hy'x2 hw''x1 hw''x2 hy'w''
        hnpy' hnpw'' hnw''x1 hw''x2_a hy'x1_a hy'w''_a hny'x2
      exact kill_house_bwx ho3 p x₁ x₂ y' w'' hpR hx1R hx2R hy'R hw''R
        hx12 hy'x1.symm hw''x1.symm hy'x2.symm hw''x2.symm hy'w''
        hx12_adj hpx1 hpx2 hnpy' hnpw'' hy'x1_a.symm (fun h ↦ hny'x2 h.symm)
        hy'w''_a hw''x2_a.symm (fun h ↦ hnw''x1 h.symm)
    have hnw1 : ¬ (G.Adj w₁ x₁ ∧ G.Adj w₁ x₂) := hnot_both w₁ hw1R hw1x1 hw1x2
    have hnw2 : ¬ (G.Adj w₂ x₁ ∧ G.Adj w₂ x₂) := hnot_both w₂ hw2R hw2x1 hw2x2
    have hny1 : ¬ (G.Adj y₁ x₁ ∧ G.Adj y₁ x₂) := hnot_both y₁ hy1R hx1y1.symm hx2y1.symm
    have hnpw1 : ¬ G.Adj p w₁ := (hp_R w₁ hw1R).not.mpr fun h ↦ h.elim hw1x1 hw1x2
    have hnpw2 : ¬ G.Adj p w₂ := (hp_R w₂ hw2R).not.mpr fun h ↦ h.elim hw2x1 hw2x2
    have hnpy1 : ¬ G.Adj p y₁ := (hp_R y₁ hy1R).not.mpr fun h ↦ h.elim hx1y1.symm hx2y1.symm
    rcases hw1_hit_x with hw1x1' | hw1x2' <;> rcases hw2_hit_x with hw2x1' | hw2x2'
    · exact kill_same hx1R hx2R hx12 hw1x1.symm hw2x1.symm hw1x2.symm hw2x2.symm
        hx1y1 hx2y1 hx12_adj hpx1 hpx2 hnw1 hnw2 hny1 hdx2 hw1x1' hw2x1'
    · have hnw2x1 : ¬ G.Adj w₂ x₁ := fun h ↦ hnw2 ⟨h, hw2x2'⟩
      rcases hy1_hit_x with hy1x1 | hy1x2
      · have hny1x2 : ¬ G.Adj y₁ x₂ := fun h ↦ hny1 ⟨hy1x1, h⟩
        exact kill_diff_1 hy1R hw2R hx1y1.symm hx2y1.symm hw2x1 hw2x2 hw2y1.symm
          hnpy1 hnpw2 hnw2x1 hw2x2' hy1x1 hw2y1_a.symm hny1x2
      · have hny1x1 : ¬ G.Adj y₁ x₁ := fun h ↦ hny1 ⟨h, hy1x2⟩
        have hnw1x2 : ¬ G.Adj w₁ x₂ := fun h ↦ hnw1 ⟨hw1x1', h⟩
        exact kill_house_bwx ho3 p x₂ x₁ y₁ w₁ hpR hx2R hx1R hy1R hw1R
          hx12.symm hx2y1 hw1x2.symm hx1y1 hw1x1.symm hw1y1.symm
          hx12_adj.symm hpx2 hpx1 hnpy1 hnpw1 hy1x2.symm (fun h ↦ hny1x1 h.symm)
          hw1y1_a.symm hw1x1'.symm (fun h ↦ hnw1x2 h.symm)
    · have hnw1x1 : ¬ G.Adj w₁ x₁ := fun h ↦ hnw1 ⟨h, hw1x2'⟩
      rcases hy1_hit_x with hy1x1 | hy1x2
      · have hny1x2 : ¬ G.Adj y₁ x₂ := fun h ↦ hny1 ⟨hy1x1, h⟩
        exact kill_diff_1 hy1R hw1R hx1y1.symm hx2y1.symm hw1x1 hw1x2 hw1y1.symm
          hnpy1 hnpw1 hnw1x1 hw1x2' hy1x1 hw1y1_a.symm hny1x2
      · have hny1x1 : ¬ G.Adj y₁ x₁ := fun h ↦ hny1 ⟨h, hy1x2⟩
        have hnw2x2 : ¬ G.Adj w₂ x₂ := fun h ↦ hnw2 ⟨hw2x1', h⟩
        exact kill_house_bwx ho3 p x₂ x₁ y₁ w₂ hpR hx2R hx1R hy1R hw2R
          hx12.symm hx2y1 hw2x2.symm hx1y1 hw2x1.symm hw2y1.symm
          hx12_adj.symm hpx2 hpx1 hnpy1 hnpw2 hy1x2.symm (fun h ↦ hny1x1 h.symm)
          hw2y1_a.symm hw2x1'.symm (fun h ↦ hnw2x2 h.symm)
    · exact kill_same hx2R hx1R hx12.symm hw1x2.symm hw2x2.symm hw1x1.symm hw2x1.symm
        hx2y1 hx1y1 hx12_adj.symm hpx2 hpx1
        (fun h ↦ hnw1 ⟨h.2, h.1⟩) (fun h ↦ hnw2 ⟨h.2, h.1⟩) (fun h ↦ hny1 ⟨h.2, h.1⟩)
        hdx1 hw1x2' hw2x2'

private lemma kill_neither_pair_adj {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (ho3 : IsO3Free G) {R : Finset V} (hR : R.card = 6)
    {p y b₁ b₂ c₁ c₂ w₁ w₂ : V}
    (hpR : p ∉ R) (hb1R : b₁ ∈ R) (hb2R : b₂ ∈ R) (hc1R : c₁ ∈ R) (hc2R : c₂ ∈ R)
    (hw1R : w₁ ∈ R) (hw2R : w₂ ∈ R)
    (hb12 : b₁ ≠ b₂) (hc12 : c₁ ≠ c₂) (hw12 : w₁ ≠ w₂)
    (hb1c1 : b₁ ≠ c₁) (hb1c2 : b₁ ≠ c₂) (hb2c1 : b₂ ≠ c₁) (hb2c2 : b₂ ≠ c₂)
    (hw1b1 : w₁ ≠ b₁) (hw1b2 : w₁ ≠ b₂) (hw1c1 : w₁ ≠ c₁) (hw1c2 : w₁ ≠ c₂)
    (hw2b1 : w₂ ≠ b₁) (hw2b2 : w₂ ≠ b₂) (hw2c1 : w₂ ≠ c₁) (hw2c2 : w₂ ≠ c₂)
    (hp_R : ∀ r ∈ R, G.Adj p r ↔ r = b₁ ∨ r = b₂)
    (hy_R : ∀ r ∈ R, G.Adj y r ↔ r = c₁ ∨ r = c₂)
    (hdeg_R : ∀ r ∈ R, (G.neighborFinset r ∩ R).card =
      4 - (if G.Adj p r then 1 else 0) - (if G.Adj y r then 1 else 0))
    (hnb12 : ¬ G.Adj b₁ b₂) (hnc12 : ¬ G.Adj c₁ c₂) : False := by
  have hpb1 : G.Adj p b₁ := (hp_R b₁ hb1R).mpr (Or.inl rfl)
  have hpb2 : G.Adj p b₂ := (hp_R b₂ hb2R).mpr (Or.inr rfl)
  have hdb1 : (G.neighborFinset b₁ ∩ R).card = 3 := by
    have h1 := (hp_R b₁ hb1R).mpr (Or.inl rfl)
    have h2 : ¬ G.Adj y b₁ := (hy_R b₁ hb1R).not.mpr fun h ↦ h.elim hb1c1 hb1c2
    have hd := hdeg_R b₁ hb1R; simp only [h1, h2, ite_true, ite_false] at hd; exact hd
  have hdb2 : (G.neighborFinset b₂ ∩ R).card = 3 := by
    have h1 := (hp_R b₂ hb2R).mpr (Or.inr rfl)
    have h2 : ¬ G.Adj y b₂ := (hy_R b₂ hb2R).not.mpr fun h ↦ h.elim hb2c1 hb2c2
    have hd := hdeg_R b₂ hb2R; simp only [h1, h2, ite_true, ite_false] at hd; exact hd
  have hdc1 : (G.neighborFinset c₁ ∩ R).card = 3 := by
    have h1 : ¬ G.Adj p c₁ := (hp_R c₁ hc1R).not.mpr fun h ↦ h.elim hb1c1.symm hb2c1.symm
    have h2 := (hy_R c₁ hc1R).mpr (Or.inl rfl)
    have hd := hdeg_R c₁ hc1R; simp only [h1, h2, ite_false, ite_true] at hd; exact hd
  have hdc2 : (G.neighborFinset c₂ ∩ R).card = 3 := by
    have h1 : ¬ G.Adj p c₂ := (hp_R c₂ hc2R).not.mpr fun h ↦ h.elim hb1c2.symm hb2c2.symm
    have h2 := (hy_R c₂ hc2R).mpr (Or.inr rfl)
    have hd := hdeg_R c₂ hc2R; simp only [h1, h2, ite_false, ite_true] at hd; exact hd
  have hdw1 : (G.neighborFinset w₁ ∩ R).card = 4 := by
    have h1 : ¬ G.Adj p w₁ := (hp_R w₁ hw1R).not.mpr fun h ↦ h.elim hw1b1 hw1b2
    have h2 : ¬ G.Adj y w₁ := (hy_R w₁ hw1R).not.mpr fun h ↦ h.elim hw1c1 hw1c2
    have hd := hdeg_R w₁ hw1R; simp only [h1, h2, ite_false] at hd; exact hd
  have hdw2 : (G.neighborFinset w₂ ∩ R).card = 4 := by
    have h1 : ¬ G.Adj p w₂ := (hp_R w₂ hw2R).not.mpr fun h ↦ h.elim hw2b1 hw2b2
    have h2 : ¬ G.Adj y w₂ := (hy_R w₂ hw2R).not.mpr fun h ↦ h.elim hw2c1 hw2c2
    have hd := hdeg_R w₂ hw2R; simp only [h1, h2, ite_false] at hd; exact hd
  have kill_w_both_b : ∀ {w w' : V}, w ∈ R → w' ∈ R → w ≠ w' →
      w ≠ b₁ → w ≠ b₂ → w ≠ c₁ → w ≠ c₂ →
      w' ≠ b₁ → w' ≠ b₂ → w' ≠ c₁ → w' ≠ c₂ →
      (G.neighborFinset w ∩ R).card = 4 → (G.neighborFinset w' ∩ R).card = 4 →
      G.Adj w b₁ → G.Adj w b₂ → False := by
    intro w w' hwR hw'R hww' hwb1 hwb2 hwc1 hwc2 hw'b1 hw'b2 hw'c1 hw'c2 hdw hdw' hwb1_a hwb2_a
    have hw_c : G.Adj w c₁ ∨ G.Adj w c₂ :=
      miss_le_one_or hR hwR hdw hc1R hc2R hwc1.symm hwc2.symm hc12
    have hnpw : ¬ G.Adj p w := (hp_R w hwR).not.mpr fun h ↦ h.elim hwb1 hwb2
    have kill_wc : ∀ {c c' : V}, c ∈ R → c' ∈ R → c ≠ c' →
        c ≠ b₁ → c ≠ b₂ → c ≠ w → c ≠ w' →
        c' ≠ b₁ → c' ≠ b₂ → c' ≠ w → c' ≠ w' →
        (G.neighborFinset c ∩ R).card = 3 → (G.neighborFinset c' ∩ R).card = 3 →
        ¬ G.Adj p c → ¬ G.Adj c c' → G.Adj w c → False := by
      intro c c' hcR hc'R hcc' hcb1 hcb2 hcw hcw' hc'b1 hc'b2 hc'w hc'w' hdc hdc'
        hnpc hncc' hwc
      by_cases hcb1_a : G.Adj c b₁ <;> by_cases hcb2_a : G.Adj c b₂
      · have hncw' : ¬ G.Adj c w' := by
          intro hcw'a
          have hsub : ({b₁, b₂, w, w'} : Finset V) ⊆ G.neighborFinset c ∩ R := fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hcb1_a, hb1R⟩
            · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hcb2_a, hb2R⟩
            · exact Finset.mem_inter.mpr
                ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hwc.symm, hwR⟩
            · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hcw'a, hw'R⟩
          have h4_c : ({b₁, b₂, w, w'} : Finset V).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hb12, hwb1.symm, hw'b1.symm]),
              Finset.card_insert_of_notMem (by simp [hwb2.symm, hw'b2.symm]),
              Finset.card_pair hww']
          have hle := Finset.card_le_card hsub
          omega
        have hw'b1_a : G.Adj w' b₁ :=
          miss_le_one_all hR hw'R hdw' hcR hcw' (fun h ↦ hncw' h.symm) hb1R hw'b1.symm hcb1.symm
        have hw'b2_a : G.Adj w' b₂ :=
          miss_le_one_all hR hw'R hdw' hcR hcw' (fun h ↦ hncw' h.symm) hb2R hw'b2.symm hcb2.symm
        have hc'nb1 : ¬ G.Adj c' b₁ := fun h ↦ by
          have hsub : ({w, w', c, c'} : Finset V) ⊆ G.neighborFinset b₁ ∩ R := fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact Finset.mem_inter.mpr
                ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hwb1_a.symm, hwR⟩
            · exact Finset.mem_inter.mpr
                ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hw'b1_a.symm, hw'R⟩
            · exact Finset.mem_inter.mpr
                ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hcb1_a.symm, hcR⟩
            · exact Finset.mem_inter.mpr
                ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h.symm, hc'R⟩
          have h4_c : ({w, w', c, c'} : Finset V).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hww', hcw.symm, hc'w.symm]),
              Finset.card_insert_of_notMem (by simp [hcw'.symm, hc'w'.symm]),
              Finset.card_pair hcc']
          have hle := Finset.card_le_card hsub
          omega
        have hc'nb2 : ¬ G.Adj c' b₂ := fun h ↦ by
          have hsub : ({w, w', c, c'} : Finset V) ⊆ G.neighborFinset b₂ ∩ R := fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl | rfl
            · exact Finset.mem_inter.mpr
                ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hwb2_a.symm, hwR⟩
            · exact Finset.mem_inter.mpr
                ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hw'b2_a.symm, hw'R⟩
            · exact Finset.mem_inter.mpr
                ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hcb2_a.symm, hcR⟩
            · exact Finset.mem_inter.mpr
                ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h.symm, hc'R⟩
          have h4_c : ({w, w', c, c'} : Finset V).card = 4 := by
            rw [Finset.card_insert_of_notMem (by simp [hww', hcw.symm, hc'w.symm]),
              Finset.card_insert_of_notMem (by simp [hcw'.symm, hc'w'.symm]),
              Finset.card_pair hcc']
          have hle := Finset.card_le_card hsub
          omega
        have hR_6' : R = {b₁, b₂, c, c', w, w'} := by
          symm
          apply Finset.eq_of_subset_of_card_le
          · intro z hz
            rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hb1R
            · rcases Finset.mem_insert.mp hz with rfl | hz
              · exact hb2R
              · rcases Finset.mem_insert.mp hz with rfl | hz
                · exact hcR
                · rcases Finset.mem_insert.mp hz with rfl | hz
                  · exact hc'R
                  · rcases Finset.mem_insert.mp hz with rfl | hz
                    · exact hwR
                    · rw [Finset.mem_singleton.mp hz]; exact hw'R
          · have hc5 : ({b₂, c, c', w, w'} : Finset V).card = 5 := by
              rw [Finset.card_insert_of_notMem (by simp [hcb2.symm, hc'b2.symm, hwb2.symm,
                hw'b2.symm]), Finset.card_insert_of_notMem (by simp [hcc', hcw, hcw']),
                Finset.card_insert_of_notMem (by simp [hc'w, hc'w']), Finset.card_pair hww']
            rw [Finset.card_insert_of_notMem (by simp [hb12, hcb1.symm, hc'b1.symm, hwb1.symm,
              hw'b1.symm]), hc5, hR]
        have hsub : G.neighborFinset c' ∩ R ⊆ {w, w'} := fun z hz ↦ by
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz
          have hz_in : z ∈ ({b₁, b₂, c, c', w, w'} : Finset V) := hR_6' ▸ hz.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
          rcases hz_in with hz1 | hz2 | hzc | hzc' | hzw | hzw'
          · exact absurd (hz1 ▸ hz.1) hc'nb1
          · exact absurd (hz2 ▸ hz.1) hc'nb2
          · exact absurd (hzc ▸ hz.1.symm) hncc'
          · exact absurd (hzc' ▸ hz.1) (G.loopless.irrefl c')
          · exact Finset.mem_insert.mpr (Or.inl hzw)
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hzw')
        have hle := Finset.card_le_card hsub
        have h2 := Finset.card_le_two (a := w) (b := w')
        omega
      · exact @diamond_no_house V G ho3 w b₁ c b₂ p hwb1_a.ne hwc.ne hwb2_a.ne
          (fun h ↦ hpR (h ▸ hwR)) hcb1.symm hb12 (fun h ↦ hpR (h ▸ hb1R))
          hcb2 (fun h ↦ hpR (h ▸ hcR)) (fun h ↦ hpR (h ▸ hb2R))
          hwb1_a hwc hwb2_a hcb1_a.symm hpb1.symm hpb2.symm
          (fun h ↦ hnpw h.symm) hnb12 hcb2_a (fun h ↦ hnpc h.symm)
      · exact @diamond_no_house V G ho3 w b₂ c b₁ p hwb2_a.ne hwc.ne hwb1_a.ne
          (fun h ↦ hpR (h ▸ hwR)) hcb2.symm hb12.symm (fun h ↦ hpR (h ▸ hb2R))
          hcb1 (fun h ↦ hpR (h ▸ hcR)) (fun h ↦ hpR (h ▸ hb1R))
          hwb2_a hwc hwb1_a hcb2_a.symm hpb2.symm hpb1.symm
          (fun h ↦ hnpw h.symm) (fun h ↦ hnb12 h.symm) hcb1_a (fun h ↦ hnpc h.symm)
      · exact False.elim (((miss_le_two_of_deg3 hR hcR hdc hb1R hb2R hc'R hcb1.symm hcb2.symm
          hcc'.symm hb12 hc'b1.symm hc'b2.symm).resolve_left hcb1_a).elim hcb2_a hncc')
    rcases hw_c with hwc1_a | hwc2_a
    · exact kill_wc hc1R hc2R hc12 hb1c1.symm hb2c1.symm hwc1.symm hw'c1.symm
        hb1c2.symm hb2c2.symm hwc2.symm hw'c2.symm hdc1 hdc2
        ((hp_R c₁ hc1R).not.mpr fun h ↦ h.elim hb1c1.symm hb2c1.symm) hnc12 hwc1_a
    · exact kill_wc hc2R hc1R hc12.symm hb1c2.symm hb2c2.symm hwc2.symm hw'c2.symm
        hb1c1.symm hb2c1.symm hwc1.symm hw'c1.symm hdc2 hdc1
        ((hp_R c₂ hc2R).not.mpr fun h ↦ h.elim hb1c2.symm hb2c2.symm)
        (fun h ↦ hnc12 h.symm) hwc2_a
  by_cases hw1_both : G.Adj w₁ b₁ ∧ G.Adj w₁ b₂
  · exact kill_w_both_b hw1R hw2R hw12 hw1b1 hw1b2 hw1c1 hw1c2 hw2b1 hw2b2 hw2c1 hw2c2
      hdw1 hdw2 hw1_both.1 hw1_both.2
  · by_cases hw2_both : G.Adj w₂ b₁ ∧ G.Adj w₂ b₂
    · exact kill_w_both_b hw2R hw1R hw12.symm hw2b1 hw2b2 hw2c1 hw2c2 hw1b1 hw1b2 hw1c1 hw1c2
        hdw2 hdw1 hw2_both.1 hw2_both.2
    · have hw1_c : G.Adj w₁ c₁ ∧ G.Adj w₁ c₂ := by
        rcases not_and_or.mp hw1_both with hn1 | hn2
        · exact ⟨miss_le_one_all hR hw1R hdw1 hb1R hw1b1.symm hn1 hc1R hw1c1.symm hb1c1.symm,
            miss_le_one_all hR hw1R hdw1 hb1R hw1b1.symm hn1 hc2R hw1c2.symm hb1c2.symm⟩
        · exact ⟨miss_le_one_all hR hw1R hdw1 hb2R hw1b2.symm hn2 hc1R hw1c1.symm hb2c1.symm,
            miss_le_one_all hR hw1R hdw1 hb2R hw1b2.symm hn2 hc2R hw1c2.symm hb2c2.symm⟩
      have hw2_c : G.Adj w₂ c₁ ∧ G.Adj w₂ c₂ := by
        rcases not_and_or.mp hw2_both with hn1 | hn2
        · exact ⟨miss_le_one_all hR hw2R hdw2 hb1R hw2b1.symm hn1 hc1R hw2c1.symm hb1c1.symm,
            miss_le_one_all hR hw2R hdw2 hb1R hw2b1.symm hn1 hc2R hw2c2.symm hb1c2.symm⟩
        · exact ⟨miss_le_one_all hR hw2R hdw2 hb2R hw2b2.symm hn2 hc1R hw2c1.symm hb2c1.symm,
            miss_le_one_all hR hw2R hdw2 hb2R hw2b2.symm hn2 hc2R hw2c2.symm hb2c2.symm⟩
      have hc_le1 : ∀ {c : V}, G.Adj w₁ c → G.Adj w₂ c →
          (G.neighborFinset c ∩ R).card = 3 → ¬ (G.Adj c b₁ ∧ G.Adj c b₂) := by
        intro c hw1c hw2c hdc ⟨hcb1, hcb2⟩
        have hsub : ({b₁, b₂, w₁, w₂} : Finset V) ⊆ G.neighborFinset c ∩ R := by
          intro z hz
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl
          · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hcb1, hb1R⟩
          · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hcb2, hb2R⟩
          · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hw1c.symm, hw1R⟩
          · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hw2c.symm, hw2R⟩
        have hc4 : ({b₁, b₂, w₁, w₂} : Finset V).card = 4 := by
          rw [Finset.card_insert_of_notMem (by simp [hb12, hw1b1.symm, hw2b1.symm]),
            Finset.card_insert_of_notMem (by simp [hw1b2.symm, hw2b2.symm]),
            Finset.card_pair hw12]
        have hle := Finset.card_le_card hsub
        omega
      have hc1_le : ¬ (G.Adj c₁ b₁ ∧ G.Adj c₁ b₂) := hc_le1 hw1_c.1 hw2_c.1 hdc1
      have hc2_le : ¬ (G.Adj c₂ b₁ ∧ G.Adj c₂ b₂) := hc_le1 hw1_c.2 hw2_c.2 hdc2
      have hcnt_b : ∀ x ∈ ({c₁, c₂, w₁, w₂} : Finset V),
          (if G.Adj x b₁ then 1 else 0) + (if G.Adj x b₂ then 1 else 0) ≤ 1 := by
        intro x hx
        simp only [Finset.mem_insert, Finset.mem_singleton] at hx
        rcases hx with rfl | rfl | rfl | rfl
        · rcases not_and_or.mp hc1_le with hn | hn <;> simp [hn] <;> split_ifs <;> omega
        · rcases not_and_or.mp hc2_le with hn | hn <;> simp [hn] <;> split_ifs <;> omega
        · rcases not_and_or.mp hw1_both with hn | hn <;> simp [hn] <;> split_ifs <;> omega
        · rcases not_and_or.mp hw2_both with hn | hn <;> simp [hn] <;> split_ifs <;> omega
      have hR_eq : R = {b₁, b₂, c₁, c₂, w₁, w₂} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hb1R
          · rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hb2R
            · rcases Finset.mem_insert.mp hz with rfl | hz
              · exact hc1R
              · rcases Finset.mem_insert.mp hz with rfl | hz
                · exact hc2R
                · rcases Finset.mem_insert.mp hz with rfl | hz
                  · exact hw1R
                  · rw [Finset.mem_singleton.mp hz]; exact hw2R
        · have hc5 : ({b₂, c₁, c₂, w₁, w₂} : Finset V).card = 5 := by
            rw [Finset.card_insert_of_notMem (by simp [hb2c1, hb2c2, hw1b2.symm, hw2b2.symm]),
              Finset.card_insert_of_notMem (by simp [hc12, hw1c1.symm, hw2c1.symm]),
              Finset.card_insert_of_notMem (by simp [hw1c2.symm, hw2c2.symm]),
              Finset.card_pair hw12]
          rw [Finset.card_insert_of_notMem (by simp [hb12, hb1c1, hb1c2, hw1b1.symm,
            hw2b1.symm]), hc5, hR]
      let S₄ : Finset V := {c₁, c₂, w₁, w₂}
      have hS4_card : S₄.card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hc12, hw1c1.symm, hw2c1.symm]),
          Finset.card_insert_of_notMem (by simp [hw1c2.symm, hw2c2.symm]),
          Finset.card_pair hw12]
      have hdeg_b_sum : (G.neighborFinset b₁ ∩ R).card + (G.neighborFinset b₂ ∩ R).card =
          ∑ x ∈ S₄, ((if G.Adj x b₁ then 1 else 0) + (if G.Adj x b₂ then 1 else 0)) := by
        have hpart : ∀ b ∈ ({b₁, b₂} : Finset V), b = b₁ ∨ b = b₂ → ¬ G.Adj b₁ b₂ →
            (G.neighborFinset b ∩ R).card = ∑ x ∈ S₄, if G.Adj x b then 1 else 0 := by
          intro b _ hbor _
          have heq : G.neighborFinset b ∩ R = S₄.filter fun x ↦ G.Adj x b := by
            ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_filter,
              S₄, Finset.mem_insert, Finset.mem_singleton]
            refine ⟨fun ⟨hbz, hzR⟩ ↦ ⟨?_, hbz.symm⟩, fun ⟨hz4, hzb⟩ ↦ ⟨hzb.symm, ?_⟩⟩
            · have hz_in : z ∈ ({b₁, b₂, c₁, c₂, w₁, w₂} : Finset V) := hR_eq ▸ hzR
              simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
              rcases hz_in with rfl | rfl | rfl | rfl | rfl | rfl
              · rcases hbor with rfl | rfl
                · exact absurd hbz (G.loopless.irrefl _)
                · exact absurd hbz.symm hnb12
              · rcases hbor with rfl | rfl
                · exact absurd hbz hnb12
                · exact absurd hbz (G.loopless.irrefl _)
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr (Or.inl rfl))
              · exact Or.inr (Or.inr (Or.inr rfl))
            · rcases hz4 with rfl | rfl | rfl | rfl <;>
                first | exact hc1R | exact hc2R | exact hw1R | exact hw2R
          rw [heq, Finset.card_filter]
        rw [hpart b₁ (by simp) (Or.inl rfl) hnb12, hpart b₂ (by simp) (Or.inr rfl) hnb12,
          Finset.sum_add_distrib]
      have hsum_le : ∑ x ∈ S₄,
          ((if G.Adj x b₁ then 1 else 0) + (if G.Adj x b₂ then 1 else 0)) ≤ 4 :=
        (Finset.sum_le_sum hcnt_b).trans_eq
          (by rw [Finset.sum_const, smul_eq_mul, mul_one]; exact hS4_card)
      omega

theorem case3b_disjoint_impossible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (ho3 : IsO3Free G)
    {R : Finset V} (hR : R.card = 6) {v₁ v₂ p₆ y b₁ b₂ c₁ c₂ : V}
    (hv1R : v₁ ∉ R) (hv2R : v₂ ∉ R) (hp6R : p₆ ∉ R) (hyR : y ∉ R)
    (hv1p6 : G.Adj v₁ p₆) (hv2y : G.Adj v₂ y)
    (hv1_nR : ∀ r ∈ R, ¬ G.Adj v₁ r) (hv2_nR : ∀ r ∈ R, ¬ G.Adj v₂ r)
    (hb1R : b₁ ∈ R) (hb2R : b₂ ∈ R) (hc1R : c₁ ∈ R) (hc2R : c₂ ∈ R)
    (hb12 : b₁ ≠ b₂) (hc12 : c₁ ≠ c₂)
    (hb1c1 : b₁ ≠ c₁) (hb1c2 : b₁ ≠ c₂) (hb2c1 : b₂ ≠ c₁) (hb2c2 : b₂ ≠ c₂)
    (hp₆_R : ∀ r ∈ R, G.Adj p₆ r ↔ r = b₁ ∨ r = b₂)
    (hy_R : ∀ r ∈ R, G.Adj y r ↔ r = c₁ ∨ r = c₂)
    (hdeg_R : ∀ r ∈ R, (G.neighborFinset r ∩ R).card =
      4 - (if G.Adj p₆ r then 1 else 0) - (if G.Adj y r then 1 else 0)) : False := by
  obtain ⟨w₁, w₂, hw1R, hw2R, hw1b1, hw1b2, hw1c1, hw1c2, hw2b1, hw2b2, hw2c1, hw2c2, hw12, _⟩ :=
    mem_of_card_sdiff_four hR hb1R hb2R hc1R hc2R hb12 hb1c1 hb1c2 hb2c1 hb2c2 hc12
  by_cases hb12_adj : G.Adj b₁ b₂
  · exact kill_adj_pair_side ho3 hR hv1R hp6R hv1p6 hv1_nR hb1R hb2R hc1R hc2R hw1R hw2R
      hb12 hc12 hw12 hb1c1 hb1c2 hb2c1 hb2c2 hw1b1 hw1b2 hw1c1 hw1c2 hw2b1 hw2b2 hw2c1 hw2c2
      hp₆_R hy_R hdeg_R hb12_adj
  · by_cases hc12_adj : G.Adj c₁ c₂
    · exact kill_adj_pair_side ho3 hR hv2R hyR hv2y hv2_nR hc1R hc2R hb1R hb2R hw1R hw2R
        hc12 hb12 hw12 hb1c1.symm hb2c1.symm hb1c2.symm hb2c2.symm
        hw1c1 hw1c2 hw1b1 hw1b2 hw2c1 hw2c2 hw2b1 hw2b2
        hy_R hp₆_R (fun r hr ↦ by have := hdeg_R r hr; omega) hc12_adj
    · exact kill_neither_pair_adj ho3 hR hp6R hb1R hb2R hc1R hc2R hw1R hw2R
        hb12 hc12 hw12 hb1c1 hb1c2 hb2c1 hb2c2 hw1b1 hw1b2 hw1c1 hw1c2 hw2b1 hw2b2 hw2c1 hw2c2
        hp₆_R hy_R hdeg_R hb12_adj hc12_adj

theorem case3b_cut_impossible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (ho3 : IsO3Free G)
    {R : Finset V} (hR : R.card = 6) {v₁ v₂ p₆ y : V}
    (hv1R : v₁ ∉ R) (hv2R : v₂ ∉ R) (hp6R : p₆ ∉ R) (hyR : y ∉ R)
    (hv1p6 : G.Adj v₁ p₆) (hv2y : G.Adj v₂ y)
    (hv1_nR : ∀ r ∈ R, ¬ G.Adj v₁ r) (hv2_nR : ∀ r ∈ R, ¬ G.Adj v₂ r)
    (hcard_p6 : (G.neighborFinset p₆ ∩ R).card = 2)
    (hcard_y : (G.neighborFinset y ∩ R).card = 2)
    (hdeg_R : ∀ r ∈ R, (G.neighborFinset r ∩ R).card =
      4 - (if G.Adj p₆ r then 1 else 0) - (if G.Adj y r then 1 else 0)) : False := by
  let S₆ := G.neighborFinset p₆ ∩ R
  let S_y := G.neighborFinset y ∩ R
  obtain ⟨b₁, b₂, hb12, hS6_eq⟩ := Finset.card_eq_two.mp hcard_p6
  obtain ⟨c₁, c₂, hc12, hSy_eq⟩ := Finset.card_eq_two.mp hcard_y
  have hp₆_R : ∀ r ∈ R, G.Adj p₆ r ↔ r = b₁ ∨ r = b₂ := fun r hr ↦ by
    have : r ∈ S₆ ↔ r ∈ ({b₁, b₂} : Finset V) := hS6_eq ▸ Iff.rfl
    simpa [S₆, Finset.mem_inter, SimpleGraph.mem_neighborFinset, hr] using this
  have hy_R : ∀ r ∈ R, G.Adj y r ↔ r = c₁ ∨ r = c₂ := fun r hr ↦ by
    have : r ∈ S_y ↔ r ∈ ({c₁, c₂} : Finset V) := hSy_eq ▸ Iff.rfl
    simpa [S_y, Finset.mem_inter, SimpleGraph.mem_neighborFinset, hr] using this
  have hS6_m1 : b₁ ∈ G.neighborFinset p₆ ∩ R := hS6_eq ▸ by simp
  have hS6_m2 : b₂ ∈ G.neighborFinset p₆ ∩ R := hS6_eq ▸ by simp
  have hSy_m1 : c₁ ∈ G.neighborFinset y ∩ R := hSy_eq ▸ by simp
  have hSy_m2 : c₂ ∈ G.neighborFinset y ∩ R := hSy_eq ▸ by simp
  have hb1R : b₁ ∈ R := (Finset.mem_inter.mp hS6_m1).2
  have hb2R : b₂ ∈ R := (Finset.mem_inter.mp hS6_m2).2
  have hc1R : c₁ ∈ R := (Finset.mem_inter.mp hSy_m1).2
  have hc2R : c₂ ∈ R := (Finset.mem_inter.mp hSy_m2).2
  by_cases h1 : b₁ = c₁ ∨ b₁ = c₂
  · rcases h1 with rfl | rfl
    · by_cases h2 : b₂ = c₂
      · subst h2
        exact case3b_same_pairs_impossible ho3 hR hb1R hb2R hb12 hp₆_R hy_R hdeg_R
      · exact case3b_overlap_one_impossible ho3 hR hv1R hp6R hv1p6 hv1_nR hb1R hb2R hc2R
          hb12 hc12 h2 hp₆_R hy_R hdeg_R
    · by_cases h2 : b₂ = c₁
      · subst h2
        exact case3b_same_pairs_impossible ho3 hR hb1R hb2R hb12 hp₆_R
          (fun r hr ↦ by simpa [or_comm] using hy_R r hr) hdeg_R
      · exact case3b_overlap_one_impossible ho3 hR hv1R hp6R hv1p6 hv1_nR hb1R hb2R hc1R
          hb12 hc12.symm h2 hp₆_R (fun r hr ↦ by simpa [or_comm] using hy_R r hr) hdeg_R
  · push Not at h1
    by_cases h2 : b₂ = c₁ ∨ b₂ = c₂
    · rcases h2 with rfl | rfl
      · exact case3b_overlap_one_impossible ho3 hR hv1R hp6R hv1p6 hv1_nR hb2R hb1R hc2R
          hb12.symm hc12 h1.2 (fun r hr ↦ by simpa [or_comm] using hp₆_R r hr)
          (fun r hr ↦ by simpa [or_comm] using hy_R r hr) hdeg_R
      · exact case3b_overlap_one_impossible ho3 hR hv1R hp6R hv1p6 hv1_nR hb2R hb1R hc1R
          hb12.symm hc12.symm h1.1 (fun r hr ↦ by simpa [or_comm] using hp₆_R r hr)
          (fun r hr ↦ by simpa [or_comm] using hy_R r hr) hdeg_R
    · push Not at h2
      exact case3b_disjoint_impossible ho3 hR hv1R hv2R hp6R hyR hv1p6 hv2y hv1_nR hv2_nR
        hb1R hb2R hc1R hc2R hb12 hc12 h1.1 h1.2 h2.1 h2.2 hp₆_R hy_R hdeg_R

end Papers.arxiv_2509_26135
