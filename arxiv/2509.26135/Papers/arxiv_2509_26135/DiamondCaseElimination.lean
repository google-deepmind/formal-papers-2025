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

public import Papers.arxiv_2509_26135.DiamondCaseReduction

/-!
# Case 3(B) Remaining-6 Helpers and Same/Overlap-1 Cut Elimination

Shared degree-complement helpers (`miss_le_one_or`, `miss_le_one_all`, `miss_le_two_of_deg3`) and
elimination of the `|S₆ ∩ S_y| = 2` and `|S₆ ∩ S_y| = 1` configurations in Case 3(B) of the
connected 13-vertex 4-regular `O_3`-free diamond analysis.

## Main declarations

* `Papers.arxiv_2509_26135.miss_le_one_or`, `Papers.arxiv_2509_26135.miss_le_one_all`,
  `Papers.arxiv_2509_26135.miss_le_two_of_deg3`
* `Papers.arxiv_2509_26135.case3b_same_pairs_impossible`
* `Papers.arxiv_2509_26135.case3b_overlap_one_impossible`

## Source correspondence

* Section III.C.2, Table 1 of `GUPB-forbidden-induced-arXiv-v2.tex`
  (`arXiv:2509.26135v3`).
-/

@[expose] public section

namespace Papers.arxiv_2509_26135

open Finset SimpleGraph

private lemma card_sdiff_pair_eq_four {V : Type*} [DecidableEq V] {R : Finset V}
    (hR : R.card = 6) {a b : V} (ha : a ∈ R) (hb : b ∈ R) (hab : a ≠ b) :
    (R \ {a, b}).card = 4 := by
  have hsub : ({a, b} : Finset V) ⊆ R := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact ha
    · rw [Finset.mem_singleton.mp hz']; exact hb
  rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hab, hR]

private lemma six_vertex_sum_deg_within {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (S : Finset V) (hS : S.card = 4) :
    ∑ u ∈ S, (G.neighborFinset u ∩ S).card ≤ 12 := by
  have hle : ∀ u ∈ S, (G.neighborFinset u ∩ S).card ≤ 3 := fun u hu ↦ by
    have hsub : G.neighborFinset u ∩ S ⊆ S \ {u} := fun z hz ↦ by
      rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz
      exact Finset.mem_sdiff.mpr ⟨hz.2, Finset.mem_singleton.not.mpr hz.1.ne.symm⟩
    have hc := Finset.card_le_card hsub
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hu),
      Finset.card_singleton, hS] at hc
    exact hc
  calc ∑ u ∈ S, (G.neighborFinset u ∩ S).card ≤ ∑ _ ∈ S, 3 := Finset.sum_le_sum hle
    _ = 12 := by simp [hS]

theorem miss_le_one_or {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {R : Finset V} (hR : R.card = 6) {r : V} (hr : r ∈ R)
    (h4 : (G.neighborFinset r ∩ R).card = 4) {x y : V} (hx : x ∈ R) (hy : y ∈ R)
    (hxr : x ≠ r) (hyr : y ≠ r) (hxy : x ≠ y) : G.Adj r x ∨ G.Adj r y := by
  by_contra hneither
  rw [not_or] at hneither
  have hsub : G.neighborFinset r ∩ R ⊆ ((R \ {r}) \ {x}) \ {y} := fun z hz ↦ by
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hz.2,
      Finset.mem_singleton.not.mpr hz.1.ne.symm⟩, Finset.mem_singleton.not.mpr ?_⟩,
      Finset.mem_singleton.not.mpr ?_⟩
    · intro hzx; subst hzx; exact hneither.1 hz.1
    · intro hzx; subst hzx; exact hneither.2 hz.1
  have hx' : x ∈ R \ {r} := Finset.mem_sdiff.mpr ⟨hx, Finset.mem_singleton.not.mpr hxr⟩
  have hy' : y ∈ (R \ {r}) \ {x} := Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨hy, Finset.mem_singleton.not.mpr hyr⟩,
     Finset.mem_singleton.not.mpr hxy.symm⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hy'), Finset.card_singleton,
    Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx'), Finset.card_singleton,
    Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hr), Finset.card_singleton,
    hR] at hc
  omega

theorem miss_le_one_all {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {R : Finset V} (hR : R.card = 6) {r a : V} (hr : r ∈ R)
    (h4 : (G.neighborFinset r ∩ R).card = 4) (ha : a ∈ R) (har : a ≠ r)
    (hna : ¬ G.Adj r a) {z : V} (hz : z ∈ R) (hzr : z ≠ r) (hza : z ≠ a) : G.Adj r z :=
  (miss_le_one_or hR hr h4 ha hz har hzr hza.symm).resolve_left hna

theorem miss_le_two_of_deg3 {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] {R : Finset V} (hR : R.card = 6) {r : V} (hr : r ∈ R)
    (h3 : (G.neighborFinset r ∩ R).card = 3) {x y z : V} (hx : x ∈ R) (hy : y ∈ R) (hz : z ∈ R)
    (hxr : x ≠ r) (hyr : y ≠ r) (hzr : z ≠ r) (hxy : x ≠ y) (hxz : x ≠ z) (hyz : y ≠ z) :
    G.Adj r x ∨ G.Adj r y ∨ G.Adj r z := by
  by_contra hnone
  simp only [not_or] at hnone
  have hsub : G.neighborFinset r ∩ R ⊆ (((R \ {r}) \ {x}) \ {y}) \ {z} := fun q hq ↦ by
    rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hq
    refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
      ⟨Finset.mem_sdiff.mpr ⟨hq.2, Finset.mem_singleton.not.mpr hq.1.ne.symm⟩,
        Finset.mem_singleton.not.mpr ?_⟩, Finset.mem_singleton.not.mpr ?_⟩,
      Finset.mem_singleton.not.mpr ?_⟩
    · intro hq'; subst hq'; exact hnone.1 hq.1
    · intro hq'; subst hq'; exact hnone.2.1 hq.1
    · intro hq'; subst hq'; exact hnone.2.2 hq.1
  have hx' : x ∈ R \ {r} := Finset.mem_sdiff.mpr ⟨hx, Finset.mem_singleton.not.mpr hxr⟩
  have hy' : y ∈ (R \ {r}) \ {x} := Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨hy, Finset.mem_singleton.not.mpr hyr⟩,
     Finset.mem_singleton.not.mpr hxy.symm⟩
  have hz' : z ∈ ((R \ {r}) \ {x}) \ {y} := Finset.mem_sdiff.mpr
    ⟨Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hz, Finset.mem_singleton.not.mpr hzr⟩,
      Finset.mem_singleton.not.mpr hxz.symm⟩, Finset.mem_singleton.not.mpr hyz.symm⟩
  have hc := Finset.card_le_card hsub
  rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hz'), Finset.card_singleton,
    Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hy'), Finset.card_singleton,
    Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hx'), Finset.card_singleton,
    Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hr), Finset.card_singleton,
    hR] at hc
  omega

theorem case3b_same_pairs_impossible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (ho3 : IsO3Free G)
    {R : Finset V} (hR : R.card = 6) {p₆ y a b : V} (haR : a ∈ R) (hbR : b ∈ R)
    (hab : a ≠ b) (hp₆_R : ∀ r ∈ R, G.Adj p₆ r ↔ r = a ∨ r = b)
    (hy_R : ∀ r ∈ R, G.Adj y r ↔ r = a ∨ r = b)
    (hdeg_R : ∀ r ∈ R, (G.neighborFinset r ∩ R).card =
      4 - (if G.Adj p₆ r then 1 else 0) - (if G.Adj y r then 1 else 0)) : False := by
  let R₄ : Finset V := R \ {a, b}
  have hR4_c : R₄.card = 4 := card_sdiff_pair_eq_four hR haR hbR hab
  have hsum_R4 : ∑ r ∈ R₄, (G.neighborFinset r ∩ R).card = 16 := by
    have h4 : ∀ r ∈ R₄, (G.neighborFinset r ∩ R).card = 4 := fun r hr ↦ by
      have hrR : r ∈ R := (Finset.mem_sdiff.mp hr).1
      have hne : r ≠ a ∧ r ≠ b := by
        simpa [R₄, Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] using
          (Finset.mem_sdiff.mp hr).2
      have h6 : ¬ G.Adj p₆ r := (hp₆_R r hrR).not.mpr (by tauto)
      have hy : ¬ G.Adj y r := (hy_R r hrR).not.mpr (by tauto)
      have hd := hdeg_R r hrR
      simp only [h6, hy, ite_false] at hd
      exact hd
    rw [Finset.sum_congr rfl h4, Finset.sum_const, smul_eq_mul, hR4_c]
  have hsum_cross : ∑ r ∈ R₄, (G.neighborFinset r ∩ {a, b}).card ≤ 4 := by
    have hsplit_sum : ∑ r ∈ R₄, (G.neighborFinset r ∩ {a, b}).card =
        ∑ q ∈ ({a, b} : Finset V), (G.neighborFinset q ∩ R₄).card := by
      have h1 : ∀ r ∈ R₄, (G.neighborFinset r ∩ {a, b}).card =
          ∑ q ∈ ({a, b} : Finset V), if G.Adj r q then 1 else 0 := fun r _ ↦ by
        rw [← Finset.card_filter]; congr 1; ext q
        simp [SimpleGraph.mem_neighborFinset, and_comm]
      have h2 : ∀ q ∈ ({a, b} : Finset V), (G.neighborFinset q ∩ R₄).card =
          ∑ r ∈ R₄, if G.Adj r q then 1 else 0 := fun q _ ↦ by
        rw [← Finset.card_filter]; congr 1; ext r
        simp [SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
      rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
    rw [hsplit_sum, Finset.sum_pair hab]
    have ha_le : (G.neighborFinset a ∩ R₄).card ≤ 2 := by
      have hsub : G.neighborFinset a ∩ R₄ ⊆ G.neighborFinset a ∩ R :=
        Finset.inter_subset_inter_left (Finset.sdiff_subset : R₄ ⊆ R)
      have hc := Finset.card_le_card hsub
      have hda := hdeg_R a haR
      have h6a := (hp₆_R a haR).mpr (Or.inl rfl)
      have hya := (hy_R a haR).mpr (Or.inl rfl)
      simp only [h6a, hya, ite_true] at hda
      omega
    have hb_le : (G.neighborFinset b ∩ R₄).card ≤ 2 := by
      have hsub : G.neighborFinset b ∩ R₄ ⊆ G.neighborFinset b ∩ R :=
        Finset.inter_subset_inter_left (Finset.sdiff_subset : R₄ ⊆ R)
      have hc := Finset.card_le_card hsub
      have hdb := hdeg_R b hbR
      have h6b := (hp₆_R b hbR).mpr (Or.inr rfl)
      have hyb := (hy_R b hbR).mpr (Or.inr rfl)
      simp only [h6b, hyb, ite_true] at hdb
      omega
    omega
  have hpart : ∀ r ∈ R₄, (G.neighborFinset r ∩ R).card =
      (G.neighborFinset r ∩ R₄).card + (G.neighborFinset r ∩ {a, b}).card := fun r _ ↦ by
    have hun : R = R₄ ∪ {a, b} := by
      dsimp only [R₄]
      rw [Finset.sdiff_union_self_eq_union, Finset.union_eq_left.mpr (fun z hz ↦ by
        rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact haR
        · rw [Finset.mem_singleton.mp hz']; exact hbR)]
    have hdisj : Disjoint (G.neighborFinset r ∩ R₄) (G.neighborFinset r ∩ {a, b}) :=
      Finset.disjoint_left.mpr fun q h1 h2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h1).2).2 (Finset.mem_inter.mp h2).2
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.inter_union_distrib_left, ← hun]
  have h12 : ∑ r ∈ R₄, (G.neighborFinset r ∩ R₄).card = 12 := by
    have hle := six_vertex_sum_deg_within (G := G) R₄ hR4_c
    rw [Finset.sum_congr rfl hpart, Finset.sum_add_distrib] at hsum_R4
    omega
  have hall_adj : ∀ u ∈ R₄, ∀ v ∈ R₄, u ≠ v → G.Adj u v := by
    intro u hu v hv huv
    by_contra hnuv
    have hlt : (G.neighborFinset u ∩ R₄).card ≤ 2 := by
      have hsub : G.neighborFinset u ∩ R₄ ⊆ (R₄ \ {u}) \ {v} := fun z hz ↦ by
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz
        refine Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hz.2,
          Finset.mem_singleton.not.mpr hz.1.ne.symm⟩, Finset.mem_singleton.not.mpr ?_⟩
        intro hzv; subst hzv; exact hnuv hz.1
      have hc := Finset.card_le_card hsub
      have hvin : v ∈ R₄ \ {u} := Finset.mem_sdiff.mpr ⟨hv, Finset.mem_singleton.not.mpr huv.symm⟩
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hvin), Finset.card_singleton,
        Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hu), Finset.card_singleton,
        hR4_c] at hc
      exact hc
    have hrest : ∀ w ∈ R₄, w ≠ u → (G.neighborFinset w ∩ R₄).card ≤ 3 := fun w hw _ ↦ by
      have hsub : G.neighborFinset w ∩ R₄ ⊆ R₄ \ {w} := fun z hz ↦ by
        rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz
        exact Finset.mem_sdiff.mpr ⟨hz.2, Finset.mem_singleton.not.mpr hz.1.ne.symm⟩
      have hc := Finset.card_le_card hsub
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hw),
        Finset.card_singleton, hR4_c] at hc
      exact hc
    have hsplit : ∑ w ∈ R₄, (G.neighborFinset w ∩ R₄).card =
        (G.neighborFinset u ∩ R₄).card + ∑ w ∈ R₄ \ {u}, (G.neighborFinset w ∩ R₄).card := by
      rw [← Finset.add_sum_erase R₄ (fun w ↦ (G.neighborFinset w ∩ R₄).card) hu,
        Finset.sdiff_singleton_eq_erase]
    have hrest_le : ∑ w ∈ R₄ \ {u}, (G.neighborFinset w ∩ R₄).card ≤ 9 := by
      calc ∑ w ∈ R₄ \ {u}, (G.neighborFinset w ∩ R₄).card
          ≤ ∑ _ ∈ R₄ \ {u}, 3 := Finset.sum_le_sum fun w hw ↦
            hrest w (Finset.mem_sdiff.mp hw).1
              (Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hw).2)
        _ = 9 := by
            rw [Finset.sum_const, smul_eq_mul,
              Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hu),
              Finset.card_singleton, hR4_c]
    omega
  obtain ⟨r0, hr0⟩ := Finset.card_pos.mp (by omega : 0 < R₄.card)
  have h3 : (R₄ \ {r0}).card = 3 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hr0),
      Finset.card_singleton, hR4_c]
  obtain ⟨r1, r2, r3, h12', h13, h23, hs⟩ := Finset.card_eq_three.mp h3
  have hr0_not : r0 ∉ ({r1, r2, r3} : Finset V) := fun hm ↦ by
    have : r0 ∈ R₄ \ {r0} := hs ▸ hm
    exact (Finset.mem_sdiff.mp this).2 (Finset.mem_singleton_self r0)
  simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hr0_not
  have hr1 : r1 ∈ R₄ := (Finset.mem_sdiff.mp (hs ▸ by simp : r1 ∈ R₄ \ {r0})).1
  have hr2 : r2 ∈ R₄ := (Finset.mem_sdiff.mp (hs ▸ by simp : r2 ∈ R₄ \ {r0})).1
  have hr3 : r3 ∈ R₄ := (Finset.mem_sdiff.mp (hs ▸ by simp : r3 ∈ R₄ \ {r0})).1
  exact diamond_no_c4 ho3 hr0_not.1 hr0_not.2.1 hr0_not.2.2 h12' h13 h23
    (hall_adj r0 hr0 r1 hr1 hr0_not.1) (hall_adj r0 hr0 r2 hr2 hr0_not.2.1)
    (hall_adj r0 hr0 r3 hr3 hr0_not.2.2) (hall_adj r1 hr1 r2 hr2 h12')
    (hall_adj r1 hr1 r3 hr3 h13) (hall_adj r2 hr2 r3 hr3 h23)

theorem case3b_overlap_one_impossible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (ho3 : IsO3Free G)
    {R : Finset V} (hR : R.card = 6) {v₁ p₆ y a b c : V}
    (hv1R : v₁ ∉ R) (hp6R : p₆ ∉ R) (hv1p6 : G.Adj v₁ p₆)
    (hv1_nR : ∀ r ∈ R, ¬ G.Adj v₁ r) (haR : a ∈ R) (hbR : b ∈ R) (hcR : c ∈ R)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (hp₆_R : ∀ r ∈ R, G.Adj p₆ r ↔ r = a ∨ r = b)
    (hy_R : ∀ r ∈ R, G.Adj y r ↔ r = a ∨ r = c)
    (hdeg_R : ∀ r ∈ R, (G.neighborFinset r ∩ R).card =
      4 - (if G.Adj p₆ r then 1 else 0) - (if G.Adj y r then 1 else 0)) : False := by
  let R₃ : Finset V := R \ {a, b, c}
  have habc_sub : ({a, b, c} : Finset V) ⊆ R := by
    intro z hz
    rcases Finset.mem_insert.mp hz with rfl | hz'
    · exact haR
    · rcases Finset.mem_insert.mp hz' with rfl | hz''
      · exact hbR
      · rw [Finset.mem_singleton.mp hz'']; exact hcR
  have habc_c : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have hR3_c : R₃.card = 3 := by
    dsimp only [R₃]; rw [Finset.card_sdiff_of_subset habc_sub, habc_c, hR]
  obtain ⟨u, v, w, huv, huw, hvw, hR3_eq⟩ := Finset.card_eq_three.mp hR3_c
  have huR : u ∈ R := (Finset.mem_sdiff.mp (hR3_eq ▸ by simp : u ∈ R₃)).1
  have hvR : v ∈ R := (Finset.mem_sdiff.mp (hR3_eq ▸ by simp : v ∈ R₃)).1
  have hwR : w ∈ R := (Finset.mem_sdiff.mp (hR3_eq ▸ by simp : w ∈ R₃)).1
  have hu_n : u ≠ a ∧ u ≠ b ∧ u ≠ c := by
    simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using
      (Finset.mem_sdiff.mp (hR3_eq ▸ by simp : u ∈ R₃)).2
  have hv_n : v ≠ a ∧ v ≠ b ∧ v ≠ c := by
    simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using
      (Finset.mem_sdiff.mp (hR3_eq ▸ by simp : v ∈ R₃)).2
  have hw_n : w ≠ a ∧ w ≠ b ∧ w ≠ c := by
    simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using
      (Finset.mem_sdiff.mp (hR3_eq ▸ by simp : w ∈ R₃)).2
  have hdeg_R4 : ∀ r ∈ R, r ≠ a → r ≠ b → r ≠ c → (G.neighborFinset r ∩ R).card = 4 := by
    intro r hr hna hnb hnc
    have h6 := (hp₆_R r hr).not.mpr (by tauto)
    have hy := (hy_R r hr).not.mpr (by tauto)
    have hd := hdeg_R r hr
    simp only [h6, hy, ite_false] at hd
    exact hd
  have hdu := hdeg_R4 u huR hu_n.1 hu_n.2.1 hu_n.2.2
  have hdv := hdeg_R4 v hvR hv_n.1 hv_n.2.1 hv_n.2.2
  have hdw := hdeg_R4 w hwR hw_n.1 hw_n.2.1 hw_n.2.2
  have hdega : (G.neighborFinset a ∩ R).card = 2 := by
    have hd := hdeg_R a haR
    have h6 := (hp₆_R a haR).mpr (Or.inl rfl)
    have hy := (hy_R a haR).mpr (Or.inl rfl)
    simp only [h6, hy, ite_true] at hd; exact hd
  have hdegb : (G.neighborFinset b ∩ R).card = 3 := by
    have hd := hdeg_R b hbR
    have h6 := (hp₆_R b hbR).mpr (Or.inr rfl)
    have hy := (hy_R b hbR).not.mpr (by tauto)
    simp only [h6, hy, ite_true, ite_false] at hd; exact hd
  have hp6a : G.Adj p₆ a := (hp₆_R a haR).mpr (Or.inl rfl)
  have hp6b : G.Adj p₆ b := (hp₆_R b hbR).mpr (Or.inr rfl)
  have ha_p6 : a ≠ p₆ := fun h ↦ hp6R (h ▸ haR)
  have hb_p6 : b ≠ p₆ := fun h ↦ hp6R (h ▸ hbR)
  have ha_v1 : a ≠ v₁ := fun h ↦ hv1R (h ▸ haR)
  have hb_v1 : b ≠ v₁ := fun h ↦ hv1R (h ▸ hbR)
  by_cases hab_adj : G.Adj a b
  · have hnot_both : ∀ r ∈ R₃, ¬ (G.Adj r a ∧ G.Adj r b) := fun r hr ⟨hra, hrb⟩ ↦ by
      have hrR : r ∈ R := (Finset.mem_sdiff.mp hr).1
      have hrn : r ≠ a ∧ r ≠ b ∧ r ≠ c := by
        simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using (Finset.mem_sdiff.mp hr).2
      have hr_p6 : r ≠ p₆ := fun h ↦ hp6R (h ▸ hrR)
      have hr_v1 : r ≠ v₁ := fun h ↦ hv1R (h ▸ hrR)
      have hp6_nr : ¬ G.Adj p₆ r := (hp₆_R r hrR).not.mpr (by tauto)
      exact diamond_no_kite ho3 hab ha_p6 hrn.1.symm ha_v1 hb_p6 hrn.2.1.symm hb_v1
        hr_p6.symm hv1p6.ne.symm hr_v1 hab_adj hp6a.symm hra.symm hp6b.symm hrb.symm hv1p6.symm
        hp6_nr (fun h ↦ hv1_nR a haR h.symm) (fun h ↦ hv1_nR b hbR h.symm)
        (fun h ↦ hv1_nR r hrR h.symm)
    have hit : ∀ r ∈ R₃, ∀ z ∈ ({c, u, v, w} : Finset V), z ≠ r → G.Adj r z := by
      intro r hr z hz hzr
      have hrR : r ∈ R := (Finset.mem_sdiff.mp hr).1
      have hrn : r ≠ a ∧ r ≠ b ∧ r ≠ c := by
        simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using (Finset.mem_sdiff.mp hr).2
      have hdr : (G.neighborFinset r ∩ R).card = 4 := hdeg_R4 r hrR hrn.1 hrn.2.1 hrn.2.2
      have hmiss : ¬ G.Adj r a ∨ ¬ G.Adj r b := by
        have := hnot_both r hr; tauto
      have hzR : z ∈ R := by
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hcR
        · rcases Finset.mem_insert.mp hz with rfl | hz
          · exact huR
          · rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hvR
            · rw [Finset.mem_singleton.mp hz]; exact hwR
      have hza : z ≠ a := by
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hac.symm
        · rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hu_n.1
          · rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hv_n.1
            · rw [Finset.mem_singleton.mp hz]; exact hw_n.1
      have hzb : z ≠ b := by
        rcases Finset.mem_insert.mp hz with rfl | hz
        · exact hbc.symm
        · rcases Finset.mem_insert.mp hz with rfl | hz
          · exact hu_n.2.1
          · rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hv_n.2.1
            · rw [Finset.mem_singleton.mp hz]; exact hw_n.2.1
      rcases hmiss with hna | hnb
      · exact miss_le_one_all hR hrR hdr haR hrn.1.symm hna hzR hzr hza
      · exact miss_le_one_all hR hrR hdr hbR hrn.2.1.symm hnb hzR hzr hzb
    have hu3 : u ∈ R₃ := hR3_eq ▸ by simp
    have hv3 : v ∈ R₃ := hR3_eq ▸ by simp
    have hw3 : w ∈ R₃ := hR3_eq ▸ by simp
    exact diamond_no_c4 ho3 hu_n.2.2.symm hv_n.2.2.symm hw_n.2.2.symm huv huw hvw
      (hit u hu3 c (by simp) hu_n.2.2.symm).symm (hit v hv3 c (by simp) hv_n.2.2.symm).symm
      (hit w hw3 c (by simp) hw_n.2.2.symm).symm (hit u hu3 v (by simp) huv.symm)
      (hit u hu3 w (by simp) huw.symm) (hit v hv3 w (by simp) hvw.symm)
  · by_cases htwo_miss_a : (¬ G.Adj u a ∧ ¬ G.Adj v a) ∨
        (¬ G.Adj u a ∧ ¬ G.Adj w a) ∨ (¬ G.Adj v a ∧ ¬ G.Adj w a)
    · have kill_pair : ∀ {x₁ x₂ x₃ : V}, x₁ ∈ R₃ → x₂ ∈ R₃ → x₃ ∈ R₃ →
          x₁ ≠ x₂ → x₁ ≠ x₃ → x₂ ≠ x₃ → ¬ G.Adj x₁ a → ¬ G.Adj x₂ a → False := by
        intro x₁ x₂ x₃ hx1 hx2 hx3 h12 h13 h23 hn1 hn2
        have hx1R : x₁ ∈ R := (Finset.mem_sdiff.mp hx1).1
        have hx2R : x₂ ∈ R := (Finset.mem_sdiff.mp hx2).1
        have hx3R : x₃ ∈ R := (Finset.mem_sdiff.mp hx3).1
        have hx1n : x₁ ≠ a ∧ x₁ ≠ b ∧ x₁ ≠ c := by
          simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using (Finset.mem_sdiff.mp hx1).2
        have hx2n : x₂ ≠ a ∧ x₂ ≠ b ∧ x₂ ≠ c := by
          simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using (Finset.mem_sdiff.mp hx2).2
        have hx3n : x₃ ≠ a ∧ x₃ ≠ b ∧ x₃ ≠ c := by
          simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using (Finset.mem_sdiff.mp hx3).2
        have hd1 := hdeg_R4 x₁ hx1R hx1n.1 hx1n.2.1 hx1n.2.2
        have hd2 := hdeg_R4 x₂ hx2R hx2n.1 hx2n.2.1 hx2n.2.2
        have hd3 := hdeg_R4 x₃ hx3R hx3n.1 hx3n.2.1 hx3n.2.2
        rcases miss_le_one_or hR hx3R hd3 hbR hcR hx3n.2.1.symm hx3n.2.2.symm hbc with hb | hc
        · exact diamond_no_c4 ho3 h12 h13 hx1n.2.1 h23 hx2n.2.1 hx3n.2.1
            (miss_le_one_all hR hx1R hd1 haR hx1n.1.symm hn1 hx2R h12.symm hx2n.1)
            (miss_le_one_all hR hx1R hd1 haR hx1n.1.symm hn1 hx3R h13.symm hx3n.1)
            (miss_le_one_all hR hx1R hd1 haR hx1n.1.symm hn1 hbR hx1n.2.1.symm hab.symm)
            (miss_le_one_all hR hx2R hd2 haR hx2n.1.symm hn2 hx3R h23.symm hx3n.1)
            (miss_le_one_all hR hx2R hd2 haR hx2n.1.symm hn2 hbR hx2n.2.1.symm hab.symm)
            hb
        · exact diamond_no_c4 ho3 h12 h13 hx1n.2.2 h23 hx2n.2.2 hx3n.2.2
            (miss_le_one_all hR hx1R hd1 haR hx1n.1.symm hn1 hx2R h12.symm hx2n.1)
            (miss_le_one_all hR hx1R hd1 haR hx1n.1.symm hn1 hx3R h13.symm hx3n.1)
            (miss_le_one_all hR hx1R hd1 haR hx1n.1.symm hn1 hcR hx1n.2.2.symm hac.symm)
            (miss_le_one_all hR hx2R hd2 haR hx2n.1.symm hn2 hx3R h23.symm hx3n.1)
            (miss_le_one_all hR hx2R hd2 haR hx2n.1.symm hn2 hcR hx2n.2.2.symm hac.symm)
            hc
      have hu3 : u ∈ R₃ := hR3_eq ▸ by simp
      have hv3 : v ∈ R₃ := hR3_eq ▸ by simp
      have hw3 : w ∈ R₃ := hR3_eq ▸ by simp
      rcases htwo_miss_a with ⟨hnu, hnv⟩ | ⟨hnu, hnw⟩ | ⟨hnv, hnw⟩
      · exact kill_pair hu3 hv3 hw3 huv huw hvw hnu hnv
      · exact kill_pair hu3 hw3 hv3 huw huv hvw.symm hnu hnw
      · exact kill_pair hv3 hw3 hu3 hvw huv.symm huw.symm hnv hnw
    · obtain ⟨x₁, x₂, x₃, hx1R, hx2R, hx3R, hx1_n, hx2_n, hx3_n, h12, h13, h23, hax1, hax2,
          hnax3, hdx1, hdx2, hdx3⟩ :
          ∃ x₁ x₂ x₃ : V, x₁ ∈ R ∧ x₂ ∈ R ∧ x₃ ∈ R ∧
            (x₁ ≠ a ∧ x₁ ≠ b ∧ x₁ ≠ c) ∧ (x₂ ≠ a ∧ x₂ ≠ b ∧ x₂ ≠ c) ∧
            (x₃ ≠ a ∧ x₃ ≠ b ∧ x₃ ≠ c) ∧ x₁ ≠ x₂ ∧ x₁ ≠ x₃ ∧ x₂ ≠ x₃ ∧
            G.Adj a x₁ ∧ G.Adj a x₂ ∧ ¬ G.Adj a x₃ ∧
            (G.neighborFinset x₁ ∩ R).card = 4 ∧ (G.neighborFinset x₂ ∩ R).card = 4 ∧
            (G.neighborFinset x₃ ∩ R).card = 4 := by
        have h_all3 : ¬ (G.Adj a u ∧ G.Adj a v ∧ G.Adj a w) := fun ⟨hau, hav, haw⟩ ↦ by
          have hsub : ({u, v, w} : Finset V) ⊆ G.neighborFinset a ∩ R := fun z hz ↦ by
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz
            rcases hz with rfl | rfl | rfl
            · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hau, huR⟩
            · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hav, hvR⟩
            · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr haw, hwR⟩
          have hc := Finset.card_le_card hsub
          rw [Finset.card_insert_of_notMem (by simp [huv, huw]), Finset.card_pair hvw, hdega] at hc
          omega
        by_cases hau : G.Adj a u <;> by_cases hav : G.Adj a v <;> by_cases haw : G.Adj a w
        · exact False.elim (h_all3 ⟨hau, hav, haw⟩)
        · exact ⟨u, v, w, huR, hvR, hwR, hu_n, hv_n, hw_n, huv, huw, hvw, hau, hav, haw,
            hdu, hdv, hdw⟩
        · exact ⟨u, w, v, huR, hwR, hvR, hu_n, hw_n, hv_n, huw, huv, hvw.symm, hau, haw, hav,
            hdu, hdw, hdv⟩
        · exact False.elim (htwo_miss_a (Or.inr (Or.inr ⟨fun h ↦ hav h.symm, fun h ↦ haw h.symm⟩)))
        · exact ⟨v, w, u, hvR, hwR, huR, hv_n, hw_n, hu_n, hvw, huv.symm, huw.symm, hav, haw, hau,
            hdv, hdw, hdu⟩
        · exact False.elim (htwo_miss_a (Or.inr (Or.inl ⟨fun h ↦ hau h.symm, fun h ↦ haw h.symm⟩)))
        · exact False.elim (htwo_miss_a (Or.inl ⟨fun h ↦ hau h.symm, fun h ↦ hav h.symm⟩))
        · exact False.elim (htwo_miss_a (Or.inl ⟨fun h ↦ hau h.symm, fun h ↦ hav h.symm⟩))
      have hx3_nR : ¬ G.Adj x₃ a := fun h ↦ hnax3 h.symm
      have hx3_b : G.Adj x₃ b := miss_le_one_all hR hx3R hdx3 haR hx3_n.1.symm hx3_nR hbR
        hx3_n.2.1.symm hab.symm
      have hx3_x1 : G.Adj x₃ x₁ := miss_le_one_all hR hx3R hdx3 haR hx3_n.1.symm hx3_nR hx1R
        h13 hx1_n.1
      have hx3_x2 : G.Adj x₃ x₂ := miss_le_one_all hR hx3R hdx3 haR hx3_n.1.symm hx3_nR hx2R
        h23 hx2_n.1
      have hp6_nx3 : ¬ G.Adj p₆ x₃ := (hp₆_R x₃ hx3R).not.mpr (by tauto)
      have hR6_eq : R = {a, b, c, x₁, x₂, x₃} := by
        symm
        apply Finset.eq_of_subset_of_card_le
        · intro z hz
          rcases Finset.mem_insert.mp hz with rfl | hz
          · exact haR
          · rcases Finset.mem_insert.mp hz with rfl | hz
            · exact hbR
            · rcases Finset.mem_insert.mp hz with rfl | hz
              · exact hcR
              · rcases Finset.mem_insert.mp hz with rfl | hz
                · exact hx1R
                · rcases Finset.mem_insert.mp hz with rfl | hz
                  · exact hx2R
                  · rw [Finset.mem_singleton.mp hz]; exact hx3R
        · have h5 : ({b, c, x₁, x₂, x₃} : Finset V).card = 5 := by
            rw [Finset.card_insert_of_notMem (by simp [hbc, hx1_n.2.1.symm, hx2_n.2.1.symm,
              hx3_n.2.1.symm]), Finset.card_insert_of_notMem (by simp [hx1_n.2.2.symm,
              hx2_n.2.2.symm, hx3_n.2.2.symm]), Finset.card_insert_of_notMem (by simp [h12, h13]),
              Finset.card_pair h23]
          rw [Finset.card_insert_of_notMem (by simp [hab, hac, hx1_n.1.symm, hx2_n.1.symm,
            hx3_n.1.symm]), h5, hR]
      have hb_hits_x : G.Adj b x₁ ∨ G.Adj b x₂ := by
        by_contra hneither
        rw [not_or] at hneither
        have hsub : G.neighborFinset b ∩ R ⊆ {c, x₃} := fun z hz ↦ by
          rw [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hz
          have hz_in : z ∈ ({a, b, c, x₁, x₂, x₃} : Finset V) := hR6_eq ▸ hz.2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz_in
          rcases hz_in with hza | hzb | hzc | hzx1 | hzx2 | hzx3
          · rw [hza] at hz; exact absurd hz.1.symm hab_adj
          · rw [hzb] at hz; exact absurd hz.1 (G.loopless.irrefl b)
          · exact Finset.mem_insert.mpr (Or.inl hzc)
          · rw [hzx1] at hz; exact absurd hz.1 hneither.1
          · rw [hzx2] at hz; exact absurd hz.1 hneither.2
          · exact Finset.mem_insert_of_mem (Finset.mem_singleton.mpr hzx3)
        have hc := Finset.card_le_card hsub
        have h2 := Finset.card_le_two (a := c) (b := x₃)
        omega
      have kill_bx : ∀ {x' : V}, x' ∈ R → x' ≠ a → x' ≠ b → x' ≠ x₃ →
          G.Adj a x' → G.Adj x₃ x' → G.Adj b x' → False := by
        intro x' hx'R hx'a hx'b hx'3 hax' hx3x' hbx'
        have hx'p6 : ¬ G.Adj p₆ x' := (hp₆_R x' hx'R).not.mpr (by tauto)
        exact diamond_no_house ho3 hx'b.symm hx3_n.2.1.symm hb_p6 hab.symm
          hx'3 (fun h ↦ hp6R (h ▸ hx'R)) hx'a
          (fun h ↦ hp6R (h ▸ hx3R)) hx3_n.1 ha_p6.symm
          hbx' hx3_b.symm hp6b.symm hx3x'.symm hax'.symm hp6a
          (fun h ↦ hab_adj h.symm) (fun h ↦ hx'p6 h.symm)
          (fun h ↦ hp6_nx3 h.symm) hx3_nR
      rcases hb_hits_x with hbx1 | hbx2
      · exact kill_bx hx1R hx1_n.1 hx1_n.2.1 h13 hax1 hx3_x1 hbx1
      · exact kill_bx hx2R hx2_n.1 hx2_n.2.1 h23 hax2 hx3_x2 hbx2

end Papers.arxiv_2509_26135
