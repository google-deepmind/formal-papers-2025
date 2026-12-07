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

public import Papers.arxiv_2509_26135.FourteenQutritEight

/-!
# Classification of 8-Vertex and Disconnected 14-Vertex 4-Regular `FOR(3)` Graphs

Complete graph-theoretic classification for Section IV.A.1 of
`arXiv:2509.26135v3` under standard Lean axioms, publicly re-exporting `FourteenQutritEight`:

1. Any 8-vertex 4-regular simple graph admitting a `FOR(3)` is triangle-free (since any triangle
   forces a diamond outside `{K_4}`, which forces an induced `houseGraph`), and hence isomorphic
   to `graphG8_6 ≅ K_{4,4}` (`fourRegular_card8_hasFOR3_iso_K44`).
2. Any disconnected 14-vertex 4-regular simple graph admits a `FOR(3)` if and only if it is
   isomorphic to `graphD6 ⊕g graphG8_6` or `graphD7a ⊕g graphD7a`
   (`disconnected_fourRegular_card14_hasFOR3_iff`).

## Main declarations

* `Papers.arxiv_2509_26135.fourRegular_card8_hasFOR3_iso_K44`
* `Papers.arxiv_2509_26135.disconnected_fourRegular_card14_hasFOR3_iff`

## Source correspondence

* Section IV.A.1 and Figure 11 in
  `GUPB-forbidden-induced-arXiv-v2.tex` (`arXiv:2509.26135v3`).
-/

@[expose] public section

namespace Papers.arxiv_2509_26135

open Finset SimpleGraph

private def mkFinEmbedding {m : ℕ} {V : Type*} {G : SimpleGraph (Fin m)} {H : SimpleGraph V}
    (g : Fin m → V) (hinj : Function.Injective g)
    (hrel : ∀ i j, H.Adj (g i) (g j) ↔ G.Adj i j) : G ↪g H := ⟨⟨g, hinj⟩, hrel _ _⟩

private def clique4_of_edges {V : Type*} {G : SimpleGraph V} {v0 v1 v2 v3 : V}
    (a01 : G.Adj v0 v1) (a02 : G.Adj v0 v2) (a03 : G.Adj v0 v3)
    (a12 : G.Adj v1 v2) (a13 : G.Adj v1 v3) (a23 : G.Adj v2 v3) : clique4Graph ↪g G :=
  have n01 : v0 ≠ v1 := a01.ne; have n02 : v0 ≠ v2 := a02.ne; have n03 : v0 ≠ v3 := a03.ne
  have n12 : v1 ≠ v2 := a12.ne; have n13 : v1 ≠ v3 := a13.ne; have n23 : v2 ≠ v3 := a23.ne
  have hC : ∀ i j : Fin 4, clique4Graph.Adj i j ↔ i ≠ j := by decide
  let vec : Fin 4 → V := fun i ↦ match i with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3
  mkFinEmbedding vec
    (fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [vec] at h <;>
        (first | rfl | exact False.elim (n01 h) | exact False.elim (n02 h) |
          exact False.elim (n03 h) | exact False.elim (n12 h) | exact False.elim (n13 h) |
          exact False.elim (n23 h) | exact False.elim (n01 h.symm) | exact False.elim (n02 h.symm) |
          exact False.elim (n03 h.symm) | exact False.elim (n12 h.symm) |
          exact False.elim (n13 h.symm) | exact False.elim (n23 h.symm)))
    (fun i j ↦ by
      rw [hC]
      fin_cases i <;> fin_cases j <;> dsimp [vec] <;>
        (first | exact iff_of_false (G.loopless.irrefl _) (by decide) |
          exact iff_of_true a01 (by decide) | exact iff_of_true a01.symm (by decide) |
          exact iff_of_true a02 (by decide) | exact iff_of_true a02.symm (by decide) |
          exact iff_of_true a03 (by decide) | exact iff_of_true a03.symm (by decide) |
          exact iff_of_true a12 (by decide) | exact iff_of_true a12.symm (by decide) |
          exact iff_of_true a13 (by decide) | exact iff_of_true a13.symm (by decide) |
          exact iff_of_true a23 (by decide) | exact iff_of_true a23.symm (by decide)))

private def house_of_edges {V : Type*} {G : SimpleGraph V} {v0 v1 v2 v3 v4 : V}
    (a01 : G.Adj v0 v1) (a02 : G.Adj v0 v2) (a03 : G.Adj v0 v3)
    (a12 : G.Adj v1 v2) (a14 : G.Adj v1 v4) (a34 : G.Adj v3 v4)
    (n04 : ¬ G.Adj v0 v4) (n13 : ¬ G.Adj v1 v3) (n23 : ¬ G.Adj v2 v3) (n24 : ¬ G.Adj v2 v4) :
    houseGraph ↪g G :=
  have n04' : v0 ≠ v4 := fun h ↦ n24 (h ▸ a02).symm
  have n13' : v1 ≠ v3 := fun h ↦ n23 (h ▸ a12).symm
  have n23' : v2 ≠ v3 := fun h ↦ n13 (h ▸ a12.symm).symm
  have n24' : v2 ≠ v4 := fun h ↦ n04 (h ▸ a02.symm).symm
  have hH : ∀ i j : Fin 5, houseGraph.Adj i j ↔
      (![![false, true, true, true, false],
         ![true, false, true, false, true],
         ![true, true, false, false, false],
         ![true, false, false, false, true],
         ![false, true, false, true, false]] : Fin 5 → Fin 5 → Bool) i j = true := by decide
  let vec : Fin 5 → V :=
    fun i ↦ match i with | 0 => v0 | 1 => v1 | 2 => v2 | 3 => v3 | 4 => v4
  mkFinEmbedding vec
    (fun i j h ↦ by
      fin_cases i <;> fin_cases j <;> dsimp [vec] at h <;>
        (first | rfl | exact False.elim (a01.ne h) | exact False.elim (a02.ne h) |
          exact False.elim (a03.ne h) | exact False.elim (a12.ne h) | exact False.elim (a14.ne h) |
          exact False.elim (a34.ne h) | exact False.elim (n04' h) | exact False.elim (n13' h) |
          exact False.elim (n23' h) | exact False.elim (n24' h) |
          exact False.elim (a01.ne h.symm) | exact False.elim (a02.ne h.symm) |
          exact False.elim (a03.ne h.symm) | exact False.elim (a12.ne h.symm) |
          exact False.elim (a14.ne h.symm) | exact False.elim (a34.ne h.symm) |
          exact False.elim (n04' h.symm) | exact False.elim (n13' h.symm) |
          exact False.elim (n23' h.symm) | exact False.elim (n24' h.symm)))
    (fun i j ↦ by
      rw [hH]
      fin_cases i <;> fin_cases j <;> dsimp [vec] <;>
        (first | exact iff_of_false (G.loopless.irrefl _) (by decide) |
          exact iff_of_true a01 (by decide) | exact iff_of_true a01.symm (by decide) |
          exact iff_of_true a02 (by decide) | exact iff_of_true a02.symm (by decide) |
          exact iff_of_true a03 (by decide) | exact iff_of_true a03.symm (by decide) |
          exact iff_of_true a12 (by decide) | exact iff_of_true a12.symm (by decide) |
          exact iff_of_true a14 (by decide) | exact iff_of_true a14.symm (by decide) |
          exact iff_of_true a34 (by decide) | exact iff_of_true a34.symm (by decide) |
          exact iff_of_false n04 (by decide) |
          exact iff_of_false (fun h ↦ n04 h.symm) (by decide) |
          exact iff_of_false n13 (by decide) |
          exact iff_of_false (fun h ↦ n13 h.symm) (by decide) |
          exact iff_of_false n23 (by decide) |
          exact iff_of_false (fun h ↦ n23 h.symm) (by decide) |
          exact iff_of_false n24 (by decide) |
          exact iff_of_false (fun h ↦ n24 h.symm) (by decide)))

private lemma sum_inter_card {V : Type*} [DecidableEq V] (G : SimpleGraph V)
    [G.LocallyFinite] (S T : Finset V) :
    ∑ u ∈ S, (G.neighborFinset u ∩ T).card = ∑ v ∈ T, (G.neighborFinset v ∩ S).card := by
  classical
  have hl : ∑ u ∈ S, (G.neighborFinset u ∩ T).card = ∑ u ∈ S, ∑ v ∈ T,
      if G.Adj u v then 1 else 0 := sum_congr rfl fun u _ ↦ by
    rw [← card_filter]; congr 1; ext v; simp [G.mem_neighborFinset, and_comm]
  have hr : ∑ v ∈ T, (G.neighborFinset v ∩ S).card = ∑ v ∈ T, ∑ u ∈ S,
      if G.Adj u v then 1 else 0 := sum_congr rfl fun v _ ↦ by
    rw [← card_filter]; congr 1; ext u; simp [G.mem_neighborFinset, G.adj_comm, and_comm]
  rw [hl, hr, sum_comm]

private lemma isRegularOfDegree_component {V : Type*} {G : SimpleGraph V} [G.LocallyFinite]
    {r : ℕ} (hreg : G.IsRegularOfDegree r) (c : G.ConnectedComponent)
    [c.toSimpleGraph.LocallyFinite] : c.toSimpleGraph.IsRegularOfDegree r := by
  classical
  rintro ⟨v, hv⟩; rw [degree, ← hreg v, degree]
  refine card_nbij Subtype.val
    (fun w hw ↦ (G.mem_neighborFinset v w.1).mpr ((c.toSimpleGraph_adj hv w.2).mp
      ((c.toSimpleGraph.mem_neighborFinset ⟨v, hv⟩ w).mp hw)))
    (fun _ _ _ _ h ↦ Subtype.ext h) fun w hw ↦ ?_
  have hadj := (G.mem_neighborFinset v w).mp hw; have hwc := c.mem_supp_of_adj_mem_supp hv hadj
  exact ⟨⟨w, hwc⟩, (c.toSimpleGraph.mem_neighborFinset ⟨v, hv⟩ ⟨w, hwc⟩).mpr
    ((c.toSimpleGraph_adj hv hwc).mpr hadj), rfl⟩

private lemma diamond_kills_eight_fourRegular {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (hcard : Fintype.card V = 8) (hreg : G.IsRegularOfDegree 4)
    (hH5 : IsEmpty (houseGraph ↪g G)) {a b c d : V} (hab : G.Adj a b) (hac : G.Adj a c)
    (had : G.Adj a d) (hbc : G.Adj b c) (hbd : G.Adj b d) (hcd : ¬ G.Adj c d)
    (hcd_ne : c ≠ d) : False := by
  classical
  let S : Finset V := {a, b, c, d}; let Q : Finset V := Sᶜ
  have hS : S.card = 4 := by
    rw [card_insert_of_notMem (by simp [hab.ne, hac.ne, had.ne]),
      card_insert_of_notMem (by simp [hbc.ne, hbd.ne]), card_pair hcd_ne]
  have hQ : Q.card = 4 := by dsimp [Q]; rw [card_compl, hcard, hS]
  have hsplit (v : V) : (G.neighborFinset v ∩ S).card + (G.neighborFinset v ∩ Q).card = 4 := by
    have hd : Disjoint (G.neighborFinset v ∩ S) (G.neighborFinset v ∩ Q) :=
      disjoint_compl_right.mono inter_subset_right inter_subset_right
    rw [← card_union_of_disjoint hd, ← inter_union_distrib_left, union_compl, inter_univ,
      ← degree, hreg v]
  have hS_a : G.neighborFinset a ∩ S = {b, c, d} := by
    ext z; simp only [mem_inter, G.mem_neighborFinset, S, mem_insert, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
      · exact absurd hz (G.loopless.irrefl _)
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl) <;> simp [hab, hac, had]
  have hS_b : G.neighborFinset b ∩ S = {a, c, d} := by
    ext z; simp only [mem_inter, G.mem_neighborFinset, S, mem_insert, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact absurd hz (G.loopless.irrefl _)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl) <;> simp [hab.symm, hbc, hbd]
  have hS_c : G.neighborFinset c ∩ S = {a, b} := by
    ext z; simp only [mem_inter, G.mem_neighborFinset, S, mem_insert, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hz (G.loopless.irrefl _)
      · exact absurd hz hcd
    · rintro (rfl | rfl) <;> simp [hac.symm, hbc.symm]
  have hS_d : G.neighborFinset d ∩ S = {a, b} := by
    ext z; simp only [mem_inter, G.mem_neighborFinset, S, mem_insert, mem_singleton]
    refine ⟨?_, ?_⟩
    · rintro ⟨hz, rfl | rfl | rfl | rfl⟩
      · exact Or.inl rfl
      · exact Or.inr rfl
      · exact absurd hz.symm hcd
      · exact absurd hz (G.loopless.irrefl _)
    · rintro (rfl | rfl) <;> simp [had.symm, hbd.symm]
  have hQa : (G.neighborFinset a ∩ Q).card = 1 := by
    have := hsplit a
    rw [hS_a, card_insert_of_notMem (by simp [hbc.ne, hbd.ne]), card_pair hcd_ne] at this; omega
  have hQb : (G.neighborFinset b ∩ Q).card = 1 := by
    have := hsplit b
    rw [hS_b, card_insert_of_notMem (by simp [hac.ne, had.ne]), card_pair hcd_ne] at this; omega
  have hQc : (G.neighborFinset c ∩ Q).card = 2 := by
    have := hsplit c; rw [hS_c, card_pair hab.ne] at this; omega
  have hQd : (G.neighborFinset d ∩ Q).card = 2 := by
    have := hsplit d; rw [hS_d, card_pair hab.ne] at this; omega
  have hsum_SQ : ∑ s ∈ S, (G.neighborFinset s ∩ Q).card = 6 := by
    rw [sum_insert (by simp [hab.ne, hac.ne, had.ne]),
      sum_insert (by simp [hbc.ne, hbd.ne]), sum_pair hcd_ne, hQa, hQb, hQc, hQd]
    norm_num
  have hsum_QQ : ∑ q ∈ Q, (G.neighborFinset q ∩ Q).card = 10 := by
    have h1 : ∑ x ∈ Q, (G.neighborFinset x ∩ S).card = 6 :=
      (sum_inter_card G S Q).symm.trans hsum_SQ
    have h2 : ∑ q ∈ Q, ((G.neighborFinset q ∩ S).card + (G.neighborFinset q ∩ Q).card) = 16 := by
      rw [sum_congr rfl fun q _ ↦ hsplit q, sum_const, hQ]; rfl
    rw [sum_add_distrib, h1] at h2; omega
  have hQ_non_edge : ∃ x ∈ Q, ∃ y ∈ Q, x ≠ y ∧ ¬ G.Adj x y := by
    by_contra hnone; push Not at hnone
    have h12 : ∑ q ∈ Q, (G.neighborFinset q ∩ Q).card = 12 := by
      have h3 (q : V) (hq : q ∈ Q) : G.neighborFinset q ∩ Q = Q \ {q} := by
        ext z; simp only [mem_inter, G.mem_neighborFinset, mem_sdiff, mem_singleton]
        exact ⟨fun ⟨hqz, hz⟩ ↦ ⟨hz, hqz.ne.symm⟩,
          fun ⟨hz, hzq⟩ ↦ ⟨hnone q hq z hz fun h ↦ hzq h.symm, hz⟩⟩
      have h4 (q : V) (hq : q ∈ Q) : (G.neighborFinset q ∩ Q).card = 3 := by
        rw [h3 q hq, card_sdiff_of_subset (singleton_subset_iff.mpr hq), card_singleton, hQ]
      rw [sum_congr rfl h4, sum_const, hQ]; rfl
    omega
  obtain ⟨x, hxQ, y, hyQ, hxy_ne, hxy⟩ := hQ_non_edge
  obtain ⟨p, q, hpq_ne, hQ_sdiff⟩ := card_eq_two.mp (show (Q \ {x, y}).card = 2 by
    rw [card_sdiff_of_subset (insert_subset_iff.mpr ⟨hxQ, singleton_subset_iff.mpr hyQ⟩),
      card_pair hxy_ne, hQ])
  have hp_m := mem_sdiff.mp (hQ_sdiff ▸ mem_insert_self p {q})
  have hq_m := mem_sdiff.mp (hQ_sdiff ▸ mem_insert_of_mem (mem_singleton_self q))
  have hpQ : p ∈ Q := hp_m.1; have hqQ : q ∈ Q := hq_m.1
  have hpx_ne : p ≠ x := fun h ↦ hp_m.2 (by simp [h])
  have hpy_ne : p ≠ y := fun h ↦ hp_m.2 (by simp [h])
  have hqx_ne : q ≠ x := fun h ↦ hq_m.2 (by simp [h])
  have hqy_ne : q ≠ y := fun h ↦ hq_m.2 (by simp [h])
  have hQ_eq : Q = {p, q, x, y} := by
    ext z; simp only [mem_insert, mem_singleton]
    refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
    · by_cases hzx : z = x; · exact Or.inr (Or.inr (Or.inl hzx))
      by_cases hzy : z = y; · exact Or.inr (Or.inr (Or.inr hzy))
      have hzm : z ∈ ({p, q} : Finset V) := hQ_sdiff ▸ mem_sdiff.mpr ⟨hz, by simp [hzx, hzy]⟩
      rcases mem_insert.mp hzm with rfl | hzq; · exact Or.inl rfl
      · rw [mem_singleton] at hzq; exact Or.inr (Or.inl hzq)
    · rcases hz with rfl | rfl | rfl | rfl <;> assumption
  have hdegQ_le : ∀ w ∈ Q, (G.neighborFinset w ∩ Q).card ≤ if w = x ∨ w = y then 2 else 3 := by
    intro w hw; split_ifs with hxyw
    · refine (card_le_card (s := G.neighborFinset w ∩ Q) (t := Q \ {x, y}) fun z hz ↦ ?_).trans
        (by rw [hQ_sdiff, card_pair hpq_ne])
      rcases mem_inter.mp hz with ⟨hzw, hzQ⟩; rw [G.mem_neighborFinset] at hzw
      refine mem_sdiff.mpr ⟨hzQ, ?_⟩
      rcases hxyw with rfl | rfl <;> simp only [mem_insert, mem_singleton]
      · rintro (rfl | rfl) <;> [exact G.loopless.irrefl _ hzw; exact hxy hzw]
      · rintro (rfl | rfl) <;> [exact hxy hzw.symm; exact G.loopless.irrefl _ hzw]
    · refine (card_le_card (s := G.neighborFinset w ∩ Q) (t := Q \ {w}) fun z hz ↦ ?_).trans
        (by rw [card_sdiff_of_subset (singleton_subset_iff.mpr hw), card_singleton, hQ])
      rcases mem_inter.mp hz with ⟨hzw, hzQ⟩; rw [G.mem_neighborFinset] at hzw
      exact mem_sdiff.mpr ⟨hzQ, fun he ↦ G.loopless.irrefl _ (mem_singleton.mp he ▸ hzw)⟩
  have hQ_sum_eq : (G.neighborFinset p ∩ Q).card + (G.neighborFinset q ∩ Q).card +
      (G.neighborFinset x ∩ Q).card + (G.neighborFinset y ∩ Q).card = 10 := by
    rw [← hsum_QQ, hQ_eq, sum_insert (by simp [hpq_ne, hpx_ne, hpy_ne]),
      sum_insert (by simp [hqx_ne, hqy_ne]), sum_pair hxy_ne]; omega
  have hpQ3 := hdegQ_le p hpQ; have hqQ3 := hdegQ_le q hqQ
  have hxQ2 := hdegQ_le x hxQ; have hyQ2 := hdegQ_le y hyQ
  simp only [hpx_ne, hpy_ne, hqx_ne, hqy_ne, or_self, ite_false] at hpQ3 hqQ3
  simp only [or_true, true_or, ite_true] at hxQ2 hyQ2
  have hdegQ_x : (G.neighborFinset x ∩ Q).card = 2 := by omega
  have hdegQ_y : (G.neighborFinset y ∩ Q).card = 2 := by omega
  have hdegQ_p : (G.neighborFinset p ∩ Q).card = 3 := by omega
  have hdegQ_q : (G.neighborFinset q ∩ Q).card = 3 := by omega
  have hdegS_x : (G.neighborFinset x ∩ S).card = 2 := by have := hsplit x; omega
  have hdegS_y : (G.neighborFinset y ∩ S).card = 2 := by have := hsplit y; omega
  have hdegS_p : (G.neighborFinset p ∩ S).card = 1 := by have := hsplit p; omega
  have hdegS_q : (G.neighborFinset q ∩ S).card = 1 := by have := hsplit q; omega
  have hadj_of_degQ3 {w : V} (hw : w ∈ Q) (h3 : (G.neighborFinset w ∩ Q).card = 3)
      {z : V} (hz : z ∈ Q) (hzw : z ≠ w) : G.Adj w z := by
    have heq : G.neighborFinset w ∩ Q = Q \ {w} := eq_of_subset_of_card_le
      (fun t ht ↦ mem_sdiff.mpr ⟨(mem_inter.mp ht).2, fun hm ↦
        G.loopless.irrefl w (mem_singleton.mp hm ▸ (G.mem_neighborFinset w t).mp
          (mem_inter.mp ht).1)⟩)
      (by rw [card_sdiff_of_subset (singleton_subset_iff.mpr hw), card_singleton, hQ, h3])
    exact (G.mem_neighborFinset w z).mp
      (mem_inter.mp (heq.symm ▸ mem_sdiff.mpr ⟨hz, by simp [hzw]⟩)).1
  have hpx : G.Adj p x := hadj_of_degQ3 hpQ hdegQ_p hxQ hpx_ne.symm
  have hpy : G.Adj p y := hadj_of_degQ3 hpQ hdegQ_p hyQ hpy_ne.symm
  have hqx : G.Adj q x := hadj_of_degQ3 hqQ hdegQ_q hxQ hqx_ne.symm
  have hqy : G.Adj q y := hadj_of_degQ3 hqQ hdegQ_q hyQ hqy_ne.symm
  obtain ⟨qa, hqa_eq⟩ := card_eq_one.mp hQa
  obtain ⟨qb, hqb_eq⟩ := card_eq_one.mp hQb
  have ha_qa : G.Adj a qa := (G.mem_neighborFinset a qa).mp
    (mem_inter.mp (hqa_eq ▸ mem_singleton_self qa)).1
  have hqaQ : qa ∈ Q := (mem_inter.mp (hqa_eq ▸ mem_singleton_self qa)).2
  have hb_qb : G.Adj b qb := (G.mem_neighborFinset b qb).mp
    (mem_inter.mp (hqb_eq ▸ mem_singleton_self qb)).1
  have hqbQ : qb ∈ Q := (mem_inter.mp (hqb_eq ▸ mem_singleton_self qb)).2
  have ha_only : ∀ w ∈ Q, G.Adj a w → w = qa := fun w hw haw ↦
    mem_singleton.mp (hqa_eq ▸ mem_inter.mpr ⟨(G.mem_neighborFinset a w).mpr haw, hw⟩)
  have hb_only : ∀ w ∈ Q, G.Adj b w → w = qb := fun w hw hbw ↦
    mem_singleton.mp (hqb_eq ▸ mem_inter.mpr ⟨(G.mem_neighborFinset b w).mpr hbw, hw⟩)
  by_cases hqab : qa = qb
  · subst hqab
    have hnot_p : qa ≠ p := fun h ↦ by
      have hle : ({a, b} : Finset V) ⊆ G.neighborFinset p ∩ S := fun z hz ↦ by
        rcases mem_insert.mp hz with rfl | hz'
        · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (h ▸ ha_qa.symm), by simp [S]⟩
        · rw [mem_singleton.mp hz']
          exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (h ▸ hb_qb.symm), by simp [S]⟩
      have := card_le_card hle; rw [card_pair hab.ne, hdegS_p] at this; omega
    have hnot_q : qa ≠ q := fun h ↦ by
      have hle : ({a, b} : Finset V) ⊆ G.neighborFinset q ∩ S := fun z hz ↦ by
        rcases mem_insert.mp hz with rfl | hz'
        · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (h ▸ ha_qa.symm), by simp [S]⟩
        · rw [mem_singleton.mp hz']
          exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (h ▸ hb_qb.symm), by simp [S]⟩
      have := card_le_card hle; rw [card_pair hab.ne, hdegS_q] at this; omega
    have hqa_xy : qa = x ∨ qa = y := by
      rw [hQ_eq] at hqaQ; simp only [mem_insert, mem_singleton] at hqaQ; tauto
    have case_eq (v' : V) (hvQ : v' ∈ Q) (hune : qa ≠ v') (hno : ¬ G.Adj qa v')
        (hpv' : G.Adj p v') (hp_qa : G.Adj p qa)
        (hSu : (G.neighborFinset qa ∩ S).card = 2)
        (hSv : (G.neighborFinset v' ∩ S).card = 2) : False := by
      have hqa_S : G.neighborFinset qa ∩ S = {a, b} := (eq_of_subset_of_card_le
        (fun z hz ↦ by
          rcases mem_insert.mp hz with rfl | hz'
          · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr ha_qa.symm, by simp [S]⟩
          · rw [mem_singleton.mp hz']
            exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hb_qb.symm, by simp [S]⟩)
        (by rw [hSu, card_pair hab.ne])).symm
      have hnc : ¬ G.Adj c qa := fun h ↦ by
        have hm : c ∈ ({a, b} : Finset V) :=
          hqa_S ▸ mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm, by simp [S]⟩
        simp [hac.ne.symm, hbc.ne.symm] at hm
      have hnd : ¬ G.Adj d qa := fun h ↦ by
        have hm : d ∈ ({a, b} : Finset V) :=
          hqa_S ▸ mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h.symm, by simp [S]⟩
        simp [had.ne.symm, hbd.ne.symm] at hm
      have hnv'_a : ¬ G.Adj v' a := fun h ↦ hune (ha_only v' hvQ h.symm).symm
      have hnv'_b : ¬ G.Adj v' b := fun h ↦ hune (hb_only v' hvQ h.symm).symm
      have hv'_S : G.neighborFinset v' ∩ S = {c, d} := eq_of_subset_of_card_le
        (fun z hz ↦ by
          rcases mem_inter.mp hz with ⟨hyz, hzS⟩; simp only [S, mem_insert, mem_singleton] at hzS
          rcases hzS with rfl | rfl | hzc | hzd
          · exact absurd ((G.mem_neighborFinset _ _).mp hyz) hnv'_a
          · exact absurd ((G.mem_neighborFinset _ _).mp hyz) hnv'_b
          · simp [hzc]
          · simp [hzd])
        (by rw [hSv, card_pair hcd_ne])
      have hcy' : G.Adj c v' := ((G.mem_neighborFinset v' c).mp
        (mem_inter.mp (hv'_S.symm ▸ mem_insert_self c {d})).1).symm
      have hdy' : G.Adj d v' := ((G.mem_neighborFinset v' d).mp
        (mem_inter.mp (hv'_S.symm ▸ mem_insert_of_mem (mem_singleton_self d))).1).symm
      have hnp_a : ¬ G.Adj p a := fun h ↦ hnot_p (ha_only p hpQ h.symm).symm
      have hnp_b : ¬ G.Adj p b := fun h ↦ hnot_p (hb_only p hpQ h.symm).symm
      obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset p ∩ S).card)
      rcases mem_inter.mp hz with ⟨hpz, hzS⟩; rw [G.mem_neighborFinset] at hpz
      simp only [S, mem_insert, mem_singleton] at hzS
      rcases hzS with rfl | rfl | hzc | hzd
      · exact absurd hpz hnp_a
      · exact absurd hpz hnp_b
      · rw [hzc] at hpz
        exact hH5.false (house_of_edges hpz hpv' hp_qa hcy' hac.symm ha_qa.symm
          hnp_a hnc (fun h ↦ hno h.symm) hnv'_a)
      · rw [hzd] at hpz
        exact hH5.false (house_of_edges hpz hpv' hp_qa hdy' had.symm ha_qa.symm
          hnp_a hnd (fun h ↦ hno h.symm) hnv'_a)
    rcases hqa_xy with rfl | rfl
    · exact case_eq y hyQ hxy_ne hxy hpy hpx hdegS_x hdegS_y
    · exact case_eq x hxQ hxy_ne.symm (fun h ↦ hxy h.symm) hpx hpy hdegS_y hdegS_x
  · by_cases hadj_q : G.Adj qa qb
    · have hna_qb : ¬ G.Adj a qb := fun h ↦ hqab (ha_only qb hqbQ h).symm
      have hnb_qa : ¬ G.Adj b qa := fun h ↦ hqab (hb_only qa hqaQ h)
      have hdeg_le : (G.neighborFinset qa ∩ S).card + (G.neighborFinset qb ∩ S).card ≤ 3 := by
        have hnot : ¬ ((qa = x ∨ qa = y) ∧ (qb = x ∨ qb = y)) := fun ⟨h1, h2⟩ ↦ by
          rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl <;>
            first | exact hqab rfl | exact hxy hadj_q | exact hxy hadj_q.symm
        have hda : (G.neighborFinset qa ∩ S).card ≤ if qa = x ∨ qa = y then 2 else 1 := by
          rw [hQ_eq] at hqaQ; simp only [mem_insert, mem_singleton] at hqaQ
          rcases hqaQ with rfl | rfl | rfl | rfl <;>
            simp [hdegS_p, hdegS_q, hdegS_x, hdegS_y, hpx_ne, hpy_ne, hqx_ne, hqy_ne]
        have hdb : (G.neighborFinset qb ∩ S).card ≤ if qb = x ∨ qb = y then 2 else 1 := by
          rw [hQ_eq] at hqbQ; simp only [mem_insert, mem_singleton] at hqbQ
          rcases hqbQ with rfl | rfl | rfl | rfl <;>
            simp [hdegS_p, hdegS_q, hdegS_x, hdegS_y, hpx_ne, hpy_ne, hqx_ne, hqy_ne]
        split_ifs at hda hdb with h1 h2
        · exact absurd ⟨h1, h2⟩ hnot
        · omega
        · omega
        · omega
      have hmiss : ∃ z ∈ ({c, d} : Finset V), ¬ G.Adj qa z ∧ ¬ G.Adj qb z := by
        by_contra hnone; push Not at hnone
        have hsub : {c, d} ⊆ (G.neighborFinset qa ∩ {c, d}) ∪ (G.neighborFinset qb ∩ {c, d}) :=
          fun z hz ↦ by
            by_cases h1 : G.Adj qa z
            · exact mem_union_left _ (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h1, hz⟩)
            · exact mem_union_right _
                (mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr (hnone z hz h1), hz⟩)
        have hsub_add (v qv : V) (hvS : v ∈ S) (hvq : G.Adj v qv) (hncd : v ≠ c ∧ v ≠ d) :
            (G.neighborFinset qv ∩ {c, d}).card + 1 ≤ (G.neighborFinset qv ∩ S).card := by
          have hin : v ∈ G.neighborFinset qv ∩ S :=
            mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hvq.symm, hvS⟩
          have hsub' : insert v (G.neighborFinset qv ∩ {c, d}) ⊆ G.neighborFinset qv ∩ S :=
            insert_subset_iff.mpr ⟨hin, fun z hz ↦ mem_inter.mpr ⟨(mem_inter.mp hz).1, by
              have h2 := (mem_inter.mp hz).2
              simp only [S, mem_insert, mem_singleton] at h2 ⊢; tauto⟩⟩
          have hc := card_le_card hsub'
          rw [card_insert_of_notMem (fun h ↦ by
            have := (mem_inter.mp h).2; simp [hncd.1, hncd.2] at this)] at hc
          exact hc
        have hc_le := (card_le_card hsub).trans (card_union_le _ _)
        have := hsub_add a qa (by simp [S]) ha_qa ⟨hac.ne, had.ne⟩
        have := hsub_add b qb (by simp [S]) hb_qb ⟨hbc.ne, hbd.ne⟩
        rw [card_pair hcd_ne] at hc_le; omega
      obtain ⟨z, hz_cd, hnqa_z, hnqb_z⟩ := hmiss
      rcases mem_insert.mp hz_cd with rfl | hz_d
      · exact hH5.false (house_of_edges hab hac ha_qa hbc hb_qb hadj_q
          hna_qb hnb_qa (fun h ↦ hnqa_z h.symm) (fun h ↦ hnqb_z h.symm))
      · rw [mem_singleton.mp hz_d] at hnqa_z hnqb_z
        exact hH5.false (house_of_edges hab had ha_qa hbd hb_qb hadj_q
          hna_qb hnb_qa (fun h ↦ hnqa_z h.symm) (fun h ↦ hnqb_z h.symm))
    · have hqa_xy : qa = x ∨ qa = y := by
        by_contra hnot
        have h3 : (G.neighborFinset qa ∩ Q).card = 3 := by
          rw [hQ_eq] at hqaQ; simp only [mem_insert, mem_singleton] at hqaQ
          rcases hqaQ with rfl | rfl | rfl | rfl
          · exact hdegQ_p
          · exact hdegQ_q
          · exact absurd (Or.inl rfl) hnot
          · exact absurd (Or.inr rfl) hnot
        exact hadj_q (hadj_of_degQ3 hqaQ h3 hqbQ (Ne.symm hqab))
      have hqb_xy : qb = x ∨ qb = y := by
        by_contra hnot
        have h3 : (G.neighborFinset qb ∩ Q).card = 3 := by
          rw [hQ_eq] at hqbQ; simp only [mem_insert, mem_singleton] at hqbQ
          rcases hqbQ with rfl | rfl | rfl | rfl
          · exact hdegQ_p
          · exact hdegQ_q
          · exact absurd (Or.inl rfl) hnot
          · exact absurd (Or.inr rfl) hnot
        exact hadj_q (hadj_of_degQ3 hqbQ h3 hqaQ hqab).symm
      have hp_qa : G.Adj p qa := by rcases hqa_xy with rfl | rfl <;> [exact hpx; exact hpy]
      have hp_qb : G.Adj p qb := by rcases hqb_xy with rfl | rfl <;> [exact hpx; exact hpy]
      have hna_p : ¬ G.Adj a p := fun h ↦ by
        have := ha_only p hpQ h; rcases hqa_xy with rfl | rfl <;>
          [exact hpx_ne this; exact hpy_ne this]
      have hnb_p : ¬ G.Adj b p := fun h ↦ by
        have := hb_only p hpQ h; rcases hqb_xy with rfl | rfl <;>
          [exact hpx_ne this; exact hpy_ne this]
      have hna_qb : ¬ G.Adj a qb := fun h ↦ hqab (ha_only qb hqbQ h).symm
      have hnb_qa : ¬ G.Adj b qa := fun h ↦ hqab (hb_only qa hqaQ h)
      obtain ⟨z, hz⟩ := card_pos.mp (by omega : 0 < (G.neighborFinset p ∩ S).card)
      rcases mem_inter.mp hz with ⟨hpz, hzS⟩; rw [G.mem_neighborFinset] at hpz
      have hzd (z' : V) (hpz' : G.Adj p z') (haz' : G.Adj a z') (hbz' : G.Adj b z')
          (hzc : (G.neighborFinset z' ∩ Q).card = 2) : False := by
        have hnot : ¬ (G.Adj z' qa ∧ G.Adj z' qb) := fun ⟨h1, h2⟩ ↦ by
          have h3 : ({p, qa, qb} : Finset V) ⊆ G.neighborFinset z' ∩ Q := fun w hw ↦ by
            simp only [mem_insert, mem_singleton] at hw
            rcases hw with rfl | rfl | rfl
            · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr hpz'.symm, hpQ⟩
            · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h1, hqaQ⟩
            · exact mem_inter.mpr ⟨(G.mem_neighborFinset _ _).mpr h2, hqbQ⟩
          have hc3 := card_le_card h3
          have hp_ne_qa : p ≠ qa := fun h ↦ hna_p (h ▸ ha_qa)
          have hp_ne_qb : p ≠ qb := fun h ↦ hnb_p (h ▸ hb_qb)
          rw [card_insert_of_notMem (by simp [hp_ne_qa, hp_ne_qb]), card_pair hqab] at hc3; omega
        by_cases hzq : G.Adj z' qa
        · have hzb : ¬ G.Adj z' qb := fun h ↦ hnot ⟨hzq, h⟩
          exact hH5.false (house_of_edges hbz' hab.symm hb_qb haz'.symm hpz'.symm
            hp_qb.symm hnb_p hzb hna_qb hna_p)
        · exact hH5.false (house_of_edges haz' hab ha_qa hbz'.symm hpz'.symm
            hp_qa.symm hna_p hzq hnb_qa hnb_p)
      simp only [S, mem_insert, mem_singleton] at hzS
      rcases hzS with rfl | rfl | hzc | hzd'
      · exact absurd hpz.symm hna_p
      · exact absurd hpz.symm hnb_p
      · rw [hzc] at hpz; exact hzd c hpz hac hbc hQc
      · rw [hzd'] at hpz; exact hzd d hpz had hbd hQd

/-- Every 8-vertex 4-regular simple graph admitting a `FOR(3)` is isomorphic to `graphG8_6`
(`K_{4,4}`). -/
theorem fourRegular_card8_hasFOR3_iso_K44 {V : Type*} [Fintype V] {G : SimpleGraph V}
    [G.LocallyFinite] (hcard : Fintype.card V = 8) (hreg : G.IsRegularOfDegree 4)
    (hFOR : HasFOR G 3) : Nonempty (G ≃g graphG8_6) := by
  classical
  have ho3 := hasFOR3_imp_isO3Free hFOR
  have hnotri : ∀ u v w : V, G.Adj u v → G.Adj u w → ¬ G.Adj v w := fun u v w huv huw hvw ↦ by
    let T : Finset V := {u, v, w}; let R : Finset V := Tᶜ
    have hT : T.card = 3 := by
      rw [card_insert_of_notMem (by simp [huv.ne, huw.ne]), card_pair hvw.ne]
    have hR : R.card = 5 := by dsimp [R]; rw [card_compl, hcard, hT]
    have hdeg_out (x y z : V) (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : y ≠ z)
        (hTx : T = {x, y, z}) : (G.neighborFinset x \ T).card = 2 := by
      have hsub : G.neighborFinset x ∩ T = {y, z} := by
        ext q; simp only [mem_inter, G.mem_neighborFinset, hTx, mem_insert, mem_singleton]
        refine ⟨fun ⟨hqx, hq⟩ ↦ ?_, ?_⟩
        · rcases hq with rfl | rfl | rfl
          · exact absurd hqx (G.loopless.irrefl _)
          · exact Or.inl rfl
          · exact Or.inr rfl
        · rintro (rfl | rfl) <;> simp [hxy, hxz]
      have := card_sdiff_add_card_inter (G.neighborFinset x) T
      rw [hsub, card_pair hyz, ← degree, hreg x] at this; omega
    have hAu := hdeg_out u v w huv huw hvw.ne rfl
    have hAv := hdeg_out v u w huv.symm hvw huw.ne (by ext q; simp [T]; tauto)
    have hAw := hdeg_out w u v huw.symm hvw.symm huv.ne (by ext q; simp [T]; tauto)
    have hkill {x y z : V} (hzT : z ∈ T) (hxy : G.Adj x y) (hxz : G.Adj x z) (hyz : G.Adj y z)
        (hnd : ¬ Disjoint (G.neighborFinset x \ T) (G.neighborFinset y \ T)) : False := by
      obtain ⟨d, hdx, hdy⟩ := not_disjoint_iff.mp hnd
      have hxd := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hdx).1
      have hyd := (G.mem_neighborFinset _ _).mp (mem_sdiff.mp hdy).1
      have hzd : ¬ G.Adj z d := fun h ↦ ho3.1.false (clique4_of_edges hxy hxz hxd hyz hyd h)
      exact diamond_kills_eight_fourRegular hcard hreg ho3.2.1 hxy hxz hxd hyz hyd hzd
        (fun h ↦ (mem_sdiff.mp hdx).2 (h ▸ hzT))
    by_cases d1 : ¬ Disjoint (G.neighborFinset u \ T) (G.neighborFinset v \ T)
    · exact hkill (by simp [T]) huv huw hvw d1
    · by_cases d2 : ¬ Disjoint (G.neighborFinset u \ T) (G.neighborFinset w \ T)
      · exact hkill (by simp [T]) huw huv hvw.symm d2
      · by_cases d3 : ¬ Disjoint (G.neighborFinset v \ T) (G.neighborFinset w \ T)
        · exact hkill (by simp [T]) hvw huv.symm huw.symm d3
        · rw [not_not] at d1 d2 d3
          have hsubR : (G.neighborFinset u \ T) ∪ (G.neighborFinset v \ T) ∪
              (G.neighborFinset w \ T) ⊆ R := union_subset_iff.mpr ⟨union_subset_iff.mpr
            ⟨fun x hx ↦ mem_compl.mpr (mem_sdiff.mp hx).2,
              fun x hx ↦ mem_compl.mpr (mem_sdiff.mp hx).2⟩,
            fun x hx ↦ mem_compl.mpr (mem_sdiff.mp hx).2⟩
          have hc6 := card_le_card hsubR
          rw [card_union_of_disjoint (disjoint_union_left.mpr ⟨d2, d3⟩),
            card_union_of_disjoint d1, hAu, hAv, hAw, hR] at hc6
          omega
  obtain ⟨u, -⟩ := card_pos.mp (by rw [card_univ, hcard]; omega : 0 < (univ : Finset V).card)
  let I : Finset V := G.neighborFinset u; let J : Finset V := Iᶜ
  have hI : I.card = 4 := by dsimp [I]; convert hreg u
  have hJ : J.card = 4 := by dsimp [J]; rw [card_compl, hcard, hI]
  have hI_ind : ∀ x ∈ I, ∀ y ∈ I, ¬ G.Adj x y := fun x hx y hy hxy ↦
    hnotri u x y ((G.mem_neighborFinset u x).mp hx) ((G.mem_neighborFinset u y).mp hy) hxy
  have hIJ : ∀ x ∈ I, G.neighborFinset x = J := fun x hx ↦ eq_of_subset_of_card_le
    (fun y hy ↦ mem_compl.mpr fun hyI ↦ hI_ind x hx y hyI ((G.mem_neighborFinset x y).mp hy))
    (by rw [hJ, G.card_neighborFinset_eq_degree, hreg x])
  have hJI : ∀ y ∈ J, G.neighborFinset y = I := fun y hy ↦ (eq_of_subset_of_card_le
    (fun x hx ↦ (G.mem_neighborFinset y x).mpr (((G.mem_neighborFinset x y).mp
      ((hIJ x hx).symm ▸ hy)).symm))
    (by rw [hI, G.card_neighborFinset_eq_degree, hreg y])).symm
  let A : Finset (Fin 8) := {1, 2, 3, 4}; let B : Finset (Fin 8) := {0, 5, 6, 7}
  let eI : I ≃ A := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hI]; decide)
  let eJ : J ≃ B := Fintype.equivOfCardEq (by rw [Fintype.card_coe, hJ]; decide)
  let toF : V → Fin 8 := fun v ↦ if hv : v ∈ I then (eI ⟨v, hv⟩).1
    else (eJ ⟨v, mem_compl.mpr hv⟩).1
  have hmem_I : ∀ v ∈ I, toF v ∈ A := fun v hv ↦ by simp [toF, hv]
  have hmem_J : ∀ v ∉ I, toF v ∈ B := fun v hv ↦ by simp [toF, hv]
  have hdisjAB : Disjoint A B := by decide
  have hinj : Function.Injective toF := fun v₁ v₂ hEq ↦ by
    by_cases h1 : v₁ ∈ I <;> by_cases h2 : v₂ ∈ I
    · simpa [toF, h1, h2] using hEq
    · exact absurd (hEq ▸ hmem_I v₁ h1) (disjoint_right.mp hdisjAB (hmem_J v₂ h2))
    · exact absurd (hEq.symm ▸ hmem_I v₂ h2) (disjoint_right.mp hdisjAB (hmem_J v₁ h1))
    · simpa [toF, h1, h2] using hEq
  have hK44 : ∀ x y : Fin 8, graphG8_6.Adj x y ↔ (x ∈ A ∧ y ∈ B) ∨ (x ∈ B ∧ y ∈ A) := by decide
  refine ⟨{ toEquiv := Equiv.ofBijective toF ((Fintype.bijective_iff_injective_and_card toF).mpr
              ⟨hinj, by simp [hcard]⟩), map_rel_iff' := fun {v₁ v₂} ↦ ?_ }⟩
  change graphG8_6.Adj (toF v₁) (toF v₂) ↔ G.Adj v₁ v₂; rw [hK44]
  by_cases h1 : v₁ ∈ I <;> by_cases h2 : v₂ ∈ I
  · have hnb := hI_ind v₁ h1 v₂ h2
    have hm1 := disjoint_left.mp hdisjAB (hmem_I v₁ h1)
    have hm2 := disjoint_left.mp hdisjAB (hmem_I v₂ h2)
    tauto
  · have hadj : G.Adj v₁ v₂ := (G.mem_neighborFinset v₁ v₂).mp ((hIJ v₁ h1).symm ▸ mem_compl.mpr h2)
    simp [hadj, hmem_I v₁ h1, hmem_J v₂ h2]
  · have hadj : G.Adj v₁ v₂ := ((G.mem_neighborFinset v₂ v₁).mp
      ((hIJ v₂ h2).symm ▸ mem_compl.mpr h1)).symm
    simp [hadj, hmem_J v₁ h1, hmem_I v₂ h2]
  · have hnb : ¬ G.Adj v₁ v₂ := fun h ↦
      h2 ((hJI v₁ (mem_compl.mpr h1)) ▸ (G.mem_neighborFinset v₁ v₂).mpr h)
    have hm1 := disjoint_right.mp hdisjAB (hmem_J v₁ h1)
    have hm2 := disjoint_right.mp hdisjAB (hmem_J v₂ h2)
    tauto

/-- A disconnected 14-vertex 4-regular simple graph admits a `FOR(3)` if and only if it is
isomorphic to `graphD6 ⊕g graphG8_6` or `graphD7a ⊕g graphD7a`. -/
theorem disconnected_fourRegular_card14_hasFOR3_iff {V : Type*} [Fintype V]
    {G : SimpleGraph V} [G.LocallyFinite] (hcard : Fintype.card V = 14)
    (hreg : G.IsRegularOfDegree 4) (hconn : ¬ G.Connected) :
    HasFOR G 3 ↔
      Nonempty (G ≃g (graphD6 ⊕g graphG8_6)) ∨ Nonempty (G ≃g (graphD7a ⊕g graphD7a)) := by
  classical
  refine ⟨fun hFOR ↦ ?_, fun h ↦ h.elim (fun ⟨e⟩ ↦ (HasFOR.congr e).mpr
      hasFOR_graphD6_sum_graphG8_6_3) (fun ⟨e⟩ ↦ (HasFOR.congr e).mpr
      hasFOR_graphD7a_sum_graphD7a_3)⟩
  have hneV : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  obtain ⟨c₁, c₂, hc12⟩ := not_subsingleton_iff_nontrivial.mp
    fun hs ↦ hconn ⟨G.subsingleton_connectedComponent_iff.mp hs⟩
  have hsum_all : ∑ c : G.ConnectedComponent, c.supp.ncard = 14 := by
    rw [G.sum_connectedComponent_ncard_supp, Nat.card_eq_fintype_card, hcard]
  have hge5 := card_component_ge_succ_of_isRegularOfDegree hreg
  have huniv_eq : (univ : Finset G.ConnectedComponent) = {c₁, c₂} := by
    by_contra hne
    obtain ⟨c₃, -, hc₃_not⟩ := exists_of_ssubset
      (Finset.ssubset_iff_subset_ne.mpr ⟨subset_univ _, Ne.symm hne⟩)
    have hle := sum_le_sum_of_subset (subset_univ ({c₁, c₂, c₃} : Finset G.ConnectedComponent))
      (f := fun c ↦ c.supp.ncard)
    have hc13 : c₁ ≠ c₃ := fun h ↦ hc₃_not (by simp [h])
    have hc23 : c₂ ≠ c₃ := fun h ↦ hc₃_not (by simp [h])
    rw [sum_insert (by simp [hc12, hc13]), sum_pair hc23, hsum_all] at hle
    have := hge5 c₁; have := hge5 c₂; have := hge5 c₃; omega
  have hmem_or (v : V) : v ∈ c₁ ∨ v ∈ c₂ :=
    (mem_insert.mp (huniv_eq ▸ mem_univ (G.connectedComponentMk v))).imp_right mem_singleton.mp
  let eqv : V ≃ c₁ ⊕ c₂ :=
    { toFun := fun v ↦ if h : v ∈ c₁ then Sum.inl ⟨v, h⟩
        else Sum.inr ⟨v, (hmem_or v).resolve_left h⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun v ↦ by by_cases h : v ∈ c₁ <;> simp [h]
      right_inv := by
        rintro (⟨v, hv⟩ | ⟨v, hv⟩) <;> [simp [hv];
          simp [show v ∉ c₁ from fun h1 ↦ hc12 (ConnectedComponent.eq_of_common_vertex h1 hv)]] }
  let iso_sum : G ≃g (c₁.toSimpleGraph ⊕g c₂.toSimpleGraph) :=
    { toEquiv := eqv, map_rel_iff' := fun {u v} ↦ by
        by_cases hu : u ∈ c₁ <;> by_cases hv : v ∈ c₁
        · simp [eqv, hu, hv, c₁.toSimpleGraph_adj hu hv]
        · simp [eqv, hu, hv, show ¬ G.Adj u v from fun h ↦ hv (c₁.mem_supp_of_adj_mem_supp hu h)]
        · simp [eqv, hu, hv,
            show ¬ G.Adj u v from fun h ↦ hu (c₁.mem_supp_of_adj_mem_supp hv h.symm)]
        · simp [eqv, hu, hv,
            c₂.toSimpleGraph_adj ((hmem_or u).resolve_left hu) ((hmem_or v).resolve_left hv)] }
  have hcard12 : Fintype.card c₁ + Fintype.card c₂ = 14 := by
    simpa [hcard, Fintype.card_sum, eq_comm] using Fintype.card_congr eqv
  have hge (c : G.ConnectedComponent) : 5 ≤ Fintype.card c := by
    simpa [ConnectedComponent.ncard_supp, Nat.card_eq_fintype_card] using hge5 c
  have hr1 := isRegularOfDegree_component hreg c₁
  have hr2 := isRegularOfDegree_component hreg c₂
  rcases ((HasFOR.congr iso_sum).mp hFOR) with ⟨g, hg⟩
  have hFOR1 : HasFOR c₁.toSimpleGraph 3 := ⟨g ∘ Embedding.sumInl, hg.comp_embedding _⟩
  have hFOR2 : HasFOR c₂.toSimpleGraph 3 := ⟨g ∘ Embedding.sumInr, hg.comp_embedding _⟩
  have h5ne (c : G.ConnectedComponent) (hc5 : Fintype.card c = 5) : ¬ HasFOR c.toSimpleGraph 3 :=
    fun hFc ↦ not_hasFOR_top_fin5_3
      ((HasFOR.congr (fourRegular_card5_iso_top hc5 (isRegularOfDegree_component hreg c)).some).mp
        hFc)
  have hcase68 (A B : G.ConnectedComponent) (h6 : Fintype.card A = 6) (h8 : Fintype.card B = 8)
      (hAr : A.toSimpleGraph.IsRegularOfDegree 4) (hBr : B.toSimpleGraph.IsRegularOfDegree 4)
      (hFB : HasFOR B.toSimpleGraph 3) :
      Nonempty ((A.toSimpleGraph ⊕g B.toSimpleGraph) ≃g (graphD6 ⊕g graphG8_6)) :=
    ⟨Iso.sumCongr (fourRegular_card6_iso_graphD6 h6 hAr).some
      (fourRegular_card8_hasFOR3_iso_K44 h8 hBr hFB).some⟩
  have := hge c₁; have := hge c₂
  by_cases h1_5 : Fintype.card c₁ = 5
  · exact absurd hFOR1 (h5ne c₁ h1_5)
  · by_cases h2_5 : Fintype.card c₂ = 5
    · exact absurd hFOR2 (h5ne c₂ h2_5)
    · by_cases h1_6 : Fintype.card c₁ = 6
      · left; exact ⟨iso_sum.trans (hcase68 c₁ c₂ h1_6 (by omega) hr1 hr2 hFOR2).some⟩
      · by_cases h2_6 : Fintype.card c₂ = 6
        · left; exact ⟨(iso_sum.trans Iso.sumComm).trans
            (hcase68 c₂ c₁ h2_6 (by omega) hr2 hr1 hFOR1).some⟩
        · right
          cases fourRegular_card7_iso_D7a_or_D7b (by omega) hr1 with
          | inl h1 =>
            obtain ⟨e1⟩ := h1
            cases fourRegular_card7_iso_D7a_or_D7b (by omega) hr2 with
            | inl h2 =>
              obtain ⟨e2⟩ := h2
              exact ⟨iso_sum.trans (Iso.sumCongr e1 e2)⟩
            | inr h2 =>
              obtain ⟨e2⟩ := h2
              exact absurd ((HasFOR.congr e2).mp hFOR2) not_hasFOR_graphD7b_3
          | inr h1 =>
            obtain ⟨e1⟩ := h1
            exact absurd ((HasFOR.congr e1).mp hFOR1) not_hasFOR_graphD7b_3

end Papers.arxiv_2509_26135
