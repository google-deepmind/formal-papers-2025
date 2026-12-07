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

public import Papers.arxiv_2509_26135.ConnectedThirteenGraphs

/-!
# Case Analysis for 13-Vertex 4-Regular `O_3`-Free Graphs Containing a Triangle

Computer-search-free elimination of all non-`M_{5057}` 13-vertex 4-regular connected graphs that
contain a triangle and are `O_3`-free (`{C_4, H_5, K_5, A_6}`-free).

## Main declarations

* `Papers.arxiv_2509_26135.not_diamondFree_of_triangle_fourRegular_card13_o3Free`

## Source correspondence

* Section III.C.2, Equation (4), and Table 1 of `GUPB-forbidden-induced-arXiv-v2.tex`
  (`arXiv:2509.26135v3`).
-/

@[expose] public section

namespace Papers.arxiv_2509_26135

open Finset SimpleGraph

/-! ### 1. Embedding Constructors and Local Neighborhood Helpers -/

private def mkEmbFin {m : ℕ} {V : Type*} {G : SimpleGraph V} {H : SimpleGraph (Fin m)}
    (v : Fin m → V) (hinj : ∀ i j : Fin m, i < j → v i ≠ v j)
    (hadj : ∀ i j : Fin m, i < j → (G.Adj (v i) (v j) ↔ H.Adj i j)) :
    H ↪g G where
  toFun := v
  inj' := fun i j hij ↦ by
    rcases lt_trichotomy i j with h | rfl | h
    · exact absurd hij (hinj i j h)
    · rfl
    · exact absurd hij.symm (hinj j i h)
  map_rel_iff' := fun {i j} ↦ by
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hadj i j hij
    · simp [SimpleGraph.irrefl]
    · rw [G.adj_comm, H.adj_comm]; exact hadj j i hij

private lemma no_house_tuple {V : Type*} {G : SimpleGraph V} (ho3 : IsO3Free G)
    {v0 v1 v2 v3 v4 : V}
    (hne01 : v0 ≠ v1) (hne02 : v0 ≠ v2) (hne03 : v0 ≠ v3) (hne04 : v0 ≠ v4)
    (hne12 : v1 ≠ v2) (hne13 : v1 ≠ v3) (hne14 : v1 ≠ v4)
    (hne23 : v2 ≠ v3) (hne24 : v2 ≠ v4) (hne34 : v3 ≠ v4)
    (a01 : G.Adj v0 v1) (a02 : G.Adj v0 v2) (a03 : G.Adj v0 v3)
    (a12 : G.Adj v1 v2) (a14 : G.Adj v1 v4) (a34 : G.Adj v3 v4)
    (n04 : ¬ G.Adj v0 v4) (n13 : ¬ G.Adj v1 v3)
    (n23 : ¬ G.Adj v2 v3) (n24 : ¬ G.Adj v2 v4) : False := by
  refine ho3.2.1.false (mkEmbFin ![v0, v1, v2, v3, v4] ?_ ?_)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
      simp [hne01, hne02, hne03, hne04, hne12, hne13, hne14, hne23, hne24, hne34]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    exacts [iff_of_true a01 (by decide), iff_of_true a02 (by decide),
      iff_of_true a03 (by decide), iff_of_false n04 (by decide),
      iff_of_true a12 (by decide), iff_of_false n13 (by decide),
      iff_of_true a14 (by decide), iff_of_false n23 (by decide),
      iff_of_false n24 (by decide), iff_of_true a34 (by decide)]

private lemma no_a6_tuple {V : Type*} {G : SimpleGraph V} (ho3 : IsO3Free G)
    {v0 v1 v2 v3 v4 v5 : V}
    (hne01 : v0 ≠ v1) (hne02 : v0 ≠ v2) (hne03 : v0 ≠ v3) (hne04 : v0 ≠ v4) (hne05 : v0 ≠ v5)
    (hne12 : v1 ≠ v2) (hne13 : v1 ≠ v3) (hne14 : v1 ≠ v4) (hne15 : v1 ≠ v5)
    (hne23 : v2 ≠ v3) (hne24 : v2 ≠ v4) (hne25 : v2 ≠ v5)
    (hne34 : v3 ≠ v4) (hne35 : v3 ≠ v5) (hne45 : v4 ≠ v5)
    (n01 : ¬ G.Adj v0 v1) (n02 : ¬ G.Adj v0 v2)
    (a03 : G.Adj v0 v3) (a04 : G.Adj v0 v4) (a05 : G.Adj v0 v5)
    (n12 : ¬ G.Adj v1 v2) (n13 : ¬ G.Adj v1 v3)
    (a14 : G.Adj v1 v4) (a15 : G.Adj v1 v5)
    (n23 : ¬ G.Adj v2 v3) (n24 : ¬ G.Adj v2 v4) (a25 : G.Adj v2 v5)
    (n34 : ¬ G.Adj v3 v4) (n35 : ¬ G.Adj v3 v5) (n45 : ¬ G.Adj v4 v5) : False := by
  refine ho3.2.2.2.false (mkEmbFin ![v0, v1, v2, v3, v4, v5] ?_ ?_)
  · intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
      simp [hne01, hne02, hne03, hne04, hne05, hne12, hne13, hne14, hne15, hne23, hne24, hne25,
        hne34, hne35, hne45]
  · intro i j hij
    fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
      dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
    · exact iff_of_false n01 (by decide)
    · exact iff_of_false n02 (by decide)
    · exact iff_of_true a03 (by decide)
    · exact iff_of_true a04 (by decide)
    · exact iff_of_true a05 (by decide)
    · exact iff_of_false n12 (by decide)
    · exact iff_of_false n13 (by decide)
    · exact iff_of_true a14 (by decide)
    · exact iff_of_true a15 (by decide)
    · exact iff_of_false n23 (by decide)
    · exact iff_of_false n24 (by decide)
    · exact iff_of_true a25 (by decide)
    · exact iff_of_false n34 (by decide)
    · exact iff_of_false n35 (by decide)
    · exact iff_of_false n45 (by decide)

private lemma finset_card_inter_sub {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (S T : Finset V) :
    ∑ u ∈ S, (G.neighborFinset u ∩ T).card = ∑ v ∈ T, (G.neighborFinset v ∩ S).card := by
  classical
  have hl : ∑ u ∈ S, (G.neighborFinset u ∩ T).card =
      ∑ u ∈ S, ∑ v ∈ T, if G.Adj u v then 1 else 0 :=
    Finset.sum_congr rfl fun u _ ↦ by
      rw [← Finset.card_filter]; congr 1; ext v; simp [SimpleGraph.mem_neighborFinset, and_comm]
  have hr : ∑ v ∈ T, (G.neighborFinset v ∩ S).card =
      ∑ v ∈ T, ∑ u ∈ S, if G.Adj u v then 1 else 0 :=
    Finset.sum_congr rfl fun v _ ↦ by
      rw [← Finset.card_filter]; congr 1; ext u
      simp [SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
  rw [hl, hr, Finset.sum_comm]

private lemma sum_deg_within {V : Type*} [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (R : Finset V) :
    Even (∑ u ∈ R, (G.neighborFinset u ∩ R).card) := by
  induction R using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    have ha_s : G.neighborFinset a ∩ insert a s = G.neighborFinset a ∩ s := by
      ext v; simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
      refine ⟨fun ⟨hav, hv⟩ ↦ ⟨hav, hv.elim (fun h ↦ absurd (h ▸ hav) (G.loopless.irrefl a)) id⟩,
        fun ⟨hav, hv⟩ ↦ ⟨hav, Or.inr hv⟩⟩
    have hs_ins : ∀ u ∈ s, (G.neighborFinset u ∩ insert a s).card =
        (G.neighborFinset u ∩ s).card + if G.Adj u a then 1 else 0 := fun u hu ↦ by
      by_cases hua : G.Adj u a
      · have hnot : a ∉ G.neighborFinset u ∩ s := fun h ↦ ha (Finset.mem_inter.mp h).2
        have heq : G.neighborFinset u ∩ insert a s = insert a (G.neighborFinset u ∩ s) := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
          refine ⟨fun ⟨huv, hv⟩ ↦ hv.elim Or.inl (fun h ↦ Or.inr ⟨huv, h⟩),
            fun hv ↦ hv.elim (fun h ↦ ⟨h ▸ hua, Or.inl h⟩) (fun ⟨huv, hvs⟩ ↦ ⟨huv, Or.inr hvs⟩)⟩
        rw [heq, Finset.card_insert_of_notMem hnot]; split_ifs; rfl
      · have heq : G.neighborFinset u ∩ insert a s = G.neighborFinset u ∩ s := by
          ext v; simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
          exact ⟨fun ⟨huv, hv⟩ ↦ ⟨huv, hv.elim (fun h ↦ absurd (h ▸ huv) hua) id⟩,
            fun ⟨huv, hv⟩ ↦ ⟨huv, Or.inr hv⟩⟩
        rw [heq]; split_ifs; simp
    have hsum_ind : ∑ u ∈ s, (if G.Adj u a then 1 else 0) = (G.neighborFinset a ∩ s).card := by
      rw [Finset.inter_comm]
      have hfilt : (s ∩ G.neighborFinset a).card = ∑ u ∈ s, if G.Adj u a then 1 else 0 := by
        rw [← Finset.card_filter]; congr 1; ext u; simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
      exact hfilt.symm
    rw [Finset.sum_insert ha, ha_s, Finset.sum_congr rfl hs_ins, Finset.sum_add_distrib, hsum_ind]
    rcases ih with ⟨k, hk⟩; exact ⟨k + (G.neighborFinset a ∩ s).card, by omega⟩

private lemma card_sdiff_triangle {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) {u v w : V}
    (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    (G.neighborFinset u \ ({u, v, w} : Finset V)).card = 2 := by
  have hu_eq : G.neighborFinset u ∩ ({u, v, w} : Finset V) = {v, w} := by
    ext x; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton]
    refine ⟨fun ⟨hux, hx⟩ ↦ ?_, fun hx ↦ ?_⟩
    · rcases hx with rfl | rfl | rfl
      · exact absurd hux (G.loopless.irrefl x)
      · exact Or.inl rfl
      · exact Or.inr rfl
    · rcases hx with rfl | rfl
      · exact ⟨huv, Or.inr (Or.inl rfl)⟩
      · exact ⟨huw, Or.inr (Or.inr rfl)⟩
  have hpart := Finset.card_sdiff_add_card_inter (G.neighborFinset u) ({u, v, w} : Finset V)
  rw [hu_eq, Finset.card_pair hvw.ne, ← SimpleGraph.degree, hreg u] at hpart; omega

private lemma card_inter_eq_two_of_triangle_diamondFree {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj]
    (hdiam : ∀ a b : V, G.Adj a b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w) :
    (G.neighborFinset u ∩ G.neighborFinset v).card = 1 ∧
      ∀ z, G.Adj u z → G.Adj v z → z = w := by
  have hw : w ∈ G.neighborFinset u ∩ G.neighborFinset v :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr huw,
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hvw⟩
  have hle := hdiam u v huv
  have hge : 1 ≤ (G.neighborFinset u ∩ G.neighborFinset v).card := Finset.card_pos.mpr ⟨w, hw⟩
  have h1 : (G.neighborFinset u ∩ G.neighborFinset v).card = 1 := by omega
  refine ⟨h1, fun z huz hvz ↦ ?_⟩
  have hz : z ∈ G.neighborFinset u ∩ G.neighborFinset v :=
    Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr huz,
      (SimpleGraph.mem_neighborFinset _ _ _).mpr hvz⟩
  rw [Finset.card_eq_one] at h1
  rcases h1 with ⟨c, hc⟩
  rw [hc, Finset.mem_singleton] at hw hz
  exact hz.trans hw.symm

private lemma diamondFree_A_pair_deg {V : Type*} [Fintype V] [DecidableEq V] {G : SimpleGraph V}
    [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    (hdiam : ∀ a b : V, G.Adj a b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    {u v w : V} (huv : G.Adj u v) (huw : G.Adj u w) (hvw : G.Adj v w)
    {T Au Av Aw A R : Finset V} (hT : T = {u, v, w})
    (hAu : Au = G.neighborFinset u \ T) (hAv : Av = G.neighborFinset v \ T)
    (hAw : Aw = G.neighborFinset w \ T) (hA : A = Au ∪ Av ∪ Aw)
    (hTA_disj : Disjoint T A) (hRT_disj : Disjoint R T) (hRA_disj : Disjoint R A)
    (hR_def : ∀ z : V, z ∈ T ∪ A ∨ z ∈ R)
    (hno_uv : ∀ a ∈ Au, ∀ b ∈ Av, ¬ G.Adj a b)
    (hno_uw : ∀ a ∈ Au, ∀ b ∈ Aw, ¬ G.Adj a b)
    (hno_vw : ∀ a ∈ Av, ∀ b ∈ Aw, ¬ G.Adj a b)
    {x : V} (hx : x ∈ T) {Ax : Finset V} (hAx_eq : Ax = G.neighborFinset x \ T)
    (hAx_sub : ∀ z ∈ Ax, z ∈ A) (hAx_c : Ax.card = 2) :
    ∃ a₁ a₂, a₁ ≠ a₂ ∧ Ax = {a₁, a₂} ∧
      ((G.Adj a₁ a₂ → (G.neighborFinset a₁ ∩ R).card = 2 ∧
          (G.neighborFinset a₂ ∩ R).card = 2 ∧
          Disjoint (G.neighborFinset a₁ ∩ R) (G.neighborFinset a₂ ∩ R)) ∧
       (¬ G.Adj a₁ a₂ → (G.neighborFinset a₁ ∩ R).card = 3 ∧
          (G.neighborFinset a₂ ∩ R).card = 3)) := by
  have hT_deg1 : ∀ y ∈ Ax, (G.neighborFinset y ∩ T).card = 1 := fun y hy ↦ by
    have hy' : G.Adj x y ∧ y ∉ T := by simpa [hAx_eq, SimpleGraph.mem_neighborFinset] using hy
    have hx_in : x ∈ G.neighborFinset y ∩ T :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hy'.1.symm, hx⟩
    rw [Finset.card_eq_one]
    refine ⟨x, Finset.eq_singleton_iff_unique_mem.mpr ⟨hx_in, fun q hq ↦ ?_⟩⟩
    by_contra hqx
    have hqT : q ∈ T := (Finset.mem_inter.mp hq).2
    have hqy : G.Adj q y := ((SimpleGraph.mem_neighborFinset _ _ _).mp
      (Finset.mem_inter.mp hq).1).symm
    have hTtri : ∃ z ∈ T, G.Adj x q ∧ G.Adj x z ∧ G.Adj q z := by
      simp only [hT, Finset.mem_insert, Finset.mem_singleton] at hx hqT
      rcases hx with rfl | rfl | rfl <;> rcases hqT with rfl | rfl | rfl <;> first
        | exact absurd rfl hqx | exact ⟨w, by simp [hT], huv, huw, hvw⟩
        | exact ⟨v, by simp [hT], huw, huv, hvw.symm⟩ | exact ⟨w, by simp [hT], huv.symm, hvw, huw⟩
        | exact ⟨u, by simp [hT], hvw, huv.symm, huw.symm⟩
        | exact ⟨v, by simp [hT], huw.symm, hvw.symm, huv⟩
        | exact ⟨u, by simp [hT], hvw.symm, huw.symm, huv.symm⟩
    rcases hTtri with ⟨z, hzT, hxq, hxz, hqz⟩
    exact hy'.2 ((card_inter_eq_two_of_triangle_diamondFree hdiam hxq hxz hqz).2 y hy'.1 hqy ▸ hzT)
  have hA_no : ∀ y ∈ Ax, ∀ z ∈ A, z ∉ Ax → ¬ G.Adj y z := fun y hy z hz hzx ↦ by
    rw [hA] at hz; simp only [Finset.mem_union] at hz
    have hxT := hx; rw [hT] at hxT
    simp only [Finset.mem_insert, Finset.mem_singleton] at hxT
    rcases hxT with rfl | rfl | rfl
    · have hy' : y ∈ Au := by rw [hAu, ← hAx_eq]; exact hy
      rcases hz with (hz | hz) | hz
      · exact absurd (hAx_eq.symm ▸ hAu ▸ hz) hzx
      · exact hno_uv y hy' z hz
      · exact hno_uw y hy' z hz
    · have hy' : y ∈ Av := by rw [hAv, ← hAx_eq]; exact hy
      rcases hz with (hz | hz) | hz
      · exact fun h ↦ hno_uv z hz y hy' h.symm
      · exact absurd (hAx_eq.symm ▸ hAv ▸ hz) hzx
      · exact hno_vw y hy' z hz
    · have hy' : y ∈ Aw := by rw [hAw, ← hAx_eq]; exact hy
      rcases hz with (hz | hz) | hz
      · exact fun h ↦ hno_uw z hz y hy' h.symm
      · exact fun h ↦ hno_vw z hz y hy' h.symm
      · exact absurd (hAx_eq.symm ▸ hAw ▸ hz) hzx
  obtain ⟨a₁, a₂, ha12, hAx⟩ := Finset.card_eq_two.mp hAx_c
  have hdeg_split : ∀ y ∈ Ax, (G.neighborFinset y ∩ Ax).card + (G.neighborFinset y ∩ R).card = 3 :=
    fun y hy ↦ by
      have hsub : G.neighborFinset y ⊆ (T ∪ A) ∪ R := fun z _ ↦ by
        rcases hR_def z with h | h
        · exact Finset.mem_union_left _ h
        · exact Finset.mem_union_right _ h
      have hdisj2 : Disjoint (T ∪ A) R :=
        Finset.disjoint_union_left.mpr ⟨hRT_disj.symm, hRA_disj.symm⟩
      have hpart : (G.neighborFinset y ∩ T).card + (G.neighborFinset y ∩ A).card +
          (G.neighborFinset y ∩ R).card = 4 := by
        have hTA : G.neighborFinset y ∩ (T ∪ A) =
            (G.neighborFinset y ∩ T) ∪ (G.neighborFinset y ∩ A) :=
          Finset.inter_union_distrib_left _ _ _
        have hTAR : G.neighborFinset y ∩ ((T ∪ A) ∪ R) =
            (G.neighborFinset y ∩ (T ∪ A)) ∪ (G.neighborFinset y ∩ R) :=
          Finset.inter_union_distrib_left _ _ _
        have hd_TA : Disjoint (G.neighborFinset y ∩ T) (G.neighborFinset y ∩ A) :=
          hTA_disj.mono Finset.inter_subset_right Finset.inter_subset_right
        have hd_TAR : Disjoint (G.neighborFinset y ∩ (T ∪ A)) (G.neighborFinset y ∩ R) :=
          hdisj2.mono Finset.inter_subset_right Finset.inter_subset_right
        rw [← Finset.card_union_of_disjoint hd_TA, ← hTA, ← Finset.card_union_of_disjoint hd_TAR,
          ← hTAR, Finset.inter_eq_left.mpr hsub, ← SimpleGraph.degree, hreg y]
      have hAx_eq_A : G.neighborFinset y ∩ A = G.neighborFinset y ∩ Ax := by
        ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨hyz, hzA⟩ ↦ ⟨hyz, by_contra fun hzx ↦ hA_no y hy z hzA hzx hyz⟩,
          fun ⟨hyz, hzAx⟩ ↦ ⟨hyz, hAx_sub z hzAx⟩⟩
      rw [hT_deg1 y hy, hAx_eq_A] at hpart; omega
  have ha1_split := hdeg_split a₁ (hAx ▸ by simp)
  have ha2_split := hdeg_split a₂ (hAx ▸ by simp)
  have ha1_Ax : ∀ b ∈ Ax, (G.neighborFinset b ∩ Ax).card = if G.Adj a₁ a₂ then 1 else 0 := by
    intro b hb; rw [hAx] at hb ⊢
    simp only [Finset.mem_insert, Finset.mem_singleton] at hb
    split_ifs with hadj
    · rcases hb with rfl | rfl
      · rw [Finset.card_eq_one]; refine ⟨a₂, ?_⟩
        ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨fun ⟨h, hz⟩ ↦ hz.elim (fun he ↦ absurd (he ▸ h) (G.loopless.irrefl _)) id,
          fun hz ↦ ⟨hz ▸ hadj, Or.inr hz⟩⟩
      · rw [Finset.card_eq_one]; refine ⟨a₁, ?_⟩
        ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
          Finset.mem_singleton]
        exact ⟨fun ⟨h, hz⟩ ↦ hz.elim id (fun he ↦ absurd (he ▸ h) (G.loopless.irrefl _)),
          fun hz ↦ ⟨hz ▸ hadj.symm, Or.inl hz⟩⟩
    · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
      intro z hz; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset,
        Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hb with rfl | rfl <;> rcases hz.2 with rfl | rfl
      · exact G.loopless.irrefl _ hz.1
      · exact hadj hz.1
      · exact hadj hz.1.symm
      · exact G.loopless.irrefl _ hz.1
  refine ⟨a₁, a₂, ha12, hAx, ?_, ?_⟩
  · intro hadj
    have hc1 : (G.neighborFinset a₁ ∩ Ax).card = 1 := by
      simpa [hadj] using ha1_Ax a₁ (hAx ▸ by simp)
    have hc2 : (G.neighborFinset a₂ ∩ Ax).card = 1 := by
      simpa [hadj] using ha1_Ax a₂ (hAx ▸ by simp)
    refine ⟨by omega, by omega, Finset.disjoint_left.mpr fun r hr1 hr2 ↦ ?_⟩
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hr1 hr2
    have hxa1 : G.Adj x a₁ := by
      have := hAx_eq ▸ (hAx ▸ by simp : a₁ ∈ Ax)
      exact (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp this).1
    have hxa2 : G.Adj x a₂ := by
      have := hAx_eq ▸ (hAx ▸ by simp : a₂ ∈ Ax)
      exact (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp this).1
    have hxr := (card_inter_eq_two_of_triangle_diamondFree hdiam hadj hxa1.symm hxa2.symm).2
      r hr1.1 hr2.1
    exact Finset.disjoint_left.mp hRT_disj hr1.2 (hxr ▸ hx)
  · intro hnot
    have hc1 : (G.neighborFinset a₁ ∩ Ax).card = 0 := by
      simpa [hnot] using ha1_Ax a₁ (hAx ▸ by simp)
    have hc2 : (G.neighborFinset a₂ ∩ Ax).card = 0 := by
      simpa [hnot] using ha1_Ax a₂ (hAx ▸ by simp)
    exact ⟨by omega, by omega⟩

private lemma diamondFree_kill_two_edges {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (ho3 : IsO3Free G)
    (hdiam : ∀ a b : V, G.Adj a b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    {T R : Finset V} (hR_card : R.card = 4) (hRT_disj : Disjoint R T)
    (hno_RT : ∀ r ∈ R, ∀ t ∈ T, ¬ G.Adj r t)
    {x y : V} {Ax Ay : Finset V} {x₁ x₂ y₁ y₂ : V}
    (hx : x ∈ T) (hy : y ∈ T) (hAx_T : Ax = G.neighborFinset x \ T)
    (hAy_T : Ay = G.neighborFinset y \ T) (hAx_s : Ax = {x₁, x₂}) (hAy_s : Ay = {y₁, y₂})
    (hx12 : x₁ ≠ x₂) (hy12 : y₁ ≠ y₂) (hdisj_xy : Disjoint Ax Ay)
    (hxx : G.Adj x₁ x₂) (hyy : G.Adj y₁ y₂)
    (hx1 : (G.neighborFinset x₁ ∩ R).card = 2) (hx2 : (G.neighborFinset x₂ ∩ R).card = 2)
    (hxdisj : Disjoint (G.neighborFinset x₁ ∩ R) (G.neighborFinset x₂ ∩ R))
    (hy1 : (G.neighborFinset y₁ ∩ R).card = 2) (hy2 : (G.neighborFinset y₂ ∩ R).card = 2)
    (hydisj : Disjoint (G.neighborFinset y₁ ∩ R) (G.neighborFinset y₂ ∩ R))
    (hRpos : 0 < ∑ r ∈ R, (G.neighborFinset r ∩ R).card) : False := by
  obtain ⟨r₁, hr1, hr1_pos⟩ : ∃ r₁ ∈ R, 0 < (G.neighborFinset r₁ ∩ R).card := by
    by_contra hnone
    have hle : ∀ r ∈ R, (G.neighborFinset r ∩ R).card = 0 := fun r hr ↦
      Nat.eq_zero_of_le_zero (by by_contra hp; exact hnone ⟨r, hr, Nat.pos_of_ne_zero (by omega)⟩)
    have hz : ∑ r ∈ R, (G.neighborFinset r ∩ R).card = 0 := Finset.sum_eq_zero hle
    omega
  obtain ⟨r₂, hr2⟩ := Finset.card_pos.mp hr1_pos
  simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hr2
  have hsplit_pair : ∀ (z : V) (Az : Finset V) (z₁ z₂ : V),
      z ∈ T → Az = G.neighborFinset z \ T → Az = {z₁, z₂} → z₁ ≠ z₂ → G.Adj z₁ z₂ →
      (G.neighborFinset z₁ ∩ R).card = 2 → (G.neighborFinset z₂ ∩ R).card = 2 →
      Disjoint (G.neighborFinset z₁ ∩ R) (G.neighborFinset z₂ ∩ R) →
      ∃ a ∈ Az, G.Adj a r₁ ∧ G.Adj a r₂ :=
    fun z Az z₁ z₂ hz hAz_T hAz_s hz12 hzz hz1 hz2 hzdisj ↦ by
    have hpart_z : (G.neighborFinset z₁ ∩ R) ∪ (G.neighborFinset z₂ ∩ R) = R :=
      Finset.eq_of_subset_of_card_le
        (Finset.union_subset Finset.inter_subset_right Finset.inter_subset_right)
        (by rw [Finset.card_union_of_disjoint hzdisj, hz1, hz2, hR_card])
    have hr1z : r₁ ∈ (G.neighborFinset z₁ ∩ R) ∪ (G.neighborFinset z₂ ∩ R) :=
      hpart_z.symm ▸ hr1
    have hr2z : r₂ ∈ (G.neighborFinset z₁ ∩ R) ∪ (G.neighborFinset z₂ ∩ R) :=
      hpart_z.symm ▸ hr2.2
    have hsame : ∀ a b, a ∈ Az → b ∈ Az → a ≠ b → G.Adj a r₁ → G.Adj b r₂ → False :=
      fun a b ha hb hab har1 hbr2 ↦ by
        have hza : G.Adj z a ∧ a ∉ T := by simpa [hAz_T, SimpleGraph.mem_neighborFinset] using ha
        have hzb : G.Adj z b ∧ b ∉ T := by simpa [hAz_T, SimpleGraph.mem_neighborFinset] using hb
        have hab_adj : G.Adj a b := by
          rw [hAz_s] at ha hb
          rcases Finset.mem_insert.mp ha with rfl | ha' <;>
            rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact absurd rfl hab
          · simp only [Finset.mem_singleton] at hb'; subst hb'; exact hzz
          · simp only [Finset.mem_singleton] at ha'; subst ha'; exact hzz.symm
          · simp only [Finset.mem_singleton] at ha' hb'; subst ha'; subst hb'; exact absurd rfl hab
        have har2 : ¬ G.Adj a r₂ := fun h ↦ by
          have ha_in : r₂ ∈ G.neighborFinset a ∩ R :=
            Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h, hr2.2⟩
          have hb_in : r₂ ∈ G.neighborFinset b ∩ R :=
            Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hbr2, hr2.2⟩
          rw [hAz_s] at ha hb
          rcases Finset.mem_insert.mp ha with rfl | ha' <;>
            rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact hab rfl
          · simp only [Finset.mem_singleton] at hb'; subst hb'
            exact Finset.disjoint_left.mp hzdisj ha_in hb_in
          · simp only [Finset.mem_singleton] at ha'; subst ha'
            exact Finset.disjoint_left.mp hzdisj hb_in ha_in
          · simp only [Finset.mem_singleton] at ha' hb'; subst ha'; subst hb'; exact hab rfl
        have hbr1 : ¬ G.Adj b r₁ := fun h ↦ by
          have ha_in : r₁ ∈ G.neighborFinset a ∩ R :=
            Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr har1, hr1⟩
          have hb_in : r₁ ∈ G.neighborFinset b ∩ R :=
            Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h, hr1⟩
          rw [hAz_s] at ha hb
          rcases Finset.mem_insert.mp ha with rfl | ha' <;>
            rcases Finset.mem_insert.mp hb with rfl | hb'
          · exact hab rfl
          · simp only [Finset.mem_singleton] at hb'; subst hb'
            exact Finset.disjoint_left.mp hzdisj ha_in hb_in
          · simp only [Finset.mem_singleton] at ha'; subst ha'
            exact Finset.disjoint_left.mp hzdisj hb_in ha_in
          · simp only [Finset.mem_singleton] at ha' hb'; subst ha'; subst hb'; exact hab rfl
        have hzr1 : ¬ G.Adj z r₁ := fun h ↦ hno_RT r₁ hr1 z hz h.symm
        have hzr2 : ¬ G.Adj z r₂ := fun h ↦ hno_RT r₂ hr2.2 z hz h.symm
        have hne_z1 : z ≠ r₁ := fun h ↦ Finset.disjoint_left.mp hRT_disj hr1 (h ▸ hz)
        have hne_z2 : z ≠ r₂ := fun h ↦ Finset.disjoint_left.mp hRT_disj hr2.2 (h ▸ hz)
        exact no_house_tuple ho3 hab hza.1.ne.symm har1.ne (fun h ↦ by subst h; exact hzr2 hza.1)
          hzb.1.ne.symm (fun h ↦ by subst h; exact hzr1 hzb.1) hbr2.ne hne_z1 hne_z2 hr2.1.ne
          hab_adj hza.1.symm har1 hzb.1.symm hbr2 hr2.1 har2 hbr1 hzr1 hzr2
    rcases Finset.mem_union.mp hr1z with hr1a | hr1b <;>
      rcases Finset.mem_union.mp hr2z with hr2a | hr2b
    · exact ⟨_, hAz_s ▸ by simp, (SimpleGraph.mem_neighborFinset _ _ _).mp
        (Finset.mem_inter.mp hr1a).1, (SimpleGraph.mem_neighborFinset _ _ _).mp
        (Finset.mem_inter.mp hr2a).1⟩
    · exact False.elim (hsame _ _ (hAz_s ▸ by simp) (hAz_s ▸ by simp) hz12
        ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hr1a).1)
        ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hr2b).1))
    · exact False.elim (hsame _ _ (hAz_s ▸ by simp) (hAz_s ▸ by simp) hz12.symm
        ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hr1b).1)
        ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hr2a).1))
    · exact ⟨_, hAz_s ▸ by simp, (SimpleGraph.mem_neighborFinset _ _ _).mp
        (Finset.mem_inter.mp hr1b).1, (SimpleGraph.mem_neighborFinset _ _ _).mp
        (Finset.mem_inter.mp hr2b).1⟩
  obtain ⟨a, ha, har1, har2⟩ := hsplit_pair x Ax x₁ x₂ hx hAx_T hAx_s hx12 hxx hx1 hx2 hxdisj
  obtain ⟨b, hb, hbr1, hbr2⟩ := hsplit_pair y Ay y₁ y₂ hy hAy_T hAy_s hy12 hyy hy1 hy2 hydisj
  have hne_ab : a ≠ b := fun heq ↦ Finset.disjoint_left.mp hdisj_xy ha (heq ▸ hb)
  have h_le := hdiam r₁ r₂ hr2.1
  have hsub2 : ({a, b} : Finset V) ⊆ G.neighborFinset r₁ ∩ G.neighborFinset r₂ := by
    intro q hq; simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl
    · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr har1.symm,
        (SimpleGraph.mem_neighborFinset _ _ _).mpr har2.symm⟩
    · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hbr1.symm,
        (SimpleGraph.mem_neighborFinset _ _ _).mpr hbr2.symm⟩
  have hcard2 := Finset.card_le_card hsub2
  rw [Finset.card_pair hne_ab] at hcard2
  omega

private lemma diamondFree_kill_one_edge {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) (ho3 : IsO3Free G)
    (hdiam : ∀ a b : V, G.Adj a b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1)
    {T A R : Finset V} (hA_card : A.card = 6) (hR_card : R.card = 4)
    (hRT_disj : Disjoint R T) (hRA_disj : Disjoint R A)
    (hno_RT : ∀ r ∈ R, ∀ t ∈ T, ¬ G.Adj r t) (hR_def : ∀ z : V, z ∈ T ∪ A ∨ z ∈ R)
    (hTA_mem : ∀ t ∈ T, ∀ q ∈ G.neighborFinset t \ T, q ∈ A)
    {x y z : V} {Ax Ay Az : Finset V} {a₁ a₂ b₁ b₂ c₁ c₂ : V}
    (hx : x ∈ T) (hy : y ∈ T) (hz : z ∈ T)
    (hxy_a : G.Adj x y) (hxz_a : G.Adj x z) (hyz_a : G.Adj y z)
    (hAx_T : Ax = G.neighborFinset x \ T) (hAy_T : Ay = G.neighborFinset y \ T)
    (hAz_T : Az = G.neighborFinset z \ T)
    (hAx_s : Ax = {a₁, a₂}) (hAy_s : Ay = {b₁, b₂}) (hAz_s : Az = {c₁, c₂})
    (hb12 : b₁ ≠ b₂) (hbb : ¬ G.Adj b₁ b₂)
    (hadisj : Disjoint (G.neighborFinset a₁ ∩ R) (G.neighborFinset a₂ ∩ R))
    (hdisj_Ay_Ax : Disjoint Ay Ax) (hdisj_Ay_Az : Disjoint Ay Az)
    (hdisj_Ax_Az : Disjoint Ax Az)
    (hb1_c : (G.neighborFinset b₁ ∩ R).card = 3) (hb2_c : (G.neighborFinset b₂ ∩ R).card = 3)
    (hc1_c : (G.neighborFinset c₁ ∩ R).card = 3)
    (hR_zero : ∑ r ∈ R, (G.neighborFinset r ∩ R).card = 0) : False := by
  have hmiss : ∀ {q : V}, (G.neighborFinset q ∩ R).card = 3 →
      ∃ r₀ ∈ R, ¬ G.Adj q r₀ ∧ ∀ r ∈ R, r ≠ r₀ → G.Adj q r := fun {q} hqc ↦ by
    have hc_sdiff : (R \ (G.neighborFinset q ∩ R)).card = 1 := by
      have h := Finset.card_sdiff_add_card_inter R (G.neighborFinset q ∩ R)
      have : R ∩ (G.neighborFinset q ∩ R) = G.neighborFinset q ∩ R :=
        Finset.inter_eq_right.mpr Finset.inter_subset_right
      rw [this, hR_card, hqc] at h; omega
    obtain ⟨r₀, hr₀⟩ := Finset.card_eq_one.mp hc_sdiff
    have hr0_mem : r₀ ∈ R \ (G.neighborFinset q ∩ R) := hr₀ ▸ Finset.mem_singleton_self r₀
    rw [Finset.mem_sdiff, Finset.mem_inter, SimpleGraph.mem_neighborFinset] at hr0_mem
    refine ⟨r₀, hr0_mem.1, fun h ↦ hr0_mem.2 ⟨h, hr0_mem.1⟩, fun r hr hne ↦ ?_⟩
    by_contra hnr
    have hr_in : r ∈ R \ (G.neighborFinset q ∩ R) := Finset.mem_sdiff.mpr
      ⟨hr, fun hm ↦ hnr ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hm).1)⟩
    rw [hr₀, Finset.mem_singleton] at hr_in; exact hne hr_in
  obtain ⟨r_b1, hrb1_R, hnb1_r, h_b1_all⟩ := hmiss hb1_c
  obtain ⟨r_c1, hrc1_R, hnc1_r, h_c1_all⟩ := hmiss hc1_c
  have hR_no_edge : ∀ r ∈ R, ∀ r' ∈ R, ¬ G.Adj r r' := fun r hr r' hr' hrr' ↦ by
    have hsub : (G.neighborFinset r ∩ R).card = 0 := by
      have hle := Finset.single_le_sum (f := fun u ↦ (G.neighborFinset u ∩ R).card)
        (fun _ _ ↦ Nat.zero_le _) hr
      omega
    rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hsub
    exact hsub r' (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hrr', hr'⟩)
  have h_not_miss_two : ∀ {r p q : V}, r ∈ R → p ∈ A → q ∈ A → p ≠ q →
      p ∉ Ax → q ∉ Ax → ¬ G.Adj r p → ¬ G.Adj r q → False := by
    intro r p q hr hpA hqA hpq hpAx hqAx hrp hrq
    have hr_deg4 : (G.neighborFinset r ∩ A).card = 4 := by
      have hsplit : (G.neighborFinset r ∩ A).card + (G.neighborFinset r ∩ R).card = 4 := by
        have hsub : G.neighborFinset r ⊆ A ∪ R := fun s hs ↦ by
          by_cases hsT : s ∈ T
          · exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).mp hs) (hno_RT r hr s hsT)
          · rcases hR_def s with hsTA | hsR
            · rcases Finset.mem_union.mp hsTA with hsT' | hsA
              · exact absurd hsT' hsT
              · exact Finset.mem_union_left _ hsA
            · exact Finset.mem_union_right _ hsR
        have hd : Disjoint (G.neighborFinset r ∩ A) (G.neighborFinset r ∩ R) :=
          hRA_disj.symm.mono Finset.inter_subset_right Finset.inter_subset_right
        rw [← Finset.card_union_of_disjoint hd, ← Finset.inter_union_distrib_left,
          Finset.inter_eq_left.mpr hsub, ← SimpleGraph.degree, hreg r]
      have hzr : (G.neighborFinset r ∩ R).card = 0 := by
        have hle := Finset.single_le_sum (f := fun u ↦ (G.neighborFinset u ∩ R).card)
          (fun _ _ ↦ Nat.zero_le _) hr
        omega
      omega
    have hsub_A : G.neighborFinset r ∩ A ⊆ A \ {p, q} := fun s hs ↦ by
      rw [Finset.mem_inter] at hs; refine Finset.mem_sdiff.mpr ⟨hs.2, ?_⟩
      simp only [Finset.mem_insert, Finset.mem_singleton]
      rintro (rfl | rfl)
      · exact hrp ((SimpleGraph.mem_neighborFinset _ _ _).mp hs.1)
      · exact hrq ((SimpleGraph.mem_neighborFinset _ _ _).mp hs.1)
    have hsdiff_c : (A \ {p, q}).card = 4 := by
      have hcs := Finset.card_sdiff_add_card_inter A ({p, q} : Finset V)
      have hinter : A ∩ {p, q} = {p, q} := Finset.inter_eq_right.mpr fun s hs ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl
        · exact hpA
        · exact hqA
      rw [hinter, Finset.card_pair hpq, hA_card] at hcs; omega
    have heq_set : G.neighborFinset r ∩ A = A \ {p, q} :=
      Finset.eq_of_subset_of_card_le hsub_A (by omega)
    have ha1_in : r ∈ G.neighborFinset a₁ ∩ R := by
      have hs : a₁ ∈ G.neighborFinset r ∩ A := by
        rw [heq_set]; refine Finset.mem_sdiff.mpr
          ⟨hTA_mem x hx a₁ (hAx_T ▸ hAx_s ▸ by simp), ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl)
        · exact hpAx (hAx_s ▸ by simp)
        · exact hqAx (hAx_s ▸ by simp)
      exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hs).1).symm, hr⟩
    have ha2_in : r ∈ G.neighborFinset a₂ ∩ R := by
      have hs : a₂ ∈ G.neighborFinset r ∩ A := by
        rw [heq_set]; refine Finset.mem_sdiff.mpr
          ⟨hTA_mem x hx a₂ (hAx_T ▸ hAx_s ▸ by simp), ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton]
        rintro (rfl | rfl)
        · exact hpAx (hAx_s ▸ by simp)
        · exact hqAx (hAx_s ▸ by simp)
      exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr
        ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hs).1).symm, hr⟩
    exact Finset.disjoint_left.mp hadisj ha1_in ha2_in
  have hb1_A : b₁ ∈ A := hTA_mem y hy b₁ (hAy_T ▸ hAy_s ▸ by simp)
  have hb2_A : b₂ ∈ A := hTA_mem y hy b₂ (hAy_T ▸ hAy_s ▸ by simp)
  have hc1_A : c₁ ∈ A := hTA_mem z hz c₁ (hAz_T ▸ hAz_s ▸ by simp)
  have hc1_Ax : c₁ ∉ Ax := Finset.disjoint_left.mp hdisj_Ax_Az.symm (hAz_s ▸ by simp)
  have hb1_Ax : b₁ ∉ Ax := Finset.disjoint_left.mp hdisj_Ay_Ax (hAy_s ▸ by simp)
  have hb2_Ax : b₂ ∉ Ax := Finset.disjoint_left.mp hdisj_Ay_Ax (hAy_s ▸ by simp)
  have hb1_Ay : b₁ ∈ Ay := hAy_s ▸ by simp
  have hb2_Ay : b₂ ∈ Ay := hAy_s ▸ by simp
  have hc1_Az : c₁ ∈ Az := hAz_s ▸ by simp
  have hc1b1 : c₁ ≠ b₁ := fun h ↦ Finset.disjoint_left.mp hdisj_Ay_Az hb1_Ay (h ▸ hc1_Az)
  have hc1b2 : c₁ ≠ b₂ := fun h ↦ Finset.disjoint_left.mp hdisj_Ay_Az hb2_Ay (h ▸ hc1_Az)
  have hrc_rb_ne : r_c1 ≠ r_b1 := fun heq ↦ h_not_miss_two hrc1_R hc1_A hb1_A hc1b1
    hc1_Ax hb1_Ax (fun h ↦ hnc1_r h.symm) (fun h ↦ hnb1_r (heq ▸ h.symm))
  have h_rc1_b1 : G.Adj r_c1 b₁ := (h_b1_all r_c1 hrc1_R hrc_rb_ne).symm
  obtain ⟨r_b2, hrb2_R, hnb2_r, h_b2_all⟩ := hmiss hb2_c
  have h_rc1_b2 : G.Adj r_c1 b₂ := by
    by_cases heq : r_c1 = r_b2
    · exact False.elim (h_not_miss_two hrc1_R hc1_A hb2_A hc1b2 hc1_Ax hb2_Ax
        (fun h ↦ hnc1_r h.symm) (fun h ↦ hnb2_r (heq ▸ h.symm)))
    · exact (h_b2_all r_c1 hrc1_R heq).symm
  have h_rb1_b2 : G.Adj r_b1 b₂ := by
    by_cases heq : r_b1 = r_b2
    · exact False.elim (h_not_miss_two hrb1_R hb1_A hb2_A hb12 hb1_Ax hb2_Ax
        (fun h ↦ hnb1_r h.symm) (fun h ↦ hnb2_r (heq ▸ h.symm)))
    · exact (h_b2_all r_b1 hrb1_R heq).symm
  have hyb1 : G.Adj y b₁ :=
    ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp
      (hAy_T ▸ hAy_s ▸ by simp : b₁ ∈ G.neighborFinset y \ T)).1)
  have hyb2 : G.Adj y b₂ :=
    ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_sdiff.mp
      (hAy_T ▸ hAy_s ▸ by simp : b₂ ∈ G.neighborFinset y \ T)).1)
  have hxb1 : ¬ G.Adj x b₁ := fun h ↦ by
    have hm := (card_inter_eq_two_of_triangle_diamondFree hdiam hxy_a hxz_a hyz_a).2 b₁ h hyb1
    exact (Finset.mem_sdiff.mp (hAy_T ▸ hAy_s ▸ by simp : b₁ ∈ G.neighborFinset y \ T)).2
      (hm ▸ hz)
  have hxb2 : ¬ G.Adj x b₂ := fun h ↦ by
    have hm := (card_inter_eq_two_of_triangle_diamondFree hdiam hxy_a hxz_a hyz_a).2 b₂ h hyb2
    exact (Finset.mem_sdiff.mp (hAy_T ▸ hAy_s ▸ by simp : b₂ ∈ G.neighborFinset y \ T)).2
      (hm ▸ hz)
  have hnb1_r1 : ¬ G.Adj r_b1 b₁ := fun h ↦ hnb1_r h.symm
  have hy_rc1 : ¬ G.Adj y r_c1 := fun h ↦ hno_RT r_c1 hrc1_R y hy h.symm
  have hy_rb1 : ¬ G.Adj y r_b1 := fun h ↦ hno_RT r_b1 hrb1_R y hy h.symm
  have hx_rc1 : ¬ G.Adj x r_c1 := fun h ↦ hno_RT r_c1 hrc1_R x hx h.symm
  have hx_rb1 : ¬ G.Adj x r_b1 := fun h ↦ hno_RT r_b1 hrb1_R x hx h.symm
  have hrc_rb_nadj : ¬ G.Adj r_c1 r_b1 := hR_no_edge r_c1 hrc1_R r_b1 hrb1_R
  have hne_xb1 : x ≠ b₁ := fun h ↦
    (Finset.mem_sdiff.mp (hAy_T ▸ hAy_s ▸ by simp : b₁ ∈ G.neighborFinset y \ T)).2 (h ▸ hx)
  have hne_xb2 : x ≠ b₂ := fun h ↦
    (Finset.mem_sdiff.mp (hAy_T ▸ hAy_s ▸ by simp : b₂ ∈ G.neighborFinset y \ T)).2 (h ▸ hx)
  have hne_y_rc : y ≠ r_c1 := fun h ↦ Finset.disjoint_left.mp hRT_disj hrc1_R (h ▸ hy)
  have hne_y_rb : y ≠ r_b1 := fun h ↦ Finset.disjoint_left.mp hRT_disj hrb1_R (h ▸ hy)
  have hne_x_rc : x ≠ r_c1 := fun h ↦ Finset.disjoint_left.mp hRT_disj hrc1_R (h ▸ hx)
  have hne_x_rb : x ≠ r_b1 := fun h ↦ Finset.disjoint_left.mp hRT_disj hrb1_R (h ▸ hx)
  have hne_rb_b1 : r_b1 ≠ b₁ := fun h ↦ Finset.disjoint_left.mp hRA_disj hrb1_R (h ▸ hb1_A)
  exact no_a6_tuple ho3 hne_y_rc hne_y_rb hxy_a.ne.symm hyb1.ne hyb2.ne hrc_rb_ne
    hne_x_rc.symm h_rc1_b1.ne h_rc1_b2.ne hne_x_rb.symm hne_rb_b1 h_rb1_b2.ne hne_xb1 hne_xb2 hb12
    hy_rc1 hy_rb1 hxy_a.symm hyb1 hyb2 hrc_rb_nadj (fun h ↦ hx_rc1 h.symm)
    h_rc1_b1 h_rc1_b2 (fun h ↦ hx_rb1 h.symm) hnb1_r1 h_rb1_b2 (fun h ↦ hxb1 h) (fun h ↦ hxb2 h)
    hbb

/-! ### 2. Case 2: Triangle Exists and Diamond-Free -/

/-- A 13-vertex 4-regular `O_3`-free graph containing a triangle cannot be diamond-free. -/
theorem not_diamondFree_of_triangle_fourRegular_card13_o3Free {V : Type*} [Fintype V]
    [DecidableEq V] (hcard : Fintype.card V = 13) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) (ho3 : IsO3Free G)
    (htri : ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w)
    (hdiam : ∀ a b : V, G.Adj a b → (G.neighborFinset a ∩ G.neighborFinset b).card ≤ 1) :
    False := by
  rcases htri with ⟨u, v, w, huv, huw, hvw⟩
  have huv_ne : u ≠ v := huv.ne
  have huw_ne : u ≠ w := huw.ne
  have hvw_ne : v ≠ w := hvw.ne
  let T : Finset V := {u, v, w}
  have hT_card : T.card = 3 := by
    rw [Finset.card_insert_of_notMem, Finset.card_pair hvw_ne]; simp [huv_ne, huw_ne]
  let Au : Finset V := G.neighborFinset u \ T
  let Av : Finset V := G.neighborFinset v \ T
  let Aw : Finset V := G.neighborFinset w \ T
  have hAu_card : Au.card = 2 := card_sdiff_triangle hreg huv huw hvw
  have hAv_card : Av.card = 2 := by
    have hT' : T = {v, u, w} := by ext x; simp [T]; tauto
    change (G.neighborFinset v \ T).card = 2
    rw [hT']; exact card_sdiff_triangle hreg huv.symm hvw huw
  have hAw_card : Aw.card = 2 := by
    have hT' : T = {w, u, v} := by ext x; simp [T]; tauto
    change (G.neighborFinset w \ T).card = 2
    rw [hT']; exact card_sdiff_triangle hreg huw.symm hvw.symm huv
  have hAu_Av : Disjoint Au Av := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    simp only [Au, Av, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton, T] at h1 h2
    exact h1.2 (Or.inr (Or.inr
      ((card_inter_eq_two_of_triangle_diamondFree hdiam huv huw hvw).2 x h1.1 h2.1)))
  have hAu_Aw : Disjoint Au Aw := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    simp only [Au, Aw, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton, T] at h1 h2
    exact h1.2 (Or.inr (Or.inl
      ((card_inter_eq_two_of_triangle_diamondFree hdiam huw huv hvw.symm).2 x h1.1 h2.1)))
  have hAv_Aw : Disjoint Av Aw := Finset.disjoint_left.mpr fun x h1 h2 ↦ by
    simp only [Av, Aw, Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
      Finset.mem_singleton, T] at h1 h2
    exact h1.2 (Or.inl
      ((card_inter_eq_two_of_triangle_diamondFree hdiam hvw huv.symm huw.symm).2 x h1.1 h2.1))
  have hno_cross : ∀ x y z : V, x ∈ T → y ∈ T → z ∈ T → x ≠ y → x ≠ z → y ≠ z →
      G.Adj x y → G.Adj x z → G.Adj y z →
      ∀ a ∈ G.neighborFinset x \ T, ∀ b ∈ G.neighborFinset y \ T, ¬ G.Adj a b :=
    fun x y z hx hy hz hxy hxz hyz hxy_a hxz_a hyz_a a ha b hb hab ↦ by
      have hTx : T = {x, y, z} := by
        ext q; simp only [T, Finset.mem_insert, Finset.mem_singleton] at hx hy hz ⊢
        rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl <;>
          rcases hz with rfl | rfl | rfl <;> tauto
      have ha' : G.Adj x a ∧ a ∉ T := by simpa [SimpleGraph.mem_neighborFinset] using ha
      have hb' : G.Adj y b ∧ b ∉ T := by simpa [SimpleGraph.mem_neighborFinset] using hb
      have hnot_yb : ¬ G.Adj x b := fun hxb ↦ hb'.2 (hTx ▸ by
        simp [(card_inter_eq_two_of_triangle_diamondFree hdiam hxy_a hxz_a hyz_a).2 b hxb hb'.1])
      have hnot_ya : ¬ G.Adj y a := fun hya ↦ ha'.2 (hTx ▸ by
        simp [(card_inter_eq_two_of_triangle_diamondFree hdiam hxy_a hxz_a hyz_a).2 a ha'.1 hya])
      have hnot_za : ¬ G.Adj z a := fun hza ↦ ha'.2 (hTx ▸ by
        simp [(card_inter_eq_two_of_triangle_diamondFree hdiam hxz_a hxy_a hyz_a.symm).2
          a ha'.1 hza])
      have hnot_zb : ¬ G.Adj z b := fun hzb ↦ hb'.2 (hTx ▸ by
        simp [(card_inter_eq_two_of_triangle_diamondFree hdiam hyz_a hxy_a.symm hxz_a.symm).2
          b hb'.1 hzb])
      exact no_house_tuple ho3 hxy hxz ha'.1.ne (fun h ↦ hb'.2 (hTx ▸ by simp [h]))
        hyz (fun h ↦ ha'.2 (hTx ▸ by simp [h])) hb'.1.ne (fun h ↦ ha'.2 (hTx ▸ by simp [h]))
        (fun h ↦ hb'.2 (hTx ▸ by simp [h])) hab.ne hxy_a hxz_a ha'.1 hyz_a hb'.1 hab
        hnot_yb hnot_ya hnot_za hnot_zb
  let A : Finset V := Au ∪ Av ∪ Aw
  let R : Finset V := univ \ (T ∪ A)
  have hT_disj_A : Disjoint T A := Finset.disjoint_left.mpr fun x hx hA ↦ by
    simp only [A, Au, Av, Aw, Finset.mem_union, Finset.mem_sdiff] at hA
    rcases hA with (⟨_, hn⟩ | ⟨_, hn⟩) | ⟨_, hn⟩ <;> exact hn hx
  have hA_card : A.card = 6 := by
    rw [Finset.card_union_of_disjoint (Finset.disjoint_union_left.mpr ⟨hAu_Aw, hAv_Aw⟩),
      Finset.card_union_of_disjoint hAu_Av, hAu_card, hAv_card, hAw_card]
  have hTA_card : (T ∪ A).card = 9 := by
    rw [Finset.card_union_of_disjoint hT_disj_A, hT_card, hA_card]
  have hR_card : R.card = 4 := by
    dsimp only [R]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ _),
      Finset.card_univ, hcard, hTA_card]
  have hR_disj_T : Disjoint R T := Finset.disjoint_left.mpr fun _ hx hxt ↦
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_left _ hxt)
  have hR_disj_A : Disjoint R A := Finset.disjoint_left.mpr fun _ hx hxa ↦
    (Finset.mem_sdiff.mp hx).2 (Finset.mem_union_right _ hxa)
  have hR_def : ∀ z : V, z ∈ T ∪ A ∨ z ∈ R := fun z ↦
    if hz : z ∈ T ∪ A then Or.inl hz else Or.inr (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hz⟩)
  have hTA_mem : ∀ t ∈ T, ∀ q ∈ G.neighborFinset t \ T, q ∈ A := fun t ht q hq ↦ by
    simp only [T, Finset.mem_insert, Finset.mem_singleton] at ht
    rcases ht with rfl | rfl | rfl
    · exact Finset.mem_union_left _ (Finset.mem_union_left _ hq)
    · exact Finset.mem_union_left _ (Finset.mem_union_right _ hq)
    · exact Finset.mem_union_right _ hq
  have hno_RT : ∀ r ∈ R, ∀ t ∈ T, ¬ G.Adj r t := fun r hr t ht hrt ↦
    Finset.disjoint_left.mp hR_disj_A hr (hTA_mem t ht r
      (Finset.mem_sdiff.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hrt.symm,
        Finset.disjoint_left.mp hR_disj_T hr⟩))
  have hno_AuAv : ∀ a ∈ Au, ∀ b ∈ Av, ¬ G.Adj a b := hno_cross u v w
    (by simp [T]) (by simp [T]) (by simp [T]) huv_ne huw_ne hvw_ne huv huw hvw
  have hno_AuAw : ∀ a ∈ Au, ∀ b ∈ Aw, ¬ G.Adj a b := hno_cross u w v
    (by simp [T]) (by simp [T]) (by simp [T]) huw_ne huv_ne hvw_ne.symm huw huv hvw.symm
  have hno_AvAw : ∀ a ∈ Av, ∀ b ∈ Aw, ¬ G.Adj a b := hno_cross v w u
    (by simp [T]) (by simp [T]) (by simp [T]) hvw_ne huv_ne.symm huw_ne.symm hvw huv.symm huw.symm
  obtain ⟨u₁, u₂, hu12, hAu_eq, hAu_adj, hAu_non⟩ :=
    diamondFree_A_pair_deg hreg hdiam huv huw hvw rfl rfl rfl rfl rfl hT_disj_A hR_disj_T
      hR_disj_A hR_def hno_AuAv hno_AuAw hno_AvAw (by simp) rfl
      (fun z hz ↦ Finset.mem_union_left _ (Finset.mem_union_left _ hz)) hAu_card
  obtain ⟨v₁, v₂, hv12, hAv_eq, hAv_adj, hAv_non⟩ :=
    diamondFree_A_pair_deg hreg hdiam huv huw hvw rfl rfl rfl rfl rfl hT_disj_A hR_disj_T
      hR_disj_A hR_def hno_AuAv hno_AuAw hno_AvAw (by simp) rfl
      (fun z hz ↦ Finset.mem_union_left _ (Finset.mem_union_right _ hz)) hAv_card
  obtain ⟨w₁, w₂, hw12, hAw_eq, hAw_adj, hAw_non⟩ :=
    diamondFree_A_pair_deg hreg hdiam huv huw hvw rfl rfl rfl rfl rfl hT_disj_A hR_disj_T
      hR_disj_A hR_def hno_AuAv hno_AuAw hno_AvAw (by simp) rfl
      (fun z hz ↦ Finset.mem_union_right _ hz) hAw_card
  have hsum_R_total : ∑ r ∈ R, (G.neighborFinset r ∩ A).card +
      ∑ r ∈ R, (G.neighborFinset r ∩ R).card = 16 := by
    have hsplit : ∀ r ∈ R, (G.neighborFinset r ∩ A).card + (G.neighborFinset r ∩ R).card = 4 := by
      intro r hr
      have hsub : G.neighborFinset r ⊆ A ∪ R := fun z hz ↦ by
        by_cases hzT : z ∈ T
        · exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).mp hz) (hno_RT r hr z hzT)
        · rcases hR_def z with hzTA | hzR
          · rcases Finset.mem_union.mp hzTA with hzT' | hzA
            · exact absurd hzT' hzT
            · exact Finset.mem_union_left _ hzA
          · exact Finset.mem_union_right _ hzR
      have hd : Disjoint (G.neighborFinset r ∩ A) (G.neighborFinset r ∩ R) :=
        hR_disj_A.symm.mono Finset.inter_subset_right Finset.inter_subset_right
      rw [← Finset.card_union_of_disjoint hd, ← Finset.inter_union_distrib_left,
        Finset.inter_eq_left.mpr hsub, ← SimpleGraph.degree, hreg r]
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hsplit, Finset.sum_const, smul_eq_mul,
      hR_card]
  have hsum_AR : ∑ r ∈ R, (G.neighborFinset r ∩ A).card =
      (G.neighborFinset u₁ ∩ R).card + (G.neighborFinset u₂ ∩ R).card +
      (G.neighborFinset v₁ ∩ R).card + (G.neighborFinset v₂ ∩ R).card +
      (G.neighborFinset w₁ ∩ R).card + (G.neighborFinset w₂ ∩ R).card := by
    rw [← finset_card_inter_sub G A R]
    have hA_eq : A = ({u₁, u₂} : Finset V) ∪ ({v₁, v₂} ∪ {w₁, w₂}) := by
      dsimp only [A]; rw [← hAu_eq, ← hAv_eq, ← hAw_eq, Finset.union_assoc]
    have hd1 : Disjoint ({u₁, u₂} : Finset V) ({v₁, v₂} ∪ {w₁, w₂}) := by
      have hd1' : Disjoint Au (Av ∪ Aw) := Finset.disjoint_union_right.mpr ⟨hAu_Av, hAu_Aw⟩
      simpa only [Au, Av, Aw, T, hAu_eq, hAv_eq, hAw_eq] using hd1'
    have hd2 : Disjoint ({v₁, v₂} : Finset V) {w₁, w₂} := by
      simpa only [Av, Aw, T, hAv_eq, hAw_eq] using hAv_Aw
    rw [hA_eq, Finset.sum_union hd1, Finset.sum_union hd2,
      Finset.sum_pair hu12, Finset.sum_pair hv12, Finset.sum_pair hw12]; omega
  have hsum_R_even : Even (∑ r ∈ R, (G.neighborFinset r ∩ R).card) := sum_deg_within G R
  by_cases hu : G.Adj u₁ u₂ <;> by_cases hv : G.Adj v₁ v₂ <;> by_cases hw : G.Adj w₁ w₂
  · obtain ⟨hu1, hu2, hud⟩ := hAu_adj hu; obtain ⟨hv1, hv2, hvd⟩ := hAv_adj hv
    obtain ⟨_, _⟩ := hAw_adj hw
    exact diamondFree_kill_two_edges ho3 hdiam hR_card hR_disj_T hno_RT (by simp [T]) (by simp [T])
      rfl rfl hAu_eq hAv_eq hu12 hv12 hAu_Av hu hv hu1 hu2 hud hv1 hv2 hvd (by omega)
  · obtain ⟨hu1, hu2, hud⟩ := hAu_adj hu; obtain ⟨hv1, hv2, hvd⟩ := hAv_adj hv
    obtain ⟨_, _⟩ := hAw_non hw
    exact diamondFree_kill_two_edges ho3 hdiam hR_card hR_disj_T hno_RT (by simp [T]) (by simp [T])
      rfl rfl hAu_eq hAv_eq hu12 hv12 hAu_Av hu hv hu1 hu2 hud hv1 hv2 hvd (by omega)
  · obtain ⟨hu1, hu2, hud⟩ := hAu_adj hu; obtain ⟨_, _⟩ := hAv_non hv
    obtain ⟨hw1, hw2, hwd⟩ := hAw_adj hw
    exact diamondFree_kill_two_edges ho3 hdiam hR_card hR_disj_T hno_RT (by simp [T]) (by simp [T])
      rfl rfl hAu_eq hAw_eq hu12 hw12 hAu_Aw hu hw hu1 hu2 hud hw1 hw2 hwd (by omega)
  · obtain ⟨hu1, hu2, hud⟩ := hAu_adj hu; obtain ⟨hv1, hv2⟩ := hAv_non hv
    obtain ⟨hw1, _⟩ := hAw_non hw
    exact diamondFree_kill_one_edge hreg ho3 hdiam hA_card hR_card hR_disj_T hR_disj_A hno_RT
      hR_def hTA_mem (by simp [T]) (by simp [T]) (by simp [T]) huv huw hvw rfl rfl rfl
      hAu_eq hAv_eq hAw_eq hv12 hv hud hAu_Av.symm hAv_Aw hAu_Aw hv1 hv2 hw1 (by omega)
  · obtain ⟨_, _⟩ := hAu_non hu; obtain ⟨hv1, hv2, hvd⟩ := hAv_adj hv
    obtain ⟨hw1, hw2, hwd⟩ := hAw_adj hw
    exact diamondFree_kill_two_edges ho3 hdiam hR_card hR_disj_T hno_RT (by simp [T]) (by simp [T])
      rfl rfl hAv_eq hAw_eq hv12 hw12 hAv_Aw hv hw hv1 hv2 hvd hw1 hw2 hwd (by omega)
  · obtain ⟨hu1, hu2⟩ := hAu_non hu; obtain ⟨hv1, hv2, hvd⟩ := hAv_adj hv
    obtain ⟨hw1, _⟩ := hAw_non hw
    exact diamondFree_kill_one_edge hreg ho3 hdiam hA_card hR_card hR_disj_T hR_disj_A hno_RT
      hR_def hTA_mem (by simp [T]) (by simp [T]) (by simp [T]) huv.symm hvw huw rfl rfl rfl
      hAv_eq hAu_eq hAw_eq hu12 hu hvd hAu_Av hAu_Aw hAv_Aw hu1 hu2 hw1 (by omega)
  · obtain ⟨hu1, hu2⟩ := hAu_non hu; obtain ⟨hv1, _⟩ := hAv_non hv
    obtain ⟨hw1, hw2, hwd⟩ := hAw_adj hw
    exact diamondFree_kill_one_edge hreg ho3 hdiam hA_card hR_card hR_disj_T hR_disj_A hno_RT
      hR_def hTA_mem (by simp [T]) (by simp [T]) (by simp [T]) huw.symm hvw.symm huv rfl rfl rfl
      hAw_eq hAu_eq hAv_eq hu12 hu hwd hAu_Aw hAu_Av hAv_Aw.symm hu1 hu2 hv1 (by omega)
  · obtain ⟨_, _⟩ := hAu_non hu; obtain ⟨_, _⟩ := hAv_non hv
    obtain ⟨_, _⟩ := hAw_non hw; omega

end Papers.arxiv_2509_26135
