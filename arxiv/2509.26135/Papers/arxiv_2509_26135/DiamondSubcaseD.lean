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

public import Papers.arxiv_2509_26135.DiamondSubcaseD1

/-!
# Diamond Case 3(D) Completion (`M_{5057}` Isomorphism)

Proves `case3d_iso_graphM5057`, completing Case 3(D) of Section III.C.2:
1. Step 2: the neighbor triples `A = N(p₅) ∩ R` and `B = N(p₆) ∩ R` coincide (`A = B`).
2. Step 3: the two remaining vertices `{d₁, d₂} = R \ A` are non-adjacent (`¬ G.Adj d₁ d₂`).
3. Step 4: `x` and `y` are adjacent, `A` sends all edges to `{d₁, d₂}`, and `{d₁, d₂}` matches
   perfectly with `{x, y}`, yielding `G ≃g graphM5057`.

## Main declarations

* `Papers.arxiv_2509_26135.case3d_iso_graphM5057`

## Source correspondence

* Section III.C.2, Table 1, Case 3(D) of `GUPB-forbidden-induced-arXiv-v2.tex`
  (`arXiv:2509.26135v3`).
-/

@[expose] public section

namespace Papers.arxiv_2509_26135

open Finset SimpleGraph

private lemma sum_inter_card_comm_d {V : Type*} [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (S T : Finset V) :
    ∑ u ∈ S, (G.neighborFinset u ∩ T).card = ∑ v ∈ T, (G.neighborFinset v ∩ S).card := by
  have h1 : ∀ u ∈ S, (G.neighborFinset u ∩ T).card =
      ∑ v ∈ T, if G.Adj u v then 1 else 0 := fun u _ ↦ by
    rw [← Finset.card_filter]; congr 1; ext v; simp [SimpleGraph.mem_neighborFinset, and_comm]
  have h2 : ∀ v ∈ T, (G.neighborFinset v ∩ S).card =
      ∑ u ∈ S, if G.Adj u v then 1 else 0 := fun v _ ↦ by
    rw [← Finset.card_filter]; congr 1; ext u
    simp [SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
  rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]

private lemma card_pair_adj_sum {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] {S : Finset V} {x y : V} (hxy : x ≠ y) :
    ∑ u ∈ S, (G.neighborFinset u ∩ {x, y}).card =
      (G.neighborFinset x ∩ S).card + (G.neighborFinset y ∩ S).card := by
  rw [sum_inter_card_comm_d, Finset.sum_pair hxy]

private lemma card_sdiff_eq_of_inter {V : Type*} [DecidableEq V] (S T : Finset V) :
    (S \ T).card = S.card - (S ∩ T).card := by
  have h := Finset.card_sdiff_add_card_inter S T
  omega

private lemma card_three_elim {V : Type*} [DecidableEq V] {S : Finset V} (hS : S.card = 3) :
    ∃ a b c : V, a ≠ b ∧ a ≠ c ∧ b ≠ c ∧ S = {a, b, c} := by
  obtain ⟨a, ha⟩ := Finset.card_pos.mp (by omega : 0 < S.card)
  have hc2 : (S \ {a}).card = 2 := by
    rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr ha),
      Finset.card_singleton, hS]
  obtain ⟨b, c, hbc, hbc_eq⟩ := Finset.card_eq_two.mp hc2
  have hb := Finset.mem_sdiff.mp (hbc_eq ▸ by simp : b ∈ S \ {a})
  have hc := Finset.mem_sdiff.mp (hbc_eq ▸ by simp : c ∈ S \ {a})
  have hba : b ≠ a := by simpa using hb.2
  have hca : c ≠ a := by simpa using hc.2
  refine ⟨a, b, c, hba.symm, hca.symm, hbc, ?_⟩
  symm; apply Finset.eq_of_subset_of_card_le
  · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [ha, hb.1, hc.1]
  · rw [Finset.card_insert_of_notMem (by simp [hba.symm, hca.symm]),
      Finset.card_pair hbc, hS]

private lemma r_not_s8 {V : Type*} [Fintype V] [DecidableEq V] {v₀ v₁ v₂ v₃ p₅ p₆ x y : V}
    {R : Finset V} (hR_eq : R = Finset.univ \ {v₀, v₁, v₂, v₃, p₅, p₆, x, y})
    {r : V} (hr : r ∈ R) :
    r ≠ v₀ ∧ r ≠ v₁ ∧ r ≠ v₂ ∧ r ≠ v₃ ∧ r ≠ p₅ ∧ r ≠ p₆ ∧ r ≠ x ∧ r ≠ y := by
  rw [hR_eq] at hr
  simpa [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] using hr

private lemma xy_inter_R_le_two {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    {v₀ v₁ v₂ v₃ p₅ p₆ x y : V} {R : Finset V}
    (hR_eq : R = Finset.univ \ {v₀, v₁, v₂, v₃, p₅, p₆, x, y})
    (h23 : v₂ ≠ v₃) (a2x : G.Adj v₂ x) (a2y : G.Adj v₂ y)
    (a3x : G.Adj v₃ x) (a3y : G.Adj v₃ y) :
    ∀ u ∈ ({x, y} : Finset V), (G.neighborFinset u ∩ R).card ≤ 2 := fun u hu ↦ by
  have hdisj : Disjoint ({v₂, v₃} : Finset V) (G.neighborFinset u ∩ R) :=
    Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
      have hzR := (Finset.mem_inter.mp hz2).2
      rcases Finset.mem_insert.mp hz1 with rfl | hz1'
      · exact (r_not_s8 hR_eq hzR).2.2.1 rfl
      · rw [Finset.mem_singleton.mp hz1'] at hzR; exact (r_not_s8 hR_eq hzR).2.2.2.1 rfl
  have hsub : {v₂, v₃} ∪ (G.neighborFinset u ∩ R) ⊆ G.neighborFinset u := Finset.union_subset
    (fun z hz ↦ by
      rw [SimpleGraph.mem_neighborFinset]
      rcases Finset.mem_insert.mp hz with rfl | hz'
      · rcases Finset.mem_insert.mp hu with rfl | hu'
        exacts [a2x.symm, (Finset.mem_singleton.mp hu' ▸ a2y).symm]
      · rw [Finset.mem_singleton.mp hz']
        rcases Finset.mem_insert.mp hu with rfl | hu'
        exacts [a3x.symm, (Finset.mem_singleton.mp hu' ▸ a3y).symm]) Finset.inter_subset_left
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, Finset.card_pair h23,
    SimpleGraph.card_neighborFinset_eq_degree, hreg u] at hle
  omega

private lemma not_adj_xy_of_sum_R_eq_4 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    {v₀ v₁ v₂ v₃ p₅ p₆ x y : V} {R : Finset V}
    (hR_eq : R = Finset.univ \ {v₀, v₁, v₂, v₃, p₅, p₆, x, y})
    (hxy : x ≠ y) (h23 : v₂ ≠ v₃) (h2y : v₂ ≠ y) (h3y : v₃ ≠ y)
    (a2x : G.Adj v₂ x) (a2y : G.Adj v₂ y) (a3x : G.Adj v₃ x) (a3y : G.Adj v₃ y)
    (hsum : ∑ r ∈ R, (G.neighborFinset r ∩ {x, y}).card = 4) : ¬ G.Adj x y := by
  have h_le2 := xy_inter_R_le_two hreg hR_eq h23 a2x a2y a3x a3y
  rw [card_pair_adj_sum hxy] at hsum
  have hx2 : (G.neighborFinset x ∩ R).card = 2 := by
    have := h_le2 x (by simp); have := h_le2 y (by simp); omega
  intro hxy_a
  have hdisj : Disjoint ({v₂, v₃, y} : Finset V) (G.neighborFinset x ∩ R) :=
    Finset.disjoint_left.mpr fun q hq1 hq2 ↦ by
      have hqR := (Finset.mem_inter.mp hq2).2
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq1
      rcases hq1 with rfl | rfl | rfl
      exacts [(r_not_s8 hR_eq hqR).2.2.1 rfl, (r_not_s8 hR_eq hqR).2.2.2.1 rfl,
        (r_not_s8 hR_eq hqR).2.2.2.2.2.2.2 rfl]
  have hsub : {v₂, v₃, y} ∪ (G.neighborFinset x ∩ R) ⊆ G.neighborFinset x :=
    Finset.union_subset (fun q hq ↦ by
      rw [SimpleGraph.mem_neighborFinset]
      simp only [Finset.mem_insert, Finset.mem_singleton] at hq
      rcases hq with rfl | rfl | rfl
      exacts [a2x.symm, a3x.symm, hxy_a]) Finset.inter_subset_left
  have hc3 : ({v₂, v₃, y} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [h23, h2y]), Finset.card_pair h3y]
  have hle := Finset.card_le_card hsub
  rw [Finset.card_union_of_disjoint hdisj, hc3, hx2,
    SimpleGraph.card_neighborFinset_eq_degree, hreg x] at hle
  omega

private lemma R_eq_pair_union_A {V : Type*} [DecidableEq V] {R A : Finset V} {d₁ d₂ : V}
    (hA_sub : A ⊆ R) (hd1R : d₁ ∈ R) (hd2R : d₂ ∈ R)
    (hR_sub : R ⊆ insert d₁ (insert d₂ A)) : R = {d₁, d₂} ∪ A := by
  have hsub : ({d₁, d₂} ∪ A : Finset V) ⊆ R := Finset.union_subset
    (Finset.insert_subset_iff.mpr ⟨hd1R, Finset.singleton_subset_iff.mpr hd2R⟩) hA_sub
  exact (Finset.eq_of_subset_of_card_le hsub (by
    have hsub' : R ⊆ {d₁, d₂} ∪ A := fun z hz ↦ by
      rcases Finset.mem_insert.mp (hR_sub hz) with rfl | hz'
      · exact Finset.mem_union_left _ (by simp)
      · rcases Finset.mem_insert.mp hz' with rfl | hz''
        · exact Finset.mem_union_left _ (by simp)
        · exact Finset.mem_union_right _ hz''
    exact Finset.card_le_card hsub')).symm

private lemma A_deg_sum_d12_xy {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    {v₀ v₁ v₂ v₃ p₅ p₆ x y : V} {R A : Finset V} {d₁ d₂ : V}
    (h56 : p₅ ≠ p₆) (h5x : p₅ ≠ x) (h5y : p₅ ≠ y) (h6x : p₆ ≠ x) (h6y : p₆ ≠ y)
    (hR_eq : R = Finset.univ \ {v₀, v₁, v₂, v₃, p₅, p₆, x, y})
    (hA_def : A = G.neighborFinset p₅ ∩ R)
    (hA_ind : ∀ u ∈ A, ∀ w ∈ A, ¬ G.Adj u w) (hB_eq : G.neighborFinset p₆ ∩ R = A)
    (hd1R : d₁ ∈ R) (hd2R : d₂ ∈ R)
    (hR_sub : R ⊆ insert d₁ (insert d₂ A))
    (hSub_R : ∀ r ∈ R, G.neighborFinset r ⊆ {p₅, p₆, x, y} ∪ R) :
    ∀ z ∈ A, (G.neighborFinset z ∩ {d₁, d₂}).card + (G.neighborFinset z ∩ {x, y}).card = 2 := by
  intro z hz
  have hA_sub : A ⊆ R := hA_def ▸ Finset.inter_subset_right
  have hzR := hA_sub hz
  have hd1n := r_not_s8 hR_eq hd1R
  have hd2n := r_not_s8 hR_eq hd2R
  have hp5_A : ∀ r ∈ R, G.Adj p₅ r ↔ r ∈ A := fun r hr ↦ by
    rw [hA_def, Finset.mem_inter, SimpleGraph.mem_neighborFinset]; simp [hr]
  have hp6_A : ∀ r ∈ R, G.Adj p₆ r ↔ r ∈ A := fun r hr ↦ by
    rw [← hB_eq, Finset.mem_inter, SimpleGraph.mem_neighborFinset]; simp [hr]
  have hdisj : Disjoint (G.neighborFinset z ∩ {d₁, d₂}) (G.neighborFinset z ∩ {x, y}) :=
    Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
      rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw1).2 with rfl | hw1'
      · rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw2).2 with hwx | hwy
        exacts [hd1n.2.2.2.2.2.2.1 hwx, hd1n.2.2.2.2.2.2.2 (Finset.mem_singleton.mp hwy)]
      · rw [Finset.mem_singleton.mp hw1'] at hw2
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw2).2 with hwx | hwy
        exacts [hd2n.2.2.2.2.2.2.1 hwx, hd2n.2.2.2.2.2.2.2 (Finset.mem_singleton.mp hwy)]
  have hsub : G.neighborFinset z ⊆
      {p₅, p₆} ∪ ((G.neighborFinset z ∩ {d₁, d₂}) ∪ (G.neighborFinset z ∩ {x, y})) :=
    fun w hw ↦ by
      have hw' := hSub_R z hzR hw; have hzw := (SimpleGraph.mem_neighborFinset _ _ _).mp hw
      rcases Finset.mem_union.mp hw' with hw4 | hwR
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hw4
        rcases hw4 with rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ (by simp)
        · exact Finset.mem_union_left _ (by simp)
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨hw, by simp⟩))
        · exact Finset.mem_union_right _ (Finset.mem_union_right _
            (Finset.mem_inter.mpr ⟨hw, by simp⟩))
      · rcases Finset.mem_insert.mp (hR_sub hwR) with rfl | hwR'
        · exact Finset.mem_union_right _ (Finset.mem_union_left _
            (Finset.mem_inter.mpr ⟨hw, by simp⟩))
        · rcases Finset.mem_insert.mp hwR' with rfl | hwA
          · exact Finset.mem_union_right _ (Finset.mem_union_left _
              (Finset.mem_inter.mpr ⟨hw, by simp⟩))
          · exact absurd hzw (hA_ind z hz w hwA)
  have hdisj56 : Disjoint ({p₅, p₆} : Finset V)
      ((G.neighborFinset z ∩ {d₁, d₂}) ∪ (G.neighborFinset z ∩ {x, y})) :=
    Finset.disjoint_left.mpr fun w hw1 hw2 ↦ by
      rcases Finset.mem_union.mp hw2 with hw2' | hw2'
      · rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw2').2 with hwd1 | hwd2
        · rw [hwd1] at hw1
          rcases Finset.mem_insert.mp hw1 with h5 | h6
          exacts [hd1n.2.2.2.2.1 h5, hd1n.2.2.2.2.2.1 (Finset.mem_singleton.mp h6)]
        · rw [Finset.mem_singleton.mp hwd2] at hw1
          rcases Finset.mem_insert.mp hw1 with h5 | h6
          exacts [hd2n.2.2.2.2.1 h5, hd2n.2.2.2.2.2.1 (Finset.mem_singleton.mp h6)]
      · rcases Finset.mem_insert.mp (Finset.mem_inter.mp hw2').2 with hwx | hwy
        · rw [hwx] at hw1
          rcases Finset.mem_insert.mp hw1 with h5 | h6
          exacts [h5x h5.symm, h6x (Finset.mem_singleton.mp h6).symm]
        · rw [Finset.mem_singleton.mp hwy] at hw1
          rcases Finset.mem_insert.mp hw1 with h5 | h6
          exacts [h5y h5.symm, h6y (Finset.mem_singleton.mp h6).symm]
  have hp56_sub : ({p₅, p₆} : Finset V) ⊆ G.neighborFinset z := fun w hw ↦ by
    rw [SimpleGraph.mem_neighborFinset]
    rcases Finset.mem_insert.mp hw with rfl | hw'
    · exact ((hp5_A z hzR).mpr hz).symm
    · rw [Finset.mem_singleton.mp hw']; exact ((hp6_A z hzR).mpr hz).symm
  have hsup : {p₅, p₆} ∪ ((G.neighborFinset z ∩ {d₁, d₂}) ∪ (G.neighborFinset z ∩ {x, y})) ⊆
      G.neighborFinset z := Finset.union_subset hp56_sub
    (Finset.union_subset Finset.inter_subset_left Finset.inter_subset_left)
  have heq := Finset.eq_of_subset_of_card_le hsup (Finset.card_le_card hsub)
  have hc := congrArg Finset.card heq
  rw [Finset.card_union_of_disjoint hdisj56, Finset.card_pair h56,
    Finset.card_union_of_disjoint hdisj, SimpleGraph.card_neighborFinset_eq_degree, hreg z] at hc
  omega

private lemma nodup8_unpack {V : Type*} {v₀ v₁ v₂ v₃ p₅ p₆ x y : V}
    (h : [v₀, v₁, v₂, v₃, p₅, p₆, x, y].Nodup) :
    (v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₀ ≠ p₅ ∧ v₀ ≠ p₆ ∧ v₀ ≠ x ∧ v₀ ≠ y) ∧
    (v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₁ ≠ p₅ ∧ v₁ ≠ p₆ ∧ v₁ ≠ x ∧ v₁ ≠ y) ∧
    (v₂ ≠ v₃ ∧ v₂ ≠ p₅ ∧ v₂ ≠ p₆ ∧ v₂ ≠ x ∧ v₂ ≠ y) ∧
    (v₃ ≠ p₅ ∧ v₃ ≠ p₆ ∧ v₃ ≠ x ∧ v₃ ≠ y) ∧
    (p₅ ≠ p₆ ∧ p₅ ≠ x ∧ p₅ ≠ y) ∧ (p₆ ≠ x ∧ p₆ ≠ y) ∧ x ≠ y := by
  simpa only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_self, and_true, ← ne_eq] using h

private lemma step2_A_eq_B {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) (ho3 : IsO3Free G)
    {v₀ v₁ v₂ v₃ p₅ p₆ x y : V} {R A B : Finset V}
    (hnodup : [v₀, v₁, v₂, v₃, p₅, p₆, x, y].Nodup)
    (hR_eq : R = Finset.univ \ {v₀, v₁, v₂, v₃, p₅, p₆, x, y}) (hR_card : R.card = 5)
    (hA_def : A = G.neighborFinset p₅ ∩ R) (hB_def : B = G.neighborFinset p₆ ∩ R)
    (hA_card : A.card = 3) (hB_card : B.card = 3)
    (hA_ind : ∀ u ∈ A, ∀ w ∈ A, ¬ G.Adj u w) (hB_ind : ∀ u ∈ B, ∀ w ∈ B, ¬ G.Adj u w)
    (a2x : G.Adj v₂ x) (a2y : G.Adj v₂ y) (a3x : G.Adj v₃ x) (a3y : G.Adj v₃ y)
    (hSub_R : ∀ r ∈ R, G.neighborFinset r ⊆ {p₅, p₆, x, y} ∪ R) : A = B := by
  obtain ⟨⟨h01, h02, h03, h05, h06, h0x, h0y⟩, ⟨h12, h13, h15, h16, h1x, h1y⟩,
    ⟨h23, h25, h26, h2x, h2y⟩, ⟨h35, h36, h3x, h3y⟩, ⟨h56, h5x, h5y⟩, ⟨h6x, h6y⟩, hxy⟩ :=
    nodup8_unpack hnodup
  have hA_sub : A ⊆ R := hA_def ▸ Finset.inter_subset_right
  have hB_sub : B ⊆ R := hB_def ▸ Finset.inter_subset_right
  have hp5_A : ∀ r ∈ R, G.Adj p₅ r ↔ r ∈ A := fun r hr ↦ by
    rw [hA_def, Finset.mem_inter, SimpleGraph.mem_neighborFinset]; simp [hr]
  have hp6_B : ∀ r ∈ R, G.Adj p₆ r ↔ r ∈ B := fun r hr ↦ by
    rw [hB_def, Finset.mem_inter, SimpleGraph.mem_neighborFinset]; simp [hr]
  have h_le2 := xy_inter_R_le_two hreg hR_eq h23 a2x a2y a3x a3y
  have hxR_le : (G.neighborFinset x ∩ R).card ≤ 2 := h_le2 x (by simp)
  have hyR_le : (G.neighborFinset y ∩ R).card ≤ 2 := h_le2 y (by simp)
  have hu_le : (A ∪ B).card ≤ 5 := hR_card ▸ Finset.card_le_card (Finset.union_subset hA_sub hB_sub)
  have hu_inter := Finset.card_union_add_card_inter A B
  rw [hA_card, hB_card] at hu_inter
  rcases Nat.lt_trichotomy (A ∩ B).card 2 with h_lt | h_eq2 | h_gt
  · have hinter_eq1 : (A ∩ B).card = 1 := by omega
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hinter_eq1
    have haAB : a ∈ A ∩ B := ha_eq ▸ Finset.mem_singleton_self a
    have haA : a ∈ A := (Finset.mem_inter.mp haAB).1
    have haB : a ∈ B := (Finset.mem_inter.mp haAB).2
    have haR : a ∈ R := hA_sub haA
    have hAB_eq_R : A ∪ B = R :=
      Finset.eq_of_subset_of_card_le (Finset.union_subset hA_sub hB_sub) (by omega)
    have ha_nR : ∀ r ∈ R, ¬ G.Adj a r := fun r hr ↦ by
      rw [← hAB_eq_R, Finset.mem_union] at hr
      rcases hr with hrA | hrB
      · exact hA_ind a haA r hrA
      · exact hB_ind a haB r hrB
    have ha_sub4 : G.neighborFinset a ⊆ {p₅, p₆, x, y} := fun z hz ↦ by
      have hz' := hSub_R a haR hz
      rcases Finset.mem_union.mp hz' with hz4 | hzR
      · exact hz4
      · exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).mp hz) (ha_nR z hzR)
    have hc4 : ({p₅, p₆, x, y} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h56, h5x, h5y]),
        Finset.card_insert_of_notMem (by simp [h6x, h6y]), Finset.card_pair hxy]
    have ha_eq4 : G.neighborFinset a = {p₅, p₆, x, y} := Finset.eq_of_subset_of_card_le ha_sub4
      (by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg a, hc4])
    have aax : G.Adj a x := (SimpleGraph.mem_neighborFinset _ _ _).mp (ha_eq4 ▸ by simp)
    have aay : G.Adj a y := (SimpleGraph.mem_neighborFinset _ _ _).mp (ha_eq4 ▸ by simp)
    let R' := R \ {a}
    have hR'_card : R'.card = 4 := by
      dsimp only [R']
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr haR),
        Finset.card_singleton, hR_card]
    have hx_le1 : (G.neighborFinset x ∩ R').card ≤ 1 := by
      have hdisj : Disjoint ({v₂, v₃, a} : Finset V) (G.neighborFinset x ∩ R') :=
        Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
          have hzR' := (Finset.mem_inter.mp hz2).2
          have hzR := (Finset.mem_sdiff.mp hzR').1
          have hza : z ≠ a := by simpa using (Finset.mem_sdiff.mp hzR').2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
          rcases hz1 with rfl | rfl | rfl
          exacts [(r_not_s8 hR_eq hzR).2.2.1 rfl, (r_not_s8 hR_eq hzR).2.2.2.1 rfl, hza rfl]
      have hsub : {v₂, v₃, a} ∪ (G.neighborFinset x ∩ R') ⊆ G.neighborFinset x :=
        Finset.union_subset (fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [SimpleGraph.mem_neighborFinset]
          rcases hz with rfl | rfl | rfl
          exacts [a2x.symm, a3x.symm, aax.symm]) Finset.inter_subset_left
      have hc3 : ({v₂, v₃, a} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h23, (r_not_s8 hR_eq haR).2.2.1.symm]),
          Finset.card_pair (r_not_s8 hR_eq haR).2.2.2.1.symm]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hc3,
        SimpleGraph.card_neighborFinset_eq_degree, hreg x] at hle
      omega
    have hy_le1 : (G.neighborFinset y ∩ R').card ≤ 1 := by
      have hdisj : Disjoint ({v₂, v₃, a} : Finset V) (G.neighborFinset y ∩ R') :=
        Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
          have hzR' := (Finset.mem_inter.mp hz2).2
          have hzR := (Finset.mem_sdiff.mp hzR').1
          have hza : z ≠ a := by simpa using (Finset.mem_sdiff.mp hzR').2
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
          rcases hz1 with rfl | rfl | rfl
          exacts [(r_not_s8 hR_eq hzR).2.2.1 rfl, (r_not_s8 hR_eq hzR).2.2.2.1 rfl, hza rfl]
      have hsub : {v₂, v₃, a} ∪ (G.neighborFinset y ∩ R') ⊆ G.neighborFinset y :=
        Finset.union_subset (fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rw [SimpleGraph.mem_neighborFinset]
          rcases hz with rfl | rfl | rfl
          exacts [a2y.symm, a3y.symm, aay.symm]) Finset.inter_subset_left
      have hc3 : ({v₂, v₃, a} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [h23, (r_not_s8 hR_eq haR).2.2.1.symm]),
          Finset.card_pair (r_not_s8 hR_eq haR).2.2.2.1.symm]
      have hle := Finset.card_le_card hsub
      rw [Finset.card_union_of_disjoint hdisj, hc3,
        SimpleGraph.card_neighborFinset_eq_degree, hreg y] at hle
      omega
    have hr_ge1 : ∀ r ∈ R', 1 ≤ (G.neighborFinset r ∩ {x, y}).card := fun r hr ↦ by
      have hrR := (Finset.mem_sdiff.mp hr).1
      have hra : r ≠ a := by simpa using (Finset.mem_sdiff.mp hr).2
      have hr_ab : r ∈ A \ B ∨ r ∈ B \ A := by
        have hru : r ∈ A ∪ B := hAB_eq_R ▸ hrR
        rcases Finset.mem_union.mp hru with hrA | hrB
        · exact Or.inl (Finset.mem_sdiff.mpr ⟨hrA, fun hrB ↦
            hra (Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_inter.mpr ⟨hrA, hrB⟩))⟩)
        · exact Or.inr (Finset.mem_sdiff.mpr ⟨hrB, fun hrA ↦
            hra (Finset.mem_singleton.mp (ha_eq ▸ Finset.mem_inter.mpr ⟨hrA, hrB⟩))⟩)
      rcases hr_ab with hrAB | hrBA
      · have hrA := (Finset.mem_sdiff.mp hrAB).1
        have hrnB := (Finset.mem_sdiff.mp hrAB).2
        have hB_diff : (B \ A).card = 2 := by
          rw [card_sdiff_eq_of_inter, Finset.inter_comm, hB_card, hinter_eq1]
        have hsub : G.neighborFinset r ⊆ insert p₅ (B \ A) ∪ (G.neighborFinset r ∩ {x, y}) := by
          intro z hz
          have hz' := hSub_R r hrR hz
          have hzr := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
          rcases Finset.mem_union.mp hz' with hz4 | hzR
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
            rcases hz4 with rfl | rfl | rfl | rfl
            · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
            · exact absurd ((hp6_B r hrR).mp hzr.symm) hrnB
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, by simp⟩)
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, by simp⟩)
          · have hz_u : z ∈ A ∪ B := hAB_eq_R ▸ hzR
            rcases Finset.mem_union.mp hz_u with hzA | hzB
            · exact absurd hzr (hA_ind r hrA z hzA)
            · have hznA : z ∉ A := fun hzA ↦ absurd hzr (hA_ind r hrA z hzA)
              exact Finset.mem_union_left _
                (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hzB, hznA⟩))
        have hp5_n : p₅ ∉ B \ A := fun hm ↦
          (r_not_s8 hR_eq (hB_sub (Finset.mem_sdiff.mp hm).1)).2.2.2.2.1 rfl
        have hc3 : (insert p₅ (B \ A)).card = 3 := by
          rw [Finset.card_insert_of_notMem hp5_n, hB_diff]
        have hle := Finset.card_le_card hsub |>.trans (Finset.card_union_le _ _)
        rw [hc3, SimpleGraph.card_neighborFinset_eq_degree, hreg r] at hle; omega
      · have hrB := (Finset.mem_sdiff.mp hrBA).1
        have hrnA := (Finset.mem_sdiff.mp hrBA).2
        have hA_diff : (A \ B).card = 2 := by
          rw [card_sdiff_eq_of_inter, hA_card, hinter_eq1]
        have hsub : G.neighborFinset r ⊆ insert p₆ (A \ B) ∪ (G.neighborFinset r ∩ {x, y}) := by
          intro z hz
          have hz' := hSub_R r hrR hz
          have hzr := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
          rcases Finset.mem_union.mp hz' with hz4 | hzR
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
            rcases hz4 with rfl | rfl | rfl | rfl
            · exact absurd ((hp5_A r hrR).mp hzr.symm) hrnA
            · exact Finset.mem_union_left _ (Finset.mem_insert_self _ _)
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, by simp⟩)
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, by simp⟩)
          · have hz_u : z ∈ A ∪ B := hAB_eq_R ▸ hzR
            rcases Finset.mem_union.mp hz_u with hzA | hzB
            · have hznB : z ∉ B := fun hzB ↦ absurd hzr (hB_ind r hrB z hzB)
              exact Finset.mem_union_left _
                (Finset.mem_insert_of_mem (Finset.mem_sdiff.mpr ⟨hzA, hznB⟩))
            · exact absurd hzr (hB_ind r hrB z hzB)
        have hp6_n : p₆ ∉ A \ B := fun hm ↦
          (r_not_s8 hR_eq (hA_sub (Finset.mem_sdiff.mp hm).1)).2.2.2.2.2.1 rfl
        have hc3 : (insert p₆ (A \ B)).card = 3 := by
          rw [Finset.card_insert_of_notMem hp6_n, hA_diff]
        have hle := Finset.card_le_card hsub |>.trans (Finset.card_union_le _ _)
        rw [hc3, SimpleGraph.card_neighborFinset_eq_degree, hreg r] at hle; omega
    have hsum_lo : 4 ≤ ∑ r ∈ R', (G.neighborFinset r ∩ {x, y}).card := by
      calc (4 : ℕ) = ∑ _ ∈ R', 1 := by simp [hR'_card]
        _ ≤ ∑ r ∈ R', (G.neighborFinset r ∩ {x, y}).card := Finset.sum_le_sum hr_ge1
    rw [card_pair_adj_sum hxy] at hsum_lo
    omega
  · have hA_diff : (A \ B).card = 1 := by rw [card_sdiff_eq_of_inter, hA_card, h_eq2]
    have hB_diff : (B \ A).card = 1 := by
      rw [card_sdiff_eq_of_inter, Finset.inter_comm, hB_card, h_eq2]
    have hAB_u : (A ∪ B).card = 4 := by omega
    have hR_diff : (R \ (A ∪ B)).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.union_subset hA_sub hB_sub), hR_card, hAB_u]
    obtain ⟨a, ha_eq⟩ := Finset.card_eq_one.mp hA_diff
    obtain ⟨b, hb_eq⟩ := Finset.card_eq_one.mp hB_diff
    obtain ⟨d, hd_eq⟩ := Finset.card_eq_one.mp hR_diff
    have ha_m := Finset.mem_sdiff.mp (ha_eq ▸ Finset.mem_singleton_self a)
    have hb_m := Finset.mem_sdiff.mp (hb_eq ▸ Finset.mem_singleton_self b)
    have hd_m := Finset.mem_sdiff.mp (hd_eq ▸ Finset.mem_singleton_self d)
    have haA : a ∈ A := ha_m.1; have hanB : a ∉ B := ha_m.2; have haR : a ∈ R := hA_sub haA
    have hbB : b ∈ B := hb_m.1; have hbnA : b ∉ A := hb_m.2; have hbR : b ∈ R := hB_sub hbB
    have hdR : d ∈ R := hd_m.1
    have hdnA : d ∉ A := fun hm ↦ hd_m.2 (Finset.mem_union_left _ hm)
    have hdnB : d ∉ B := fun hm ↦ hd_m.2 (Finset.mem_union_right _ hm)
    have ha12 : ∃ a₁ ∈ A ∩ B, ∃ a₂ ∈ A ∩ B, a₁ ≠ a₂ := by
      obtain ⟨a₁, a₂, hne, h12⟩ := Finset.card_eq_two.mp h_eq2
      exact ⟨a₁, h12 ▸ by simp, a₂, h12 ▸ by simp, hne⟩
    obtain ⟨a₁, ha1AB, a₂, ha2AB, ha12_ne⟩ := ha12
    have ha1A : a₁ ∈ A := (Finset.mem_inter.mp ha1AB).1
    have ha1B : a₁ ∈ B := (Finset.mem_inter.mp ha1AB).2
    have ha2A : a₂ ∈ A := (Finset.mem_inter.mp ha2AB).1
    have ha2B : a₂ ∈ B := (Finset.mem_inter.mp ha2AB).2
    have ha1R : a₁ ∈ R := hA_sub ha1A; have ha2R : a₂ ∈ R := hA_sub ha2A
    have hab : a ≠ b := fun h ↦ hanB (h ▸ hbB)
    have had : a ≠ d := fun h ↦ hdnA (h ▸ haA)
    have hbd : b ≠ d := fun h ↦ hdnB (h ▸ hbB)
    have ha1a : a₁ ≠ a := fun h ↦ hanB (h ▸ ha1B)
    have ha1b : a₁ ≠ b := fun h ↦ hbnA (h ▸ ha1A)
    have ha1d : a₁ ≠ d := fun h ↦ hdnA (h ▸ ha1A)
    have ha2a : a₂ ≠ a := fun h ↦ hanB (h ▸ ha2B)
    have ha2b : a₂ ≠ b := fun h ↦ hbnA (h ▸ ha2A)
    have ha2d : a₂ ≠ d := fun h ↦ hdnA (h ▸ ha2A)
    have hR_eq5 : R = {a₁, a₂, a, b, d} := by
      have hsub : ({a₁, a₂, a, b, d} : Finset V) ⊆ R := fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl
        exacts [ha1R, ha2R, haR, hbR, hdR]
      have hc5 : ({a₁, a₂, a, b, d} : Finset V).card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [ha12_ne, ha1a, ha1b, ha1d]),
          Finset.card_insert_of_notMem (by simp [ha2a, ha2b, ha2d]),
          Finset.card_insert_of_notMem (by simp [hab, had]), Finset.card_pair hbd]
      exact (Finset.eq_of_subset_of_card_le hsub (by rw [hR_card, hc5])).symm
    have hi_ge1 : ∀ u ∈ A ∩ B, 1 ≤ (G.neighborFinset u ∩ {x, y}).card := fun u hu ↦ by
      have huA := (Finset.mem_inter.mp hu).1; have huB := (Finset.mem_inter.mp hu).2
      have huR := hA_sub huA
      have hsub : G.neighborFinset u ⊆ {p₅, p₆, d} ∪ (G.neighborFinset u ∩ {x, y}) := fun z hz ↦ by
        have hz' := hSub_R u huR hz; have hzu := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
        rcases Finset.mem_union.mp hz' with hz4 | hzR
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
          rcases hz4 with rfl | rfl | rfl | rfl
          · exact Finset.mem_union_left _ (by simp)
          · exact Finset.mem_union_left _ (by simp)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, by simp⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, by simp⟩)
        · have hz5 : z ∈ ({a₁, a₂, a, b, d} : Finset V) := hR_eq5 ▸ hzR
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz5
          rcases hz5 with rfl | rfl | rfl | rfl | rfl
          · exact absurd hzu (hA_ind u huA z ha1A)
          · exact absurd hzu (hA_ind u huA z ha2A)
          · exact absurd hzu (hA_ind u huA z haA)
          · exact absurd hzu (hB_ind u huB z hbB)
          · exact Finset.mem_union_left _ (by simp)
      have hc3 : ({p₅, p₆, d} : Finset V).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
      have hle := Finset.card_le_card hsub |>.trans (Finset.card_union_le _ _)
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u] at hle; omega
    have ha_sub_p5bd : G.neighborFinset a ⊆ {p₅, b, d} ∪ (G.neighborFinset a ∩ {x, y}) :=
      fun z hz ↦ by
        have hz' := hSub_R a haR hz; have hza := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
        rcases Finset.mem_union.mp hz' with hz4 | hzR
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
          rcases hz4 with rfl | rfl | rfl | rfl
          · exact Finset.mem_union_left _ (by simp)
          · exact absurd ((hp6_B a haR).mp hza.symm) hanB
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, by simp⟩)
          · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, by simp⟩)
        · have hz5 : z ∈ ({a₁, a₂, a, b, d} : Finset V) := hR_eq5 ▸ hzR
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz5
          rcases hz5 with rfl | rfl | rfl | rfl | rfl
          · exact absurd hza (hA_ind a haA z ha1A)
          · exact absurd hza (hA_ind a haA z ha2A)
          · exact absurd hza (G.loopless.irrefl _)
          · exact Finset.mem_union_left _ (by simp)
          · exact Finset.mem_union_left _ (by simp)
    have ha_ge1 : 1 ≤ (G.neighborFinset a ∩ {x, y}).card := by
      have hc3 : ({p₅, b, d} : Finset V).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
      have hle := Finset.card_le_card ha_sub_p5bd |>.trans (Finset.card_union_le _ _)
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg a] at hle; omega
    have hb_ge1 : 1 ≤ (G.neighborFinset b ∩ {x, y}).card := by
      have hb_sub : G.neighborFinset b ⊆ {p₆, a, d} ∪ (G.neighborFinset b ∩ {x, y}) :=
        fun z hz ↦ by
          have hz' := hSub_R b hbR hz; have hzb := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
          rcases Finset.mem_union.mp hz' with hz4 | hzR
          · simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
            rcases hz4 with rfl | rfl | rfl | rfl
            · exact absurd ((hp5_A b hbR).mp hzb.symm) hbnA
            · exact Finset.mem_union_left _ (by simp)
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, by simp⟩)
            · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, by simp⟩)
          · have hz5 : z ∈ ({a₁, a₂, a, b, d} : Finset V) := hR_eq5 ▸ hzR
            simp only [Finset.mem_insert, Finset.mem_singleton] at hz5
            rcases hz5 with rfl | rfl | rfl | rfl | rfl
            · exact absurd hzb (hB_ind b hbB z ha1B)
            · exact absurd hzb (hB_ind b hbB z ha2B)
            · exact Finset.mem_union_left _ (by simp)
            · exact absurd hzb (G.loopless.irrefl _)
            · exact Finset.mem_union_left _ (by simp)
      have hc3 : ({p₆, a, d} : Finset V).card ≤ 3 :=
        (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
      have hle := Finset.card_le_card hb_sub |>.trans (Finset.card_union_le _ _)
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg b] at hle; omega
    have hsum4 : 4 ≤ (G.neighborFinset a₁ ∩ {x, y}).card + (G.neighborFinset a₂ ∩ {x, y}).card +
        (G.neighborFinset a ∩ {x, y}).card + (G.neighborFinset b ∩ {x, y}).card := by
      have h1 := hi_ge1 a₁ ha1AB; have h2 := hi_ge1 a₂ ha2AB; omega
    have hsumR : ∑ r ∈ R, (G.neighborFinset r ∩ {x, y}).card =
        (G.neighborFinset a₁ ∩ {x, y}).card + (G.neighborFinset a₂ ∩ {x, y}).card +
        (G.neighborFinset a ∩ {x, y}).card + (G.neighborFinset b ∩ {x, y}).card +
        (G.neighborFinset d ∩ {x, y}).card := by
      rw [hR_eq5, Finset.sum_insert (by simp [ha12_ne, ha1a, ha1b, ha1d]),
        Finset.sum_insert (by simp [ha2a, ha2b, ha2d]),
        Finset.sum_insert (by simp [hab, had]), Finset.sum_pair hbd]; omega
    have hsum_le : ∑ r ∈ R, (G.neighborFinset r ∩ {x, y}).card ≤ 4 := by
      rw [card_pair_adj_sum hxy]; omega
    have h1_a1 := hi_ge1 a₁ ha1AB
    have h1_a2 := hi_ge1 a₂ ha2AB
    have ha_xy1 : (G.neighborFinset a ∩ {x, y}).card = 1 := by omega
    have hd_xy0 : (G.neighborFinset d ∩ {x, y}).card = 0 := by omega
    have ha_eq3 : G.neighborFinset a ∩ {p₅, b, d} = {p₅, b, d} := by
      have hsub1 : G.neighborFinset a \ (G.neighborFinset a ∩ {x, y}) ⊆ {p₅, b, d} :=
        fun z hz ↦ by
          have hz' := Finset.mem_sdiff.mp hz
          exact (Finset.mem_union.mp (ha_sub_p5bd hz'.1)).resolve_right
            fun h ↦ hz'.2 (Finset.mem_inter.mpr ⟨hz'.1, (Finset.mem_inter.mp h).2⟩)
      have hc_diff : (G.neighborFinset a \ (G.neighborFinset a ∩ {x, y})).card = 3 := by
        rw [Finset.card_sdiff_of_subset Finset.inter_subset_left,
          SimpleGraph.card_neighborFinset_eq_degree, hreg a, ha_xy1]
      have hp5a_ne_b : p₅ ≠ b := (r_not_s8 hR_eq hbR).2.2.2.2.1.symm
      have hp5a_ne_d : p₅ ≠ d := (r_not_s8 hR_eq hdR).2.2.2.2.1.symm
      have hc3 : ({p₅, b, d} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hp5a_ne_b, hp5a_ne_d]), Finset.card_pair hbd]
      have h_eq3 : G.neighborFinset a \ (G.neighborFinset a ∩ {x, y}) = {p₅, b, d} :=
        Finset.eq_of_subset_of_card_le hsub1 (by rw [hc_diff, hc3])
      ext z; simp only [Finset.mem_inter]; refine ⟨And.right, fun hz ↦ ⟨?_, hz⟩⟩
      rw [← h_eq3] at hz; exact (Finset.mem_sdiff.mp hz).1
    have hd_eq4 : G.neighborFinset d = {a₁, a₂, a, b} := by
      have hd_sub4 : G.neighborFinset d ⊆ {a₁, a₂, a, b} := fun z hz ↦ by
        have hz' := hSub_R d hdR hz; have hzd := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
        rcases Finset.mem_union.mp hz' with hz4 | hzR
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
          rcases hz4 with rfl | rfl | rfl | rfl
          · exact absurd ((hp5_A d hdR).mp hzd.symm) hdnA
          · exact absurd ((hp6_B d hdR).mp hzd.symm) hdnB
          · exact absurd hz (by
              have hem := Finset.card_eq_zero.mp hd_xy0
              intro hz'; exact Finset.notMem_empty z
                (hem ▸ Finset.mem_inter.mpr ⟨hz', by simp⟩))
          · exact absurd hz (by
              have hem := Finset.card_eq_zero.mp hd_xy0
              intro hz'; exact Finset.notMem_empty z
                (hem ▸ Finset.mem_inter.mpr ⟨hz', by simp⟩))
        · have hz5 : z ∈ ({a₁, a₂, a, b, d} : Finset V) := hR_eq5 ▸ hzR
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz5
          rcases hz5 with rfl | rfl | rfl | rfl | rfl
          exacts [by simp, by simp, by simp, by simp, absurd hzd (G.loopless.irrefl _)]
      have hc4 : ({a₁, a₂, a, b} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [ha12_ne, ha1a, ha1b]),
          Finset.card_insert_of_notMem (by simp [ha2a, ha2b]), Finset.card_pair hab]
      exact Finset.eq_of_subset_of_card_le hd_sub4
        (by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg d, hc4])
    have aad : G.Adj a d := ((SimpleGraph.mem_neighborFinset _ _ _).mp (by
      have hm : a ∈ G.neighborFinset d := hd_eq4 ▸ by simp
      exact hm)).symm
    have aab : G.Adj a b := (SimpleGraph.mem_neighborFinset _ _ _).mp (by
      have hm : b ∈ G.neighborFinset a ∩ {p₅, b, d} := by rw [ha_eq3]; simp
      exact (Finset.mem_inter.mp hm).1)
    have aap5 : G.Adj a p₅ := ((hp5_A a haR).mpr haA).symm
    have adb : G.Adj d b := (SimpleGraph.mem_neighborFinset _ _ _).mp (hd_eq4 ▸ by simp)
    have ada1 : G.Adj d a₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp (hd_eq4 ▸ by simp)
    have ap5a1 : G.Adj p₅ a₁ := (hp5_A a₁ ha1R).mpr ha1A
    have hp5a : a ≠ p₅ := (r_not_s8 hR_eq haR).2.2.2.2.1
    have hp5b : b ≠ p₅ := (r_not_s8 hR_eq hbR).2.2.2.2.1
    have hp5d : d ≠ p₅ := (r_not_s8 hR_eq hdR).2.2.2.2.1
    have hp5a1 : p₅ ≠ a₁ := (r_not_s8 hR_eq ha1R).2.2.2.2.1.symm
    exact False.elim (diamond_no_house ho3 had hab hp5a ha1a.symm hbd.symm hp5d ha1d.symm
      hp5b ha1b.symm hp5a1 aad aab aap5 adb ada1 ap5a1
      (hA_ind a haA a₁ ha1A) (fun h ↦ hdnA ((hp5_A d hdR).mp h.symm))
      (fun h ↦ hbnA ((hp5_A b hbR).mp h.symm)) (hB_ind b hbB a₁ ha1B))
  · exact Finset.eq_of_subset_of_card_le
      (fun z hzA ↦ by
        have h1 : A ∩ B = A := Finset.eq_of_subset_of_card_le Finset.inter_subset_left
          (by rw [hA_card]; exact h_gt)
        exact (Finset.mem_inter.mp (h1.symm ▸ hzA)).2)
      (by rw [hA_card, hB_card])

private lemma no_house_A_d1_d2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (ho3 : IsO3Free G)
    {v₀ v₁ v₂ v₃ p₅ p₆ x y d a b q : V} {R A : Finset V}
    (hR_eq : R = Finset.univ \ {v₀, v₁, v₂, v₃, p₅, p₆, x, y})
    (hA_def : A = G.neighborFinset p₅ ∩ R)
    (hA_ind : ∀ u ∈ A, ∀ w ∈ A, ¬ G.Adj u w)
    (hdR : d ∈ R) (haR : a ∈ R) (hbA : b ∈ A) (hqA : q ∈ A)
    (hdA : d ∉ A) (haA : a ∉ A) (hda : d ≠ a) (hbq : b ≠ q)
    (hd_a : G.Adj d a) (hdb : G.Adj d b) (hab : G.Adj a b)
    (hdq : G.Adj d q) (hnaq : ¬ G.Adj a q) : False := by
  have hA_sub : A ⊆ R := hA_def ▸ Finset.inter_subset_right
  have hp5_A : ∀ r ∈ R, G.Adj p₅ r ↔ r ∈ A := fun r hr ↦ by
    rw [hA_def, Finset.mem_inter, SimpleGraph.mem_neighborFinset]; simp [hr]
  have h5b : G.Adj p₅ b := (hp5_A b (hA_sub hbA)).mpr hbA
  have h5q : G.Adj p₅ q := (hp5_A q (hA_sub hqA)).mpr hqA
  have hn5d : ¬ G.Adj p₅ d := fun h ↦ hdA ((hp5_A d hdR).mp h)
  have hn5a : ¬ G.Adj p₅ a := fun h ↦ haA ((hp5_A a haR).mp h)
  have hdb_ne : d ≠ b := fun h ↦ hdA (h ▸ hbA)
  have hdq_ne : d ≠ q := fun h ↦ hdA (h ▸ hqA)
  have hab_ne : a ≠ b := fun h ↦ haA (h ▸ hbA)
  have haq_ne : a ≠ q := fun h ↦ haA (h ▸ hqA)
  have hd5 : d ≠ p₅ := (r_not_s8 hR_eq hdR).2.2.2.2.1
  have hb5 : b ≠ p₅ := (r_not_s8 hR_eq (hA_sub hbA)).2.2.2.2.1
  have ha5 : a ≠ p₅ := (r_not_s8 hR_eq haR).2.2.2.2.1
  have hq5 : q ≠ p₅ := (r_not_s8 hR_eq (hA_sub hqA)).2.2.2.2.1
  exact diamond_no_house ho3 hdb_ne hda hdq_ne hd5 hab_ne.symm hbq hb5
    haq_ne ha5 hq5 hdb hd_a hdq hab.symm h5b.symm h5q.symm
    (fun h ↦ hn5d h.symm) (hA_ind b hbA q hqA) hnaq (fun h ↦ hn5a h.symm)

private lemma step3_not_adj_d1_d2 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) (ho3 : IsO3Free G)
    {v₀ v₁ v₂ v₃ p₅ p₆ x y : V} {R A : Finset V} {d₁ d₂ : V}
    (hnodup : [v₀, v₁, v₂, v₃, p₅, p₆, x, y].Nodup)
    (hR_eq : R = Finset.univ \ {v₀, v₁, v₂, v₃, p₅, p₆, x, y})
    (hA_def : A = G.neighborFinset p₅ ∩ R) (hA_card : A.card = 3)
    (hA_ind : ∀ u ∈ A, ∀ w ∈ A, ¬ G.Adj u w) (hB_eq : G.neighborFinset p₆ ∩ R = A)
    (a02 : G.Adj v₀ v₂)
    (a2x : G.Adj v₂ x) (a2y : G.Adj v₂ y) (a3x : G.Adj v₃ x) (a3y : G.Adj v₃ y)
    (hn5x : ¬ G.Adj p₅ x) (hn6x : ¬ G.Adj p₆ x)
    (hN0 : ∀ z, G.Adj v₀ z ↔ z = v₁ ∨ z = v₂ ∨ z = v₃ ∨ z = p₅)
    (hN1 : ∀ z, G.Adj v₁ z ↔ z = v₀ ∨ z = v₂ ∨ z = v₃ ∨ z = p₆)
    (hN2 : ∀ z, G.Adj v₂ z ↔ z = v₀ ∨ z = v₁ ∨ z = x ∨ z = y)
    (hd1R : d₁ ∈ R) (hd2R : d₂ ∈ R) (hd1nA : d₁ ∉ A) (hd2nA : d₂ ∉ A) (hd12 : d₁ ≠ d₂)
    (hR_sub : R ⊆ insert d₁ (insert d₂ A))
    (hSub_R : ∀ r ∈ R, G.neighborFinset r ⊆ {p₅, p₆, x, y} ∪ R) :
    ¬ G.Adj d₁ d₂ := by
  intro hd12_adj
  obtain ⟨⟨h01, h02, h03, h05, h06, h0x, h0y⟩, ⟨h12, h13, h15, h16, h1x, h1y⟩,
    ⟨h23, h25, h26, h2x, h2y⟩, ⟨h35, h36, h3x, h3y⟩, ⟨h56, h5x, h5y⟩, ⟨h6x, h6y⟩, hxy⟩ :=
    nodup8_unpack hnodup
  have hA_sub : A ⊆ R := hA_def ▸ Finset.inter_subset_right
  have hp5_A : ∀ r ∈ R, G.Adj p₅ r ↔ r ∈ A := fun r hr ↦ by
    rw [hA_def, Finset.mem_inter, SimpleGraph.mem_neighborFinset]; simp [hr]
  have hp6_A : ∀ r ∈ R, G.Adj p₆ r ↔ r ∈ A := fun r hr ↦ by
    rw [← hB_eq, Finset.mem_inter, SimpleGraph.mem_neighborFinset]; simp [hr]
  have hR_n0 : ∀ r ∈ R, ¬ G.Adj v₀ r := fun r hr h ↦ by
    have hrn := r_not_s8 hR_eq hr
    rcases (hN0 r).mp h with rfl | rfl | rfl | rfl
    exacts [hrn.2.1 rfl, hrn.2.2.1 rfl, hrn.2.2.2.1 rfl, hrn.2.2.2.2.1 rfl]
  have hR_n2 : ∀ r ∈ R, ¬ G.Adj v₂ r := fun r hr h ↦ by
    have hrn := r_not_s8 hR_eq hr
    rcases (hN2 r).mp h with rfl | rfl | rfl | rfl
    exacts [hrn.1 rfl, hrn.2.1 rfl, hrn.2.2.2.2.2.2.1 rfl, hrn.2.2.2.2.2.2.2 rfl]
  have hn0x : ¬ G.Adj v₀ x := fun h ↦ by
    rcases (hN0 x).mp h with rfl | rfl | rfl | rfl
    exacts [h1x rfl, h2x rfl, h3x rfl, h5x rfl]
  have hn0y : ¬ G.Adj v₀ y := fun h ↦ by
    rcases (hN0 y).mp h with rfl | rfl | rfl | rfl
    exacts [h1y rfl, h2y rfl, h3y rfl, h5y rfl]
  have hn1x : ¬ G.Adj v₁ x := fun h ↦ by
    rcases (hN1 x).mp h with rfl | rfl | rfl | rfl
    exacts [h0x rfl, h2x rfl, h3x rfl, h6x rfl]
  have hd1n := r_not_s8 hR_eq hd1R
  have hd2n := r_not_s8 hR_eq hd2R
  have h_le2_xy := xy_inter_R_le_two hreg hR_eq h23 a2x a2y a3x a3y
  have hR_eq5 := R_eq_pair_union_A hA_sub hd1R hd2R hR_sub
  have hd_disj : Disjoint ({d₁, d₂} : Finset V) A :=
    Finset.disjoint_left.mpr fun z hz1 hzA ↦ by
      rcases Finset.mem_insert.mp hz1 with rfl | hz1'
      · exact hd1nA hzA
      · rw [Finset.mem_singleton.mp hz1'] at hzA; exact hd2nA hzA
  have hsum_R_xy : ∑ r ∈ R, (G.neighborFinset r ∩ {x, y}).card =
      (G.neighborFinset d₁ ∩ {x, y}).card + (G.neighborFinset d₂ ∩ {x, y}).card +
      ∑ z ∈ A, (G.neighborFinset z ∩ {x, y}).card := by
    rw [hR_eq5, Finset.sum_union hd_disj, Finset.sum_pair hd12]
  have hsum_R_le4 : ∑ r ∈ R, (G.neighborFinset r ∩ {x, y}).card ≤ 4 := by
    rw [card_pair_adj_sum hxy]
    have hx := h_le2_xy x (by simp); have hy := h_le2_xy y (by simp); omega
  have hd_deg : ∀ d ∈ ({d₁, d₂} : Finset V),
      (G.neighborFinset d ∩ A).card + (G.neighborFinset d ∩ {x, y}).card = 3 := fun d hd ↦ by
    have hdisj : Disjoint (G.neighborFinset d ∩ A) (G.neighborFinset d ∩ {x, y}) :=
      Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
        have hzR := hA_sub (Finset.mem_inter.mp hz1).2
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hz2).2 with rfl | hz2'
        · exact (r_not_s8 hR_eq hzR).2.2.2.2.2.2.1 rfl
        · rw [Finset.mem_singleton.mp hz2'] at hzR
          exact (r_not_s8 hR_eq hzR).2.2.2.2.2.2.2 rfl
    let d' := if d = d₁ then d₂ else d₁
    have hd_cases : (d = d₁ ∧ d' = d₂) ∨ (d = d₂ ∧ d' = d₁) := by
      rcases Finset.mem_insert.mp hd with hd1 | hd2
      · exact Or.inl ⟨hd1, by simp [d', hd1]⟩
      · have hd2' := Finset.mem_singleton.mp hd2
        exact Or.inr ⟨hd2', by simp [d', hd2', hd12.symm]⟩
    have hdd'_a : G.Adj d d' := by
      rcases hd_cases with ⟨hd1, hd'⟩ | ⟨hd2, hd'⟩ <;> rw [hd']
      · rw [hd1]; exact hd12_adj
      · rw [hd2]; exact hd12_adj.symm
    have hd'_nA : d' ∉ A := by
      rcases hd_cases with ⟨_, hd'⟩ | ⟨_, hd'⟩ <;> rw [hd']
      · exact hd2nA
      · exact hd1nA
    have hd'_nxy : d' ∉ ({x, y} : Finset V) := by
      rcases hd_cases with ⟨_, hd'⟩ | ⟨_, hd'⟩ <;> rw [hd']
      · simp [hd2n.2.2.2.2.2.2.1, hd2n.2.2.2.2.2.2.2]
      · simp [hd1n.2.2.2.2.2.2.1, hd1n.2.2.2.2.2.2.2]
    have hdR : d ∈ R := by
      rcases hd_cases with ⟨hd1, _⟩ | ⟨hd2, _⟩ <;> [rw [hd1]; rw [hd2]] <;> assumption
    have hdnA : d ∉ A := by
      rcases hd_cases with ⟨hd1, _⟩ | ⟨hd2, _⟩ <;> [rw [hd1]; rw [hd2]] <;> assumption
    have heq : G.neighborFinset d =
        insert d' ((G.neighborFinset d ∩ A) ∪ (G.neighborFinset d ∩ {x, y})) := by
      ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · have hz' := hSub_R d hdR hz; have hdz := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
        rcases Finset.mem_union.mp hz' with hz4 | hzR
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
          rcases hz4 with rfl | rfl | rfl | rfl
          · exact absurd ((hp5_A d hdR).mp hdz.symm) hdnA
          · exact absurd ((hp6_A d hdR).mp hdz.symm) hdnA
          · exact Finset.mem_insert_of_mem
              (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, by simp⟩))
          · exact Finset.mem_insert_of_mem
              (Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, by simp⟩))
        · by_cases hzd' : z = d'
          · exact hzd' ▸ Finset.mem_insert_self _ _
          · have hzA : z ∈ A := by
              rcases Finset.mem_insert.mp (hR_sub hzR) with hzd1 | hzR'
              · rw [hzd1] at hdz hzd'
                rcases hd_cases with ⟨hd1, _⟩ | ⟨_, hd'⟩
                · exact absurd (hd1 ▸ hdz) (G.loopless.irrefl _)
                · exact absurd hd'.symm hzd'
              · rcases Finset.mem_insert.mp hzR' with hzd2 | hzA
                · rw [hzd2] at hdz hzd'
                  rcases hd_cases with ⟨_, hd'⟩ | ⟨hd2, _⟩
                  · exact absurd hd'.symm hzd'
                  · exact absurd (hd2 ▸ hdz) (G.loopless.irrefl _)
                · exact hzA
            exact Finset.mem_insert_of_mem
              (Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, hzA⟩))
      · rcases Finset.mem_insert.mp hz with rfl | hz'
        · exact (SimpleGraph.mem_neighborFinset _ _ _).mpr hdd'_a
        · rcases Finset.mem_union.mp hz' with hz1 | hz2
          exacts [(Finset.mem_inter.mp hz1).1, (Finset.mem_inter.mp hz2).1]
    have hnin : d' ∉ (G.neighborFinset d ∩ A) ∪ (G.neighborFinset d ∩ {x, y}) := by
      simp only [Finset.mem_union, Finset.mem_inter, not_or, not_and]
      exact ⟨fun _ ↦ hd'_nA, fun _ ↦ hd'_nxy⟩
    have hc := congrArg Finset.card heq
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg d,
      Finset.card_insert_of_notMem hnin, Finset.card_union_of_disjoint hdisj] at hc
    omega
  have hA_deg := A_deg_sum_d12_xy hreg h56 h5x h5y h6x h6y hR_eq hA_def
    hA_ind hB_eq hd1R hd2R hR_sub hSub_R
  have hd1_eq := hd_deg d₁ (by simp)
  have hd2_eq := hd_deg d₂ (by simp)
  have hsumA_deg : ∑ z ∈ A, (G.neighborFinset z ∩ {d₁, d₂}).card +
      ∑ z ∈ A, (G.neighborFinset z ∩ {x, y}).card = 6 := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hA_deg, Finset.sum_const,
      smul_eq_mul, hA_card]
  have hcomm_A : ∑ z ∈ A, (G.neighborFinset z ∩ {d₁, d₂}).card =
      (G.neighborFinset d₁ ∩ A).card + (G.neighborFinset d₂ ∩ A).card := by
    rw [sum_inter_card_comm_d, Finset.sum_pair hd12]
  have hD_sum_ge4 : 4 ≤ (G.neighborFinset d₁ ∩ A).card + (G.neighborFinset d₂ ∩ A).card := by
    omega
  have h_no_diff : ∀ z ∈ A, G.Adj d₁ z → G.Adj d₂ z →
      ∀ q ∈ A, q ≠ z → (G.Adj d₁ q ↔ G.Adj d₂ q) := fun z hz h1z h2z q hq hqz ↦ by
    refine ⟨fun h1q ↦ ?_, fun h2q ↦ ?_⟩
    · by_contra hn2q
      exact no_house_A_d1_d2 ho3 hR_eq hA_def hA_ind hd1R hd2R hz hq hd1nA hd2nA hd12
        hqz.symm hd12_adj h1z h2z h1q hn2q
    · by_contra hn1q
      exact no_house_A_d1_d2 ho3 hR_eq hA_def hA_ind hd2R hd1R hz hq hd2nA hd1nA hd12.symm
        hqz.symm hd12_adj.symm h2z h1z h2q hn1q
  have hinter_pos : 0 < ((G.neighborFinset d₁ ∩ A) ∩ (G.neighborFinset d₂ ∩ A)).card := by
    have hu := Finset.card_union_add_card_inter (G.neighborFinset d₁ ∩ A) (G.neighborFinset d₂ ∩ A)
    have hle : ((G.neighborFinset d₁ ∩ A) ∪ (G.neighborFinset d₂ ∩ A)).card ≤ 3 :=
      (Finset.card_le_card (Finset.union_subset Finset.inter_subset_right
        Finset.inter_subset_right)).trans hA_card.le
    omega
  obtain ⟨z, hz⟩ := Finset.card_pos.mp hinter_pos
  have hzA := (Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).2
  have h1z := (SimpleGraph.mem_neighborFinset _ _ _).mp
    (Finset.mem_inter.mp (Finset.mem_inter.mp hz).1).1
  have h2z := (SimpleGraph.mem_neighborFinset _ _ _).mp
    (Finset.mem_inter.mp (Finset.mem_inter.mp hz).2).1
  have heq_d12 : G.neighborFinset d₁ ∩ A = G.neighborFinset d₂ ∩ A := by
    ext q; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset]
    refine ⟨fun ⟨h1q, hqA⟩ ↦ ?_, fun ⟨h2q, hqA⟩ ↦ ?_⟩
    · by_cases hqz : q = z
      · subst hqz; exact ⟨h2z, hqA⟩
      · exact ⟨(h_no_diff z hzA h1z h2z q hqA hqz).mp h1q, hqA⟩
    · by_cases hqz : q = z
      · subst hqz; exact ⟨h1z, hqA⟩
      · exact ⟨(h_no_diff z hzA h1z h2z q hqA hqz).mpr h2q, hqA⟩
  have hcard1_le : (G.neighborFinset d₁ ∩ A).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_right).trans hA_card.le
  rcases Nat.lt_or_eq_of_le hcard1_le with hcard1_lt | hcard1_3
  · have hcard1_2 : (G.neighborFinset d₁ ∩ A).card = 2 := by
      rw [← heq_d12] at hD_sum_ge4; omega
    have hc_diff : (A \ (G.neighborFinset d₁ ∩ A)).card = 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hA_card, hcard1_2]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hc_diff
    have hw_m := Finset.mem_sdiff.mp (hw_eq ▸ Finset.mem_singleton_self w)
    have hwA : w ∈ A := hw_m.1
    have hwR : w ∈ R := hA_sub hwA
    have hwn1 : ¬ G.Adj d₁ w := fun h ↦
      hw_m.2 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h, hwA⟩)
    have hwn2 : ¬ G.Adj d₂ w := fun h ↦ hw_m.2
      (heq_d12 ▸ Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h, hwA⟩)
    have hw_xy2 : (G.neighborFinset w ∩ {x, y}).card = 2 := by
      have hw_d0 : (G.neighborFinset w ∩ {d₁, d₂}).card = 0 := by
        rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
        intro d hd; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset,
          Finset.mem_insert, Finset.mem_singleton] at hd
        rcases hd.2 with rfl | rfl
        · exact hwn1 hd.1.symm
        · exact hwn2 hd.1.symm
      have := hA_deg w hwA; omega
    have hw_sub_xy : {x, y} ⊆ G.neighborFinset w := by
      have h_eq : G.neighborFinset w ∩ {x, y} = {x, y} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [hw_xy2, Finset.card_pair hxy])
      exact h_eq ▸ Finset.inter_subset_left
    have hwx : G.Adj w x := (SimpleGraph.mem_neighborFinset _ _ _).mp (hw_sub_xy (by simp))
    have hwy : G.Adj w y := (SimpleGraph.mem_neighborFinset _ _ _).mp (hw_sub_xy (by simp))
    have hd1_xy1 : (G.neighborFinset d₁ ∩ {x, y}).card = 1 := by omega
    obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hd1_xy1
    have hu_m := Finset.mem_inter.mp (hu_eq ▸ Finset.mem_singleton_self u)
    have hd1u : G.Adj d₁ u := (SimpleGraph.mem_neighborFinset _ _ _).mp hu_m.1
    have hnxy : ¬ G.Adj x y := by
      have hd2_2 : (G.neighborFinset d₂ ∩ A).card = 2 := by rw [← heq_d12]; exact hcard1_2
      have hA_xy2 : ∑ z ∈ A, (G.neighborFinset z ∩ {x, y}).card = 2 := by omega
      have hsum_all4 : ∑ r ∈ R, (G.neighborFinset r ∩ {x, y}).card = 4 := by
        rw [hsum_R_xy, hA_xy2]; omega
      exact not_adj_xy_of_sum_R_eq_4 hreg hR_eq hxy h23 h2y h3y a2x a2y a3x a3y hsum_all4
    have hwn := r_not_s8 hR_eq hwR
    rcases Finset.mem_insert.mp hu_m.2 with hux | hu'
    · rw [hux] at hd1u hu_eq
      have hnd1y : ¬ G.Adj d₁ y := fun h ↦ by
        have hm : y ∈ ({x} : Finset V) := hu_eq ▸ Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h, by simp⟩
        exact hxy (Finset.mem_singleton.mp hm).symm
      exact diamond_no_a6 ho3 hwn.2.2.1.symm hd1n.2.2.1.symm h02.symm h2y h2x
        (fun h ↦ hd1nA (h ▸ hwA))
        hwn.1 hwn.2.2.2.2.2.2.2 hwn.2.2.2.2.2.2.1
        hd1n.1 hd1n.2.2.2.2.2.2.2 hd1n.2.2.2.2.2.2.1
        h0y h0x hxy.symm
        (hR_n2 w hwR) (hR_n2 d₁ hd1R) a02.symm a2y a2x
        (fun h ↦ hwn1 h.symm) (fun h ↦ hR_n0 w hwR h.symm) hwy hwx
        (fun h ↦ hR_n0 d₁ hd1R h.symm) hnd1y hd1u
        hn0y hn0x (fun h ↦ hnxy h.symm)
    · rw [Finset.mem_singleton.mp hu'] at hd1u hu_eq
      have hnd1x : ¬ G.Adj d₁ x := fun h ↦ by
        have hm : x ∈ ({y} : Finset V) := hu_eq ▸ Finset.mem_inter.mpr
          ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h, by simp⟩
        exact hxy (Finset.mem_singleton.mp hm)
      exact diamond_no_a6 ho3 hwn.2.2.1.symm hd1n.2.2.1.symm h02.symm h2x h2y
        (fun h ↦ hd1nA (h ▸ hwA))
        hwn.1 hwn.2.2.2.2.2.2.1 hwn.2.2.2.2.2.2.2
        hd1n.1 hd1n.2.2.2.2.2.2.1 hd1n.2.2.2.2.2.2.2
        h0x h0y hxy
        (hR_n2 w hwR) (hR_n2 d₁ hd1R) a02.symm a2x a2y
        (fun h ↦ hwn1 h.symm) (fun h ↦ hR_n0 w hwR h.symm) hwx hwy
        (fun h ↦ hR_n0 d₁ hd1R h.symm) hnd1x hd1u
        hn0x hn0y hnxy
  · have hcard2_3 : (G.neighborFinset d₂ ∩ A).card = 3 := by rw [← heq_d12]; exact hcard1_3
    have hsumR0 : ∑ r ∈ R, (G.neighborFinset r ∩ {x, y}).card = 0 := by omega
    have hr_nx : ∀ r ∈ R, ¬ G.Adj x r := fun r hr hxr ↦ by
      have hr0 : (G.neighborFinset r ∩ {x, y}).card = 0 :=
        Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun q ↦
          (G.neighborFinset q ∩ {x, y}).card) (fun _ _ ↦ Nat.zero_le _) hr).trans hsumR0.le)
      exact Finset.notMem_empty x ((Finset.card_eq_zero.mp hr0) ▸
        Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hxr.symm, by simp⟩)
    have hx_sub : G.neighborFinset x ⊆ {v₂, v₃, y} := fun q hq ↦ by
      have hxq := (SimpleGraph.mem_neighborFinset _ _ _).mp hq
      by_cases hqS : q ∈ ({v₀, v₁, v₂, v₃, p₅, p₆, x, y} : Finset V)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hqS
        rcases hqS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hxq.symm hn0x
        · exact absurd hxq.symm hn1x
        · simp
        · simp
        · exact absurd hxq.symm hn5x
        · exact absurd hxq.symm hn6x
        · exact absurd hxq (G.loopless.irrefl _)
        · simp
      · exact absurd hxq (hr_nx q (hR_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ q, hqS⟩))
    have hc3 : ({v₂, v₃, y} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
    have hle := (Finset.card_le_card hx_sub).trans hc3
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x] at hle
    omega

private lemma step4_char {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) (ho3 : IsO3Free G)
    {v₀ v₁ v₂ v₃ p₅ p₆ x y : V} {R A : Finset V} {d₁ d₂ : V}
    (hnodup : [v₀, v₁, v₂, v₃, p₅, p₆, x, y].Nodup)
    (hR_eq : R = Finset.univ \ {v₀, v₁, v₂, v₃, p₅, p₆, x, y})
    (hA_def : A = G.neighborFinset p₅ ∩ R) (hA_card : A.card = 3)
    (hA_ind : ∀ u ∈ A, ∀ w ∈ A, ¬ G.Adj u w) (hB_eq : G.neighborFinset p₆ ∩ R = A)
    (a02 : G.Adj v₀ v₂)
    (a2x : G.Adj v₂ x) (a2y : G.Adj v₂ y) (a3x : G.Adj v₃ x) (a3y : G.Adj v₃ y)
    (hn5x : ¬ G.Adj p₅ x) (hn5y : ¬ G.Adj p₅ y) (hn6x : ¬ G.Adj p₆ x) (hn6y : ¬ G.Adj p₆ y)
    (hN0 : ∀ z, G.Adj v₀ z ↔ z = v₁ ∨ z = v₂ ∨ z = v₃ ∨ z = p₅)
    (hN1 : ∀ z, G.Adj v₁ z ↔ z = v₀ ∨ z = v₂ ∨ z = v₃ ∨ z = p₆)
    (hN2 : ∀ z, G.Adj v₂ z ↔ z = v₀ ∨ z = v₁ ∨ z = x ∨ z = y)
    (hd1R : d₁ ∈ R) (hd2R : d₂ ∈ R) (hd1nA : d₁ ∉ A) (hd2nA : d₂ ∉ A) (hd12 : d₁ ≠ d₂)
    (hn12_d : ¬ G.Adj d₁ d₂) (hR_sub : R ⊆ insert d₁ (insert d₂ A))
    (hSub_R : ∀ r ∈ R, G.neighborFinset r ⊆ {p₅, p₆, x, y} ∪ R) :
    G.Adj x y ∧ (∀ z ∈ A, G.Adj d₁ z ∧ G.Adj d₂ z ∧ ¬ G.Adj x z ∧ ¬ G.Adj y z) ∧
      ((G.Adj d₁ x ∧ G.Adj d₂ y ∧ ¬ G.Adj d₁ y ∧ ¬ G.Adj d₂ x) ∨
       (G.Adj d₂ x ∧ G.Adj d₁ y ∧ ¬ G.Adj d₂ y ∧ ¬ G.Adj d₁ x)) := by
  obtain ⟨⟨h01, h02, h03, h05, h06, h0x, h0y⟩, ⟨h12, h13, h15, h16, h1x, h1y⟩,
    ⟨h23, h25, h26, h2x, h2y⟩, ⟨h35, h36, h3x, h3y⟩, ⟨h56, h5x, h5y⟩, ⟨h6x, h6y⟩, hxy⟩ :=
    nodup8_unpack hnodup
  have hA_sub : A ⊆ R := hA_def ▸ Finset.inter_subset_right
  have hp5_A : ∀ r ∈ R, G.Adj p₅ r ↔ r ∈ A := fun r hr ↦ by
    rw [hA_def, Finset.mem_inter, SimpleGraph.mem_neighborFinset]; simp [hr]
  have hp6_A : ∀ r ∈ R, G.Adj p₆ r ↔ r ∈ A := fun r hr ↦ by
    rw [← hB_eq, Finset.mem_inter, SimpleGraph.mem_neighborFinset]; simp [hr]
  have hR_n0 : ∀ r ∈ R, ¬ G.Adj v₀ r := fun r hr h ↦ by
    have hrn := r_not_s8 hR_eq hr
    rcases (hN0 r).mp h with rfl | rfl | rfl | rfl
    exacts [hrn.2.1 rfl, hrn.2.2.1 rfl, hrn.2.2.2.1 rfl, hrn.2.2.2.2.1 rfl]
  have hR_n2 : ∀ r ∈ R, ¬ G.Adj v₂ r := fun r hr h ↦ by
    have hrn := r_not_s8 hR_eq hr
    rcases (hN2 r).mp h with rfl | rfl | rfl | rfl
    exacts [hrn.1 rfl, hrn.2.1 rfl, hrn.2.2.2.2.2.2.1 rfl, hrn.2.2.2.2.2.2.2 rfl]
  have hn0x : ¬ G.Adj v₀ x := fun h ↦ by
    rcases (hN0 x).mp h with rfl | rfl | rfl | rfl
    exacts [h1x rfl, h2x rfl, h3x rfl, h5x rfl]
  have hn0y : ¬ G.Adj v₀ y := fun h ↦ by
    rcases (hN0 y).mp h with rfl | rfl | rfl | rfl
    exacts [h1y rfl, h2y rfl, h3y rfl, h5y rfl]
  have hn1x : ¬ G.Adj v₁ x := fun h ↦ by
    rcases (hN1 x).mp h with rfl | rfl | rfl | rfl
    exacts [h0x rfl, h2x rfl, h3x rfl, h6x rfl]
  have hn1y : ¬ G.Adj v₁ y := fun h ↦ by
    rcases (hN1 y).mp h with rfl | rfl | rfl | rfl
    exacts [h0y rfl, h2y rfl, h3y rfl, h6y rfl]
  have hd1n := r_not_s8 hR_eq hd1R
  have hd2n := r_not_s8 hR_eq hd2R
  have hd_sub4 : ∀ d ∈ ({d₁, d₂} : Finset V), G.neighborFinset d ⊆ {x, y} ∪ A := fun d hd z hz ↦ by
    have hdR : d ∈ R := by
      rcases Finset.mem_insert.mp hd with rfl | hd'
      exacts [hd1R, Finset.mem_singleton.mp hd' ▸ hd2R]
    have hdnA : d ∉ A := by
      rcases Finset.mem_insert.mp hd with rfl | hd'
      exacts [hd1nA, Finset.mem_singleton.mp hd' ▸ hd2nA]
    have hz' := hSub_R d hdR hz; have hdz := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
    rcases Finset.mem_union.mp hz' with hz4 | hzR
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz4
      rcases hz4 with rfl | rfl | rfl | rfl
      · exact absurd ((hp5_A d hdR).mp hdz.symm) hdnA
      · exact absurd ((hp6_A d hdR).mp hdz.symm) hdnA
      · simp
      · simp
    · rcases Finset.mem_insert.mp (hR_sub hzR) with rfl | hzR'
      · rcases Finset.mem_insert.mp hd with rfl | hd'
        · exact absurd hdz (G.loopless.irrefl _)
        · rw [Finset.mem_singleton.mp hd'] at hdz; exact absurd hdz.symm hn12_d
      · rcases Finset.mem_insert.mp hzR' with rfl | hzA
        · rcases Finset.mem_insert.mp hd with rfl | hd'
          · exact absurd hdz hn12_d
          · rw [Finset.mem_singleton.mp hd'] at hdz; exact absurd hdz (G.loopless.irrefl _)
        · exact Finset.mem_union_right _ hzA
  have hd_counts : ∀ d ∈ ({d₁, d₂} : Finset V),
      (G.neighborFinset d ∩ A).card + (G.neighborFinset d ∩ {x, y}).card = 4 := fun d hd ↦ by
    have hdisj : Disjoint (G.neighborFinset d ∩ A) (G.neighborFinset d ∩ {x, y}) :=
      Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
        have hzR := hA_sub (Finset.mem_inter.mp hz1).2
        rcases Finset.mem_insert.mp (Finset.mem_inter.mp hz2).2 with rfl | hz2'
        · exact (r_not_s8 hR_eq hzR).2.2.2.2.2.2.1 rfl
        · rw [Finset.mem_singleton.mp hz2'] at hzR
          exact (r_not_s8 hR_eq hzR).2.2.2.2.2.2.2 rfl
    have heq : G.neighborFinset d =
        (G.neighborFinset d ∩ A) ∪ (G.neighborFinset d ∩ {x, y}) := by
      ext z; refine ⟨fun hz ↦ ?_, fun hz ↦ ?_⟩
      · rcases Finset.mem_union.mp (hd_sub4 d hd hz) with hzxy | hzA
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, hzxy⟩)
        · exact Finset.mem_union_left _ (Finset.mem_inter.mpr ⟨hz, hzA⟩)
      · rcases Finset.mem_union.mp hz with h1 | h2
        exacts [(Finset.mem_inter.mp h1).1, (Finset.mem_inter.mp h2).1]
    have hc := congrArg Finset.card heq
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg d,
      Finset.card_union_of_disjoint hdisj] at hc
    exact hc.symm
  have hd1_deg4 := hd_counts d₁ (by simp)
  have hd2_deg4 := hd_counts d₂ (by simp)
  have hxy_d_le2 : ∀ d ∈ ({d₁, d₂} : Finset V), (G.neighborFinset d ∩ {x, y}).card ≤ 2 :=
    fun d _ ↦ (Finset.card_le_card Finset.inter_subset_right).trans (Finset.card_pair hxy).le
  have hd1_xy_le2 := hxy_d_le2 d₁ (by simp); have hd2_xy_le2 := hxy_d_le2 d₂ (by simp)
  have h_le2_xy := xy_inter_R_le_two hreg hR_eq h23 a2x a2y a3x a3y
  have hR_eq5 := R_eq_pair_union_A hA_sub hd1R hd2R hR_sub
  have hd_disj : Disjoint ({d₁, d₂} : Finset V) A :=
    Finset.disjoint_left.mpr fun z hz1 hzA ↦ by
      rcases Finset.mem_insert.mp hz1 with rfl | hz1'
      · exact hd1nA hzA
      · rw [Finset.mem_singleton.mp hz1'] at hzA; exact hd2nA hzA
  have hA_deg := A_deg_sum_d12_xy hreg h56 h5x h5y h6x h6y hR_eq hA_def
    hA_ind hB_eq hd1R hd2R hR_sub hSub_R
  have hsumA_deg : ∑ z ∈ A, (G.neighborFinset z ∩ {d₁, d₂}).card +
      ∑ z ∈ A, (G.neighborFinset z ∩ {x, y}).card = 6 := by
    rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hA_deg, Finset.sum_const,
      smul_eq_mul, hA_card]
  have hcomm_A : ∑ z ∈ A, (G.neighborFinset z ∩ {d₁, d₂}).card =
      (G.neighborFinset d₁ ∩ A).card + (G.neighborFinset d₂ ∩ A).card := by
    rw [sum_inter_card_comm_d, Finset.sum_pair hd12]
  have hsum_R_xy : ∑ r ∈ R, (G.neighborFinset r ∩ {x, y}).card =
      (G.neighborFinset d₁ ∩ {x, y}).card + (G.neighborFinset d₂ ∩ {x, y}).card +
      ∑ z ∈ A, (G.neighborFinset z ∩ {x, y}).card := by
    rw [hR_eq5, Finset.sum_union hd_disj, Finset.sum_pair hd12]
  have hsum_R_le4 : ∑ r ∈ R, (G.neighborFinset r ∩ {x, y}).card ≤ 4 := by
    rw [card_pair_adj_sum hxy]
    have hx := h_le2_xy x (by simp); have hy := h_le2_xy y (by simp); omega
  have hd1_le3 : (G.neighborFinset d₁ ∩ A).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_right).trans hA_card.le
  have hd2_le3 : (G.neighborFinset d₂ ∩ A).card ≤ 3 :=
    (Finset.card_le_card Finset.inter_subset_right).trans hA_card.le
  have hkill_sum5 : (G.neighborFinset d₁ ∩ A).card + (G.neighborFinset d₂ ∩ A).card = 6 := by
    by_contra hne
    have hsum5 : (G.neighborFinset d₁ ∩ A).card + (G.neighborFinset d₂ ∩ A).card = 5 := by omega
    have hsum4 : ∑ r ∈ R, (G.neighborFinset r ∩ {x, y}).card = 4 := by omega
    have hnxy : ¬ G.Adj x y :=
      not_adj_xy_of_sum_R_eq_4 hreg hR_eq hxy h23 h2y h3y a2x a2y a3x a3y hsum4
    have hex_d2 : ∃ d ∈ ({d₁, d₂} : Finset V), (G.neighborFinset d ∩ A).card = 2 := by
      by_cases h1 : (G.neighborFinset d₁ ∩ A).card = 2
      · exact ⟨d₁, by simp, h1⟩
      · exact ⟨d₂, by simp, by omega⟩
    obtain ⟨d, hd, hdc2⟩ := hex_d2
    have hdR : d ∈ R := by
      rcases Finset.mem_insert.mp hd with rfl | hd'
      exacts [hd1R, Finset.mem_singleton.mp hd' ▸ hd2R]
    have hdnA : d ∉ A := by
      rcases Finset.mem_insert.mp hd with rfl | hd'
      exacts [hd1nA, Finset.mem_singleton.mp hd' ▸ hd2nA]
    have hdn := r_not_s8 hR_eq hdR
    have hd_xy2 : (G.neighborFinset d ∩ {x, y}).card = 2 := by
      rcases Finset.mem_insert.mp hd with rfl | hd'
      · omega
      · rw [Finset.mem_singleton.mp hd'] at hdc2 ⊢; omega
    have hd_sub_xy : {x, y} ⊆ G.neighborFinset d := by
      have h_eq : G.neighborFinset d ∩ {x, y} = {x, y} :=
        Finset.eq_of_subset_of_card_le Finset.inter_subset_right
          (by rw [hd_xy2, Finset.card_pair hxy])
      exact h_eq ▸ Finset.inter_subset_left
    have hdx : G.Adj d x := (SimpleGraph.mem_neighborFinset _ _ _).mp (hd_sub_xy (by simp))
    have hdy : G.Adj d y := (SimpleGraph.mem_neighborFinset _ _ _).mp (hd_sub_xy (by simp))
    have hc_diff : (A \ (G.neighborFinset d ∩ A)).card = 1 := by
      rw [Finset.card_sdiff_of_subset Finset.inter_subset_right, hA_card, hdc2]
    obtain ⟨w, hw_eq⟩ := Finset.card_eq_one.mp hc_diff
    have hw_m := Finset.mem_sdiff.mp (hw_eq ▸ Finset.mem_singleton_self w)
    have hwA : w ∈ A := hw_m.1; have hwR : w ∈ R := hA_sub hwA
    have hwn := r_not_s8 hR_eq hwR
    have hdnw : ¬ G.Adj d w := fun h ↦
      hw_m.2 (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h, hwA⟩)
    have hdw_ne : d ≠ w := fun h ↦ hdnA (h ▸ hwA)
    have hsumA1 : ∑ z ∈ A, (G.neighborFinset z ∩ {x, y}).card = 1 := by omega
    have hw_xy_ge1 : 1 ≤ (G.neighborFinset w ∩ {x, y}).card := by
      have hw_d_le1 : (G.neighborFinset w ∩ {d₁, d₂}).card ≤ 1 := by
        let d' := if d = d₁ then d₂ else d₁
        have hsub : G.neighborFinset w ∩ {d₁, d₂} ⊆ {d'} := fun q hq ↦ by
          have hq' := Finset.mem_inter.mp hq
          have hqw := (SimpleGraph.mem_neighborFinset _ _ _).mp hq'.1
          rcases Finset.mem_insert.mp hd with hd1 | hd2
          · have hd'_eq : d' = d₂ := by simp [d', hd1]
            rcases Finset.mem_insert.mp hq'.2 with hq1 | hq2
            · exact absurd ((hd1.symm ▸ hq1) ▸ hqw.symm) hdnw
            · rw [Finset.mem_singleton.mp hq2, hd'_eq]; simp
          · have hdd2 : d = d₂ := Finset.mem_singleton.mp hd2
            have hd'_eq : d' = d₁ := by simp [d', hdd2, hd12.symm]
            rcases Finset.mem_insert.mp hq'.2 with hq1 | hq2
            · rw [hq1, hd'_eq]; simp
            · exact absurd ((hdd2.symm ▸ Finset.mem_singleton.mp hq2) ▸ hqw.symm) hdnw
        exact (Finset.card_le_card hsub).trans (Finset.card_singleton _).le
      have := hA_deg w hwA; omega
    obtain ⟨u, hu_mem⟩ := Finset.card_pos.mp hw_xy_ge1
    have hwu_m := Finset.mem_inter.mp hu_mem
    have hwu_a : G.Adj w u := (SimpleGraph.mem_neighborFinset _ _ _).mp hwu_m.1
    have hw_eq1 : (G.neighborFinset w ∩ {x, y}).card = 1 := by
      have hs := Finset.single_le_sum (f := fun z ↦ (G.neighborFinset z ∩ {x, y}).card)
        (fun _ _ ↦ Nat.zero_le _) hwA
      omega
    rcases Finset.mem_insert.mp hwu_m.2 with hux | hu'
    · rw [hux] at hwu_a
      have hnwy : ¬ G.Adj w y := fun h ↦ by
        have hpair : ({x, y} : Finset V) ⊆ G.neighborFinset w ∩ {x, y} := by
          intro q hq; rcases Finset.mem_insert.mp hq with hqx | hq'
          · rw [hqx]; exact Finset.mem_inter.mpr
              ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hwu_a, by simp⟩
          · rw [Finset.mem_singleton.mp hq']
            exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h, by simp⟩
        have hc := Finset.card_le_card hpair
        rw [Finset.card_pair hxy, hw_eq1] at hc; omega
      exact diamond_no_a6 ho3 hdn.2.2.1.symm hwn.2.2.1.symm h02.symm h2y h2x
        hdw_ne hdn.1 hdn.2.2.2.2.2.2.2 hdn.2.2.2.2.2.2.1
        hwn.1 hwn.2.2.2.2.2.2.2 hwn.2.2.2.2.2.2.1
        h0y h0x hxy.symm
        (hR_n2 d hdR) (hR_n2 w hwR) a02.symm a2y a2x
        hdnw (fun h ↦ hR_n0 d hdR h.symm) hdy hdx
        (fun h ↦ hR_n0 w hwR h.symm) hnwy hwu_a
        hn0y hn0x (fun h ↦ hnxy h.symm)
    · rw [Finset.mem_singleton.mp hu'] at hwu_a
      have hnwx : ¬ G.Adj w x := fun h ↦ by
        have hpair : ({x, y} : Finset V) ⊆ G.neighborFinset w ∩ {x, y} := by
          intro q hq; rcases Finset.mem_insert.mp hq with hqx | hq'
          · rw [hqx]
            exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h, by simp⟩
          · rw [Finset.mem_singleton.mp hq']
            exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hwu_a, by simp⟩
        have hc := Finset.card_le_card hpair
        rw [Finset.card_pair hxy, hw_eq1] at hc; omega
      exact diamond_no_a6 ho3 hdn.2.2.1.symm hwn.2.2.1.symm h02.symm h2x h2y
        hdw_ne hdn.1 hdn.2.2.2.2.2.2.1 hdn.2.2.2.2.2.2.2
        hwn.1 hwn.2.2.2.2.2.2.1 hwn.2.2.2.2.2.2.2
        h0x h0y hxy
        (hR_n2 d hdR) (hR_n2 w hwR) a02.symm a2x a2y
        hdnw (fun h ↦ hR_n0 d hdR h.symm) hdx hdy
        (fun h ↦ hR_n0 w hwR h.symm) hnwx hwu_a
        hn0x hn0y hnxy
  have hd1_A : G.neighborFinset d₁ ∩ A = A :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  have hd2_A : G.neighborFinset d₂ ∩ A = A :=
    Finset.eq_of_subset_of_card_le Finset.inter_subset_right (by omega)
  have hA_d12 : ∀ z ∈ A, G.Adj d₁ z ∧ G.Adj d₂ z := fun z hz ↦
    ⟨(SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (hd1_A.symm ▸ hz)).1,
     (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (hd2_A.symm ▸ hz)).1⟩
  have hA_xy0 : ∀ z ∈ A, ¬ G.Adj x z ∧ ¬ G.Adj y z := fun z hz ↦ by
    have hsumA_xy : ∑ q ∈ A, (G.neighborFinset q ∩ {x, y}).card = 0 := by omega
    have hz0 : (G.neighborFinset z ∩ {x, y}).card = 0 :=
      Nat.eq_zero_of_le_zero ((Finset.single_le_sum (f := fun q ↦
        (G.neighborFinset q ∩ {x, y}).card) (fun _ _ ↦ Nat.zero_le _) hz).trans hsumA_xy.le)
    have hem := Finset.card_eq_zero.mp hz0
    exact ⟨fun h ↦ Finset.notMem_empty x (hem ▸ Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h.symm, by simp⟩),
      fun h ↦ Finset.notMem_empty y (hem ▸ Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h.symm, by simp⟩)⟩
  have hd1_xy1 : (G.neighborFinset d₁ ∩ {x, y}).card = 1 := by omega
  have hd2_xy1 : (G.neighborFinset d₂ ∩ {x, y}).card = 1 := by omega
  have hxy_A0 : ∀ u ∈ ({x, y} : Finset V), ∀ z ∈ A, ¬ G.Adj u z := fun u hu z hz h ↦ by
    rcases Finset.mem_insert.mp hu with rfl | hu'
    · exact (hA_xy0 z hz).1 h
    · rw [Finset.mem_singleton.mp hu'] at h; exact (hA_xy0 z hz).2 h
  have hxy_sub : ∀ u ∈ ({x, y} : Finset V),
      G.neighborFinset u ⊆ {v₂, v₃, x, y, d₁, d₂} := fun u hu z hz ↦ by
    have hu_n := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
    by_cases hzS : z ∈ ({v₀, v₁, v₂, v₃, p₅, p₆, x, y} : Finset V)
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
      rcases hzS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact absurd hu_n.symm hn0x
        · rw [Finset.mem_singleton.mp hu'] at hu_n; exact absurd hu_n.symm hn0y
      · rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact absurd hu_n.symm hn1x
        · rw [Finset.mem_singleton.mp hu'] at hu_n; exact absurd hu_n.symm hn1y
      · simp
      · simp
      · rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact absurd hu_n.symm hn5x
        · rw [Finset.mem_singleton.mp hu'] at hu_n; exact absurd hu_n.symm hn5y
      · rcases Finset.mem_insert.mp hu with rfl | hu'
        · exact absurd hu_n.symm hn6x
        · rw [Finset.mem_singleton.mp hu'] at hu_n; exact absurd hu_n.symm hn6y
      · simp
      · simp
    · have hzR : z ∈ R := hR_eq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzS⟩
      rcases Finset.mem_insert.mp (hR_sub hzR) with rfl | hzR'
      · simp
      · rcases Finset.mem_insert.mp hzR' with rfl | hzA
        · simp
        · exact absurd hu_n (hxy_A0 u hu z hzA)
  have hxy_adj : G.Adj x y := by
    by_contra hnxy_a
    have hsub4 : ∀ u ∈ ({x, y} : Finset V), G.neighborFinset u ⊆ {v₂, v₃, d₁, d₂} :=
      fun u hu z hz ↦ by
        have hzu := hxy_sub u hu hz
        have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzu ⊢
        rcases hzu with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact absurd hadj (G.loopless.irrefl _)
          · rw [Finset.mem_singleton.mp hu'] at hadj; exact absurd hadj.symm hnxy_a
        · rcases Finset.mem_insert.mp hu with rfl | hu'
          · exact absurd hadj hnxy_a
          · rw [Finset.mem_singleton.mp hu'] at hadj; exact absurd hadj (G.loopless.irrefl _)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr rfl))
    have hc4 : ({v₂, v₃, d₁, d₂} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [h23, hd1n.2.2.1.symm, hd2n.2.2.1.symm]),
        Finset.card_insert_of_notMem (by simp [hd1n.2.2.2.1.symm, hd2n.2.2.2.1.symm]),
        Finset.card_pair hd12]
    have hx_eq4 : G.neighborFinset x = {v₂, v₃, d₁, d₂} :=
      Finset.eq_of_subset_of_card_le (hsub4 x (by simp))
        (by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x, hc4])
    have hy_eq4 : G.neighborFinset y = {v₂, v₃, d₁, d₂} :=
      Finset.eq_of_subset_of_card_le (hsub4 y (by simp))
        (by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg y, hc4])
    have hpair_sub : ({x, y} : Finset V) ⊆ G.neighborFinset d₁ ∩ {x, y} := fun q hq ↦ by
      refine Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr ?_, hq⟩
      rcases Finset.mem_insert.mp hq with rfl | hq'
      · exact ((SimpleGraph.mem_neighborFinset _ _ _).mp (hx_eq4 ▸ by simp)).symm
      · rw [Finset.mem_singleton.mp hq']
        exact ((SimpleGraph.mem_neighborFinset _ _ _).mp (hy_eq4 ▸ by simp)).symm
    have hc := Finset.card_le_card hpair_sub
    rw [Finset.card_pair hxy, hd1_xy1] at hc
    omega
  have hx_d_ge1 : 1 ≤ (G.neighborFinset x ∩ {d₁, d₂}).card := by
    have hsub : G.neighborFinset x ⊆ {v₂, v₃, y} ∪ (G.neighborFinset x ∩ {d₁, d₂}) :=
      fun z hz ↦ by
        have hzu := hxy_sub x (by simp) hz
        have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzu
        rcases hzu with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ (by simp)
        · exact Finset.mem_union_left _ (by simp)
        · exact absurd hadj (G.loopless.irrefl _)
        · exact Finset.mem_union_left _ (by simp)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, by simp⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, by simp⟩)
    have hc3 : ({v₂, v₃, y} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x] at hle
    omega
  have hy_d_ge1 : 1 ≤ (G.neighborFinset y ∩ {d₁, d₂}).card := by
    have hsub : G.neighborFinset y ⊆ {v₂, v₃, x} ∪ (G.neighborFinset y ∩ {d₁, d₂}) :=
      fun z hz ↦ by
        have hzu := hxy_sub y (by simp) hz
        have hadj := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hzu
        rcases hzu with rfl | rfl | rfl | rfl | rfl | rfl
        · exact Finset.mem_union_left _ (by simp)
        · exact Finset.mem_union_left _ (by simp)
        · exact Finset.mem_union_left _ (by simp)
        · exact absurd hadj (G.loopless.irrefl _)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, by simp⟩)
        · exact Finset.mem_union_right _ (Finset.mem_inter.mpr ⟨hz, by simp⟩)
    have hc3 : ({v₂, v₃, x} : Finset V).card ≤ 3 :=
      (Finset.card_insert_le _ _).trans (Nat.succ_le_succ (Finset.card_insert_le _ _))
    have hle := (Finset.card_le_card hsub).trans (Finset.card_union_le _ _)
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg y] at hle
    omega
  have hcomm_dxy : (G.neighborFinset x ∩ {d₁, d₂}).card + (G.neighborFinset y ∩ {d₁, d₂}).card =
      (G.neighborFinset d₁ ∩ {x, y}).card + (G.neighborFinset d₂ ∩ {x, y}).card := by
    have h1 := sum_inter_card_comm_d G {x, y} {d₁, d₂}
    rwa [Finset.sum_pair hxy, Finset.sum_pair hd12] at h1
  have hx_d1 : (G.neighborFinset x ∩ {d₁, d₂}).card = 1 := by omega
  have hy_d1 : (G.neighborFinset y ∩ {d₁, d₂}).card = 1 := by omega
  refine ⟨hxy_adj, fun z hz ↦ ⟨(hA_d12 z hz).1, (hA_d12 z hz).2, hA_xy0 z hz⟩, ?_⟩
  obtain ⟨u, hu_eq⟩ := Finset.card_eq_one.mp hd1_xy1
  have hu_m := Finset.mem_inter.mp (hu_eq ▸ Finset.mem_singleton_self u)
  have hd1u : G.Adj d₁ u := (SimpleGraph.mem_neighborFinset _ _ _).mp hu_m.1
  rcases Finset.mem_insert.mp hu_m.2 with hux | hu'
  · rw [hux] at hd1u hu_eq
    have hnd1y : ¬ G.Adj d₁ y := fun h ↦ by
      have hm : y ∈ ({x} : Finset V) := hu_eq ▸ Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h, by simp⟩
      exact hxy (Finset.mem_singleton.mp hm).symm
    obtain ⟨d', hd'_eq⟩ := Finset.card_eq_one.mp hy_d1
    have hd'_m := Finset.mem_inter.mp (hd'_eq ▸ Finset.mem_singleton_self d')
    have hyd' : G.Adj y d' := (SimpleGraph.mem_neighborFinset _ _ _).mp hd'_m.1
    have hd2y : G.Adj d₂ y := by
      rcases Finset.mem_insert.mp hd'_m.2 with hd'1 | hd''
      · rw [hd'1] at hyd'; exact absurd hyd'.symm hnd1y
      · rw [Finset.mem_singleton.mp hd''] at hyd'; exact hyd'.symm
    have hnd2x : ¬ G.Adj d₂ x := fun h ↦ by
      have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset d₂ ∩ {x, y} := fun q hq ↦ by
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h, by simp⟩
        · rw [Finset.mem_singleton.mp hq']
          exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hd2y, by simp⟩
      have hc := Finset.card_le_card hsub; rw [Finset.card_pair hxy, hd2_xy1] at hc; omega
    exact Or.inl ⟨hd1u, hd2y, hnd1y, hnd2x⟩
  · rw [Finset.mem_singleton.mp hu'] at hd1u hu_eq
    have hnd1x : ¬ G.Adj d₁ x := fun h ↦ by
      have hm : x ∈ ({y} : Finset V) := hu_eq ▸ Finset.mem_inter.mpr
        ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h, by simp⟩
      exact hxy (Finset.mem_singleton.mp hm)
    obtain ⟨d', hd'_eq⟩ := Finset.card_eq_one.mp hx_d1
    have hd'_m := Finset.mem_inter.mp (hd'_eq ▸ Finset.mem_singleton_self d')
    have hxd' : G.Adj x d' := (SimpleGraph.mem_neighborFinset _ _ _).mp hd'_m.1
    have hd2x : G.Adj d₂ x := by
      rcases Finset.mem_insert.mp hd'_m.2 with hd'1 | hd''
      · rw [hd'1] at hxd'; exact absurd hxd'.symm hnd1x
      · rw [Finset.mem_singleton.mp hd''] at hxd'; exact hxd'.symm
    have hnd2y : ¬ G.Adj d₂ y := fun h ↦ by
      have hsub : ({x, y} : Finset V) ⊆ G.neighborFinset d₂ ∩ {x, y} := fun q hq ↦ by
        rcases Finset.mem_insert.mp hq with rfl | hq'
        · exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hd2x, by simp⟩
        · rw [Finset.mem_singleton.mp hq']
          exact Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h, by simp⟩
      have hc := Finset.card_le_card hsub; rw [Finset.card_pair hxy, hd2_xy1] at hc; omega
    exact Or.inr ⟨hd2x, hd1u, hnd2y, hnd1x⟩

/-- Every connected 13-vertex 4-regular `O_3`-free graph containing a triangle is isomorphic to
`graphM5057` (`M_{5057}`). -/
theorem case3d_iso_graphM5057 {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 13) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) (hconn : G.Connected) (ho3 : IsO3Free G)
    (htri : ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w) : Nonempty (G ≃g graphM5057) := by
  classical
  obtain ⟨v₀, v₁, v₂, v₃, p₅, p₆, x, y, hnodup, a01, a02, a03, a0p5, a12, a13, a1p6,
    a2x, a2y, a3x, a3y, n23, hn56, hn52, hn53, hn5x, hn5y, hn62, hn63, hn6x, hn6y,
    hN0, hN1, hN2, hN3⟩ :=
    exists_diamond_case3d_of_triangle_fourRegular_card13_o3Free hcard hreg hconn ho3 htri
  obtain ⟨⟨h01, h02, h03, h05, h06, h0x, h0y⟩, ⟨h12, h13, h15, h16, h1x, h1y⟩,
    ⟨h23, h25, h26, h2x, h2y⟩, ⟨h35, h36, h3x, h3y⟩, ⟨h56, h5x, h5y⟩, ⟨h6x, h6y⟩, hxy⟩ :=
    nodup8_unpack hnodup
  let S₈ : Finset V := {v₀, v₁, v₂, v₃, p₅, p₆, x, y}
  let R : Finset V := Finset.univ \ S₈
  have hR_eq : R = Finset.univ \ {v₀, v₁, v₂, v₃, p₅, p₆, x, y} := rfl
  have hS8_card : S₈.card = 8 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03, h05, h06, h0x, h0y]),
      Finset.card_insert_of_notMem (by simp [h12, h13, h15, h16, h1x, h1y]),
      Finset.card_insert_of_notMem (by simp [h23, h25, h26, h2x, h2y]),
      Finset.card_insert_of_notMem (by simp [h35, h36, h3x, h3y]),
      Finset.card_insert_of_notMem (by simp [h56, h5x, h5y]),
      Finset.card_insert_of_notMem (by simp [h6x, h6y]), Finset.card_pair hxy]
  have hR_card : R.card = 5 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hS8_card]
  have hA_card : (G.neighborFinset p₅ ∩ R).card = 3 :=
    nbr_p_compl_card3 hreg h05.symm h25.symm h35.symm h56 a0p5 hN1 hn52 hn53 hn5x hn5y hn56
  have hB_card : (G.neighborFinset p₆ ∩ R).card = 3 := by
    have hR' : Finset.univ \ ({v₁, v₀, v₂, v₃, p₆, p₅, x, y} : Finset V) = R := by
      rw [hR_eq]; congr 1
      rw [Finset.insert_comm v₁ v₀, Finset.insert_comm p₆ p₅ ({x, y} : Finset V)]
    have hB_tmp := nbr_p_compl_card3 hreg h16.symm h26.symm h36.symm h56.symm a1p6 hN0
      hn62 hn63 hn6x hn6y (fun h ↦ hn56 h.symm)
    dsimp only at hB_tmp; rwa [hR'] at hB_tmp
  obtain ⟨hA_ind, hB_ind⟩ := indep_triple_of_nbr_p hcard hreg ho3 hnodup a0p5 a1p6
    a2x a2y a3x a3y hn56 hn52 hn53 hn5x hn5y hn62 hn63 hn6x hn6y hN0 hN1 hN2 hN3
  let A : Finset V := G.neighborFinset p₅ ∩ R
  let B : Finset V := G.neighborFinset p₆ ∩ R
  have hSub_R : ∀ r ∈ R, G.neighborFinset r ⊆ {p₅, p₆, x, y} ∪ R := fun r hr z hz ↦ by
    have hrn := r_not_s8 hR_eq hr
    have hrz := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
    by_cases hzS : z ∈ S₈
    · simp only [S₈, Finset.mem_insert, Finset.mem_singleton] at hzS
      rcases hzS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rcases (hN0 r).mp hrz.symm with rfl | rfl | rfl | rfl
        exacts [False.elim (hrn.2.1 rfl), False.elim (hrn.2.2.1 rfl),
          False.elim (hrn.2.2.2.1 rfl), False.elim (hrn.2.2.2.2.1 rfl)]
      · rcases (hN1 r).mp hrz.symm with rfl | rfl | rfl | rfl
        exacts [False.elim (hrn.1 rfl), False.elim (hrn.2.2.1 rfl),
          False.elim (hrn.2.2.2.1 rfl), False.elim (hrn.2.2.2.2.2.1 rfl)]
      · rcases (hN2 r).mp hrz.symm with rfl | rfl | rfl | rfl
        exacts [False.elim (hrn.1 rfl), False.elim (hrn.2.1 rfl),
          False.elim (hrn.2.2.2.2.2.2.1 rfl), False.elim (hrn.2.2.2.2.2.2.2 rfl)]
      · rcases (hN3 r).mp hrz.symm with rfl | rfl | rfl | rfl
        exacts [False.elim (hrn.1 rfl), False.elim (hrn.2.1 rfl),
          False.elim (hrn.2.2.2.2.2.2.1 rfl), False.elim (hrn.2.2.2.2.2.2.2 rfl)]
      all_goals simp
    · exact Finset.mem_union_right _ (Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzS⟩)
  have hAB : A = B := step2_A_eq_B hreg ho3 hnodup hR_eq hR_card rfl rfl hA_card hB_card
    hA_ind hB_ind a2x a2y a3x a3y hSub_R
  have hA_sub : A ⊆ R := Finset.inter_subset_right
  have hc_d : (R \ A).card = 2 := by rw [Finset.card_sdiff_of_subset hA_sub, hR_card, hA_card]
  obtain ⟨d₁, d₂, hd12, hd_eq⟩ := Finset.card_eq_two.mp hc_d
  have hd1m := Finset.mem_sdiff.mp (hd_eq ▸ by simp : d₁ ∈ R \ A)
  have hd2m := Finset.mem_sdiff.mp (hd_eq ▸ by simp : d₂ ∈ R \ A)
  have hd1R : d₁ ∈ R := hd1m.1; have hd2R : d₂ ∈ R := hd2m.1
  have hd1nA : d₁ ∉ A := hd1m.2; have hd2nA : d₂ ∉ A := hd2m.2
  have hR_sub : R ⊆ insert d₁ (insert d₂ A) := fun z hz ↦ by
    by_cases hzA : z ∈ A
    · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hzA)
    · have hzm : z ∈ ({d₁, d₂} : Finset V) := hd_eq ▸ Finset.mem_sdiff.mpr ⟨hz, hzA⟩
      rcases Finset.mem_insert.mp hzm with rfl | hzm'
      · exact Finset.mem_insert_self _ _
      · rw [Finset.mem_singleton.mp hzm']
        exact Finset.mem_insert_of_mem (Finset.mem_insert_self _ _)
  have hn12_d : ¬ G.Adj d₁ d₂ := step3_not_adj_d1_d2 hreg ho3 hnodup hR_eq rfl hA_card
    hA_ind hAB.symm a02 a2x a2y a3x a3y hn5x hn6x hN0 hN1 hN2 hd1R hd2R hd1nA hd2nA hd12
    hR_sub hSub_R
  obtain ⟨hxy_adj, hA_prop, h_match⟩ := step4_char hreg ho3 hnodup hR_eq rfl hA_card
    hA_ind hAB.symm a02 a2x a2y a3x a3y hn5x hn5y hn6x hn6y hN0 hN1 hN2 hd1R hd2R
    hd1nA hd2nA hd12 hn12_d hR_sub hSub_R
  obtain ⟨a₁, a₂, a₃, ha12, ha13, ha23, hA_eq⟩ := card_three_elim hA_card
  have ha1A : a₁ ∈ A := show a₁ ∈ G.neighborFinset p₅ ∩ R from hA_eq ▸ by simp
  have ha2A : a₂ ∈ A := show a₂ ∈ G.neighborFinset p₅ ∩ R from hA_eq ▸ by simp
  have ha3A : a₃ ∈ A := show a₃ ∈ G.neighborFinset p₅ ∩ R from hA_eq ▸ by simp
  have ha_5 : ∀ a ∈ A, G.Adj p₅ a := fun a ha ↦
    (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp ha).1
  have ha_6 : ∀ a ∈ A, G.Adj p₆ a := fun a ha ↦
    (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp (hAB ▸ ha)).1
  have hpair_d : ∃ dx dy : V, dx ∈ R ∧ dy ∈ R ∧ dx ∉ A ∧ dy ∉ A ∧ dx ≠ dy ∧
      (∀ z ∈ A, G.Adj dx z ∧ G.Adj dy z) ∧ G.Adj dx x ∧ G.Adj dy y := by
    rcases h_match with ⟨h1x', h2y', -, -⟩ | ⟨h2x', h1y', -, -⟩
    · exact ⟨d₁, d₂, hd1R, hd2R, hd1nA, hd2nA, hd12,
        fun z hz ↦ ⟨(hA_prop z hz).1, (hA_prop z hz).2.1⟩, h1x', h2y'⟩
    · exact ⟨d₂, d₁, hd2R, hd1R, hd2nA, hd1nA, hd12.symm,
        fun z hz ↦ ⟨(hA_prop z hz).2.1, (hA_prop z hz).1⟩, h2x', h1y'⟩
  obtain ⟨dx, dy, hdxR, hdyR, hdxnA, hdynA, hdxy, hA_dxy, hdxx, hdyy⟩ := hpair_d
  let vec : Fin 13 → V := ![v₀, v₁, v₂, v₃, p₅, p₆, x, y, a₁, a₂, a₃, dx, dy]
  have ha1R : a₁ ∈ R := hA_sub ha1A; have ha2R : a₂ ∈ R := hA_sub ha2A
  have ha3R : a₃ ∈ R := hA_sub ha3A
  have hnd5 : [a₁, a₂, a₃, dx, dy].Nodup := by
    have ha1_dx : a₁ ≠ dx := fun h ↦ hdxnA (h ▸ ha1A)
    have ha1_dy : a₁ ≠ dy := fun h ↦ hdynA (h ▸ ha1A)
    have ha2_dx : a₂ ≠ dx := fun h ↦ hdxnA (h ▸ ha2A)
    have ha2_dy : a₂ ≠ dy := fun h ↦ hdynA (h ▸ ha2A)
    have ha3_dx : a₃ ≠ dx := fun h ↦ hdxnA (h ▸ ha3A)
    have ha3_dy : a₃ ≠ dy := fun h ↦ hdynA (h ▸ ha3A)
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_self, and_true]
    exact ⟨⟨ha12, ha13, ha1_dx, ha1_dy⟩, ⟨ha23, ha2_dx, ha2_dy⟩, ⟨ha3_dx, ha3_dy⟩, hdxy⟩
  have hnd13 : [v₀, v₁, v₂, v₃, p₅, p₆, x, y, a₁, a₂, a₃, dx, dy].Nodup := by
    change ([v₀, v₁, v₂, v₃, p₅, p₆, x, y] ++ [a₁, a₂, a₃, dx, dy]).Nodup
    refine List.nodup_append.mpr ⟨hnodup, hnd5, fun u hu v hv ↦ ?_⟩
    have huS : u ∈ S₈ := by
      simp only [S₈, Finset.mem_insert, Finset.mem_singleton]
      simpa [List.mem_cons] using hu
    have hvR : v ∈ R := by
      simp only [List.mem_cons, List.not_mem_nil, or_false] at hv
      rcases hv with rfl | rfl | rfl | rfl | rfl
      exacts [ha1R, ha2R, ha3R, hdxR, hdyR]
    intro huv; subst huv; exact (Finset.mem_sdiff.mp hvR).2 huS
  have hinj : Function.Injective vec :=
    List.nodup_ofFn.mp (by simpa [vec, List.ofFn_succ] using hnd13)
  let eqv : Fin 13 ≃ V := Equiv.ofBijective vec
    ((Fintype.bijective_iff_injective_and_card vec).mpr ⟨hinj, by simp [hcard]⟩)
  have hfwd : ∀ i j : Fin 13, graphM5057.Adj i j → G.Adj (vec i) (vec j) := by
    intro i j hij
    change ([(0, 1), (0, 2), (0, 3), (0, 4), (1, 2), (1, 3), (1, 5),
      (2, 6), (2, 7), (3, 6), (3, 7), (4, 8), (4, 9), (4, 10), (5, 8), (5, 9), (5, 10),
      (6, 7), (6, 11), (7, 12), (8, 11), (8, 12), (9, 11), (9, 12), (10, 11), (10, 12)].any
        fun p ↦ (p.1 == i && p.2 == j) || (p.1 == j && p.2 == i)) = true at hij
    rw [List.any_eq_true] at hij
    rcases hij with ⟨⟨a, b⟩, hab, hmatch⟩
    simp only [Bool.or_eq_true, Bool.and_eq_true, beq_iff_eq] at hmatch
    have hab_adj : G.Adj (vec a) (vec b) := by
      simp only [List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at hab
      rcases hab with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ |
        ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
      exacts [a01, a02, a03, a0p5, a12, a13, a1p6, a2x, a2y, a3x, a3y, ha_5 a₁ ha1A, ha_5 a₂ ha2A,
        ha_5 a₃ ha3A, ha_6 a₁ ha1A, ha_6 a₂ ha2A, ha_6 a₃ ha3A, hxy_adj, hdxx.symm, hdyy.symm,
        (hA_dxy a₁ ha1A).1.symm, (hA_dxy a₁ ha1A).2.symm, (hA_dxy a₂ ha2A).1.symm,
        (hA_dxy a₂ ha2A).2.symm, (hA_dxy a₃ ha3A).1.symm, (hA_dxy a₃ ha3A).2.symm]
    rcases hmatch with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩
    exacts [hab_adj, hab_adj.symm]
  have hnbr_eq : ∀ i : Fin 13, (graphM5057.neighborFinset i).image vec = G.neighborFinset (vec i) :=
    fun i ↦ Finset.eq_of_subset_of_card_le (fun v hv ↦ by
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp hv
      exact (SimpleGraph.mem_neighborFinset _ _ _).mpr
        (hfwd i j ((SimpleGraph.mem_neighborFinset _ _ _).mp hj)))
      (by rw [Finset.card_image_of_injective _ hinj, SimpleGraph.card_neighborFinset_eq_degree,
        SimpleGraph.card_neighborFinset_eq_degree, isRegularOfDegree_graphM5057 i, hreg (vec i)])
  let iso : graphM5057 ≃g G :=
    { toEquiv := eqv, map_rel_iff' := fun {i j} ↦ ⟨fun h ↦ by
        have hm : vec j ∈ (graphM5057.neighborFinset i).image vec := by
          rw [hnbr_eq i, SimpleGraph.mem_neighborFinset]; exact h
        obtain ⟨j', hj', hj'_eq⟩ := Finset.mem_image.mp hm
        exact hinj hj'_eq ▸ (SimpleGraph.mem_neighborFinset _ _ _).mp hj', hfwd i j⟩ }
  exact ⟨iso.symm⟩

end Papers.arxiv_2509_26135
