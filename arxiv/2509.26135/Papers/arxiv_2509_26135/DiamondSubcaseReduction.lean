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

public import Papers.arxiv_2509_26135.DiamondCaseEliminationB
public import Papers.arxiv_2509_26135.ConnectedThirteenCases

/-!
# Diamond Subcase Reduction (Cases 3(A), 3(B), 3(C) to Case 3(D))

Eliminates Cases 3(A), 3(B), and 3(C) of the connected 13-vertex 4-regular `O_3`-free diamond
analysis (`Section III.C.2`, Table 1 of `arXiv:2509.26135v3`), leaving strictly Case 3(D):
8 pairwise distinct vertices `v₀, v₁, v₂, v₃, p₅, p₆, x, y` where `{v₀, v₁, v₂, v₃}` is a
diamond (`v₂ ≁ v₃`), `N(v₀) = {v₁, v₂, v₃, p₅}`, `N(v₁) = {v₀, v₂, v₃, p₆}`,
`N(v₂) = N(v₃) = {v₀, v₁, x, y}`, and `p₅ ≁ p₆` with `{p₅, p₆}` disjoint and non-adjacent
to `{x, y}`.

## Main declarations

* `Papers.arxiv_2509_26135.exists_diamond_case3d_of_triangle_fourRegular_card13_o3Free`

## Source correspondence

* Section III.C.2, Table 1 of `GUPB-forbidden-induced-arXiv-v2.tex`
  (`arXiv:2509.26135v3`).
-/

@[expose] public section

namespace Papers.arxiv_2509_26135

open Finset SimpleGraph

private lemma not_adj_of_nbr4 {V : Type*} {G : SimpleGraph V} {v a b c d z : V}
    (hN : ∀ w, G.Adj v w ↔ w = a ∨ w = b ∨ w = c ∨ w = d)
    (ha : z ≠ a) (hb : z ≠ b) (hc : z ≠ c) (hd : z ≠ d) : ¬ G.Adj v z := fun h ↦ by
  rcases (hN z).mp h with rfl | rfl | rfl | rfl
  exacts [ha rfl, hb rfl, hc rfl, hd rfl]

private lemma neighborFinset_eq_four_of_adj {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    {v a b c d : V} (hab : a ≠ b) (hac : a ≠ c) (had : a ≠ d) (hbc : b ≠ c) (hbd : b ≠ d)
    (hcd : c ≠ d) (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c) (hd : G.Adj v d) :
    G.neighborFinset v = {a, b, c, d} := by
  have hsub : ({a, b, c, d} : Finset V) ⊆ G.neighborFinset v := fun q hq ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rw [SimpleGraph.mem_neighborFinset]
    rcases hq with rfl | rfl | rfl | rfl
    exacts [ha, hb, hc, hd]
  have hc4 : ({a, b, c, d} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, had]),
      Finset.card_insert_of_notMem (by simp [hbc, hbd]), Finset.card_pair hcd]
  exact (Finset.eq_of_subset_of_card_le hsub
    (by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v, hc4])).symm

private lemma card_sdiff_pair_eq_two_of_four {V : Type*} [DecidableEq V]
    {S : Finset V} (hS : S.card = 4) {a b : V} (ha : a ∈ S) (hb : b ∈ S) (hab : a ≠ b) :
    ∃ u v : V, u ≠ v ∧ u ∈ S ∧ v ∈ S ∧ u ≠ a ∧ u ≠ b ∧ v ≠ a ∧ v ≠ b ∧ S = {a, b, u, v} := by
  have hsub : ({a, b} : Finset V) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
  have hc2 : (S \ {a, b}).card = 2 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hab, hS]
  obtain ⟨u, v, huv, huv_eq⟩ := Finset.card_eq_two.mp hc2
  have hu := Finset.mem_sdiff.mp (huv_eq ▸ by simp : u ∈ S \ {a, b})
  have hv := Finset.mem_sdiff.mp (huv_eq ▸ by simp : v ∈ S \ {a, b})
  have hun : u ≠ a ∧ u ≠ b := by simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hu.2
  have hvn : v ≠ a ∧ v ≠ b := by simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hv.2
  refine ⟨u, v, huv, hu.1, hv.1, hun.1, hun.2, hvn.1, hvn.2, ?_⟩
  symm; apply Finset.eq_of_subset_of_card_le
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    exacts [ha, hb, hu.1, hv.1]
  · have hc3 : ({b, u, v} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hun.2.symm, hvn.2.symm]), Finset.card_pair huv]
    rw [Finset.card_insert_of_notMem (by simp [hab, hun.1.symm, hvn.1.symm]), hc3, hS]

private lemma card_sdiff_triple_eq_one_of_four {V : Type*} [DecidableEq V]
    {S : Finset V} (hS : S.card = 4) {a b c : V}
    (ha : a ∈ S) (hb : b ∈ S) (hc : c ∈ S) (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ p : V, p ∈ S ∧ p ≠ a ∧ p ≠ b ∧ p ≠ c ∧ S = {a, b, c, p} := by
  have hsub : ({a, b, c} : Finset V) ⊆ S :=
    Finset.insert_subset_iff.mpr ⟨ha, Finset.insert_subset_iff.mpr ⟨hb,
      Finset.singleton_subset_iff.mpr hc⟩⟩
  have h3 : ({a, b, c} : Finset V).card = 3 := by
    rw [Finset.card_insert_of_notMem (by simp [hab, hac]), Finset.card_pair hbc]
  have hc1 : (S \ {a, b, c}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, h3, hS]
  obtain ⟨p, hp_eq⟩ := Finset.card_eq_one.mp hc1
  have hp := Finset.mem_sdiff.mp (hp_eq ▸ Finset.mem_singleton_self p)
  have hpn : p ≠ a ∧ p ≠ b ∧ p ≠ c := by
    simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hp.2
  refine ⟨p, hp.1, hpn.1, hpn.2.1, hpn.2.2, ?_⟩
  symm; apply Finset.eq_of_subset_of_card_le
  · intro z hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl
    exacts [ha, hb, hc, hp.1]
  · have hc3 : ({b, c, p} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [hbc, hpn.2.1.symm]), Finset.card_pair hpn.2.2.symm]
    rw [Finset.card_insert_of_notMem (by simp [hab, hac, hpn.1.symm]), hc3, hS]

private lemma exists_diamond_of_triangle_fourRegular_card13_o3Free {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 13) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) (ho3 : IsO3Free G)
    (htri : ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w) :
    ∃ v₀ v₁ v₂ v₃ : V,
      v₀ ≠ v₁ ∧ v₀ ≠ v₂ ∧ v₀ ≠ v₃ ∧ v₁ ≠ v₂ ∧ v₁ ≠ v₃ ∧ v₂ ≠ v₃ ∧
      G.Adj v₀ v₁ ∧ G.Adj v₀ v₂ ∧ G.Adj v₀ v₃ ∧ G.Adj v₁ v₂ ∧ G.Adj v₁ v₃ ∧ ¬ G.Adj v₂ v₃ := by
  classical
  by_contra hnone
  apply not_diamondFree_of_triangle_fourRegular_card13_o3Free hcard hreg ho3 htri
  intro a b hab
  by_contra hgt
  have hge : 2 ≤ (G.neighborFinset a ∩ G.neighborFinset b).card := by omega
  obtain ⟨S, hS_sub, hS_card⟩ := Finset.exists_subset_card_eq hge
  obtain ⟨c, d, hcd, hS_eq⟩ := Finset.card_eq_two.mp hS_card
  have hc_m := Finset.mem_inter.mp (hS_sub (hS_eq ▸ by simp : c ∈ S))
  have hd_m := Finset.mem_inter.mp (hS_sub (hS_eq ▸ by simp : d ∈ S))
  have hac : G.Adj a c := (SimpleGraph.mem_neighborFinset _ _ _).mp hc_m.1
  have hbc : G.Adj b c := (SimpleGraph.mem_neighborFinset _ _ _).mp hc_m.2
  have had : G.Adj a d := (SimpleGraph.mem_neighborFinset _ _ _).mp hd_m.1
  have hbd : G.Adj b d := (SimpleGraph.mem_neighborFinset _ _ _).mp hd_m.2
  have hncd : ¬ G.Adj c d := fun hcd_a ↦ diamond_no_c4 ho3 hab.ne hac.ne had.ne hbc.ne hbd.ne hcd
    hab hac had hbc hbd hcd_a
  exact hnone ⟨a, b, c, d, hab.ne, hac.ne, had.ne, hbc.ne, hbd.ne, hcd,
    hab, hac, had, hbc, hbd, hncd⟩

private lemma exists_unique_adj_of_union {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    {v a b c : V} (ha : G.Adj v a) (hb : G.Adj v b) (hc : G.Adj v c)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c) :
    ∃ p : V, p ≠ a ∧ p ≠ b ∧ p ≠ c ∧ p ≠ v ∧ G.Adj v p ∧
      ∀ z : V, G.Adj v z ↔ z = a ∨ z = b ∨ z = c ∨ z = p := by
  classical
  have hN : (G.neighborFinset v).card = 4 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v]
  obtain ⟨p, hpN, hpa, hpb, hpc, hN_eq⟩ := card_sdiff_triple_eq_one_of_four hN
    ((SimpleGraph.mem_neighborFinset _ _ _).mpr ha)
    ((SimpleGraph.mem_neighborFinset _ _ _).mpr hb)
    ((SimpleGraph.mem_neighborFinset _ _ _).mpr hc) hab hac hbc
  have hvp : G.Adj v p := (SimpleGraph.mem_neighborFinset _ _ _).mp hpN
  refine ⟨p, hpa, hpb, hpc, hvp.ne.symm, hvp, fun z ↦ ?_⟩
  rw [← SimpleGraph.mem_neighborFinset, hN_eq]
  simp only [Finset.mem_insert, Finset.mem_singleton]

private lemma component_lt_card_connected_impossible {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 13) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hconn : G.Connected) (S : Finset V) (hS : S.card < 13)
    (hs0 : S.Nonempty) (hclosed : ∀ s ∈ S, G.neighborFinset s ⊆ S) : False := by
  classical
  obtain ⟨s₀, hs₀⟩ := hs0
  have hnot : (Finset.univ \ S).Nonempty := by
    rw [← Finset.card_pos, Finset.card_sdiff_of_subset (Finset.subset_univ S),
      Finset.card_univ, hcard]
    omega
  obtain ⟨r₀, hr₀⟩ := hnot
  have hr₀S : r₀ ∉ S := (Finset.mem_sdiff.mp hr₀).2
  obtain ⟨w⟩ := hconn.preconnected s₀ r₀
  have hmem : ∀ {a b : V} (p : G.Walk a b), a ∈ S → b ∈ S := by
    intro a b p ha
    induction p with
    | nil => exact ha
    | @cons u v c huv _ ih =>
        exact ih (hclosed u ha ((SimpleGraph.mem_neighborFinset _ _ _).mpr huv))
  exact hr₀S (hmem w hs₀)

private lemma two_exit_cut_pair_impossible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) (ho3 : IsO3Free G)
    (S₇ : Finset V) (hS7 : S₇.card = 7) (hV13 : Fintype.card V = 13)
    (u v : V) (huv : u ≠ v) (huS : u ∈ S₇) (hvS : v ∈ S₇)
    (hno_rest : ∀ s ∈ S₇, s ≠ u → s ≠ v → ∀ r ∉ S₇, ¬ G.Adj s r)
    (hu_inter : (G.neighborFinset u ∩ S₇).card = 3)
    (hv_inter : (G.neighborFinset v ∩ S₇).card = 3) : False := by
  let R : Finset V := Finset.univ \ S₇
  have hR_card : R.card = 6 := by
    dsimp only [R]
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₇), Finset.card_univ, hV13, hS7]
  have hsplit : ∀ w : V, (G.neighborFinset w ∩ S₇) ∪ (G.neighborFinset w ∩ R) =
      G.neighborFinset w := fun w ↦ by
    ext z; by_cases hz : z ∈ S₇ <;> simp [R, hz]
  have hcard_R : ∀ w : V, (G.neighborFinset w ∩ S₇).card + (G.neighborFinset w ∩ R).card = 4 := by
    intro w
    have hd : Disjoint (G.neighborFinset w ∩ S₇) (G.neighborFinset w ∩ R) :=
      Finset.disjoint_left.mpr fun z h1 h2 ↦
        (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
    have htot := congrArg Finset.card (hsplit w)
    rwa [Finset.card_union_of_disjoint hd, SimpleGraph.card_neighborFinset_eq_degree, hreg w]
      at htot
  have hu_R_card : (G.neighborFinset u ∩ R).card = 1 := by have := hcard_R u; omega
  have hv_R_card : (G.neighborFinset v ∩ R).card = 1 := by have := hcard_R v; omega
  obtain ⟨s₅, hs5_eq⟩ := Finset.card_eq_one.mp hu_R_card
  obtain ⟨s₆, hs6_eq⟩ := Finset.card_eq_one.mp hv_R_card
  have hs5_m := Finset.mem_inter.mp (hs5_eq ▸ Finset.mem_singleton_self s₅)
  have hs6_m := Finset.mem_inter.mp (hs6_eq ▸ Finset.mem_singleton_self s₆)
  have hus5 : G.Adj u s₅ := (SimpleGraph.mem_neighborFinset _ _ _).mp hs5_m.1
  have hvs6 : G.Adj v s₆ := (SimpleGraph.mem_neighborFinset _ _ _).mp hs6_m.1
  have hu_only : ∀ r ∈ R, r ≠ s₅ → ¬ G.Adj u r := fun r hr hne hadj ↦
    hne (Finset.mem_singleton.mp (hs5_eq ▸ Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hr⟩))
  refine six_vertex_two_exit_impossible ho3 R hR_card u
    (fun h ↦ (Finset.mem_sdiff.mp h).2 huS) s₅ s₆ hs5_m.2 hs6_m.2 hus5 hu_only fun r hr ↦ ?_
  have hrS : r ∉ S₇ := (Finset.mem_sdiff.mp hr).2
  have hur : G.Adj u r ↔ r = s₅ :=
    ⟨fun h ↦ Finset.mem_singleton.mp (hs5_eq ▸ Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h, hr⟩), fun h ↦ h ▸ hus5⟩
  have hvr : G.Adj v r ↔ r = s₆ :=
    ⟨fun h ↦ Finset.mem_singleton.mp (hs6_eq ▸ Finset.mem_inter.mpr
      ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h, hr⟩), fun h ↦ h ▸ hvs6⟩
  have hr_S_eq : G.neighborFinset r ∩ S₇ =
      (if G.Adj u r then {u} else ∅) ∪ (if G.Adj v r then {v} else ∅) := by
    ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_union]
    refine ⟨fun ⟨hrz, hzS⟩ ↦ ?_, fun hz ↦ ?_⟩
    · by_cases hzu : z = u
      · exact Or.inl (by simp [hzu, hzu ▸ hrz.symm])
      · by_cases hzv : z = v
        · exact Or.inr (by simp [hzv, hzv ▸ hrz.symm])
        · exact absurd hrz.symm (hno_rest z hzS hzu hzv r hrS)
    · rcases hz with h | h <;> split_ifs at h with hadj
      · rw [Finset.mem_singleton] at h; exact ⟨h ▸ hadj.symm, h ▸ huS⟩
      · exact absurd h (Finset.notMem_empty z)
      · rw [Finset.mem_singleton] at h; exact ⟨h ▸ hadj.symm, h ▸ hvS⟩
      · exact absurd h (Finset.notMem_empty z)
  have hcnt : (G.neighborFinset r ∩ S₇).card =
      (if G.Adj u r then 1 else 0) + (if G.Adj v r then 1 else 0) := by
    rw [hr_S_eq]
    by_cases hau : G.Adj u r <;> by_cases hav : G.Adj v r
    · simp only [hau, hav, ite_true, Finset.singleton_union, Finset.card_pair huv]
    · simp only [hau, hav, ite_true, ite_false, Finset.union_empty, Finset.card_singleton]
    · simp only [hau, hav, ite_false, ite_true, Finset.empty_union, Finset.card_singleton]
    · simp only [hau, hav, ite_false, Finset.union_self, Finset.card_empty]
  have hcr := hcard_R r
  by_cases h56 : s₅ = s₆
  · have hadj_iff : G.Adj u r ↔ G.Adj v r := by rw [hur, hvr, h56]
    by_cases hru : r = s₅
    · have hau : G.Adj u r := hur.mpr hru
      have hav : G.Adj v r := hadj_iff.mp hau
      simp only [hau, hav, ite_true] at hcnt
      simp only [h56, hru, ite_true]; omega
    · have hau : ¬ G.Adj u r := fun h ↦ hru (hur.mp h)
      have hav : ¬ G.Adj v r := fun h ↦ hau (hadj_iff.mpr h)
      have hru' : r ≠ s₆ := fun h ↦ hru (h.trans h56.symm)
      simp only [hau, hav, ite_false] at hcnt
      simp only [h56, hru', ite_true, ite_false]; omega
  · by_cases hru : r = s₅
    · have hau : G.Adj u r := hur.mpr hru
      have hav : ¬ G.Adj v r := fun h ↦ h56 (hru.symm.trans (hvr.mp h))
      simp only [hau, hav, ite_true, ite_false] at hcnt
      simp only [h56, hru, ite_false, ite_true, true_or]; omega
    · by_cases hrv : r = s₆
      · have hav : G.Adj v r := hvr.mpr hrv
        have hau : ¬ G.Adj u r := fun h ↦ hru (hur.mp h)
        simp only [hau, hav, ite_true, ite_false] at hcnt
        simp only [h56, hrv, ite_false, ite_true, or_true]; omega
      · have hau : ¬ G.Adj u r := fun h ↦ hru (hur.mp h)
        have hav : ¬ G.Adj v r := fun h ↦ hrv (hvr.mp h)
        simp only [hau, hav, ite_false] at hcnt
        simp only [h56, hru, hrv, or_self, ite_false]; omega

private lemma case3a_impossible {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 13) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) (hconn : G.Connected) (ho3 : IsO3Free G)
    {v₀ v₁ v₂ v₃ p : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hp0 : p ≠ v₀) (hp1 : p ≠ v₁) (hp2 : p ≠ v₂) (hp3 : p ≠ v₃)
    (a01 : G.Adj v₀ v₁) (a02 : G.Adj v₀ v₂) (a03 : G.Adj v₀ v₃) (a0p : G.Adj v₀ p)
    (a12 : G.Adj v₁ v₂) (a13 : G.Adj v₁ v₃) (a1p : G.Adj v₁ p) (n23 : ¬ G.Adj v₂ v₃)
    (hN0 : ∀ z, G.Adj v₀ z ↔ z = v₁ ∨ z = v₂ ∨ z = v₃ ∨ z = p)
    (hN1 : ∀ z, G.Adj v₁ z ↔ z = v₀ ∨ z = v₂ ∨ z = v₃ ∨ z = p) : False := by
  classical
  have n2p : ¬ G.Adj v₂ p := fun h ↦
    diamond_no_c4 ho3 h01 h02 hp0.symm h12 hp1.symm hp2.symm a01 a02 a0p a12 a1p h
  have n3p : ¬ G.Adj v₃ p := fun h ↦
    diamond_no_c4 ho3 h01 h03 hp0.symm h13 hp1.symm hp3.symm a01 a03 a0p a13 a1p h
  have hN2_c : (G.neighborFinset v₂).card = 4 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v₂]
  obtain ⟨x, y, hxy, hxN2, hyN2, hx0, hx1, hy0, hy1, hN2_eq⟩ :=
    card_sdiff_pair_eq_two_of_four hN2_c
      ((SimpleGraph.mem_neighborFinset _ _ _).mpr a02.symm)
      ((SimpleGraph.mem_neighborFinset _ _ _).mpr a12.symm) h01
  have a2x : G.Adj v₂ x := (SimpleGraph.mem_neighborFinset _ _ _).mp hxN2
  have a2y : G.Adj v₂ y := (SimpleGraph.mem_neighborFinset _ _ _).mp hyN2
  have hx2 : x ≠ v₂ := a2x.ne.symm; have hx3 : x ≠ v₃ := fun h ↦ n23 (h ▸ a2x)
  have hxp : x ≠ p := fun h ↦ n2p (h ▸ a2x)
  have hy2 : y ≠ v₂ := a2y.ne.symm; have hy3 : y ≠ v₃ := fun h ↦ n23 (h ▸ a2y)
  have hyp : y ≠ p := fun h ↦ n2p (h ▸ a2y)
  have n0x := not_adj_of_nbr4 hN0 hx1 hx2 hx3 hxp
  have n0y := not_adj_of_nbr4 hN0 hy1 hy2 hy3 hyp
  have n1x := not_adj_of_nbr4 hN1 hx0 hx2 hx3 hxp
  have n1y := not_adj_of_nbr4 hN1 hy0 hy2 hy3 hyp
  have a3x : G.Adj v₃ x := by
    by_contra h
    exact diamond_no_kite ho3 h01 h02 h03 hx0.symm h12 h13 hx1.symm h23 hx2.symm hx3.symm
      a01 a02 a03 a12 a13 a2x n23 n0x n1x h
  have a3y : G.Adj v₃ y := by
    by_contra h
    exact diamond_no_kite ho3 h01 h02 h03 hy0.symm h12 h13 hy1.symm h23 hy2.symm hy3.symm
      a01 a02 a03 a12 a13 a2y n23 n0y n1y h
  have apx : G.Adj p x := by
    by_contra h
    exact diamond_no_kite ho3 h01 h02 hp0.symm hx0.symm h12 hp1.symm hx1.symm hp2.symm hx2.symm
      hxp.symm a01 a02 a0p a12 a1p a2x n2p n0x n1x h
  have apy : G.Adj p y := by
    by_contra h
    exact diamond_no_kite ho3 h01 h02 hp0.symm hy0.symm h12 hp1.symm hy1.symm hp2.symm hy2.symm
      hyp.symm a01 a02 a0p a12 a1p a2y n2p n0y n1y h
  have hN3_eq : G.neighborFinset v₃ = {v₀, v₁, x, y} := neighborFinset_eq_four_of_adj hreg h01
    hx0.symm hy0.symm hx1.symm hy1.symm hxy a03.symm a13.symm a3x a3y
  have hNp_eq : G.neighborFinset p = {v₀, v₁, x, y} := neighborFinset_eq_four_of_adj hreg h01
    hx0.symm hy0.symm hx1.symm hy1.symm hxy a0p.symm a1p.symm apx apy
  let S : Finset V := {v₀, v₁, v₂, v₃, p, x, y}
  have hS_card : S.card = 7 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03, hp0.symm, hx0.symm, hy0.symm]),
      Finset.card_insert_of_notMem (by simp [h12, h13, hp1.symm, hx1.symm, hy1.symm]),
      Finset.card_insert_of_notMem (by simp [h23, hp2.symm, hx2.symm, hy2.symm]),
      Finset.card_insert_of_notMem (by simp [hp3.symm, hx3.symm, hy3.symm]),
      Finset.card_insert_of_notMem (by simp [hxp.symm, hyp.symm]), Finset.card_pair hxy]
  have hsub4 (w : V) (hN : G.neighborFinset w = {v₀, v₁, x, y}) : G.neighborFinset w ⊆ S := by
    intro z hz; rw [hN] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl | rfl <;> simp [S]
  have hN0_sub : G.neighborFinset v₀ ⊆ S := fun z hz ↦ by
    rcases (hN0 z).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hz) with rfl | rfl | rfl | rfl <;>
      simp [S]
  have hN1_sub : G.neighborFinset v₁ ⊆ S := fun z hz ↦ by
    rcases (hN1 z).mp ((SimpleGraph.mem_neighborFinset _ _ _).mp hz) with rfl | rfl | rfl | rfl <;>
      simp [S]
  have hN2_sub := hsub4 v₂ hN2_eq; have hN3_sub := hsub4 v₃ hN3_eq
  have hNp_sub := hsub4 p hNp_eq
  by_cases hxy_adj : G.Adj x y
  · have hx_sub : G.neighborFinset x ⊆ S := by
      have hx_eq := neighborFinset_eq_four_of_adj hreg h23 hp2.symm hy2.symm hp3.symm hy3.symm
        hyp.symm a2x.symm a3x.symm apx.symm hxy_adj
      intro z hz; rw [hx_eq] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> simp [S]
    have hy_sub : G.neighborFinset y ⊆ S := by
      have hy_eq := neighborFinset_eq_four_of_adj hreg h23 hp2.symm hx2.symm hp3.symm hx3.symm
        hxp.symm a2y.symm a3y.symm apy.symm hxy_adj.symm
      intro z hz; rw [hy_eq] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl | rfl <;> simp [S]
    refine component_lt_card_connected_impossible hcard hconn S (by omega) ⟨v₀, by simp [S]⟩
      fun s hs ↦ ?_
    simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    exacts [hN0_sub, hN1_sub, hN2_sub, hN3_sub, hNp_sub, hx_sub, hy_sub]
  · have hno_rest : ∀ s ∈ S, s ≠ x → s ≠ y → ∀ r ∉ S, ¬ G.Adj s r := fun s hs hnx hny r hr hadj ↦ by
      have hrS : r ∈ S := by
        simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
        rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact hN0_sub ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj)
        · exact hN1_sub ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj)
        · exact hN2_sub ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj)
        · exact hN3_sub ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj)
        · exact hNp_sub ((SimpleGraph.mem_neighborFinset _ _ _).mpr hadj)
        · exact absurd rfl hnx
        · exact absurd rfl hny
      exact hr hrS
    have hx_eq : G.neighborFinset x ∩ S = {v₂, v₃, p} := by
      ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun ⟨hzx, hzS⟩ ↦ ?_, fun h ↦ ?_⟩
      · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hzS
        rcases hzS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hzx.symm n0x
        · exact absurd hzx.symm n1x
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hzx (G.loopless.irrefl z)
        · exact absurd hzx hxy_adj
      · rcases h with rfl | rfl | rfl
        exacts [⟨a2x.symm, by simp [S]⟩, ⟨a3x.symm, by simp [S]⟩, ⟨apx.symm, by simp [S]⟩]
    have hy_eq : G.neighborFinset y ∩ S = {v₂, v₃, p} := by
      ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun ⟨hzy, hzS⟩ ↦ ?_, fun h ↦ ?_⟩
      · simp only [S, Finset.mem_insert, Finset.mem_singleton] at hzS
        rcases hzS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hzy.symm n0y
        · exact absurd hzy.symm n1y
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr rfl)
        · exact absurd hzy.symm hxy_adj
        · exact absurd hzy (G.loopless.irrefl z)
      · rcases h with rfl | rfl | rfl
        exacts [⟨a2y.symm, by simp [S]⟩, ⟨a3y.symm, by simp [S]⟩, ⟨apy.symm, by simp [S]⟩]
    have hc3 : ({v₂, v₃, p} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [h23, hp2.symm]), Finset.card_pair hp3.symm]
    exact two_exit_cut_pair_impossible hreg ho3 S hS_card hcard x y hxy
      (by simp [S]) (by simp [S]) hno_rest (by rw [hx_eq, hc3]) (by rw [hy_eq, hc3])

private lemma diamond_outside_adj_iff {V : Type*} {G : SimpleGraph V} (ho3 : IsO3Free G)
    {v₀ v₁ v₂ v₃ p₅ p₆ z : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (hz0 : z ≠ v₀) (hz1 : z ≠ v₁) (hz2 : z ≠ v₂) (hz3 : z ≠ v₃)
    (a01 : G.Adj v₀ v₁) (a02 : G.Adj v₀ v₂) (a03 : G.Adj v₀ v₃)
    (a12 : G.Adj v₁ v₂) (a13 : G.Adj v₁ v₃) (n23 : ¬ G.Adj v₂ v₃)
    (hN0 : ∀ w, G.Adj v₀ w ↔ w = v₁ ∨ w = v₂ ∨ w = v₃ ∨ w = p₅)
    (hN1 : ∀ w, G.Adj v₁ w ↔ w = v₀ ∨ w = v₂ ∨ w = v₃ ∨ w = p₆)
    (hz5 : z ≠ p₅) (hz6 : z ≠ p₆) : G.Adj v₂ z ↔ G.Adj v₃ z := by
  have n0z := not_adj_of_nbr4 hN0 hz1 hz2 hz3 hz5
  have n1z := not_adj_of_nbr4 hN1 hz0 hz2 hz3 hz6
  refine ⟨fun h2z ↦ ?_, fun h3z ↦ ?_⟩
  · by_contra h3z
    exact diamond_no_kite ho3 h01 h02 h03 hz0.symm h12 h13 hz1.symm h23 hz2.symm hz3.symm
      a01 a02 a03 a12 a13 h2z n23 n0z n1z h3z
  · by_contra h2z
    exact diamond_no_kite ho3 h01 h03 h02 hz0.symm h13 h12 hz1.symm h23.symm hz3.symm hz2.symm
      a01 a03 a02 a13 a12 h3z (fun h ↦ n23 h.symm) n0z n1z h2z

private lemma not_adj_both_p_of_diamond {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 13) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) (hconn : G.Connected) (ho3 : IsO3Free G)
    {v₀ v₁ v₂ v₃ p₅ p₆ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (h50 : p₅ ≠ v₀) (h51 : p₅ ≠ v₁) (h52 : p₅ ≠ v₂) (h53 : p₅ ≠ v₃)
    (h60 : p₆ ≠ v₀) (h61 : p₆ ≠ v₁) (h62 : p₆ ≠ v₂) (h63 : p₆ ≠ v₃) (h56 : p₅ ≠ p₆)
    (a01 : G.Adj v₀ v₁) (a02 : G.Adj v₀ v₂) (a03 : G.Adj v₀ v₃) (a05 : G.Adj v₀ p₅)
    (a12 : G.Adj v₁ v₂) (a13 : G.Adj v₁ v₃) (a16 : G.Adj v₁ p₆) (n23 : ¬ G.Adj v₂ v₃)
    (hN0 : ∀ w, G.Adj v₀ w ↔ w = v₁ ∨ w = v₂ ∨ w = v₃ ∨ w = p₅)
    (hN1 : ∀ w, G.Adj v₁ w ↔ w = v₀ ∨ w = v₂ ∨ w = v₃ ∨ w = p₆)
    (a52 : G.Adj p₅ v₂) (a62 : G.Adj p₆ v₂) : False := by
  classical
  have n06 := not_adj_of_nbr4 hN0 h61 h62 h63 h56.symm
  have n15 := not_adj_of_nbr4 hN1 h50 h52 h53 h56
  let S : Finset V := {v₀, v₁, v₂, v₃, p₅, p₆}
  have hS_c : S.card = 6 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03, h50.symm, h60.symm]),
      Finset.card_insert_of_notMem (by simp [h12, h13, h51.symm, h61.symm]),
      Finset.card_insert_of_notMem (by simp [h23, h52.symm, h62.symm]),
      Finset.card_insert_of_notMem (by simp [h53.symm, h63.symm]), Finset.card_pair h56]
  have hN2_eq := neighborFinset_eq_four_of_adj hreg h01 h50.symm h60.symm h51.symm h61.symm h56
    a02.symm a12.symm a52.symm a62.symm
  refine component_lt_card_connected_impossible hcard hconn S (by omega) ⟨v₀, by simp [S]⟩
    fun s hs z hz ↦ ?_
  have hs_adj := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
  by_contra hzS
  have hzne : z ≠ v₀ ∧ z ≠ v₁ ∧ z ≠ v₂ ∧ z ≠ v₃ ∧ z ≠ p₅ ∧ z ≠ p₆ := by
    simpa [S, Finset.mem_insert, Finset.mem_singleton, not_or] using hzS
  have nz0 : ¬ G.Adj z v₀ := fun h ↦ not_adj_of_nbr4 hN0 hzne.2.1 hzne.2.2.1 hzne.2.2.2.1
    hzne.2.2.2.2.1 h.symm
  have nz1 : ¬ G.Adj z v₁ := fun h ↦ not_adj_of_nbr4 hN1 hzne.1 hzne.2.2.1 hzne.2.2.2.1
    hzne.2.2.2.2.2 h.symm
  have nz2 : ¬ G.Adj z v₂ := fun h ↦ by
    have hm : z ∈ ({v₀, v₁, p₅, p₆} : Finset V) :=
      hN2_eq ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr h.symm
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    exacts [hzne.1 rfl, hzne.2.1 rfl, hzne.2.2.2.2.1 rfl, hzne.2.2.2.2.2 rfl]
  have nz3 : ¬ G.Adj z v₃ := fun h ↦
    nz2 ((diamond_outside_adj_iff ho3 h01 h02 h03 h12 h13 h23 hzne.1 hzne.2.1 hzne.2.2.1
      hzne.2.2.2.1 a01 a02 a03 a12 a13 n23 hN0 hN1 hzne.2.2.2.2.1 hzne.2.2.2.2.2).mpr h.symm).symm
  have nz5 : ¬ G.Adj z p₅ := fun h ↦
    diamond_no_kite ho3 h02 h50.symm h01 hzne.1.symm h52.symm h12.symm hzne.2.2.1.symm h51
      hzne.2.2.2.2.1.symm hzne.2.1.symm a02 a05 a01 a52.symm a12.symm h.symm (fun q ↦ n15 q.symm)
      (fun q ↦ nz0 q.symm) (fun q ↦ nz2 q.symm) (fun q ↦ nz1 q.symm)
  have nz6 : ¬ G.Adj z p₆ := fun h ↦
    diamond_no_kite ho3 h12 h61.symm h01.symm hzne.2.1.symm h62.symm h02.symm hzne.2.2.1.symm h60
      hzne.2.2.2.2.2.symm hzne.1.symm a12 a16 a01.symm a62.symm a02.symm h.symm (fun q ↦ n06 q.symm)
      (fun q ↦ nz1 q.symm) (fun q ↦ nz2 q.symm) (fun q ↦ nz0 q.symm)
  simp only [S, Finset.mem_insert, Finset.mem_singleton] at hs
  rcases hs with rfl | rfl | rfl | rfl | rfl | rfl
  exacts [nz0 hs_adj.symm, nz1 hs_adj.symm, nz2 hs_adj.symm,
    nz3 hs_adj.symm, nz5 hs_adj.symm, nz6 hs_adj.symm]

private lemma kill_p5_p6_asym_nonadj {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 13) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) (hconn : G.Connected) (ho3 : IsO3Free G)
    {v₀ v₁ v₂ v₃ p₅ p₆ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (h50 : p₅ ≠ v₀) (h51 : p₅ ≠ v₁) (h52 : p₅ ≠ v₂) (h53 : p₅ ≠ v₃)
    (h60 : p₆ ≠ v₀) (h61 : p₆ ≠ v₁) (h62 : p₆ ≠ v₂) (h63 : p₆ ≠ v₃) (h56 : p₅ ≠ p₆)
    (a01 : G.Adj v₀ v₁) (a02 : G.Adj v₀ v₂) (a03 : G.Adj v₀ v₃) (a05 : G.Adj v₀ p₅)
    (a12 : G.Adj v₁ v₂) (a13 : G.Adj v₁ v₃) (a16 : G.Adj v₁ p₆) (n23 : ¬ G.Adj v₂ v₃)
    (hN0 : ∀ w, G.Adj v₀ w ↔ w = v₁ ∨ w = v₂ ∨ w = v₃ ∨ w = p₅)
    (hN1 : ∀ w, G.Adj v₁ w ↔ w = v₀ ∨ w = v₂ ∨ w = v₃ ∨ w = p₆)
    (n56 : ¬ G.Adj p₅ p₆) (a52 : G.Adj p₅ v₂) : False := by
  have n06 := not_adj_of_nbr4 hN0 h61 h62 h63 h56.symm
  have n15 := not_adj_of_nbr4 hN1 h50 h52 h53 h56
  by_cases a62 : G.Adj p₆ v₂
  · exact not_adj_both_p_of_diamond hcard hreg hconn ho3 h01 h02 h03 h12 h13 h23
      h50 h51 h52 h53 h60 h61 h62 h63 h56 a01 a02 a03 a05 a12 a13 a16 n23 hN0 hN1 a52 a62
  · exact diamond_no_kite ho3 h02.symm h12.symm h52.symm h62.symm h01 h50.symm h60.symm h51.symm
      h61.symm h56 a02.symm a12.symm a52.symm a01 a05 a16 n15 (fun q ↦ a62 q.symm) n06 n56

private lemma kill_case3b_oriented {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 13) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) (ho3 : IsO3Free G)
    {v₀ v₁ v₂ v₃ p₅ p₆ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (h50 : p₅ ≠ v₀) (h51 : p₅ ≠ v₁) (h52 : p₅ ≠ v₂) (h53 : p₅ ≠ v₃)
    (h60 : p₆ ≠ v₀) (h61 : p₆ ≠ v₁) (h62 : p₆ ≠ v₂) (h63 : p₆ ≠ v₃) (h56 : p₅ ≠ p₆)
    (a01 : G.Adj v₀ v₁) (a02 : G.Adj v₀ v₂) (a03 : G.Adj v₀ v₃) (a05 : G.Adj v₀ p₅)
    (a12 : G.Adj v₁ v₂) (a13 : G.Adj v₁ v₃) (a16 : G.Adj v₁ p₆) (n23 : ¬ G.Adj v₂ v₃)
    (hN0 : ∀ w, G.Adj v₀ w ↔ w = v₁ ∨ w = v₂ ∨ w = v₃ ∨ w = p₅)
    (hN1 : ∀ w, G.Adj v₁ w ↔ w = v₀ ∨ w = v₂ ∨ w = v₃ ∨ w = p₆)
    (a56 : G.Adj p₅ p₆) (a62 : G.Adj p₆ v₂) (a63 : G.Adj p₆ v₃)
    (n52 : ¬ G.Adj p₅ v₂) (n53 : ¬ G.Adj p₅ v₃) : False := by
  classical
  have n06 := not_adj_of_nbr4 hN0 h61 h62 h63 h56.symm
  have n15 := not_adj_of_nbr4 hN1 h50 h52 h53 h56
  have hNp6_eq := neighborFinset_eq_four_of_adj hreg h12 h13 h51.symm h23 h52.symm h53.symm
    a16.symm a62 a63 a56.symm
  have hN2_c : (G.neighborFinset v₂).card = 4 := by
    rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v₂]
  obtain ⟨y, hyN2, hy0, hy1, hy6, hN2_eq⟩ := card_sdiff_triple_eq_one_of_four hN2_c
    ((SimpleGraph.mem_neighborFinset _ _ _).mpr a02.symm)
    ((SimpleGraph.mem_neighborFinset _ _ _).mpr a12.symm)
    ((SimpleGraph.mem_neighborFinset _ _ _).mpr a62.symm) h01 h60.symm h61.symm
  have a2y : G.Adj v₂ y := (SimpleGraph.mem_neighborFinset _ _ _).mp hyN2
  have hy2 : y ≠ v₂ := a2y.ne.symm; have hy3 : y ≠ v₃ := fun h ↦ n23 (h ▸ a2y)
  have hy5 : y ≠ p₅ := fun h ↦ n52 (h ▸ a2y.symm)
  have n0y := not_adj_of_nbr4 hN0 hy1 hy2 hy3 hy5
  have n1y := not_adj_of_nbr4 hN1 hy0 hy2 hy3 hy6
  have n6y : ¬ G.Adj p₆ y := fun h ↦ by
    have hm : y ∈ ({v₁, v₂, v₃, p₅} : Finset V) :=
      hNp6_eq ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm
    rcases hm with rfl | rfl | rfl | rfl
    exacts [hy1 rfl, hy2 rfl, hy3 rfl, hy5 rfl]
  have a3y : G.Adj v₃ y :=
    (diamond_outside_adj_iff ho3 h01 h02 h03 h12 h13 h23 hy0 hy1 hy2 hy3
      a01 a02 a03 a12 a13 n23 hN0 hN1 hy5 hy6).mp a2y
  have hN3_eq := neighborFinset_eq_four_of_adj hreg h01 h60.symm hy0.symm h61.symm hy1.symm
    hy6.symm a03.symm a13.symm a63.symm a3y
  let S₇ : Finset V := {v₀, v₁, v₂, v₃, p₅, p₆, y}
  have hS7_card : S₇.card = 7 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03, h50.symm, h60.symm, hy0.symm]),
      Finset.card_insert_of_notMem (by simp [h12, h13, h51.symm, h61.symm, hy1.symm]),
      Finset.card_insert_of_notMem (by simp [h23, h52.symm, h62.symm, hy2.symm]),
      Finset.card_insert_of_notMem (by simp [h53.symm, h63.symm, hy3.symm]),
      Finset.card_insert_of_notMem (by simp [h56, hy5.symm]), Finset.card_pair hy6.symm]
  let R : Finset V := Finset.univ \ S₇
  have hR_card : R.card = 6 := by
    dsimp only [R]; rw [Finset.card_sdiff_of_subset (Finset.subset_univ S₇),
      Finset.card_univ, hcard, hS7_card]
  have hS7_nR : ∀ s ∈ ({v₀, v₁, v₂, v₃, p₆} : Finset V), ∀ r ∈ R, ¬ G.Adj s r := by
    intro s hs r hr hadj
    refine (Finset.mem_sdiff.mp hr).2 ?_
    simp only [Finset.mem_insert, Finset.mem_singleton] at hs
    rcases hs with rfl | rfl | rfl | rfl | rfl
    · rcases (hN0 r).mp hadj with rfl | rfl | rfl | rfl <;> simp [S₇]
    · rcases (hN1 r).mp hadj with rfl | rfl | rfl | rfl <;> simp [S₇]
    · have : r ∈ ({v₀, v₁, p₆, y} : Finset V) :=
        hN2_eq ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl <;> simp [S₇]
    · have : r ∈ ({v₀, v₁, p₆, y} : Finset V) :=
        hN3_eq ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl <;> simp [S₇]
    · have : r ∈ ({v₁, v₂, v₃, p₅} : Finset V) :=
        hNp6_eq ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr hadj
      simp only [Finset.mem_insert, Finset.mem_singleton] at this
      rcases this with rfl | rfl | rfl | rfl <;> simp [S₇]
  have hno_p5y : ∀ s ∈ S₇, s ≠ p₅ → s ≠ y → ∀ r ∉ S₇, ¬ G.Adj s r := by
    intro s hs h5 hys r hr
    refine hS7_nR s ?_ r (Finset.mem_sdiff.mpr ⟨Finset.mem_univ r, hr⟩)
    simp only [S₇, Finset.mem_insert, Finset.mem_singleton] at hs
    simp only [Finset.mem_insert, Finset.mem_singleton]
    rcases hs with rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact absurd rfl h5
    · exact Or.inr (Or.inr (Or.inr (Or.inr rfl)))
    · exact absurd rfl hys
  have hp5_inter : ∀ hp5y : ¬ G.Adj p₅ y, (G.neighborFinset p₅ ∩ S₇).card = 2 := fun hp5y ↦ by
    have hp5_S_eq : G.neighborFinset p₅ ∩ S₇ = {v₀, p₆} := by
      ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun ⟨hz5, hzS⟩ ↦ ?_, fun h ↦ ?_⟩
      · simp only [S₇, Finset.mem_insert, Finset.mem_singleton] at hzS
        rcases hzS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact absurd hz5.symm n15
        · exact absurd hz5 n52
        · exact absurd hz5 n53
        · exact absurd hz5 (G.loopless.irrefl z)
        · exact Or.inr rfl
        · exact absurd hz5 hp5y
      · rcases h with rfl | rfl
        exacts [⟨a05.symm, by simp [S₇]⟩, ⟨a56, by simp [S₇]⟩]
    rw [hp5_S_eq, Finset.card_pair h60.symm]
  have hy_inter : ∀ hp5y : ¬ G.Adj p₅ y, (G.neighborFinset y ∩ S₇).card = 2 := fun hp5y ↦ by
    have hy_S_eq : G.neighborFinset y ∩ S₇ = {v₂, v₃} := by
      ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
        Finset.mem_singleton]
      refine ⟨fun ⟨hzy, hzS⟩ ↦ ?_, fun h ↦ ?_⟩
      · simp only [S₇, Finset.mem_insert, Finset.mem_singleton] at hzS
        rcases hzS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hzy.symm n0y
        · exact absurd hzy.symm n1y
        · exact Or.inl rfl
        · exact Or.inr rfl
        · exact absurd hzy.symm hp5y
        · exact absurd hzy.symm n6y
        · exact absurd hzy (G.loopless.irrefl z)
      · rcases h with rfl | rfl
        exacts [⟨a2y.symm, by simp [S₇]⟩, ⟨a3y.symm, by simp [S₇]⟩]
    rw [hy_S_eq, Finset.card_pair h23]
  by_cases hp5y : G.Adj p₅ y
  · exact two_exit_cut_pair_impossible hreg ho3 S₇ hS7_card hcard p₅ y hy5.symm
      (by simp [S₇]) (by simp [S₇]) hno_p5y
      (by have hp5_S_eq : G.neighborFinset p₅ ∩ S₇ = {v₀, p₆, y} := by
            ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
              Finset.mem_singleton]
            refine ⟨fun ⟨hz5, hzS⟩ ↦ ?_, fun h ↦ ?_⟩
            · simp only [S₇, Finset.mem_insert, Finset.mem_singleton] at hzS
              rcases hzS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact Or.inl rfl
              · exact absurd hz5.symm n15
              · exact absurd hz5 n52
              · exact absurd hz5 n53
              · exact absurd hz5 (G.loopless.irrefl z)
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
            · rcases h with rfl | rfl | rfl
              exacts [⟨a05.symm, by simp [S₇]⟩, ⟨a56, by simp [S₇]⟩, ⟨hp5y, by simp [S₇]⟩]
          rw [hp5_S_eq, Finset.card_insert_of_notMem (by simp [h60.symm, hy0.symm]),
            Finset.card_pair hy6.symm])
      (by have hy_S_eq : G.neighborFinset y ∩ S₇ = {v₂, v₃, p₅} := by
            ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
              Finset.mem_singleton]
            refine ⟨fun ⟨hzy, hzS⟩ ↦ ?_, fun h ↦ ?_⟩
            · simp only [S₇, Finset.mem_insert, Finset.mem_singleton] at hzS
              rcases hzS with rfl | rfl | rfl | rfl | rfl | rfl | rfl
              · exact absurd hzy.symm n0y
              · exact absurd hzy.symm n1y
              · exact Or.inl rfl
              · exact Or.inr (Or.inl rfl)
              · exact Or.inr (Or.inr rfl)
              · exact absurd hzy.symm n6y
              · exact absurd hzy (G.loopless.irrefl z)
            · rcases h with rfl | rfl | rfl
              exacts [⟨a2y.symm, by simp [S₇]⟩, ⟨a3y.symm, by simp [S₇]⟩,
                ⟨hp5y.symm, by simp [S₇]⟩]
          rw [hy_S_eq, Finset.card_insert_of_notMem (by simp [h23, h52.symm]),
            Finset.card_pair h53.symm])
  · have hsplit_union : ∀ w : V, (G.neighborFinset w ∩ S₇) ∪ (G.neighborFinset w ∩ R) =
        G.neighborFinset w := fun w ↦ by
      ext z; by_cases hzS : z ∈ S₇ <;> simp [R, hzS]
    have hcard_R : ∀ w : V, (G.neighborFinset w ∩ S₇).card + (G.neighborFinset w ∩ R).card = 4 :=
      fun w ↦ by
        have hd : Disjoint (G.neighborFinset w ∩ S₇) (G.neighborFinset w ∩ R) :=
          Finset.disjoint_left.mpr fun z h1 h2 ↦
            (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
        have htot := congrArg Finset.card (hsplit_union w)
        rwa [Finset.card_union_of_disjoint hd, SimpleGraph.card_neighborFinset_eq_degree, hreg w]
          at htot
    have hp5_R_card : (G.neighborFinset p₅ ∩ R).card = 2 := by
      have := hcard_R p₅; have := hp5_inter hp5y; omega
    have hy_R_card : (G.neighborFinset y ∩ R).card = 2 := by
      have := hcard_R y; have := hy_inter hp5y; omega
    have hdeg_R_all : ∀ r ∈ R, (G.neighborFinset r ∩ R).card =
        4 - (if G.Adj p₅ r then 1 else 0) - (if G.Adj y r then 1 else 0) := by
      intro r hr
      have hrS : G.neighborFinset r ∩ S₇ =
          (if G.Adj p₅ r then {p₅} else ∅) ∪ (if G.Adj y r then {y} else ∅) := by
        ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_union]
        refine ⟨fun ⟨hrz, hzS⟩ ↦ ?_, fun hz ↦ ?_⟩
        · have hzS' := hzS
          simp only [S₇, Finset.mem_insert, Finset.mem_singleton] at hzS'
          rcases hzS' with h | h | h | h | h | h | h
          · exact absurd (h ▸ hrz.symm) (hS7_nR v₀ (by simp) r hr)
          · exact absurd (h ▸ hrz.symm) (hS7_nR v₁ (by simp) r hr)
          · exact absurd (h ▸ hrz.symm) (hS7_nR v₂ (by simp) r hr)
          · exact absurd (h ▸ hrz.symm) (hS7_nR v₃ (by simp) r hr)
          · exact Or.inl (by simp [h, h ▸ hrz.symm])
          · exact absurd (h ▸ hrz.symm) (hS7_nR p₆ (by simp) r hr)
          · exact Or.inr (by simp [h, h ▸ hrz.symm])
        · rcases hz with h | h <;> split_ifs at h with hadj
          · rw [Finset.mem_singleton] at h; exact ⟨h ▸ hadj.symm, by simp [h, S₇]⟩
          · exact absurd h (Finset.notMem_empty z)
          · rw [Finset.mem_singleton] at h; exact ⟨h ▸ hadj.symm, by simp [h, S₇]⟩
          · exact absurd h (Finset.notMem_empty z)
      have hcnt : (G.neighborFinset r ∩ S₇).card =
          (if G.Adj p₅ r then 1 else 0) + (if G.Adj y r then 1 else 0) := by
        rw [hrS]
        by_cases h5 : G.Adj p₅ r <;> by_cases hy : G.Adj y r
        · simp only [h5, hy, ite_true, Finset.singleton_union, Finset.card_pair hy5.symm]
        · simp only [h5, hy, ite_true, ite_false, Finset.union_empty, Finset.card_singleton]
        · simp only [h5, hy, ite_false, ite_true, Finset.empty_union, Finset.card_singleton]
        · simp only [h5, hy, ite_false, Finset.union_self, Finset.card_empty]
      have := hcard_R r; omega
    exact case3b_cut_impossible ho3 hR_card (v₁ := v₀) (v₂ := v₂) (p₆ := p₅) (y := y)
      (fun h ↦ (Finset.mem_sdiff.mp h).2 (by simp [S₇]))
      (fun h ↦ (Finset.mem_sdiff.mp h).2 (by simp [S₇]))
      (fun h ↦ (Finset.mem_sdiff.mp h).2 (by simp [S₇]))
      (fun h ↦ (Finset.mem_sdiff.mp h).2 (by simp [S₇]))
      a05 a2y (hS7_nR v₀ (by simp)) (hS7_nR v₂ (by simp)) hp5_R_card hy_R_card hdeg_R_all

private lemma case3_p5_ne_p6_no_cross {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 13) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) (hconn : G.Connected) (ho3 : IsO3Free G)
    {v₀ v₁ v₂ v₃ p₅ p₆ : V}
    (h01 : v₀ ≠ v₁) (h02 : v₀ ≠ v₂) (h03 : v₀ ≠ v₃)
    (h12 : v₁ ≠ v₂) (h13 : v₁ ≠ v₃) (h23 : v₂ ≠ v₃)
    (h50 : p₅ ≠ v₀) (h51 : p₅ ≠ v₁) (h52 : p₅ ≠ v₂) (h53 : p₅ ≠ v₃)
    (h60 : p₆ ≠ v₀) (h61 : p₆ ≠ v₁) (h62 : p₆ ≠ v₂) (h63 : p₆ ≠ v₃)
    (h56 : p₅ ≠ p₆)
    (a01 : G.Adj v₀ v₁) (a02 : G.Adj v₀ v₂) (a03 : G.Adj v₀ v₃) (a05 : G.Adj v₀ p₅)
    (a12 : G.Adj v₁ v₂) (a13 : G.Adj v₁ v₃) (a16 : G.Adj v₁ p₆) (n23 : ¬ G.Adj v₂ v₃)
    (hN0 : ∀ z, G.Adj v₀ z ↔ z = v₁ ∨ z = v₂ ∨ z = v₃ ∨ z = p₅)
    (hN1 : ∀ z, G.Adj v₁ z ↔ z = v₀ ∨ z = v₂ ∨ z = v₃ ∨ z = p₆) :
    ¬ G.Adj p₅ v₂ ∧ ¬ G.Adj p₅ v₃ ∧ ¬ G.Adj p₆ v₂ ∧ ¬ G.Adj p₆ v₃ ∧ ¬ G.Adj p₅ p₆ := by
  have n06 := not_adj_of_nbr4 hN0 h61 h62 h63 h56.symm
  have n15 := not_adj_of_nbr4 hN1 h50 h52 h53 h56
  have hn56 : ¬ G.Adj p₅ p₆ := by
    intro a56
    have h2 : G.Adj p₅ v₂ ∨ G.Adj p₆ v₂ := by
      by_contra hnone; rw [not_or] at hnone
      exact diamond_no_house ho3 h01 h02 h50.symm h60.symm h12 h51.symm h61.symm h52.symm
        h62.symm h56 a01 a02 a05 a12 a16 a56 n06 n15
        (fun h ↦ hnone.1 h.symm) (fun h ↦ hnone.2 h.symm)
    have h3 : G.Adj p₅ v₃ ∨ G.Adj p₆ v₃ := by
      by_contra hnone; rw [not_or] at hnone
      exact diamond_no_house ho3 h01 h03 h50.symm h60.symm h13 h51.symm h61.symm h53.symm
        h63.symm h56 a01 a03 a05 a13 a16 a56 n06 n15
        (fun h ↦ hnone.1 h.symm) (fun h ↦ hnone.2 h.symm)
    by_cases a52 : G.Adj p₅ v₂
    · by_cases a62 : G.Adj p₆ v₂
      · exact not_adj_both_p_of_diamond hcard hreg hconn ho3 h01 h02 h03 h12 h13 h23
          h50 h51 h52 h53 h60 h61 h62 h63 h56 a01 a02 a03 a05 a12 a13 a16 n23 hN0 hN1 a52 a62
      · by_cases a53 : G.Adj p₅ v₃
        · by_cases a63 : G.Adj p₆ v₃
          · exact not_adj_both_p_of_diamond hcard hreg hconn ho3 h01 h03 h02 h13 h12 h23.symm
              h50 h51 h53 h52 h60 h61 h63 h62 h56 a01 a03 a02 a05 a13 a12 a16
              (fun h ↦ n23 h.symm)
              (fun w ↦ by simpa [or_assoc, or_left_comm, or_comm] using hN0 w)
              (fun w ↦ by simpa [or_assoc, or_left_comm, or_comm] using hN1 w) a53 a63
          · exact kill_case3b_oriented hcard hreg ho3 h01.symm h12 h13 h02 h03 h23
              h61 h60 h62 h63 h51 h50 h52 h53 h56.symm a01.symm a12 a13 a16 a02 a03 a05 n23
              hN1 hN0 a56.symm a52 a53 a62 a63
        · have a63 : G.Adj p₆ v₃ := h3.resolve_left a53
          exact diamond_no_house ho3 h50.symm h02 h03 h60.symm h52 h53 h56 h23
            h62.symm h63.symm a05 a02 a03 a52 a56 a63.symm n06 a53 n23 (fun h ↦ a62 h.symm)
    · have a62 : G.Adj p₆ v₂ := h2.resolve_left a52
      by_cases a53 : G.Adj p₅ v₃
      · by_cases a63 : G.Adj p₆ v₃
        · exact not_adj_both_p_of_diamond hcard hreg hconn ho3 h01 h03 h02 h13 h12 h23.symm
            h50 h51 h53 h52 h60 h61 h63 h62 h56 a01 a03 a02 a05 a13 a12 a16
            (fun h ↦ n23 h.symm)
            (fun w ↦ by simpa [or_assoc, or_left_comm, or_comm] using hN0 w)
            (fun w ↦ by simpa [or_assoc, or_left_comm, or_comm] using hN1 w) a53 a63
        · exact diamond_no_house ho3 h50.symm h03 h02 h60.symm h53 h52 h56 h23.symm
            h63.symm h62.symm a05 a03 a02 a53 a56 a62.symm n06 a52 (fun h ↦ n23 h.symm)
            (fun h ↦ a63 h.symm)
      · have a63 : G.Adj p₆ v₃ := h3.resolve_left a53
        exact kill_case3b_oriented hcard hreg ho3 h01 h02 h03 h12 h13 h23
          h50 h51 h52 h53 h60 h61 h62 h63 h56 a01 a02 a03 a05 a12 a13 a16 n23
          hN0 hN1 a56 a62 a63 a52 a53
  have hn52 : ¬ G.Adj p₅ v₂ := fun h ↦ kill_p5_p6_asym_nonadj hcard hreg hconn ho3
    h01 h02 h03 h12 h13 h23 h50 h51 h52 h53 h60 h61 h62 h63 h56
    a01 a02 a03 a05 a12 a13 a16 n23 hN0 hN1 hn56 h
  have hn53 : ¬ G.Adj p₅ v₃ := fun h ↦ kill_p5_p6_asym_nonadj hcard hreg hconn ho3
    h01 h03 h02 h13 h12 h23.symm h50 h51 h53 h52 h60 h61 h63 h62 h56
    a01 a03 a02 a05 a13 a12 a16 (fun q ↦ n23 q.symm)
    (fun w ↦ by simpa [or_assoc, or_left_comm, or_comm] using hN0 w)
    (fun w ↦ by simpa [or_assoc, or_left_comm, or_comm] using hN1 w) hn56 h
  have hn62 : ¬ G.Adj p₆ v₂ := fun h ↦ kill_p5_p6_asym_nonadj hcard hreg hconn ho3
    h01.symm h12 h13 h02 h03 h23 h61 h60 h62 h63 h51 h50 h52 h53 h56.symm
    a01.symm a12 a13 a16 a02 a03 a05 n23 hN1 hN0 (fun q ↦ hn56 q.symm) h
  have hn63 : ¬ G.Adj p₆ v₃ := fun h ↦ kill_p5_p6_asym_nonadj hcard hreg hconn ho3
    h01.symm h13 h12 h03 h02 h23.symm h61 h60 h63 h62 h51 h50 h53 h52 h56.symm
    a01.symm a13 a12 a16 a03 a02 a05 (fun q ↦ n23 q.symm)
    (fun w ↦ by simpa [or_assoc, or_left_comm, or_comm] using hN1 w)
    (fun w ↦ by simpa [or_assoc, or_left_comm, or_comm] using hN0 w) (fun q ↦ hn56 q.symm) h
  exact ⟨hn52, hn53, hn62, hn63, hn56⟩

/-- Reduction of every connected 13-vertex 4-regular `O_3`-free graph containing a triangle
to Case 3(D): a canonical 8-vertex configuration around the diamond `{v₀, v₁, v₂, v₃}`. -/
theorem exists_diamond_case3d_of_triangle_fourRegular_card13_o3Free {V : Type*} [Fintype V]
    (hcard : Fintype.card V = 13) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) (hconn : G.Connected) (ho3 : IsO3Free G)
    (htri : ∃ u v w : V, G.Adj u v ∧ G.Adj u w ∧ G.Adj v w) :
    ∃ v₀ v₁ v₂ v₃ p₅ p₆ x y : V,
      [v₀, v₁, v₂, v₃, p₅, p₆, x, y].Nodup ∧
      G.Adj v₀ v₁ ∧ G.Adj v₀ v₂ ∧ G.Adj v₀ v₃ ∧ G.Adj v₀ p₅ ∧
      G.Adj v₁ v₂ ∧ G.Adj v₁ v₃ ∧ G.Adj v₁ p₆ ∧
      G.Adj v₂ x ∧ G.Adj v₂ y ∧ G.Adj v₃ x ∧ G.Adj v₃ y ∧
      ¬ G.Adj v₂ v₃ ∧ ¬ G.Adj p₅ p₆ ∧
      ¬ G.Adj p₅ v₂ ∧ ¬ G.Adj p₅ v₃ ∧ ¬ G.Adj p₅ x ∧ ¬ G.Adj p₅ y ∧
      ¬ G.Adj p₆ v₂ ∧ ¬ G.Adj p₆ v₃ ∧ ¬ G.Adj p₆ x ∧ ¬ G.Adj p₆ y ∧
      (∀ z, G.Adj v₀ z ↔ z = v₁ ∨ z = v₂ ∨ z = v₃ ∨ z = p₅) ∧
      (∀ z, G.Adj v₁ z ↔ z = v₀ ∨ z = v₂ ∨ z = v₃ ∨ z = p₆) ∧
      (∀ z, G.Adj v₂ z ↔ z = v₀ ∨ z = v₁ ∨ z = x ∨ z = y) ∧
      (∀ z, G.Adj v₃ z ↔ z = v₀ ∨ z = v₁ ∨ z = x ∨ z = y) := by
  classical
  obtain ⟨v₀, v₁, v₂, v₃, h01, h02, h03, h12, h13, h23, a01, a02, a03, a12, a13, n23⟩ :=
    exists_diamond_of_triangle_fourRegular_card13_o3Free hcard hreg ho3 htri
  obtain ⟨p₅, h51, h52, h53, h50, a05, hN0⟩ :=
    exists_unique_adj_of_union hreg a01 a02 a03 h12 h13 h23
  obtain ⟨p₆, h60, h62, h63, h61, a16, hN1⟩ :=
    exists_unique_adj_of_union hreg a01.symm a12 a13 h02 h03 h23
  by_cases h56 : p₅ = p₆
  · subst h56
    exact False.elim (case3a_impossible hcard hreg hconn ho3 h01 h02 h03 h12 h13 h23
      h50 h51 h52 h53 a01 a02 a03 a05 a12 a13 a16 n23 hN0 hN1)
  · have n06 := not_adj_of_nbr4 hN0 h61 h62 h63 (Ne.symm h56)
    have n15 := not_adj_of_nbr4 hN1 h50 h52 h53 h56
    obtain ⟨hn52, hn53, hn62, hn63, hn56⟩ := case3_p5_ne_p6_no_cross hcard hreg hconn ho3
      h01 h02 h03 h12 h13 h23 h50 h51 h52 h53 h60 h61 h62 h63 h56
      a01 a02 a03 a05 a12 a13 a16 n23 hN0 hN1
    have hN2_c : (G.neighborFinset v₂).card = 4 := by
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg v₂]
    obtain ⟨x, y, hxy, hxN2, hyN2, hx0, hx1, hy0, hy1, hN2_fin⟩ :=
      card_sdiff_pair_eq_two_of_four hN2_c
        ((SimpleGraph.mem_neighborFinset _ _ _).mpr a02.symm)
        ((SimpleGraph.mem_neighborFinset _ _ _).mpr a12.symm) h01
    have a2x : G.Adj v₂ x := (SimpleGraph.mem_neighborFinset _ _ _).mp hxN2
    have a2y : G.Adj v₂ y := (SimpleGraph.mem_neighborFinset _ _ _).mp hyN2
    have hx2 : x ≠ v₂ := a2x.ne.symm; have hx3 : x ≠ v₃ := fun h ↦ n23 (h ▸ a2x)
    have hx5 : x ≠ p₅ := fun h ↦ hn52 (h ▸ a2x.symm)
    have hx6 : x ≠ p₆ := fun h ↦ hn62 (h ▸ a2x.symm)
    have hy2 : y ≠ v₂ := a2y.ne.symm; have hy3 : y ≠ v₃ := fun h ↦ n23 (h ▸ a2y)
    have hy5 : y ≠ p₅ := fun h ↦ hn52 (h ▸ a2y.symm)
    have hy6 : y ≠ p₆ := fun h ↦ hn62 (h ▸ a2y.symm)
    have a3x : G.Adj v₃ x :=
      (diamond_outside_adj_iff ho3 h01 h02 h03 h12 h13 h23 hx0 hx1 hx2 hx3
        a01 a02 a03 a12 a13 n23 hN0 hN1 hx5 hx6).mp a2x
    have a3y : G.Adj v₃ y :=
      (diamond_outside_adj_iff ho3 h01 h02 h03 h12 h13 h23 hy0 hy1 hy2 hy3
        a01 a02 a03 a12 a13 n23 hN0 hN1 hy5 hy6).mp a2y
    have n0x := not_adj_of_nbr4 hN0 hx1 hx2 hx3 hx5
    have n0y := not_adj_of_nbr4 hN0 hy1 hy2 hy3 hy5
    have n1x := not_adj_of_nbr4 hN1 hx0 hx2 hx3 hx6
    have n1y := not_adj_of_nbr4 hN1 hy0 hy2 hy3 hy6
    have hn5x : ¬ G.Adj p₅ x := fun h ↦
      diamond_no_house ho3 h02.symm h12.symm hx2.symm h52.symm h01 hx0.symm h50.symm
        hx1.symm h51.symm hx5 a02.symm a12.symm a2x a01 a05 h.symm
        (fun q ↦ hn52 q.symm) n0x n1x n15
    have hn5y : ¬ G.Adj p₅ y := fun h ↦
      diamond_no_house ho3 h02.symm h12.symm hy2.symm h52.symm h01 hy0.symm h50.symm
        hy1.symm h51.symm hy5 a02.symm a12.symm a2y a01 a05 h.symm
        (fun q ↦ hn52 q.symm) n0y n1y n15
    have hn6x : ¬ G.Adj p₆ x := fun h ↦
      diamond_no_house ho3 h12.symm h02.symm hx2.symm h62.symm h01.symm hx1.symm h61.symm
        hx0.symm h60.symm hx6 a12.symm a02.symm a2x a01.symm a16 h.symm
        (fun q ↦ hn62 q.symm) n1x n0x n06
    have hn6y : ¬ G.Adj p₆ y := fun h ↦
      diamond_no_house ho3 h12.symm h02.symm hy2.symm h62.symm h01.symm hy1.symm h61.symm
        hy0.symm h60.symm hy6 a12.symm a02.symm a2y a01.symm a16 h.symm
        (fun q ↦ hn62 q.symm) n1y n0y n06
    have hN2 : ∀ z, G.Adj v₂ z ↔ z = v₀ ∨ z = v₁ ∨ z = x ∨ z = y := fun z ↦ by
      rw [← SimpleGraph.mem_neighborFinset, hN2_fin]
      simp only [Finset.mem_insert, Finset.mem_singleton]
    have hN3_fin := neighborFinset_eq_four_of_adj hreg h01 hx0.symm hy0.symm hx1.symm hy1.symm
      hxy a03.symm a13.symm a3x a3y
    have hN3 : ∀ z, G.Adj v₃ z ↔ z = v₀ ∨ z = v₁ ∨ z = x ∨ z = y := fun z ↦ by
      rw [← SimpleGraph.mem_neighborFinset, hN3_fin]
      simp only [Finset.mem_insert, Finset.mem_singleton]
    refine ⟨v₀, v₁, v₂, v₃, p₅, p₆, x, y, ?_, a01, a02, a03, a05, a12, a13, a16,
      a2x, a2y, a3x, a3y, n23, hn56, hn52, hn53, hn5x, hn5y, hn62, hn63, hn6x, hn6y,
      hN0, hN1, hN2, hN3⟩
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_self, and_true]
    exact ⟨⟨h01, h02, h03, h50.symm, h60.symm, hx0.symm, hy0.symm⟩,
      ⟨h12, h13, h51.symm, h61.symm, hx1.symm, hy1.symm⟩,
      ⟨h23, h52.symm, h62.symm, hx2.symm, hy2.symm⟩,
      ⟨h53.symm, h63.symm, hx3.symm, hy3.symm⟩,
      ⟨h56, hx5.symm, hy5.symm⟩,
      ⟨hx6.symm, hy6.symm⟩, hxy⟩

end Papers.arxiv_2509_26135
