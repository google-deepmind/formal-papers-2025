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

public import Papers.arxiv_2509_26135.DiamondSubcaseReduction

/-!
# Diamond Case 3(D) Step 1 (`A` and `B` Independent)

Proves `nbr_p_compl_card3` and `indep_triple_of_nbr_p`, establishing that in Case 3(D) the
three remainder neighbors `A = N(p₅) ∩ R` (and symmetrically `B = N(p₆) ∩ R`) form an
independent set.

## Main declarations

* `Papers.arxiv_2509_26135.nbr_p_compl_card3`
* `Papers.arxiv_2509_26135.indep_triple_of_nbr_p`

## Source correspondence

* Section III.C.2, Table 1, Case 3(D) of `GUPB-forbidden-induced-arXiv-v2.tex`
  (`arXiv:2509.26135v3`).
-/

@[expose] public section

namespace Papers.arxiv_2509_26135

open Finset SimpleGraph

private lemma mem_sdiff_pair_sub {V : Type*} [DecidableEq V] {R A : Finset V}
    (hsub : A ⊆ R) (hR : R.card = 5) (hA : A.card = 3) :
    ∃ d₁ d₂ : V, d₁ ∈ R ∧ d₂ ∈ R ∧ d₁ ∉ A ∧ d₂ ∉ A ∧ d₁ ≠ d₂ ∧ R \ A = {d₁, d₂} := by
  have hc : (R \ A).card = 2 := by rw [Finset.card_sdiff_of_subset hsub, hR, hA]
  obtain ⟨d₁, d₂, hd12, hd_eq⟩ := Finset.card_eq_two.mp hc
  have h1 := Finset.mem_sdiff.mp (hd_eq ▸ by simp : d₁ ∈ R \ A)
  have h2 := Finset.mem_sdiff.mp (hd_eq ▸ by simp : d₂ ∈ R \ A)
  exact ⟨d₁, d₂, h1.1, h2.1, h1.2, h2.2, hd12, hd_eq⟩

private lemma exists_third_in_triple {V : Type*} [DecidableEq V] {A : Finset V}
    (hA : A.card = 3) {a b : V} (ha : a ∈ A) (hb : b ∈ A) (hab : a ≠ b) :
    ∃ c ∈ A, c ≠ a ∧ c ≠ b ∧ A = {a, b, c} := by
  have hsub : ({a, b} : Finset V) ⊆ A :=
    Finset.insert_subset_iff.mpr ⟨ha, Finset.singleton_subset_iff.mpr hb⟩
  have hc1 : (A \ {a, b}).card = 1 := by
    rw [Finset.card_sdiff_of_subset hsub, Finset.card_pair hab, hA]
  obtain ⟨c, hc_eq⟩ := Finset.card_eq_one.mp hc1
  have hc := Finset.mem_sdiff.mp (hc_eq ▸ Finset.mem_singleton_self c)
  have hcn : c ≠ a ∧ c ≠ b := by
    simpa [Finset.mem_insert, Finset.mem_singleton, not_or] using hc.2
  refine ⟨c, hc.1, hcn.1, hcn.2, ?_⟩
  symm; apply Finset.eq_of_subset_of_card_le
  · intro z hz; simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    exacts [ha, hb, hc.1]
  · rw [Finset.card_insert_of_notMem (by simp [hab, hcn.1.symm]),
      Finset.card_pair hcn.2.symm, hA]

private lemma sum_inter_card_comm {V : Type*} [Fintype V] [DecidableEq V]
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

/-- In Case 3(D), `p₅` has exactly 3 neighbors in the 5-vertex remainder `R = univ \ S₈`. -/
theorem nbr_p_compl_card3 {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    {v₀ v₁ p₅ p₆ v₂ v₃ x y : V}
    (hp50 : p₅ ≠ v₀) (hp52 : p₅ ≠ v₂) (hp53 : p₅ ≠ v₃) (hp56 : p₅ ≠ p₆) (a0p5 : G.Adj v₀ p₅)
    (hN1 : ∀ z, G.Adj v₁ z ↔ z = v₀ ∨ z = v₂ ∨ z = v₃ ∨ z = p₆)
    (hn52 : ¬ G.Adj p₅ v₂) (hn53 : ¬ G.Adj p₅ v₃) (hn5x : ¬ G.Adj p₅ x)
    (hn5y : ¬ G.Adj p₅ y) (hn56 : ¬ G.Adj p₅ p₆) :
    let S₈ : Finset V := {v₀, v₁, v₂, v₃, p₅, p₆, x, y}
    let R : Finset V := Finset.univ \ S₈
    (G.neighborFinset p₅ ∩ R).card = 3 := by
  intro S₈ R
  have hp5_in : G.neighborFinset p₅ ∩ S₈ = {v₀} := by
    ext z; simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton]
    refine ⟨fun ⟨h5z, hzS⟩ ↦ ?_, fun h ↦ ?_⟩
    · simp only [S₈, Finset.mem_insert, Finset.mem_singleton] at hzS
      rcases hzS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · rfl
      · rcases (hN1 p₅).mp h5z.symm with h | h | h | h
        · exact absurd h hp50
        · exact absurd h hp52
        · exact absurd h hp53
        · exact absurd h hp56
      · exact absurd h5z hn52
      · exact absurd h5z hn53
      · exact absurd h5z (G.loopless.irrefl _)
      · exact absurd h5z hn56
      · exact absurd h5z hn5x
      · exact absurd h5z hn5y
    · subst h; exact ⟨a0p5.symm, by simp [S₈]⟩
  have hsplit : (G.neighborFinset p₅ ∩ S₈) ∪ (G.neighborFinset p₅ ∩ R) =
      G.neighborFinset p₅ := by
    ext z; by_cases hz : z ∈ S₈ <;> simp [R, hz]
  have hdisj : Disjoint (G.neighborFinset p₅ ∩ S₈) (G.neighborFinset p₅ ∩ R) :=
    Finset.disjoint_left.mpr fun z h1 h2 ↦
      (Finset.mem_sdiff.mp (Finset.mem_inter.mp h2).2).2 (Finset.mem_inter.mp h1).2
  have htot := congrArg Finset.card hsplit
  rw [Finset.card_union_of_disjoint hdisj, hp5_in, Finset.card_singleton,
    SimpleGraph.card_neighborFinset_eq_degree, hreg p₅] at htot
  omega

private lemma case_one_edge_in_A_impossible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) (ho3 : IsO3Free G)
    {v₀ p₅ a b c : V} {M : Finset V} (hM_card : M.card = 5)
    (hab : a ≠ b) (hac : a ≠ c) (hbc : b ≠ c)
    (ha5 : a ≠ p₅) (hb5 : b ≠ p₅)
    (ha0 : a ≠ v₀) (hb0 : b ≠ v₀) (h50 : p₅ ≠ v₀)
    (h5a : G.Adj p₅ a) (h5b : G.Adj p₅ b) (h5c : G.Adj p₅ c) (ha05 : G.Adj v₀ p₅)
    (hAa : G.Adj a b) (hnac : ¬ G.Adj a c) (hnbc : ¬ G.Adj b c)
    (hn0a : ¬ G.Adj v₀ a) (hn0b : ¬ G.Adj v₀ b)
    (hM_disj_A : Disjoint M {a, b, c}) (hp5M : p₅ ∉ M) (hv0M : v₀ ∉ M)
    (hp5_nM : ∀ u ∈ M, ¬ G.Adj p₅ u) (hv0_nM : ∀ u ∈ M, ¬ G.Adj v₀ u)
    (hSub_a : G.neighborFinset a ⊆ {p₅, b} ∪ M)
    (hSub_b : G.neighborFinset b ⊆ {p₅, a} ∪ M)
    (hSub_c : G.neighborFinset c ⊆ {p₅} ∪ M) : False := by
  have hca_M : (G.neighborFinset a ∩ M).card = 2 := by
    have hp : Disjoint ({p₅, b} : Finset V) M := Finset.disjoint_left.mpr fun z hz hzM ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hp5M hzM
      · exact Finset.disjoint_left.mp hM_disj_A hzM (by simp)
    have h4 : ({p₅, b} : Finset V).card = 2 := Finset.card_pair hb5.symm
    have heq : G.neighborFinset a = {p₅, b} ∪ (G.neighborFinset a ∩ M) := by
      ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_singleton, SimpleGraph.mem_neighborFinset]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hz := hSub_a ((SimpleGraph.mem_neighborFinset _ _ _).mpr h)
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with (rfl | rfl) | hm
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨h, hm⟩
      · rcases h with (rfl | rfl) | ⟨hz, _⟩
        · exact h5a.symm
        · exact hAa
        · exact hz
    have hdisj := hp.mono_right (Finset.inter_subset_right : G.neighborFinset a ∩ M ⊆ M)
    have hc := congrArg Finset.card heq
    rw [Finset.card_union_of_disjoint hdisj, h4,
      SimpleGraph.card_neighborFinset_eq_degree, hreg a] at hc
    omega
  have hcb_M : (G.neighborFinset b ∩ M).card = 2 := by
    have hp : Disjoint ({p₅, a} : Finset V) M := Finset.disjoint_left.mpr fun z hz hzM ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl
      · exact hp5M hzM
      · exact Finset.disjoint_left.mp hM_disj_A hzM (by simp)
    have h4 : ({p₅, a} : Finset V).card = 2 := Finset.card_pair ha5.symm
    have heq : G.neighborFinset b = {p₅, a} ∪ (G.neighborFinset b ∩ M) := by
      ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_insert,
        Finset.mem_singleton, SimpleGraph.mem_neighborFinset]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hz := hSub_b ((SimpleGraph.mem_neighborFinset _ _ _).mpr h)
        simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with (rfl | rfl) | hm
        · exact Or.inl (Or.inl rfl)
        · exact Or.inl (Or.inr rfl)
        · exact Or.inr ⟨h, hm⟩
      · rcases h with (rfl | rfl) | ⟨hz, _⟩
        · exact h5b.symm
        · exact hAa.symm
        · exact hz
    have hdisj := hp.mono_right (Finset.inter_subset_right : G.neighborFinset b ∩ M ⊆ M)
    have hc := congrArg Finset.card heq
    rw [Finset.card_union_of_disjoint hdisj, h4,
      SimpleGraph.card_neighborFinset_eq_degree, hreg b] at hc
    omega
  have hcc_M : (G.neighborFinset c ∩ M).card = 3 := by
    have hp : Disjoint ({p₅} : Finset V) M := Finset.disjoint_singleton_left.mpr hp5M
    have heq : G.neighborFinset c = {p₅} ∪ (G.neighborFinset c ∩ M) := by
      ext z; simp only [Finset.mem_union, Finset.mem_inter, Finset.mem_singleton,
        SimpleGraph.mem_neighborFinset]
      refine ⟨fun h ↦ ?_, fun h ↦ ?_⟩
      · have hz := hSub_c ((SimpleGraph.mem_neighborFinset _ _ _).mpr h)
        simp only [Finset.mem_union, Finset.mem_singleton] at hz
        rcases hz with rfl | hm
        · exact Or.inl rfl
        · exact Or.inr ⟨h, hm⟩
      · rcases h with rfl | ⟨hz, _⟩
        · exact h5c.symm
        · exact hz
    have hdisj := hp.mono_right (Finset.inter_subset_right : G.neighborFinset c ∩ M ⊆ M)
    have hc := congrArg Finset.card heq
    rw [Finset.card_union_of_disjoint hdisj, Finset.card_singleton,
      SimpleGraph.card_neighborFinset_eq_degree, hreg c] at hc
    omega
  have hle_one : ∀ u ∈ M, (G.neighborFinset u ∩ {a, b, c}).card ≤ 1 := fun u hu ↦ by
    have huA : u ∉ ({a, b, c} : Finset V) := Finset.disjoint_left.mp hM_disj_A hu
    have hua : u ≠ a := fun h ↦ huA (by simp [h])
    have hub : u ≠ b := fun h ↦ huA (by simp [h])
    have huc : u ≠ c := fun h ↦ huA (by simp [h])
    have hu5 : u ≠ p₅ := fun h ↦ hp5M (h ▸ hu)
    have hu0 : u ≠ v₀ := fun h ↦ hv0M (h ▸ hu)
    have hn5u : ¬ G.Adj p₅ u := hp5_nM u hu
    have hn0u : ¬ G.Adj v₀ u := hv0_nM u hu
    have hc5 : c ≠ p₅ := h5c.ne.symm
    by_contra hgt
    have hge : 2 ≤ (G.neighborFinset u ∩ {a, b, c}).card := by omega
    by_cases hua_adj : G.Adj u a
    · by_cases hub_adj : G.Adj u b
      · exact diamond_no_kite ho3 hab ha5 hua.symm ha0 hb5 hub.symm hb0
          hu5.symm h50 hu0 hAa h5a.symm hua_adj.symm h5b.symm hub_adj.symm
          ha05.symm hn5u (fun h ↦ hn0a h.symm) (fun h ↦ hn0b h.symm) (fun h ↦ hn0u h.symm)
      · have huc_adj : G.Adj u c := by
          by_contra huc_n
          have hsub : G.neighborFinset u ∩ {a, b, c} ⊆ {a} := fun z hz ↦ by
            simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
              Finset.mem_singleton] at hz
            rcases hz with ⟨huz, rfl | rfl | rfl⟩
            · simp
            · exact absurd huz hub_adj
            · exact absurd huz huc_n
          have hc := Finset.card_le_card hsub; rw [Finset.card_singleton] at hc; omega
        exact diamond_no_house ho3 ha5 hab hua.symm hac hb5.symm hu5.symm hc5.symm hub.symm
          hbc huc h5a.symm hAa hua_adj.symm h5b h5c huc_adj hnac hn5u
          (fun h ↦ hub_adj h.symm) hnbc
    · have hub_adj : G.Adj u b := by
        by_contra hub_n
        have hsub : G.neighborFinset u ∩ {a, b, c} ⊆ {c} := fun z hz ↦ by
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
            Finset.mem_singleton] at hz
          rcases hz with ⟨huz, rfl | rfl | rfl⟩
          · exact absurd huz hua_adj
          · exact absurd huz hub_n
          · simp
        have hc := Finset.card_le_card hsub; rw [Finset.card_singleton] at hc; omega
      have huc_adj : G.Adj u c := by
        by_contra huc_n
        have hsub : G.neighborFinset u ∩ {a, b, c} ⊆ {b} := fun z hz ↦ by
          simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_insert,
            Finset.mem_singleton] at hz
          rcases hz with ⟨huz, rfl | rfl | rfl⟩
          · exact absurd huz hua_adj
          · simp
          · exact absurd huz huc_n
        have hc := Finset.card_le_card hsub; rw [Finset.card_singleton] at hc; omega
      exact diamond_no_house ho3 hb5 hab.symm hub.symm hbc ha5.symm hu5.symm hc5.symm hua.symm
        hac huc h5b.symm hAa.symm hub_adj.symm h5a h5c huc_adj hnbc hn5u
        (fun h ↦ hua_adj h.symm) hnac
  have hsum_comm := sum_inter_card_comm G {a, b, c} M
  have hsum_lhs : ∑ q ∈ ({a, b, c} : Finset V), (G.neighborFinset q ∩ M).card = 7 := by
    rw [Finset.sum_insert (by simp [hab, hac]), Finset.sum_pair hbc, hca_M, hcb_M, hcc_M]
    omega
  have hsum_rhs : ∑ u ∈ M, (G.neighborFinset u ∩ {a, b, c}).card ≤ 5 :=
    calc ∑ u ∈ M, (G.neighborFinset u ∩ {a, b, c}).card
        ≤ ∑ _ ∈ M, 1 := Finset.sum_le_sum hle_one
      _ = 5 := by simp [hM_card]
  omega

private lemma card_inter_eq_of_subset_four {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    {u : V} {S : Finset V} (hsub : G.neighborFinset u ⊆ S) (hSc : S.card = 4) :
    ∀ w ∈ S, G.Adj u w := by
  classical
  have heq : G.neighborFinset u = S := Finset.eq_of_subset_of_card_le hsub
    (by rw [SimpleGraph.card_neighborFinset_eq_degree, hreg u, hSc])
  intro w hw
  exact (SimpleGraph.mem_neighborFinset _ _ _).mp (heq ▸ hw)

private lemma not_both_bc_of_three_non_bc {V : Type*} [Fintype V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4)
    {w b c q₁ q₂ q₃ : V} (hq12 : q₁ ≠ q₂) (hq13 : q₁ ≠ q₃) (hq23 : q₂ ≠ q₃)
    (hq1b : q₁ ≠ b) (hq1c : q₁ ≠ c) (hq2b : q₂ ≠ b) (hq2c : q₂ ≠ c)
    (hq3b : q₃ ≠ b) (hq3c : q₃ ≠ c) (hbc : b ≠ c)
    (aw1 : G.Adj w q₁) (aw2 : G.Adj w q₂) (aw3 : G.Adj w q₃) :
    ¬ (G.Adj w b ∧ G.Adj w c) := by
  classical
  rintro ⟨awb, awc⟩
  have hsub : ({q₁, q₂, q₃, b, c} : Finset V) ⊆ G.neighborFinset w := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl | rfl | rfl | rfl
    exacts [aw1, aw2, aw3, awb, awc]
  have hc5 : ({q₁, q₂, q₃, b, c} : Finset V).card = 5 := by
    rw [Finset.card_insert_of_notMem (by simp [hq12, hq13, hq1b, hq1c]),
      Finset.card_insert_of_notMem (by simp [hq23, hq2b, hq2c]),
      Finset.card_insert_of_notMem (by simp [hq3b, hq3c]), Finset.card_pair hbc]
  have hle := Finset.card_le_card hsub
  rw [hc5, SimpleGraph.card_neighborFinset_eq_degree, hreg w] at hle
  omega

private lemma case2b_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) (ho3 : IsO3Free G)
    {v₂ v₃ a b c x y d₁ d₂ p₅ p₆ : V}
    (hv23 : v₂ ≠ v₃) (hxy : x ≠ y) (h2x : v₂ ≠ x) (h2y : v₂ ≠ y)
    (h2a : v₂ ≠ a) (h2d1 : v₂ ≠ d₁) (h2d2 : v₂ ≠ d₂)
    (h3x : v₃ ≠ x) (h3y : v₃ ≠ y) (h3a : v₃ ≠ a) (h3d1 : v₃ ≠ d₁) (h3d2 : v₃ ≠ d₂)
    (hxa : x ≠ a) (hya : y ≠ a) (had1 : a ≠ d₁) (had2 : a ≠ d₂)
    (hxd1 : x ≠ d₁) (hxd2 : x ≠ d₂) (hyd1 : y ≠ d₁) (hyd2 : y ≠ d₂)
    (hd12 : d₁ ≠ d₂) (hp6x : p₆ ≠ x) (hp6y : p₆ ≠ y) (hp6d2 : p₆ ≠ d₂)
    (hbc_ne : b ≠ c) (hyb : y ≠ b) (hyc : y ≠ c) (hbd1 : b ≠ d₁) (hcd1 : c ≠ d₁)
    (a2x : G.Adj v₂ x) (a2y : G.Adj v₂ y) (a3x : G.Adj v₃ x) (a3y : G.Adj v₃ y)
    (axa : G.Adj x a)
    (hn5d2 : ¬ G.Adj p₅ d₂) (hn6d2 : ¬ G.Adj p₆ d₂)
    (hd2_na : ¬ G.Adj d₂ a) (nv2d1 : ¬ G.Adj v₂ d₁) (nv2d2 : ¬ G.Adj v₂ d₂)
    (hd1_sub : G.neighborFinset d₁ ⊆ {p₆, x, y, d₂})
    (hSub_d2 : G.neighborFinset d₂ ⊆ {p₅, p₆, x, y, a, b, c, d₁, d₂}) : False := by
  have hc4 : ({p₆, x, y, d₂} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hp6x, hp6y, hp6d2]),
      Finset.card_insert_of_notMem (by simp [hxy, hxd2]), Finset.card_pair hyd2]
  have hd1_all := card_inter_eq_of_subset_four hreg hd1_sub hc4
  have ad1x : G.Adj d₁ x := hd1_all x (by simp)
  have ad1y : G.Adj d₁ y := hd1_all y (by simp)
  have ad1d2 : G.Adj d₁ d₂ := hd1_all d₂ (by simp)
  have hx_full : G.neighborFinset x = {v₂, v₃, a, d₁} := by
    refine (Finset.eq_of_subset_of_card_le (fun z hz ↦ ?_) ?_).symm
    · simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl | rfl | rfl
      exacts [a2x.symm, a3x.symm, axa, ad1x.symm]
    · have hc : ({v₂, v₃, a, d₁} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hv23, h2a, h2d1]),
          Finset.card_insert_of_notMem (by simp [h3a, h3d1]), Finset.card_pair had1]
      rw [SimpleGraph.card_neighborFinset_eq_degree, hreg x, hc]
  have nxy : ¬ G.Adj x y := fun h ↦ by
    have hy_in : y ∈ ({v₂, v₃, a, d₁} : Finset V) :=
      hx_full ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hy_in
    rcases hy_in with rfl | rfl | rfl | rfl
    exacts [h2y rfl, h3y rfl, hya rfl, hyd1 rfl]
  have nxd2 : ¬ G.Adj x d₂ := fun h ↦ by
    have hd2_in : d₂ ∈ ({v₂, v₃, a, d₁} : Finset V) :=
      hx_full ▸ (SimpleGraph.mem_neighborFinset _ _ _).mpr h
    simp only [Finset.mem_insert, Finset.mem_singleton] at hd2_in
    rcases hd2_in with rfl | rfl | rfl | rfl
    exacts [h2d2 rfl, h3d2 rfl, had2 rfl, hd12.symm rfl]
  have hd2_sub : G.neighborFinset d₂ ⊆ {b, c, y, d₁} := fun z hz ↦ by
    have hz' := hSub_d2 hz
    rw [SimpleGraph.mem_neighborFinset] at hz
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
    rcases hz' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact absurd hz.symm hn5d2
    · exact absurd hz.symm hn6d2
    · exact absurd hz.symm nxd2
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact absurd hz hd2_na
    · exact Or.inl rfl
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inr rfl))
    · exact absurd hz (G.loopless.irrefl _)
  have hc4_d2 : ({b, c, y, d₁} : Finset V).card = 4 := by
    rw [Finset.card_insert_of_notMem (by simp [hbc_ne, hyb.symm, hbd1]),
      Finset.card_insert_of_notMem (by simp [hyc.symm, hcd1]), Finset.card_pair hyd1]
  have ad2y : G.Adj d₂ y := card_inter_eq_of_subset_four hreg hd2_sub hc4_d2 y (by simp)
  exact diamond_no_house ho3 hyd1 hyd2 h2y.symm hxy.symm hd12 h2d1.symm
    hxd1.symm h2d2.symm hxd2.symm h2x ad1y.symm ad2y.symm a2y.symm ad1d2 ad1x a2x
    (fun h ↦ nxy h.symm) (fun h ↦ nv2d1 h.symm) (fun h ↦ nv2d2 h.symm) (fun h ↦ nxd2 h.symm)

private lemma case_two_edge_p6_d1_aux {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) (ho3 : IsO3Free G)
    {v₀ v₂ v₃ p₅ p₆ x y a b c d₁ d₂ : V}
    (hnodup : [v₀, v₂, v₃, p₅, p₆, x, y, a, b, c, d₁, d₂].Nodup)
    (h5a : G.Adj p₅ a) (h5b : G.Adj p₅ b) (h5c : G.Adj p₅ c)
    (a2x : G.Adj v₂ x) (a2y : G.Adj v₂ y) (a3x : G.Adj v₃ x) (a3y : G.Adj v₃ y)
    (hab : G.Adj a b) (hnbc : ¬ G.Adj b c)
    (hn5p6 : ¬ G.Adj p₅ p₆) (hn5d1 : ¬ G.Adj p₅ d₁) (hn5d2 : ¬ G.Adj p₅ d₂)
    (hn2d1 : ¬ G.Adj v₂ d₁) (hn2d2 : ¬ G.Adj v₂ d₂) (hn3d2 : ¬ G.Adj v₃ d₂)
    (hn6a : ¬ G.Adj p₆ a) (a6b : G.Adj p₆ b) (a6d1 : G.Adj p₆ d₁) (hn6d2 : ¬ G.Adj p₆ d₂)
    (hSub : ∀ r ∈ ({a, b, c, d₁, d₂} : Finset V),
      G.neighborFinset r ⊆ {p₅, p₆, x, y, a, b, c, d₁, d₂})
    (hM_bc : ∀ u ∈ ({p₆, x, y, d₁, d₂} : Finset V), (G.Adj u b ↔ G.Adj u c) ∧
      ¬ (G.Adj u a ∧ G.Adj u b) ∧ ¬ (G.Adj u a ∧ G.Adj u c))
    (hm0 : ∃ m₀ ∈ ({p₆, x, y, d₁, d₂} : Finset V), G.Adj a m₀ ∧
      ∀ u ∈ ({p₆, x, y, d₁, d₂} : Finset V), u ≠ m₀ → ¬ G.Adj a u) : False := by
  have hnd := hnodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_self, and_true, ← ne_eq] at hnd
  rcases hnd with ⟨_, ⟨hv23, _, _, hv2x, hv2y, hv2a, hv2b, hv2c, hv2d1, hv2d2⟩,
    ⟨_, _, hv3x, hv3y, hv3a, hv3b, hv3c, hv3d1, hv3d2⟩,
    ⟨hv56, hv5x, hv5y, hv5a, hv5b, hv5c, hv5d1, hv5d2⟩,
    ⟨hv6x, hv6y, hv6a, hv6b, hv6c, hv6d1, hv6d2⟩,
    ⟨hxy, hxa, hxb, hxc, hxd1, hxd2⟩, ⟨hya, hyb, hyc, hyd1, hyd2⟩,
    ⟨hab_ne, hac_ne, had1, had2⟩, ⟨hbc_ne, hbd1, hbd2⟩, ⟨hcd1, hcd2⟩, hd12⟩
  have hp5_not_M : ∀ q ∈ ({p₆, x, y, d₁, d₂} : Finset V), p₅ ≠ q := fun q hq ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    exacts [hv56, hv5x, hv5y, hv5d1, hv5d2]
  have ha_not_M : ∀ q ∈ ({p₆, x, y, d₁, d₂} : Finset V), a ≠ q := fun q hq ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    exacts [hv6a.symm, hxa.symm, hya.symm, had1, had2]
  obtain ⟨m₂, hm₂M, hm₂b, hm₂c, hm₂_ne⟩ :
      ∃ m₂ ∈ ({p₆, x, y, d₁, d₂} : Finset V), G.Adj m₂ b ∧ G.Adj m₂ c ∧ m₂ ≠ p₆ := by
    have hsum : ∑ u ∈ ({x, y, d₁, d₂} : Finset V), (G.neighborFinset u ∩ {b}).card =
        (G.neighborFinset b ∩ {x, y, d₁, d₂}).card := by
      simpa using sum_inter_card_comm G {x, y, d₁, d₂} {b}
    have hcb : (G.neighborFinset b ∩ {x, y, d₁, d₂}).card = 1 := by
      have hp : ({p₅, a, p₆} : Finset V) ⊆ G.neighborFinset b := fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rw [SimpleGraph.mem_neighborFinset]
        rcases hz with rfl | rfl | rfl
        exacts [h5b.symm, hab.symm, a6b.symm]
      have h3 : ({p₅, a, p₆} : Finset V).card = 3 := by
        rw [Finset.card_insert_of_notMem (by simp [hv5a, hv56]), Finset.card_pair hv6a.symm]
      have hdiff : (G.neighborFinset b \ {p₅, a, p₆}).card = 1 := by
        rw [Finset.card_sdiff_of_subset hp, h3,
          SimpleGraph.card_neighborFinset_eq_degree, hreg b]
      have hsub1 : G.neighborFinset b ∩ {x, y, d₁, d₂} ⊆ G.neighborFinset b \ {p₅, a, p₆} := by
        intro z hz; obtain ⟨hzb, hz4⟩ := Finset.mem_inter.mp hz
        refine Finset.mem_sdiff.mpr ⟨hzb, fun hz3 ↦ ?_⟩
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz3 hz4
        rcases hz4 with rfl | rfl | rfl | rfl <;> rcases hz3 with h | h | h
        exacts [hv5x h.symm, hxa h, hv6x h.symm, hv5y h.symm, hya h, hv6y h.symm,
          hv5d1 h.symm, had1.symm h, hv6d1 h.symm, hv5d2 h.symm, had2.symm h, hv6d2 h.symm]
      have hsub2 : G.neighborFinset b \ {p₅, a, p₆} ⊆ G.neighborFinset b ∩ {x, y, d₁, d₂} := by
        intro z hz; obtain ⟨hzb, hz3⟩ := Finset.mem_sdiff.mp hz
        have hz_all := hSub b (by simp) hzb
        have hzb' := (SimpleGraph.mem_neighborFinset _ _ _).mp hzb
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz_all
        simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hz3
        refine Finset.mem_inter.mpr ⟨hzb, ?_⟩
        rcases hz_all with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd rfl hz3.1
        · exact absurd rfl hz3.2.2
        · simp
        · simp
        · exact absurd rfl hz3.2.1
        · exact absurd hzb' (G.loopless.irrefl _)
        · exact absurd hzb' hnbc
        · simp
        · simp
      have hcard_eq := Finset.card_le_card hsub2
      have hcard_le := Finset.card_le_card hsub1
      rw [hdiff] at hcard_eq hcard_le; omega
    rw [hcb] at hsum
    obtain ⟨m₂, hm₂_in, hm₂_pos⟩ : ∃ m₂ ∈ ({x, y, d₁, d₂} : Finset V),
        0 < (G.neighborFinset m₂ ∩ {b}).card := by
      by_contra hnone
      have hz : ∑ u ∈ ({x, y, d₁, d₂} : Finset V), (G.neighborFinset u ∩ {b}).card = 0 :=
        Finset.sum_eq_zero fun u hu ↦ Nat.eq_zero_of_le_zero
          (by by_contra hp; exact hnone ⟨u, hu, Nat.pos_of_ne_zero (by omega)⟩)
      omega
    obtain ⟨z, hz⟩ := Finset.card_pos.mp hm₂_pos
    simp only [Finset.mem_inter, SimpleGraph.mem_neighborFinset, Finset.mem_singleton] at hz
    have hm₂b : G.Adj m₂ b := hz.2 ▸ hz.1
    have hm₂M : m₂ ∈ ({p₆, x, y, d₁, d₂} : Finset V) := Finset.mem_insert_of_mem hm₂_in
    have hm₂c : G.Adj m₂ c := (hM_bc m₂ hm₂M).1.mp hm₂b
    have hm₂_p6 : m₂ ≠ p₆ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm₂_in
      rcases hm₂_in with rfl | rfl | rfl | rfl
      exacts [hv6x.symm, hv6y.symm, hv6d1.symm, hv6d2.symm]
    exact ⟨m₂, hm₂M, hm₂b, hm₂c, hm₂_p6⟩
  have hnb_rest : ∀ u ∈ ({p₆, x, y, d₁, d₂} : Finset V),
      u ≠ p₆ → u ≠ m₂ → ¬ G.Adj u b ∧ ¬ G.Adj u c := fun u hu hup6 hum2 ↦ by
    by_contra hcon
    have hub : G.Adj u b := by
      by_cases hb : G.Adj u b
      · exact hb
      · rw [not_and_or, not_not, not_not] at hcon
        exact (hM_bc u hu).1.mpr (hcon.resolve_left hb)
    have hsub : ({p₅, a, p₆, m₂, u} : Finset V) ⊆ G.neighborFinset b := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl | rfl | rfl | rfl
      exacts [h5b.symm, hab.symm, a6b.symm, hm₂b.symm, hub.symm]
    have hc5 : ({p₅, a, p₆, m₂, u} : Finset V).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hv5a, hv56, hp5_not_M m₂ hm₂M, hp5_not_M u hu]),
        Finset.card_insert_of_notMem (by simp [hv6a.symm, ha_not_M m₂ hm₂M, ha_not_M u hu]),
        Finset.card_insert_of_notMem (by simp [hm₂_ne.symm, hup6.symm]), Finset.card_pair hum2.symm]
    have hle := Finset.card_le_card hsub
    rw [hc5, SimpleGraph.card_neighborFinset_eq_degree, hreg b] at hle; omega
  obtain ⟨m₀, hm₀M, ha_m0, hm₀_uniq⟩ := hm0
  by_cases hm2_d2 : m₂ = d₂
  · subst m₂
    have hm0_ne_d2 : m₀ ≠ d₂ := fun h ↦ (hM_bc d₂ (by simp)).2.1 ⟨(h ▸ ha_m0).symm, hm₂b⟩
    have hm0_ne_p6 : m₀ ≠ p₆ := fun h ↦ hn6a (h ▸ ha_m0.symm)
    have hd1_nb := hnb_rest d₁ (by simp) hv6d1.symm hd12
    have mk_hd1_sub : ¬ G.Adj d₁ a → G.neighborFinset d₁ ⊆ {p₆, x, y, d₂} :=
      fun hd1_na z hz ↦ by
        have hz' := hSub d₁ (by simp) hz
        rw [SimpleGraph.mem_neighborFinset] at hz
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
        rcases hz' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hz.symm hn5d1
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact absurd hz hd1_na
        · exact absurd hz hd1_nb.1
        · exact absurd hz hd1_nb.2
        · exact absurd hz (G.loopless.irrefl _)
        · exact Or.inr (Or.inr (Or.inr rfl))
    simp only [Finset.mem_insert, Finset.mem_singleton] at hm₀M
    rcases hm₀M with h | h | h | h | h
    · exact absurd h hm0_ne_p6
    · subst m₀
      exact case2b_aux hreg ho3 hv23 hxy hv2x hv2y hv2a hv2d1 hv2d2
        hv3x hv3y hv3a hv3d1 hv3d2 hxa hya had1 had2 hxd1 hxd2 hyd1 hyd2
        hd12 hv6x hv6y hv6d2 hbc_ne hyb hyc hbd1 hcd1
        a2x a2y a3x a3y ha_m0.symm hn5d2 hn6d2
        (fun hd ↦ hm₀_uniq d₂ (by simp) hxd2.symm hd.symm)
        hn2d1 hn2d2 (mk_hd1_sub fun hd ↦ hm₀_uniq d₁ (by simp) hxd1.symm hd.symm)
        (hSub d₂ (by simp))
    · subst m₀
      have hsub1 := mk_hd1_sub (fun hd ↦ hm₀_uniq d₁ (by simp) hyd1.symm hd.symm)
      rw [Finset.insert_comm x y] at hsub1
      have hsub2 : G.neighborFinset d₂ ⊆ {p₅, p₆, y, x, a, b, c, d₁, d₂} := by
        have heq : ({p₅, p₆, y, x, a, b, c, d₁, d₂} : Finset V) =
            {p₅, p₆, x, y, a, b, c, d₁, d₂} := by
          congr 2; exact Finset.insert_comm y x {a, b, c, d₁, d₂}
        rw [heq]; exact hSub d₂ (by simp)
      exact case2b_aux hreg ho3 hv23 hxy.symm hv2y hv2x hv2a hv2d1 hv2d2
        hv3y hv3x hv3a hv3d1 hv3d2 hya hxa had1 had2 hyd1 hyd2 hxd1 hxd2
        hd12 hv6y hv6x hv6d2 hbc_ne hxb hxc hbd1 hcd1
        a2y a2x a3y a3x ha_m0.symm hn5d2 hn6d2
        (fun hd ↦ hm₀_uniq d₂ (by simp) hyd2.symm hd.symm)
        hn2d1 hn2d2 hsub1 hsub2
    · subst m₀
      exact diamond_no_house ho3 hab_ne hv5a.symm had1 hv6a.symm hv5b.symm hbd1 hv6b.symm
        hv5d1 hv56 hv6d1.symm hab h5a.symm ha_m0 h5b.symm a6b.symm a6d1.symm
        (fun h ↦ hn6a h.symm) (fun h ↦ hd1_nb.1 h.symm) hn5d1 hn5p6
    · exact absurd h hm0_ne_d2
  · have hd2_nb := hnb_rest d₂ (by simp) hv6d2.symm (Ne.symm hm2_d2)
    have hd2_sub : G.neighborFinset d₂ ⊆ {a, d₁, x, y} := fun z hz ↦ by
      have hz' := hSub d₂ (by simp) hz
      rw [SimpleGraph.mem_neighborFinset] at hz
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
      rcases hz' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact absurd hz.symm hn5d2
      · exact absurd hz.symm hn6d2
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr rfl))
      · exact Or.inl rfl
      · exact absurd hz hd2_nb.1
      · exact absurd hz hd2_nb.2
      · exact Or.inr (Or.inl rfl)
      · exact absurd hz (G.loopless.irrefl _)
    have hc4 : ({a, d₁, x, y} : Finset V).card = 4 := by
      rw [Finset.card_insert_of_notMem (by simp [had1, hxa.symm, hya.symm]),
        Finset.card_insert_of_notMem (by simp [hxd1.symm, hyd1.symm]), Finset.card_pair hxy]
    have hd2_all := card_inter_eq_of_subset_four hreg hd2_sub hc4
    have ad2a : G.Adj d₂ a := hd2_all a (by simp)
    have ad2d1 : G.Adj d₂ d₁ := hd2_all d₁ (by simp)
    have ad2x : G.Adj d₂ x := hd2_all x (by simp)
    have ad2y : G.Adj d₂ y := hd2_all y (by simp)
    have hm0_d2 : m₀ = d₂ := by_contra fun hne ↦ hm₀_uniq d₂ (by simp) (Ne.symm hne) ad2a.symm
    have hnb_a_d1 : ¬ G.Adj a d₁ := hm₀_uniq d₁ (by simp) (hm0_d2 ▸ hd12)
    have h_m2_not_x : m₂ ≠ x := by
      rintro rfl
      exact not_both_bc_of_three_non_bc hreg hv23 hv2d2 hv3d2
        hv2b hv2c hv3b hv3c hbd2.symm hcd2.symm hbc_ne a2x.symm a3x.symm ad2x.symm ⟨hm₂b, hm₂c⟩
    have h_m2_not_y : m₂ ≠ y := by
      rintro rfl
      exact not_both_bc_of_three_non_bc hreg hv23 hv2d2 hv3d2
        hv2b hv2c hv3b hv3c hbd2.symm hcd2.symm hbc_ne a2y.symm a3y.symm ad2y.symm ⟨hm₂b, hm₂c⟩
    have hm2_d1 : m₂ = d₁ := by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm₂M
      rcases hm₂M with rfl | rfl | rfl | rfl | rfl
      exacts [absurd rfl hm₂_ne, absurd rfl h_m2_not_x, absurd rfl h_m2_not_y, rfl,
        absurd rfl hm2_d2]
    subst m₂
    exact diamond_no_house ho3 hab_ne hv5a.symm had2 had1 hv5b.symm hbd2 hbd1
      hv5d2 hv5d1 hd12.symm hab h5a.symm ad2a.symm h5b.symm hm₂b.symm ad2d1
      hnb_a_d1 (fun h ↦ hd2_nb.1 h.symm) hn5d2 hn5d1

private lemma list_nodup_swap_last2 {α : Type*} {a₁ a₂ a₃ a₄ a₅ a₆ a₇ a₈ a₉ a₁₀ x y : α}
    (h : [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, x, y].Nodup) :
    [a₁, a₂, a₃, a₄, a₅, a₆, a₇, a₈, a₉, a₁₀, y, x].Nodup :=
  ((List.Perm.swap y x []).cons a₁₀ |>.cons a₉ |>.cons a₈ |>.cons a₇ |>.cons a₆
    |>.cons a₅ |>.cons a₄ |>.cons a₃ |>.cons a₂ |>.cons a₁).nodup_iff.mp h

private lemma case_two_edge_in_A_impossible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (hreg : G.IsRegularOfDegree 4) (ho3 : IsO3Free G)
    {v₀ v₂ v₃ p₅ p₆ x y a b c d₁ d₂ : V}
    (hnodup : [v₀, v₂, v₃, p₅, p₆, x, y, a, b, c, d₁, d₂].Nodup)
    (ha05 : G.Adj v₀ p₅) (h5a : G.Adj p₅ a) (h5b : G.Adj p₅ b) (h5c : G.Adj p₅ c)
    (a2x : G.Adj v₂ x) (a2y : G.Adj v₂ y) (a3x : G.Adj v₃ x) (a3y : G.Adj v₃ y)
    (hab : G.Adj a b) (hac : G.Adj a c) (hnbc : ¬ G.Adj b c)
    (hn0 : ∀ u ∈ ({p₆, x, y, d₁, d₂} : Finset V), ¬ G.Adj v₀ u)
    (hn0a : ¬ G.Adj v₀ a) (hn0b : ¬ G.Adj v₀ b) (hn0c : ¬ G.Adj v₀ c)
    (hn5 : ∀ u ∈ ({p₆, x, y, d₁, d₂} : Finset V), ¬ G.Adj p₅ u)
    (hn2d1 : ¬ G.Adj v₂ d₁) (hn2d2 : ¬ G.Adj v₂ d₂)
    (hn3d1 : ¬ G.Adj v₃ d₁) (hn3d2 : ¬ G.Adj v₃ d₂)
    (hp6_R : (G.neighborFinset p₆ ∩ {a, b, c, d₁, d₂}).card = 3)
    (hSub : ∀ r ∈ ({a, b, c, d₁, d₂} : Finset V),
      G.neighborFinset r ⊆ {p₅, p₆, x, y, a, b, c, d₁, d₂}) : False := by
  have hnd := hnodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_self, and_true, ← ne_eq] at hnd
  rcases hnd with ⟨⟨_, _, hv05, hv06, hv0x, hv0y, hv0a, hv0b, hv0c, hv0d1, hv0d2⟩,
    ⟨hv23, _, _, hv2x, hv2y, _, hv2b, hv2c, hv2d1, hv2d2⟩,
    ⟨_, _, hv3x, hv3y, _, hv3b, hv3c, hv3d1, hv3d2⟩,
    ⟨hv56, hv5x, hv5y, hv5a, hv5b, hv5c, hv5d1, hv5d2⟩,
    ⟨hv6x, hv6y, hv6a, hv6b, hv6c, hv6d1, hv6d2⟩,
    ⟨hxy, hxa, hxb, hxc, hxd1, hxd2⟩, ⟨hya, hyb, hyc, hyd1, hyd2⟩,
    ⟨hab_ne, hac_ne, had1, had2⟩, ⟨hbc_ne, hbd1, hbd2⟩, ⟨hcd1, hcd2⟩, hd12⟩
  have hn5p6 : ¬ G.Adj p₅ p₆ := hn5 p₆ (by simp)
  have hn5d1 : ¬ G.Adj p₅ d₁ := hn5 d₁ (by simp)
  have hn5d2 : ¬ G.Adj p₅ d₂ := hn5 d₂ (by simp)
  have hM_ne : ∀ q ∈ ({p₆, x, y, d₁, d₂} : Finset V),
      q ≠ p₅ ∧ q ≠ v₀ ∧ q ≠ a ∧ q ≠ b ∧ q ≠ c := fun q hq ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hq
    rcases hq with rfl | rfl | rfl | rfl | rfl
    · exact ⟨hv56.symm, hv06.symm, hv6a, hv6b, hv6c⟩
    · exact ⟨hv5x.symm, hv0x.symm, hxa, hxb, hxc⟩
    · exact ⟨hv5y.symm, hv0y.symm, hya, hyb, hyc⟩
    · exact ⟨hv5d1.symm, hv0d1.symm, had1.symm, hbd1.symm, hcd1.symm⟩
    · exact ⟨hv5d2.symm, hv0d2.symm, had2.symm, hbd2.symm, hcd2.symm⟩
  have hdisj_a : Disjoint ({p₅, b, c} : Finset V) {p₆, x, y, d₁, d₂} :=
    Finset.disjoint_left.mpr fun z hz hzM ↦ by
      have hz_ne := hM_ne z hzM
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl | rfl
      exacts [hz_ne.1 rfl, hz_ne.2.2.2.1 rfl, hz_ne.2.2.2.2 rfl]
  have ha_sub_M : G.neighborFinset a ⊆ {p₅, b, c} ∪ {p₆, x, y, d₁, d₂} := fun z hz ↦ by
    have hz' := hSub a (by simp) hz
    have hza := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
    simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
    rcases hz' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
    · exact Or.inl (Or.inl rfl)
    · exact Or.inr (Or.inl rfl)
    · exact Or.inr (Or.inr (Or.inl rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
    · exact absurd hza (G.loopless.irrefl _)
    · exact Or.inl (Or.inr (Or.inl rfl))
    · exact Or.inl (Or.inr (Or.inr rfl))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
    · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
  have ha3 : ({p₅, b, c} : Finset V) ⊆ G.neighborFinset a := fun z hz ↦ by
    simp only [Finset.mem_insert, Finset.mem_singleton] at hz
    rw [SimpleGraph.mem_neighborFinset]
    rcases hz with rfl | rfl | rfl
    exacts [h5a.symm, hab, hac]
  have hca_M : (G.neighborFinset a ∩ {p₆, x, y, d₁, d₂}).card = 1 := by
    have hdiff : (G.neighborFinset a \ {p₅, b, c}).card = 1 := by
      rw [Finset.card_sdiff_of_subset ha3, Finset.card_insert_of_notMem (by simp [hv5b, hv5c]),
        Finset.card_pair hbc_ne, SimpleGraph.card_neighborFinset_eq_degree, hreg a]
    have hs1 : G.neighborFinset a ∩ {p₆, x, y, d₁, d₂} ⊆ G.neighborFinset a \ {p₅, b, c} :=
      fun z hz ↦ Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).1, fun hz' ↦
        Finset.disjoint_left.mp hdisj_a hz' (Finset.mem_inter.mp hz).2⟩
    have hs2 : G.neighborFinset a \ {p₅, b, c} ⊆ G.neighborFinset a ∩ {p₆, x, y, d₁, d₂} :=
      fun z hz ↦ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hz).1,
        (Finset.mem_union.mp (ha_sub_M (Finset.mem_sdiff.mp hz).1)).resolve_left
          (Finset.mem_sdiff.mp hz).2⟩
    have := Finset.card_le_card hs1; have := Finset.card_le_card hs2; omega
  obtain ⟨m₀, hm₀_mem⟩ := Finset.card_pos.mp
    (by omega : 0 < (G.neighborFinset a ∩ {p₆, x, y, d₁, d₂}).card)
  have hm₀_eq : G.neighborFinset a ∩ {p₆, x, y, d₁, d₂} = {m₀} :=
    Finset.card_eq_one.mp hca_M |>.elim fun q hq ↦ by
      have hm := hq ▸ hm₀_mem; rw [Finset.mem_singleton] at hm; rw [hm, hq]
  have hm₀ : ∃ m₀ ∈ ({p₆, x, y, d₁, d₂} : Finset V), G.Adj a m₀ ∧
      ∀ u ∈ ({p₆, x, y, d₁, d₂} : Finset V), u ≠ m₀ → ¬ G.Adj a u := by
    refine ⟨m₀, (Finset.mem_inter.mp hm₀_mem).2,
      (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hm₀_mem).1,
      fun u hu hne hadj ↦ hne ?_⟩
    have hu_in : u ∈ G.neighborFinset a ∩ {p₆, x, y, d₁, d₂} :=
      Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hu⟩
    rwa [hm₀_eq, Finset.mem_singleton] at hu_in
  have hM_bc : ∀ u ∈ ({p₆, x, y, d₁, d₂} : Finset V), (G.Adj u b ↔ G.Adj u c) ∧
      ¬ (G.Adj u a ∧ G.Adj u b) ∧ ¬ (G.Adj u a ∧ G.Adj u c) := fun u hu ↦ by
    have hu_ne := hM_ne u hu
    have hu_ne_p5 := hu_ne.1; have hu_ne_v0 := hu_ne.2.1; have hu_ne_a := hu_ne.2.2.1
    have hu_ne_b := hu_ne.2.2.2.1; have hu_ne_c := hu_ne.2.2.2.2
    have hn5u : ¬ G.Adj p₅ u := hn5 u hu; have hn0u : ¬ G.Adj v₀ u := hn0 u hu
    have hnab : ¬ (G.Adj u a ∧ G.Adj u b) := fun ⟨hua, hub⟩ ↦
      diamond_no_kite ho3 hab_ne hv5a.symm hu_ne_a.symm hv0a.symm hv5b.symm hu_ne_b.symm hv0b.symm
        hu_ne_p5.symm hv05.symm hu_ne_v0 hab h5a.symm hua.symm h5b.symm hub.symm
        ha05.symm hn5u (fun h ↦ hn0a h.symm) (fun h ↦ hn0b h.symm) (fun h ↦ hn0u h.symm)
    have hnac : ¬ (G.Adj u a ∧ G.Adj u c) := fun ⟨hua, huc⟩ ↦
      diamond_no_kite ho3 hac_ne hv5a.symm hu_ne_a.symm hv0a.symm hv5c.symm hu_ne_c.symm hv0c.symm
        hu_ne_p5.symm hv05.symm hu_ne_v0 hac h5a.symm hua.symm h5c.symm huc.symm
        ha05.symm hn5u (fun h ↦ hn0a h.symm) (fun h ↦ hn0c h.symm) (fun h ↦ hn0u h.symm)
    have hbc_iff : G.Adj u b ↔ G.Adj u c := by
      refine ⟨fun hub ↦ ?_, fun huc ↦ ?_⟩
      · by_contra huc
        exact diamond_no_kite ho3 hv5a.symm hab_ne hac_ne hu_ne_a.symm hv5b hv5c hu_ne_p5.symm
          hbc_ne hu_ne_b.symm hu_ne_c.symm h5a.symm hab hac h5b h5c hub.symm hnbc
          (fun h ↦ hnab ⟨h.symm, hub⟩) hn5u (fun h ↦ huc h.symm)
      · by_contra hub
        exact diamond_no_kite ho3 hv5a.symm hac_ne hab_ne hu_ne_a.symm hv5c hv5b hu_ne_p5.symm
          hbc_ne.symm hu_ne_c.symm hu_ne_b.symm h5a.symm hac hab h5c h5b huc.symm
          (fun h ↦ hnbc h.symm) (fun h ↦ hnac ⟨h.symm, huc⟩) hn5u (fun h ↦ hub h.symm)
    exact ⟨hbc_iff, hnab, hnac⟩
  have hc_a_in : ¬ (G.Adj p₆ a ∧ G.Adj p₆ b) := (hM_bc p₆ (by simp)).2.1
  by_cases ha6b : G.Adj p₆ b
  · have ha6c : G.Adj p₆ c := (hM_bc p₆ (by simp)).1.mp ha6b
    have hn6a : ¬ G.Adj p₆ a := fun h ↦ hc_a_in ⟨h, ha6b⟩
    have hc_bc : ({b, c} : Finset V) ⊆ G.neighborFinset p₆ ∩ {a, b, c, d₁, d₂} := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rcases hz with rfl | rfl <;> simp [SimpleGraph.mem_neighborFinset, ha6b, ha6c]
    have hdiff1 : ((G.neighborFinset p₆ ∩ {a, b, c, d₁, d₂}) \ {b, c}).card = 1 := by
      rw [Finset.card_sdiff_of_subset hc_bc, Finset.card_pair hbc_ne, hp6_R]
    obtain ⟨d, hd_mem⟩ := Finset.card_pos.mp (by omega :
      0 < ((G.neighborFinset p₆ ∩ {a, b, c, d₁, d₂}) \ {b, c}).card)
    have hd_sdiff := Finset.mem_sdiff.mp hd_mem
    have hd_inter := Finset.mem_inter.mp hd_sdiff.1
    have ha6d : G.Adj p₆ d := (SimpleGraph.mem_neighborFinset _ _ _).mp hd_inter.1
    have hnd_bc : d ≠ b ∧ d ≠ c := by simpa [Finset.mem_insert, Finset.mem_singleton, not_or]
      using hd_sdiff.2
    have hda : d ≠ a := fun h ↦ hn6a (h ▸ ha6d)
    have hd_d12 : d = d₁ ∨ d = d₂ := by
      have hm := hd_inter.2; simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [absurd rfl hda, absurd rfl hnd_bc.1, absurd rfl hnd_bc.2, Or.inl rfl, Or.inr rfl]
    have not_both_6d : ¬ (G.Adj p₆ d₁ ∧ G.Adj p₆ d₂) := fun ⟨h1, h2⟩ ↦ by
      have hsub4 : ({b, c, d₁, d₂} : Finset V) ⊆ G.neighborFinset p₆ ∩ {a, b, c, d₁, d₂} :=
        fun z hz ↦ by
          simp only [Finset.mem_insert, Finset.mem_singleton] at hz
          rcases hz with rfl | rfl | rfl | rfl <;>
            simp [SimpleGraph.mem_neighborFinset, ha6b, ha6c, h1, h2]
      have hc4 : ({b, c, d₁, d₂} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hbc_ne, hbd1, hbd2]),
          Finset.card_insert_of_notMem (by simp [hcd1, hcd2]), Finset.card_pair hd12]
      have hle := Finset.card_le_card hsub4; rw [hc4, hp6_R] at hle; omega
    rcases hd_d12 with hd_eq | hd_eq <;> subst d
    · exact case_two_edge_p6_d1_aux hreg ho3 hnodup h5a h5b h5c a2x a2y a3x a3y hab hnbc
        hn5p6 hn5d1 hn5d2 hn2d1 hn2d2 hn3d2 hn6a ha6b ha6d
        (fun h2 ↦ not_both_6d ⟨ha6d, h2⟩) hSub hM_bc hm₀
    · have hSub' : ∀ r ∈ ({a, b, c, d₂, d₁} : Finset V),
          G.neighborFinset r ⊆ {p₅, p₆, x, y, a, b, c, d₂, d₁} := by
        rw [Finset.pair_comm d₂ d₁]; exact hSub
      have hM_bc' : ∀ u ∈ ({p₆, x, y, d₂, d₁} : Finset V), (G.Adj u b ↔ G.Adj u c) ∧
          ¬ (G.Adj u a ∧ G.Adj u b) ∧ ¬ (G.Adj u a ∧ G.Adj u c) := by
        rw [Finset.pair_comm d₂ d₁]; exact hM_bc
      have hm₀' : ∃ m₀ ∈ ({p₆, x, y, d₂, d₁} : Finset V), G.Adj a m₀ ∧
          ∀ u ∈ ({p₆, x, y, d₂, d₁} : Finset V), u ≠ m₀ → ¬ G.Adj a u := by
        rw [Finset.pair_comm d₂ d₁]; exact hm₀
      exact case_two_edge_p6_d1_aux hreg ho3 (list_nodup_swap_last2 hnodup) h5a h5b h5c
        a2x a2y a3x a3y hab hnbc hn5p6 hn5d2 hn5d1 hn2d2 hn2d1 hn3d1 hn6a ha6b ha6d
        (fun h1 ↦ not_both_6d ⟨h1, ha6d⟩) hSub' hM_bc' hm₀'
  · have hn6c : ¬ G.Adj p₆ c := mt (hM_bc p₆ (by simp)).1.mpr ha6b
    have hp6_sub3 : G.neighborFinset p₆ ∩ {a, b, c, d₁, d₂} ⊆ {a, d₁, d₂} := fun z hz ↦ by
      obtain ⟨hz6, hz5⟩ := Finset.mem_inter.mp hz
      rw [SimpleGraph.mem_neighborFinset] at hz6
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz5 ⊢
      rcases hz5 with rfl | rfl | rfl | rfl | rfl
      exacts [Or.inl rfl, absurd hz6 ha6b, absurd hz6 hn6c,
        Or.inr (Or.inl rfl), Or.inr (Or.inr rfl)]
    have hc3 : ({a, d₁, d₂} : Finset V).card = 3 := by
      rw [Finset.card_insert_of_notMem (by simp [had1, had2]), Finset.card_pair hd12]
    have hp6_eq3 : G.neighborFinset p₆ ∩ {a, b, c, d₁, d₂} = {a, d₁, d₂} :=
      Finset.eq_of_subset_of_card_le hp6_sub3 (by rw [hp6_R, hc3])
    have ha6a : G.Adj p₆ a := (SimpleGraph.mem_neighborFinset _ _ _).mp
      (Finset.mem_inter.mp (hp6_eq3 ▸ by simp : a ∈ G.neighborFinset p₆ ∩ {a, b, c, d₁, d₂})).1
    have ha6d1 : G.Adj p₆ d₁ := (SimpleGraph.mem_neighborFinset _ _ _).mp
      (Finset.mem_inter.mp (hp6_eq3 ▸ by simp : d₁ ∈ G.neighborFinset p₆ ∩ {a, b, c, d₁, d₂})).1
    obtain ⟨m₀_v, -, -, hm₀_uniq⟩ := hm₀
    have hm0_p6 : m₀_v = p₆ := by_contra fun hne ↦ hm₀_uniq p₆ (by simp) (Ne.symm hne) ha6a.symm
    subst m₀_v
    have hna_d1 : ¬ G.Adj a d₁ := hm₀_uniq d₁ (by simp) hv6d1.symm
    have hdisj_b : Disjoint ({p₅, a} : Finset V) {p₆, x, y, d₁, d₂} :=
      Finset.disjoint_left.mpr fun z hz hzM ↦ by
        have hz_ne := hM_ne z hzM
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl
        exacts [hz_ne.1 rfl, hz_ne.2.2.1 rfl]
    have hb_sub_M : G.neighborFinset b ⊆ {p₅, a} ∪ {p₆, x, y, d₁, d₂} := fun z hz ↦ by
      have hz' := hSub b (by simp) hz
      simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
      rcases hz' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
      · exact Or.inl (Or.inl rfl)
      · exact Or.inr (Or.inl rfl)
      · exact Or.inr (Or.inr (Or.inl rfl))
      · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Or.inl (Or.inr rfl)
      · exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).mp hz) (G.loopless.irrefl _)
      · exact absurd ((SimpleGraph.mem_neighborFinset _ _ _).mp hz) hnbc
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
      · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl))))
    have hb2 : ({p₅, a} : Finset V) ⊆ G.neighborFinset b := fun z hz ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hz
      rw [SimpleGraph.mem_neighborFinset]
      rcases hz with rfl | rfl
      exacts [h5b.symm, hab.symm]
    have hcb_M : (G.neighborFinset b ∩ {p₆, x, y, d₁, d₂}).card = 2 := by
      have hdiff : (G.neighborFinset b \ {p₅, a}).card = 2 := by
        rw [Finset.card_sdiff_of_subset hb2, Finset.card_pair hv5a,
          SimpleGraph.card_neighborFinset_eq_degree, hreg b]
      have hs1 : G.neighborFinset b ∩ {p₆, x, y, d₁, d₂} ⊆ G.neighborFinset b \ {p₅, a} :=
        fun z hz ↦ Finset.mem_sdiff.mpr ⟨(Finset.mem_inter.mp hz).1, fun hz' ↦
          Finset.disjoint_left.mp hdisj_b hz' (Finset.mem_inter.mp hz).2⟩
      have hs2 : G.neighborFinset b \ {p₅, a} ⊆ G.neighborFinset b ∩ {p₆, x, y, d₁, d₂} :=
        fun z hz ↦ Finset.mem_inter.mpr ⟨(Finset.mem_sdiff.mp hz).1,
          (Finset.mem_union.mp (hb_sub_M (Finset.mem_sdiff.mp hz).1)).resolve_left
            (Finset.mem_sdiff.mp hz).2⟩
      have := Finset.card_le_card hs1; have := Finset.card_le_card hs2; omega
    have had1_b : G.Adj d₁ b := by
      by_contra hnd1b
      have hnd1c : ¬ G.Adj d₁ c := mt (hM_bc d₁ (by simp)).1.mpr hnd1b
      have hex_xy : ∃ m ∈ G.neighborFinset b ∩ {p₆, x, y, d₁, d₂}, m = x ∨ m = y := by
        by_contra hnone
        have hsub1 : G.neighborFinset b ∩ {p₆, x, y, d₁, d₂} ⊆ {d₂} := fun z hz ↦ by
          obtain ⟨hzb, hzM⟩ := Finset.mem_inter.mp hz
          have hzb' := (SimpleGraph.mem_neighborFinset _ _ _).mp hzb
          simp only [Finset.mem_insert, Finset.mem_singleton] at hzM
          rcases hzM with rfl | rfl | rfl | rfl | rfl
          · exact absurd hzb'.symm ha6b
          · exact absurd ⟨z, hz, Or.inl rfl⟩ hnone
          · exact absurd ⟨z, hz, Or.inr rfl⟩ hnone
          · exact absurd hzb'.symm hnd1b
          · simp
        have hc := Finset.card_le_card hsub1; rw [Finset.card_singleton, hcb_M] at hc; omega
      obtain ⟨m, hm_int, hm_xy⟩ := hex_xy
      have hbm : G.Adj b m := (SimpleGraph.mem_neighborFinset _ _ _).mp
        (Finset.mem_inter.mp hm_int).1
      have hnd1m : ¬ G.Adj d₁ m := fun had1m ↦ by
        rcases hm_xy with hm_x | hm_y
        · subst m
          exact not_both_bc_of_three_non_bc hreg hv23 hv2d1 hv3d1 hv2b hv2c hv3b hv3c
            hbd1.symm hcd1.symm hbc_ne a2x.symm a3x.symm had1m.symm
            ⟨hbm.symm, (hM_bc x (by simp)).1.mp hbm.symm⟩
        · subst m
          exact not_both_bc_of_three_non_bc hreg hv23 hv2d1 hv3d1 hv2b hv2c hv3b hv3c
            hbd1.symm hcd1.symm hbc_ne a2y.symm a3y.symm had1m.symm
            ⟨hbm.symm, (hM_bc y (by simp)).1.mp hbm.symm⟩
      have hsub3 : G.neighborFinset d₁ ⊆ {p₆, x, y, d₂} \ {m} := fun z hz ↦ by
        have hz' := hSub d₁ (by simp) hz
        have hzd1 := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
        refine Finset.mem_sdiff.mpr ⟨?_, fun hm_z ↦ ?_⟩
        · simp only [Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
          rcases hz' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
          · exact absurd hzd1.symm hn5d1
          · exact Or.inl rfl
          · exact Or.inr (Or.inl rfl)
          · exact Or.inr (Or.inr (Or.inl rfl))
          · exact absurd hzd1.symm hna_d1
          · exact absurd hzd1 hnd1b
          · exact absurd hzd1 hnd1c
          · exact absurd hzd1 (G.loopless.irrefl _)
          · exact Or.inr (Or.inr (Or.inr rfl))
        · rw [Finset.mem_singleton] at hm_z; subst z; exact hnd1m hzd1
      have hm_in4 : m ∈ ({p₆, x, y, d₂} : Finset V) := by
        rcases hm_xy with rfl | rfl <;> simp
      have hc4 : ({p₆, x, y, d₂} : Finset V).card = 4 := by
        rw [Finset.card_insert_of_notMem (by simp [hv6x, hv6y, hv6d2]),
          Finset.card_insert_of_notMem (by simp [hxy, hxd2]), Finset.card_pair hyd2]
      have hle := Finset.card_le_card hsub3
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hm_in4),
        Finset.card_singleton, hc4, SimpleGraph.card_neighborFinset_eq_degree, hreg d₁] at hle
      omega
    exact diamond_no_house ho3 hab_ne hv5a.symm hv6a.symm had1 hv5b.symm hv6b.symm hbd1
      hv56 hv5d1 hv6d1 hab h5a.symm ha6a.symm h5b.symm had1_b.symm ha6d1
      hna_d1 (fun h ↦ ha6b h.symm) hn5p6 hn5d1

/-- In Case 3(D), `A = G.neighborFinset p₅ ∩ R` and `B = G.neighborFinset p₆ ∩ R` are
independent triples in `R = univ \ S₈`. -/
theorem indep_triple_of_nbr_p {V : Type*} [Fintype V] [DecidableEq V]
    (hcard : Fintype.card V = 13) {G : SimpleGraph V} [DecidableRel G.Adj]
    (hreg : G.IsRegularOfDegree 4) (ho3 : IsO3Free G)
    {v₀ v₁ v₂ v₃ p₅ p₆ x y : V}
    (hnodup : [v₀, v₁, v₂, v₃, p₅, p₆, x, y].Nodup)
    (a0p5 : G.Adj v₀ p₅) (a1p6 : G.Adj v₁ p₆)
    (a2x : G.Adj v₂ x) (a2y : G.Adj v₂ y) (a3x : G.Adj v₃ x) (a3y : G.Adj v₃ y)
    (hn56 : ¬ G.Adj p₅ p₆) (hn52 : ¬ G.Adj p₅ v₂) (hn53 : ¬ G.Adj p₅ v₃)
    (hn5x : ¬ G.Adj p₅ x) (hn5y : ¬ G.Adj p₅ y)
    (hn62 : ¬ G.Adj p₆ v₂) (hn63 : ¬ G.Adj p₆ v₃) (hn6x : ¬ G.Adj p₆ x) (hn6y : ¬ G.Adj p₆ y)
    (hN0 : ∀ z, G.Adj v₀ z ↔ z = v₁ ∨ z = v₂ ∨ z = v₃ ∨ z = p₅)
    (hN1 : ∀ z, G.Adj v₁ z ↔ z = v₀ ∨ z = v₂ ∨ z = v₃ ∨ z = p₆)
    (hN2 : ∀ z, G.Adj v₂ z ↔ z = v₀ ∨ z = v₁ ∨ z = x ∨ z = y)
    (hN3 : ∀ z, G.Adj v₃ z ↔ z = v₀ ∨ z = v₁ ∨ z = x ∨ z = y) :
    let S₈ : Finset V := {v₀, v₁, v₂, v₃, p₅, p₆, x, y}
    let R : Finset V := Finset.univ \ S₈
    (∀ u ∈ G.neighborFinset p₅ ∩ R, ∀ w ∈ G.neighborFinset p₅ ∩ R, ¬ G.Adj u w) ∧
    (∀ u ∈ G.neighborFinset p₆ ∩ R, ∀ w ∈ G.neighborFinset p₆ ∩ R, ¬ G.Adj u w) := by
  classical
  intro S₈ R
  have hnd8 := hnodup
  simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
    not_false_eq_true, List.nodup_nil, and_self, and_true, ← ne_eq] at hnd8
  rcases hnd8 with ⟨⟨h01, h02, h03, h05, h06, h0x, h0y⟩, ⟨h12, h13, h15, h16, h1x, h1y⟩,
    ⟨h23, h25, h26, h2x, h2y⟩, ⟨h35, h36, h3x, h3y⟩, ⟨h56, h5x, h5y⟩, ⟨h6x, h6y⟩, hxy⟩
  have hS8_card : S₈.card = 8 := by
    rw [Finset.card_insert_of_notMem (by simp [h01, h02, h03, h05, h06, h0x, h0y]),
      Finset.card_insert_of_notMem (by simp [h12, h13, h15, h16, h1x, h1y]),
      Finset.card_insert_of_notMem (by simp [h23, h25, h26, h2x, h2y]),
      Finset.card_insert_of_notMem (by simp [h35, h36, h3x, h3y]),
      Finset.card_insert_of_notMem (by simp [h56, h5x, h5y]),
      Finset.card_insert_of_notMem (by simp [h6x, h6y]), Finset.card_pair hxy]
  have hR_card : R.card = 5 := by
    rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard, hS8_card]
  have hp5_c3 : (G.neighborFinset p₅ ∩ R).card = 3 :=
    nbr_p_compl_card3 hreg h05.symm h25.symm h35.symm h56 a0p5 hN1 hn52 hn53 hn5x hn5y hn56
  have hp6_c3 : (G.neighborFinset p₆ ∩ R).card = 3 := by
    have hswap : ({v₁, v₀, v₂, v₃, p₆, p₅, x, y} : Finset V) = S₈ := by
      dsimp only [S₈]; rw [Finset.insert_comm v₁ v₀]
      congr 3; rw [Finset.insert_comm p₆ p₅]
    have hR' : Finset.univ \ ({v₁, v₀, v₂, v₃, p₆, p₅, x, y} : Finset V) = R := by rw [hswap]
    rw [← hR']
    exact nbr_p_compl_card3 hreg h16.symm h26.symm h36.symm h56.symm a1p6 hN0
      hn62 hn63 hn6x hn6y (fun h ↦ hn56 h.symm)
  have hA_indep :
      ∀ {q₀ q₁ q₅ q₆ : V},
        [q₀, q₁, v₂, v₃, q₅, q₆, x, y].Nodup →
        G.Adj q₀ q₅ → G.Adj q₁ q₆ →
        ¬ G.Adj q₅ q₆ → ¬ G.Adj q₅ v₂ → ¬ G.Adj q₅ v₃ → ¬ G.Adj q₅ x → ¬ G.Adj q₅ y →
        ¬ G.Adj q₆ v₂ → ¬ G.Adj q₆ v₃ → ¬ G.Adj q₆ x → ¬ G.Adj q₆ y →
        (∀ z, G.Adj q₀ z ↔ z = q₁ ∨ z = v₂ ∨ z = v₃ ∨ z = q₅) →
        (∀ z, G.Adj q₁ z ↔ z = q₀ ∨ z = v₂ ∨ z = v₃ ∨ z = q₆) →
        (∀ z, G.Adj v₂ z ↔ z = q₀ ∨ z = q₁ ∨ z = x ∨ z = y) →
        (∀ z, G.Adj v₃ z ↔ z = q₀ ∨ z = q₁ ∨ z = x ∨ z = y) →
        (G.neighborFinset q₅ ∩ R).card = 3 → (G.neighborFinset q₆ ∩ R).card = 3 →
        R = Finset.univ \ {q₀, q₁, v₂, v₃, q₅, q₆, x, y} →
        ∀ u ∈ G.neighborFinset q₅ ∩ R, ∀ w ∈ G.neighborFinset q₅ ∩ R, ¬ G.Adj u w := by
    intro q₀ q₁ q₅ q₆ hnd_q aq05 aq16 nq56 nq52 nq53 nq5x nq5y nq62 nq63 nq6x nq6y
      hqN0 hqN1 hqN2 hqN3 hq5c hq6c hRq u hu w hw huw
    have hq_nd := hnd_q
    simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
      not_false_eq_true, List.nodup_nil, and_self, and_true, ← ne_eq] at hq_nd
    rcases hq_nd with ⟨⟨hq01, hq02, hq03, hq05, hq06, hq0x, hq0y⟩,
      ⟨hq12, hq13, hq15, hq16, hq1x, hq1y⟩, ⟨_, hq25, hq26, hq2x, hq2y⟩,
      ⟨hq35, hq36, hq3x, hq3y⟩, ⟨hq56, hq5x, hq5y⟩, ⟨hq6x, hq6y⟩, _⟩
    have huw_ne : u ≠ w := huw.ne
    let A := G.neighborFinset q₅ ∩ R
    have hA_sub : A ⊆ R := Finset.inter_subset_right
    obtain ⟨c, hcA, hcu, hcw, hA_eq⟩ := exists_third_in_triple hq5c hu hw huw_ne
    have hA_eq' : A = {u, w, c} := hA_eq
    obtain ⟨d₁, d₂, hd1R, hd2R, hd1A, hd2A, hd12, _⟩ :=
      mem_sdiff_pair_sub hA_sub hR_card hq5c
    have hcR : c ∈ R := hA_sub hcA
    have huR : u ∈ R := hA_sub hu
    have hwR : w ∈ R := hA_sub hw
    have ha5u : G.Adj q₅ u := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hu).1
    have ha5w : G.Adj q₅ w := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hw).1
    have ha5c : G.Adj q₅ c := (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hcA).1
    have hR_not_S8 : ∀ r ∈ R, r ≠ q₀ ∧ r ≠ q₁ ∧ r ≠ v₂ ∧ r ≠ v₃ ∧
        r ≠ q₅ ∧ r ≠ q₆ ∧ r ≠ x ∧ r ≠ y := fun r hr ↦ by
      rw [hRq] at hr
      simpa [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] using hr
    have hR_n0 : ∀ r ∈ R, ¬ G.Adj q₀ r := fun r hr h ↦ by
      rcases (hqN0 r).mp h with rfl | rfl | rfl | rfl
      exacts [(hR_not_S8 r hr).2.1 rfl, (hR_not_S8 r hr).2.2.1 rfl,
        (hR_not_S8 r hr).2.2.2.1 rfl, (hR_not_S8 r hr).2.2.2.2.1 rfl]
    have hR_n1 : ∀ r ∈ R, ¬ G.Adj q₁ r := fun r hr h ↦ by
      rcases (hqN1 r).mp h with rfl | rfl | rfl | rfl
      exacts [(hR_not_S8 r hr).1 rfl, (hR_not_S8 r hr).2.2.1 rfl,
        (hR_not_S8 r hr).2.2.2.1 rfl, (hR_not_S8 r hr).2.2.2.2.2.1 rfl]
    have hR_n2 : ∀ r ∈ R, ¬ G.Adj v₂ r := fun r hr h ↦ by
      rcases (hqN2 r).mp h with rfl | rfl | rfl | rfl
      exacts [(hR_not_S8 r hr).1 rfl, (hR_not_S8 r hr).2.1 rfl,
        (hR_not_S8 r hr).2.2.2.2.2.2.1 rfl, (hR_not_S8 r hr).2.2.2.2.2.2.2 rfl]
    have hR_n3 : ∀ r ∈ R, ¬ G.Adj v₃ r := fun r hr h ↦ by
      rcases (hqN3 r).mp h with rfl | rfl | rfl | rfl
      exacts [(hR_not_S8 r hr).1 rfl, (hR_not_S8 r hr).2.1 rfl,
        (hR_not_S8 r hr).2.2.2.2.2.2.1 rfl, (hR_not_S8 r hr).2.2.2.2.2.2.2 rfl]
    have hdu : d₁ ≠ u := fun h ↦ hd1A (hA_eq' ▸ h ▸ by simp)
    have hdw : d₁ ≠ w := fun h ↦ hd1A (hA_eq' ▸ h ▸ by simp)
    have hdc : d₁ ≠ c := fun h ↦ hd1A (hA_eq' ▸ h ▸ by simp)
    have hd2u : d₂ ≠ u := fun h ↦ hd2A (hA_eq' ▸ h ▸ by simp)
    have hd2w : d₂ ≠ w := fun h ↦ hd2A (hA_eq' ▸ h ▸ by simp)
    have hd2c : d₂ ≠ c := fun h ↦ hd2A (hA_eq' ▸ h ▸ by simp)
    have hR_eq5 : R = {u, w, c, d₁, d₂} := by
      have hsub' : ({u, w, c, d₁, d₂} : Finset V) ⊆ R := fun z hz ↦ by
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz
        rcases hz with rfl | rfl | rfl | rfl | rfl
        exacts [huR, hwR, hcR, hd1R, hd2R]
      have hc5 : ({u, w, c, d₁, d₂} : Finset V).card = 5 := by
        rw [Finset.card_insert_of_notMem (by simp [huw_ne, hcu.symm, hdu.symm, hd2u.symm]),
          Finset.card_insert_of_notMem (by simp [hcw.symm, hdw.symm, hd2w.symm]),
          Finset.card_insert_of_notMem (by simp [hdc.symm, hd2c.symm]), Finset.card_pair hd12]
      exact (Finset.eq_of_subset_of_card_le hsub' (by rw [hR_card, hc5])).symm
    have hSub_R : ∀ r ∈ R, G.neighborFinset r ⊆ {q₅, q₆, x, y} ∪ R := fun r hr z hz ↦ by
      have hz' := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
      by_cases hzS : z ∈ ({q₀, q₁, v₂, v₃, q₅, q₆, x, y} : Finset V)
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hzS
        rcases hzS with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
        · exact absurd hz'.symm (hR_n0 r hr)
        · exact absurd hz'.symm (hR_n1 r hr)
        · exact absurd hz'.symm (hR_n2 r hr)
        · exact absurd hz'.symm (hR_n3 r hr)
        · simp
        · simp
        · simp
        · simp
      · exact Finset.mem_union_right _ (hRq ▸ Finset.mem_sdiff.mpr ⟨Finset.mem_univ z, hzS⟩)
    have hM_disj_A : Disjoint ({q₆, x, y, d₁, d₂} : Finset V) {u, w, c} :=
      Finset.disjoint_left.mpr fun z hz1 hz2 ↦ by
        have hz2A : z ∈ A := hA_eq' ▸ hz2
        have hz2R : z ∈ R := hA_sub hz2A
        simp only [Finset.mem_insert, Finset.mem_singleton] at hz1
        rcases hz1 with rfl | rfl | rfl | rfl | rfl
        exacts [(hR_not_S8 z hz2R).2.2.2.2.2.1 rfl, (hR_not_S8 z hz2R).2.2.2.2.2.2.1 rfl,
          (hR_not_S8 z hz2R).2.2.2.2.2.2.2 rfl, hd1A hz2A, hd2A hz2A]
    have hM_card : ({q₆, x, y, d₁, d₂} : Finset V).card = 5 := by
      rw [Finset.card_insert_of_notMem (by simp [hq6x, hq6y,
            (hR_not_S8 d₁ hd1R).2.2.2.2.2.1.symm, (hR_not_S8 d₂ hd2R).2.2.2.2.2.1.symm]),
        Finset.card_insert_of_notMem (by simp [hxy,
          (hR_not_S8 d₁ hd1R).2.2.2.2.2.2.1.symm, (hR_not_S8 d₂ hd2R).2.2.2.2.2.2.1.symm]),
        Finset.card_insert_of_notMem (by simp [
          (hR_not_S8 d₁ hd1R).2.2.2.2.2.2.2.symm, (hR_not_S8 d₂ hd2R).2.2.2.2.2.2.2.symm]),
        Finset.card_pair hd12]
    have hq5_not_M : q₅ ∉ ({q₆, x, y, d₁, d₂} : Finset V) := by
      simp [hq56, hq5x, hq5y, (hR_not_S8 d₁ hd1R).2.2.2.2.1.symm,
        (hR_not_S8 d₂ hd2R).2.2.2.2.1.symm]
    have hq0_not_M : q₀ ∉ ({q₆, x, y, d₁, d₂} : Finset V) := by
      simp [hq06, hq0x, hq0y, (hR_not_S8 d₁ hd1R).1.symm, (hR_not_S8 d₂ hd2R).1.symm]
    have hq5_nM : ∀ m ∈ ({q₆, x, y, d₁, d₂} : Finset V), ¬ G.Adj q₅ m := fun m hm h ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with rfl | rfl | rfl | rfl | rfl
      exacts [nq56 h, nq5x h, nq5y h,
        hd1A (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h, hd1R⟩),
        hd2A (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr h, hd2R⟩)]
    have hq0_nM : ∀ m ∈ ({q₆, x, y, d₁, d₂} : Finset V), ¬ G.Adj q₀ m := fun m hm h ↦ by
      simp only [Finset.mem_insert, Finset.mem_singleton] at hm
      rcases hm with hm | hm | hm | hm | hm
      · rw [hm] at h; rcases (hqN0 q₆).mp h with h' | h' | h' | h'
        exacts [hq16 h'.symm, hq26 h'.symm, hq36 h'.symm, hq56 h'.symm]
      · rw [hm] at h; rcases (hqN0 x).mp h with h' | h' | h' | h'
        exacts [hq1x h'.symm, hq2x h'.symm, hq3x h'.symm, hq5x h'.symm]
      · rw [hm] at h; rcases (hqN0 y).mp h with h' | h' | h' | h'
        exacts [hq1y h'.symm, hq2y h'.symm, hq3y h'.symm, hq5y h'.symm]
      · rw [hm] at h; exact hR_n0 d₁ hd1R h
      · rw [hm] at h; exact hR_n0 d₂ hd2R h
    have hSub5 : ∀ r ∈ ({u, w, c, d₁, d₂} : Finset V),
        G.neighborFinset r ⊆ {q₅, q₆, x, y, u, w, c, d₁, d₂} := fun r hr z hz ↦ by
      have hz' := hSub_R r (hR_eq5 ▸ hr) hz
      rw [hR_eq5] at hz'
      rcases Finset.mem_union.mp hz' with hz1 | hz2
      · simp only [Finset.mem_insert, Finset.mem_singleton] at hz1 ⊢
        rcases hz1 with rfl | rfl | rfl | rfl
        · exact Or.inl rfl
        · exact Or.inr (Or.inl rfl)
        · exact Or.inr (Or.inr (Or.inl rfl))
        · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
      · exact Finset.mem_insert_of_mem (Finset.mem_insert_of_mem
          (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hz2)))
    have hnd12_base : [q₀, v₂, v₃, q₅, q₆, x, y, u, w, c, d₁, d₂].Nodup := by
      have hu_n := hR_not_S8 u huR; have hw_n := hR_not_S8 w hwR; have hc_n := hR_not_S8 c hcR
      have hd1_n := hR_not_S8 d₁ hd1R; have hd2_n := hR_not_S8 d₂ hd2R
      simp only [List.nodup_cons, List.mem_cons, List.not_mem_nil, or_false, not_or,
        not_false_eq_true, List.nodup_nil, and_self, and_true, ← ne_eq]
      exact ⟨⟨hq02, hq03, hq05, hq06, hq0x, hq0y, hu_n.1.symm, hw_n.1.symm, hc_n.1.symm,
          hd1_n.1.symm, hd2_n.1.symm⟩,
        ⟨h23, hq25, hq26, hq2x, hq2y, hu_n.2.2.1.symm, hw_n.2.2.1.symm, hc_n.2.2.1.symm,
          hd1_n.2.2.1.symm, hd2_n.2.2.1.symm⟩,
        ⟨hq35, hq36, hq3x, hq3y, hu_n.2.2.2.1.symm, hw_n.2.2.2.1.symm, hc_n.2.2.2.1.symm,
          hd1_n.2.2.2.1.symm, hd2_n.2.2.2.1.symm⟩,
        ⟨hq56, hq5x, hq5y, hu_n.2.2.2.2.1.symm, hw_n.2.2.2.2.1.symm, hc_n.2.2.2.2.1.symm,
          hd1_n.2.2.2.2.1.symm, hd2_n.2.2.2.2.1.symm⟩,
        ⟨hq6x, hq6y, hu_n.2.2.2.2.2.1.symm, hw_n.2.2.2.2.2.1.symm, hc_n.2.2.2.2.2.1.symm,
          hd1_n.2.2.2.2.2.1.symm, hd2_n.2.2.2.2.2.1.symm⟩,
        ⟨hxy, hu_n.2.2.2.2.2.2.1.symm, hw_n.2.2.2.2.2.2.1.symm, hc_n.2.2.2.2.2.2.1.symm,
          hd1_n.2.2.2.2.2.2.1.symm, hd2_n.2.2.2.2.2.2.1.symm⟩,
        ⟨hu_n.2.2.2.2.2.2.2.symm, hw_n.2.2.2.2.2.2.2.symm, hc_n.2.2.2.2.2.2.2.symm,
          hd1_n.2.2.2.2.2.2.2.symm, hd2_n.2.2.2.2.2.2.2.symm⟩,
        ⟨huw_ne, hcu.symm, hdu.symm, hd2u.symm⟩, ⟨hcw.symm, hdw.symm, hd2w.symm⟩,
        ⟨hdc.symm, hd2c.symm⟩, hd12⟩
    by_cases hcu_adj : G.Adj c u
    · by_cases hcw_adj : G.Adj c w
      · exact diamond_no_c4 ho3 (hR_not_S8 u huR).2.2.2.2.1.symm (hR_not_S8 w hwR).2.2.2.2.1.symm
          (hR_not_S8 c hcR).2.2.2.2.1.symm huw_ne hcu.symm hcw.symm ha5u ha5w ha5c huw hcu_adj.symm
          hcw_adj.symm
      · have hnd12 : [q₀, v₂, v₃, q₅, q₆, x, y, u, c, w, d₁, d₂].Nodup :=
          ((List.Perm.swap c w [d₁, d₂]).cons u |>.cons y |>.cons x |>.cons q₆ |>.cons q₅
            |>.cons v₃ |>.cons v₂ |>.cons q₀).nodup_iff.mp hnd12_base
        have hSub5' : ∀ r ∈ ({u, c, w, d₁, d₂} : Finset V),
            G.neighborFinset r ⊆ {q₅, q₆, x, y, u, c, w, d₁, d₂} := fun r hr z hz ↦ by
          have hr' : r ∈ ({u, w, c, d₁, d₂} : Finset V) := by
            rwa [show ({u, w, c, d₁, d₂} : Finset V) = {u, c, w, d₁, d₂} by
              congr 1; exact Finset.insert_comm w c {d₁, d₂}]
          have hz' := hSub5 r hr' hz
          rwa [show ({q₅, q₆, x, y, u, w, c, d₁, d₂} : Finset V) =
              {q₅, q₆, x, y, u, c, w, d₁, d₂} by
            congr 5; exact Finset.insert_comm w c {d₁, d₂}] at hz'
        exact case_two_edge_in_A_impossible hreg ho3 hnd12 aq05 ha5u ha5c ha5w
          a2x a2y a3x a3y hcu_adj.symm huw hcw_adj
          hq0_nM (hR_n0 u huR) (hR_n0 c hcR) (hR_n0 w hwR)
          hq5_nM (hR_n2 d₁ hd1R) (hR_n2 d₂ hd2R) (hR_n3 d₁ hd1R) (hR_n3 d₂ hd2R)
          (by rw [show ({u, c, w, d₁, d₂} : Finset V) = {u, w, c, d₁, d₂} by
            congr 1; exact Finset.insert_comm c w {d₁, d₂}, ← hR_eq5]; exact hq6c) hSub5'
    · by_cases hcw_adj : G.Adj c w
      · have hnd12 : [q₀, v₂, v₃, q₅, q₆, x, y, w, u, c, d₁, d₂].Nodup :=
          ((List.Perm.swap w u [c, d₁, d₂]).cons y |>.cons x |>.cons q₆ |>.cons q₅ |>.cons v₃
            |>.cons v₂ |>.cons q₀).nodup_iff.mp hnd12_base
        have hSub5' : ∀ r ∈ ({w, u, c, d₁, d₂} : Finset V),
            G.neighborFinset r ⊆ {q₅, q₆, x, y, w, u, c, d₁, d₂} := fun r hr z hz ↦ by
          have hr' : r ∈ ({u, w, c, d₁, d₂} : Finset V) := by
            rwa [Finset.insert_comm u w {c, d₁, d₂}]
          have hz' := hSub5 r hr' hz
          rwa [show ({q₅, q₆, x, y, u, w, c, d₁, d₂} : Finset V) =
              {q₅, q₆, x, y, w, u, c, d₁, d₂} by
            congr 4; exact Finset.insert_comm u w {c, d₁, d₂}] at hz'
        exact case_two_edge_in_A_impossible hreg ho3 hnd12 aq05 ha5w ha5u ha5c
          a2x a2y a3x a3y huw.symm hcw_adj.symm (fun h ↦ hcu_adj h.symm)
          hq0_nM (hR_n0 w hwR) (hR_n0 u huR) (hR_n0 c hcR)
          hq5_nM (hR_n2 d₁ hd1R) (hR_n2 d₂ hd2R) (hR_n3 d₁ hd1R) (hR_n3 d₂ hd2R)
          (by rw [Finset.insert_comm w u {c, d₁, d₂}, ← hR_eq5]; exact hq6c) hSub5'
      · exact case_one_edge_in_A_impossible hreg ho3 hM_card huw_ne hcu.symm hcw.symm
          (hR_not_S8 u huR).2.2.2.2.1 (hR_not_S8 w hwR).2.2.2.2.1
          (hR_not_S8 u huR).1 (hR_not_S8 w hwR).1 hq05.symm
          ha5u ha5w ha5c aq05 huw (fun h ↦ hcu_adj h.symm) (fun h ↦ hcw_adj h.symm)
          (hR_n0 u huR) (hR_n0 w hwR) hM_disj_A hq5_not_M hq0_not_M hq5_nM hq0_nM
          (fun z hz ↦ by
            have hz' := hSub5 u (by simp) hz
            have hza := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
            rcases hz' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact absurd hza (G.loopless.irrefl _)
            · exact Or.inl (Or.inr rfl)
            · exact absurd hza.symm hcu_adj
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
          (fun z hz ↦ by
            have hz' := hSub5 w (by simp) hz
            have hza := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
            rcases hz' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inl (Or.inl rfl)
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact Or.inl (Or.inr rfl)
            · exact absurd hza (G.loopless.irrefl _)
            · exact absurd hza.symm hcw_adj
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
          (fun z hz ↦ by
            have hz' := hSub5 c (by simp) hz
            have hza := (SimpleGraph.mem_neighborFinset _ _ _).mp hz
            simp only [Finset.mem_union, Finset.mem_insert, Finset.mem_singleton] at hz' ⊢
            rcases hz' with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
            · exact Or.inl rfl
            · exact Or.inr (Or.inl rfl)
            · exact Or.inr (Or.inr (Or.inl rfl))
            · exact Or.inr (Or.inr (Or.inr (Or.inl rfl)))
            · exact absurd hza hcu_adj
            · exact absurd hza hcw_adj
            · exact absurd hza (G.loopless.irrefl _)
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inl rfl))))
            · exact Or.inr (Or.inr (Or.inr (Or.inr (Or.inr rfl)))))
  refine ⟨hA_indep hnodup a0p5 a1p6 hn56 hn52 hn53 hn5x hn5y hn62 hn63 hn6x hn6y
      hN0 hN1 hN2 hN3 hp5_c3 hp6_c3 rfl, ?_⟩
  have hnodup_swap : [v₁, v₀, v₂, v₃, p₆, p₅, x, y].Nodup := by
    have h1 := List.Perm.swap v₁ v₀ [v₂, v₃, p₅, p₆, x, y]
    have h2 := ((List.Perm.swap p₆ p₅ [x, y]).cons v₃ |>.cons v₂ |>.cons v₀ |>.cons v₁)
    exact (h1.trans h2).nodup_iff.mp hnodup
  have hS_swap : ({v₁, v₀, v₂, v₃, p₆, p₅, x, y} : Finset V) = S₈ := by
    dsimp only [S₈]; rw [Finset.insert_comm v₁ v₀]
    congr 4; exact Finset.insert_comm p₆ p₅ {x, y}
  exact hA_indep hnodup_swap a1p6 a0p5 (fun h ↦ hn56 h.symm) hn62 hn63 hn6x hn6y
    hn52 hn53 hn5x hn5y hN1 hN0
    (fun z ↦ by simpa [or_assoc, or_left_comm, or_comm, eq_comm] using hN2 z)
    (fun z ↦ by simpa [or_assoc, or_left_comm, or_comm, eq_comm] using hN3 z)
    hp6_c3 hp5_c3 (by rw [hS_swap])

end Papers.arxiv_2509_26135
