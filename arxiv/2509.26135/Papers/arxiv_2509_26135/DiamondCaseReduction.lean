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
# Diamond Case Support Lemmas (6-Vertex Cut & `O_3` Tuple Eliminators)

Shared helper lemmas for the Case 3 diamond analysis of connected 13-vertex 4-regular `O_3`-free
graphs (`six_vertex_two_exit_impossible` and direct `C_4`, `H_5`, `K_5`, `A_6` tuple eliminators).

## Main declarations

* `Papers.arxiv_2509_26135.six_vertex_two_exit_impossible`
* `Papers.arxiv_2509_26135.diamond_no_c4`, `Papers.arxiv_2509_26135.diamond_no_house`,
  `Papers.arxiv_2509_26135.diamond_no_kite`, `Papers.arxiv_2509_26135.diamond_no_a6`

## Source correspondence

* Section III.C.2, Table 1 of `GUPB-forbidden-induced-arXiv-v2.tex`
  (`arXiv:2509.26135v3`).
-/

@[expose] public section

namespace Papers.arxiv_2509_26135

open Finset SimpleGraph

/-! ### 1. Six-Vertex Complement Matching Lemma (Shared by Cases 3A and 3B) -/

private def mkEmb4D {V : Type*} {G : SimpleGraph V}
    (v : Fin 4 → V) (hinj : Function.Injective v)
    (hadj : ∀ i j : Fin 4, i < j → (G.Adj (v i) (v j) ↔ clique4Graph.Adj i j)) :
    clique4Graph ↪g G where
  toFun := v
  inj' := hinj
  map_rel_iff' := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hadj i j hij
    · simp [SimpleGraph.irrefl]
    · rw [G.adj_comm, clique4Graph.adj_comm]; exact hadj j i hij

private def mkEmbH5D {V : Type*} {G : SimpleGraph V}
    (v : Fin 5 → V) (hinj : Function.Injective v)
    (hadj : ∀ i j : Fin 5, i < j → (G.Adj (v i) (v j) ↔ houseGraph.Adj i j)) :
    houseGraph ↪g G where
  toFun := v
  inj' := hinj
  map_rel_iff' := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hadj i j hij
    · simp [SimpleGraph.irrefl]
    · rw [G.adj_comm, houseGraph.adj_comm]; exact hadj j i hij

private def mkEmbK5D {V : Type*} {G : SimpleGraph V}
    (v : Fin 5 → V) (hinj : Function.Injective v)
    (hadj : ∀ i j : Fin 5, i < j → (G.Adj (v i) (v j) ↔ kiteGraph.Adj i j)) :
    kiteGraph ↪g G where
  toFun := v
  inj' := hinj
  map_rel_iff' := by
    intro i j
    rcases lt_trichotomy i j with hij | rfl | hij
    · exact hadj i j hij
    · simp [SimpleGraph.irrefl]
    · rw [G.adj_comm, kiteGraph.adj_comm]; exact hadj j i hij

/-- On a 6-vertex set `R` inside an `O_3`-free graph where `p₅ ∉ R` hits `s₅ ∈ R` and misses
`R \ {s₅}`, and the degrees inside `R` match a 2-edge exit cut (`(2,4,4,4,4,4)` if `s₅ = s₆` or
`(3,3,4,4,4,4)` if `s₅ ≠ s₆`), `O_3`-freeness yields a contradiction (`C_4` or `K_5`). -/
theorem six_vertex_two_exit_impossible {V : Type*} [Fintype V] [DecidableEq V]
    {G : SimpleGraph V} [DecidableRel G.Adj] (ho3 : IsO3Free G)
    (R : Finset V) (hR : R.card = 6) (p₅ : V) (hp5R : p₅ ∉ R) (s₅ s₆ : V)
    (hs5R : s₅ ∈ R) (hs6R : s₆ ∈ R) (hp5s5 : G.Adj p₅ s₅)
    (hp5_only : ∀ r ∈ R, r ≠ s₅ → ¬ G.Adj p₅ r)
    (hdeg_R : ∀ r ∈ R, (G.neighborFinset r ∩ R).card =
      if s₅ = s₆ then (if r = s₅ then 2 else 4)
      else (if r = s₅ ∨ r = s₆ then 3 else 4)) : False := by
  have no_k4 : ∀ v0 v1 v2 v3 : V, v0 ≠ v1 → v0 ≠ v2 → v0 ≠ v3 → v1 ≠ v2 → v1 ≠ v3 → v2 ≠ v3 →
      G.Adj v0 v1 → G.Adj v0 v2 → G.Adj v0 v3 → G.Adj v1 v2 → G.Adj v1 v3 → G.Adj v2 v3 →
      False :=
    fun v0 v1 v2 v3 h01 h02 h03 h12 h13 h23 a01 a02 a03 a12 a13 a23 ↦
      ho3.1.false (mkEmb4D ![v0, v1, v2, v3]
        (fun i j hij ↦ by
          rcases i with ⟨i, hi⟩; rcases j with ⟨j, hj⟩
          interval_cases i <;> interval_cases j <;> first
            | rfl | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h03
            | exact absurd hij h12 | exact absurd hij h13 | exact absurd hij h23
            | exact absurd hij.symm h01 | exact absurd hij.symm h02
            | exact absurd hij.symm h03 | exact absurd hij.symm h12
            | exact absurd hij.symm h13 | exact absurd hij.symm h23)
        fun i j hij ↦ by
          fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
            dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
          exacts [iff_of_true a01 (by decide), iff_of_true a02 (by decide),
            iff_of_true a03 (by decide), iff_of_true a12 (by decide),
            iff_of_true a13 (by decide), iff_of_true a23 (by decide)])
  have sum_inter : ∀ (S T : Finset V),
      ∑ u ∈ S, (G.neighborFinset u ∩ T).card = ∑ v ∈ T, (G.neighborFinset v ∩ S).card := by
    intro S T
    have h1 : ∀ u ∈ S, (G.neighborFinset u ∩ T).card =
        ∑ v ∈ T, if G.Adj u v then 1 else 0 := fun u _ ↦ by
      rw [← Finset.card_filter]; congr 1; ext v; simp [SimpleGraph.mem_neighborFinset, and_comm]
    have h2 : ∀ v ∈ T, (G.neighborFinset v ∩ S).card =
        ∑ u ∈ S, if G.Adj u v then 1 else 0 := fun v _ ↦ by
      rw [← Finset.card_filter]; congr 1; ext u
      simp [SimpleGraph.mem_neighborFinset, G.adj_comm, and_comm]
    rw [Finset.sum_congr rfl h1, Finset.sum_congr rfl h2, Finset.sum_comm]
  have compl_deg_sum : ∀ (S : Finset V) (k : ℕ), S.card = k →
      ∀ s ∈ S, (G.neighborFinset s ∩ S).card +
        ((S \ {s}) \ G.neighborFinset s).card + 1 = k := by
    intro S k hk s hs
    have hS1 : (S \ {s}).card = k - 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hs),
        Finset.card_singleton, hk]
    have hpart := Finset.card_sdiff_add_card_inter (S \ {s}) (G.neighborFinset s)
    have hint : (S \ {s}) ∩ G.neighborFinset s = G.neighborFinset s ∩ S := by
      ext q; simp only [Finset.mem_inter, Finset.mem_sdiff, Finset.mem_singleton,
        SimpleGraph.mem_neighborFinset]
      refine ⟨fun ⟨⟨hqS, _⟩, hsq⟩ ↦ ⟨hsq, hqS⟩, fun ⟨hsq, hqS⟩ ↦ ⟨⟨hqS, fun h ↦ by
        subst h; exact G.loopless.irrefl _ hsq⟩, hsq⟩⟩
    rw [hint, hS1] at hpart
    have hpos : 1 ≤ k := hk ▸ Finset.card_pos.mpr ⟨s, hs⟩
    omega
  by_cases h56 : s₅ = s₆
  · subst h56
    let Q := R \ {s₅}
    have hQ_card : Q.card = 5 := by
      dsimp only [Q]
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hs5R),
        Finset.card_singleton, hR]
    have hs5_deg : (G.neighborFinset s₅ ∩ Q).card = 2 := by
      have : G.neighborFinset s₅ ∩ Q = G.neighborFinset s₅ ∩ R := by
        ext q; simp only [Finset.mem_inter, Q, Finset.mem_sdiff, Finset.mem_singleton,
          SimpleGraph.mem_neighborFinset]
        exact ⟨fun ⟨h1, h2, _⟩ ↦ ⟨h1, h2⟩,
          fun ⟨h1, h2⟩ ↦ ⟨h1, h2, fun h ↦ by subst h; exact G.loopless.irrefl _ h1⟩⟩
      simpa [this] using hdeg_R s₅ hs5R
    have hsum_s5Q : ∑ r ∈ Q, (G.neighborFinset r ∩ {s₅}).card = 2 := by
      rw [← sum_inter, Finset.sum_singleton]; exact hs5_deg
    have hdeg_Q : ∀ r ∈ Q, (G.neighborFinset r ∩ Q).card +
        (if G.Adj r s₅ then 1 else 0) = 4 := by
      intro r hr
      have hrR : r ∈ R := (Finset.mem_sdiff.mp hr).1
      have hne : r ≠ s₅ := Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp hr).2
      have hsub : G.neighborFinset r ∩ R =
          (G.neighborFinset r ∩ Q) ∪ (G.neighborFinset r ∩ {s₅}) := by
        ext q; simp only [Finset.mem_inter, Finset.mem_union, Q, Finset.mem_sdiff,
          Finset.mem_singleton]
        by_cases hqs5 : q = s₅ <;> simp [hqs5, hs5R]
      have hdisj : Disjoint (G.neighborFinset r ∩ Q) (G.neighborFinset r ∩ {s₅}) :=
        Finset.disjoint_left.mpr fun q hq1 hq2 ↦ by
          simp only [Finset.mem_inter, Q, Finset.mem_sdiff, Finset.mem_singleton] at hq1 hq2
          exact hq1.2.2 hq2.2
      have hcardR := hdeg_R r hrR
      simp only [ite_true] at hcardR
      split_ifs at hcardR with hreq
      · exact absurd hreq hne
      · rw [hsub, Finset.card_union_of_disjoint hdisj] at hcardR
        have hint : (G.neighborFinset r ∩ {s₅}).card = if G.Adj r s₅ then 1 else 0 := by
          split_ifs with hadj
          · rw [Finset.card_eq_one]
            exact ⟨s₅, by ext q; simp [SimpleGraph.mem_neighborFinset, hadj]⟩
          · rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
            intro q hq; simp only [Finset.mem_inter, Finset.mem_singleton,
              SimpleGraph.mem_neighborFinset] at hq; exact hadj (hq.2 ▸ hq.1)
        rw [hint] at hcardR
        omega
    have hnon_Q_sum : ∑ r ∈ Q, ((Q \ {r}) \ G.neighborFinset r).card = 2 := by
      have hstep : ∀ r ∈ Q, ((Q \ {r}) \ G.neighborFinset r).card =
          if G.Adj r s₅ then 1 else 0 := fun r hr ↦ by
        have h1 := compl_deg_sum Q 5 hQ_card r hr
        have h2 := hdeg_Q r hr
        split_ifs at h2 ⊢ <;> omega
      rw [Finset.sum_congr rfl hstep]
      have heq : ∀ r ∈ Q, (if G.Adj r s₅ then 1 else 0) = (G.neighborFinset r ∩ {s₅}).card := by
        intro r _
        split_ifs with h
        · rw [eq_comm, Finset.card_eq_one]
          exact ⟨s₅, by ext q; simp [SimpleGraph.mem_neighborFinset, h]⟩
        · rw [eq_comm, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
          intro q hq; simp only [Finset.mem_inter, Finset.mem_singleton,
            SimpleGraph.mem_neighborFinset] at hq; exact h (hq.2 ▸ hq.1)
      rw [Finset.sum_congr rfl heq]; exact hsum_s5Q
    obtain ⟨a, haQ, ha_pos⟩ : ∃ a ∈ Q, 0 < ((Q \ {a}) \ G.neighborFinset a).card := by
      by_contra hnone
      have hle : ∀ r ∈ Q, ((Q \ {r}) \ G.neighborFinset r).card = 0 := fun r hr ↦
        Nat.eq_zero_of_le_zero (by by_contra hp; exact hnone ⟨r, hr, Nat.pos_of_ne_zero (by omega)⟩)
      have : ∑ r ∈ Q, ((Q \ {r}) \ G.neighborFinset r).card = 0 := Finset.sum_eq_zero hle
      omega
    obtain ⟨b, hb_mem⟩ := Finset.card_pos.mp ha_pos
    have hba : b ≠ a := fun h ↦ by simp [h] at hb_mem
    have hbQ : b ∈ Q := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hb_mem).1).1
    have hnab : ¬ G.Adj a b := fun h ↦
      (Finset.mem_sdiff.mp hb_mem).2 ((SimpleGraph.mem_neighborFinset _ _ _).mpr h)
    have hdeg_a : ((Q \ {a}) \ G.neighborFinset a).card = 1 := by
      have h1 := compl_deg_sum Q 5 hQ_card a haQ
      have h2 := hdeg_Q a haQ
      split_ifs at h2 <;> omega
    have hdeg_b : 1 ≤ ((Q \ {b}) \ G.neighborFinset b).card := by
      refine Finset.card_pos.mpr ⟨a, Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨haQ, Finset.mem_singleton.not.mpr hba.symm⟩,
        fun h ↦ hnab ((SimpleGraph.mem_neighborFinset _ _ _).mp h).symm⟩⟩
    have hrest_zero : ∀ r ∈ Q, r ≠ a → r ≠ b →
        ((Q \ {r}) \ G.neighborFinset r).card = 0 := by
      intro r hr hra hrb
      by_contra hnz
      have hsum_ge : ((Q \ {a}) \ G.neighborFinset a).card +
          ((Q \ {b}) \ G.neighborFinset b).card +
          ((Q \ {r}) \ G.neighborFinset r).card ≤
          ∑ q ∈ Q, ((Q \ {q}) \ G.neighborFinset q).card := by
        have h3 : ∑ q ∈ ({a, b, r} : Finset V), ((Q \ {q}) \ G.neighborFinset q).card ≤
            ∑ q ∈ Q, ((Q \ {q}) \ G.neighborFinset q).card :=
          Finset.sum_le_sum_of_subset (Finset.insert_subset_iff.mpr
            ⟨haQ, Finset.insert_subset_iff.mpr ⟨hbQ, Finset.singleton_subset_iff.mpr hr⟩⟩)
        rw [Finset.sum_insert (by simp [hba.symm, hra.symm]),
          Finset.sum_insert (by simp [hrb.symm]), Finset.sum_singleton] at h3
        omega
      omega
    have hc4 : (Q \ {a}).card = 4 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr haQ),
        Finset.card_singleton, hQ_card]
    have hc3 : ((Q \ {a}) \ {b}).card = 3 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr
        (Finset.mem_sdiff.mpr ⟨hbQ, Finset.mem_singleton.not.mpr hba⟩)), Finset.card_singleton, hc4]
    obtain ⟨w₀, h0⟩ := Finset.card_pos.mp (by omega : 0 < ((Q \ {a}) \ {b}).card)
    have h0_mem : w₀ ∈ Q \ {a} ∧ w₀ ≠ b := by simpa using h0
    have hw0Q : w₀ ∈ Q := (Finset.mem_sdiff.mp h0_mem.1).1
    have h0a : w₀ ≠ a := by simpa using (Finset.mem_sdiff.mp h0_mem.1).2
    have h0b : w₀ ≠ b := h0_mem.2
    have hc2 : (((Q \ {a}) \ {b}) \ {w₀}).card = 2 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h0),
        Finset.card_singleton, hc3]
    obtain ⟨w₁, h1⟩ := Finset.card_pos.mp (by omega : 0 < (((Q \ {a}) \ {b}) \ {w₀}).card)
    have h1_mem : w₁ ∈ (Q \ {a}) \ {b} ∧ w₁ ≠ w₀ := by simpa using h1
    have hw1Q : w₁ ∈ Q := (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1_mem.1).1).1
    have h1a : w₁ ≠ a := by simpa using (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h1_mem.1).1).2
    have h1b : w₁ ≠ b := by simpa using (Finset.mem_sdiff.mp h1_mem.1).2
    have h10 : w₁ ≠ w₀ := h1_mem.2
    have hc1 : ((((Q \ {a}) \ {b}) \ {w₀}) \ {w₁}).card = 1 := by
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr h1),
        Finset.card_singleton, hc2]
    obtain ⟨w₂, h2⟩ := Finset.card_pos.mp (by omega : 0 < ((((Q \ {a}) \ {b}) \ {w₀}) \ {w₁}).card)
    have h2_mem : w₂ ∈ ((Q \ {a}) \ {b}) \ {w₀} ∧ w₂ ≠ w₁ := by simpa using h2
    have hw2Q : w₂ ∈ Q :=
      (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2_mem.1).1).1).1
    have h2a : w₂ ≠ a := by
      simpa using (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2_mem.1).1).1).2
    have h2b : w₂ ≠ b := by simpa using (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h2_mem.1).1).2
    have h20 : w₂ ≠ w₀ := by simpa using (Finset.mem_sdiff.mp h2_mem.1).2
    have h21 : w₂ ≠ w₁ := h2_mem.2
    have hadj_all : ∀ x ∈ Q, x ≠ a → x ≠ b → ∀ y ∈ Q, y ≠ x → G.Adj x y := by
      intro x hx hxa hxb y hy hyx
      by_contra hn
      have hz := hrest_zero x hx hxa hxb
      rw [Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem] at hz
      exact hz y (Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hy, Finset.mem_singleton.not.mpr hyx⟩,
        fun hm ↦ hn ((SimpleGraph.mem_neighborFinset _ _ _).mp hm)⟩)
    exact no_k4 b w₀ w₁ w₂ h0b.symm h1b.symm h2b.symm h10.symm h20.symm h21.symm
      (hadj_all w₀ hw0Q h0a h0b b hbQ h0b.symm).symm
      (hadj_all w₁ hw1Q h1a h1b b hbQ h1b.symm).symm
      (hadj_all w₂ hw2Q h2a h2b b hbQ h2b.symm).symm
      (hadj_all w₀ hw0Q h0a h0b w₁ hw1Q h10)
      (hadj_all w₀ hw0Q h0a h0b w₂ hw2Q h20)
      (hadj_all w₁ hw1Q h1a h1b w₂ hw2Q h21)
  · have hnondeg : ∀ r ∈ R, ((R \ {r}) \ G.neighborFinset r).card =
        if r = s₅ ∨ r = s₆ then 2 else 1 := fun r hr ↦ by
      have h1 := compl_deg_sum R 6 hR r hr
      have h2 := hdeg_R r hr
      simp only [h56, ite_false] at h2
      split_ifs at h2 ⊢ <;> omega
    let W := G.neighborFinset s₅ ∩ R
    let U := (R \ {s₅}) \ G.neighborFinset s₅
    have hW_card : W.card = 3 := by
      have h2 := hdeg_R s₅ hs5R
      simp only [h56, ite_false, true_or, ite_true] at h2
      exact h2
    have hU_card : U.card = 2 := by simpa [U] using hnondeg s₅ hs5R
    have hU_sub : U ⊆ R := fun q hq ↦ (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp hq).1).1
    have hW_sub : W ⊆ R := Finset.inter_subset_right
    have hs5_not_U : s₅ ∉ U := fun h ↦ by simp [U] at h
    have hs5_not_W : s₅ ∉ W := fun h ↦
      G.loopless.irrefl s₅ ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp h).1)
    have hUW_disj : Disjoint U W := Finset.disjoint_left.mpr fun q hqU hqW ↦
      (Finset.mem_sdiff.mp hqU).2
        ((SimpleGraph.mem_neighborFinset _ _ _).mpr
          ((SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hqW).1))
    have hR_part : R = insert s₅ (U ∪ W) := by
      apply Finset.eq_of_subset_of_card_le
      · intro q hqR
        by_cases hqs : q = s₅
        · simp [hqs]
        · by_cases hadj : G.Adj s₅ q
          · exact Finset.mem_insert_of_mem (Finset.mem_union_right _
              (Finset.mem_inter.mpr ⟨(SimpleGraph.mem_neighborFinset _ _ _).mpr hadj, hqR⟩))
          · exact Finset.mem_insert_of_mem (Finset.mem_union_left _
              (Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hqR, Finset.mem_singleton.not.mpr hqs⟩,
                fun hm ↦ hadj ((SimpleGraph.mem_neighborFinset _ _ _).mp hm)⟩))
      · have hs_not : s₅ ∉ U ∪ W := fun h ↦ (Finset.mem_union.mp h).elim hs5_not_U hs5_not_W
        rw [Finset.card_insert_of_notMem hs_not, Finset.card_union_of_disjoint hUW_disj,
          hU_card, hW_card, hR]
    have hs5_nadj_U : ∀ u ∈ U, ¬ G.Adj s₅ u := fun u hu h ↦
      (Finset.mem_sdiff.mp hu).2 ((SimpleGraph.mem_neighborFinset _ _ _).mpr h)
    have hs5_adj_W : ∀ w ∈ W, G.Adj s₅ w := fun w hw ↦
      (SimpleGraph.mem_neighborFinset _ _ _).mp (Finset.mem_inter.mp hw).1
    have h_edge_count_U : ∀ q ∈ U, ((R \ {q}) \ G.neighborFinset q).card =
        if q = s₆ then 2 else 1 := fun q hq ↦ by
      have hqR := hU_sub hq
      have hne5 : q ≠ s₅ := fun h ↦ hs5_not_U (h ▸ hq)
      simpa [hne5] using hnondeg q hqR
    have hnon_eq : ∀ {q : V} {S : Finset V}, S ⊆ (R \ {q}) \ G.neighborFinset q →
        S.card = ((R \ {q}) \ G.neighborFinset q).card →
        ∀ x ∈ R, x ≠ q → x ∉ S → G.Adj q x := by
      intro q S hsub hsc x hxR hxq hxS
      by_contra hnq
      have hxin : x ∈ (R \ {q}) \ G.neighborFinset q := Finset.mem_sdiff.mpr
        ⟨Finset.mem_sdiff.mpr ⟨hxR, Finset.mem_singleton.not.mpr hxq⟩,
          fun hm ↦ hnq ((SimpleGraph.mem_neighborFinset _ _ _).mp hm)⟩
      have heq := Finset.eq_of_subset_of_card_le hsub (by omega)
      exact hxS (heq ▸ hxin)
    have h_no_s6_U : s₆ ∉ U := by
      intro hs6U
      obtain ⟨u₀, hu₀U, hs6u0, hU_eq⟩ : ∃ u₀, u₀ ∈ U ∧ u₀ ≠ s₆ ∧ U = {u₀, s₆} := by
        obtain ⟨a, b, hab, hU⟩ := Finset.card_eq_two.mp hU_card
        have hm : s₆ ∈ ({a, b} : Finset V) := hU ▸ hs6U
        rcases Finset.mem_insert.mp hm with rfl | hb
        · exact ⟨b, hU ▸ by simp, hab.symm, hU.trans (Finset.pair_comm s₆ b)⟩
        · rw [Finset.mem_singleton] at hb; subst hb
          exact ⟨a, hU ▸ by simp, hab, hU⟩
      have hu₀R : u₀ ∈ R := hU_sub hu₀U
      have hu₀_not_s5 : u₀ ≠ s₅ := fun h ↦ hs5_not_U (h ▸ hu₀U)
      have hu₀_sub : ({s₅} : Finset V) ⊆ (R \ {u₀}) \ G.neighborFinset u₀ := by
        intro q hq; rw [Finset.mem_singleton] at hq; subst hq
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
          ⟨hs5R, Finset.mem_singleton.not.mpr hu₀_not_s5.symm⟩,
          fun hm ↦ hs5_nadj_U u₀ hu₀U ((SimpleGraph.mem_neighborFinset _ _ _).mp hm).symm⟩
      have hu₀_adj : ∀ x ∈ R, x ≠ u₀ → x ≠ s₅ → G.Adj u₀ x := fun x hxR hxu hx5 ↦
        hnon_eq hu₀_sub (by
          have h2 := h_edge_count_U u₀ hu₀U
          simp [hs6u0] at h2; exact h2.symm)
          x hxR hxu (by simp [hx5])
      have hs₆_not_W : s₆ ∉ W := Finset.disjoint_left.mp hUW_disj hs6U
      have h_s6_nW_le : (W \ G.neighborFinset s₆).card ≤ 1 := by
        have hsub : insert s₅ (W \ G.neighborFinset s₆) ⊆ (R \ {s₆}) \ G.neighborFinset s₆ := by
          intro q hq; rcases Finset.mem_insert.mp hq with rfl | hqW
          · exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
              ⟨hs5R, Finset.mem_singleton.not.mpr h56⟩,
              fun hm ↦ hs5_nadj_U s₆ hs6U ((SimpleGraph.mem_neighborFinset _ _ _).mp hm).symm⟩
          · have hqWm := (Finset.mem_sdiff.mp hqW).1
            exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr ⟨hW_sub hqWm,
              Finset.mem_singleton.not.mpr fun h ↦ hs₆_not_W (h ▸ hqWm)⟩,
              (Finset.mem_sdiff.mp hqW).2⟩
        have hnot5 : s₅ ∉ W \ G.neighborFinset s₆ := fun h ↦ hs5_not_W (Finset.mem_sdiff.mp h).1
        have hc := Finset.card_le_card hsub
        have h2 := h_edge_count_U s₆ hs6U
        simp only [ite_true] at h2
        rw [Finset.card_insert_of_notMem hnot5, h2] at hc; omega
      have hw_sum : ∑ w ∈ W, ((R \ {w}) \ G.neighborFinset w).card = 3 := by
        have hstep : ∀ w ∈ W, ((R \ {w}) \ G.neighborFinset w).card = 1 := fun w hw ↦ by
          have hw5 : w ≠ s₅ := fun h ↦ hs5_not_W (h ▸ hw)
          have hw6 : w ≠ s₆ := fun h ↦ hs₆_not_W (h ▸ hw)
          simpa [hw5, hw6] using hnondeg w (hW_sub hw)
        rw [Finset.sum_congr rfl hstep, Finset.sum_const, smul_eq_mul, hW_card]
      have hW_nadj_u0 : ∀ w ∈ W, G.Adj w u₀ := fun w hw ↦
        (hu₀_adj w (hW_sub hw) (fun h ↦ (Finset.disjoint_left.mp hUW_disj hu₀U (h ▸ hw)))
          (fun h ↦ hs5_not_W (h ▸ hw))).symm
      have hW_nadj_s5 : ∀ w ∈ W, G.Adj w s₅ := fun w hw ↦ (hs5_adj_W w hw).symm
      have h_pair_sum : ∑ w ∈ W, ((W \ {w}) \ G.neighborFinset w).card +
          (W \ G.neighborFinset s₆).card = 3 := by
        have hstep : ∀ w ∈ W, ((R \ {w}) \ G.neighborFinset w).card =
            ((W \ {w}) \ G.neighborFinset w).card + (if ¬ G.Adj w s₆ then 1 else 0) := by
          intro w hw
          have hw5 : w ≠ s₅ := fun h ↦ hs5_not_W (h ▸ hw)
          have hw6 : w ≠ s₆ := fun h ↦ hs₆_not_W (h ▸ hw)
          have hwu0 : G.Adj w u₀ := hW_nadj_u0 w hw
          have hws5 : G.Adj w s₅ := hW_nadj_s5 w hw
          by_cases hws6 : G.Adj w s₆
          · have heq : (R \ {w}) \ G.neighborFinset w = (W \ {w}) \ G.neighborFinset w := by
              ext q; simp only [Finset.mem_sdiff, Finset.mem_singleton,
                SimpleGraph.mem_neighborFinset]
              refine ⟨fun ⟨⟨hqR, hqw⟩, hnq⟩ ↦ ?_, fun ⟨⟨hqW, hqw⟩, hnq⟩ ↦ ⟨⟨hW_sub hqW, hqw⟩, hnq⟩⟩
              have hqR' : q ∈ insert s₅ (U ∪ W) := hR_part ▸ hqR
              rcases Finset.mem_insert.mp hqR' with rfl | hqUW
              · exact absurd hws5 hnq
              · rcases Finset.mem_union.mp hqUW with hqU | hqW
                · rw [hU_eq] at hqU; rcases Finset.mem_insert.mp hqU with rfl | hqs6
                  · exact absurd hwu0 hnq
                  · rw [Finset.mem_singleton.mp hqs6] at hnq; exact absurd hws6 hnq
                · exact ⟨⟨hqW, hqw⟩, hnq⟩
            rw [heq]; simp [hws6]
          · have hnot_mem : s₆ ∉ (W \ {w}) \ G.neighborFinset w :=
              fun h ↦ hs₆_not_W (Finset.mem_sdiff.mp (Finset.mem_sdiff.mp h).1).1
            have heq : (R \ {w}) \ G.neighborFinset w =
                insert s₆ ((W \ {w}) \ G.neighborFinset w) := by
              ext q; simp only [Finset.mem_insert, Finset.mem_sdiff, Finset.mem_singleton,
                SimpleGraph.mem_neighborFinset]
              refine ⟨fun ⟨⟨hqR, hqw⟩, hnq⟩ ↦ ?_, ?_⟩
              · have hqR' : q ∈ insert s₅ (U ∪ W) := hR_part ▸ hqR
                rcases Finset.mem_insert.mp hqR' with rfl | hqUW
                · exact absurd hws5 hnq
                · rcases Finset.mem_union.mp hqUW with hqU | hqW
                  · rw [hU_eq] at hqU; rcases Finset.mem_insert.mp hqU with rfl | hqs6
                    · exact absurd hwu0 hnq
                    · exact Or.inl (Finset.mem_singleton.mp hqs6)
                  · exact Or.inr ⟨⟨hqW, hqw⟩, hnq⟩
              · rintro (rfl | ⟨⟨hqW, hqw⟩, hnq⟩)
                · exact ⟨⟨hs6R, hw6.symm⟩, hws6⟩
                · exact ⟨⟨hW_sub hqW, hqw⟩, hnq⟩
            rw [heq, Finset.card_insert_of_notMem hnot_mem]; simp [hws6]
        rw [Finset.sum_congr rfl hstep, Finset.sum_add_distrib] at hw_sum
        have hs6_f : ∑ w ∈ W, (if ¬ G.Adj w s₆ then 1 else 0) = (W \ G.neighborFinset s₆).card := by
          have hfilt : (W \ G.neighborFinset s₆).card = ∑ w ∈ W, if ¬ G.Adj w s₆ then 1 else 0 := by
            rw [← Finset.card_filter]; congr 1; ext w
            simp [Finset.mem_sdiff, SimpleGraph.mem_neighborFinset, G.adj_comm]
          exact hfilt.symm
        omega
      have heven_W : Even (∑ w ∈ W, ((W \ {w}) \ G.neighborFinset w).card) := by
        have hc : ∀ w ∈ W, ((W \ {w}) \ G.neighborFinset w).card +
            (G.neighborFinset w ∩ W).card = 2 := fun w hw ↦ by
          have := compl_deg_sum W 3 hW_card w hw; omega
        have hev : Even (∑ w ∈ W, (G.neighborFinset w ∩ W).card) := by
          clear * -
          induction W using Finset.induction_on with
          | empty => simp
          | insert a s ha ih =>
            have ha_s : G.neighborFinset a ∩ insert a s = G.neighborFinset a ∩ s := by
              ext v; simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
              exact ⟨fun ⟨h, hv⟩ ↦ ⟨h, hv.elim (fun he ↦ absurd (he ▸ h) (G.loopless.irrefl a)) id⟩,
                fun ⟨h, hv⟩ ↦ ⟨h, Or.inr hv⟩⟩
            have hs_ins : ∀ u ∈ s, (G.neighborFinset u ∩ insert a s).card =
                (G.neighborFinset u ∩ s).card + if G.Adj u a then 1 else 0 := fun u hu ↦ by
              by_cases hua : G.Adj u a
              · have hnot : a ∉ G.neighborFinset u ∩ s := fun h ↦ ha (Finset.mem_inter.mp h).2
                have heq : G.neighborFinset u ∩ insert a s = insert a (G.neighborFinset u ∩ s) := by
                  ext v
                  simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
                  refine ⟨fun ⟨huv, hv⟩ ↦ hv.elim Or.inl (fun h ↦ Or.inr ⟨huv, h⟩),
                    fun hv ↦ hv.elim (fun h ↦ ⟨h ▸ hua, Or.inl h⟩)
                      (fun ⟨h1, h2⟩ ↦ ⟨h1, Or.inr h2⟩)⟩
                rw [heq, Finset.card_insert_of_notMem hnot]; simp [hua]
              · have heq : G.neighborFinset u ∩ insert a s = G.neighborFinset u ∩ s := by
                  ext v
                  simp only [Finset.mem_inter, Finset.mem_insert, SimpleGraph.mem_neighborFinset]
                  exact ⟨fun ⟨h, hv⟩ ↦ ⟨h, hv.elim (fun he ↦ absurd (he ▸ h) hua) id⟩,
                    fun ⟨h, hv⟩ ↦ ⟨h, Or.inr hv⟩⟩
                rw [heq]; simp [hua]
            have hsum_ind : ∑ u ∈ s, (if G.Adj u a then 1 else 0) =
                (G.neighborFinset a ∩ s).card := by
              rw [Finset.inter_comm]
              have hf : (s ∩ G.neighborFinset a).card = ∑ u ∈ s, if G.Adj u a then 1 else 0 := by
                rw [← Finset.card_filter]; congr 1; ext u
                simp [SimpleGraph.mem_neighborFinset, G.adj_comm]
              exact hf.symm
            rw [Finset.sum_insert ha, ha_s, Finset.sum_congr rfl hs_ins, Finset.sum_add_distrib,
              hsum_ind]
            rcases ih with ⟨k, hk⟩
            exact ⟨k + (G.neighborFinset a ∩ s).card, by omega⟩
        have htot : ∑ w ∈ W, ((W \ {w}) \ G.neighborFinset w).card +
            ∑ w ∈ W, (G.neighborFinset w ∩ W).card = 6 := by
          rw [← Finset.sum_add_distrib, Finset.sum_congr rfl hc, Finset.sum_const, smul_eq_mul,
            hW_card]
        rcases hev with ⟨k, hk⟩
        exact ⟨3 - k, by omega⟩
      have hw_edge : ∃ a ∈ W, ∃ b ∈ W, a ≠ b ∧ G.Adj a b := by
        by_contra hno_edge
        have hno' : ∀ a ∈ W, ∀ b ∈ W, ¬ G.Adj a b :=
          fun a ha b hb h ↦ hno_edge ⟨a, ha, b, hb, h.ne, h⟩
        have h3 : ∑ w ∈ W, ((W \ {w}) \ G.neighborFinset w).card = 6 := by
          have hs : ∀ w ∈ W, ((W \ {w}) \ G.neighborFinset w).card = 2 := fun w hw ↦ by
            have heq : (W \ {w}) \ G.neighborFinset w = W \ {w} := by
              ext q; simp only [Finset.mem_sdiff, Finset.mem_singleton,
                SimpleGraph.mem_neighborFinset]
              exact ⟨fun h ↦ h.1, fun ⟨hqW, hqw⟩ ↦ ⟨⟨hqW, hqw⟩, fun hm ↦ hno' w hw q hqW hm⟩⟩
            rw [heq, Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hw),
              Finset.card_singleton, hW_card]
          rw [Finset.sum_congr rfl hs, Finset.sum_const, smul_eq_mul, hW_card]
        omega
      rcases hw_edge with ⟨a, haW, b, hbW, hab_ne, hab_adj⟩
      have haR : a ∈ R := hW_sub haW
      have hbR : b ∈ R := hW_sub hbW
      have ha5 : a ≠ s₅ := fun h ↦ hs5_not_W (h ▸ haW)
      have hb5 : b ≠ s₅ := fun h ↦ hs5_not_W (h ▸ hbW)
      have ha_u0 : a ≠ u₀ := fun h ↦ Finset.disjoint_left.mp hUW_disj hu₀U (h ▸ haW)
      have hb_u0 : b ≠ u₀ := fun h ↦ Finset.disjoint_left.mp hUW_disj hu₀U (h ▸ hbW)
      have ha_p5 : a ≠ p₅ := fun h ↦ hp5R (h ▸ haR)
      have hb_p5 : b ≠ p₅ := fun h ↦ hp5R (h ▸ hbR)
      have hs5_p5 : s₅ ≠ p₅ := hp5s5.ne.symm
      have hu0_p5 : u₀ ≠ p₅ := fun h ↦ hp5R (h ▸ hu₀R)
      have hp5_na : ¬ G.Adj p₅ a := hp5_only a haR ha5
      have hp5_nb : ¬ G.Adj p₅ b := hp5_only b hbR hb5
      have hp5_nu0 : ¬ G.Adj p₅ u₀ := hp5_only u₀ hu₀R hu₀_not_s5
      refine ho3.2.2.1.false (mkEmbK5D ![a, b, s₅, u₀, p₅] ?_ ?_)
      · intro i j hij
        fin_cases i <;> fin_cases j <;> simp [hab_ne, ha5, ha_u0, ha_p5, hb5, hb_u0, hb_p5,
          hu₀_not_s5.symm, hs5_p5, hu0_p5, hab_ne.symm, ha5.symm, ha_u0.symm, ha_p5.symm,
          hb5.symm, hb_u0.symm, hb_p5.symm, hu₀_not_s5, hs5_p5.symm, hu0_p5.symm] at hij ⊢
      · intro i j hij
        fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
          dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
        · exact iff_of_true hab_adj (by decide)
        · exact iff_of_true (hW_nadj_s5 a haW) (by decide)
        · exact iff_of_true (hW_nadj_u0 a haW) (by decide)
        · exact iff_of_false (fun h ↦ hp5_na h.symm) (by decide)
        · exact iff_of_true (hW_nadj_s5 b hbW) (by decide)
        · exact iff_of_true (hW_nadj_u0 b hbW) (by decide)
        · exact iff_of_false (fun h ↦ hp5_nb h.symm) (by decide)
        · exact iff_of_false (fun h ↦ hs5_nadj_U u₀ hu₀U h) (by decide)
        · exact iff_of_true hp5s5.symm (by decide)
        · exact iff_of_false (fun h ↦ hp5_nu0 h.symm) (by decide)
    have hs₆_W : s₆ ∈ W := by
      have hs6m : s₆ ∈ insert s₅ (U ∪ W) := hR_part ▸ hs6R
      rcases Finset.mem_insert.mp hs6m with h | hUW
      · exact absurd h.symm h56
      · exact (Finset.mem_union.mp hUW).resolve_left h_no_s6_U
    obtain ⟨u₁, u₂, hu12, hU_eq⟩ := Finset.card_eq_two.mp hU_card
    have hu₁U : u₁ ∈ U := hU_eq ▸ by simp
    have hu₂U : u₂ ∈ U := hU_eq ▸ by simp
    have hu₂_ns5 : u₂ ≠ s₅ := fun h ↦ hs5_not_U (h ▸ hu₂U)
    have hU_adj : ∀ u ∈ U, ∀ x ∈ R, x ≠ u → x ≠ s₅ → G.Adj u x := fun u hu x hxR hxu hx5 ↦ by
      have hus5 : u ≠ s₅ := fun h ↦ hs5_not_U (h ▸ hu)
      have hus6 : u ≠ s₆ := fun h ↦ h_no_s6_U (h ▸ hu)
      have hsub : ({s₅} : Finset V) ⊆ (R \ {u}) \ G.neighborFinset u := by
        intro q hq; rw [Finset.mem_singleton] at hq; subst hq
        exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
          ⟨hs5R, Finset.mem_singleton.not.mpr hus5.symm⟩,
          fun hm ↦ hs5_nadj_U u hu ((SimpleGraph.mem_neighborFinset _ _ _).mp hm).symm⟩
      exact hnon_eq hsub (by
        have h2 := h_edge_count_U u hu
        simp [hus6] at h2; exact h2.symm) x hxR hxu (by simp [hx5])
    have hu12_adj : G.Adj u₁ u₂ := hU_adj u₁ hu₁U u₂ (hU_sub hu₂U) hu12.symm hu₂_ns5
    have hW_u : ∀ u ∈ U, ∀ w ∈ W, G.Adj u w := fun u hu w hw ↦
      hU_adj u hu w (hW_sub hw) (fun h ↦ Finset.disjoint_left.mp hUW_disj hu (h ▸ hw))
        (fun h ↦ hs5_not_W (h ▸ hw))
    obtain ⟨w₁, w₂, hw12, hWs6⟩ : ∃ w₁ w₂, w₁ ≠ w₂ ∧ W \ {s₆} = {w₁, w₂} := by
      apply Finset.card_eq_two.mp
      rw [Finset.card_sdiff_of_subset (Finset.singleton_subset_iff.mpr hs₆_W),
        Finset.card_singleton, hW_card]
    have hw₁W : w₁ ∈ W := (Finset.mem_sdiff.mp (hWs6 ▸ by simp : w₁ ∈ W \ {s₆})).1
    have hw₂W : w₂ ∈ W := (Finset.mem_sdiff.mp (hWs6 ▸ by simp : w₂ ∈ W \ {s₆})).1
    have hw₁_s6 : w₁ ≠ s₆ :=
      Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp (hWs6 ▸ by simp : w₁ ∈ W \ {s₆})).2
    have hw₂_s6 : w₂ ≠ s₆ :=
      Finset.mem_singleton.not.mp (Finset.mem_sdiff.mp (hWs6 ▸ by simp : w₂ ∈ W \ {s₆})).2
    have hs₆_sub_W : (R \ {s₆}) \ G.neighborFinset s₆ ⊆ W \ {s₆} := by
      intro q hq
      have hqm := Finset.mem_sdiff.mp hq
      have hqR := (Finset.mem_sdiff.mp hqm.1).1
      have hqs6 : q ∉ ({s₆} : Finset V) := (Finset.mem_sdiff.mp hqm.1).2
      have hnq : ¬ G.Adj s₆ q := fun h ↦ hqm.2 ((SimpleGraph.mem_neighborFinset _ _ _).mpr h)
      have hqR' : q ∈ insert s₅ (U ∪ W) := hR_part ▸ hqR
      rcases Finset.mem_insert.mp hqR' with rfl | hqUW
      · exact absurd (hs5_adj_W s₆ hs₆_W).symm hnq
      · rcases Finset.mem_union.mp hqUW with hqU | hqW
        · exact absurd (hW_u q hqU s₆ hs₆_W).symm hnq
        · exact Finset.mem_sdiff.mpr ⟨hqW, hqs6⟩
    have hs₆_eq_W : (R \ {s₆}) \ G.neighborFinset s₆ = W \ {s₆} := by
      apply Finset.eq_of_subset_of_card_le hs₆_sub_W
      have hcard_s6 : ((R \ {s₆}) \ G.neighborFinset s₆).card = 2 := by
        have h65 : s₆ ≠ s₅ := Ne.symm h56
        simpa [h65] using hnondeg s₆ hs6R
      have hcard_Ws6 : (W \ {s₆}).card = 2 := by rw [hWs6, Finset.card_pair hw12]
      omega
    have hw₁_ns6 : ¬ G.Adj w₁ s₆ := fun h ↦ by
      have hm : w₁ ∈ (R \ {s₆}) \ G.neighborFinset s₆ :=
        hs₆_eq_W ▸ hWs6 ▸ (by simp : w₁ ∈ ({w₁, w₂} : Finset V))
      exact (Finset.mem_sdiff.mp hm).2 ((SimpleGraph.mem_neighborFinset _ _ _).mpr h.symm)
    have hw₁_miss_s6 : ({s₆} : Finset V) ⊆ (R \ {w₁}) \ G.neighborFinset w₁ := by
      intro q hq; rw [Finset.mem_singleton] at hq; subst hq
      exact Finset.mem_sdiff.mpr ⟨Finset.mem_sdiff.mpr
        ⟨hs6R, Finset.mem_singleton.not.mpr hw₁_s6.symm⟩,
        fun hm ↦ hw₁_ns6 ((SimpleGraph.mem_neighborFinset _ _ _).mp hm)⟩
    have hw₁_c1 : ({s₆} : Finset V).card = ((R \ {w₁}) \ G.neighborFinset w₁).card := by
      have hw15 : w₁ ≠ s₅ := fun h ↦ hs5_not_W (h ▸ hw₁W)
      have hc : ((R \ {w₁}) \ G.neighborFinset w₁).card = 1 := by
        simpa [hw15, hw₁_s6] using hnondeg w₁ (hW_sub hw₁W)
      rw [Finset.card_singleton, hc]
    have hw₁2_adj : G.Adj w₁ w₂ :=
      hnon_eq hw₁_miss_s6 hw₁_c1 w₂ (hW_sub hw₂W) hw12.symm (by simp [hw₂_s6])
    have hu1_w1 : u₁ ≠ w₁ := fun h ↦ Finset.disjoint_left.mp hUW_disj hu₁U (h ▸ hw₁W)
    have hu1_w2 : u₁ ≠ w₂ := fun h ↦ Finset.disjoint_left.mp hUW_disj hu₁U (h ▸ hw₂W)
    have hu2_w1 : u₂ ≠ w₁ := fun h ↦ Finset.disjoint_left.mp hUW_disj hu₂U (h ▸ hw₁W)
    have hu2_w2 : u₂ ≠ w₂ := fun h ↦ Finset.disjoint_left.mp hUW_disj hu₂U (h ▸ hw₂W)
    exact no_k4 u₁ u₂ w₁ w₂ hu12 hu1_w1 hu1_w2 hu2_w1 hu2_w2 hw12
      hu12_adj (hW_u u₁ hu₁U w₁ hw₁W) (hW_u u₁ hu₁U w₂ hw₂W)
      (hW_u u₂ hu₂U w₁ hw₁W) (hW_u u₂ hu₂U w₂ hw₂W) hw₁2_adj

/-! ### 2. Diamond Setup and Cases 3(A), 3(B), 3(C) -/

theorem diamond_no_kite {V : Type*} {G : SimpleGraph V} (ho3 : IsO3Free G)
    {v0 v1 v2 v3 v4 : V} (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h23 : v2 ≠ v3) (h24 : v2 ≠ v4)
    (h34 : v3 ≠ v4) (a01 : G.Adj v0 v1) (a02 : G.Adj v0 v2) (a03 : G.Adj v0 v3)
    (a12 : G.Adj v1 v2) (a13 : G.Adj v1 v3) (a24 : G.Adj v2 v4)
    (n23 : ¬ G.Adj v2 v3) (n04 : ¬ G.Adj v0 v4) (n14 : ¬ G.Adj v1 v4) (n34 : ¬ G.Adj v3 v4) :
    False :=
  ho3.2.2.1.false (mkEmbK5D ![v0, v1, v2, v3, v4]
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, h01.symm, h02.symm, h03.symm,
          h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm] at hij ⊢)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · exact iff_of_true a01 (by decide)
      · exact iff_of_true a02 (by decide)
      · exact iff_of_true a03 (by decide)
      · exact iff_of_false n04 (by decide)
      · exact iff_of_true a12 (by decide)
      · exact iff_of_true a13 (by decide)
      · exact iff_of_false n14 (by decide)
      · exact iff_of_false n23 (by decide)
      · exact iff_of_true a24 (by decide)
      · exact iff_of_false n34 (by decide)))

theorem diamond_no_house {V : Type*} {G : SimpleGraph V} (ho3 : IsO3Free G)
    {v0 v1 v2 v3 v4 : V} (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3) (h04 : v0 ≠ v4)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h14 : v1 ≠ v4) (h23 : v2 ≠ v3) (h24 : v2 ≠ v4)
    (h34 : v3 ≠ v4) (a01 : G.Adj v0 v1) (a02 : G.Adj v0 v2) (a03 : G.Adj v0 v3)
    (a12 : G.Adj v1 v2) (a14 : G.Adj v1 v4) (a34 : G.Adj v3 v4)
    (n04 : ¬ G.Adj v0 v4) (n13 : ¬ G.Adj v1 v3) (n23 : ¬ G.Adj v2 v3) (n24 : ¬ G.Adj v2 v4) :
    False :=
  ho3.2.1.false (mkEmbH5D ![v0, v1, v2, v3, v4]
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        simp [h01, h02, h03, h04, h12, h13, h14, h23, h24, h34, h01.symm, h02.symm, h03.symm,
          h04.symm, h12.symm, h13.symm, h14.symm, h23.symm, h24.symm, h34.symm] at hij ⊢)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      · exact iff_of_true a01 (by decide)
      · exact iff_of_true a02 (by decide)
      · exact iff_of_true a03 (by decide)
      · exact iff_of_false n04 (by decide)
      · exact iff_of_true a12 (by decide)
      · exact iff_of_false n13 (by decide)
      · exact iff_of_true a14 (by decide)
      · exact iff_of_false n23 (by decide)
      · exact iff_of_false n24 (by decide)
      · exact iff_of_true a34 (by decide)))

private def mkEmbFinD {m : ℕ} {V : Type*} {G : SimpleGraph V} {H : SimpleGraph (Fin m)}
    (v : Fin m → V) (hinj : ∀ i j : Fin m, i < j → v i ≠ v j)
    (hadj : ∀ i j : Fin m, i < j → (G.Adj (v i) (v j) ↔ H.Adj i j)) : H ↪g G where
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

theorem diamond_no_c4 {V : Type*} {G : SimpleGraph V} (ho3 : IsO3Free G)
    {v0 v1 v2 v3 : V} (h01 : v0 ≠ v1) (h02 : v0 ≠ v2) (h03 : v0 ≠ v3)
    (h12 : v1 ≠ v2) (h13 : v1 ≠ v3) (h23 : v2 ≠ v3)
    (a01 : G.Adj v0 v1) (a02 : G.Adj v0 v2) (a03 : G.Adj v0 v3)
    (a12 : G.Adj v1 v2) (a13 : G.Adj v1 v3) (a23 : G.Adj v2 v3) : False :=
  ho3.1.false (mkEmb4D ![v0, v1, v2, v3]
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;>
        first | rfl | exact absurd hij h01 | exact absurd hij h02 | exact absurd hij h03 |
          exact absurd hij h12 | exact absurd hij h13 | exact absurd hij h23 |
          exact absurd hij.symm h01 | exact absurd hij.symm h02 |
          exact absurd hij.symm h03 | exact absurd hij.symm h12 |
          exact absurd hij.symm h13 | exact absurd hij.symm h23)
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exacts [iff_of_true a01 (by decide), iff_of_true a02 (by decide),
        iff_of_true a03 (by decide), iff_of_true a12 (by decide),
        iff_of_true a13 (by decide), iff_of_true a23 (by decide)]))

theorem diamond_no_a6 {V : Type*} {G : SimpleGraph V} (ho3 : IsO3Free G)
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
    (n34 : ¬ G.Adj v3 v4) (n35 : ¬ G.Adj v3 v5) (n45 : ¬ G.Adj v4 v5) : False :=
  ho3.2.2.2.false (mkEmbFinD ![v0, v1, v2, v3, v4, v5]
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
        simp [hne01, hne02, hne03, hne04, hne05, hne12, hne13, hne14, hne15, hne23, hne24, hne25,
          hne34, hne35, hne45])
    (fun i j hij ↦ by
      fin_cases i <;> fin_cases j <;> (try exact absurd hij (by decide)) <;>
        dsimp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
      exacts [iff_of_false n01 (by decide), iff_of_false n02 (by decide),
        iff_of_true a03 (by decide), iff_of_true a04 (by decide), iff_of_true a05 (by decide),
        iff_of_false n12 (by decide), iff_of_false n13 (by decide),
        iff_of_true a14 (by decide), iff_of_true a15 (by decide),
        iff_of_false n23 (by decide), iff_of_false n24 (by decide), iff_of_true a25 (by decide),
        iff_of_false n34 (by decide), iff_of_false n35 (by decide), iff_of_false n45 (by decide)]))

end Papers.arxiv_2509_26135
