module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Hui Gao, "Extremal graphs with maximum
   complementary second Zagreb index", arXiv:2503.01343, https://arxiv.org/abs/2503.01343.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2503_01343.ClaimsB
public import Papers.arxiv_2503_01343.Counterexamples

import Mathlib.Tactic.Linarith

/-!
# Main Theorem (`maintheorem` / Conjecture 1)

Formalization (under standard Lean axioms) of the concluding argument (`main.tex:441-456`) and
Theorem 1 (`maintheorem`, `main.tex:168-170`) of Hui Gao, *Extremal graphs with maximum
complementary second Zagreb index* (`arXiv:2503.01343`):

- **`xFinset_isClique_of_isMax`**: on any vertex type `V` with `3 ≤ Fintype.card V`, the set
  `X₂ = {u ∈ X | d_{G[X]}(u) = |X| - 2}` is empty in every extremal graph `G`, so `G[X]` is a
  clique.
- **`maintheorem`**: every extremal graph `G` on `n ≥ 3` vertices is isomorphic to the complete
  split graph `K_m ∨ K̄_{n - m}` for some `1 ≤ m ≤ n - 1` (with `m = |X|`). This provides the
  sharp repair for the small-order boundary `n ≤ 2` documented in `Counterexamples.lean` and
  `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2503_01343

/-! ### 1. Complete-Split Isomorphism Helper -/

private lemma iso_top_join_bot_of_partition {V : Type*} [Fintype V] [DecidableEq V]
    (H : SimpleGraph V) (A B : Finset V) (hdisj : Disjoint A B) (hunion : A ∪ B = Finset.univ)
    (hA : ∀ u ∈ A, ∀ v ∈ A, u ≠ v → H.Adj u v)
    (hB : ∀ u ∈ B, ∀ v ∈ B, ¬ H.Adj u v)
    (hAB : ∀ u ∈ A, ∀ v ∈ B, H.Adj u v) :
    Nonempty (H ≃g (⊤ : SimpleGraph (Fin A.card)).join (⊥ : SimpleGraph (Fin B.card))) := by
  let eA : {x // x ∈ A} ≃ Fin A.card := A.equivFin
  let eB : {x // x ∈ B} ≃ Fin B.card := B.equivFin
  let eSplit : V ≃ {x // x ∈ A} ⊕ {x // x ∈ B} :=
    { toFun := fun x ↦
        if hx : x ∈ A then Sum.inl ⟨x, hx⟩
        else Sum.inr ⟨x, by
          have hmem : x ∈ A ∪ B := by rw [hunion]; exact Finset.mem_univ x
          rcases Finset.mem_union.mp hmem with h | h
          · exact absurd h hx
          · exact h⟩
      invFun := Sum.elim Subtype.val Subtype.val
      left_inv := fun x ↦ by
        by_cases hx : x ∈ A
        · simp [hx]
        · simp [hx]
      right_inv := fun s ↦ by
        cases s with
        | inl a => simp [a.2]
        | inr b =>
          have hnot : b.1 ∉ A := Finset.disjoint_right.mp hdisj b.2
          simp [hnot] }
  let e : V ≃ Fin A.card ⊕ Fin B.card := eSplit.trans (Equiv.sumCongr eA eB)
  refine ⟨⟨e, ?_⟩⟩
  intro u v
  change ((⊤ : SimpleGraph (Fin A.card)).join (⊥ : SimpleGraph (Fin B.card))).Adj
    (Equiv.sumCongr eA eB (eSplit u)) (Equiv.sumCongr eA eB (eSplit v)) ↔ H.Adj u v
  by_cases hu : u ∈ A <;> by_cases hv : v ∈ A
  · simp only [eSplit, Equiv.coe_fn_mk, hu, hv, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inl,
      SimpleGraph.join_adj_inl, SimpleGraph.top_adj, ne_eq, EmbeddingLike.apply_eq_iff_eq,
      Subtype.mk.injEq]
    exact ⟨fun hne ↦ hA u hu v hv hne, fun hadj ↦ hadj.ne⟩
  · have hvB : v ∈ B := by
      have hmem : v ∈ A ∪ B := by rw [hunion]; exact Finset.mem_univ v
      exact (Finset.mem_union.mp hmem).resolve_left hv
    simp only [eSplit, Equiv.coe_fn_mk, hu, hv, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inl,
      Sum.map_inr, SimpleGraph.join_adj_inl_inr, true_iff]
    exact hAB u hu v hvB
  · have huB : u ∈ B := by
      have hmem : u ∈ A ∪ B := by rw [hunion]; exact Finset.mem_univ u
      exact (Finset.mem_union.mp hmem).resolve_left hu
    simp only [eSplit, Equiv.coe_fn_mk, hu, hv, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inl,
      Sum.map_inr, SimpleGraph.join_adj_inr_inl, true_iff]
    exact (hAB v hv u huB).symm
  · have huB : u ∈ B := by
      have hmem : u ∈ A ∪ B := by rw [hunion]; exact Finset.mem_univ u
      exact (Finset.mem_union.mp hmem).resolve_left hu
    have hvB : v ∈ B := by
      have hmem : v ∈ A ∪ B := by rw [hunion]; exact Finset.mem_univ v
      exact (Finset.mem_union.mp hmem).resolve_left hv
    simp only [eSplit, Equiv.coe_fn_mk, hu, hv, ↓reduceDIte, Equiv.sumCongr_apply, Sum.map_inr,
      SimpleGraph.join_adj_inr, SimpleGraph.bot_adj, false_iff]
    exact hB u huB v hvB

/-! ### 2. Emptiness of `X₂` and Proof of Theorem 1 (`maintheorem`) -/

private lemma degree_of_mem_xFinset {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hmax : IsMaxComplementarySecondZagreb G) {x : V}
    (hx : x ∈ xFinset G) :
    G.degree x = ((xFinset G).filter (G.Adj x)).card + (yFinset G).card := by
  classical
  have hdisj : Disjoint ((xFinset G).filter (G.Adj x)) ((yFinset G).filter (G.Adj x)) :=
    Finset.disjoint_filter_filter (disjoint_xFinset_yFinset G)
  have hdeg : G.degree x =
      ((xFinset G).filter (G.Adj x)).card + ((yFinset G).filter (G.Adj x)).card := by
    rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union, xFinset_union_yFinset,
      ← G.card_neighborFinset_eq_degree]
    congr 1
    ext w
    simp [SimpleGraph.mem_neighborFinset]
  have hY : (yFinset G).filter (G.Adj x) = yFinset G := by
    ext y
    simp only [Finset.mem_filter, and_iff_left_iff_imp]
    intro hy
    exact ((degreeOrient_arc G x y).mp (corollary_3 G hmax hx hy)).1
  rw [hdeg, hY]

/-- On any vertex type with `3 ≤ Fintype.card V`, the set `X` induces a clique in every extremal
graph `G` (equivalently, `X₂ = ∅` in `main.tex:441-455`). -/
theorem xFinset_isClique_of_isMax {V : Type*} [Fintype V] (hn : 3 ≤ Fintype.card V)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hmax : IsMaxComplementarySecondZagreb G) :
    ∀ u ∈ xFinset G, ∀ v ∈ xFinset G, u ≠ v → G.Adj u v := by
  classical
  intro u hu v hv hne
  by_contra hnot_uv
  have hX2 : 2 ≤ (xFinset G).card := Finset.one_lt_card.mpr ⟨u, hu, v, hv, hne⟩
  have hY1 : 1 ≤ (yFinset G).card := Finset.card_pos.mpr (yFinset_nonempty_of_isMax hn G hmax)
  have hsum_card := card_xFinset_add_card_yFinset G
  -- `u` has degree `|X| + |Y| - 2`, while every `w ∈ X \ {u, v}` has degree `|X| + |Y| - 1`.
  have hdu_X : ((xFinset G).filter (G.Adj u)).card = (xFinset G).card - 2 := by
    have hge := corollary_1_card G hmax hu
    have hsub : (xFinset G).filter (G.Adj u) ⊆ ((xFinset G).erase u).erase v := by
      intro w hw
      rw [Finset.mem_filter] at hw
      refine Finset.mem_erase.mpr ⟨fun h ↦ by subst h; exact hnot_uv hw.2,
        Finset.mem_erase.mpr ⟨hw.2.ne.symm, hw.1⟩⟩
    have hv_in : v ∈ (xFinset G).erase u := Finset.mem_erase.mpr ⟨hne.symm, hv⟩
    have hle := Finset.card_le_card hsub
    rw [Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem hu] at hle
    omega
  have hdu : G.degree u = (xFinset G).card + (yFinset G).card - 2 := by
    rw [degree_of_mem_xFinset G hmax hu, hdu_X]
    omega
  have hX1_deg : ∀ w ∈ xFinset G, w ≠ u → w ≠ v →
      ((xFinset G).filter (G.Adj w)).card = (xFinset G).card - 1 := by
    intro w hw hwu hwv
    have hne_deg := (claim_1 G hmax hu hv hne hnot_uv).2 w hw hwu hwv
    have hdw_ge := corollary_1_card G hmax hw
    have hdw_le : ((xFinset G).filter (G.Adj w)).card ≤ (xFinset G).card - 1 := by
      have hsub : (xFinset G).filter (G.Adj w) ⊆ (xFinset G).erase w := by
        intro z hz
        rw [Finset.mem_filter] at hz
        exact Finset.mem_erase.mpr ⟨hz.2.ne.symm, hz.1⟩
      have hle := Finset.card_le_card hsub
      rwa [Finset.card_erase_of_mem hw] at hle
    have hdw := degree_of_mem_xFinset G hmax hw
    omega
  have hX1_adj : ∀ w ∈ xFinset G, w ≠ u → w ≠ v → ∀ z ∈ xFinset G, z ≠ w → G.Adj w z := by
    intro w hw hwu hwv z hz hzw
    have hsub : (xFinset G).filter (G.Adj w) ⊆ (xFinset G).erase w := by
      intro x hx
      rw [Finset.mem_filter] at hx
      exact Finset.mem_erase.mpr ⟨hx.2.ne.symm, hx.1⟩
    have heq : (xFinset G).filter (G.Adj w) = (xFinset G).erase w :=
      Finset.eq_of_subset_of_card_le hsub
        (by rw [Finset.card_erase_of_mem hw, hX1_deg w hw hwu hwv])
    have hz_in : z ∈ (xFinset G).filter (G.Adj w) := by
      rw [heq]; exact Finset.mem_erase.mpr ⟨hzw, hz⟩
    exact (Finset.mem_filter.mp hz_in).2
  -- Compute `d⁻_F(u) = |X| - 2` and `d⁺_F(u) = |Y|`, whence `|X| = |Y| + 2`.
  have hin_u : (degreeOrient G).inArcDegree u = (xFinset G).card - 2 := by
    rw [MixedGraph.inArcDegree_def]
    have hset : Finset.univ.filter (fun w ↦ (degreeOrient G).arc w u) =
        ((xFinset G).erase u).erase v := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_erase]
      constructor
      · intro hwu
        have hwX : w ∈ xFinset G := by
          by_contra hw_notX
          have hwY : w ∈ yFinset G := by
            rw [mem_yFinset]; exact (not_mem_xFinset_iff G w).mp hw_notX
          exact (degreeOrient G).arc_asymm hwu (corollary_3 G hmax hu hwY)
        have hwu_ne : w ≠ u := (degreeOrient G).ne_of_arc hwu
        have hwv_ne : w ≠ v := fun h ↦ by
          subst h; exact hnot_uv ((degreeOrient_arc G w u).mp hwu).1.symm
        exact ⟨hwv_ne, hwu_ne, hwX⟩
      · rintro ⟨hwv, hwu, hwX⟩
        have hadj : G.Adj w u := hX1_adj w hwX hwu hwv u hu hwu.symm
        have hdw : G.degree w = (xFinset G).card + (yFinset G).card - 1 := by
          rw [degree_of_mem_xFinset G hmax hwX, hX1_deg w hwX hwu hwv]
          omega
        exact (degreeOrient_arc G w u).mpr ⟨hadj, by omega⟩
    have hv_in : v ∈ (xFinset G).erase u := Finset.mem_erase.mpr ⟨hne.symm, hv⟩
    rw [hset, Finset.card_erase_of_mem hv_in, Finset.card_erase_of_mem hu]
    omega
  have hout_u : (degreeOrient G).outArcDegree u = (yFinset G).card := by
    rw [MixedGraph.outArcDegree_def]
    have hset : Finset.univ.filter ((degreeOrient G).arc u) = yFinset G := by
      ext w
      simp only [Finset.mem_filter, Finset.mem_univ, true_and]
      constructor
      · intro huw
        by_contra hw_notY
        have hwX : w ∈ xFinset G := by
          rw [mem_xFinset]; exact (not_mem_yFinset_iff G w).mp hw_notY
        have hwu_ne : w ≠ u := ((degreeOrient G).ne_of_arc huw).symm
        have hwv_ne : w ≠ v := fun h ↦ by
          subst h; exact hnot_uv ((degreeOrient_arc G u w).mp huw).1
        have hdw : G.degree w = (xFinset G).card + (yFinset G).card - 1 := by
          rw [degree_of_mem_xFinset G hmax hwX, hX1_deg w hwX hwu_ne hwv_ne]
          omega
        have hlt : G.degree w < G.degree u := ((degreeOrient_arc G u w).mp huw).2
        omega
      · intro hwY
        exact corollary_3 G hmax hu hwY
    rw [hset]
  have hbal := (claim_1_balanced G hmax hu hv hne hnot_uv).2.1
  have hXY : (xFinset G).card = (yFinset G).card + 2 := by omega
  -- `G + uv ≃g K_{|X|} ∨ K̄_{|Y|}`, whereas `K_{|Y|} ∨ K̄_{|X|}` has strictly larger `cM₂`.
  have hiso : Nonempty (addEdge G u v ≃g
      (⊤ : SimpleGraph (Fin (xFinset G).card)).join
        (⊥ : SimpleGraph (Fin (yFinset G).card))) := by
    refine iso_top_join_bot_of_partition (addEdge G u v) (xFinset G) (yFinset G)
      (disjoint_xFinset_yFinset G) (xFinset_union_yFinset G) ?_ ?_ ?_
    · intro a ha b hb hab
      rw [addEdge_adj]
      by_cases hau : a = u
      · subst hau
        by_cases hbv : b = v
        · subst hbv; exact .inr ⟨.inl ⟨rfl, rfl⟩, hab⟩
        · exact .inl (hX1_adj b hb hab.symm hbv a ha hab).symm
      · by_cases hav : a = v
        · subst hav
          by_cases hbu : b = u
          · subst hbu; exact .inr ⟨.inr ⟨rfl, rfl⟩, hab⟩
          · exact .inl (hX1_adj b hb hbu hab.symm a ha hab).symm
        · exact .inl (hX1_adj a ha hau hav b hb hab.symm)
    · intro a ha b hb
      rw [addEdge_adj]
      rintro (h | ⟨⟨rfl, rfl⟩ | ⟨rfl, rfl⟩, _⟩)
      · exact claim_4 G hmax a ha b hb h
      · exact Finset.disjoint_left.mp (disjoint_xFinset_yFinset G) hu ha
      · exact Finset.disjoint_left.mp (disjoint_xFinset_yFinset G) hv ha
    · intro a ha b hb
      rw [addEdge_adj]
      exact .inl ((degreeOrient_arc G a b).mp (corollary_3 G hmax ha hb)).1
  obtain ⟨e⟩ := hiso
  have hcM2_add : (addEdge G u v).complementarySecondZagrebIndex =
      ((⊤ : SimpleGraph (Fin (xFinset G).card)).join
        (⊥ : SimpleGraph (Fin (yFinset G).card))).complementarySecondZagrebIndex :=
    e.complementarySecondZagrebIndex_eq
  have hle_G : G.complementarySecondZagrebIndex ≤ (addEdge G u v).complementarySecondZagrebIndex :=
    operation_A_le G hu hv hne hnot_uv
  let Hswap : SimpleGraph (Fin (yFinset G).card ⊕ Fin (xFinset G).card) :=
    (⊤ : SimpleGraph (Fin (yFinset G).card)).join (⊥ : SimpleGraph (Fin (xFinset G).card))
  have hcard_swap :
      Fintype.card (Fin (yFinset G).card ⊕ Fin (xFinset G).card) = Fintype.card V := by
    simp only [Fintype.card_sum, Fintype.card_fin]
    omega
  have hswap_le : Hswap.complementarySecondZagrebIndex ≤ G.complementarySecondZagrebIndex :=
    hmax.card_eq_le Hswap hcard_swap
  have hval_add :
      ((⊤ : SimpleGraph (Fin (xFinset G).card)).join
        (⊥ : SimpleGraph (Fin (yFinset G).card))).complementarySecondZagrebIndex =
      ((xFinset G).card : ℝ) * ((yFinset G).card : ℝ) *
        ((((xFinset G).card + (yFinset G).card - 1 : ℕ) : ℝ) ^ 2 -
          ((xFinset G).card : ℝ) ^ 2) :=
    SimpleGraph.complementarySecondZagrebIndex_top_join_bot_of_pos (by omega) hY1
  have hval_swap :
      Hswap.complementarySecondZagrebIndex =
      ((yFinset G).card : ℝ) * ((xFinset G).card : ℝ) *
        ((((yFinset G).card + (xFinset G).card - 1 : ℕ) : ℝ) ^ 2 -
          ((yFinset G).card : ℝ) ^ 2) :=
    SimpleGraph.complementarySecondZagrebIndex_top_join_bot_of_pos hY1 (by omega)
  have hnat_eq : (yFinset G).card + (xFinset G).card - 1 =
      (xFinset G).card + (yFinset G).card - 1 := by omega
  have hstrict :
      ((⊤ : SimpleGraph (Fin (xFinset G).card)).join
        (⊥ : SimpleGraph (Fin (yFinset G).card))).complementarySecondZagrebIndex <
      Hswap.complementarySecondZagrebIndex := by
    rw [hval_add, hval_swap, hnat_eq]
    have hxR : (1 : ℝ) ≤ ((xFinset G).card : ℝ) := by
      exact_mod_cast (by omega : 1 ≤ (xFinset G).card)
    have hyR : (1 : ℝ) ≤ ((yFinset G).card : ℝ) := by exact_mod_cast hY1
    have hltR : ((yFinset G).card : ℝ) < ((xFinset G).card : ℝ) := by
      exact_mod_cast (by omega : (yFinset G).card < (xFinset G).card)
    have hprod_pos : (0 : ℝ) < ((xFinset G).card : ℝ) * ((yFinset G).card : ℝ) := by nlinarith
    have hsq_lt : ((yFinset G).card : ℝ) ^ 2 < ((xFinset G).card : ℝ) ^ 2 := by nlinarith
    nlinarith
  linarith

/-- **Theorem 1** (`maintheorem` / sharp `3 ≤ n` form of Conjecture 1): every simple
graph `G` on `n ≥ 3` vertices maximizing the complementary second Zagreb index is isomorphic to
the complete split graph `K_m ∨ K̄_{n - m}` for some `1 ≤ m ≤ n - 1`. -/
theorem maintheorem {V : Type*} [Fintype V] (hn : 3 ≤ Fintype.card V)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hmax : IsMaxComplementarySecondZagreb G) :
    ∃ m : ℕ, 1 ≤ m ∧ m ≤ Fintype.card V - 1 ∧
      Nonempty (G ≃g
        (⊤ : SimpleGraph (Fin m)).join (⊥ : SimpleGraph (Fin (Fintype.card V - m)))) := by
  classical
  have : Nonempty V := Fintype.card_pos_iff.mp (by omega)
  have hX1 : 1 ≤ (xFinset G).card := Finset.card_pos.mpr (xFinset_nonempty G)
  have hY1 : 1 ≤ (yFinset G).card := Finset.card_pos.mpr (yFinset_nonempty_of_isMax hn G hmax)
  have hsum := card_xFinset_add_card_yFinset G
  refine ⟨(xFinset G).card, hX1, by omega, ?_⟩
  have hsub : Fintype.card V - (xFinset G).card = (yFinset G).card := by omega
  rw [hsub]
  exact iso_top_join_bot_of_partition G (xFinset G) (yFinset G)
    (disjoint_xFinset_yFinset G) (xFinset_union_yFinset G)
    (xFinset_isClique_of_isMax hn G hmax)
    (claim_4 G hmax)
    (fun u hu v hv ↦ ((degreeOrient_arc G u v).mp (corollary_3 G hmax hu hv)).1)

end Papers.arxiv_2503_01343
