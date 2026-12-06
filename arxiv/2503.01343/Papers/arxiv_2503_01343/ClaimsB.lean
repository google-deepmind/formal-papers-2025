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

public import Papers.arxiv_2503_01343.ClaimsA

import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-!
# Section 3 (Part B): Claims 5–6 and Corollary 3

Formalization (under standard Lean axioms) of Claims 5–6 and Corollary 3 (`main.tex:381-439`) of
Hui Gao, *Extremal graphs with maximum complementary second Zagreb index* (`arXiv:2503.01343`):

1. **Claim 5 (`claim_5`, `claim_5_subset`)**: for `u, v ∈ X` with `d_G(v) ≤ d_G(u)`,
   `N⁺_F(v) ∩ Y ⊆ N⁺_F(u) ∩ Y`.
2. **Claim 6 (`claim_6`)**: for all `u, v ∈ X`, `N⁺_F(u) ∩ Y = N⁺_F(v) ∩ Y`.
3. **Corollary 3 (`corollary_3`)**: for every `u ∈ X` and `v ∈ Y`, `u → v` is an arc of `F`
   (in particular `G.Adj u v`).
-/

public section

namespace Papers.arxiv_2503_01343

/-! ### 1. Claim 5 (`main.tex:381-383`) -/

section Claim5

private lemma card_filter_adj_xFinset_le {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {x : V} (hx : x ∈ xFinset G) :
    ((xFinset G).filter (G.Adj x)).card ≤ (xFinset G).card - 1 := by
  classical
  have hsub : (xFinset G).filter (G.Adj x) ⊆ (xFinset G).erase x := by
    intro w hw
    rw [Finset.mem_filter] at hw
    exact Finset.mem_erase.mpr ⟨hw.2.ne.symm, hw.1⟩
  have hle := Finset.card_le_card hsub
  rwa [Finset.card_erase_of_mem hx] at hle

private lemma degree_eq_card_filter_x_add_y {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) :
    G.degree x =
      ((xFinset G).filter (G.Adj x)).card + ((yFinset G).filter (G.Adj x)).card := by
  classical
  have hdisj : Disjoint ((xFinset G).filter (G.Adj x)) ((yFinset G).filter (G.Adj x)) :=
    Finset.disjoint_filter_filter (disjoint_xFinset_yFinset G)
  rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union, xFinset_union_yFinset,
    ← G.card_neighborFinset_eq_degree]
  congr 1
  ext w
  simp [SimpleGraph.mem_neighborFinset]

private lemma outArcDegree_eq_card_filter_x_add_y {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (x : V) :
    (degreeOrient G).outArcDegree x =
      ((xFinset G).filter ((degreeOrient G).arc x)).card +
        ((yFinset G).filter ((degreeOrient G).arc x)).card := by
  classical
  have hdisj : Disjoint ((xFinset G).filter ((degreeOrient G).arc x))
      ((yFinset G).filter ((degreeOrient G).arc x)) :=
    Finset.disjoint_filter_filter (disjoint_xFinset_yFinset G)
  rw [← Finset.card_union_of_disjoint hdisj, ← Finset.filter_union, xFinset_union_yFinset,
    MixedGraph.outArcDegree_def]

private lemma card_filter_xFinset_eq_of_degree_eq {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hmax : IsMaxComplementarySecondZagreb G)
    {a b : V} (ha : a ∈ xFinset G) (hb : b ∈ xFinset G) (hdeg : G.degree a = G.degree b) :
    ((xFinset G).filter (G.Adj a)).card = ((xFinset G).filter (G.Adj b)).card := by
  classical
  have haux : ∀ {p q : V}, p ∈ xFinset G → q ∈ xFinset G → G.degree p = G.degree q →
      ((xFinset G).filter (G.Adj p)).card < ((xFinset G).filter (G.Adj q)).card → False := by
    intro p q hp hq hpq hlt
    have hp_le := card_filter_adj_xFinset_le G hp
    have hq_le := card_filter_adj_xFinset_le G hq
    have hp_ge := corollary_1_card G hmax hp
    have hpq_ne : p ≠ q := fun h ↦ by subst h; omega
    have hcard_p : ((xFinset G).filter (G.Adj p)).card < ((xFinset G).erase p).card := by
      rw [Finset.card_erase_of_mem hp]; omega
    obtain ⟨w, hw_erase, hw_not⟩ := Finset.exists_mem_notMem_of_card_lt_card hcard_p
    obtain ⟨hwp, hwX⟩ := Finset.mem_erase.mp hw_erase
    have hnot_pw : ¬ G.Adj p w := fun h ↦ hw_not (Finset.mem_filter.mpr ⟨hwX, h⟩)
    have hq_sub : (xFinset G).filter (G.Adj q) ⊆ (xFinset G).erase q := by
      intro z hz
      rw [Finset.mem_filter] at hz
      exact Finset.mem_erase.mpr ⟨hz.2.ne.symm, hz.1⟩
    have hq_eq : (xFinset G).filter (G.Adj q) = (xFinset G).erase q :=
      Finset.eq_of_subset_of_card_le hq_sub (by rw [Finset.card_erase_of_mem hq]; omega)
    have hp_in_q : p ∈ (xFinset G).filter (G.Adj q) := by
      rw [hq_eq]
      exact Finset.mem_erase.mpr ⟨hpq_ne, hp⟩
    have hadj_pq : G.Adj p q := (Finset.mem_filter.mp hp_in_q).2.symm
    have hqw : q ≠ w := fun h ↦ by subst h; exact hnot_pw hadj_pq
    exact (claim_1 G hmax hp hwX hwp.symm hnot_pw).2 q hq hpq_ne.symm hqw hpq.symm
  rcases lt_trichotomy ((xFinset G).filter (G.Adj a)).card
      ((xFinset G).filter (G.Adj b)).card with hlt | heq | hgt
  · exact False.elim (haux ha hb hdeg hlt)
  · exact heq
  · exact False.elim (haux hb ha hdeg.symm hgt)

/-- **Claim 5** (`main.tex:381-383`): for any `u, v ∈ X` with `d_G(v) ≤ d_G(u)`, every
out-neighbor of `v` in `Y` is also an out-neighbor of `u` in `Y`. -/
theorem claim_5 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmax : IsMaxComplementarySecondZagreb G) {u v : V} (hu : u ∈ xFinset G)
    (hv : v ∈ xFinset G) (hdeg : G.degree v ≤ G.degree u) :
    ∀ w ∈ yFinset G, (degreeOrient G).arc v w → (degreeOrient G).arc u w := by
  classical
  let F := degreeOrient G
  -- Step 1: `d⁻_F(u) ≤ d⁻_F(v)`.
  have hin_le : F.inArcDegree u ≤ F.inArcDegree v := by
    rw [MixedGraph.inArcDegree_def, MixedGraph.inArcDegree_def]
    refine Finset.card_le_card fun x hx ↦ ?_
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ x, ?_⟩
    have hxX : x ∈ xFinset G := by
      by_contra hx_notX
      have hxY : x ∈ yFinset G := by
        rw [mem_yFinset]; exact (not_mem_xFinset_iff G x).mp hx_notX
      have hux : F.arc u x := corollary_2 G hmax hu hxY ((degreeOrient_arc G x u).mp hx.2).1.symm
      exact F.arc_asymm hx.2 hux
    have hdxu : G.degree u < G.degree x := ((degreeOrient_arc G x u).mp hx.2).2
    have hdxv : G.degree v < G.degree x := lt_of_le_of_lt hdeg hdxu
    have hxv : x ≠ v := fun h ↦ by subst h; omega
    have hadj : G.Adj x v := by
      by_contra hnot
      have heq := (claim_1 G hmax hxX hv hxv hnot).1
      omega
    exact (degreeOrient_arc G x v).mpr ⟨hadj, hdxv⟩
  -- Step 2: `|N⁺_{F[X]}(v)| ≤ |N⁺_{F[X]}(u)|`.
  have hout_X_le :
      ((xFinset G).filter (F.arc v)).card ≤ ((xFinset G).filter (F.arc u)).card := by
    refine Finset.card_le_card fun x hx ↦ ?_
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨hx.1, ?_⟩
    have hdvx : G.degree x < G.degree v := ((degreeOrient_arc G v x).mp hx.2).2
    have hdux : G.degree x < G.degree u := lt_of_lt_of_le hdvx hdeg
    have hux : u ≠ x := fun h ↦ by subst h; omega
    have hadj : G.Adj u x := by
      by_contra hnot
      have heq := (claim_1 G hmax hu hx.1 hux hnot).1
      omega
    exact (degreeOrient_arc G u x).mpr ⟨hadj, hdux⟩
  -- Step 3: `|N⁺_F(v) ∩ Y| ≤ |N⁺_F(u) ∩ Y|` and hence `d⁺_F(v) ≤ d⁺_F(u)`.
  have hY_arc_eq_adj : ∀ z ∈ xFinset G,
      (yFinset G).filter (F.arc z) = (yFinset G).filter (G.Adj z) := by
    intro z hz
    ext y
    simp only [Finset.mem_filter]
    refine and_congr_right fun hy ↦ ⟨fun h ↦ ((degreeOrient_arc G z y).mp h).1,
      fun h ↦ corollary_2 G hmax hz hy h⟩
  have hY_le :
      ((yFinset G).filter (F.arc v)).card ≤ ((yFinset G).filter (F.arc u)).card := by
    rw [hY_arc_eq_adj v hv, hY_arc_eq_adj u hu]
    have hdu := degree_eq_card_filter_x_add_y G u
    have hdv := degree_eq_card_filter_x_add_y G v
    rcases lt_or_eq_of_le hdeg with hlt | heq
    · have huv : u ≠ v := fun h ↦ by subst h; omega
      have hX2 : 2 ≤ (xFinset G).card :=
        Finset.one_lt_card.mpr ⟨u, hu, v, hv, huv⟩
      have hu_le := card_filter_adj_xFinset_le G hu
      have hv_ge := corollary_1_card G hmax hv
      omega
    · have hXeq := card_filter_xFinset_eq_of_degree_eq G hmax hu hv heq.symm
      omega
  have hout_le : F.outArcDegree v ≤ F.outArcDegree u := by
    rw [outArcDegree_eq_card_filter_x_add_y G v, outArcDegree_eq_card_filter_x_add_y G u]
    change ((xFinset G).filter (F.arc v)).card + ((yFinset G).filter (F.arc v)).card ≤
      ((xFinset G).filter (F.arc u)).card + ((yFinset G).filter (F.arc u)).card
    omega
  -- Step 4: swap `vw` to `uw` if `w ∈ (N⁺_F(v) \ N⁺_F(u)) ∩ Y`.
  intro w hwY hvw
  by_contra hnot_uw_arc
  have hnot_uw : ¬ G.Adj u w := fun hadj ↦ hnot_uw_arc (corollary_2 G hmax hu hwY hadj)
  have huv : u ≠ v := fun h ↦ by subst h; exact hnot_uw_arc hvw
  have huw : u ≠ w := fun h ↦ by
    subst h; exact Finset.disjoint_left.mp (disjoint_xFinset_yFinset G) hu hwY
  have hvw_ne : v ≠ w := F.ne_of_arc hvw
  let F₁ := delArc F v w
  have hF₁_ug : F₁.underlyingGraph = delEdge G v w := by
    rw [underlyingGraph_delArc F hvw, underlyingGraph_degreeOrient]
  have hnot₁ : ¬ F₁.underlyingGraph.Adj u w := by
    rw [hF₁_ug, delEdge_adj]
    exact fun h ↦ hnot_uw h.1
  let F' := addArc F₁ u w huw hnot₁
  have hF'_ug : F'.underlyingGraph = addEdge (delEdge G v w) u w := by
    rw [underlyingGraph_addArc, hF₁_ug]
  have h1_in_w : 1 ≤ F.inArcDegree w := by
    rw [MixedGraph.inArcDegree_def]
    exact Finset.one_le_card.mpr ⟨v, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩⟩
  have h1_deg_w : 1 ≤ F.degree w := by
    have h := F.degree_eq_digonDegree_add_outArcDegree_add_inArcDegree w
    omega
  have h1_out_v : 1 ≤ F.outArcDegree v := by
    rw [MixedGraph.outArcDegree_def]
    exact Finset.one_le_card.mpr ⟨w, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hvw⟩⟩
  have h1_deg_v : 1 ≤ F.degree v := by
    have h := F.degree_eq_digonDegree_add_outArcDegree_add_inArcDegree v
    omega
  have hbound := sub_complementarySecondZagrebIndex_ge_sum_of_agree_outside G
    (addEdge (delEdge G v w) u w) F' hF'_ug {u, v} (by
      intro x hx
      have hxu : x ≠ u := fun h ↦ hx (by simp [h])
      have hxv : x ≠ v := fun h ↦ hx (by simp [h])
      refine ⟨?_, ?_, ?_⟩
      · rw [outArcDegree_addArc F₁ huw hnot₁, outArcDegree_delArc F hvw]
        simp [F, hxu, hxv]
      · rw [inArcDegree_addArc F₁ huw hnot₁, inArcDegree_delArc F hvw]
        by_cases hxw : x = w
        · subst hxw
          simp only [↓reduceIte]
          change F.inArcDegree x - 1 + 1 = F.inArcDegree x
          omega
        · simp [F, hxw]
      · rw [degree_addArc F₁ huw hnot₁, degree_delArc F hvw]
        by_cases hxw : x = w
        · subst hxw
          simp only [hxu, hxv, or_true, ↓reduceIte]
          change F.degree x - 1 + 1 = F.degree x
          omega
        · simp [F, hxu, hxv, hxw])
  rw [Finset.sum_pair huv] at hbound
  have hou : F'.outArcDegree u = F.outArcDegree u + 1 := by
    rw [outArcDegree_addArc F₁ huw hnot₁, outArcDegree_delArc F hvw]
    simp [huv]
  have hiu : F'.inArcDegree u = F.inArcDegree u := by
    rw [inArcDegree_addArc F₁ huw hnot₁, inArcDegree_delArc F hvw]
    simp [huw]
  have hdu : F'.degree u = F.degree u + 1 := by
    rw [degree_addArc F₁ huw hnot₁, degree_delArc F hvw]
    simp [huv, huw]
  have hov : F'.outArcDegree v = F.outArcDegree v - 1 := by
    rw [outArcDegree_addArc F₁ huw hnot₁, outArcDegree_delArc F hvw]
    simp [huv.symm]
  have hiv : F'.inArcDegree v = F.inArcDegree v := by
    rw [inArcDegree_addArc F₁ huw hnot₁, inArcDegree_delArc F hvw]
    simp [hvw_ne]
  have hdv : F'.degree v = F.degree v - 1 := by
    rw [degree_addArc F₁ huw hnot₁, degree_delArc F hvw]
    simp [huv.symm, hvw_ne]
  have hov_cast : (F'.outArcDegree v : ℝ) = (F.outArcDegree v : ℝ) - 1 := by
    rw [hov, Nat.cast_sub h1_out_v, Nat.cast_one]
  have hdv_cast : (F'.degree v : ℝ) = (F.degree v : ℝ) - 1 := by
    rw [hdv, Nat.cast_sub h1_deg_v, Nat.cast_one]
  have hbound' :
      (((F'.outArcDegree u : ℝ) - (F'.inArcDegree u : ℝ)) * (F'.degree u : ℝ) ^ 2 -
        ((F.outArcDegree u : ℝ) - (F.inArcDegree u : ℝ)) * (F.degree u : ℝ) ^ 2) +
      (((F'.outArcDegree v : ℝ) - (F'.inArcDegree v : ℝ)) * (F'.degree v : ℝ) ^ 2 -
        ((F.outArcDegree v : ℝ) - (F.inArcDegree v : ℝ)) * (F.degree v : ℝ) ^ 2) ≤
      (addEdge (delEdge G v w) u w).complementarySecondZagrebIndex -
        G.complementarySecondZagrebIndex :=
    hbound
  rw [hou, hiu, hdu, hov_cast, hiv, hdv_cast] at hbound'
  have halg :
      ((((F.outArcDegree u + 1 : ℕ) : ℝ) - (F.inArcDegree u : ℝ)) *
          ((F.degree u + 1 : ℕ) : ℝ) ^ 2 -
        ((F.outArcDegree u : ℝ) - (F.inArcDegree u : ℝ)) * (F.degree u : ℝ) ^ 2) +
      ((((F.outArcDegree v : ℝ) - 1) - (F.inArcDegree v : ℝ)) * ((F.degree v : ℝ) - 1) ^ 2 -
        ((F.outArcDegree v : ℝ) - (F.inArcDegree v : ℝ)) * (F.degree v : ℝ) ^ 2) =
      ((F.degree u : ℝ) + 1) ^ 2 - ((F.degree v : ℝ) - 1) ^ 2 +
        ((F.outArcDegree u : ℝ) - (F.inArcDegree u : ℝ)) * (2 * (F.degree u : ℝ) + 1) -
        ((F.outArcDegree v : ℝ) - (F.inArcDegree v : ℝ)) * (2 * (F.degree v : ℝ) - 1) := by
    push_cast
    ring
  rw [halg] at hbound'
  have hdegR : (F.degree v : ℝ) ≤ (F.degree u : ℝ) := by
    rw [degree_degreeOrient, degree_degreeOrient]
    exact_mod_cast hdeg
  have h1dvR : (1 : ℝ) ≤ (F.degree v : ℝ) := by exact_mod_cast h1_deg_v
  have hu_ge : (F.inArcDegree u : ℝ) ≤ (F.outArcDegree u : ℝ) := by
    exact_mod_cast (mem_xFinset G u).mp hu
  have hv_ge : (F.inArcDegree v : ℝ) ≤ (F.outArcDegree v : ℝ) := by
    exact_mod_cast (mem_xFinset G v).mp hv
  have houtR : (F.outArcDegree v : ℝ) ≤ (F.outArcDegree u : ℝ) := by exact_mod_cast hout_le
  have hinR : (F.inArcDegree u : ℝ) ≤ (F.inArcDegree v : ℝ) := by exact_mod_cast hin_le
  have hlt : G.complementarySecondZagrebIndex <
      (addEdge (delEdge G v w) u w).complementarySecondZagrebIndex := by
    nlinarith
  exact hmax.not_lt (addEdge (delEdge G v w) u w) hlt

/-- **Claim 5** (finset-inclusion form, `main.tex:381-383`): for `u, v ∈ X` with
`d_G(v) ≤ d_G(u)`, `N⁺_F(v) ∩ Y ⊆ N⁺_F(u) ∩ Y`. -/
theorem claim_5_subset {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmax : IsMaxComplementarySecondZagreb G) {u v : V} (hu : u ∈ xFinset G)
    (hv : v ∈ xFinset G) (hdeg : G.degree v ≤ G.degree u) :
    (yFinset G).filter ((degreeOrient G).arc v) ⊆
      (yFinset G).filter ((degreeOrient G).arc u) := by
  intro w hw
  rw [Finset.mem_filter] at hw ⊢
  exact ⟨hw.1, claim_5 G hmax hu hv hdeg w hw.1 hw.2⟩

end Claim5

/-! ### 2. Claim 6 and Corollary 3 (`main.tex:409-436`) -/

section Claim6

private lemma claim_6_ordered {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmax : IsMaxComplementarySecondZagreb G) {u₀ v₀ : V} (hv₀ : v₀ ∈ xFinset G)
    {w₀ : V} (hw₀Y : w₀ ∈ yFinset G) (hu₀w₀ : (degreeOrient G).arc u₀ w₀)
    (hv₀w₀ : ¬ (degreeOrient G).arc v₀ w₀) : False := by
  classical
  let F := degreeOrient G
  have hin_le : F.inArcDegree w₀ ≤ F.inArcDegree v₀ := by
    rw [MixedGraph.inArcDegree_def, MixedGraph.inArcDegree_def]
    refine Finset.card_le_card fun x hx ↦ ?_
    rw [Finset.mem_filter] at hx ⊢
    refine ⟨Finset.mem_univ x, ?_⟩
    have hxX : x ∈ xFinset G := by
      by_contra hx_notX
      have hxY : x ∈ yFinset G := by
        rw [mem_yFinset]; exact (not_mem_xFinset_iff G x).mp hx_notX
      exact claim_4 G hmax x hxY w₀ hw₀Y ((degreeOrient_arc G x w₀).mp hx.2).1
    have hdeg_gt : G.degree v₀ < G.degree x := by
      by_contra hle
      push Not at hle
      exact hv₀w₀ (claim_5 G hmax hv₀ hxX hle w₀ hw₀Y hx.2)
    have hxv₀ : x ≠ v₀ := fun h ↦ by subst h; omega
    have hadj : G.Adj x v₀ := by
      by_contra hnot
      have heq := (claim_1 G hmax hxX hv₀ hxv₀ hnot).1
      omega
    exact (degreeOrient_arc G x v₀).mpr ⟨hadj, hdeg_gt⟩
  have hv₀_bal : F.inArcDegree v₀ ≤ F.outArcDegree v₀ := (mem_xFinset G v₀).mp hv₀
  have hdeg_v₀_ge : 2 * F.inArcDegree w₀ ≤ F.degree v₀ := by
    have h := F.degree_eq_digonDegree_add_outArcDegree_add_inArcDegree v₀
    omega
  have hout_w₀ : F.outArcDegree w₀ = 0 := by
    rw [MixedGraph.outArcDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro z _ hz
    by_cases hzY : z ∈ yFinset G
    · exact claim_4 G hmax w₀ hw₀Y z hzY ((degreeOrient_arc G w₀ z).mp hz).1
    · have hzX : z ∈ xFinset G := by
        rw [mem_xFinset]; exact (not_mem_yFinset_iff G z).mp hzY
      have hzw := corollary_2 G hmax hzX hw₀Y ((degreeOrient_arc G w₀ z).mp hz).1.symm
      exact F.arc_asymm hz hzw
  have hdig_w₀ : F.digonDegree w₀ = 0 := by
    rw [MixedGraph.digonDegree_def, ← SimpleGraph.card_neighborFinset_eq_degree,
      Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
    intro z hz
    have hdz : F.digon.Adj w₀ z := (F.digon.mem_neighborFinset w₀ z).mp hz
    by_cases hzY : z ∈ yFinset G
    · exact claim_2 G hmax hw₀Y hzY ((degreeOrient_digon_adj G w₀ z).mp hdz).1 hdz
    · have hzX : z ∈ xFinset G := by
        rw [mem_xFinset]; exact (not_mem_yFinset_iff G z).mp hzY
      have hzw : F.arc z w₀ :=
        corollary_2 G hmax hzX hw₀Y ((degreeOrient_digon_adj G w₀ z).mp hdz).1.symm
      exact F.disjoint_digon_arc hdz.symm hzw
  have hdeg_w₀ : F.degree w₀ = F.inArcDegree w₀ := by
    have h := F.degree_eq_digonDegree_add_outArcDegree_add_inArcDegree w₀
    omega
  have h1_in_w₀ : 1 ≤ F.inArcDegree w₀ := by
    rw [MixedGraph.inArcDegree_def]
    exact Finset.one_le_card.mpr ⟨u₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀w₀⟩⟩
  have hnot_adj : ¬ G.Adj v₀ w₀ := fun hadj ↦ hv₀w₀ (corollary_2 G hmax hv₀ hw₀Y hadj)
  have hne : v₀ ≠ w₀ := fun h ↦ by
    subst h; exact Finset.disjoint_left.mp (disjoint_xFinset_yFinset G) hv₀ hw₀Y
  have hnotF : ¬ F.underlyingGraph.Adj v₀ w₀ := by rwa [underlyingGraph_degreeOrient]
  let F' := addArc F v₀ w₀ hne hnotF
  have hF'_ug : F'.underlyingGraph = addEdge G v₀ w₀ := by
    rw [underlyingGraph_addArc, underlyingGraph_degreeOrient]
  have hbound := sub_complementarySecondZagrebIndex_ge_sum_of_agree_outside G (addEdge G v₀ w₀)
    F' hF'_ug {v₀, w₀} (by
      intro x hx
      have hxv : x ≠ v₀ := fun h ↦ hx (by simp [h])
      have hxw : x ≠ w₀ := fun h ↦ hx (by simp [h])
      refine ⟨?_, ?_, ?_⟩
      · simp [F', F, outArcDegree_addArc, hxv]
      · simp [F', F, inArcDegree_addArc, hxw]
      · simp [F', F, degree_addArc, hxv, hxw])
  rw [Finset.sum_pair hne] at hbound
  have hov : F'.outArcDegree v₀ = F.outArcDegree v₀ + 1 := by
    rw [outArcDegree_addArc F hne hnotF]; simp
  have hiv : F'.inArcDegree v₀ = F.inArcDegree v₀ := by
    rw [inArcDegree_addArc F hne hnotF]; simp [hne]
  have hdv : F'.degree v₀ = F.degree v₀ + 1 := by
    rw [degree_addArc F hne hnotF]; simp
  have how : F'.outArcDegree w₀ = 0 := by
    rw [outArcDegree_addArc F hne hnotF]; simp [hne.symm, hout_w₀]
  have hiw : F'.inArcDegree w₀ = F.inArcDegree w₀ + 1 := by
    rw [inArcDegree_addArc F hne hnotF]; simp
  have hdw : F'.degree w₀ = F.inArcDegree w₀ + 1 := by
    rw [degree_addArc F hne hnotF]; simp [hdeg_w₀]
  have hbound' :
      (((F'.outArcDegree v₀ : ℝ) - (F'.inArcDegree v₀ : ℝ)) * (F'.degree v₀ : ℝ) ^ 2 -
        ((F.outArcDegree v₀ : ℝ) - (F.inArcDegree v₀ : ℝ)) * (F.degree v₀ : ℝ) ^ 2) +
      (((F'.outArcDegree w₀ : ℝ) - (F'.inArcDegree w₀ : ℝ)) * (F'.degree w₀ : ℝ) ^ 2 -
        ((F.outArcDegree w₀ : ℝ) - (F.inArcDegree w₀ : ℝ)) * (F.degree w₀ : ℝ) ^ 2) ≤
      (addEdge G v₀ w₀).complementarySecondZagrebIndex - G.complementarySecondZagrebIndex :=
    hbound
  rw [hov, hiv, hdv, how, hiw, hdw, hout_w₀, hdeg_w₀] at hbound'
  have halg :
      ((((F.outArcDegree v₀ + 1 : ℕ) : ℝ) - (F.inArcDegree v₀ : ℝ)) *
          ((F.degree v₀ + 1 : ℕ) : ℝ) ^ 2 -
        ((F.outArcDegree v₀ : ℝ) - (F.inArcDegree v₀ : ℝ)) * (F.degree v₀ : ℝ) ^ 2) +
      ((((0 : ℕ) : ℝ) - ((F.inArcDegree w₀ + 1 : ℕ) : ℝ)) *
          ((F.inArcDegree w₀ + 1 : ℕ) : ℝ) ^ 2 -
        (((0 : ℕ) : ℝ) - (F.inArcDegree w₀ : ℝ)) * (F.inArcDegree w₀ : ℝ) ^ 2) =
      ((F.outArcDegree v₀ : ℝ) - (F.inArcDegree v₀ : ℝ)) * (2 * (F.degree v₀ : ℝ) + 1) +
        ((F.degree v₀ : ℝ) + 1) ^ 2 -
        (3 * (F.inArcDegree w₀ : ℝ) ^ 2 + 3 * (F.inArcDegree w₀ : ℝ) + 1) := by
    push_cast
    ring
  rw [halg] at hbound'
  have hbalR : (F.inArcDegree v₀ : ℝ) ≤ (F.outArcDegree v₀ : ℝ) := by exact_mod_cast hv₀_bal
  have hd_geR : 2 * (F.inArcDegree w₀ : ℝ) ≤ (F.degree v₀ : ℝ) := by exact_mod_cast hdeg_v₀_ge
  have hk_geR : (1 : ℝ) ≤ (F.inArcDegree w₀ : ℝ) := by exact_mod_cast h1_in_w₀
  have hlt : G.complementarySecondZagrebIndex <
      (addEdge G v₀ w₀).complementarySecondZagrebIndex := by
    nlinarith
  exact hmax.not_lt (addEdge G v₀ w₀) hlt

/-- **Claim 6** (`main.tex:409-411`): every pair of vertices `u, v ∈ X` shares the exact same set
of out-neighbors in `Y`: `N⁺_F(u) ∩ Y = N⁺_F(v) ∩ Y`. -/
theorem claim_6 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmax : IsMaxComplementarySecondZagreb G) {u v : V} (hu : u ∈ xFinset G)
    (hv : v ∈ xFinset G) :
    (yFinset G).filter ((degreeOrient G).arc u) = (yFinset G).filter ((degreeOrient G).arc v) := by
  rcases lt_trichotomy (G.degree u) (G.degree v) with hlt | heq | hgt
  · refine Finset.Subset.antisymm (claim_5_subset G hmax hv hu hlt.le) fun w hw ↦ ?_
    by_contra hnot
    rw [Finset.mem_filter] at hw
    have hnot_arc : ¬ (degreeOrient G).arc u w := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hw.1, h⟩)
    exact claim_6_ordered G hmax hu hw.1 hw.2 hnot_arc
  · exact Finset.Subset.antisymm (claim_5_subset G hmax hv hu heq.le)
      (claim_5_subset G hmax hu hv heq.ge)
  · refine Finset.Subset.antisymm (fun w hw ↦ ?_) (claim_5_subset G hmax hu hv hgt.le)
    by_contra hnot
    rw [Finset.mem_filter] at hw
    have hnot_arc : ¬ (degreeOrient G).arc v w := fun h ↦ hnot (Finset.mem_filter.mpr ⟨hw.1, h⟩)
    exact claim_6_ordered G hmax hv hw.1 hw.2 hnot_arc

/-- **Corollary 3** (`main.tex:434-436`): for every `u ∈ X` and every `v ∈ Y`, `u → v` is an arc
of `F = degreeOrient G` (in particular, `G.Adj u v`). -/
theorem corollary_3 {V : Type*} [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (hmax : IsMaxComplementarySecondZagreb G) {u v : V} (hu : u ∈ xFinset G)
    (hv : v ∈ yFinset G) :
    (degreeOrient G).arc u v := by
  have hv_pos : 0 < (degreeOrient G).inArcDegree v := by
    have hlt := (mem_yFinset G v).mp hv
    omega
  rw [MixedGraph.inArcDegree_def, Finset.card_pos] at hv_pos
  obtain ⟨w, hw⟩ := hv_pos
  have hwv : (degreeOrient G).arc w v := (Finset.mem_filter.mp hw).2
  have hwX : w ∈ xFinset G := by
    by_contra hw_notX
    have hwY : w ∈ yFinset G := by
      rw [mem_yFinset]; exact (not_mem_xFinset_iff G w).mp hw_notX
    exact claim_4 G hmax w hwY v hv ((degreeOrient_arc G w v).mp hwv).1
  have hmem_w : v ∈ (yFinset G).filter ((degreeOrient G).arc w) :=
    Finset.mem_filter.mpr ⟨hv, hwv⟩
  rw [claim_6 G hmax hwX hu] at hmem_w
  exact (Finset.mem_filter.mp hmem_w).2

end Claim6

end Papers.arxiv_2503_01343
