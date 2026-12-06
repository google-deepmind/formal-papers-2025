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

public import Papers.arxiv_2503_01343.Defs

import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-!
# Small-Order Boundary Counterexamples, Three-Vertex Witness, and `Y`-Nonemptiness

Boundary and non-vacuity results (under standard Lean axioms) for `Papers.arxiv_2503_01343`:

1. **Small-order counterexamples (`n = 1, 2`)**: for `Fin 1` and `Fin 2`, every simple graph is
   regular and has `complementarySecondZagrebIndex = 0`, so the edgeless graph `⊥` is extremal
   (`IsMaxComplementarySecondZagreb ⊥`) yet is not isomorphic to any complete-split graph
   `K_m ∨ K̄_{n - m}` with `1 ≤ m ≤ n - 1` (`max_cM2_counterexample_n2`,
   `max_cM2_counterexample_n1`), and on `Fin 2` its set `xFinset ⊥` does not induce a clique
   (`xFinset_isClique_counterexample_n2`).
2. **Positivity and nonemptiness of `Y` for `n ≥ 3`**: every finite vertex type with at least
   three vertices admits a graph with strictly positive complementary second Zagreb index
   (`exists_pos_cM2_of_three_le_card`), forcing every extremal graph `G` on `n ≥ 3` vertices to
   have `(yFinset G).Nonempty` (`yFinset_nonempty_of_isMax`).
3. **Three-vertex extremal witness**: `(⊤ : SimpleGraph (Fin 1)).join (⊥ : SimpleGraph (Fin 2))`
   (`K_1 ∨ K̄_2`) is extremal on `Fin 1 ⊕ Fin 2` (`cM₂ = 6`), providing a concrete non-vacuity
   witness for the `3 ≤ |V|` regime (`isMaxComplementarySecondZagreb_top_one_join_bot_two`).
-/

public section

namespace Papers.arxiv_2503_01343

/-! ### 0. Private Helpers -/

private lemma one_le_degree_of_adj {V : Type*} [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (h : G.Adj u v) : 1 ≤ G.degree u := by
  rw [← G.card_neighborFinset_eq_degree]
  exact Finset.one_le_card.mpr ⟨v, (G.mem_neighborFinset u v).mpr h⟩

private lemma degree_zero_eq_degree_one_fin_two (H : SimpleGraph (Fin 2))
    [DecidableRel H.Adj] :
    H.degree 0 = H.degree 1 := by
  rw [← H.card_neighborFinset_eq_degree, ← H.card_neighborFinset_eq_degree]
  by_cases h : H.Adj 0 1
  · have h0 : H.neighborFinset 0 = {1} := by
      ext x
      fin_cases x
      · simp
      · simp [SimpleGraph.mem_neighborFinset, h]
    have h1 : H.neighborFinset 1 = {0} := by
      ext x
      fin_cases x
      · simp [SimpleGraph.mem_neighborFinset, h.symm]
      · simp
    rw [h0, h1]
    simp
  · have h10 : ¬ H.Adj 1 0 := fun h' ↦ h h'.symm
    have h0 : H.neighborFinset 0 = ∅ := by
      ext x
      fin_cases x
      · simp
      · simp [SimpleGraph.mem_neighborFinset, h]
    have h1 : H.neighborFinset 1 = ∅ := by
      ext x
      fin_cases x
      · simp [SimpleGraph.mem_neighborFinset, h10]
      · simp
    rw [h0, h1]

private lemma complementarySecondZagrebIndex_fin_two_eq_zero (H : SimpleGraph (Fin 2))
    [DecidableRel H.Adj] :
    H.complementarySecondZagrebIndex = 0 := by
  have hreg : H.IsRegularOfDegree (H.degree 0) := fun u ↦ by
    fin_cases u
    · rfl
    · exact (degree_zero_eq_degree_one_fin_two H).symm
  exact hreg.complementarySecondZagrebIndex_eq_zero

private lemma complementarySecondZagrebIndex_le_six_of_card_eq_three {V : Type*} [Fintype V]
    (hV : Fintype.card V = 3) (H : SimpleGraph V) [DecidableRel H.Adj] :
    H.complementarySecondZagrebIndex ≤ 6 := by
  have hcard : H.edgeFinset.card ≤ 3 := by
    have hle := H.card_edgeFinset_le_card_choose_two
    rw [hV] at hle
    exact hle.trans (by decide)
  by_cases h3 : H.edgeFinset.card = 3
  · classical
    have hsub : H.edgeFinset ⊆ (⊤ : SimpleGraph V).edgeFinset :=
      SimpleGraph.edgeFinset_mono le_top
    have htop_card : (⊤ : SimpleGraph V).edgeFinset.card = 3 := by
      rw [SimpleGraph.card_edgeFinset_top_eq_card_choose_two, hV]
      decide
    have hedge_eq : H.edgeFinset = (⊤ : SimpleGraph V).edgeFinset :=
      Finset.eq_of_subset_of_card_le hsub (by omega)
    have hHtop : H = ⊤ := by
      ext u v
      constructor
      · exact fun huv ↦ H.ne_of_adj huv
      · intro hne
        have hs : s(u, v) ∈ (⊤ : SimpleGraph V).edgeFinset :=
          (SimpleGraph.mem_edgeFinset).mpr hne
        rw [← hedge_eq, SimpleGraph.mem_edgeFinset] at hs
        exact hs
    have hzero : H.complementarySecondZagrebIndex = 0 := by
      rw [SimpleGraph.complementarySecondZagrebIndex_eq_zero_iff]
      intro u v _
      have hdeg : ∀ x : V, H.degree x = Fintype.card V - 1 := fun x ↦ by
        rw [← SimpleGraph.ncard_neighborSet, hHtop, SimpleGraph.ncard_neighborSet]
        exact SimpleGraph.IsRegularOfDegree.top x
      rw [hdeg u, hdeg v]
    linarith
  · have hle2 : H.edgeFinset.card ≤ 2 := by omega
    rw [SimpleGraph.complementarySecondZagrebIndex_eq_sum_edgeFinset]
    have hterm : ∀ e ∈ H.edgeFinset,
        Sym2.lift ⟨fun u v ↦ |(H.degree u : ℝ) ^ 2 - (H.degree v : ℝ) ^ 2|,
          fun _ _ ↦ abs_sub_comm _ _⟩ e ≤ 3 := by
      intro e he
      induction e using Sym2.ind with
      | _ u v =>
        have huv : H.Adj u v := H.mem_edgeFinset.mp he
        have hu1 : 1 ≤ H.degree u := one_le_degree_of_adj H huv
        have hv1 : 1 ≤ H.degree v := one_le_degree_of_adj H huv.symm
        have hu2 : H.degree u ≤ 2 := by
          have hlt := H.degree_lt_card_verts u
          omega
        have hv2 : H.degree v ≤ 2 := by
          have hlt := H.degree_lt_card_verts v
          omega
        simp only [Sym2.lift_mk]
        rcases (by omega : H.degree u = 1 ∨ H.degree u = 2) with hu | hu <;>
          rcases (by omega : H.degree v = 1 ∨ H.degree v = 2) with hv | hv <;>
          simp [hu, hv] <;> norm_num
    have hsum :
        ∑ e ∈ H.edgeFinset,
          Sym2.lift ⟨fun u v ↦ |(H.degree u : ℝ) ^ 2 - (H.degree v : ℝ) ^ 2|,
            fun _ _ ↦ abs_sub_comm _ _⟩ e ≤
          ∑ _e ∈ H.edgeFinset, (3 : ℝ) :=
      Finset.sum_le_sum hterm
    rw [Finset.sum_const, nsmul_eq_mul] at hsum
    have hcast : (H.edgeFinset.card : ℝ) ≤ 2 := by exact_mod_cast hle2
    linarith

/-! ### 1. Small-Order Counterexamples (`n = 1, 2`) -/

/-- On `Fin 2`, the edgeless graph `⊥` maximizes `complementarySecondZagrebIndex` (`cM₂ = 0`),
yet is not isomorphic to `K_m ∨ K̄_{2 - m}` for any `1 ≤ m ≤ 1`. -/
theorem max_cM2_counterexample_n2 :
    IsMaxComplementarySecondZagreb (⊥ : SimpleGraph (Fin 2)) ∧
    ¬ ∃ m : ℕ, 1 ≤ m ∧ m ≤ Fintype.card (Fin 2) - 1 ∧
      Nonempty ((⊥ : SimpleGraph (Fin 2)) ≃g
        (⊤ : SimpleGraph (Fin m)).join (⊥ : SimpleGraph (Fin (Fintype.card (Fin 2) - m)))) := by
  refine ⟨(isMaxComplementarySecondZagreb_iff _).mpr fun H _ ↦ ?_, ?_⟩
  · rw [complementarySecondZagrebIndex_fin_two_eq_zero H,
      SimpleGraph.complementarySecondZagrebIndex_bot]
  · rintro ⟨m, hm1, hm2, ⟨e⟩⟩
    have hm_pos : 0 < m := by omega
    have hk_pos : 0 < Fintype.card (Fin 2) - m := by
      simp only [Fintype.card_fin] at hm2 ⊢
      omega
    let u : Fin m := ⟨0, hm_pos⟩
    let v : Fin (Fintype.card (Fin 2) - m) := ⟨0, hk_pos⟩
    have hadj_join :
        ((⊤ : SimpleGraph (Fin m)).join
          (⊥ : SimpleGraph (Fin (Fintype.card (Fin 2) - m)))).Adj (.inl u) (.inr v) := by
      simp
    have hadj_bot : (⊥ : SimpleGraph (Fin 2)).Adj (e.symm (.inl u)) (e.symm (.inr v)) :=
      e.symm.map_adj_iff.mpr hadj_join
    exact hadj_bot

/-- On `Fin 1`, the edgeless graph `⊥` maximizes `complementarySecondZagrebIndex` (`cM₂ = 0`),
yet is not isomorphic to `K_m ∨ K̄_{1 - m}` for any `1 ≤ m ≤ 0`. -/
theorem max_cM2_counterexample_n1 :
    IsMaxComplementarySecondZagreb (⊥ : SimpleGraph (Fin 1)) ∧
    ¬ ∃ m : ℕ, 1 ≤ m ∧ m ≤ Fintype.card (Fin 1) - 1 ∧
      Nonempty ((⊥ : SimpleGraph (Fin 1)) ≃g
        (⊤ : SimpleGraph (Fin m)).join (⊥ : SimpleGraph (Fin (Fintype.card (Fin 1) - m)))) := by
  refine ⟨(isMaxComplementarySecondZagreb_iff _).mpr fun H _ ↦ ?_, ?_⟩
  · rw [H.complementarySecondZagrebIndex_eq_zero_of_subsingleton,
      SimpleGraph.complementarySecondZagrebIndex_bot]
  · rintro ⟨m, hm1, hm2, _⟩
    simp only [Fintype.card_fin] at hm2
    omega

/-- On `Fin 2`, the edgeless graph `⊥` maximizes `complementarySecondZagrebIndex`, yet
`xFinset ⊥` does not induce a clique (`0, 1 ∈ xFinset ⊥`, `0 ≠ 1`, `¬ (⊥).Adj 0 1`),
witnessing the sharpness of `3 ≤ Fintype.card V` in `xFinset_isClique_of_isMax`. -/
theorem xFinset_isClique_counterexample_n2 :
    IsMaxComplementarySecondZagreb (⊥ : SimpleGraph (Fin 2)) ∧
    ¬ (∀ u ∈ xFinset (⊥ : SimpleGraph (Fin 2)),
        ∀ v ∈ xFinset (⊥ : SimpleGraph (Fin 2)), u ≠ v → (⊥ : SimpleGraph (Fin 2)).Adj u v) := by
  refine ⟨max_cM2_counterexample_n2.1, fun h ↦ ?_⟩
  have hmem : ∀ x : Fin 2, x ∈ xFinset (⊥ : SimpleGraph (Fin 2)) := fun x ↦ by
    simp [mem_xFinset, MixedGraph.inArcDegree_def]
  exact h 0 (hmem 0) 1 (hmem 1) (by decide)

/-! ### 2. Positivity of `cM₂` and Nonemptiness of `Y` for `n ≥ 3` -/

/-- Every finite vertex type `V` with `3 ≤ Fintype.card V` supports a simple graph whose
complementary second Zagreb index is strictly positive (realized by `K_1 ∨ K̄_{|V| - 1}`). -/
theorem exists_pos_cM2_of_three_le_card {V : Type*} [Fintype V]
    (hn : 3 ≤ Fintype.card V) :
    ∃ (H : SimpleGraph V), ∀ [DecidableRel H.Adj], 0 < H.complementarySecondZagrebIndex := by
  let k : ℕ := Fintype.card V - 1
  let K : SimpleGraph (Fin 1 ⊕ Fin k) := (⊤ : SimpleGraph (Fin 1)).join (⊥ : SimpleGraph (Fin k))
  let e : V ≃ Fin 1 ⊕ Fin k :=
    Fintype.equivOfCardEq (by simp only [k, Fintype.card_sum, Fintype.card_fin]; omega)
  let H : SimpleGraph V := K.comap e
  refine ⟨H, fun {inst} ↦ ?_⟩
  have iso : H ≃g K := SimpleGraph.Iso.comap e K
  have heq :
      @SimpleGraph.complementarySecondZagrebIndex V _ H inst =
        K.complementarySecondZagrebIndex :=
    @SimpleGraph.Iso.complementarySecondZagrebIndex_eq V (Fin 1 ⊕ Fin k) _ _ H K inst _ iso
  rw [heq, SimpleGraph.complementarySecondZagrebIndex_top_join_bot_of_pos (by omega)
    (by simp only [k]; omega)]
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by simp only [k]; omega : 0 < k)
  have hk_gt : (1 : ℝ) < ((1 + k - 1 : ℕ) : ℝ) := by
    exact_mod_cast (by simp only [k]; omega : 1 < 1 + k - 1)
  have hsub : (0 : ℝ) < ((1 + k - 1 : ℕ) : ℝ) ^ 2 - ((1 : ℕ) : ℝ) ^ 2 := by
    rw [Nat.cast_one]
    nlinarith
  have h1 : (0 : ℝ) < ((1 : ℕ) : ℝ) := by norm_num
  exact mul_pos (mul_pos h1 hk_pos) hsub

/-- On every vertex type `V` with `3 ≤ Fintype.card V`, any extremal graph `G` has nonempty
vertex set `Y` (`yFinset G`). -/
theorem yFinset_nonempty_of_isMax {V : Type*} [Fintype V] (hn : 3 ≤ Fintype.card V)
    (G : SimpleGraph V) [DecidableRel G.Adj] (hmax : IsMaxComplementarySecondZagreb G) :
    (yFinset G).Nonempty := by
  obtain ⟨H, hH⟩ := exists_pos_cM2_of_three_le_card hn
  have hpos : 0 < G.complementarySecondZagrebIndex := by
    let inst : DecidableRel H.Adj := Classical.decRel H.Adj
    exact lt_of_lt_of_le (@hH inst) (@IsMaxComplementarySecondZagreb.le_self V _ G _ hmax H inst)
  obtain ⟨a, b, hab, hne⟩ := (SimpleGraph.complementarySecondZagrebIndex_pos_iff G).mp hpos
  have harc : ∃ u₀ v₀ : V, (degreeOrient G).arc u₀ v₀ := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨b, a, (degreeOrient_arc G b a).mpr ⟨hab.symm, hlt⟩⟩
    · exact ⟨a, b, (degreeOrient_arc G a b).mpr ⟨hab, hgt⟩⟩
  obtain ⟨u₀, v₀, hu₀v₀⟩ := harc
  let S : Finset V := Finset.univ.filter fun u ↦ 0 < (degreeOrient G).outArcDegree u
  have hu₀S : u₀ ∈ S := by
    refine Finset.mem_filter.mpr ⟨Finset.mem_univ u₀, ?_⟩
    rw [MixedGraph.outArcDegree_def]
    exact Finset.card_pos.mpr ⟨v₀, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hu₀v₀⟩⟩
  obtain ⟨u, huS, humax⟩ := Finset.exists_max_image S (fun v ↦ G.degree v) ⟨u₀, hu₀S⟩
  have hin0 : (degreeOrient G).inArcDegree u = 0 := by
    rw [MixedGraph.inArcDegree_def, Finset.card_eq_zero, Finset.filter_eq_empty_iff]
    intro w _ hw
    have hdeg_lt : G.degree u < G.degree w := ((degreeOrient_arc G w u).mp hw).2
    have hwS : w ∈ S := by
      refine Finset.mem_filter.mpr ⟨Finset.mem_univ w, ?_⟩
      rw [MixedGraph.outArcDegree_def]
      exact Finset.card_pos.mpr ⟨u, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hw⟩⟩
    have hdeg_le : G.degree w ≤ G.degree u := humax w hwS
    omega
  have hout_pos : 0 < (degreeOrient G).outArcDegree u := (Finset.mem_filter.mp huS).2
  have hlt_u : (degreeOrient G).inArcDegree u < (degreeOrient G).outArcDegree u := by omega
  by_contra hemp
  have hle_all : ∀ v ∈ (Finset.univ : Finset V),
      (degreeOrient G).inArcDegree v ≤ (degreeOrient G).outArcDegree v := by
    intro v _
    have hnot : v ∉ yFinset G := fun hv ↦ hemp ⟨v, hv⟩
    exact (not_mem_yFinset_iff G v).mp hnot
  have hsum :
      ∑ v : V, (degreeOrient G).inArcDegree v < ∑ v : V, (degreeOrient G).outArcDegree v :=
    Finset.sum_lt_sum hle_all ⟨u, Finset.mem_univ u, hlt_u⟩
  rw [MixedGraph.sum_inArcDegree_eq_arcCount, MixedGraph.sum_outArcDegree_eq_arcCount] at hsum
  exact lt_irrefl _ hsum

/-! ### 3. Three-Vertex Extremal Non-Vacuity Witness -/

/-- The complete-split graph `K_1 ∨ K̄_2` on `Fin 1 ⊕ Fin 2` is extremal for
`complementarySecondZagrebIndex` (achieving `cM₂ = 6`), providing a non-vacuity witness for
`3 ≤ Fintype.card V`. -/
theorem isMaxComplementarySecondZagreb_top_one_join_bot_two :
    IsMaxComplementarySecondZagreb
      ((⊤ : SimpleGraph (Fin 1)).join (⊥ : SimpleGraph (Fin 2))) := by
  rw [isMaxComplementarySecondZagreb_iff]
  intro H _
  rw [SimpleGraph.complementarySecondZagrebIndex_top_one_join_bot_two]
  exact complementarySecondZagrebIndex_le_six_of_card_eq_three (by simp) H

end Papers.arxiv_2503_01343
