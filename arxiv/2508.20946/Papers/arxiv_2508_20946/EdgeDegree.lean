module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rajat Adak, L. Sunil Chandran,
   "Localization: A Framework to Generalize Extremal Graph Problems", arXiv:2508.20946v4,
   https://arxiv.org/abs/2508.20946. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.Copy
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.DeleteEdges
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Maps
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Papers.arxiv_2508_20946.Basic

import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Combinatorics.SimpleGraph.DegreeSum
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Papers.arxiv_2508_20946.VertexDegree

/-!
# Edge-Degree Clique Localization and Wood's Edge-Bounded Theorem

Formalizes the edge-degree localization framework for clique counts (Lemma 2, Theorem 9,
Corollary 4), Wood's edge-bounded clique theorem and total-clique corollary (Theorem 4,
Corollary 2), the Section 3.4 derivation of the vertex-degree clique bound (Theorem 8) from
the edge-degree localization bound, and concrete counterexamples documenting boundary-case and
equality discrepancies.

## Main declarations

* `Papers.arxiv_2508_20946.lem2_reduction`, `Papers.arxiv_2508_20946.lem2_ineq_iff`:
  edge-deletion reduction removing edges with `edgeWeight G e + 2 < t`.
* `Papers.arxiv_2508_20946.choose_add_two_div_choose_two`,
  `Papers.arxiv_2508_20946.thm1_ineq`, `Papers.arxiv_2508_20946.thm1`,
  `Papers.arxiv_2508_20946.thm1_eq_of_isDiamondFree`,
  `Papers.arxiv_2508_20946.isDiamondFree_iff_forall_edge_isClique`:
  edge-degree localized clique bound and repaired equality characterization.
* `Papers.arxiv_2508_20946.woodcor2`: localized total-clique bound summing over edges.
* `Papers.arxiv_2508_20946.edgeWeight_le_min_degree_sub_one`,
  `Papers.arxiv_2508_20946.wood2`, `Papers.arxiv_2508_20946.wood2_of_free_starGraph`,
  `Papers.arxiv_2508_20946.wood2_of_maxDegree`,
  `Papers.arxiv_2508_20946.woodCor1`, `Papers.arxiv_2508_20946.woodCor1_of_free_starGraph`,
  `Papers.arxiv_2508_20946.woodCor1_of_maxDegree`:
  Wood's edge-bounded clique theorem and total-clique corollary.
* `Papers.arxiv_2508_20946.sum_edgeFinset_add_eq_sum_degree_mul`,
  `Papers.arxiv_2508_20946.thm2_of_thm1`: deduction of the vertex-degree clique bound and its
  repaired equality characterization from `thm1_ineq` and `thm1`.
* `Papers.arxiv_2508_20946.diamondGraph_thm1_t_eq_three`,
  `Papers.arxiv_2508_20946.diamondGraph_lem2_t_eq_four`,
  `Papers.arxiv_2508_20946.cycleGraph_four_wood2_counterexample`:
  concrete `SimpleGraph` counterexamples witnessing the boundary-case and equality discrepancies.

## Source correspondence

Corresponds to Section 1 (Theorem 4, Corollary 2), Section 2 (Theorem 8, Theorem 9,
Corollary 4), Section 2.1 ("From Theorem 9 to Theorem 4"), Section 3.3 (Lemma 2, Theorem 9),
and Section 3.4 (proof of Theorem 8 using Theorem 9) of Rajat Adak and L. Sunil Chandran,
*Localization: A Framework to Generalize Extremal Graph Problems*, `arXiv:2508.20946v4`.

## Formalization notes

1. **Theorem 9 and Lemma 2 equality characterizations**: at `t = 3`, equality in Theorem 9 holds
   for every finite simple graph regardless of diamond-freeness (`diamondGraph_thm1_t_eq_three`).
   At `t = 4`, `diamondGraph` fails equality (`0 < 1 / 6`), whereas deleting `Y = {e | w(e) + 2
   < 4}`
   leaves a single edge, which is diamond-free and achieves equality `0 = 0` under its intrinsic
   edge weights (`diamondGraph_lem2_t_eq_four`). Thus Lemma 2 holds for ambient `edgeWeight G`
   rather than intrinsic weights on `G \ Y`, and the sharp `4 ≤ t` equality condition for
   Theorem 9 is that `edgeCommonNeighbors G e` is a clique in `G` for every `e ∈ E(G)` with
   `t - 2 ≤ edgeWeight G e`.
2. **Theorem 4 boundary cases**: requires `1 ≤ d` so `(d + 1).choose 2 ≠ 0`, and when
   `d + 1 < t`, both sides vanish for every graph of maximum degree at most `d`, giving equality
   without components being `K_{d+1}` or isolated vertices (`cycleGraph_four_wood2_counterexample`).
3. **Theorem 8 equality characterization**: equality always holds for `t = 2` as well as
   `t = 1`, and for `3 ≤ t` equality holds iff every vertex of degree at least `t - 1` has a
   clique neighborhood (`∀ v, t - 1 ≤ G.degree v → G.IsClique (G.neighborSet v)`).
-/

@[expose] public section

namespace Papers.arxiv_2508_20946

open Finset SimpleGraph

section Helpers

variable {V : Type*}

private lemma choose_eq_choose_iff_of_le {k w n : ℕ} (hk : 1 ≤ k) (hkn : k ≤ n) (hwn : w ≤ n) :
    w.choose k = n.choose k ↔ w = n := by
  refine ⟨fun h ↦ ?_, fun h ↦ h ▸ rfl⟩
  by_contra hne
  have hlt : w < n := lt_of_le_of_ne hwn hne
  rcases lt_or_ge w k with hwk | hkw
  · have h0 : w.choose k = 0 := Nat.choose_eq_zero_of_lt hwk
    have hpos : 0 < n.choose k := Nat.choose_pos hkn
    omega
  · have hsucc : (w + 1).choose k = w.choose (k - 1) + w.choose k := by
      have hk' : k - 1 + 1 = k := by omega
      rw [← hk']
      exact Nat.choose_succ_succ w (k - 1)
    have hpos : 0 < w.choose (k - 1) := Nat.choose_pos (by omega)
    have hle : (w + 1).choose k ≤ n.choose k := Nat.choose_le_choose k (by omega)
    omega

private lemma cliqueCount_zero [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    cliqueCount G 0 = 1 := by
  rw [cliqueCount_def]
  have h : G.cliqueFinset 0 = {∅} := by
    ext s
    simp only [mem_cliqueFinset_iff, isNClique_iff, Finset.card_eq_zero, Finset.mem_singleton]
    exact ⟨fun ⟨_, h0⟩ ↦ h0, fun h0 ↦ ⟨h0 ▸ by simp, h0⟩⟩
  rw [h, Finset.card_singleton]

private lemma cliqueCount_one [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    cliqueCount G 1 = Fintype.card V := by
  rw [cliqueCount_def]
  have h : G.cliqueFinset 1 = Finset.univ.powersetCard 1 := by
    ext s
    simp only [mem_cliqueFinset_iff, isNClique_iff, Finset.mem_powersetCard, Finset.subset_univ,
      true_and, and_iff_right_iff_imp]
    intro hcard
    obtain ⟨v, rfl⟩ := Finset.card_eq_one.mp hcard
    simp
  rw [h, Finset.card_powersetCard, Finset.card_univ, Nat.choose_one_right]

private lemma cliqueCount_two [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    cliqueCount G 2 = G.edgeFinset.card := by
  have h := sum_edgeFinset_cliqueCount_commonNeighbors G le_rfl
  simp only [Nat.choose_self, one_mul, Nat.sub_self, cliqueCount_zero, Finset.sum_const,
    smul_eq_mul, mul_one] at h
  exact h

private lemma edgeWeight_add_two_le_card [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    edgeWeight G e + 2 ≤ Fintype.card V := by
  classical
  induction e using Sym2.ind with | _ u v =>
  have huv : G.Adj u v := G.mem_edgeFinset.mp he
  let S : Finset V := insert u (insert v (edgeCommonNeighbors G s(u, v)))
  have hu : u ∉ insert v (edgeCommonNeighbors G s(u, v)) := by
    simp only [Finset.mem_insert, edgeCommonNeighbors_mk, Finset.mem_filter, Finset.mem_univ,
      true_and, not_or]
    exact ⟨huv.ne, fun h ↦ G.loopless.irrefl u h.1⟩
  have hv : v ∉ edgeCommonNeighbors G s(u, v) := by
    simp only [edgeCommonNeighbors_mk, Finset.mem_filter, Finset.mem_univ, true_and]
    exact fun h ↦ G.loopless.irrefl v h.2
  have hcard : S.card = edgeWeight G s(u, v) + 2 := by
    simp only [S, Finset.card_insert_of_notMem hu, Finset.card_insert_of_notMem hv,
      edgeWeight_def]
  rw [← hcard]
  exact Finset.card_le_univ S

private lemma sum_Icc_two_choose_add_two (k : ℕ) :
    (∑ t ∈ Finset.Icc 2 (k + 2), ((k + 2).choose t : ℝ)) =
      (2 : ℝ) ^ (k + 2) - (k : ℝ) - 3 := by
  have hpart : Finset.range (k + 3) = insert 0 (insert 1 (Finset.Icc 2 (k + 2))) := by
    ext t
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have h0 : (0 : ℕ) ∉ insert 1 (Finset.Icc 2 (k + 2)) := by simp
  have h1 : (1 : ℕ) ∉ Finset.Icc 2 (k + 2) := by simp
  have hsum : ∑ t ∈ Finset.range (k + 3), (k + 2).choose t = 2 ^ (k + 2) :=
    Nat.sum_range_choose (k + 2)
  rw [hpart, Finset.sum_insert h0, Finset.sum_insert h1, Nat.choose_zero_right,
    Nat.choose_one_right] at hsum
  have hcast : ((1 + (k + 2 + ∑ t ∈ Finset.Icc 2 (k + 2), (k + 2).choose t) : ℕ) : ℝ) =
      ((2 ^ (k + 2) : ℕ) : ℝ) := congrArg Nat.cast hsum
  push_cast at hcast
  linarith

end Helpers

/-! ### Edge-Deletion Reduction and Edge-Degree Localized Bound -/

section EdgeDegreeBounds

variable {V : Type*}

/-- Deleting edges of `G` with `edgeWeight G e + 2 < t` preserves both `cliqueCount G t` and the
sum of `(edgeWeight G e).choose (t - 2)` with respect to ambient edge weights in `G`. -/
theorem lem2_reduction [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 2 ≤ t) :
    let Y : Set (Sym2 V) := {e | e ∈ G.edgeSet ∧ edgeWeight G e + 2 < t}
    cliqueCount (G.deleteEdges Y) t = cliqueCount G t ∧
      ∑ e ∈ (G.deleteEdges Y).edgeFinset, (edgeWeight G e).choose (t - 2) =
        ∑ e ∈ G.edgeFinset, (edgeWeight G e).choose (t - 2) := by
  classical
  intro Y
  have hsub : G.deleteEdges Y ≤ G := G.deleteEdges_le Y
  have hcl : cliqueCount (G.deleteEdges Y) t = cliqueCount G t := by
    refine le_antisymm (cliqueCount_mono hsub t) ?_
    rw [cliqueCount_def, cliqueCount_def]
    refine Finset.card_le_card fun K hK ↦ ?_
    rw [mem_cliqueFinset_iff] at hK ⊢
    refine ⟨fun u hu v hv huv ↦ ?_, hK.2⟩
    have huv_G : G.Adj u v := hK.1 hu hv huv
    rw [deleteEdges_adj]
    refine ⟨huv_G, ?_⟩
    intro hY
    rw [Set.mem_ofPred_eq] at hY
    have hsub_cn : K \ {u, v} ⊆ edgeCommonNeighbors G s(u, v) := by
      intro x hx
      rw [Finset.mem_sdiff, Finset.mem_insert, Finset.mem_singleton, not_or] at hx
      rw [edgeCommonNeighbors_mk, Finset.mem_filter]
      exact ⟨Finset.mem_univ _, hK.1 hu hx.1 (Ne.symm hx.2.1),
        hK.1 hv hx.1 (Ne.symm hx.2.2)⟩
    have hcard_pair : ({u, v} : Finset V) ⊆ K := by
      intro x hx
      rcases Finset.mem_insert.mp hx with rfl | hx
      · exact hu
      · rw [Finset.mem_singleton.mp hx]; exact hv
    have hle : t - 2 ≤ edgeWeight G s(u, v) := by
      have h1 := Finset.card_le_card hsub_cn
      rw [Finset.card_sdiff_of_subset hcard_pair, hK.2, Finset.card_pair huv,
        ← edgeWeight_def] at h1
      exact h1
    omega
  have hsum : ∑ e ∈ (G.deleteEdges Y).edgeFinset, (edgeWeight G e).choose (t - 2) =
      ∑ e ∈ G.edgeFinset, (edgeWeight G e).choose (t - 2) := by
    have hsubE : (G.deleteEdges Y).edgeFinset ⊆ G.edgeFinset := edgeFinset_mono hsub
    refine Finset.sum_subset hsubE fun e heG heY ↦ ?_
    have he_set : e ∈ G.edgeSet := G.mem_edgeFinset.mp heG
    have hmemY : e ∈ Y := by
      by_contra hnot
      exact heY (mem_edgeFinset.mpr (by rw [edgeSet_deleteEdges]; exact ⟨he_set, hnot⟩))
    rw [Set.mem_ofPred_eq] at hmemY
    exact Nat.choose_eq_zero_of_lt (by omega)
  exact ⟨hcl, hsum⟩

/-- Binomial identity `choose (w + 2) t / choose (w + 2) 2 = (1 / choose t 2) * choose w (t - 2)`
for `2 ≤ t`. -/
theorem choose_add_two_div_choose_two {t : ℕ} (ht : 2 ≤ t) (w : ℕ) :
    ((w + 2).choose t : ℝ) / ((w + 2).choose 2 : ℝ) =
      (1 / (t.choose 2 : ℝ)) * (w.choose (t - 2) : ℝ) := by
  have hmul : (w + 2).choose t * t.choose 2 = (w + 2).choose 2 * w.choose (t - 2) := by
    simpa [Nat.add_sub_cancel] using Nat.choose_mul (n := w + 2) (k := t) (s := 2) ht
  have hw2 : ((w + 2).choose 2 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  have ht2 : (t.choose 2 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos ht))
  have hmulR : ((w + 2).choose t : ℝ) * (t.choose 2 : ℝ) =
      ((w + 2).choose 2 : ℝ) * (w.choose (t - 2) : ℝ) := by
    exact_mod_cast hmul
  field_simp [hw2, ht2]
  linarith

/-- Sum form of `choose_add_two_div_choose_two` over `G.edgeFinset`. -/
theorem sum_edgeFinset_choose_add_two_div_choose_two [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) :
    ∑ e ∈ G.edgeFinset,
        ((edgeWeight G e + 2).choose t : ℝ) / ((edgeWeight G e + 2).choose 2 : ℝ) =
      (1 / (t.choose 2 : ℝ)) *
        ∑ e ∈ G.edgeFinset, ((edgeWeight G e).choose (t - 2) : ℝ) := by
  simp_rw [choose_add_two_div_choose_two ht, ← Finset.mul_sum]

/-- Edge-deletion equivalence for the localized edge-degree clique inequality using ambient
weights `edgeWeight G` on `(G.deleteEdges Y).edgeFinset`. -/
theorem lem2_ineq_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 2 ≤ t) :
    let Y : Set (Sym2 V) := {e | e ∈ G.edgeSet ∧ edgeWeight G e + 2 < t}
    ((cliqueCount G t : ℝ) ≤
      ∑ e ∈ G.edgeFinset,
        ((edgeWeight G e + 2).choose t : ℝ) / ((edgeWeight G e + 2).choose 2 : ℝ)) ↔
    ((cliqueCount (G.deleteEdges Y) t : ℝ) ≤
      ∑ e ∈ (G.deleteEdges Y).edgeFinset,
        ((edgeWeight G e + 2).choose t : ℝ) / ((edgeWeight G e + 2).choose 2 : ℝ)) := by
  classical
  intro Y
  obtain ⟨hcl, _⟩ := lem2_reduction G ht
  have hsum_div :
      ∑ e ∈ (G.deleteEdges Y).edgeFinset,
          ((edgeWeight G e + 2).choose t : ℝ) / ((edgeWeight G e + 2).choose 2 : ℝ) =
        ∑ e ∈ G.edgeFinset,
          ((edgeWeight G e + 2).choose t : ℝ) / ((edgeWeight G e + 2).choose 2 : ℝ) := by
    have hsubE : (G.deleteEdges Y).edgeFinset ⊆ G.edgeFinset :=
      edgeFinset_mono (G.deleteEdges_le Y)
    refine Finset.sum_subset hsubE fun e heG heY ↦ ?_
    have he_set : e ∈ G.edgeSet := G.mem_edgeFinset.mp heG
    have hmemY : e ∈ Y := by
      by_contra hnot
      exact heY (mem_edgeFinset.mpr (by rw [edgeSet_deleteEdges]; exact ⟨he_set, hnot⟩))
    rw [Set.mem_ofPred_eq] at hmemY
    rw [Nat.choose_eq_zero_of_lt hmemY.2, Nat.cast_zero, zero_div]
  rw [hcl, hsum_div]

/-- Edge-degree localized clique inequality for `2 ≤ t`:
`N(G, K_t) ≤ ∑ e ∈ E(G), choose (w(e) + 2) t / choose (w(e) + 2) 2 = (1 / choose t 2) * ∑ ...`.
-/
theorem thm1_ineq [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 2 ≤ t) :
    ((cliqueCount G t : ℝ) ≤
      ∑ e ∈ G.edgeFinset,
        ((edgeWeight G e + 2).choose t : ℝ) / ((edgeWeight G e + 2).choose 2 : ℝ)) ∧
    (∑ e ∈ G.edgeFinset,
        ((edgeWeight G e + 2).choose t : ℝ) / ((edgeWeight G e + 2).choose 2 : ℝ) =
      (1 / (t.choose 2 : ℝ)) *
        ∑ e ∈ G.edgeFinset, ((edgeWeight G e).choose (t - 2) : ℝ)) := by
  have hsum := sum_edgeFinset_choose_add_two_div_choose_two G ht
  refine ⟨?_, hsum⟩
  rw [hsum]
  have hnat : ((t.choose 2 * cliqueCount G t : ℕ) : ℝ) ≤
      ((∑ e ∈ G.edgeFinset, (edgeWeight G e).choose (t - 2) : ℕ) : ℝ) :=
    Nat.cast_le.mpr (cliqueCount_mul_choose_two_le_sum_edgeWeight G ht)
  push_cast at hnat
  have ht2 : (0 : ℝ) < t.choose 2 := Nat.cast_pos.mpr (Nat.choose_pos ht)
  rw [one_div, inv_mul_eq_div, le_div_iff₀ ht2]
  linarith

/-- A finite simple graph is diamond-free iff the common neighborhood of every edge is a clique. -/
theorem isDiamondFree_iff_forall_edge_isClique [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] :
    IsDiamondFree G ↔ ∀ e ∈ G.edgeFinset, G.IsClique (edgeCommonNeighbors G e : Set V) := by
  rw [isDiamondFree_iff_forall_adj_isClique_inter]
  constructor
  · intro h e he
    induction e using Sym2.ind with | _ u v =>
    rw [coe_edgeCommonNeighbors_mk]
    exact h (G.mem_edgeFinset.mp he)
  · intro h u v huv
    change G.IsClique (G.commonNeighbors u v)
    rw [← coe_edgeCommonNeighbors_mk]
    exact h s(u, v) (G.mem_edgeFinset.mpr huv)

/-- Edge-degree localized clique bound with exact equality characterization for `2 ≤ t`: equality
always holds for `t = 2` and `t = 3`, and for `4 ≤ t` holds iff the common neighbors of every
edge of weight at least `t - 2` form a clique. -/
theorem thm1 [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 2 ≤ t) :
    ((cliqueCount G t : ℝ) ≤
      ∑ e ∈ G.edgeFinset,
        ((edgeWeight G e + 2).choose t : ℝ) / ((edgeWeight G e + 2).choose 2 : ℝ)) ∧
    (∑ e ∈ G.edgeFinset,
        ((edgeWeight G e + 2).choose t : ℝ) / ((edgeWeight G e + 2).choose 2 : ℝ) =
      (1 / (t.choose 2 : ℝ)) *
        ∑ e ∈ G.edgeFinset, ((edgeWeight G e).choose (t - 2) : ℝ)) ∧
    ((t = 2 ∨ t = 3 →
      (cliqueCount G t : ℝ) =
        ∑ e ∈ G.edgeFinset,
          ((edgeWeight G e + 2).choose t : ℝ) / ((edgeWeight G e + 2).choose 2 : ℝ)) ∧
     (4 ≤ t →
      ((cliqueCount G t : ℝ) =
        ∑ e ∈ G.edgeFinset,
          ((edgeWeight G e + 2).choose t : ℝ) / ((edgeWeight G e + 2).choose 2 : ℝ) ↔
        ∀ e ∈ G.edgeFinset, t - 2 ≤ edgeWeight G e →
          G.IsClique (edgeCommonNeighbors G e : Set V)))) := by
  obtain ⟨hineq, hsum⟩ := thm1_ineq G ht
  refine ⟨hineq, hsum, ?_, ?_⟩
  · rintro (rfl | rfl)
    · rw [hsum, cliqueCount_two]
      simp
    · rw [hsum]
      have h3 := sum_edgeFinset_cliqueCount_commonNeighbors G (by omega : 2 ≤ 3)
      have hterm : ∀ e ∈ G.edgeFinset,
          cliqueCount (G.induce (edgeCommonNeighbors G e : Set V)) (3 - 2) =
            (edgeWeight G e).choose (3 - 2) := fun e _ ↦ by
        rw [show 3 - 2 = 1 by rfl, cliqueCount_one, Nat.choose_one_right]
        exact (Fintype.card_of_subtype (edgeCommonNeighbors G e) (fun _ ↦ Finset.mem_coe)).trans
          (edgeWeight_def G e).symm
      rw [Finset.sum_congr rfl hterm] at h3
      have h3R : ((3 : ℕ).choose 2 : ℝ) * (cliqueCount G 3 : ℝ) =
          ∑ e ∈ G.edgeFinset, ((edgeWeight G e).choose (3 - 2) : ℝ) := by
        exact_mod_cast h3
      have hpos : ((3 : ℕ).choose 2 : ℝ) ≠ 0 := by norm_num
      rw [one_div, inv_mul_eq_div, eq_div_iff hpos]
      linarith
  · intro ht4
    rw [hsum]
    have ht2 : (t.choose 2 : ℝ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos ht))
    have hiff_nat :
        ((cliqueCount G t : ℝ) =
          (1 / (t.choose 2 : ℝ)) *
            ∑ e ∈ G.edgeFinset, ((edgeWeight G e).choose (t - 2) : ℝ)) ↔
        t.choose 2 * cliqueCount G t = ∑ e ∈ G.edgeFinset, (edgeWeight G e).choose (t - 2) := by
      rw [one_div, inv_mul_eq_div, eq_div_iff ht2, mul_comm]
      have hcast :
          (t.choose 2 : ℝ) * (cliqueCount G t : ℝ) =
            ((t.choose 2 * cliqueCount G t : ℕ) : ℝ) := by push_cast; rfl
      have hsum_cast :
          ∑ e ∈ G.edgeFinset, ((edgeWeight G e).choose (t - 2) : ℝ) =
            ((∑ e ∈ G.edgeFinset, (edgeWeight G e).choose (t - 2) : ℕ) : ℝ) := by
        push_cast; rfl
      rw [hcast, hsum_cast, Nat.cast_inj]
    exact hiff_nat.trans (cliqueCount_mul_choose_two_eq_sum_edgeWeight_iff G ht4)

/-- Every diamond-free graph attains equality in the edge-degree localized bound for all `2 ≤ t`.
-/
theorem thm1_eq_of_isDiamondFree [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (hG : IsDiamondFree G) {t : ℕ} (ht : 2 ≤ t) :
    (cliqueCount G t : ℝ) =
      ∑ e ∈ G.edgeFinset,
        ((edgeWeight G e + 2).choose t : ℝ) / ((edgeWeight G e + 2).choose 2 : ℝ) := by
  obtain ⟨_, _, h23, h4⟩ := thm1 G ht
  rcases lt_or_ge t 4 with hlt | hge
  · exact h23 (by omega)
  · rw [h4 hge]
    intro e he _
    exact (isDiamondFree_iff_forall_edge_isClique G).mp hG e he

/-- Localized total-clique bound summing over edges:
`N(G, K_{t ≥ 2}) ≤ ∑ e ∈ E(G), ∑ t ∈ Icc 2 (w(e) + 2), choose (w(e) + 2) t / choose (w(e) + 2) 2`.
-/
theorem woodcor2 [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    ((totalCliqueCountGe G 2 : ℝ) ≤
      ∑ e ∈ G.edgeFinset, ∑ t ∈ Finset.Icc 2 (edgeWeight G e + 2),
        ((edgeWeight G e + 2).choose t : ℝ) / ((edgeWeight G e + 2).choose 2 : ℝ)) ∧
    (∑ e ∈ G.edgeFinset, ∑ t ∈ Finset.Icc 2 (edgeWeight G e + 2),
        ((edgeWeight G e + 2).choose t : ℝ) / ((edgeWeight G e + 2).choose 2 : ℝ) =
      ∑ e ∈ G.edgeFinset,
        ((2 : ℝ) ^ (edgeWeight G e + 2) - (edgeWeight G e : ℝ) - 3) /
          ((edgeWeight G e + 2).choose 2 : ℝ)) := by
  have hsum_eval :
      ∑ e ∈ G.edgeFinset, ∑ t ∈ Finset.Icc 2 (edgeWeight G e + 2),
          ((edgeWeight G e + 2).choose t : ℝ) / ((edgeWeight G e + 2).choose 2 : ℝ) =
        ∑ e ∈ G.edgeFinset,
          ((2 : ℝ) ^ (edgeWeight G e + 2) - (edgeWeight G e : ℝ) - 3) /
            ((edgeWeight G e + 2).choose 2 : ℝ) := by
    refine Finset.sum_congr rfl fun e _ ↦ ?_
    simp_rw [div_eq_mul_inv, ← Finset.sum_mul, sum_Icc_two_choose_add_two]
  refine ⟨?_, hsum_eval⟩
  rw [totalCliqueCountGe_def, Nat.cast_sum]
  calc
    ∑ t ∈ Finset.Icc 2 (Fintype.card V), (cliqueCount G t : ℝ)
      ≤ ∑ t ∈ Finset.Icc 2 (Fintype.card V), ∑ e ∈ G.edgeFinset,
          ((edgeWeight G e + 2).choose t : ℝ) / ((edgeWeight G e + 2).choose 2 : ℝ) := by
        refine Finset.sum_le_sum fun t ht ↦ ?_
        exact (thm1_ineq G (Finset.mem_Icc.mp ht).1).1
    _ = ∑ e ∈ G.edgeFinset, ∑ t ∈ Finset.Icc 2 (Fintype.card V),
          ((edgeWeight G e + 2).choose t : ℝ) / ((edgeWeight G e + 2).choose 2 : ℝ) :=
        Finset.sum_comm
    _ = ∑ e ∈ G.edgeFinset, ∑ t ∈ Finset.Icc 2 (edgeWeight G e + 2),
          ((edgeWeight G e + 2).choose t : ℝ) / ((edgeWeight G e + 2).choose 2 : ℝ) := by
        refine Finset.sum_congr rfl fun e he ↦ ?_
        have hle : edgeWeight G e + 2 ≤ Fintype.card V := edgeWeight_add_two_le_card G he
        have hsub : Finset.Icc 2 (edgeWeight G e + 2) ⊆ Finset.Icc 2 (Fintype.card V) :=
          Finset.Icc_subset_Icc_right hle
        symm
        refine Finset.sum_subset hsub fun t htV hte ↦ ?_
        rw [Finset.mem_Icc] at htV hte
        have hgt : edgeWeight G e + 2 < t := by omega
        rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero, zero_div]

end EdgeDegreeBounds

/-! ### Wood's Edge-Bounded Clique Theorem and Corollary -/

section WoodEdgeBound

variable {V : Type*}

/-- For any edge `s(u, v)` of `G`, `edgeWeight G s(u, v)` is at most `G.degree u - 1` and
`G.degree v - 1`. -/
theorem edgeWeight_le_min_degree_sub_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {u v : V} (huv : G.Adj u v) :
    edgeWeight G s(u, v) ≤ G.degree u - 1 ∧ edgeWeight G s(u, v) ≤ G.degree v - 1 := by
  classical
  have hleft : ∀ {a b : V}, G.Adj a b → edgeWeight G s(a, b) ≤ G.degree a - 1 := by
    intro a b hab
    have hsub : edgeCommonNeighbors G s(a, b) ⊆ (G.neighborFinset a).erase b := by
      intro x hx
      rw [edgeCommonNeighbors_mk, Finset.mem_filter] at hx
      rw [Finset.mem_erase, G.mem_neighborFinset]
      exact ⟨G.ne_of_adj hx.2.2.symm, hx.2.1⟩
    have hmem : b ∈ G.neighborFinset a := (G.mem_neighborFinset a b).mpr hab
    calc
      edgeWeight G s(a, b) = (edgeCommonNeighbors G s(a, b)).card := rfl
      _ ≤ ((G.neighborFinset a).erase b).card := Finset.card_le_card hsub
      _ = (G.neighborFinset a).card - 1 := Finset.card_erase_of_mem hmem
      _ = G.degree a - 1 := by rw [G.card_neighborFinset_eq_degree]
  exact ⟨hleft huv, by rw [Sym2.eq_swap]; exact hleft huv.symm⟩

/-- If every vertex of `G` has degree at most `d`, then every edge of `G` has weight at most
`d - 1`. -/
theorem edgeWeight_le_sub_one_of_forall_degree_le [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : ∀ v : V, G.degree v ≤ d)
    {e : Sym2 V} (he : e ∈ G.edgeFinset) :
    edgeWeight G e ≤ d - 1 := by
  induction e using Sym2.ind with | _ u v =>
  have hle := (edgeWeight_le_min_degree_sub_one G (G.mem_edgeFinset.mp he)).1
  exact hle.trans (Nat.sub_le_sub_right (hd u) 1)

private lemma wood2_ineq_aux [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d t : ℕ} (hd : 1 ≤ d) (ht : 2 ≤ t)
    (hdeg : ∀ v : V, G.degree v ≤ d) :
    ((cliqueCount G t : ℝ) ≤
      (G.edgeFinset.card : ℝ) / ((d + 1).choose 2 : ℝ) * ((d + 1).choose t : ℝ)) ∧
    ((G.edgeFinset.card : ℝ) / ((d + 1).choose 2 : ℝ) * ((d + 1).choose t : ℝ) =
      (G.edgeFinset.card : ℝ) / (t.choose 2 : ℝ) * ((d - 1).choose (t - 2) : ℝ)) := by
  have heq : (G.edgeFinset.card : ℝ) / ((d + 1).choose 2 : ℝ) * ((d + 1).choose t : ℝ) =
      (G.edgeFinset.card : ℝ) / (t.choose 2 : ℝ) * ((d - 1).choose (t - 2) : ℝ) := by
    have hch := choose_add_two_div_choose_two ht (d - 1)
    rw [show d - 1 + 2 = d + 1 by omega] at hch
    calc
      (G.edgeFinset.card : ℝ) / ((d + 1).choose 2 : ℝ) * ((d + 1).choose t : ℝ)
        = (G.edgeFinset.card : ℝ) *
            (((d + 1).choose t : ℝ) / ((d + 1).choose 2 : ℝ)) := by ring
      _ = (G.edgeFinset.card : ℝ) *
            ((1 / (t.choose 2 : ℝ)) * ((d - 1).choose (t - 2) : ℝ)) := by rw [hch]
      _ = (G.edgeFinset.card : ℝ) / (t.choose 2 : ℝ) * ((d - 1).choose (t - 2) : ℝ) := by ring
  refine ⟨?_, heq⟩
  rw [heq]
  have h1 := (thm1_ineq G ht).1.trans_eq (thm1_ineq G ht).2
  have hsum :
      ∑ e ∈ G.edgeFinset, ((edgeWeight G e).choose (t - 2) : ℝ) ≤
        (G.edgeFinset.card : ℝ) * ((d - 1).choose (t - 2) : ℝ) := by
    calc
      ∑ e ∈ G.edgeFinset, ((edgeWeight G e).choose (t - 2) : ℝ)
        ≤ ∑ _e ∈ G.edgeFinset, ((d - 1).choose (t - 2) : ℝ) :=
          Finset.sum_le_sum fun e he ↦ Nat.cast_le.mpr
            (Nat.choose_le_choose _ (edgeWeight_le_sub_one_of_forall_degree_le G hdeg he))
      _ = (G.edgeFinset.card : ℝ) * ((d - 1).choose (t - 2) : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul]
  have ht2 : (0 : ℝ) ≤ 1 / (t.choose 2 : ℝ) := by positivity
  calc
    (cliqueCount G t : ℝ)
      ≤ (1 / (t.choose 2 : ℝ)) *
          ∑ e ∈ G.edgeFinset, ((edgeWeight G e).choose (t - 2) : ℝ) := h1
    _ ≤ (1 / (t.choose 2 : ℝ)) * ((G.edgeFinset.card : ℝ) * ((d - 1).choose (t - 2) : ℝ)) :=
        mul_le_mul_of_nonneg_left hsum ht2
    _ = (G.edgeFinset.card : ℝ) / (t.choose 2 : ℝ) * ((d - 1).choose (t - 2) : ℝ) := by ring

private lemma cliqueCount_eq_zero_of_forall_degree_le [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d t : ℕ} (hdeg : ∀ v : V, G.degree v ≤ d)
    (ht : d + 1 < t) :
    cliqueCount G t = 0 := by
  rw [cliqueCount_def, Finset.card_eq_zero, Finset.eq_empty_iff_forall_notMem]
  intro K hK
  rw [mem_cliqueFinset_iff] at hK
  have hKne : K.Nonempty := Finset.card_pos.mp (by rw [hK.2]; omega)
  obtain ⟨v, hv⟩ := hKne
  have hsub : K.erase v ⊆ G.neighborFinset v := fun x hx ↦ by
    rw [Finset.mem_erase] at hx
    exact (G.mem_neighborFinset v x).mpr (hK.1 hv hx.2 hx.1.symm)
  have hcard : t - 1 ≤ G.degree v := by
    rw [← G.card_neighborFinset_eq_degree]
    have h1 := Finset.card_le_card hsub
    rwa [Finset.card_erase_of_mem hv, hK.2] at h1
  have := hdeg v
  omega

private lemma isComponentCliques_of_forall_edgeWeight_eq [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hdeg : ∀ v : V, G.degree v ≤ d)
    (hw : ∀ e ∈ G.edgeFinset, edgeWeight G e = d - 1) :
    ∀ C : G.ConnectedComponent,
      Nat.card C.supp = 1 ∨ (Nat.card C.supp = d + 1 ∧ G.induce C.supp = ⊤) := by
  classical
  have hcl_nb : ∀ v : V, G.IsClique (G.neighborSet v) := by
    intro v x hx y hy hxy
    have hvx : G.Adj v x := (G.mem_neighborSet v x).mp hx
    have hwe : edgeWeight G s(v, x) = d - 1 := hw s(v, x) (G.mem_edgeFinset.mpr hvx)
    have hsub : edgeCommonNeighbors G s(v, x) ⊆ (G.neighborFinset v).erase x := by
      intro z hz
      rw [edgeCommonNeighbors_mk, Finset.mem_filter] at hz
      rw [Finset.mem_erase, G.mem_neighborFinset]
      exact ⟨G.ne_of_adj hz.2.2.symm, hz.2.1⟩
    have hx_mem : x ∈ G.neighborFinset v := (G.mem_neighborFinset v x).mpr hvx
    have hcard_le : ((G.neighborFinset v).erase x).card ≤ (edgeCommonNeighbors G s(v, x)).card := by
      rw [Finset.card_erase_of_mem hx_mem, G.card_neighborFinset_eq_degree, ← edgeWeight_def, hwe]
      exact Nat.sub_le_sub_right (hdeg v) 1
    have heq : edgeCommonNeighbors G s(v, x) = (G.neighborFinset v).erase x :=
      Finset.eq_of_subset_of_card_le hsub hcard_le
    have hy_mem : y ∈ (G.neighborFinset v).erase x :=
      Finset.mem_erase.mpr
        ⟨hxy.symm, (G.mem_neighborFinset v y).mpr ((G.mem_neighborSet v y).mp hy)⟩
    rw [← heq, edgeCommonNeighbors_mk, Finset.mem_filter] at hy_mem
    exact hy_mem.2.2
  have htop : ∀ C : G.ConnectedComponent, G.induce C.supp = ⊤ :=
    (isComponentCliques_iff_induce_eq_top G).mp
      ((isComponentCliques_iff_forall_neighborSet_isClique G).mpr hcl_nb)
  intro C
  have hne : C.supp.Nonempty := C.nonempty_supp
  obtain ⟨u, hu⟩ := hne
  have hpos : 0 < Nat.card C.supp := by
    rw [Nat.card_eq_fintype_card]
    exact Fintype.card_pos_iff.mpr ⟨⟨u, hu⟩⟩
  by_cases h1 : Nat.card C.supp = 1
  · exact Or.inl h1
  · refine Or.inr ⟨?_, htop C⟩
    have h2 : 2 ≤ Nat.card C.supp := by omega
    have hnt : Nontrivial C.supp := by
      rw [← Fintype.one_lt_card_iff_nontrivial, ← Nat.card_eq_fintype_card]
      omega
    obtain ⟨⟨v, hv⟩, huv⟩ := exists_ne (⟨u, hu⟩ : C.supp)
    have hadj : G.Adj u v := by
      have htop_adj : (⊤ : SimpleGraph C.supp).Adj ⟨u, hu⟩ ⟨v, hv⟩ := huv.symm
      rw [← htop C] at htop_adj
      exact htop_adj
    have hwe : edgeWeight G s(u, v) = d - 1 := hw s(u, v) (G.mem_edgeFinset.mpr hadj)
    have hle := (edgeWeight_le_min_degree_sub_one G hadj).1
    have hdeg_pos : 0 < G.degree u := (G.degree_pos_iff_exists_adj u).mpr ⟨v, hadj⟩
    have hdu : G.degree u = d := by
      have := hdeg u
      omega
    have hsupp : C.supp.toFinset = insert u (G.neighborFinset u) := by
      ext w
      simp only [Set.mem_toFinset, Finset.mem_insert, G.mem_neighborFinset]
      constructor
      · intro hwC
        by_cases hwu : w = u
        · exact Or.inl hwu
        · refine Or.inr ?_
          have hadj' : (⊤ : SimpleGraph C.supp).Adj ⟨u, hu⟩ ⟨w, hwC⟩ := by
            intro h; exact hwu (congrArg Subtype.val h).symm
          rw [← htop C] at hadj'
          exact hadj'
      · rintro (rfl | huw)
        · exact hu
        · exact C.mem_supp_of_adj_mem_supp hu huw
    rw [Nat.card_eq_fintype_card, ← Set.toFinset_card, hsupp,
      Finset.card_insert_of_notMem (G.notMem_neighborFinset_self u),
      G.card_neighborFinset_eq_degree, hdu]

private lemma eq_of_components_one_or_complete [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] {d t : ℕ} (hd : 1 ≤ d) (ht : 3 ≤ t)
    (hC : ∀ C : G.ConnectedComponent,
      Nat.card C.supp = 1 ∨ (Nat.card C.supp = d + 1 ∧ G.induce C.supp = ⊤)) :
    (cliqueCount G t : ℝ) =
      (G.edgeFinset.card : ℝ) / ((d + 1).choose 2 : ℝ) * ((d + 1).choose t : ℝ) := by
  classical
  have : Finite G.ConnectedComponent :=
    Finite.of_surjective G.connectedComponentMk Quot.mk_surjective
  let _ : Fintype G.ConnectedComponent := Fintype.ofFinite G.ConnectedComponent
  let bigC : Finset G.ConnectedComponent :=
    Finset.univ.filter fun C ↦ Nat.card C.supp = d + 1
  have hcl_comp : ∀ C : G.ConnectedComponent,
      cliqueCount (G.induce C.supp) t =
        if Nat.card C.supp = d + 1 then (d + 1).choose t else 0 := by
    intro C
    rcases hC C with h1 | ⟨hd1, htop⟩
    · have hne : Nat.card C.supp ≠ d + 1 := by omega
      split_ifs with h
      · exact (hne h).elim
      · exact cliqueCount_eq_zero_of_card_lt _ (by rw [← Nat.card_eq_fintype_card, h1]; omega)
    · split_ifs
      let eC : C.supp ≃ Fin (d + 1) :=
        Fintype.equivFinOfCardEq (by rw [← Nat.card_eq_fintype_card]; exact hd1)
      let iso : G.induce C.supp ≃g (⊤ : SimpleGraph (Fin (d + 1))) :=
        { toEquiv := eC
          map_rel_iff' := fun {a b} ↦ by
            have hadj : (G.induce C.supp).Adj a b ↔ (⊤ : SimpleGraph C.supp).Adj a b := by
              rw [htop]
            rw [hadj, top_adj, top_adj, eC.injective.ne_iff] }
      rw [cliqueCount_iso_congr iso t, cliqueCount_top_fin]
  have hcl_sum : cliqueCount G t = bigC.card * (d + 1).choose t := by
    rw [cliqueCount_eq_sum_connectedComponent G (by omega : 1 ≤ t),
      Finset.sum_congr rfl fun C _ ↦ hcl_comp C, Finset.sum_ite, Finset.sum_const_zero, add_zero,
      Finset.sum_const, smul_eq_mul]
  have hedge_comp : ∀ C : G.ConnectedComponent,
      C.toSimpleGraph.edgeSet.ncard = if Nat.card C.supp = d + 1 then (d + 1).choose 2 else 0 := by
    intro C
    change (G.induce C.supp).edgeSet.ncard = _
    rw [← (G.induce C.supp).coe_edgeFinset, Set.ncard_coe_finset]
    rcases hC C with h1 | ⟨hd1, htop⟩
    · have hne : Nat.card C.supp ≠ d + 1 := by omega
      split_ifs with h
      · exact (hne h).elim
      · have hle := (G.induce C.supp).card_edgeFinset_le_card_choose_two
        rw [← Nat.card_eq_fintype_card, h1] at hle
        simpa using hle
    · split_ifs
      have hcard_top : Fintype.card C.supp = d + 1 := by
        rw [← Nat.card_eq_fintype_card]; exact hd1
      rw [edgeFinset_inj.mpr htop, card_edgeFinset_top_eq_card_choose_two, hcard_top]
  have hedge_sum : G.edgeFinset.card = bigC.card * (d + 1).choose 2 := by
    have hsum := G.sum_connectedComponent_ncard_edgeSet
    rw [← G.coe_edgeFinset, Set.ncard_coe_finset] at hsum
    rw [← hsum, Finset.sum_congr rfl fun C _ ↦ hedge_comp C, Finset.sum_ite,
      Finset.sum_const_zero, add_zero, Finset.sum_const, smul_eq_mul]
  rw [hcl_sum, hedge_sum]
  push_cast
  have hd2 : ((d + 1).choose 2 : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
  field_simp [hd2]

/-- **Wood's edge-bounded clique theorem**: for `2 ≤ t`, `1 ≤ d`, and `G` of maximum degree at
most `d`,
`N(G, K_t) ≤ mex(m, K_t, K_{1, d+1}) ≤ (m / choose (d + 1) 2) * choose (d + 1) t`
`= (m / choose t 2) * choose (d - 1) (t - 2)`.
Equality always holds for `t = 2` or `d + 1 < t`, and for `3 ≤ t ≤ d + 1` holds iff every
connected component of `G` has size `1` or is a `K_{d+1}`. -/
theorem wood2 [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d t : ℕ} (hd : 1 ≤ d) (ht : 2 ≤ t) (hdeg : ∀ v : V, G.degree v ≤ d) :
    ((cliqueCount G t : ℝ) ≤
      (edgeExtremalNumber G.edgeFinset.card (⊤ : SimpleGraph (Fin t))
        (starGraph (0 : Fin (d + 2))) : ℝ)) ∧
    ((edgeExtremalNumber G.edgeFinset.card (⊤ : SimpleGraph (Fin t))
        (starGraph (0 : Fin (d + 2))) : ℝ) ≤
      (G.edgeFinset.card : ℝ) / ((d + 1).choose 2 : ℝ) * ((d + 1).choose t : ℝ)) ∧
    ((G.edgeFinset.card : ℝ) / ((d + 1).choose 2 : ℝ) * ((d + 1).choose t : ℝ) =
      (G.edgeFinset.card : ℝ) / (t.choose 2 : ℝ) * ((d - 1).choose (t - 2) : ℝ)) ∧
    ((t = 2 ∨ d + 1 < t →
      (cliqueCount G t : ℝ) =
        (G.edgeFinset.card : ℝ) / ((d + 1).choose 2 : ℝ) * ((d + 1).choose t : ℝ)) ∧
     (3 ≤ t → t ≤ d + 1 →
      ((cliqueCount G t : ℝ) =
        (G.edgeFinset.card : ℝ) / ((d + 1).choose 2 : ℝ) * ((d + 1).choose t : ℝ) ↔
        ∀ C : G.ConnectedComponent,
          Nat.card C.supp = 1 ∨
            (Nat.card C.supp = d + 1 ∧ G.induce C.supp = ⊤)))) := by
  classical
  have hfree : (starGraph (0 : Fin (d + 2))).Free G :=
    (free_starGraph_iff_forall_degree_le G d).mpr hdeg
  have hmex1 : (cliqueCount G t : ℝ) ≤
      (edgeExtremalNumber G.edgeFinset.card (⊤ : SimpleGraph (Fin t))
        (starGraph (0 : Fin (d + 2))) : ℝ) := by
    exact_mod_cast (copyCount_top_fin_eq_cliqueCount G t) ▸
      copyCount_top_le_edgeExtremalNumber G ht rfl hfree
  let S : Set ℕ := {k : ℕ | ∃ (n : ℕ) (H : SimpleGraph (Fin n)),
    H.edgeSet.ncard = G.edgeFinset.card ∧ (starGraph (0 : Fin (d + 2))).Free H ∧
      H.copyCount (⊤ : SimpleGraph (Fin t)) = k}
  have hmex2 : (edgeExtremalNumber G.edgeFinset.card (⊤ : SimpleGraph (Fin t))
      (starGraph (0 : Fin (d + 2))) : ℝ) ≤
      (G.edgeFinset.card : ℝ) / ((d + 1).choose 2 : ℝ) * ((d + 1).choose t : ℝ) := by
    rw [edgeExtremalNumber_def]
    by_cases hSne : S.Nonempty
    · have hbdd : BddAbove S := bddAbove_edgeExtremalNumber_top G.edgeFinset.card t ht _
      have hmem : sSup S ∈ S := Nat.sSup_mem hSne hbdd
      obtain ⟨n, H, hmH, hfreeH, hcopyH⟩ := hmem
      have hdegH : ∀ v : Fin n, H.degree v ≤ d :=
        (free_starGraph_iff_forall_degree_le H d).mp hfreeH
      have hmH' : H.edgeFinset.card = G.edgeFinset.card := by
        rwa [← H.coe_edgeFinset, Set.ncard_coe_finset] at hmH
      have hH := (wood2_ineq_aux H hd ht hdegH).1
      rw [← copyCount_top_fin_eq_cliqueCount H t, hcopyH, hmH'] at hH
      exact hH
    · change ((sSup S : ℕ) : ℝ) ≤ _
      rw [Set.not_nonempty_iff_eq_empty.mp hSne, csSup_empty, Nat.bot_eq_zero, Nat.cast_zero]
      positivity
  obtain ⟨_, heq⟩ := wood2_ineq_aux G hd ht hdeg
  refine ⟨hmex1, hmex2, heq, ?_, ?_⟩
  · rintro (rfl | hgt)
    · rw [cliqueCount_two]
      have hd2 : ((d + 1).choose 2 : ℝ) ≠ 0 :=
        Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos (by omega)))
      field_simp [hd2]
    · rw [cliqueCount_eq_zero_of_forall_degree_le G hdeg hgt, Nat.choose_eq_zero_of_lt hgt]
      simp
  · intro ht3 htd
    constructor
    · intro hEq
      have hsum_eq :
          ∑ e ∈ G.edgeFinset, ((edgeWeight G e).choose (t - 2) : ℝ) =
            ∑ _e ∈ G.edgeFinset, ((d - 1).choose (t - 2) : ℝ) := by
        have h1 := (thm1_ineq G ht).1.trans_eq (thm1_ineq G ht).2
        have hsum_le :
            ∑ e ∈ G.edgeFinset, ((edgeWeight G e).choose (t - 2) : ℝ) ≤
              ∑ _e ∈ G.edgeFinset, ((d - 1).choose (t - 2) : ℝ) :=
          Finset.sum_le_sum fun e he ↦ Nat.cast_le.mpr
            (Nat.choose_le_choose _ (edgeWeight_le_sub_one_of_forall_degree_le G hdeg he))
        have hsum_const :
            (1 / (t.choose 2 : ℝ)) * ∑ _e ∈ G.edgeFinset, ((d - 1).choose (t - 2) : ℝ) =
              (G.edgeFinset.card : ℝ) / ((d + 1).choose 2 : ℝ) * ((d + 1).choose t : ℝ) := by
          rw [Finset.sum_const, nsmul_eq_mul, heq]
          ring
        have ht2 : (0 : ℝ) < t.choose 2 := Nat.cast_pos.mpr (Nat.choose_pos ht)
        have h1' : (G.edgeFinset.card : ℝ) / ((d + 1).choose 2 : ℝ) * ((d + 1).choose t : ℝ) ≤
            (1 / (t.choose 2 : ℝ)) * ∑ e ∈ G.edgeFinset, ((edgeWeight G e).choose (t - 2) : ℝ) :=
          hEq.symm.trans_le h1
        have h2' :
            (1 / (t.choose 2 : ℝ)) *
                ∑ e ∈ G.edgeFinset, ((edgeWeight G e).choose (t - 2) : ℝ) ≤
              (1 / (t.choose 2 : ℝ)) * ∑ _e ∈ G.edgeFinset, ((d - 1).choose (t - 2) : ℝ) :=
          mul_le_mul_of_nonneg_left hsum_le (by positivity)
        have hmul_eq : (1 / (t.choose 2 : ℝ)) *
            ∑ e ∈ G.edgeFinset, ((edgeWeight G e).choose (t - 2) : ℝ) =
            (1 / (t.choose 2 : ℝ)) * ∑ _e ∈ G.edgeFinset, ((d - 1).choose (t - 2) : ℝ) :=
          le_antisymm h2' (hsum_const ▸ h1')
        exact mul_left_cancel₀ (one_div_ne_zero ht2.ne') hmul_eq
      have hsum_nat :
          ∑ e ∈ G.edgeFinset, (edgeWeight G e).choose (t - 2) =
            ∑ _e ∈ G.edgeFinset, (d - 1).choose (t - 2) := by
        exact_mod_cast hsum_eq
      have hterm_le : ∀ e ∈ G.edgeFinset,
          (edgeWeight G e).choose (t - 2) ≤ (d - 1).choose (t - 2) := fun e he ↦
        Nat.choose_le_choose _ (edgeWeight_le_sub_one_of_forall_degree_le G hdeg he)
      have hterm_eq : ∀ e ∈ G.edgeFinset,
          (edgeWeight G e).choose (t - 2) = (d - 1).choose (t - 2) :=
        (Finset.sum_eq_sum_iff_of_le hterm_le).mp hsum_nat
      have hw : ∀ e ∈ G.edgeFinset, edgeWeight G e = d - 1 := fun e he ↦
        (choose_eq_choose_iff_of_le (by omega) (by omega)
          (edgeWeight_le_sub_one_of_forall_degree_le G hdeg he)).mp (hterm_eq e he)
      exact isComponentCliques_of_forall_edgeWeight_eq G hd hdeg hw
    · exact eq_of_components_one_or_complete G hd ht3

/-- Star-free formulation of `wood2` replacing `∀ v, G.degree v ≤ d` with
`(starGraph (0 : Fin (d + 2))).Free G`. -/
theorem wood2_of_free_starGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d t : ℕ} (hd : 1 ≤ d) (ht : 2 ≤ t)
    (hfree : (starGraph (0 : Fin (d + 2))).Free G) :
    ((cliqueCount G t : ℝ) ≤
      (edgeExtremalNumber G.edgeFinset.card (⊤ : SimpleGraph (Fin t))
        (starGraph (0 : Fin (d + 2))) : ℝ)) ∧
    ((edgeExtremalNumber G.edgeFinset.card (⊤ : SimpleGraph (Fin t))
        (starGraph (0 : Fin (d + 2))) : ℝ) ≤
      (G.edgeFinset.card : ℝ) / ((d + 1).choose 2 : ℝ) * ((d + 1).choose t : ℝ)) ∧
    ((G.edgeFinset.card : ℝ) / ((d + 1).choose 2 : ℝ) * ((d + 1).choose t : ℝ) =
      (G.edgeFinset.card : ℝ) / (t.choose 2 : ℝ) * ((d - 1).choose (t - 2) : ℝ)) ∧
    ((t = 2 ∨ d + 1 < t →
      (cliqueCount G t : ℝ) =
        (G.edgeFinset.card : ℝ) / ((d + 1).choose 2 : ℝ) * ((d + 1).choose t : ℝ)) ∧
     (3 ≤ t → t ≤ d + 1 →
      ((cliqueCount G t : ℝ) =
        (G.edgeFinset.card : ℝ) / ((d + 1).choose 2 : ℝ) * ((d + 1).choose t : ℝ) ↔
        ∀ C : G.ConnectedComponent,
          Nat.card C.supp = 1 ∨
            (Nat.card C.supp = d + 1 ∧ G.induce C.supp = ⊤)))) :=
  wood2 G hd ht ((free_starGraph_iff_forall_degree_le G d).mp hfree)

/-- `G.maxDegree = d` formulation of Wood's edge-bounded clique theorem. -/
theorem wood2_of_maxDegree [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d t : ℕ} (hd : 1 ≤ d) (ht : 2 ≤ t) (hmax : G.maxDegree = d) :
    ((cliqueCount G t : ℝ) ≤
      (edgeExtremalNumber G.edgeFinset.card (⊤ : SimpleGraph (Fin t))
        (starGraph (0 : Fin (d + 2))) : ℝ)) ∧
    ((edgeExtremalNumber G.edgeFinset.card (⊤ : SimpleGraph (Fin t))
        (starGraph (0 : Fin (d + 2))) : ℝ) ≤
      (G.edgeFinset.card : ℝ) / ((d + 1).choose 2 : ℝ) * ((d + 1).choose t : ℝ)) ∧
    ((G.edgeFinset.card : ℝ) / ((d + 1).choose 2 : ℝ) * ((d + 1).choose t : ℝ) =
      (G.edgeFinset.card : ℝ) / (t.choose 2 : ℝ) * ((d - 1).choose (t - 2) : ℝ)) ∧
    ((t = 2 ∨ d + 1 < t →
      (cliqueCount G t : ℝ) =
        (G.edgeFinset.card : ℝ) / ((d + 1).choose 2 : ℝ) * ((d + 1).choose t : ℝ)) ∧
     (3 ≤ t → t ≤ d + 1 →
      ((cliqueCount G t : ℝ) =
        (G.edgeFinset.card : ℝ) / ((d + 1).choose 2 : ℝ) * ((d + 1).choose t : ℝ) ↔
        ∀ C : G.ConnectedComponent,
          Nat.card C.supp = 1 ∨
            (Nat.card C.supp = d + 1 ∧ G.induce C.supp = ⊤)))) :=
  wood2 G hd ht fun v ↦ hmax ▸ G.degree_le_maxDegree v

/-- **Wood's edge-bounded total-clique corollary**: for `1 ≤ d` and `∀ v, G.degree v ≤ d`,
`N(G, K_{t ≥ 2}) ≤ (m / choose (d + 1) 2) * (2 ^ (d + 1) - d - 2)`. -/
theorem woodCor1 [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd : 1 ≤ d) (hdeg : ∀ v : V, G.degree v ≤ d) :
    (totalCliqueCountGe G 2 : ℝ) ≤
      (G.edgeFinset.card : ℝ) / ((d + 1).choose 2 : ℝ) * ((2 : ℝ) ^ (d + 1) - (d : ℝ) - 2) := by
  have hIcc : ∑ t ∈ Finset.Icc 2 (Fintype.card V), ((d + 1).choose t : ℝ) ≤
      (2 : ℝ) ^ (d + 1) - (d : ℝ) - 2 := by
    have hsum := sum_Icc_two_choose_add_two (d - 1)
    rw [show d - 1 + 2 = d + 1 by omega, Nat.cast_sub hd, Nat.cast_one] at hsum
    have heq : (2 : ℝ) ^ (d + 1) - ((d : ℝ) - 1) - 3 = (2 : ℝ) ^ (d + 1) - (d : ℝ) - 2 := by
      ring
    rw [heq] at hsum
    rw [← hsum]
    rcases le_total (Fintype.card V) (d + 1) with hle | hge
    · exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right hle)
        (fun _ _ _ ↦ Nat.cast_nonneg _)
    · rw [← Finset.sum_subset (Finset.Icc_subset_Icc_right hge) fun t htV htd ↦ ?_]
      rw [Finset.mem_Icc] at htV htd
      have hgt : d + 1 < t := by omega
      rw [Nat.choose_eq_zero_of_lt hgt, Nat.cast_zero]
  rw [totalCliqueCountGe_def, Nat.cast_sum]
  calc
    ∑ t ∈ Finset.Icc 2 (Fintype.card V), (cliqueCount G t : ℝ)
      ≤ ∑ t ∈ Finset.Icc 2 (Fintype.card V),
          (G.edgeFinset.card : ℝ) / ((d + 1).choose 2 : ℝ) * ((d + 1).choose t : ℝ) :=
        Finset.sum_le_sum fun t ht ↦ (wood2_ineq_aux G hd (Finset.mem_Icc.mp ht).1 hdeg).1
    _ = (G.edgeFinset.card : ℝ) / ((d + 1).choose 2 : ℝ) *
          ∑ t ∈ Finset.Icc 2 (Fintype.card V), ((d + 1).choose t : ℝ) := by
        rw [← Finset.mul_sum]
    _ ≤ (G.edgeFinset.card : ℝ) / ((d + 1).choose 2 : ℝ) *
          ((2 : ℝ) ^ (d + 1) - (d : ℝ) - 2) :=
        mul_le_mul_of_nonneg_left hIcc (by positivity)

/-- Star-free formulation of `woodCor1`. -/
theorem woodCor1_of_free_starGraph [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d)
    (hfree : (starGraph (0 : Fin (d + 2))).Free G) :
    (totalCliqueCountGe G 2 : ℝ) ≤
      (G.edgeFinset.card : ℝ) / ((d + 1).choose 2 : ℝ) * ((2 : ℝ) ^ (d + 1) - (d : ℝ) - 2) :=
  woodCor1 G hd ((free_starGraph_iff_forall_degree_le G d).mp hfree)

/-- `G.maxDegree = d` formulation of `woodCor1`. -/
theorem woodCor1_of_maxDegree [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {d : ℕ} (hd : 1 ≤ d) (hmax : G.maxDegree = d) :
    (totalCliqueCountGe G 2 : ℝ) ≤
      (G.edgeFinset.card : ℝ) / ((d + 1).choose 2 : ℝ) * ((2 : ℝ) ^ (d + 1) - (d : ℝ) - 2) :=
  woodCor1 G hd fun v ↦ hmax ▸ G.degree_le_maxDegree v

end WoodEdgeBound

/-! ### Deduction of the Vertex-Degree Bound from Edge-Degree Localization -/

section VertexDegreeFromEdgeDegree

variable {V : Type*}

/-- Edge-endpoint double-counting identity: summing `f u + f v` over edges `s(u, v) ∈ E(G)` equals
`∑ v, G.degree v * f v`. -/
theorem sum_edgeFinset_add_eq_sum_degree_mul [Fintype V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (f : V → ℕ) :
    ∑ e ∈ G.edgeFinset,
        e.lift ⟨fun u v ↦ f u + f v, fun u v ↦ add_comm (f u) (f v)⟩ =
      ∑ v : V, G.degree v * f v := by
  classical
  let φ : (Σ v : V, {w : V // G.Adj v w}) ≃ G.Dart :=
    { toFun := fun p ↦ ⟨(p.1, p.2.1), p.2.2⟩
      invFun := fun d ↦ ⟨d.fst, ⟨d.snd, d.adj⟩⟩
      left_inv := fun _ ↦ rfl
      right_inv := fun _ ↦ rfl }
  have hfst : ∑ d : G.Dart, f d.fst = ∑ v : V, G.degree v * f v := by
    have hL : ∑ d : G.Dart, f d.fst = ∑ p : (Σ v : V, {w : V // G.Adj v w}), f p.1 :=
      (Fintype.sum_equiv φ (fun p ↦ f p.1) (fun d ↦ f d.fst) (fun _ ↦ rfl)).symm
    rw [hL, Fintype.sum_sigma]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    have hcard : Fintype.card {w : V // G.Adj v w} = G.degree v := by
      have e_nb : {w : V // G.Adj v w} ≃ G.neighborSet v :=
        { toFun := fun w ↦ ⟨w.1, (G.mem_neighborSet v w.1).mpr w.2⟩
          invFun := fun w ↦ ⟨w.1, (G.mem_neighborSet v w.1).mp w.2⟩
          left_inv := fun _ ↦ rfl
          right_inv := fun _ ↦ rfl }
      rw [Fintype.card_congr e_nb, G.card_neighborSet_eq_degree]
    simp only [Finset.sum_const, Finset.card_univ, hcard, smul_eq_mul]
  have hsnd : ∑ d : G.Dart, f d.snd = ∑ v : V, G.degree v * f v := by
    let ψ : G.Dart ≃ G.Dart :=
      { toFun := Dart.symm
        invFun := Dart.symm
        left_inv := Dart.symm_symm
        right_inv := Dart.symm_symm }
    have hswap : ∑ d : G.Dart, f d.snd = ∑ d : G.Dart, f d.fst :=
      (Fintype.sum_equiv ψ (fun d ↦ f d.fst) (fun d ↦ f d.snd) (fun _ ↦ rfl)).symm
    exact hswap.trans hfst
  have hdart : ∑ d : G.Dart, (f d.fst + f d.snd) =
      2 * ∑ e ∈ G.edgeFinset,
        e.lift ⟨fun u v ↦ f u + f v, fun u v ↦ add_comm (f u) (f v)⟩ := by
    rw [Finset.mul_sum]
    have hfib := Finset.sum_fiberwise_of_maps_to (s := Finset.univ) (t := G.edgeFinset)
      (g := fun d : G.Dart ↦ d.edge) (fun d _ ↦ G.mem_edgeFinset.mpr d.adj)
      (fun d ↦ f d.fst + f d.snd)
    rw [← hfib]
    refine Finset.sum_congr rfl fun e he ↦ ?_
    induction e using Sym2.ind with | _ u v =>
    have huv : G.Adj u v := G.mem_edgeFinset.mp he
    let d₁ : G.Dart := ⟨(u, v), huv⟩
    let d₂ : G.Dart := ⟨(v, u), huv.symm⟩
    have hset : (Finset.univ.filter fun d : G.Dart ↦ d.edge = s(u, v)) = {d₁, d₂} := by
      ext d
      simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
        Finset.mem_singleton, Dart.ext_iff, Prod.ext_iff, d₁, d₂]
      change s(d.fst, d.snd) = s(u, v) ↔ (d.fst = u ∧ d.snd = v) ∨ (d.fst = v ∧ d.snd = u)
      exact Sym2.eq_iff
    have hd12 : d₁ ≠ d₂ := fun h ↦ huv.ne (congrArg (fun d : G.Dart ↦ d.fst) h)
    rw [hset, Finset.sum_pair hd12]
    change (f u + f v) + (f v + f u) = 2 * (f u + f v)
    omega
  have hsum : ∑ d : G.Dart, (f d.fst + f d.snd) = 2 * ∑ v : V, G.degree v * f v := by
    rw [Finset.sum_add_distrib, hfst, hsnd, two_mul]
  omega

private lemma degree_mul_choose_sub_one [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] {t : ℕ} (ht : 2 ≤ t) (v : V) :
    G.degree v * (G.degree v - 1).choose (t - 2) = (t - 1) * (G.degree v).choose (t - 1) := by
  cases hdeg : G.degree v with
  | zero =>
    have h0 : (0 : ℕ).choose (t - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
    simp [h0]
  | succ k =>
    have h := Nat.add_one_mul_choose_eq k (t - 2)
    rw [show t - 2 + 1 = t - 1 by omega] at h
    simp only [Nat.add_sub_cancel]
    rw [Nat.mul_comm (t - 1)]
    exact h

private lemma choose_add_one_div_add_one {t : ℕ} (ht : 1 ≤ t) (k : ℕ) :
    ((k + 1).choose t : ℝ) / ((k : ℝ) + 1) = (1 / (t : ℝ)) * (k.choose (t - 1) : ℝ) := by
  have hnat : (k + 1) * k.choose (t - 1) = t * (k + 1).choose t := by
    have h := Nat.add_one_mul_choose_eq k (t - 1)
    rw [show t - 1 + 1 = t by omega] at h
    linarith
  have hR : ((k : ℝ) + 1) * (k.choose (t - 1) : ℝ) = (t : ℝ) * ((k + 1).choose t : ℝ) := by
    exact_mod_cast hnat
  have hk1 : (k : ℝ) + 1 ≠ 0 := by positivity
  have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  field_simp [hk1, ht0]
  linarith

/-- **Vertex-degree clique bound via `thm1_ineq`**: for `1 ≤ t`,
`N(G, K_t) ≤ ∑ v, choose (d(v) + 1) t / (d(v) + 1) = (1 / t) * ∑ v, choose d(v) (t - 1)`.
Equality always holds for `t = 1` and `t = 2`, and for `3 ≤ t` holds iff
`∀ v, t - 1 ≤ G.degree v → G.IsClique (G.neighborSet v)`. -/
theorem thm2_of_thm1 [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 1 ≤ t) :
    ((cliqueCount G t : ℝ) ≤
      ∑ v : V, ((G.degree v + 1).choose t : ℝ) / ((G.degree v : ℝ) + 1)) ∧
    (∑ v : V, ((G.degree v + 1).choose t : ℝ) / ((G.degree v : ℝ) + 1) =
      (1 / (t : ℝ)) * ∑ v : V, ((G.degree v).choose (t - 1) : ℝ)) ∧
    ((t = 1 ∨ t = 2 →
      (cliqueCount G t : ℝ) =
        ∑ v : V, ((G.degree v + 1).choose t : ℝ) / ((G.degree v : ℝ) + 1)) ∧
     (3 ≤ t →
      ((cliqueCount G t : ℝ) =
        ∑ v : V, ((G.degree v + 1).choose t : ℝ) / ((G.degree v : ℝ) + 1) ↔
        ∀ v : V, t - 1 ≤ G.degree v → G.IsClique (G.neighborSet v)))) := by
  have hsum_id :
      ∑ v : V, ((G.degree v + 1).choose t : ℝ) / ((G.degree v : ℝ) + 1) =
        (1 / (t : ℝ)) * ∑ v : V, ((G.degree v).choose (t - 1) : ℝ) := by
    simp_rw [choose_add_one_div_add_one ht, ← Finset.mul_sum]
  rcases eq_or_lt_of_le ht with rfl | ht2
  · have hcl1 : (cliqueCount G 1 : ℝ) = (Fintype.card V : ℝ) := by
      rw [cliqueCount_one]
    have hrhs1 : ∑ v : V, ((G.degree v + 1).choose 1 : ℝ) / ((G.degree v : ℝ) + 1) =
        (Fintype.card V : ℝ) := by
      have hterm : ∀ v : V, ((G.degree v + 1).choose 1 : ℝ) / ((G.degree v : ℝ) + 1) = 1 := by
        intro v
        rw [Nat.choose_one_right, Nat.cast_add, Nat.cast_one]
        have hpos : (G.degree v : ℝ) + 1 ≠ 0 := by positivity
        exact div_self hpos
      rw [Finset.sum_congr rfl fun v _ ↦ hterm v, Finset.sum_const, Finset.card_univ,
        nsmul_eq_mul, mul_one]
    refine ⟨by linarith, hsum_id, fun _ ↦ by linarith, fun h3 ↦ by omega⟩
  · have ht2' : 2 ≤ t := ht2
    let f : V → ℕ := fun v ↦ (G.degree v - 1).choose (t - 2)
    have hedge_le : ∀ e ∈ G.edgeFinset,
        2 * (edgeWeight G e).choose (t - 2) ≤
          e.lift ⟨fun u v ↦ f u + f v, fun u v ↦ add_comm (f u) (f v)⟩ := by
      intro e he
      induction e using Sym2.ind with | _ u v =>
      have hmin := edgeWeight_le_min_degree_sub_one G (G.mem_edgeFinset.mp he)
      have h1 : (edgeWeight G s(u, v)).choose (t - 2) ≤ f u := Nat.choose_le_choose _ hmin.1
      have h2 : (edgeWeight G s(u, v)).choose (t - 2) ≤ f v := Nat.choose_le_choose _ hmin.2
      change 2 * (edgeWeight G s(u, v)).choose (t - 2) ≤ f u + f v
      omega
    have hsum_nat :
        2 * ∑ e ∈ G.edgeFinset, (edgeWeight G e).choose (t - 2) ≤
          (t - 1) * ∑ v : V, (G.degree v).choose (t - 1) := by
      calc
        2 * ∑ e ∈ G.edgeFinset, (edgeWeight G e).choose (t - 2)
          = ∑ e ∈ G.edgeFinset, 2 * (edgeWeight G e).choose (t - 2) := Finset.mul_sum _ _ _
        _ ≤ ∑ e ∈ G.edgeFinset,
              e.lift ⟨fun u v ↦ f u + f v, fun u v ↦ add_comm (f u) (f v)⟩ :=
            Finset.sum_le_sum hedge_le
        _ = ∑ v : V, G.degree v * f v := sum_edgeFinset_add_eq_sum_degree_mul G f
        _ = ∑ v : V, (t - 1) * (G.degree v).choose (t - 1) :=
            Finset.sum_congr rfl fun v _ ↦ degree_mul_choose_sub_one G ht2' v
        _ = (t - 1) * ∑ v : V, (G.degree v).choose (t - 1) := by rw [← Finset.mul_sum]
    have hcoeff : (1 / (t.choose 2 : ℝ)) * (((t - 1 : ℕ) : ℝ) / 2) = 1 / (t : ℝ) := by
      have hct : t.choose 2 * 2 = t * (t - 1) := by
        rw [Nat.choose_two_right]
        exact Nat.div_mul_cancel (Nat.even_mul_pred_self t).two_dvd
      have hctR : (t.choose 2 : ℝ) * 2 = (t : ℝ) * ((t - 1 : ℕ) : ℝ) := by exact_mod_cast hct
      have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have htm1 : ((t - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      have hct0 : (t.choose 2 : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos ht2'))
      field_simp [ht0, htm1, hct0]
      linarith
    have hstep1 := (thm1_ineq G ht2').1.trans_eq (thm1_ineq G ht2').2
    have hstep2 :
        (1 / (t.choose 2 : ℝ)) * ∑ e ∈ G.edgeFinset, ((edgeWeight G e).choose (t - 2) : ℝ) ≤
          (1 / (t : ℝ)) * ∑ v : V, ((G.degree v).choose (t - 1) : ℝ) := by
      have hR : 2 * ∑ e ∈ G.edgeFinset, ((edgeWeight G e).choose (t - 2) : ℝ) ≤
          ((t - 1 : ℕ) : ℝ) * ∑ v : V, ((G.degree v).choose (t - 1) : ℝ) := by
        exact_mod_cast hsum_nat
      have hdiv : ∑ e ∈ G.edgeFinset, ((edgeWeight G e).choose (t - 2) : ℝ) ≤
          (((t - 1 : ℕ) : ℝ) / 2) * ∑ v : V, ((G.degree v).choose (t - 1) : ℝ) := by
        linarith
      calc
        (1 / (t.choose 2 : ℝ)) * ∑ e ∈ G.edgeFinset, ((edgeWeight G e).choose (t - 2) : ℝ)
          ≤ (1 / (t.choose 2 : ℝ)) *
              ((((t - 1 : ℕ) : ℝ) / 2) * ∑ v : V, ((G.degree v).choose (t - 1) : ℝ)) :=
            mul_le_mul_of_nonneg_left hdiv (by positivity)
        _ = (1 / (t : ℝ)) * ∑ v : V, ((G.degree v).choose (t - 1) : ℝ) := by
            rw [← mul_assoc, hcoeff]
    have hineq : (cliqueCount G t : ℝ) ≤
        ∑ v : V, ((G.degree v + 1).choose t : ℝ) / ((G.degree v : ℝ) + 1) := by
      rw [hsum_id]
      exact hstep1.trans hstep2
    refine ⟨hineq, hsum_id, ?_, ?_⟩
    · rintro (rfl | rfl)
      · omega
      · rw [hsum_id, cliqueCount_two]
        have hdeg_sum : ∑ v : V, ((G.degree v).choose (2 - 1) : ℝ) =
            2 * (G.edgeFinset.card : ℝ) := by
          simp only [show 2 - 1 = 1 by rfl, Nat.choose_one_right]
          exact_mod_cast G.sum_degrees_eq_twice_card_edges
        rw [hdeg_sum]
        ring
    · intro ht3
      rw [hsum_id]
      constructor
      · intro hEq
        have hstep2_eq :
            (1 / (t.choose 2 : ℝ)) * ∑ e ∈ G.edgeFinset, ((edgeWeight G e).choose (t - 2) : ℝ) =
              (1 / (t : ℝ)) * ∑ v : V, ((G.degree v).choose (t - 1) : ℝ) :=
          le_antisymm hstep2 (hEq ▸ hstep1)
        have hsum_eqR :
            2 * ∑ e ∈ G.edgeFinset, ((edgeWeight G e).choose (t - 2) : ℝ) =
              ((t - 1 : ℕ) : ℝ) * ∑ v : V, ((G.degree v).choose (t - 1) : ℝ) := by
          have ht2pos : (t.choose 2 : ℝ) ≠ 0 :=
            Nat.cast_ne_zero.mpr (Nat.ne_of_gt (Nat.choose_pos ht2'))
          have hmul := congrArg (fun x ↦ (t.choose 2 : ℝ) * (2 * x)) hstep2_eq
          have hlhs : (t.choose 2 : ℝ) * (2 * ((1 / (t.choose 2 : ℝ)) *
              ∑ e ∈ G.edgeFinset, ((edgeWeight G e).choose (t - 2) : ℝ))) =
              2 * ∑ e ∈ G.edgeFinset, ((edgeWeight G e).choose (t - 2) : ℝ) := by
            field_simp [ht2pos]
          have hrhs : (t.choose 2 : ℝ) * (2 * ((1 / (t : ℝ)) *
              ∑ v : V, ((G.degree v).choose (t - 1) : ℝ))) =
              ((t - 1 : ℕ) : ℝ) * ∑ v : V, ((G.degree v).choose (t - 1) : ℝ) := by
            have hct : t.choose 2 * 2 = t * (t - 1) := by
              rw [Nat.choose_two_right]
              exact Nat.div_mul_cancel (Nat.even_mul_pred_self t).two_dvd
            have hctR : (t.choose 2 : ℝ) * 2 = (t : ℝ) * ((t - 1 : ℕ) : ℝ) := by
              exact_mod_cast hct
            have ht0 : (t : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            field_simp [ht0]
            calc
              (t.choose 2 : ℝ) * 2 * ∑ v : V, ((G.degree v).choose (t - 1) : ℝ)
                = ((t : ℝ) * ((t - 1 : ℕ) : ℝ)) * ∑ v : V, ((G.degree v).choose (t - 1) : ℝ) := by
                  rw [hctR]
              _ = _ := by ring
          linarith
        have hsum_eqN :
            2 * ∑ e ∈ G.edgeFinset, (edgeWeight G e).choose (t - 2) =
              (t - 1) * ∑ v : V, (G.degree v).choose (t - 1) := by
          exact_mod_cast hsum_eqR
        have hpair_eq :
            ∑ e ∈ G.edgeFinset, 2 * (edgeWeight G e).choose (t - 2) =
              ∑ e ∈ G.edgeFinset,
                e.lift ⟨fun u v ↦ f u + f v, fun u v ↦ add_comm (f u) (f v)⟩ := by
          calc
            ∑ e ∈ G.edgeFinset, 2 * (edgeWeight G e).choose (t - 2)
              = 2 * ∑ e ∈ G.edgeFinset, (edgeWeight G e).choose (t - 2) :=
                (Finset.mul_sum _ _ _).symm
            _ = (t - 1) * ∑ v : V, (G.degree v).choose (t - 1) := hsum_eqN
            _ = ∑ v : V, (t - 1) * (G.degree v).choose (t - 1) := Finset.mul_sum _ _ _
            _ = ∑ v : V, G.degree v * f v :=
                Finset.sum_congr rfl fun v _ ↦ (degree_mul_choose_sub_one G ht2' v).symm
            _ = _ := (sum_edgeFinset_add_eq_sum_degree_mul G f).symm
        have hterm_eq := (Finset.sum_eq_sum_iff_of_le hedge_le).mp hpair_eq
        intro v hv x hx y hy hxy
        have hvx : G.Adj v x := (G.mem_neighborSet v x).mp hx
        have he_mem : s(v, x) ∈ G.edgeFinset := G.mem_edgeFinset.mpr hvx
        have he_eq := hterm_eq s(v, x) he_mem
        change 2 * (edgeWeight G s(v, x)).choose (t - 2) = f v + f x at he_eq
        have hmin := edgeWeight_le_min_degree_sub_one G hvx
        have hle1 : (edgeWeight G s(v, x)).choose (t - 2) ≤ f v := Nat.choose_le_choose _ hmin.1
        have hle2 : (edgeWeight G s(v, x)).choose (t - 2) ≤ f x := Nat.choose_le_choose _ hmin.2
        have hw_choose : (edgeWeight G s(v, x)).choose (t - 2) = f v := by omega
        have hw_eq : edgeWeight G s(v, x) = G.degree v - 1 :=
          (choose_eq_choose_iff_of_le (by omega) (by omega) hmin.1).mp hw_choose
        have hsub : edgeCommonNeighbors G s(v, x) ⊆ (G.neighborFinset v).erase x := by
          intro z hz
          rw [edgeCommonNeighbors_mk, Finset.mem_filter] at hz
          rw [Finset.mem_erase, G.mem_neighborFinset]
          exact ⟨G.ne_of_adj hz.2.2.symm, hz.2.1⟩
        have hx_mem : x ∈ G.neighborFinset v := (G.mem_neighborFinset v x).mpr hvx
        have hcard_le :
            ((G.neighborFinset v).erase x).card ≤ (edgeCommonNeighbors G s(v, x)).card := by
          rw [Finset.card_erase_of_mem hx_mem, G.card_neighborFinset_eq_degree,
            ← edgeWeight_def, hw_eq]
        have heq_cn : edgeCommonNeighbors G s(v, x) = (G.neighborFinset v).erase x :=
          Finset.eq_of_subset_of_card_le hsub hcard_le
        have hy_mem : y ∈ (G.neighborFinset v).erase x :=
          Finset.mem_erase.mpr
            ⟨hxy.symm, (G.mem_neighborFinset v y).mpr ((G.mem_neighborSet v y).mp hy)⟩
        rw [← heq_cn, edgeCommonNeighbors_mk, Finset.mem_filter] at hy_mem
        exact hy_mem.2.2
      · intro hdegcl
        have hthm1_eq :
            (cliqueCount G t : ℝ) =
              (1 / (t.choose 2 : ℝ)) *
                ∑ e ∈ G.edgeFinset, ((edgeWeight G e).choose (t - 2) : ℝ) := by
          obtain ⟨_, hsum1, h23, h4⟩ := thm1 G ht2'
          rw [← hsum1]
          rcases lt_or_ge t 4 with hlt | hge
          · exact h23 (by omega)
          · rw [h4 hge]
            intro e he hw
            induction e using Sym2.ind with | _ u v =>
            have huv : G.Adj u v := G.mem_edgeFinset.mp he
            have hle_u := (edgeWeight_le_min_degree_sub_one G huv).1
            have hcl_u : G.IsClique (G.neighborSet u) := hdegcl u (by omega)
            intro x hx y hy hxy
            rw [Finset.mem_coe, edgeCommonNeighbors_mk, Finset.mem_filter] at hx hy
            exact hcl_u hx.2.1 hy.2.1 hxy
        have hpair_eq : ∀ e ∈ G.edgeFinset,
            2 * (edgeWeight G e).choose (t - 2) =
              e.lift ⟨fun u v ↦ f u + f v, fun u v ↦ add_comm (f u) (f v)⟩ := by
          intro e he
          induction e using Sym2.ind with | _ u v =>
          have huv : G.Adj u v := G.mem_edgeFinset.mp he
          change 2 * (edgeWeight G s(u, v)).choose (t - 2) = f u + f v
          have hhelper : ∀ {a b : V}, G.Adj a b → t - 1 ≤ G.degree a →
              edgeWeight G s(a, b) = G.degree a - 1 ∧ G.degree a ≤ G.degree b := by
            intro a b hab ha_deg
            have hcl_a : G.IsClique (G.neighborSet a) := hdegcl a ha_deg
            have heq_cn : edgeCommonNeighbors G s(a, b) = (G.neighborFinset a).erase b := by
              ext z
              simp only [edgeCommonNeighbors_mk, Finset.mem_filter, Finset.mem_univ, true_and,
                Finset.mem_erase, G.mem_neighborFinset]
              refine ⟨fun ⟨haz, hbz⟩ ↦ ⟨G.ne_of_adj hbz.symm, haz⟩, fun ⟨hzb, haz⟩ ↦ ⟨haz, ?_⟩⟩
              exact (hcl_a haz hab hzb).symm
            have hw_a : edgeWeight G s(a, b) = G.degree a - 1 := by
              rw [edgeWeight_def, heq_cn,
                Finset.card_erase_of_mem ((G.mem_neighborFinset a b).mpr hab),
                G.card_neighborFinset_eq_degree]
            have hsub_b : insert a ((G.neighborFinset a).erase b) ⊆ G.neighborFinset b := by
              intro z hz
              rcases Finset.mem_insert.mp hz with hza | hz
              · rw [hza]; exact (G.mem_neighborFinset b a).mpr hab.symm
              · rw [← heq_cn, edgeCommonNeighbors_mk, Finset.mem_filter] at hz
                exact (G.mem_neighborFinset b z).mpr hz.2.2
            have ha_not : a ∉ (G.neighborFinset a).erase b := fun h ↦
              G.notMem_neighborFinset_self a (Finset.mem_erase.mp h).2
            have hcard_b : G.degree a ≤ G.degree b := by
              have h1 := Finset.card_le_card hsub_b
              rw [Finset.card_insert_of_notMem ha_not,
                Finset.card_erase_of_mem ((G.mem_neighborFinset a b).mpr hab),
                G.card_neighborFinset_eq_degree, G.card_neighborFinset_eq_degree] at h1
              have hpos : 0 < G.degree a := (G.degree_pos_iff_exists_adj a).mpr ⟨b, hab⟩
              omega
            exact ⟨hw_a, hcard_b⟩
          by_cases hu : t - 1 ≤ G.degree u
          · obtain ⟨hwu, hduv⟩ := hhelper huv hu
            have hv : t - 1 ≤ G.degree v := hu.trans hduv
            obtain ⟨hwv, _⟩ := hhelper huv.symm hv
            rw [Sym2.eq_swap] at hwv
            have hduv_eq : G.degree u - 1 = G.degree v - 1 := hwu.symm.trans hwv
            change 2 * (edgeWeight G s(u, v)).choose (t - 2) =
              (G.degree u - 1).choose (t - 2) + (G.degree v - 1).choose (t - 2)
            rw [hwu, hduv_eq]
            omega
          · by_cases hv : t - 1 ≤ G.degree v
            · obtain ⟨hwv, hdvu⟩ := hhelper huv.symm hv
              have hu' : t - 1 ≤ G.degree u := hv.trans hdvu
              exact (hu hu').elim
            · have hmin := edgeWeight_le_min_degree_sub_one G huv
              have hw0 : (edgeWeight G s(u, v)).choose (t - 2) = 0 :=
                Nat.choose_eq_zero_of_lt (by omega)
              have hu0 : f u = 0 := Nat.choose_eq_zero_of_lt (by omega)
              have hv0 : f v = 0 := Nat.choose_eq_zero_of_lt (by omega)
              rw [hw0, hu0, hv0]
        have hstep2_eq :
            (1 / (t.choose 2 : ℝ)) * ∑ e ∈ G.edgeFinset, ((edgeWeight G e).choose (t - 2) : ℝ) =
              (1 / (t : ℝ)) * ∑ v : V, ((G.degree v).choose (t - 1) : ℝ) := by
          have hnat_eq :
              2 * ∑ e ∈ G.edgeFinset, (edgeWeight G e).choose (t - 2) =
                (t - 1) * ∑ v : V, (G.degree v).choose (t - 1) := by
            calc
              2 * ∑ e ∈ G.edgeFinset, (edgeWeight G e).choose (t - 2)
                = ∑ e ∈ G.edgeFinset, 2 * (edgeWeight G e).choose (t - 2) := Finset.mul_sum _ _ _
              _ = ∑ e ∈ G.edgeFinset,
                    e.lift ⟨fun u v ↦ f u + f v, fun u v ↦ add_comm (f u) (f v)⟩ :=
                  Finset.sum_congr rfl hpair_eq
              _ = ∑ v : V, G.degree v * f v := sum_edgeFinset_add_eq_sum_degree_mul G f
              _ = ∑ v : V, (t - 1) * (G.degree v).choose (t - 1) :=
                  Finset.sum_congr rfl fun v _ ↦ degree_mul_choose_sub_one G ht2' v
              _ = (t - 1) * ∑ v : V, (G.degree v).choose (t - 1) := by rw [← Finset.mul_sum]
          have hR : 2 * ∑ e ∈ G.edgeFinset, ((edgeWeight G e).choose (t - 2) : ℝ) =
              ((t - 1 : ℕ) : ℝ) * ∑ v : V, ((G.degree v).choose (t - 1) : ℝ) := by
            exact_mod_cast hnat_eq
          have hdiv : ∑ e ∈ G.edgeFinset, ((edgeWeight G e).choose (t - 2) : ℝ) =
              (((t - 1 : ℕ) : ℝ) / 2) * ∑ v : V, ((G.degree v).choose (t - 1) : ℝ) := by
            linarith
          rw [hdiv, ← mul_assoc, hcoeff]
        exact hthm1_eq.trans hstep2_eq

end VertexDegreeFromEdgeDegree

/-! ### Boundary-Case and Equality Counterexamples -/

section ErrataCounterexamples

/-- Counterexample to the unrestricted diamond-free equality condition at `t = 3`:
`diamondGraph` attains equality `2 = 2` despite containing an induced diamond, and deleting
`{e | e ∈ E(G) ∧ w(e) + 2 < 3}` leaves `diamondGraph` unchanged. -/
theorem diamondGraph_thm1_t_eq_three :
    (cliqueCount diamondGraph 3 : ℝ) =
      ∑ e ∈ diamondGraph.edgeFinset,
        ((edgeWeight diamondGraph e + 2).choose 3 : ℝ) /
          ((edgeWeight diamondGraph e + 2).choose 2 : ℝ) ∧
    (cliqueCount diamondGraph 3 : ℝ) = 2 ∧
    ¬ IsDiamondFree diamondGraph ∧
    ¬ IsDiamondFree (diamondGraph.deleteEdges
      {e | e ∈ diamondGraph.edgeSet ∧ edgeWeight diamondGraph e + 2 < 3}) := by
  have heq : (cliqueCount diamondGraph 3 : ℝ) =
      ∑ e ∈ diamondGraph.edgeFinset,
        ((edgeWeight diamondGraph e + 2).choose 3 : ℝ) /
          ((edgeWeight diamondGraph e + 2).choose 2 : ℝ) :=
    (thm1 diamondGraph (by omega : 2 ≤ 3)).2.2.1 (Or.inr rfl)
  have hcl : cliqueCount diamondGraph 3 = 2 := by decide
  have hclR : (cliqueCount diamondGraph 3 : ℝ) = 2 := by exact_mod_cast hcl
  have hnd : ¬ IsDiamondFree diamondGraph := fun h ↦ h.false Embedding.refl
  have hY : {e | e ∈ diamondGraph.edgeSet ∧ edgeWeight diamondGraph e + 2 < 3} =
      (∅ : Set (Sym2 (Fin 4))) := by
    ext e
    simp only [Set.mem_ofPred_eq, Set.mem_empty_iff_false, iff_false, not_and]
    intro he
    induction e using Sym2.ind with | _ u v =>
    intro hw
    fin_cases u <;> fin_cases v <;> exact absurd (And.intro he hw) (by decide)
  have hdel : diamondGraph.deleteEdges
      {e | e ∈ diamondGraph.edgeSet ∧ edgeWeight diamondGraph e + 2 < 3} = diamondGraph := by
    rw [hY, deleteEdges_empty]
  exact ⟨heq, hclR, hnd, fun h ↦ hnd (hdel ▸ h)⟩

/-- Counterexample to the edge-deletion and diamond-free equality claims at `t = 4`:
`diamondGraph` fails equality (`0 < 1 / 6`), while deleting `Y = {e | e ∈ E(G) ∧ w(e) + 2 < 4}`
yields a single-edge graph which is diamond-free and achieves equality `0 = 0` with its intrinsic
edge weights. -/
theorem diamondGraph_lem2_t_eq_four :
    let Y : Set (Sym2 (Fin 4)) :=
      {e | e ∈ diamondGraph.edgeSet ∧ edgeWeight diamondGraph e + 2 < 4}
    (cliqueCount diamondGraph 4 : ℝ) = 0 ∧
    ∑ e ∈ diamondGraph.edgeFinset,
        ((edgeWeight diamondGraph e + 2).choose 4 : ℝ) /
          ((edgeWeight diamondGraph e + 2).choose 2 : ℝ) = 1 / 6 ∧
    IsDiamondFree (diamondGraph.deleteEdges Y) ∧
    (cliqueCount (diamondGraph.deleteEdges Y) 4 : ℝ) =
      ∑ e ∈ (diamondGraph.deleteEdges Y).edgeFinset,
        ((edgeWeight (diamondGraph.deleteEdges Y) e + 2).choose 4 : ℝ) /
          ((edgeWeight (diamondGraph.deleteEdges Y) e + 2).choose 2 : ℝ) := by
  intro Y
  have hcl : cliqueCount diamondGraph 4 = 0 := by decide
  have hclR : (cliqueCount diamondGraph 4 : ℝ) = 0 := by exact_mod_cast hcl
  have hsum_nat : ∑ e ∈ diamondGraph.edgeFinset, (edgeWeight diamondGraph e).choose 2 = 1 := by
    decide
  have hsumR : ∑ e ∈ diamondGraph.edgeFinset,
      ((edgeWeight diamondGraph e + 2).choose 4 : ℝ) /
        ((edgeWeight diamondGraph e + 2).choose 2 : ℝ) = 1 / 6 := by
    rw [sum_edgeFinset_choose_add_two_div_choose_two diamondGraph (by omega : 2 ≤ 4)]
    have h1 : (∑ e ∈ diamondGraph.edgeFinset, ((edgeWeight diamondGraph e).choose 2 : ℝ)) = 1 := by
      exact_mod_cast hsum_nat
    rw [show 4 - 2 = 2 by rfl, h1, show (4 : ℕ).choose 2 = 6 by decide]
    norm_num
  have hY_iff : ∀ u v : Fin 4, (diamondGraph.deleteEdges Y).Adj u v ↔
      (u = 1 ∧ v = 2) ∨ (u = 2 ∧ v = 1) := by
    intro u v
    rw [deleteEdges_adj, Set.mem_ofPred_eq]
    fin_cases u <;> fin_cases v <;> decide
  have hdf : IsDiamondFree (diamondGraph.deleteEdges Y) := by
    rw [isDiamondFree_iff_forall_adj_isClique_inter]
    intro u v huv x hx y hy hxy
    exfalso
    have hux : (diamondGraph.deleteEdges Y).Adj u x :=
      ((diamondGraph.deleteEdges Y).mem_neighborSet u x).mp hx.1
    have hvx : (diamondGraph.deleteEdges Y).Adj v x :=
      ((diamondGraph.deleteEdges Y).mem_neighborSet v x).mp hx.2
    rw [hY_iff] at huv hux hvx
    rcases huv with ⟨rfl, rfl⟩ | ⟨rfl, rfl⟩ <;>
      rcases hux with ⟨hu1, rfl⟩ | ⟨hu2, rfl⟩ <;>
      rcases hvx with ⟨hv1, hv2⟩ | ⟨hv1, hv2⟩ <;>
      omega
  exact ⟨hclR, hsumR, hdf, thm1_eq_of_isDiamondFree (diamondGraph.deleteEdges Y) hdf
    (by omega : 2 ≤ 4)⟩

/-- Counterexample showing `wood2` also attains equality `0 = 0` when `d + 1 < t` without the
components being `K_{d+1}` or isolated vertices: `cycleGraph 4` has maximum degree `d = 2` and
achieves `0 = 0` at `t = 4`, yet is connected of order `4`. -/
theorem cycleGraph_four_wood2_counterexample :
    (∀ v : Fin 4, (cycleGraph 4).degree v ≤ 2) ∧
    (cycleGraph 4).maxDegree = 2 ∧
    (cliqueCount (cycleGraph 4) 4 : ℝ) =
      ((cycleGraph 4).edgeFinset.card : ℝ) / ((2 + 1).choose 2 : ℝ) *
        ((2 + 1).choose 4 : ℝ) ∧
    ¬ (∀ C : (cycleGraph 4).ConnectedComponent,
      Nat.card C.supp = 1 ∨
        (Nat.card C.supp = 2 + 1 ∧ (cycleGraph 4).induce C.supp = ⊤)) := by
  have hdeg : ∀ v : Fin 4, (cycleGraph 4).degree v ≤ 2 := fun v ↦ by
    rw [cycleGraph_degree_three_le (n := 1)]
  have hmax : (cycleGraph 4).maxDegree = 2 := by
    refine le_antisymm ((cycleGraph 4).maxDegree_le_of_forall_degree_le 2 hdeg) ?_
    simpa [cycleGraph_degree_three_le (n := 1)] using (cycleGraph 4).degree_le_maxDegree 0
  have heq : (cliqueCount (cycleGraph 4) 4 : ℝ) =
      ((cycleGraph 4).edgeFinset.card : ℝ) / ((2 + 1).choose 2 : ℝ) *
        ((2 + 1).choose 4 : ℝ) :=
    (wood2 (cycleGraph 4) (by omega : 1 ≤ 2) (by omega : 2 ≤ 4) hdeg).2.2.2.1 (Or.inr (by omega))
  refine ⟨hdeg, hmax, heq, fun hC ↦ ?_⟩
  let C : (cycleGraph 4).ConnectedComponent := (cycleGraph 4).connectedComponentMk 0
  have hconn : (cycleGraph 4).Preconnected := preconnected_cycleGraph
  have hsupp : C.supp = Set.univ := by
    ext v
    simp only [C, ConnectedComponent.mem_supp_iff, ConnectedComponent.eq, Set.mem_univ, iff_true]
    exact hconn v 0
  have hcard : Nat.card C.supp = 4 := by
    rw [hsupp, Nat.card_eq_fintype_card, Fintype.card_setUniv, Fintype.card_fin]
  rcases hC C with h1 | ⟨h3, _⟩ <;> omega

end ErrataCounterexamples

end Papers.arxiv_2508_20946
