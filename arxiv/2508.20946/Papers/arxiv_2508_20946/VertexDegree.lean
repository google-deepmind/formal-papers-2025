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

public import PaperLib.Combinatorics.ExtremalGraphTheory.GeneralizedTuran
public import PaperLib.Combinatorics.SimpleGraph.PanDiamondFree
public import Mathlib.Algebra.BigOperators.Group.Finset.Basic
public import Mathlib.Basic.Real.Basic
public import Mathlib.Combinatorics.SimpleGraph.Clique
public import Mathlib.Combinatorics.SimpleGraph.Connectivity.Connected
public import Mathlib.Combinatorics.SimpleGraph.CycleGraph
public import Mathlib.Combinatorics.SimpleGraph.Finite
public import Mathlib.Combinatorics.SimpleGraph.Hasse
public import Mathlib.Combinatorics.SimpleGraph.Star
public import Mathlib.Order.Interval.Finset.Nat
public import Mathlib.SetTheory.Cardinal.Finite
public import Papers.arxiv_2508_20946.Basic

import Mathlib.Algebra.BigOperators.Field
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Nat.Choose.Sum
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Vertex-Degree Localization and Wood's Vertex-Bounded Clique Theorem

Formalizes the vertex-degree localization theorem (Theorem 8), its total-clique corollary
(Corollary 3), the reduction and discharging lemmas (Lemma 1, Claim 1), and the deduction of
Wood's classical vertex-bounded clique theorem (Theorem 3, Corollary 1) via
`SimpleGraph.generalizedExtremalNumber` and star-freeness
(`SimpleGraph.starGraph (0 : Fin (d + 2))` and
`SimpleGraph.completeBipartiteGraph Unit (Fin (d + 1))`), together with sharp equality
characterizations and counterexamples documenting boundary-case and equality discrepancies.

## Main declarations

* Reduction and discharging: `Papers.arxiv_2508_20946.lem1_reduction`,
  `Papers.arxiv_2508_20946.lem1_ineq_iff`, `Papers.arxiv_2508_20946.thm2_claim1`,
  `Papers.arxiv_2508_20946.thm2_claim1_eq_iff`.
* Localized Wood vertex bound: `Papers.arxiv_2508_20946.thm2_rhs_eq`,
  `Papers.arxiv_2508_20946.thm2_ineq_nat`, `Papers.arxiv_2508_20946.thm2_ineq`,
  `Papers.arxiv_2508_20946.thm2_eq_one`, `Papers.arxiv_2508_20946.thm2_eq_two`,
  `Papers.arxiv_2508_20946.thm2_eq_iff`,
  `Papers.arxiv_2508_20946.thm2_eq_iff_component_cliques`,
  `Papers.arxiv_2508_20946.thm2`, `Papers.arxiv_2508_20946.woodcor1`.
* Star-freeness and Wood's theorem:
  `Papers.arxiv_2508_20946.free_starGraph_iff_forall_degree_le`,
  `Papers.arxiv_2508_20946.free_completeBipartiteGraph_iff_forall_degree_le`,
  `Papers.arxiv_2508_20946.isComponentCliques_and_isRegularOfDegree_iff`,
  `Papers.arxiv_2508_20946.wood1_ineq`, `Papers.arxiv_2508_20946.wood1`,
  `Papers.arxiv_2508_20946.wood1_maxDegree`, `Papers.arxiv_2508_20946.wood1_of_maxDegree`,
  `Papers.arxiv_2508_20946.woodCor2`, `Papers.arxiv_2508_20946.woodCor2_maxDegree`.
* Boundary-case and equality counterexamples:
  `Papers.arxiv_2508_20946.panGraph_three_lem1_and_thm2_counterexample`,
  `Papers.arxiv_2508_20946.pathGraph_three_thm2_t_eq_two`,
  `Papers.arxiv_2508_20946.cycleGraph_four_wood1_counterexample`,
  `Papers.arxiv_2508_20946.pathGraph_three_wood1_large_t_counterexample`.

## Source correspondence

Corresponds to Section 1 (Theorem 3, Corollary 1), Section 2 (Theorem 8, Corollary 3),
Section 2.1 (recovering Theorem 3 from Theorem 8), and Section 3.2 (Lemma 1, Claim 1, and proof
of Theorem 8) of Rajat Adak and L. Sunil Chandran, *Localization: A Framework to Generalize
Extremal Graph Problems*, `arXiv:2508.20946v4`.

## Formalization notes

1. In Section 3.2 (Lemma 1), the statement writes $G \setminus X$ instead of $G[X]$
   (intended in the proof), and equality in the localized bound does not transfer between $G$ and
   $G[X]$ with induced degrees $d_{G[X]}$ (`panGraph 3` at $t = 3$; moreover `pathGraph 3` at
   $t = 3$ shows $d_{G[X]}$ can drop below $t - 1$).
2. In Section 2 (Theorem 8), the equality characterization omits the $t = 2$ regime (where
   equality always holds, e.g. on `pathGraph 3`) and conflates $G[X]$ having clique components with
   every vertex of degree at least $t - 1$ having a clique neighborhood in $G$ (`panGraph 3` at
   $t = 3$).
3. In Section 1 (Theorem 3), the equality characterization omits the $t = 2$ regime (where
   equality characterizes $d$-regularity, e.g. `cycleGraph 4`) and the $t > d + 1$ regime (where
   both sides vanish, e.g. `pathGraph 3` at $d = 2, t = 4$).
   (Notation note: in Corollary 1 and Corollary 3, the outer "Let $t \geq 1$" binder is shadowed
   by the summation index $t$ and omitted in `woodCor2` / `woodcor1`.)
-/

@[expose] public section

namespace Papers.arxiv_2508_20946

open Finset SimpleGraph

/-! ### Reduction and Discharging Lemmas -/

section ReductionAndClaim

variable {V : Type*}

private lemma choose_add_one_mul_eq_mul_choose {d t : ℕ} (ht : 1 ≤ t) :
    t * (d + 1).choose t = (d + 1) * d.choose (t - 1) := by
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 1 := ⟨t - 1, by omega⟩
  rw [Nat.add_one_sub_one, mul_comm (k + 1), ← Nat.add_one_mul_choose_eq]

private lemma choose_mul_pred_eq_choose_mul {d t : ℕ} (hd : 1 ≤ d) (ht : 2 ≤ t) :
    d * (d - 1).choose (t - 2) = (t - 1) * d.choose (t - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, d = m + 1 := ⟨d - 1, by omega⟩
  obtain ⟨k, rfl⟩ : ∃ k, t = k + 2 := ⟨t - 2, by omega⟩
  simp only [Nat.add_one_sub_one, show k + 2 - 2 = k by omega, show k + 2 - 1 = k + 1 by omega]
  rw [Nat.add_one_mul_choose_eq, mul_comm]

private lemma choose_lt_choose_of_lt {a b r : ℕ} (hr : 1 ≤ r) (hra : r ≤ a) (hab : a < b) :
    a.choose r < b.choose r := by
  calc
    a.choose r < a.choose (r - 1) + a.choose r :=
      Nat.lt_add_of_pos_left (Nat.choose_pos (by omega))
    _ = (a + 1).choose r := (Nat.choose_succ_left a r (by omega)).symm
    _ ≤ b.choose r := Nat.choose_le_choose r (by omega)

private lemma choose_div_add_one_eq {d t : ℕ} (ht : 1 ≤ t) :
    ((d + 1).choose t : ℝ) / ((d : ℝ) + 1) = (1 / (t : ℝ)) * (d.choose (t - 1) : ℝ) := by
  have ht0 : (t : ℝ) ≠ 0 := by positivity
  have hd0 : (d : ℝ) + 1 ≠ 0 := by positivity
  have hnat : (t : ℝ) * ((d + 1).choose t : ℝ) = ((d : ℝ) + 1) * (d.choose (t - 1) : ℝ) := by
    exact_mod_cast choose_add_one_mul_eq_mul_choose (d := d) ht
  field_simp [ht0, hd0]
  linarith

private lemma choose_pred_div_eq {d t : ℕ} (hd : 1 ≤ d) (ht : 2 ≤ t) :
    ((1 : ℝ) / ((t : ℝ) * (d : ℝ)) - 1 / (d : ℝ)) * (d.choose (t - 1) : ℝ) =
      -(((d - 1).choose (t - 2) : ℝ) / (t : ℝ)) := by
  have hd0 : (d : ℝ) ≠ 0 := by positivity
  have ht0 : (t : ℝ) ≠ 0 := by positivity
  have ht1 : (t : ℝ) - 1 ≠ 0 := by
    have : (2 : ℝ) ≤ t := by exact_mod_cast ht
    linarith
  have hnat : (d : ℝ) * ((d - 1).choose (t - 2) : ℝ) =
      ((t : ℝ) - 1) * (d.choose (t - 1) : ℝ) := by
    have h := congrArg (Nat.cast : ℕ → ℝ) (choose_mul_pred_eq_choose_mul hd ht)
    push_cast [show (1 : ℕ) ≤ t by omega] at h
    exact h
  field_simp [hd0, ht0]
  linarith

/-- For `1 ≤ t`, deleting vertices of degree below `t - 1` preserves both the number of
`t`-cliques and the ambient vertex-degree binomial sum (keeping original degrees in `G`). -/
theorem lem1_reduction [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 1 ≤ t) :
    cliqueCount G t = cliqueCount (G.induce {v | t - 1 ≤ G.degree v}) t ∧
      ∑ v : V, (G.degree v).choose (t - 1) =
        ∑ v : {v : V | t - 1 ≤ G.degree v}, (G.degree v.1).choose (t - 1) := by
  classical
  let X : Set V := {v | t - 1 ≤ G.degree v}
  have hcl : cliqueCount G t = cliqueCount (G.induce X) t := by
    rw [cliqueCount_def, cliqueCount_def]
    symm
    refine Finset.card_bij (fun s _ ↦ s.map (Function.Embedding.subtype _)) ?_ ?_ ?_
    · intro s hs
      rw [mem_cliqueFinset_iff, isNClique_induce_iff] at hs
      exact mem_cliqueFinset_iff.mpr hs
    · intro _ _ _ _ h
      exact Finset.map_injective _ h
    · intro s hs
      rw [mem_cliqueFinset_iff] at hs
      have hsub : ∀ v ∈ s, v ∈ X := fun v hv ↦ by
        have herase : s.erase v ⊆ G.neighborFinset v := fun w hw ↦ by
          rw [Finset.mem_erase] at hw
          exact (G.mem_neighborFinset v w).mpr (hs.1 hv hw.2 hw.1.symm)
        have hpos : 1 ≤ s.card := hs.2 ▸ ht
        have hcard : t - 1 ≤ (G.neighborFinset v).card := by
          have := Finset.card_le_card herase
          rw [Finset.card_erase_of_mem hv, hs.2] at this
          omega
        simpa only [X, Set.mem_ofPred_eq, card_neighborFinset_eq_degree] using hcard
      let s' : Finset X := s.subtype (· ∈ X)
      have hmap : s'.map (Function.Embedding.subtype _) = s := by
        ext x
        simp only [Finset.mem_map, Finset.mem_subtype, Function.Embedding.coe_subtype,
          Subtype.exists, exists_and_right, exists_eq_right, s']
        exact ⟨fun ⟨_, hx⟩ ↦ hx, fun hx ↦ ⟨hsub x hx, hx⟩⟩
      refine ⟨s', ?_, hmap⟩
      rw [mem_cliqueFinset_iff, isNClique_induce_iff, hmap]
      exact hs
  have hsum : ∑ v : V, (G.degree v).choose (t - 1) =
      ∑ v : X, (G.degree v.1).choose (t - 1) := by
    have hfilt : ∑ v : V, (G.degree v).choose (t - 1) =
        ∑ v ∈ Finset.univ.filter (· ∈ X), (G.degree v).choose (t - 1) := by
      rw [← Finset.sum_filter_add_sum_filter_not (s := Finset.univ) (p := (· ∈ X))
        (f := fun v ↦ (G.degree v).choose (t - 1))]
      have hzero : ∑ v ∈ Finset.univ.filter (fun v ↦ v ∉ X), (G.degree v).choose (t - 1) = 0 := by
        refine Finset.sum_eq_zero fun v hv ↦ ?_
        have hv' : ¬ (t - 1 ≤ G.degree v) := by
          simpa [X, Set.mem_ofPred_eq] using (Finset.mem_filter.mp hv).2
        exact Nat.choose_eq_zero_of_lt (lt_of_not_ge hv')
      linarith
    rw [hfilt]
    refine Finset.sum_bij (fun v hv ↦ ⟨v, (Finset.mem_filter.mp hv).2⟩)
      (fun _ _ ↦ Finset.mem_univ _) (fun _ _ _ _ h ↦ congrArg Subtype.val h)
      (fun v _ ↦ ⟨v.1, Finset.mem_filter.mpr ⟨Finset.mem_univ _, v.2⟩, rfl⟩)
      (fun _ _ ↦ rfl)
  exact ⟨hcl, hsum⟩

/-- Equivalence between the localized vertex-degree bound on `G` and on `G[X]` (with ambient
degrees `G.degree`). -/
theorem lem1_ineq_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 1 ≤ t) :
    (t * cliqueCount G t ≤ ∑ v : V, (G.degree v).choose (t - 1)) ↔
      (t * cliqueCount (G.induce {v | t - 1 ≤ G.degree v}) t ≤
        ∑ v : {v : V | t - 1 ≤ G.degree v}, (G.degree v.1).choose (t - 1)) := by
  obtain ⟨hcl, hsum⟩ := lem1_reduction G ht
  rw [hcl, hsum]

/-- Discharging inequality for a minimum-degree vertex `x` (`0 < d(x) ≤ d(v)` for `v ∈ N(x)`). -/
theorem thm2_claim1 [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 2 ≤ t) {x : V} (hx : 0 < G.degree x)
    (hdeg : ∀ v ∈ G.neighborSet x, G.degree x ≤ G.degree v) :
    (∑ v ∈ G.neighborFinset x,
        ((1 : ℝ) / ((t : ℝ) * (G.degree v : ℝ)) - 1 / (G.degree v : ℝ)) *
          ((G.degree v).choose (t - 1) : ℝ)) +
      ((G.degree x).choose (t - 1) : ℝ) ≤
      (1 / (t : ℝ)) * ((G.degree x).choose (t - 1) : ℝ) := by
  have hsum : ∑ v ∈ G.neighborFinset x,
      ((1 : ℝ) / ((t : ℝ) * (G.degree v : ℝ)) - 1 / (G.degree v : ℝ)) *
        ((G.degree v).choose (t - 1) : ℝ) =
      ∑ v ∈ G.neighborFinset x, -(((G.degree v - 1).choose (t - 2) : ℝ) / (t : ℝ)) := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvmem : v ∈ G.neighborSet x := (G.coe_neighborFinset x) ▸ hv
    have hvpos : 1 ≤ G.degree v := hx.trans_le (hdeg v hvmem)
    exact choose_pred_div_eq hvpos ht
  have hx_term : ((1 : ℝ) / (t : ℝ) - 1) * ((G.degree x).choose (t - 1) : ℝ) =
      ∑ _v ∈ G.neighborFinset x, -(((G.degree x - 1).choose (t - 2) : ℝ) / (t : ℝ)) := by
    rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
    have ht0 : (t : ℝ) ≠ 0 := by positivity
    have hnat : (G.degree x : ℝ) * ((G.degree x - 1).choose (t - 2) : ℝ) =
        ((t : ℝ) - 1) * ((G.degree x).choose (t - 1) : ℝ) := by
      have h := congrArg (Nat.cast : ℕ → ℝ) (choose_mul_pred_eq_choose_mul hx ht)
      push_cast [show (1 : ℕ) ≤ t by omega] at h
      exact h
    field_simp [ht0]
    linarith
  have hle : ∑ v ∈ G.neighborFinset x, -(((G.degree v - 1).choose (t - 2) : ℝ) / (t : ℝ)) ≤
      ∑ _v ∈ G.neighborFinset x, -(((G.degree x - 1).choose (t - 2) : ℝ) / (t : ℝ)) := by
    refine Finset.sum_le_sum fun v hv ↦ ?_
    have hvmem : v ∈ G.neighborSet x := (G.coe_neighborFinset x) ▸ hv
    have hdv : G.degree x - 1 ≤ G.degree v - 1 := Nat.sub_le_sub_right (hdeg v hvmem) 1
    have hch : ((G.degree x - 1).choose (t - 2) : ℝ) ≤ ((G.degree v - 1).choose (t - 2) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose (t - 2) hdv
    have htpos : (0 : ℝ) < t := by positivity
    linarith [div_le_div_of_nonneg_right hch htpos.le]
  rw [hsum]
  linarith [hle, hx_term]

/-- Equality in the discharging inequality for `3 ≤ t` and `0 < choose d(x) (t - 1)` forces all
neighbors of `x` to have degree equal to `d(x)`. -/
theorem thm2_claim1_eq_iff [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 3 ≤ t) {x : V} (hpos : 0 < (G.degree x).choose (t - 1))
    (hdeg : ∀ v ∈ G.neighborSet x, G.degree x ≤ G.degree v) :
    ((∑ v ∈ G.neighborFinset x,
        ((1 : ℝ) / ((t : ℝ) * (G.degree v : ℝ)) - 1 / (G.degree v : ℝ)) *
          ((G.degree v).choose (t - 1) : ℝ)) +
      ((G.degree x).choose (t - 1) : ℝ) =
      (1 / (t : ℝ)) * ((G.degree x).choose (t - 1) : ℝ)) ↔
      ∀ v ∈ G.neighborSet x, G.degree v = G.degree x := by
  have hx_le : t - 1 ≤ G.degree x := by
    by_contra hlt
    have hz : (G.degree x).choose (t - 1) = 0 := Nat.choose_eq_zero_of_lt (lt_of_not_ge hlt)
    rw [hz] at hpos
    omega
  have hxpos : 0 < G.degree x := by omega
  have hsum : ∑ v ∈ G.neighborFinset x,
      ((1 : ℝ) / ((t : ℝ) * (G.degree v : ℝ)) - 1 / (G.degree v : ℝ)) *
        ((G.degree v).choose (t - 1) : ℝ) =
      ∑ v ∈ G.neighborFinset x, -(((G.degree v - 1).choose (t - 2) : ℝ) / (t : ℝ)) := by
    refine Finset.sum_congr rfl fun v hv ↦ ?_
    have hvmem : v ∈ G.neighborSet x := (G.coe_neighborFinset x) ▸ hv
    exact choose_pred_div_eq (hxpos.trans_le (hdeg v hvmem)) (by omega)
  have hx_term : ((1 : ℝ) / (t : ℝ) - 1) * ((G.degree x).choose (t - 1) : ℝ) =
      ∑ _v ∈ G.neighborFinset x, -(((G.degree x - 1).choose (t - 2) : ℝ) / (t : ℝ)) := by
    rw [Finset.sum_const, G.card_neighborFinset_eq_degree, nsmul_eq_mul]
    have ht0 : (t : ℝ) ≠ 0 := by positivity
    have hnat : (G.degree x : ℝ) * ((G.degree x - 1).choose (t - 2) : ℝ) =
        ((t : ℝ) - 1) * ((G.degree x).choose (t - 1) : ℝ) := by
      have h :=
        congrArg (Nat.cast : ℕ → ℝ) (choose_mul_pred_eq_choose_mul hxpos (t := t) (by omega))
      push_cast [show (1 : ℕ) ≤ t by omega] at h
      exact h
    field_simp [ht0]
    linarith
  have hle : ∀ v ∈ G.neighborFinset x,
      ((G.degree x - 1).choose (t - 2) : ℝ) / (t : ℝ) ≤
        ((G.degree v - 1).choose (t - 2) : ℝ) / (t : ℝ) := fun v hv ↦ by
    have hvmem : v ∈ G.neighborSet x := (G.coe_neighborFinset x) ▸ hv
    have hch : ((G.degree x - 1).choose (t - 2) : ℝ) ≤ ((G.degree v - 1).choose (t - 2) : ℝ) := by
      exact_mod_cast Nat.choose_le_choose (t - 2) (Nat.sub_le_sub_right (hdeg v hvmem) 1)
    exact div_le_div_of_nonneg_right hch (by positivity)
  constructor
  · intro heq v hvmem
    have hsum_eq : ∑ u ∈ G.neighborFinset x, ((G.degree x - 1).choose (t - 2) : ℝ) / (t : ℝ) =
        ∑ u ∈ G.neighborFinset x, ((G.degree u - 1).choose (t - 2) : ℝ) / (t : ℝ) := by
      simp only [Finset.sum_neg_distrib] at hsum hx_term
      linarith
    have hv_fin : v ∈ G.neighborFinset x := (G.mem_neighborFinset x v).mpr hvmem
    have hterm := ((Finset.sum_eq_sum_iff_of_le hle).mp hsum_eq v hv_fin).symm
    have ht0 : (t : ℝ) ≠ 0 := by positivity
    have hch_eq : (G.degree v - 1).choose (t - 2) = (G.degree x - 1).choose (t - 2) := by
      have : ((G.degree v - 1).choose (t - 2) : ℝ) = ((G.degree x - 1).choose (t - 2) : ℝ) := by
        exact (div_left_inj₀ ht0).mp hterm
      exact_mod_cast this
    have hvle : G.degree x ≤ G.degree v := hdeg v hvmem
    by_contra hne
    have hlt : G.degree x - 1 < G.degree v - 1 := by omega
    have hstrict :=
      choose_lt_choose_of_lt (by omega : 1 ≤ t - 2) (by omega : t - 2 ≤ G.degree x - 1) hlt
    omega
  · intro hall
    have hcongr : ∑ v ∈ G.neighborFinset x,
        ((1 : ℝ) / ((t : ℝ) * (G.degree v : ℝ)) - 1 / (G.degree v : ℝ)) *
          ((G.degree v).choose (t - 1) : ℝ) =
        ∑ _v ∈ G.neighborFinset x, -(((G.degree x - 1).choose (t - 2) : ℝ) / (t : ℝ)) := by
      rw [hsum]
      refine Finset.sum_congr rfl fun v hv ↦ ?_
      have hvmem : v ∈ G.neighborSet x := (G.coe_neighborFinset x) ▸ hv
      rw [hall v hvmem]
    rw [hcongr, ← hx_term]
    ring

end ReductionAndClaim

/-! ### Localized Wood Vertex Bound and Equality Characterization -/

section LocalizedVertexBound

variable {V : Type*}

/-- Real binomial identity rewriting `∑ v, choose (d(v) + 1) t / (d(v) + 1)` as
`(1 / t) * ∑ v, choose d(v) (t - 1)` for `1 ≤ t`. -/
theorem thm2_rhs_eq [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj] {t : ℕ} (ht : 1 ≤ t) :
    ∑ v : V, ((G.degree v + 1).choose t : ℝ) / ((G.degree v : ℝ) + 1) =
      (1 / (t : ℝ)) * ∑ v : V, ((G.degree v).choose (t - 1) : ℝ) := by
  rw [Finset.mul_sum]
  exact Finset.sum_congr rfl fun v _ ↦ choose_div_add_one_eq ht

/-- Natural-number cleared-denominator form of the vertex-localized clique bound for `1 ≤ t`. -/
theorem thm2_ineq_nat [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 1 ≤ t) :
    t * cliqueCount G t ≤ ∑ v : V, (G.degree v).choose (t - 1) := by
  rw [← sum_univ_vertexCliqueCount G t]
  exact Finset.sum_le_sum fun v _ ↦ vertexCliqueCount_le_choose G v ht

/-- Combined natural and real forms of the vertex-localized clique bound for `1 ≤ t`. -/
theorem thm2_ineq [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 1 ≤ t) :
    (t * cliqueCount G t ≤ ∑ v : V, (G.degree v).choose (t - 1)) ∧
      ((cliqueCount G t : ℝ) ≤
        ∑ v : V, ((G.degree v + 1).choose t : ℝ) / ((G.degree v : ℝ) + 1)) ∧
      (∑ v : V, ((G.degree v + 1).choose t : ℝ) / ((G.degree v : ℝ) + 1) =
        (1 / (t : ℝ)) * ∑ v : V, ((G.degree v).choose (t - 1) : ℝ)) := by
  have hnat := thm2_ineq_nat G ht
  have hid := thm2_rhs_eq G ht
  have htpos : (0 : ℝ) < t := by positivity
  have hcast : (t : ℝ) * (cliqueCount G t : ℝ) ≤ ∑ v : V, ((G.degree v).choose (t - 1) : ℝ) := by
    exact_mod_cast hnat
  have hreal : (cliqueCount G t : ℝ) ≤
      ∑ v : V, ((G.degree v + 1).choose t : ℝ) / ((G.degree v : ℝ) + 1) := by
    rw [hid]
    have hdiv := div_le_div_of_nonneg_right hcast htpos.le
    simpa [div_eq_mul_inv, mul_comm, mul_left_comm, mul_assoc, htpos.ne'] using hdiv
  exact ⟨hnat, hreal, hid⟩

private lemma cliqueCount_one_eq_card [Fintype V] [DecidableEq V] (G : SimpleGraph V)
    [DecidableRel G.Adj] :
    cliqueCount G 1 = Fintype.card V := by
  rw [cliqueCount_def]
  have h : G.cliqueFinset 1 = Finset.univ.map ⟨fun v ↦ {v}, Finset.singleton_injective⟩ := by
    ext s
    simp [mem_cliqueFinset_iff, isNClique_one, eq_comm]
  rw [h, Finset.card_map, Finset.card_univ]

/-- For `t = 1`, equality always holds in the vertex-localized bound. -/
theorem thm2_eq_one [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    cliqueCount G 1 = Fintype.card V ∧
      (cliqueCount G 1 : ℝ) =
        ∑ v : V, ((G.degree v + 1).choose 1 : ℝ) / ((G.degree v : ℝ) + 1) := by
  have hc := cliqueCount_one_eq_card G
  refine ⟨hc, ?_⟩
  rw [thm2_rhs_eq G le_rfl, hc]
  simp [Finset.sum_const, Finset.card_univ]

/-- For `t = 2`, equality always holds in the vertex-localized bound
(`2 * N(G, K_2) = ∑ v, d(v)`). -/
theorem thm2_eq_two [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    2 * cliqueCount G 2 = ∑ v : V, G.degree v ∧
      (cliqueCount G 2 : ℝ) =
        ∑ v : V, ((G.degree v + 1).choose 2 : ℝ) / ((G.degree v : ℝ) + 1) := by
  have hnat : 2 * cliqueCount G 2 = ∑ v : V, G.degree v := by
    rw [← sum_univ_vertexCliqueCount G 2]
    refine Finset.sum_congr rfl fun v _ ↦ ?_
    rw [vertexCliqueCount_eq_cliqueCount_neighborSet G v (by omega)]
    simpa [G.card_neighborSet_eq_degree v] using
      cliqueCount_one_eq_card (G.induce (G.neighborSet v))
  refine ⟨hnat, ?_⟩
  rw [thm2_rhs_eq G (by omega)]
  have hcast : (2 : ℝ) * (cliqueCount G 2 : ℝ) = ∑ v : V, (G.degree v : ℝ) := by
    exact_mod_cast hnat
  simp only [show 2 - 1 = 1 by rfl, Nat.choose_one_right, Nat.cast_ofNat]
  linarith

private lemma cliqueCount_induce_neighborSet_eq_choose_iff [Fintype V] [DecidableEq V]
    (G : SimpleGraph V) [DecidableRel G.Adj] (v : V) {t : ℕ} (ht : 3 ≤ t) :
    cliqueCount (G.induce (G.neighborSet v)) (t - 1) = (G.degree v).choose (t - 1) ↔
      (t - 1 ≤ G.degree v → G.IsClique (G.neighborSet v)) := by
  classical
  by_cases hdeg : t - 1 ≤ G.degree v
  · rw [cliqueCount_def]
    have hcard_S : Fintype.card (G.neighborSet v) = G.degree v := G.card_neighborSet_eq_degree v
    have hsub : (G.induce (G.neighborSet v)).cliqueFinset (t - 1) ⊆
        Finset.univ.powersetCard (t - 1) := fun s hs ↦
      Finset.mem_powersetCard.mpr ⟨Finset.subset_univ s, (mem_cliqueFinset_iff.mp hs).card_eq⟩
    have hcard_rhs : (G.degree v).choose (t - 1) =
        (Finset.univ.powersetCard (t - 1) : Finset (Finset (G.neighborSet v))).card := by
      rw [Finset.card_powersetCard, Finset.card_univ, hcard_S]
    rw [hcard_rhs]
    have heq_iff :
        ((G.induce (G.neighborSet v)).cliqueFinset (t - 1)).card =
            (Finset.univ.powersetCard (t - 1) : Finset (Finset (G.neighborSet v))).card ↔
          (G.induce (G.neighborSet v)).cliqueFinset (t - 1) =
            Finset.univ.powersetCard (t - 1) :=
      ⟨fun hc ↦ Finset.eq_of_subset_of_card_le hsub (by omega), fun h ↦ by rw [h]⟩
    rw [heq_iff]
    constructor
    · intro heq _ x hx y hy hxy
      let pair : Finset (G.neighborSet v) := {⟨x, hx⟩, ⟨y, hy⟩}
      have hpair_card : pair.card = 2 := Finset.card_pair (fun h ↦ hxy (congrArg Subtype.val h))
      have hrest_le : t - 1 - 2 ≤ (Finset.univ \ pair).card := by
        rw [Finset.card_sdiff_of_subset (Finset.subset_univ _), Finset.card_univ, hcard_S,
          hpair_card]
        omega
      obtain ⟨rest, hrest_sub, hrest_card⟩ := Finset.exists_subset_card_eq hrest_le
      have hdisj : Disjoint pair rest :=
        Finset.disjoint_left.mpr fun z hz hz' ↦ (Finset.mem_sdiff.mp (hrest_sub hz')).2 hz
      let u := pair ∪ rest
      have hu_card : u.card = t - 1 := by
        rw [Finset.card_union_of_disjoint hdisj, hpair_card, hrest_card]
        omega
      have hu_mem : u ∈ (Finset.univ.powersetCard (t - 1) : Finset (Finset (G.neighborSet v))) :=
        Finset.mem_powersetCard.mpr ⟨Finset.subset_univ u, hu_card⟩
      rw [← heq, mem_cliqueFinset_iff] at hu_mem
      exact hu_mem.1 (Finset.mem_union_left _ (Finset.mem_insert_self _ _))
        (Finset.mem_union_left _ (Finset.mem_insert_of_mem (Finset.mem_singleton_self _)))
        (fun h ↦ hxy (congrArg Subtype.val h))
    · intro hcl
      have hcl' := hcl hdeg
      ext s
      simp only [mem_cliqueFinset_iff, Finset.mem_powersetCard, Finset.subset_univ, true_and,
        isNClique_iff]
      exact ⟨fun h ↦ h.2, fun hcard ↦ ⟨fun a _ b _ hab ↦
        hcl' a.2 b.2 (fun h ↦ hab (Subtype.ext h)), hcard⟩⟩
  · have hlt : Fintype.card (G.neighborSet v) < t - 1 := by
      rw [G.card_neighborSet_eq_degree]
      exact lt_of_not_ge hdeg
    rw [cliqueCount_eq_zero_of_card_lt _ hlt, Nat.choose_eq_zero_of_lt (lt_of_not_ge hdeg)]
    simp [hdeg]

/-- For `3 ≤ t`, equality holds in the vertex-localized bound iff every vertex of degree at least
`t - 1` has a neighborhood inducing a clique. -/
theorem thm2_eq_iff [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 3 ≤ t) :
    ((cliqueCount G t : ℝ) =
        ∑ v : V, ((G.degree v + 1).choose t : ℝ) / ((G.degree v : ℝ) + 1)) ↔
      ∀ v : V, t - 1 ≤ G.degree v → G.IsClique (G.neighborSet v) := by
  rw [thm2_rhs_eq G (by omega)]
  have htpos : (0 : ℝ) < t := by positivity
  have hreal_iff : ((cliqueCount G t : ℝ) =
      (1 / (t : ℝ)) * ∑ v : V, ((G.degree v).choose (t - 1) : ℝ)) ↔
      t * cliqueCount G t = ∑ v : V, (G.degree v).choose (t - 1) := by
    have hmul : ((cliqueCount G t : ℝ) =
        (1 / (t : ℝ)) * ∑ v : V, ((G.degree v).choose (t - 1) : ℝ)) ↔
        (t : ℝ) * (cliqueCount G t : ℝ) = ∑ v : V, ((G.degree v).choose (t - 1) : ℝ) := by
      constructor <;> intro h
      · rw [h]; field_simp [htpos.ne']
      · rw [← h]; field_simp [htpos.ne']
    rw [hmul]
    exact_mod_cast Iff.rfl
  rw [hreal_iff, ← sum_univ_vertexCliqueCount G t,
    Finset.sum_eq_sum_iff_of_le (fun v _ ↦ vertexCliqueCount_le_choose G v (by omega))]
  refine ⟨fun h v hv ↦ ?_, fun h v _ ↦ ?_⟩
  · have hveq := h v (Finset.mem_univ v)
    rw [vertexCliqueCount_eq_cliqueCount_neighborSet G v (by omega),
      cliqueCount_induce_neighborSet_eq_choose_iff G v ht] at hveq
    exact hveq hv
  · rw [vertexCliqueCount_eq_cliqueCount_neighborSet G v (by omega),
      cliqueCount_induce_neighborSet_eq_choose_iff G v ht]
    exact h v

/-- Equivalence between `∀ v, t - 1 ≤ G.degree v → G.IsClique (G.neighborSet v)` and the
component-clique formulation on `G[X]` together with adjacency-closure of `X`. -/
theorem thm2_eq_iff_component_cliques [Fintype V] (G : SimpleGraph V) [DecidableRel G.Adj]
    (t : ℕ) :
    (∀ v : V, t - 1 ≤ G.degree v → G.IsClique (G.neighborSet v)) ↔
      IsComponentCliques (G.induce {v | t - 1 ≤ G.degree v}) ∧
        ∀ u v : V, t - 1 ≤ G.degree u → G.Adj u v → t - 1 ≤ G.degree v := by
  classical
  let X : Set V := {v | t - 1 ≤ G.degree v}
  rw [isComponentCliques_iff_forall_neighborSet_isClique (G.induce X)]
  constructor
  · intro h
    refine ⟨fun v a ha b hb hab ↦ ?_, fun u v hu huv ↦ ?_⟩
    · have ha' : a.1 ∈ G.neighborSet v.1 := (G.mem_neighborSet v.1 a.1).mpr ha
      have hb' : b.1 ∈ G.neighborSet v.1 := (G.mem_neighborSet v.1 b.1).mpr hb
      exact h v.1 v.2 ha' hb' (fun heq ↦ hab (Subtype.ext heq))
    · have hcl : G.IsClique (G.neighborSet u) := h u hu
      have hsub : insert u ((G.neighborFinset u).erase v) ⊆ G.neighborFinset v := by
        intro w hw
        rw [Finset.mem_insert, Finset.mem_erase] at hw
        rcases hw with rfl | ⟨hwv, hwu⟩
        · exact (G.mem_neighborFinset v w).mpr huv.symm
        · exact (G.mem_neighborFinset v w).mpr
            (hcl ((G.mem_neighborSet u v).mpr huv) ((G.coe_neighborFinset u) ▸ hwu) hwv.symm)
      have hunot : u ∉ (G.neighborFinset u).erase v := fun hmem ↦
        G.loopless.irrefl u ((G.mem_neighborFinset u u).mp (Finset.mem_erase.mp hmem).2)
      have hvmem : v ∈ G.neighborFinset u := (G.mem_neighborFinset u v).mpr huv
      have hcard_le := Finset.card_le_card hsub
      rw [Finset.card_insert_of_notMem hunot, Finset.card_erase_of_mem hvmem,
        card_neighborFinset_eq_degree, card_neighborFinset_eq_degree] at hcard_le
      have hdu : 1 ≤ G.degree u := huv.degree_pos_left
      omega
  · rintro ⟨hcomp, hclosed⟩ v hv x hx y hy hxy
    have hvx : G.Adj v x := (G.mem_neighborSet v x).mp hx
    have hvy : G.Adj v y := (G.mem_neighborSet v y).mp hy
    have hxX : x ∈ X := hclosed v x hv hvx
    have hyX : y ∈ X := hclosed v y hv hvy
    exact hcomp ⟨v, hv⟩ (x := ⟨x, hxX⟩) hvx (y := ⟨y, hyX⟩) hvy
      (fun heq ↦ hxy (congrArg Subtype.val heq))

private lemma sum_Icc_one_choose_div_eq (m : ℕ) :
    ∑ t ∈ Finset.Icc 1 m, (m.choose t : ℝ) / (m : ℝ) = ((2 : ℝ) ^ m - 1) / (m : ℝ) := by
  rw [← Finset.sum_div]
  congr 1
  have hsplit : Finset.range (m + 1) = insert 0 (Finset.Icc 1 m) := by
    ext t
    simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Icc]
    omega
  have hsum_nat := Nat.sum_range_choose m
  rw [hsplit, Finset.sum_insert (by simp), Nat.choose_zero_right] at hsum_nat
  have hsum_real : ((1 + ∑ t ∈ Finset.Icc 1 m, m.choose t : ℕ) : ℝ) = ((2 ^ m : ℕ) : ℝ) :=
    congrArg Nat.cast hsum_nat
  push_cast at hsum_real
  linarith

/-- **Localized Wood vertex bound**: for `1 ≤ t`,
`N(G, K_t) ≤ ∑ v, choose (d(v) + 1) t / (d(v) + 1) = (1 / t) ∑ v, choose d(v) (t - 1)`, with
exact equality characterization across `t = 1`, `t = 2`, and `3 ≤ t`. -/
theorem thm2 [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t : ℕ} (ht : 1 ≤ t) :
    ((cliqueCount G t : ℝ) ≤
        ∑ v : V, ((G.degree v + 1).choose t : ℝ) / ((G.degree v : ℝ) + 1)) ∧
      (∑ v : V, ((G.degree v + 1).choose t : ℝ) / ((G.degree v : ℝ) + 1) =
        (1 / (t : ℝ)) * ∑ v : V, ((G.degree v).choose (t - 1) : ℝ)) ∧
      (t = 1 → (cliqueCount G 1 : ℝ) =
        ∑ v : V, ((G.degree v + 1).choose 1 : ℝ) / ((G.degree v : ℝ) + 1)) ∧
      (t = 2 → 2 * cliqueCount G 2 = ∑ v : V, G.degree v ∧
        (cliqueCount G 2 : ℝ) =
          ∑ v : V, ((G.degree v + 1).choose 2 : ℝ) / ((G.degree v : ℝ) + 1)) ∧
      (3 ≤ t →
        ((cliqueCount G t : ℝ) =
            ∑ v : V, ((G.degree v + 1).choose t : ℝ) / ((G.degree v : ℝ) + 1) ↔
          ∀ v : V, t - 1 ≤ G.degree v → G.IsClique (G.neighborSet v))) :=
  ⟨(thm2_ineq G ht).2.1, (thm2_ineq G ht).2.2, fun _ ↦ (thm2_eq_one G).2,
    fun _ ↦ thm2_eq_two G, fun ht3 ↦ thm2_eq_iff G ht3⟩

/-- **Localized total-cliques bound**: summing the vertex-degree bound over `t ≥ 1` yields
`N(G, K_{≥ 1}) ≤ ∑ v, ∑ t ∈ [1, d(v) + 1], choose (d(v) + 1) t / (d(v) + 1)` and equals
`∑ v, (2 ^ (d(v) + 1) - 1) / (d(v) + 1)`. -/
theorem woodcor1 [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj] :
    (totalCliqueCountGe G 1 : ℝ) ≤
        ∑ v : V, ∑ t ∈ Finset.Icc 1 (G.degree v + 1),
          ((G.degree v + 1).choose t : ℝ) / ((G.degree v : ℝ) + 1) ∧
      (∑ v : V, ∑ t ∈ Finset.Icc 1 (G.degree v + 1),
          ((G.degree v + 1).choose t : ℝ) / ((G.degree v : ℝ) + 1) =
        ∑ v : V, ((2 : ℝ) ^ (G.degree v + 1) - 1) / ((G.degree v : ℝ) + 1)) := by
  have hle_sum : (totalCliqueCountGe G 1 : ℝ) ≤
      ∑ v : V, ∑ t ∈ Finset.Icc 1 (G.degree v + 1),
        ((G.degree v + 1).choose t : ℝ) / ((G.degree v : ℝ) + 1) := by
    rw [totalCliqueCountGe_def]
    push_cast
    calc
      ∑ t ∈ Finset.Icc 1 (Fintype.card V), (cliqueCount G t : ℝ)
        ≤ ∑ t ∈ Finset.Icc 1 (Fintype.card V),
            ∑ v : V, ((G.degree v + 1).choose t : ℝ) / ((G.degree v : ℝ) + 1) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          exact (thm2 G (Finset.mem_Icc.mp ht).1).1
      _ = ∑ v : V, ∑ t ∈ Finset.Icc 1 (Fintype.card V),
            ((G.degree v + 1).choose t : ℝ) / ((G.degree v : ℝ) + 1) := Finset.sum_comm
      _ = ∑ v : V, ∑ t ∈ Finset.Icc 1 (G.degree v + 1),
            ((G.degree v + 1).choose t : ℝ) / ((G.degree v : ℝ) + 1) := by
          refine Finset.sum_congr rfl fun v _ ↦ ?_
          have hdv : G.degree v + 1 ≤ Fintype.card V := G.degree_lt_card_verts v
          symm
          refine Finset.sum_subset (Finset.Icc_subset_Icc_right hdv) fun t ht hnot ↦ ?_
          rw [Finset.mem_Icc] at ht hnot
          have hgt : G.degree v + 1 < t := by omega
          simp [Nat.choose_eq_zero_of_lt hgt]
  have hid : (∑ v : V, ∑ t ∈ Finset.Icc 1 (G.degree v + 1),
        ((G.degree v + 1).choose t : ℝ) / ((G.degree v : ℝ) + 1)) =
      ∑ v : V, ((2 : ℝ) ^ (G.degree v + 1) - 1) / ((G.degree v : ℝ) + 1) :=
    Finset.sum_congr rfl fun v _ ↦ by
      simpa [Nat.cast_add, Nat.cast_one] using sum_Icc_one_choose_div_eq (G.degree v + 1)
  exact ⟨hle_sum, hid⟩

end LocalizedVertexBound

/-! ### Star-Freeness and Wood's Classical Vertex Bound -/

section StarFreeAndWood

variable {V : Type*}

private def starGraphZeroIsoCompleteBipartite (d : ℕ) :
    starGraph (0 : Fin (d + 2)) ≃g completeBipartiteGraph Unit (Fin (d + 1)) where
  toEquiv :=
    { toFun := Fin.cases (.inl ()) .inr
      invFun := Sum.elim (fun _ ↦ 0) Fin.succ
      left_inv := fun x ↦ by
        refine Fin.cases ?_ ?_ x
        · rfl
        · intro i; rfl
      right_inv := fun x ↦ by
        cases x with
        | inl u => cases u; rfl
        | inr i => rfl }
  map_rel_iff' {u v} := by
    rcases Fin.eq_zero_or_eq_succ u with rfl | ⟨i, rfl⟩ <;>
      rcases Fin.eq_zero_or_eq_succ v with rfl | ⟨j, rfl⟩ <;>
      simp [starGraph_adj, (Fin.succ_ne_zero _).symm]

/-- A locally finite graph `G` is `K_{1, d+1}`-free (via `starGraph (0 : Fin (d + 2))`) iff every
vertex has degree at most `d`. -/
theorem free_starGraph_iff_forall_degree_le (G : SimpleGraph V) [G.LocallyFinite] (d : ℕ) :
    (starGraph (0 : Fin (d + 2))).Free G ↔ ∀ v : V, G.degree v ≤ d := by
  classical
  constructor
  · intro hfree v
    by_contra hlt
    have hle : d + 1 ≤ G.degree v := Nat.lt_of_not_ge hlt
    have hle' : Fintype.card (Fin (d + 1)) ≤ (G.neighborFinset v).card := by
      simpa [card_neighborFinset_eq_degree] using hle
    obtain ⟨S, hSsub, hScard⟩ := Finset.exists_subset_card_eq hle'
    let e : Fin (d + 1) ≃ S := (Fintype.equivFinOfCardEq (by simp [hScard])).symm
    let f : Fin (d + 2) → V := Fin.cases v fun i ↦ (e i).1
    have hinj : Function.Injective f := by
      intro a b hab
      rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
        rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
      · rfl
      · exact False.elim (G.ne_of_adj ((G.mem_neighborFinset v _).mp (hSsub (e j).2)) hab)
      · exact False.elim (G.ne_of_adj ((G.mem_neighborFinset v _).mp (hSsub (e i).2)) hab.symm)
      · exact congrArg Fin.succ (e.injective (Subtype.ext hab))
    exact hfree ⟨{
      toHom := ⟨f, by
        intro a b hab
        rcases Fin.eq_zero_or_eq_succ a with rfl | ⟨i, rfl⟩ <;>
          rcases Fin.eq_zero_or_eq_succ b with rfl | ⟨j, rfl⟩
        · exact False.elim ((starGraph (0 : Fin (d + 2))).loopless.irrefl _ hab)
        · exact (G.mem_neighborFinset v _).mp (hSsub (e j).2)
        · exact ((G.mem_neighborFinset v _).mp (hSsub (e i).2)).symm
        · simp [starGraph_adj, Fin.succ_inj] at hab⟩
      injective' := hinj }⟩
  · intro hdeg ⟨f⟩
    have hd := f.degree_le (0 : Fin (d + 2))
    rw [degree_starGraph_center, Fintype.card_fin] at hd
    have hv := hdeg (f 0)
    omega

/-- `completeBipartiteGraph Unit (Fin (d + 1))`-freeness is also equivalent to
`∀ v, G.degree v ≤ d`. -/
theorem free_completeBipartiteGraph_iff_forall_degree_le (G : SimpleGraph V) [G.LocallyFinite]
    (d : ℕ) :
    (completeBipartiteGraph Unit (Fin (d + 1))).Free G ↔ ∀ v : V, G.degree v ≤ d := by
  rw [← free_congr_left (starGraphZeroIsoCompleteBipartite d),
    free_starGraph_iff_forall_degree_le]

/-- Equivalence between `IsComponentCliques G ∧ G.IsRegularOfDegree d` and every connected
component of `G` inducing `K_{d + 1}`. -/
theorem isComponentCliques_and_isRegularOfDegree_iff [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] (d : ℕ) :
    (IsComponentCliques G ∧ G.IsRegularOfDegree d) ↔
      ∀ C : G.ConnectedComponent, Nat.card C.supp = d + 1 ∧ G.induce C.supp = ⊤ := by
  classical
  rw [isComponentCliques_iff_induce_eq_top]
  constructor
  · rintro ⟨hcomp, hreg⟩ C
    refine ⟨?_, hcomp C⟩
    obtain ⟨v, hv⟩ : ∃ v : V, v ∈ C.supp := C.ind fun v ↦ ⟨v, rfl⟩
    have hsub : G.neighborSet v ⊆ C.supp := fun w hw ↦
      (C.mem_supp_congr_adj hw).mp hv
    have hdeg_ind : (G.induce C.supp).degree ⟨v, hv⟩ = G.degree v :=
      degree_induce_of_neighborSet_subset hsub
    have hnf : (G.induce C.supp).neighborFinset ⟨v, hv⟩ = Finset.univ.erase ⟨v, hv⟩ := by
      ext w
      simp [mem_neighborFinset, hcomp C, ne_comm]
    have htop_deg : (G.induce C.supp).degree ⟨v, hv⟩ = Fintype.card C.supp - 1 := by
      rw [SimpleGraph.degree, hnf, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hpos : 0 < Fintype.card C.supp := Fintype.card_pos_iff.mpr ⟨⟨v, hv⟩⟩
    rw [Nat.card_eq_fintype_card]
    have hv_eq : G.degree v = d := hreg v
    omega
  · intro hC
    refine ⟨fun C ↦ (hC C).2, fun v ↦ ?_⟩
    let C := G.connectedComponentMk v
    have hv : v ∈ C.supp := rfl
    have hsub : G.neighborSet v ⊆ C.supp := fun w hw ↦
      (C.mem_supp_congr_adj hw).mp hv
    have hdeg_ind : (G.induce C.supp).degree ⟨v, hv⟩ = G.degree v :=
      degree_induce_of_neighborSet_subset hsub
    have hnf : (G.induce C.supp).neighborFinset ⟨v, hv⟩ = Finset.univ.erase ⟨v, hv⟩ := by
      ext w
      simp [mem_neighborFinset, (hC C).2, ne_comm]
    have htop_deg : (G.induce C.supp).degree ⟨v, hv⟩ = Fintype.card C.supp - 1 := by
      rw [SimpleGraph.degree, hnf, Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ]
    have hcard : Fintype.card C.supp = d + 1 := by
      rw [← Nat.card_eq_fintype_card]
      exact (hC C).1
    omega

/-- `Fintype.card` variant of `isComponentCliques_and_isRegularOfDegree_iff`. -/
theorem isComponentCliques_and_isRegularOfDegree_iff_fintype [Fintype V] (G : SimpleGraph V)
    [DecidableRel G.Adj] [∀ C : G.ConnectedComponent, Fintype C.supp] (d : ℕ) :
    (IsComponentCliques G ∧ G.IsRegularOfDegree d) ↔
      ∀ C : G.ConnectedComponent, Fintype.card C.supp = d + 1 ∧ G.induce C.supp = ⊤ := by
  rw [isComponentCliques_and_isRegularOfDegree_iff]
  refine forall_congr' fun C ↦ ?_
  rw [Nat.card_eq_fintype_card]

private lemma eq_one_div_mul_iff {a b t : ℝ} (ht : t ≠ 0) :
    t * a = b → a = (1 / t) * b := fun h ↦ by
  rw [← h]
  field_simp [ht]

/-- **Wood's vertex-bounded clique inequality**, derived from the localized vertex-degree bound,
`generalizedExtremalNumber`, and star-freeness. -/
theorem wood1_ineq [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t d : ℕ} (ht : 1 ≤ t) (hd : ∀ v : V, G.degree v ≤ d) :
    ((cliqueCount G t : ℝ) ≤
        (generalizedExtremalNumber (Fintype.card V) (⊤ : SimpleGraph (Fin t))
          (starGraph (0 : Fin (d + 2))) : ℝ)) ∧
      ((generalizedExtremalNumber (Fintype.card V) (⊤ : SimpleGraph (Fin t))
          (starGraph (0 : Fin (d + 2))) : ℝ) ≤
        (Fintype.card V : ℝ) / ((d : ℝ) + 1) * ((d + 1).choose t : ℝ)) ∧
      ((Fintype.card V : ℝ) / ((d : ℝ) + 1) * ((d + 1).choose t : ℝ) =
        (Fintype.card V : ℝ) / (t : ℝ) * (d.choose (t - 1) : ℝ)) := by
  classical
  have hfree : (starGraph (0 : Fin (d + 2))).Free G :=
    (free_starGraph_iff_forall_degree_le G d).mpr hd
  have h1_nat : cliqueCount G t ≤
      generalizedExtremalNumber (Fintype.card V) (⊤ : SimpleGraph (Fin t))
        (starGraph (0 : Fin (d + 2))) := by
    rw [← copyCount_top_fin_eq_cliqueCount]
    exact copyCount_le_generalizedExtremalNumber rfl hfree
  have h1 : (cliqueCount G t : ℝ) ≤
      (generalizedExtremalNumber (Fintype.card V) (⊤ : SimpleGraph (Fin t))
        (starGraph (0 : Fin (d + 2))) : ℝ) := by
    exact_mod_cast h1_nat
  have hid : (Fintype.card V : ℝ) / ((d : ℝ) + 1) * ((d + 1).choose t : ℝ) =
      (Fintype.card V : ℝ) / (t : ℝ) * (d.choose (t - 1) : ℝ) := by
    have hch := choose_div_add_one_eq (d := d) ht
    calc
      (Fintype.card V : ℝ) / ((d : ℝ) + 1) * ((d + 1).choose t : ℝ)
        = (Fintype.card V : ℝ) * (((d + 1).choose t : ℝ) / ((d : ℝ) + 1)) := by ring
      _ = (Fintype.card V : ℝ) * ((1 / (t : ℝ)) * (d.choose (t - 1) : ℝ)) := by rw [hch]
      _ = (Fintype.card V : ℝ) / (t : ℝ) * (d.choose (t - 1) : ℝ) := by ring
  have hex : ∃ H : SimpleGraph (Fin (Fintype.card V)),
      (starGraph (0 : Fin (d + 2))).Free H :=
    ⟨⊥, (free_starGraph_iff_forall_degree_le (⊥ : SimpleGraph (Fin (Fintype.card V))) d).mpr
      (fun v ↦ by simp)⟩
  obtain ⟨H, hHfree, hHcopy⟩ := exists_free_copyCount_eq_generalizedExtremalNumber
    (H := (⊤ : SimpleGraph (Fin t))) hex
  have hHdeg : ∀ v : Fin (Fintype.card V), H.degree v ≤ d :=
    (free_starGraph_iff_forall_degree_le H d).mp hHfree
  have hH_thm2 := thm2_ineq H ht
  have hsum_le : ∑ v : Fin (Fintype.card V), ((H.degree v).choose (t - 1) : ℝ) ≤
      (Fintype.card V : ℝ) * (d.choose (t - 1) : ℝ) := by
    calc
      ∑ v : Fin (Fintype.card V), ((H.degree v).choose (t - 1) : ℝ)
        ≤ ∑ _v : Fin (Fintype.card V), (d.choose (t - 1) : ℝ) := by
          refine Finset.sum_le_sum fun v _ ↦ ?_
          exact_mod_cast Nat.choose_le_choose (t - 1) (hHdeg v)
      _ = (Fintype.card V : ℝ) * (d.choose (t - 1) : ℝ) := by
          simp [Finset.sum_const, Finset.card_univ]
  have h2 : (generalizedExtremalNumber (Fintype.card V) (⊤ : SimpleGraph (Fin t))
        (starGraph (0 : Fin (d + 2))) : ℝ) ≤
      (Fintype.card V : ℝ) / ((d : ℝ) + 1) * ((d + 1).choose t : ℝ) := by
    rw [hid, ← hHcopy, copyCount_top_fin_eq_cliqueCount]
    have htpos : (0 : ℝ) < t := by positivity
    have hmul : (1 / (t : ℝ)) * ∑ v : Fin (Fintype.card V), ((H.degree v).choose (t - 1) : ℝ) ≤
        (Fintype.card V : ℝ) / (t : ℝ) * (d.choose (t - 1) : ℝ) := by
      have := mul_le_mul_of_nonneg_left hsum_le (by positivity : (0 : ℝ) ≤ 1 / (t : ℝ))
      simpa [div_eq_mul_inv, mul_assoc, mul_left_comm, mul_comm] using this
    exact (hH_thm2.2.1.trans hH_thm2.2.2.le).trans hmul
  exact ⟨h1, h2, hid⟩

/-- **Wood's vertex-bounded clique theorem**: full inequality chain and sharp equality
characterization across `t = 1 ∨ d + 1 < t`, `t = 2`, and `3 ≤ t ≤ d + 1`. -/
theorem wood1 [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t d : ℕ} (ht : 1 ≤ t) (hd : ∀ v : V, G.degree v ≤ d) :
    ((cliqueCount G t : ℝ) ≤
        (generalizedExtremalNumber (Fintype.card V) (⊤ : SimpleGraph (Fin t))
          (starGraph (0 : Fin (d + 2))) : ℝ)) ∧
      ((generalizedExtremalNumber (Fintype.card V) (⊤ : SimpleGraph (Fin t))
          (starGraph (0 : Fin (d + 2))) : ℝ) ≤
        (Fintype.card V : ℝ) / ((d : ℝ) + 1) * ((d + 1).choose t : ℝ)) ∧
      ((Fintype.card V : ℝ) / ((d : ℝ) + 1) * ((d + 1).choose t : ℝ) =
        (Fintype.card V : ℝ) / (t : ℝ) * (d.choose (t - 1) : ℝ)) ∧
      (t = 1 ∨ d + 1 < t →
        (cliqueCount G t : ℝ) = (Fintype.card V : ℝ) / ((d : ℝ) + 1) * ((d + 1).choose t : ℝ)) ∧
      (t = 2 →
        ((cliqueCount G 2 : ℝ) = (Fintype.card V : ℝ) / ((d : ℝ) + 1) * ((d + 1).choose 2 : ℝ) ↔
          G.IsRegularOfDegree d)) ∧
      (3 ≤ t → t ≤ d + 1 →
        ((cliqueCount G t : ℝ) = (Fintype.card V : ℝ) / ((d : ℝ) + 1) * ((d + 1).choose t : ℝ) ↔
          IsComponentCliques G ∧ G.IsRegularOfDegree d)) := by
  obtain ⟨h1, h2, hid⟩ := wood1_ineq G ht hd
  refine ⟨h1, h2, hid, ?_, ?_, ?_⟩
  · rintro (rfl | hgt)
    · rw [hid, (thm2_eq_one G).1]
      simp
    · have hch_d : d.choose (t - 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
      have hch_v : ∀ v : V, (G.degree v).choose (t - 1) = 0 := fun v ↦
        Nat.choose_eq_zero_of_lt (lt_of_le_of_lt (hd v) (by omega))
      have hnat := thm2_ineq_nat G ht
      simp only [hch_v, Finset.sum_const_zero, Nat.le_zero, mul_eq_zero] at hnat
      have hcnt0 : cliqueCount G t = 0 := hnat.resolve_left (by omega)
      rw [hid, hcnt0, hch_d]
      simp
  · rintro rfl
    have hid2 : (Fintype.card V : ℝ) / ((d : ℝ) + 1) * ((d + 1).choose 2 : ℝ) =
        (Fintype.card V : ℝ) / 2 * (d : ℝ) := by
      have h := choose_div_add_one_eq (d := d) (by omega : 1 ≤ 2)
      simp only [show 2 - 1 = 1 by rfl, Nat.choose_one_right, Nat.cast_ofNat] at h
      calc
        (Fintype.card V : ℝ) / ((d : ℝ) + 1) * ((d + 1).choose 2 : ℝ)
          = (Fintype.card V : ℝ) * (((d + 1).choose 2 : ℝ) / ((d : ℝ) + 1)) := by ring
        _ = (Fintype.card V : ℝ) * ((1 / 2 : ℝ) * (d : ℝ)) := by rw [h]
        _ = (Fintype.card V : ℝ) / 2 * (d : ℝ) := by ring
    rw [hid2]
    have h2eq := (thm2_eq_two G).1
    have hreal_iff : ((cliqueCount G 2 : ℝ) = (Fintype.card V : ℝ) / 2 * (d : ℝ)) ↔
        ∑ v : V, G.degree v = ∑ _v : V, d := by
      have hcast : (2 : ℝ) * (cliqueCount G 2 : ℝ) = ∑ v : V, (G.degree v : ℝ) := by
        exact_mod_cast h2eq
      have h1 : ((cliqueCount G 2 : ℝ) = (Fintype.card V : ℝ) / 2 * (d : ℝ)) ↔
          ∑ v : V, (G.degree v : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
        constructor <;> intro h <;> linarith
      rw [h1]
      have hsum_d : ((∑ _v : V, d : ℕ) : ℝ) = (Fintype.card V : ℝ) * (d : ℝ) := by
        simp [Finset.sum_const, Finset.card_univ]
      rw [← hsum_d]
      norm_cast
    rw [hreal_iff, Finset.sum_eq_sum_iff_of_le (fun v _ ↦ hd v)]
    simp [IsRegularOfDegree]
  · intro ht3 htd
    rw [hid]
    have hthm := thm2 G ht
    have ht0 : (t : ℝ) ≠ 0 := by positivity
    have heq_nat_iff :
        ((cliqueCount G t : ℝ) = (Fintype.card V : ℝ) / (t : ℝ) * (d.choose (t - 1) : ℝ)) ↔
          t * cliqueCount G t = ∑ _v : V, d.choose (t - 1) := by
      have hsum_d : ∑ _v : V, (d.choose (t - 1) : ℝ) =
          (Fintype.card V : ℝ) * (d.choose (t - 1) : ℝ) := by
        simp [Finset.sum_const, Finset.card_univ]
      constructor
      · intro h
        have hmul : ((t * cliqueCount G t : ℕ) : ℝ) = ((∑ _v : V, d.choose (t - 1) : ℕ) : ℝ) := by
          push_cast
          rw [h, hsum_d]
          field_simp [ht0]
        exact_mod_cast hmul
      · intro h
        have hmul : (t : ℝ) * (cliqueCount G t : ℝ) =
            (Fintype.card V : ℝ) * (d.choose (t - 1) : ℝ) := by
          rw [← hsum_d]
          exact_mod_cast h
        field_simp [ht0]
        linarith
    rw [heq_nat_iff]
    have hle_sum : ∑ v : V, (G.degree v).choose (t - 1) ≤ ∑ _v : V, d.choose (t - 1) :=
      Finset.sum_le_sum fun v _ ↦ Nat.choose_le_choose (t - 1) (hd v)
    have hnat_ineq := thm2_ineq_nat G ht
    constructor
    · intro heq
      have h1_eq : t * cliqueCount G t = ∑ v : V, (G.degree v).choose (t - 1) := by omega
      have h2_eq : ∑ v : V, (G.degree v).choose (t - 1) = ∑ _v : V, d.choose (t - 1) := by omega
      have hreg : G.IsRegularOfDegree d := by
        intro v
        have hveq := (Finset.sum_eq_sum_iff_of_le
          (fun w _ ↦ Nat.choose_le_choose (t - 1) (hd w))).mp h2_eq v (Finset.mem_univ v)
        have hpos : 0 < d.choose (t - 1) := Nat.choose_pos (by omega)
        have hv_ge : t - 1 ≤ G.degree v := by
          by_contra hlt
          rw [Nat.choose_eq_zero_of_lt (lt_of_not_ge hlt)] at hveq
          omega
        by_contra hne
        have hlt : G.degree v < d := lt_of_le_of_ne (hd v) hne
        have hstrict := choose_lt_choose_of_lt (by omega : 1 ≤ t - 1) hv_ge hlt
        omega
      have h1_real : (cliqueCount G t : ℝ) =
          ∑ v : V, ((G.degree v + 1).choose t : ℝ) / ((G.degree v : ℝ) + 1) := by
        rw [hthm.2.1]
        have : ((t * cliqueCount G t : ℕ) : ℝ) =
            ((∑ v : V, (G.degree v).choose (t - 1) : ℕ) : ℝ) := congrArg Nat.cast h1_eq
        push_cast at this
        exact eq_one_div_mul_iff ht0 this
      have hcl := (hthm.2.2.2.2 ht3).mp h1_real
      refine ⟨(isComponentCliques_iff_forall_neighborSet_isClique G).mpr fun v ↦ ?_, hreg⟩
      exact hcl v (by rw [hreg v]; omega)
    · rintro ⟨hcomp, hreg⟩
      have hcl : ∀ v : V, t - 1 ≤ G.degree v → G.IsClique (G.neighborSet v) := fun v _ ↦
        (isComponentCliques_iff_forall_neighborSet_isClique G).mp hcomp v
      have h1_real := (hthm.2.2.2.2 ht3).mpr hcl
      rw [hthm.2.1] at h1_real
      have h1_nat : t * cliqueCount G t = ∑ v : V, (G.degree v).choose (t - 1) := by
        have hmul : (t : ℝ) * (cliqueCount G t : ℝ) =
            ∑ v : V, ((G.degree v).choose (t - 1) : ℝ) := by
          rw [h1_real]
          field_simp [ht0]
        exact_mod_cast hmul
      rw [h1_nat]
      refine Finset.sum_congr rfl fun v _ ↦ ?_
      rw [hreg v]

/-- Maximum-degree variant of `wood1` matching `Δ(G) = d`:
`(∀ v, G.degree v ≤ d) ∧ (0 < |V| → ∃ v, G.degree v = d)`. -/
theorem wood1_maxDegree [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t d : ℕ} (ht : 1 ≤ t)
    (hΔ : (∀ v : V, G.degree v ≤ d) ∧ (0 < Fintype.card V → ∃ v : V, G.degree v = d)) :
    ((cliqueCount G t : ℝ) ≤
        (generalizedExtremalNumber (Fintype.card V) (⊤ : SimpleGraph (Fin t))
          (starGraph (0 : Fin (d + 2))) : ℝ)) ∧
      ((generalizedExtremalNumber (Fintype.card V) (⊤ : SimpleGraph (Fin t))
          (starGraph (0 : Fin (d + 2))) : ℝ) ≤
        (Fintype.card V : ℝ) / ((d : ℝ) + 1) * ((d + 1).choose t : ℝ)) ∧
      ((Fintype.card V : ℝ) / ((d : ℝ) + 1) * ((d + 1).choose t : ℝ) =
        (Fintype.card V : ℝ) / (t : ℝ) * (d.choose (t - 1) : ℝ)) ∧
      (t = 1 ∨ d + 1 < t →
        (cliqueCount G t : ℝ) = (Fintype.card V : ℝ) / ((d : ℝ) + 1) * ((d + 1).choose t : ℝ)) ∧
      (t = 2 →
        ((cliqueCount G 2 : ℝ) = (Fintype.card V : ℝ) / ((d : ℝ) + 1) * ((d + 1).choose 2 : ℝ) ↔
          G.IsRegularOfDegree d)) ∧
      (3 ≤ t → t ≤ d + 1 →
        ((cliqueCount G t : ℝ) = (Fintype.card V : ℝ) / ((d : ℝ) + 1) * ((d + 1).choose t : ℝ) ↔
          IsComponentCliques G ∧ G.IsRegularOfDegree d)) :=
  wood1 G ht hΔ.1

/-- `G.maxDegree = d` formulation of Wood's vertex-bounded clique theorem. -/
theorem wood1_of_maxDegree [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {t d : ℕ} (ht : 1 ≤ t) (hmax : G.maxDegree = d) :
    ((cliqueCount G t : ℝ) ≤
        (generalizedExtremalNumber (Fintype.card V) (⊤ : SimpleGraph (Fin t))
          (starGraph (0 : Fin (d + 2))) : ℝ)) ∧
      ((generalizedExtremalNumber (Fintype.card V) (⊤ : SimpleGraph (Fin t))
          (starGraph (0 : Fin (d + 2))) : ℝ) ≤
        (Fintype.card V : ℝ) / ((d : ℝ) + 1) * ((d + 1).choose t : ℝ)) ∧
      ((Fintype.card V : ℝ) / ((d : ℝ) + 1) * ((d + 1).choose t : ℝ) =
        (Fintype.card V : ℝ) / (t : ℝ) * (d.choose (t - 1) : ℝ)) ∧
      (t = 1 ∨ d + 1 < t →
        (cliqueCount G t : ℝ) = (Fintype.card V : ℝ) / ((d : ℝ) + 1) * ((d + 1).choose t : ℝ)) ∧
      (t = 2 →
        ((cliqueCount G 2 : ℝ) = (Fintype.card V : ℝ) / ((d : ℝ) + 1) * ((d + 1).choose 2 : ℝ) ↔
          G.IsRegularOfDegree d)) ∧
      (3 ≤ t → t ≤ d + 1 →
        ((cliqueCount G t : ℝ) = (Fintype.card V : ℝ) / ((d : ℝ) + 1) * ((d + 1).choose t : ℝ) ↔
          IsComponentCliques G ∧ G.IsRegularOfDegree d)) :=
  wood1 G ht fun v ↦ hmax ▸ G.degree_le_maxDegree v

/-- **Wood's total-cliques vertex bound**:
`N(G, K_{≥ 1}) ≤ n / (d + 1) * (2 ^ (d + 1) - 1)` when `∀ v, G.degree v ≤ d`. -/
theorem woodCor2 [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hd : ∀ v : V, G.degree v ≤ d) :
    (totalCliqueCountGe G 1 : ℝ) ≤
      (Fintype.card V : ℝ) / ((d : ℝ) + 1) * ((2 : ℝ) ^ (d + 1) - 1) := by
  have hwc1 := woodcor1 G
  have hterm : ∀ v : V,
      ((2 : ℝ) ^ (G.degree v + 1) - 1) / ((G.degree v : ℝ) + 1) ≤
        ((2 : ℝ) ^ (d + 1) - 1) / ((d : ℝ) + 1) := fun v ↦ by
    have hv_sum : ∑ t ∈ Finset.Icc 1 (G.degree v + 1),
        ((G.degree v + 1).choose t : ℝ) / ((G.degree v : ℝ) + 1) =
        ((2 : ℝ) ^ (G.degree v + 1) - 1) / ((G.degree v : ℝ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using sum_Icc_one_choose_div_eq (G.degree v + 1)
    have hd_sum : ∑ t ∈ Finset.Icc 1 (d + 1),
        ((d + 1).choose t : ℝ) / ((d : ℝ) + 1) =
        ((2 : ℝ) ^ (d + 1) - 1) / ((d : ℝ) + 1) := by
      simpa [Nat.cast_add, Nat.cast_one] using sum_Icc_one_choose_div_eq (d + 1)
    rw [← hv_sum, ← hd_sum]
    calc
      ∑ t ∈ Finset.Icc 1 (G.degree v + 1),
          ((G.degree v + 1).choose t : ℝ) / ((G.degree v : ℝ) + 1)
        = ∑ t ∈ Finset.Icc 1 (G.degree v + 1),
            (1 / (t : ℝ)) * ((G.degree v).choose (t - 1) : ℝ) := by
          refine Finset.sum_congr rfl fun t ht ↦
            choose_div_add_one_eq (Finset.mem_Icc.mp ht).1
      _ ≤ ∑ t ∈ Finset.Icc 1 (G.degree v + 1), (1 / (t : ℝ)) * (d.choose (t - 1) : ℝ) := by
          refine Finset.sum_le_sum fun t ht ↦ ?_
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact_mod_cast Nat.choose_le_choose (t - 1) (hd v)
      _ ≤ ∑ t ∈ Finset.Icc 1 (d + 1), (1 / (t : ℝ)) * (d.choose (t - 1) : ℝ) := by
          refine Finset.sum_le_sum_of_subset_of_nonneg
            (Finset.Icc_subset_Icc_right (Nat.add_le_add_right (hd v) 1)) ?_
          intro t _ _
          positivity
      _ = ∑ t ∈ Finset.Icc 1 (d + 1), ((d + 1).choose t : ℝ) / ((d : ℝ) + 1) := by
          refine Finset.sum_congr rfl fun t ht ↦
            (choose_div_add_one_eq (Finset.mem_Icc.mp ht).1).symm
  calc
    (totalCliqueCountGe G 1 : ℝ)
      ≤ ∑ v : V, ((2 : ℝ) ^ (G.degree v + 1) - 1) / ((G.degree v : ℝ) + 1) := by
        linarith [hwc1.1, hwc1.2]
    _ ≤ ∑ _v : V, ((2 : ℝ) ^ (d + 1) - 1) / ((d : ℝ) + 1) :=
        Finset.sum_le_sum fun v _ ↦ hterm v
    _ = (Fintype.card V : ℝ) / ((d : ℝ) + 1) * ((2 : ℝ) ^ (d + 1) - 1) := by
        simp [Finset.sum_const, Finset.card_univ]
        ring

/-- `G.maxDegree = d` variant of `woodCor2`. -/
theorem woodCor2_maxDegree [Fintype V] [DecidableEq V] (G : SimpleGraph V) [DecidableRel G.Adj]
    {d : ℕ} (hmax : G.maxDegree = d) :
    (totalCliqueCountGe G 1 : ℝ) ≤
      (Fintype.card V : ℝ) / ((d : ℝ) + 1) * ((2 : ℝ) ^ (d + 1) - 1) :=
  woodCor2 G fun v ↦ hmax ▸ G.degree_le_maxDegree v

end StarFreeAndWood

/-! ### Boundary-Case and Equality Counterexamples -/

section ErrataCounterexamples

private lemma panGraph_three_deg_none : (panGraph 3).degree none = 1 := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  decide

private lemma panGraph_three_deg_zero : (panGraph 3).degree (some 0) = 3 := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  decide

private lemma panGraph_three_deg_one : (panGraph 3).degree (some 1) = 2 := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  decide

private lemma panGraph_three_deg_two : (panGraph 3).degree (some 2) = 2 := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  decide

private lemma pathGraph_three_deg_zero : (pathGraph 3).degree 0 = 1 := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  decide

private lemma pathGraph_three_deg_one : (pathGraph 3).degree 1 = 2 := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  decide

private lemma pathGraph_three_deg_two : (pathGraph 3).degree 2 = 1 := by
  rw [SimpleGraph.degree, SimpleGraph.neighborFinset_eq_filter]
  decide

/-- Counterexample to the literal reduction and vertex-localized equality statements at `t = 3`:
on `panGraph 3`, `G.induce X ≃g completeGraph (Fin 3)` has clique components and attains equality
in the localized bound, whereas `panGraph 3` fails equality (`1 < 5 / 3`); moreover, `G[X]` fails
degree preservation (`d_{G[X]}(some 0) = 2 < 3 = d_G(some 0)`), and on `pathGraph 3` at `t = 3`,
`(G.induce X).degree` drops strictly below `t - 1 = 2`. -/
theorem panGraph_three_lem1_and_thm2_counterexample :
    let G := panGraph 3
    let X : Set (Option (Fin 3)) := {v | 2 ≤ G.degree v}
    let P := pathGraph 3
    let XP : Set (Fin 3) := {v | 2 ≤ P.degree v}
    Nonempty (G.induce X ≃g (⊤ : SimpleGraph (Fin 3))) ∧
      IsComponentCliques (G.induce X) ∧
      ((cliqueCount (G.induce X) 3 : ℝ) =
        ∑ v : X, (((G.induce X).degree v + 1).choose 3 : ℝ) /
          (((G.induce X).degree v : ℝ) + 1)) ∧
      ((cliqueCount G 3 : ℝ) = 1 ∧
        ∑ v : Option (Fin 3), ((G.degree v + 1).choose 3 : ℝ) / ((G.degree v : ℝ) + 1) =
          5 / 3 ∧
        (cliqueCount G 3 : ℝ) <
          ∑ v : Option (Fin 3), ((G.degree v + 1).choose 3 : ℝ) / ((G.degree v : ℝ) + 1)) ∧
      (∀ h0 : some 0 ∈ X, (G.induce X).degree ⟨some 0, h0⟩ < G.degree (some 0)) ∧
      (∀ h1 : (1 : Fin 3) ∈ XP, (P.induce XP).degree ⟨1, h1⟩ < 2) := by
  classical
  intro G X P XP
  have hnone : ¬ (2 ≤ G.degree none) := by rw [panGraph_three_deg_none]; omega
  have h0 : (2 : ℕ) ≤ G.degree (some 0) := by rw [panGraph_three_deg_zero]; omega
  have h1 : (2 : ℕ) ≤ G.degree (some 1) := by rw [panGraph_three_deg_one]
  have h2 : (2 : ℕ) ≤ G.degree (some 2) := by rw [panGraph_three_deg_two]
  have hmem : ∀ i : Fin 3, some i ∈ X := fun i ↦ by
    fin_cases i <;> simp only [X, Set.mem_ofPred_eq]
    exacts [h0, h1, h2]
  let iso : G.induce X ≃g (⊤ : SimpleGraph (Fin 3)) :=
    { toEquiv :=
        { toFun := fun v ↦ match v with
            | ⟨none, hv⟩ => False.elim (hnone (by simpa [X] using hv))
            | ⟨some i, _⟩ => i
          invFun := fun i ↦ ⟨some i, hmem i⟩
          left_inv := fun v ↦ by
            rcases v with ⟨_ | i, hv⟩
            · exact False.elim (hnone (by simpa [X] using hv))
            · rfl
          right_inv := fun _ ↦ rfl }
      map_rel_iff' := fun {a b} ↦ by
        rcases a with ⟨_ | i, ha⟩
        · exact False.elim (hnone (by simpa [X] using ha))
        rcases b with ⟨_ | j, hb⟩
        · exact False.elim (hnone (by simpa [X] using hb))
        simp [G, panGraph_adj_some_some, cycleGraph_three_eq_top] }
  have hcomp : IsComponentCliques (G.induce X) := by
    rw [isComponentCliques_iff_forall_neighborSet_isClique]
    intro v a ha b hb hab
    have htop : (⊤ : SimpleGraph (Fin 3)).Adj (iso a) (iso b) := iso.injective.ne hab
    exact iso.map_rel_iff.mp htop
  have hGX_eq : (cliqueCount (G.induce X) 3 : ℝ) =
      ∑ v : X, (((G.induce X).degree v + 1).choose 3 : ℝ) /
        (((G.induce X).degree v : ℝ) + 1) := by
    rw [cliqueCount_iso_congr iso 3, cliqueCount_top_fin]
    have hdeg_ind : ∀ v : X, (G.induce X).degree v = 2 := fun v ↦ by
      rw [← iso.degree_eq v, complete_graph_degree, Fintype.card_fin]
    have hcard_X : Fintype.card X = 3 := by
      rw [Fintype.card_congr iso.toEquiv, Fintype.card_fin]
    simp only [hdeg_ind, Nat.choose_self, Nat.cast_one, Finset.sum_const, Finset.card_univ,
      hcard_X, nsmul_eq_mul]
    norm_num
  have hG_clq : cliqueCount G 3 = 1 := by
    have hc1 := (lem1_reduction G (by omega : 1 ≤ 3)).1
    change cliqueCount G 3 = cliqueCount (G.induce X) 3 at hc1
    rw [hc1, cliqueCount_iso_congr iso 3, cliqueCount_top_fin]
    decide
  have hG_rhs : ∑ v : Option (Fin 3), ((G.degree v + 1).choose 3 : ℝ) / ((G.degree v : ℝ) + 1) =
      5 / 3 := by
    rw [thm2_rhs_eq G (by omega : 1 ≤ 3), Fintype.sum_option, Fin.sum_univ_three]
    dsimp only [G]
    rw [panGraph_three_deg_none, panGraph_three_deg_zero, panGraph_three_deg_one,
      panGraph_three_deg_two]
    norm_num
  have hdeg_drop_G : ∀ h0' : some 0 ∈ X, (G.induce X).degree ⟨some 0, h0'⟩ < G.degree (some 0) := by
    intro h0'
    rw [← iso.degree_eq ⟨some 0, h0'⟩, complete_graph_degree, Fintype.card_fin,
      panGraph_three_deg_zero]
    omega
  have hdeg_drop_P : ∀ h1' : (1 : Fin 3) ∈ XP, (P.induce XP).degree ⟨1, h1'⟩ < 2 := by
    intro h1'
    have hsub : Subsingleton XP := ⟨fun a b ↦ by
      rcases a with ⟨a, ha⟩
      rcases b with ⟨b, hb⟩
      have ha1 : a = 1 := by
        fin_cases a <;> dsimp only
        · have h := ha; simp only [XP, P, Set.mem_ofPred_eq] at h
          change 2 ≤ (pathGraph 3).degree 0 at h
          rw [pathGraph_three_deg_zero] at h; omega
        · rfl
        · have h := ha; simp only [XP, P, Set.mem_ofPred_eq] at h
          change 2 ≤ (pathGraph 3).degree 2 at h
          rw [pathGraph_three_deg_two] at h; omega
      have hb1 : b = 1 := by
        fin_cases b <;> dsimp only
        · have h := hb; simp only [XP, P, Set.mem_ofPred_eq] at h
          change 2 ≤ (pathGraph 3).degree 0 at h
          rw [pathGraph_three_deg_zero] at h; omega
        · rfl
        · have h := hb; simp only [XP, P, Set.mem_ofPred_eq] at h
          change 2 ≤ (pathGraph 3).degree 2 at h
          rw [pathGraph_three_deg_two] at h; omega
      exact Subtype.ext (ha1.trans hb1.symm)⟩
    rw [degree_eq_zero_of_subsingleton]
    omega
  refine ⟨⟨iso⟩, hcomp, hGX_eq, ⟨by exact_mod_cast hG_clq, hG_rhs, ?_⟩, hdeg_drop_G, hdeg_drop_P⟩
  rw [show (cliqueCount G 3 : ℝ) = 1 by exact_mod_cast hG_clq, hG_rhs]
  norm_num

/-- Counterexample to the literal vertex-localized equality claim at `t = 2`: `pathGraph 3`
attains equality (`2 = 2`) even though `G[X]` is isomorphic to `pathGraph 3` and does not have
clique components. -/
theorem pathGraph_three_thm2_t_eq_two :
    let G := pathGraph 3
    let X : Set (Fin 3) := {v | 1 ≤ G.degree v}
    (cliqueCount G 2 : ℝ) = 2 ∧
      (cliqueCount G 2 : ℝ) =
        ∑ v : Fin 3, ((G.degree v + 1).choose 2 : ℝ) / ((G.degree v : ℝ) + 1) ∧
      ¬ IsComponentCliques (G.induce X) := by
  classical
  intro G X
  have hdeg_sum : ∑ v : Fin 3, G.degree v = 4 := by
    rw [Fin.sum_univ_three, pathGraph_three_deg_zero, pathGraph_three_deg_one,
      pathGraph_three_deg_two]
  have hclq2 : cliqueCount G 2 = 2 := by
    have h := (thm2_eq_two G).1
    rw [hdeg_sum] at h
    omega
  have heq : (cliqueCount G 2 : ℝ) =
      ∑ v : Fin 3, ((G.degree v + 1).choose 2 : ℝ) / ((G.degree v : ℝ) + 1) :=
    (thm2_eq_two G).2
  have hnot : ¬ IsComponentCliques (G.induce X) := by
    intro hcomp
    have hx0 : (0 : Fin 3) ∈ X := by
      simp only [X, Set.mem_ofPred_eq]; rw [pathGraph_three_deg_zero]
    have hx1 : (1 : Fin 3) ∈ X := by
      simp only [X, Set.mem_ofPred_eq]; rw [pathGraph_three_deg_one]; omega
    have hx2 : (2 : Fin 3) ∈ X := by
      simp only [X, Set.mem_ofPred_eq]; rw [pathGraph_three_deg_two]
    have h01 : (G.induce X).Adj ⟨0, hx0⟩ ⟨1, hx1⟩ := by simp [G, pathGraph_adj]
    have h12 : (G.induce X).Adj ⟨1, hx1⟩ ⟨2, hx2⟩ := by simp [G, pathGraph_adj]
    have hcl := (isComponentCliques_iff_forall_neighborSet_isClique (G.induce X)).mp hcomp
      ⟨1, hx1⟩
    have hne : (⟨0, hx0⟩ : X) ≠ ⟨2, hx2⟩ := fun h ↦ by cases h
    have hadj02 : (G.induce X).Adj ⟨0, hx0⟩ ⟨2, hx2⟩ :=
      hcl h01.symm h12 hne
    exact (by decide : ¬ (pathGraph 3).Adj 0 2) hadj02
  exact ⟨by exact_mod_cast hclq2, heq, hnot⟩

/-- Counterexample to the literal equality claim in Wood's bound at `t = 2`: `cycleGraph 4`
(`d = 2`) has `Δ = 2` and attains equality (`4 = 4`), yet is not a disjoint union of copies of
`K_3`. -/
theorem cycleGraph_four_wood1_counterexample :
    let G := cycleGraph 4
    G.maxDegree = 2 ∧
      (cliqueCount G 2 : ℝ) = (Fintype.card (Fin 4) : ℝ) / ((2 : ℝ) + 1) * ((2 + 1).choose 2 : ℝ) ∧
      ¬ IsComponentCliques G := by
  classical
  intro G
  have hreg : G.IsRegularOfDegree 2 := fun v ↦ cycleGraph_degree_three_le (n := 1) (v := v)
  have hmax : G.maxDegree = 2 := hreg.maxDegree_eq
  have hclq2 : cliqueCount G 2 = 4 := by
    have h := (thm2_eq_two G).1
    simp only [hreg _, Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at h
    omega
  have heq : (cliqueCount G 2 : ℝ) =
      (Fintype.card (Fin 4) : ℝ) / ((2 : ℝ) + 1) * ((2 + 1).choose 2 : ℝ) := by
    rw [hclq2, Fintype.card_fin]
    norm_num
  have hnot : ¬ IsComponentCliques G := by
    intro hcomp
    have hcl := (isComponentCliques_iff_forall_neighborSet_isClique G).mp hcomp 1
    have h10 : G.Adj 1 0 := by decide
    have h12 : G.Adj 1 2 := by decide
    have h02 : G.Adj 0 2 := hcl h10 h12 (by decide)
    exact (by decide : ¬ (cycleGraph 4).Adj 0 2) h02
  exact ⟨hmax, heq, hnot⟩

/-- Counterexample to the literal equality claim in Wood's bound for `t > d + 1`: `pathGraph 3`
(`d = 2, t = 4`) has `Δ = 2` and attains equality (`0 = 0`), yet is neither component-cliques nor
`2`-regular. -/
theorem pathGraph_three_wood1_large_t_counterexample :
    let G := pathGraph 3
    G.maxDegree = 2 ∧
      (cliqueCount G 4 : ℝ) = (Fintype.card (Fin 3) : ℝ) / ((2 : ℝ) + 1) * ((2 + 1).choose 4 : ℝ) ∧
      ¬ IsComponentCliques G ∧ ¬ G.IsRegularOfDegree 2 := by
  classical
  intro G
  have hle : ∀ v : Fin 3, G.degree v ≤ 2 := fun v ↦ by
    fin_cases v <;> dsimp
    · rw [pathGraph_three_deg_zero]; omega
    · rw [pathGraph_three_deg_one]
    · rw [pathGraph_three_deg_two]; omega
  have hmax : G.maxDegree = 2 := by
    apply le_antisymm (G.maxDegree_le_of_forall_degree_le 2 hle)
    rw [← pathGraph_three_deg_one]
    exact G.degree_le_maxDegree 1
  have heq : (cliqueCount G 4 : ℝ) =
      (Fintype.card (Fin 3) : ℝ) / ((2 : ℝ) + 1) * ((2 + 1).choose 4 : ℝ) :=
    (wood1 G (by omega : 1 ≤ 4) hle).2.2.2.1 (Or.inr (by omega))
  have hnot_comp : ¬ IsComponentCliques G := by
    intro hcomp
    have hcl := (isComponentCliques_iff_forall_neighborSet_isClique G).mp hcomp 1
    have h10 : G.Adj 1 0 := by simp [G, pathGraph_adj]
    have h12 : G.Adj 1 2 := by simp [G, pathGraph_adj]
    exact (by decide : ¬ (pathGraph 3).Adj 0 2) (hcl h10 h12 (by decide))
  have hnot_reg : ¬ G.IsRegularOfDegree 2 := fun hreg ↦ by
    have h0 := hreg 0
    rw [pathGraph_three_deg_zero] at h0
    omega
  exact ⟨hmax, heq, hnot_comp, hnot_reg⟩

end ErrataCounterexamples

end Papers.arxiv_2508_20946
