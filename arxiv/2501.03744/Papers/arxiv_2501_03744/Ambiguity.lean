module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sezen Ece Kayacık, Beste Basciftci, Albert
   H. Schrotenboer, Iris F. A. Vis, Evrim Ursavas, "Hydrogen Network Expansion Planning
   considering the Chicken-and-egg Dilemma and Market Uncertainty", arXiv:2501.03744 (v2),
   https://arxiv.org/abs/2501.03744. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.MomentDuality.Basic
public import Mathlib.MeasureTheory.Constructions.BorelSpace.Basic
public import Papers.arxiv_2501_03744.Model

import Mathlib.MeasureTheory.Constructions.Pi
import Mathlib.MeasureTheory.Integral.IntegrableOn
import Mathlib.Topology.MetricSpace.Basic

/-!
# Global Lipschitz Continuity, Demand Ambiguity Set, and Two-Stage DRO Formulation

This module builds on `Papers.arxiv_2501_03744.Model` to formalize under standard Lean axioms:

1. **Global Lipschitz bounds and continuity of the recourse value**:
   `abs_periodRecourseValue_sub_le`, `exists_lipschitz_recourseValue_pair`,
   `continuousOn_periodRecourseValue`, `continuousOn_recourseValue_pair`, and
   `continuousOn_recourseValue_xi`.
2. **Demand support and Borel probability ambiguity set**: `demandSupport`, `ambiguitySet`,
   `ambiguitySet_eq_momentAmbiguitySet` (bridging to `Optimization.momentAmbiguitySet`),
   `dirac_mem_ambiguitySet_iff`, and `ambiguitySet_nonempty_iff`.
3. **Integrability and two-stage DRO formulation**: `exists_bound_recourseValue_on_demandSupport`,
   `integrable_recourseValue_of_mem_ambiguitySet`, `worstCaseExpectedCost`, `robustObjective`,
   `IsRobustOptimal`, `capRobustObjective`, and `IsCapRobustOptimal`.

## Main declarations

- `abs_periodRecourseValue_sub_le`, `exists_lipschitz_recourseValue_pair`,
  `continuousOn_periodRecourseValue`, `continuousOn_recourseValue_pair`,
  `continuousOn_recourseValue_xi`.
- `demandSupport`, `ambiguitySet`, `momentConstraintFn`, `momentConstraintRHS`,
  `ambiguitySet_eq_momentAmbiguitySet`, `dirac_mem_ambiguitySet_iff`, `ambiguitySet_nonempty_iff`.
- `exists_bound_recourseValue_on_demandSupport`, `integrable_recourseValue_of_mem_ambiguitySet`,
  `worstCaseExpectedCost`, `bddAbove_expectedRecourseValue`, `robustObjective`,
  `IsRobustOptimal`, `capRobustObjective`, `IsCapRobustOptimal`.

## Source correspondence

Corresponds to `arXiv:2501.03744v2`:
- Section 2.1: `(1)` (`demandSupport`, `ambiguitySet`), `(2)` (`robustObjective`,
  `IsRobustOptimal`), and `(4)` (`worstCaseExpectedCost`).
- Section 2.2 & Appendix B: `(8)` (`capRobustObjective`, `IsCapRobustOptimal`).

## Formalization Notes

None.
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2501_03744

/-! ### 1. Global Lipschitz Bounds and Continuity on the Nonnegative Orthant -/

/-- Explicit single-period `ℓ₁`-Lipschitz constant for `periodRecourseValue`. -/
def periodLipConst {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (t : Fin T) : ℝ :=
  (∑ i : Supply, |P.prodCost i t|) + (∑ p : Port, |P.importCost p t|) +
    2 * (∑ j : Demand, ((∑ i : Supply, |P.transCost (supplyNode i) (demandNode j) t|) +
      (∑ p : Port, |P.transCost (portNode p) (demandNode j) t|))) +
    (∑ j : Demand, |P.revenue j t|)

lemma periodLipConst_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (t : Fin T) :
    periodLipConst P t =
      (∑ i : Supply, |P.prodCost i t|) + (∑ p : Port, |P.importCost p t|) +
        2 * (∑ j : Demand, ((∑ i : Supply, |P.transCost (supplyNode i) (demandNode j) t|) +
          (∑ p : Port, |P.transCost (portNode p) (demandNode j) t|))) +
        (∑ j : Demand, |P.revenue j t|) := by rfl

theorem periodLipConst_nonneg {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (t : Fin T) : 0 ≤ periodLipConst P t := by
  have h1 : 0 ≤ ∑ i : Supply, |P.prodCost i t| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h2 : 0 ≤ ∑ p : Port, |P.importCost p t| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  have h3 : 0 ≤ ∑ j : Demand, ((∑ i : Supply, |P.transCost (supplyNode i) (demandNode j) t|) +
      (∑ p : Port, |P.transCost (portNode p) (demandNode j) t|)) :=
    Finset.sum_nonneg fun _ _ ↦ add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
  have h4 : 0 ≤ ∑ j : Demand, |P.revenue j t| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
  dsimp [periodLipConst]; linarith

private lemma trans_abs_le_sum {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (t : Fin T) (j : Demand) :
    (∀ i : Supply, |P.transCost (supplyNode i) (demandNode j) t| ≤
      ∑ j' : Demand, ((∑ i' : Supply, |P.transCost (supplyNode i') (demandNode j') t|) +
        (∑ p' : Port, |P.transCost (portNode p') (demandNode j') t|))) ∧
    (∀ p : Port, |P.transCost (portNode p) (demandNode j) t| ≤
      ∑ j' : Demand, ((∑ i' : Supply, |P.transCost (supplyNode i') (demandNode j') t|) +
        (∑ p' : Port, |P.transCost (portNode p') (demandNode j') t|))) := by
  have hS : ∀ i, |P.transCost (supplyNode i) (demandNode j) t| ≤
      (∑ i' : Supply, |P.transCost (supplyNode i') (demandNode j) t|) +
        (∑ p' : Port, |P.transCost (portNode p') (demandNode j) t|) := fun i ↦ by
    have hle := Finset.single_le_sum
      (fun x _ ↦ abs_nonneg (P.transCost (supplyNode x) (demandNode j) t)) (Finset.mem_univ i)
    exact hle.trans (le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hP : ∀ p, |P.transCost (portNode p) (demandNode j) t| ≤
      (∑ i' : Supply, |P.transCost (supplyNode i') (demandNode j) t|) +
        (∑ p' : Port, |P.transCost (portNode p') (demandNode j) t|) := fun p ↦ by
    have hle := Finset.single_le_sum
      (fun x _ ↦ abs_nonneg (P.transCost (portNode x) (demandNode j) t)) (Finset.mem_univ p)
    exact hle.trans (le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
  have hJ : (∑ i' : Supply, |P.transCost (supplyNode i') (demandNode j) t|) +
        (∑ p' : Port, |P.transCost (portNode p') (demandNode j) t|) ≤
      ∑ j' : Demand, ((∑ i' : Supply, |P.transCost (supplyNode i') (demandNode j') t|) +
        (∑ p' : Port, |P.transCost (portNode p') (demandNode j') t|)) :=
    Finset.single_le_sum
      (f := fun j' : Demand ↦
        (∑ i' : Supply, |P.transCost (supplyNode i') (demandNode j') t|) +
        (∑ p' : Port, |P.transCost (portNode p') (demandNode j') t|))
      (fun j' _ ↦ add_nonneg
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))
      (Finset.mem_univ j)
  exact ⟨fun i ↦ (hS i).trans hJ, fun p ↦ (hP p).trans hJ⟩

private lemma periodRecourseValue_sub_le_of_y {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (t : Fin T)
    {y₁ y₂ : Supply → Fin T → ℝ} (hy₁ : ∀ i t', 0 ≤ y₁ i t') (hy₂ : ∀ i t', 0 ≤ y₂ i t')
    {ξt : Demand → ℝ} (hξ : ∀ j, 0 ≤ ξt j) :
    periodRecourseValue P y₂ ξt t - periodRecourseValue P y₁ ξt t ≤
      periodLipConst P t * ∑ i : Supply, |cumCapacity y₁ i t - cumCapacity y₂ i t| := by
  classical
  let p₀ : Port := Classical.arbitrary Port
  obtain ⟨h₁, z₁, v₁, hf₁, heq₁⟩ :=
    exists_feasible_periodRecourseValue_eq P hy₁ t hξ
  rcases isPeriodSubproblemFeasible_iff.mp hf₁ with ⟨hc1, hc2, hc3, hc4, hc5, hc6, hc7⟩
  let α : Supply → ℝ := fun i ↦
    if h₁ i ≤ cumCapacity y₂ i t then 1 else cumCapacity y₂ i t / h₁ i
  have hα : ∀ i, 0 ≤ α i ∧ α i ≤ 1 ∧ α i * h₁ i ≤ cumCapacity y₂ i t ∧
      (1 - α i) * h₁ i ≤ |cumCapacity y₁ i t - cumCapacity y₂ i t| := by
    intro i; dsimp [α]; split_ifs with hle
    · refine ⟨zero_le_one, le_rfl, ?_, ?_⟩
      · rw [one_mul]; exact hle
      · rw [sub_self, zero_mul]; exact abs_nonneg _
    · push Not at hle
      have hc := cumCapacity_nonneg (hy₂ i) t
      have hp : 0 < h₁ i := hc.trans_lt hle
      have hm : cumCapacity y₂ i t / h₁ i * h₁ i = cumCapacity y₂ i t := div_mul_cancel₀ _ hp.ne'
      refine ⟨div_nonneg hc hp.le, div_le_one_of_le₀ hle.le hp.le, hm.le, ?_⟩
      have hd : (1 - cumCapacity y₂ i t / h₁ i) * h₁ i = h₁ i - cumCapacity y₂ i t := by linarith
      exact hd ▸ (sub_le_sub_right (hc1 i) _).trans (le_abs_self _)
  let h' : Supply → ℝ := fun i ↦ α i * h₁ i
  let z' : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → ℝ :=
    fun u w ↦ match u, w with
      | Sum.inl i, Sum.inr (Sum.inr j) => α i * z₁ (supplyNode i) (demandNode j)
      | Sum.inr (Sum.inl p), Sum.inr (Sum.inr j) => z₁ (portNode p) (demandNode j) +
          if p = p₀ then ∑ i : Supply, (1 - α i) * z₁ (supplyNode i) (demandNode j) else 0
      | _, _ => 0
  let v' : Port → ℝ := fun p ↦ v₁ p + if p = p₀ then ∑ i : Supply, (1 - α i) * h₁ i else 0
  have hf' : IsPeriodSubproblemFeasible y₂ t ξt h' z' v' := by
    refine isPeriodSubproblemFeasible_iff.mpr ⟨fun i ↦ (hα i).2.2.1,
      fun i ↦ by
        simp only [h', z', supplyNode_def, demandNode_def, ← Finset.mul_sum]
        have hc2_i := hc2 i
        simp only [supplyNode_def, demandNode_def] at hc2_i
        rw [hc2_i],
      fun p ↦ ?_, fun j ↦ ?_, fun i ↦ mul_nonneg (hα i).1 (hc5 i), fun u w ↦ ?_, fun p ↦ ?_⟩
    · simp only [v', z', portNode_def, demandNode_def]
      split_ifs
      · rw [Finset.sum_add_distrib, Finset.sum_comm]
        have hc3_p := hc3 p
        simp only [portNode_def, demandNode_def] at hc3_p
        rw [hc3_p]
        refine congrArg _ (Finset.sum_congr rfl fun i _ ↦ ?_)
        have hc2_i := hc2 i
        simp only [supplyNode_def, demandNode_def] at hc2_i
        simp only [supplyNode_def]
        rw [← Finset.mul_sum, ← hc2_i]
      · have hc3_p := hc3 p
        simp only [portNode_def, demandNode_def] at hc3_p
        simp only [hc3_p, add_zero]
    · simp only [z', supplyNode_def, portNode_def, demandNode_def]
      rw [Finset.sum_add_distrib]
      have hite : (∑ p : Port, if p = p₀ then
          ∑ i : Supply, (1 - α i) * z₁ (Sum.inl i) (Sum.inr (Sum.inr j)) else 0) =
          ∑ i : Supply, (1 - α i) * z₁ (Sum.inl i) (Sum.inr (Sum.inr j)) := by simp
      have hcomb : (∑ i : Supply, α i * z₁ (Sum.inl i) (Sum.inr (Sum.inr j))) +
          (∑ i : Supply, (1 - α i) * z₁ (Sum.inl i) (Sum.inr (Sum.inr j))) =
          ∑ i : Supply, z₁ (Sum.inl i) (Sum.inr (Sum.inr j)) := by
        rw [← Finset.sum_add_distrib]; exact Finset.sum_congr rfl fun i _ ↦ by ring
      have h4 := hc4 j
      simp only [supplyNode_def, portNode_def, demandNode_def] at h4
      linarith [hite, hcomb, h4]
    · rcases u with i | (p | d₁) <;> rcases w with i' | (p' | j)
      · exact le_rfl
      · exact le_rfl
      · exact mul_nonneg (hα i).1 (hc6 _ _)
      · exact le_rfl
      · exact le_rfl
      · refine add_nonneg (hc6 _ _) ?_
        split_ifs
        · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hα i).2.1) (hc6 _ _)
        · exact le_rfl
      · exact le_rfl
      · exact le_rfl
      · exact le_rfl
    · refine add_nonneg (hc7 p) ?_
      split_ifs
      · exact Finset.sum_nonneg fun i _ ↦ mul_nonneg (sub_nonneg.mpr (hα i).2.1) (hc5 i)
      · exact le_rfl
  refine (sub_le_sub_right (periodRecourseValue_le_of_feasible P hf') _).trans ?_
  rw [← heq₁, periodSubproblemObj_def, periodSubproblemObj_def]
  let Cp := ∑ i' : Supply, |P.prodCost i' t|
  let Ci := ∑ p' : Port, |P.importCost p' t|
  let Ct := ∑ j' : Demand, ((∑ i' : Supply, |P.transCost (supplyNode i') (demandNode j') t|) +
    (∑ p' : Port, |P.transCost (portNode p') (demandNode j') t|))
  have hdh_nn : ∀ i, 0 ≤ (1 - α i) * h₁ i := fun i ↦
    mul_nonneg (sub_nonneg.mpr (hα i).2.1) (hc5 i)
  have hp_d : (∑ i : Supply, P.prodCost i t * h' i) - (∑ i : Supply, P.prodCost i t * h₁ i) ≤
      Cp * ∑ i : Supply, (1 - α i) * h₁ i := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have heq : P.prodCost i t * h' i - P.prodCost i t * h₁ i =
        (-P.prodCost i t) * ((1 - α i) * h₁ i) := by dsimp [h']; ring
    rw [heq]
    have hle_cp : |P.prodCost i t| ≤ Cp :=
      Finset.single_le_sum (fun x _ ↦ abs_nonneg (P.prodCost x t)) (Finset.mem_univ i)
    exact (mul_le_mul_of_nonneg_right (neg_le_abs _) (hdh_nn i)).trans
      (mul_le_mul_of_nonneg_right hle_cp (hdh_nn i))
  have hi_d : (∑ p : Port, P.importCost p t * v' p) - (∑ p : Port, P.importCost p t * v₁ p) ≤
      Ci * ∑ i : Supply, (1 - α i) * h₁ i := by
    have heq : (∑ p : Port, P.importCost p t * v' p) - (∑ p : Port, P.importCost p t * v₁ p) =
        P.importCost p₀ t * ∑ i : Supply, (1 - α i) * h₁ i := by
      rw [← Finset.sum_sub_distrib]
      have hterm : ∀ p : Port, P.importCost p t * v' p - P.importCost p t * v₁ p =
          if p = p₀ then P.importCost p₀ t * ∑ i : Supply, (1 - α i) * h₁ i else 0 := fun p ↦ by
        dsimp [v']
        split_ifs with hp
        · subst hp; ring
        · ring
      simp [hterm]
    rw [heq]
    have hnn : 0 ≤ ∑ i : Supply, (1 - α i) * h₁ i := Finset.sum_nonneg fun i _ ↦ hdh_nn i
    have hle_ci : |P.importCost p₀ t| ≤ Ci :=
      Finset.single_le_sum (fun x _ ↦ abs_nonneg (P.importCost x t)) (Finset.mem_univ p₀)
    exact (mul_le_mul_of_nonneg_right (le_abs_self _) hnn).trans
      (mul_le_mul_of_nonneg_right hle_ci hnn)
  have ht_d :
      (∑ j : Demand, (((∑ i : Supply, P.transCost (supplyNode i) (demandNode j) t *
          z' (supplyNode i) (demandNode j)) +
        (∑ p : Port, P.transCost (portNode p) (demandNode j) t *
          z' (portNode p) (demandNode j))) - P.revenue j t * ξt j)) -
      (∑ j : Demand, (((∑ i : Supply, P.transCost (supplyNode i) (demandNode j) t *
          z₁ (supplyNode i) (demandNode j)) +
        (∑ p : Port, P.transCost (portNode p) (demandNode j) t *
          z₁ (portNode p) (demandNode j))) - P.revenue j t * ξt j)) ≤
      (2 * Ct) * ∑ i : Supply, (1 - α i) * h₁ i := by
    rw [← Finset.sum_sub_distrib]
    have hj : ∀ j : Demand,
        (((∑ i : Supply, P.transCost (supplyNode i) (demandNode j) t *
            z' (supplyNode i) (demandNode j)) +
          (∑ p : Port, P.transCost (portNode p) (demandNode j) t *
            z' (portNode p) (demandNode j))) - P.revenue j t * ξt j) -
        (((∑ i : Supply, P.transCost (supplyNode i) (demandNode j) t *
            z₁ (supplyNode i) (demandNode j)) +
          (∑ p : Port, P.transCost (portNode p) (demandNode j) t *
            z₁ (portNode p) (demandNode j))) - P.revenue j t * ξt j) ≤
        ∑ i : Supply, (2 * Ct) * ((1 - α i) * z₁ (supplyNode i) (demandNode j)) := by
      intro j
      have hp_eq : (∑ p : Port, P.transCost (portNode p) (demandNode j) t *
            z' (portNode p) (demandNode j)) -
          (∑ p : Port, P.transCost (portNode p) (demandNode j) t *
            z₁ (portNode p) (demandNode j)) =
          ∑ i : Supply, P.transCost (portNode p₀) (demandNode j) t *
            ((1 - α i) * z₁ (supplyNode i) (demandNode j)) := by
        rw [← Finset.sum_sub_distrib]
        have hpt : ∀ p : Port, P.transCost (portNode p) (demandNode j) t *
              z' (portNode p) (demandNode j) -
            P.transCost (portNode p) (demandNode j) t * z₁ (portNode p) (demandNode j) =
            if p = p₀ then P.transCost (portNode p₀) (demandNode j) t *
              ∑ i : Supply, (1 - α i) * z₁ (supplyNode i) (demandNode j) else 0 := fun p ↦ by
          simp only [z', portNode_def, demandNode_def, supplyNode_def]
          split_ifs with hp
          · subst hp; ring
          · ring
        simp [hpt, Finset.mul_sum]
      have hs_eq : (∑ i : Supply, P.transCost (supplyNode i) (demandNode j) t *
            z' (supplyNode i) (demandNode j)) -
          (∑ i : Supply, P.transCost (supplyNode i) (demandNode j) t *
            z₁ (supplyNode i) (demandNode j)) =
          ∑ i : Supply, (-P.transCost (supplyNode i) (demandNode j) t) *
            ((1 - α i) * z₁ (supplyNode i) (demandNode j)) := by
        rw [← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by
          simp only [z', supplyNode_def, demandNode_def]; ring
      have hsub_eq :
          (((∑ i : Supply, P.transCost (supplyNode i) (demandNode j) t *
              z' (supplyNode i) (demandNode j)) +
            (∑ p : Port, P.transCost (portNode p) (demandNode j) t *
              z' (portNode p) (demandNode j))) - P.revenue j t * ξt j) -
          (((∑ i : Supply, P.transCost (supplyNode i) (demandNode j) t *
              z₁ (supplyNode i) (demandNode j)) +
            (∑ p : Port, P.transCost (portNode p) (demandNode j) t *
              z₁ (portNode p) (demandNode j))) - P.revenue j t * ξt j) =
          ∑ i : Supply, (P.transCost (portNode p₀) (demandNode j) t -
            P.transCost (supplyNode i) (demandNode j) t) *
            ((1 - α i) * z₁ (supplyNode i) (demandNode j)) := by
        have hlin : ∀ a b c a' b' : ℝ, (a + b - c) - (a' + b' - c) = (a - a') + (b - b') :=
          fun _ _ _ _ _ ↦ by ring
        rw [hlin, hs_eq, hp_eq, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ ↦ by ring
      rw [hsub_eq]
      refine Finset.sum_le_sum fun i _ ↦ mul_le_mul_of_nonneg_right ?_
        (mul_nonneg (sub_nonneg.mpr (hα i).2.1) (hc6 _ _))
      linarith [le_abs_self (P.transCost (portNode p₀) (demandNode j) t),
        neg_le_abs (P.transCost (supplyNode i) (demandNode j) t),
        (trans_abs_le_sum P t j).2 p₀, (trans_abs_le_sum P t j).1 i]
    refine (Finset.sum_le_sum fun j _ ↦ hj j).trans_eq ?_
    rw [Finset.sum_comm]
    calc ∑ x : Supply, ∑ y : Demand, (2 * Ct) * ((1 - α x) * z₁ (supplyNode x) (demandNode y))
        = ∑ x : Supply, (2 * Ct) * ((1 - α x) * h₁ x) := by
          refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [← Finset.mul_sum, ← Finset.mul_sum, ← hc2 i]
      _ = (2 * Ct) * ∑ i : Supply, (1 - α i) * h₁ i := by rw [← Finset.mul_sum]
  have hC_nn : 0 ≤ Cp + Ci + 2 * Ct := by
    have h1 : 0 ≤ Cp := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h2 : 0 ≤ Ci := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    have h3 : 0 ≤ Ct := Finset.sum_nonneg fun _ _ ↦ add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    linarith
  have hLip_ge : Cp + Ci + 2 * Ct ≤ periodLipConst P t := by
    have : 0 ≤ ∑ j' : Demand, |P.revenue j' t| := Finset.sum_nonneg fun _ _ ↦ abs_nonneg _
    dsimp [periodLipConst, Cp, Ci, Ct]; linarith
  calc _ ≤ (Cp + Ci + 2 * Ct) * ∑ i : Supply, (1 - α i) * h₁ i := by linarith [hp_d, hi_d, ht_d]
    _ ≤ (Cp + Ci + 2 * Ct) * ∑ i : Supply, |cumCapacity y₁ i t - cumCapacity y₂ i t| :=
        mul_le_mul_of_nonneg_left (Finset.sum_le_sum fun i _ ↦ (hα i).2.2.2) hC_nn
    _ ≤ periodLipConst P t * ∑ i : Supply, |cumCapacity y₁ i t - cumCapacity y₂ i t| :=
        mul_le_mul_of_nonneg_right hLip_ge (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

private lemma periodRecourseValue_sub_le_of_xi {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (t : Fin T)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t', 0 ≤ y i t')
    {ξt₁ ξt₂ : Demand → ℝ} (hξ₁ : ∀ j, 0 ≤ ξt₁ j) (hξ₂ : ∀ j, 0 ≤ ξt₂ j) :
    periodRecourseValue P y ξt₂ t - periodRecourseValue P y ξt₁ t ≤
      periodLipConst P t * ∑ j : Demand, |ξt₁ j - ξt₂ j| := by
  classical
  let p₀ : Port := Classical.arbitrary Port
  obtain ⟨h₁, z₁, v₁, hf₁, heq₁⟩ :=
    exists_feasible_periodRecourseValue_eq P hy t hξ₁
  rcases isPeriodSubproblemFeasible_iff.mp hf₁ with ⟨hc1, hc2, hc3, hc4, _, hc6, _⟩
  let β : Demand → ℝ := fun j ↦ if ξt₁ j ≤ ξt₂ j then 1 else ξt₂ j / ξt₁ j
  let δ : Demand → ℝ := fun j ↦ if ξt₁ j ≤ ξt₂ j then ξt₂ j - ξt₁ j else 0
  have hβδ : ∀ j, 0 ≤ β j ∧ β j ≤ 1 ∧ 0 ≤ δ j ∧
      β j * ξt₁ j + δ j = ξt₂ j ∧ (1 - β j) * ξt₁ j + δ j = |ξt₁ j - ξt₂ j| := by
    intro j; dsimp [β, δ]; split_ifs with hle
    · refine ⟨zero_le_one, le_rfl, sub_nonneg.mpr hle, by ring, ?_⟩
      rw [abs_of_nonpos (sub_nonpos.mpr hle)]; ring
    · push Not at hle
      have hp : 0 < ξt₁ j := (hξ₂ j).trans_lt hle
      have hm : ξt₂ j / ξt₁ j * ξt₁ j = ξt₂ j := div_mul_cancel₀ _ hp.ne'
      refine ⟨div_nonneg (hξ₂ j) hp.le, div_le_one_of_le₀ hle.le hp.le, le_rfl, by linarith, ?_⟩
      rw [abs_of_pos (sub_pos.mpr hle)]; linarith
  let h' : Supply → ℝ := fun i ↦ ∑ j : Demand, β j * z₁ (supplyNode i) (demandNode j)
  let z' : NetworkNode Supply Port Demand → NetworkNode Supply Port Demand → ℝ :=
    fun u w ↦ match u, w with
      | Sum.inl i, Sum.inr (Sum.inr j) => β j * z₁ (supplyNode i) (demandNode j)
      | Sum.inr (Sum.inl p), Sum.inr (Sum.inr j) =>
          β j * z₁ (portNode p) (demandNode j) + if p = p₀ then δ j else 0
      | _, _ => 0
  let v' : Port → ℝ := fun p ↦
    (∑ j : Demand, β j * z₁ (portNode p) (demandNode j)) + if p = p₀ then ∑ j : Demand, δ j else 0
  have hf' : IsPeriodSubproblemFeasible y t ξt₂ h' z' v' := by
    refine isPeriodSubproblemFeasible_iff.mpr ⟨fun i ↦ (Finset.sum_le_sum fun j _ ↦
      mul_le_of_le_one_left (hc6 _ _) (hβδ j).2.1).trans ((hc2 i).symm.le.trans (hc1 i)),
      fun _ ↦ by simp [h', z', supplyNode_def, demandNode_def],
      fun p ↦ by
        simp only [v', z', portNode_def, demandNode_def]
        split_ifs <;> simp [Finset.sum_add_distrib],
      fun j ↦ ?_, fun i ↦ Finset.sum_nonneg fun j _ ↦ mul_nonneg (hβδ j).1 (hc6 _ _),
      fun u w ↦ ?_, fun p ↦ ?_⟩
    · simp only [z', supplyNode_def, portNode_def, demandNode_def]
      rw [Finset.sum_add_distrib]
      have hite : (∑ p : Port, if p = p₀ then δ j else 0) = δ j := by simp
      have h4 := hc4 j
      simp only [supplyNode_def, portNode_def, demandNode_def] at h4
      rw [hite, ← Finset.mul_sum, ← Finset.mul_sum]
      calc β j * ∑ i : Supply, z₁ (Sum.inl i) (Sum.inr (Sum.inr j)) +
            (β j * ∑ p : Port, z₁ (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inr j)) + δ j)
          = β j * (∑ i : Supply, z₁ (Sum.inl i) (Sum.inr (Sum.inr j)) +
              ∑ p : Port, z₁ (Sum.inr (Sum.inl p)) (Sum.inr (Sum.inr j))) + δ j := by ring
        _ = β j * ξt₁ j + δ j := by rw [h4]
        _ = ξt₂ j := (hβδ j).2.2.2.1
    · rcases u with i | (p | d₁) <;> rcases w with i' | (p' | j)
      · exact le_rfl
      · exact le_rfl
      · exact mul_nonneg (hβδ j).1 (hc6 _ _)
      · exact le_rfl
      · exact le_rfl
      · refine add_nonneg (mul_nonneg (hβδ j).1 (hc6 _ _)) ?_
        split_ifs
        · exact (hβδ j).2.2.1
        · exact le_rfl
      · exact le_rfl
      · exact le_rfl
      · exact le_rfl
    · refine add_nonneg (Finset.sum_nonneg fun j _ ↦ mul_nonneg (hβδ j).1 (hc6 _ _)) ?_
      split_ifs
      · exact Finset.sum_nonneg fun j _ ↦ (hβδ j).2.2.1
      · exact le_rfl
  refine (sub_le_sub_right (periodRecourseValue_le_of_feasible P hf') _).trans ?_
  rw [← heq₁, periodSubproblemObj_def, periodSubproblemObj_def]
  let Cp := ∑ i' : Supply, |P.prodCost i' t|
  let Ci := ∑ p' : Port, |P.importCost p' t|
  let Ct := ∑ j' : Demand, ((∑ i' : Supply, |P.transCost (supplyNode i') (demandNode j') t|) +
    (∑ p' : Port, |P.transCost (portNode p') (demandNode j') t|))
  let Cr := ∑ j' : Demand, |P.revenue j' t|
  have hp_d : (∑ i : Supply, P.prodCost i t * h' i) - (∑ i : Supply, P.prodCost i t * h₁ i) ≤
      Cp * ∑ j : Demand, |ξt₁ j - ξt₂ j| := by
    rw [← Finset.sum_sub_distrib]
    have h1 : (∑ i : Supply, (P.prodCost i t * h' i - P.prodCost i t * h₁ i)) ≤
        ∑ i : Supply, ∑ j : Demand, Cp * ((1 - β j) * z₁ (supplyNode i) (demandNode j)) := by
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have heq : P.prodCost i t * h' i - P.prodCost i t * h₁ i =
          ∑ j : Demand, (-P.prodCost i t) * ((1 - β j) * z₁ (supplyNode i) (demandNode j)) := by
        dsimp [h']; rw [hc2 i, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
        exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [heq]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hnn := mul_nonneg (sub_nonneg.mpr (hβδ j).2.1) (hc6 (supplyNode i) (demandNode j))
      have hle_cp : |P.prodCost i t| ≤ Cp :=
        Finset.single_le_sum (fun x _ ↦ abs_nonneg (P.prodCost x t)) (Finset.mem_univ i)
      exact (mul_le_mul_of_nonneg_right (neg_le_abs _) hnn).trans
        (mul_le_mul_of_nonneg_right hle_cp hnn)
    refine h1.trans ?_
    rw [Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    rw [← Finset.mul_sum, ← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    have hzS : (∑ i : Supply, z₁ (supplyNode i) (demandNode j)) ≤ ξt₁ j := by
      rw [← hc4 j]; exact le_add_of_nonneg_right (Finset.sum_nonneg fun _ _ ↦ hc6 _ _)
    linarith [mul_le_mul_of_nonneg_left hzS (sub_nonneg.mpr (hβδ j).2.1),
      (hβδ j).2.2.1, (hβδ j).2.2.2.2]
  have hi_d : (∑ p : Port, P.importCost p t * v' p) - (∑ p : Port, P.importCost p t * v₁ p) ≤
      Ci * ∑ j : Demand, |ξt₁ j - ξt₂ j| := by
    have hsplit : (∑ p : Port, P.importCost p t * v' p) - (∑ p : Port, P.importCost p t * v₁ p) =
        (∑ p : Port, ∑ j : Demand, (-P.importCost p t) *
          ((1 - β j) * z₁ (portNode p) (demandNode j))) +
          P.importCost p₀ t * ∑ j : Demand, δ j := by
      rw [← Finset.sum_sub_distrib]
      have hp_eq : ∀ p : Port, P.importCost p t * v' p - P.importCost p t * v₁ p =
          (∑ j : Demand, (-P.importCost p t) * ((1 - β j) * z₁ (portNode p) (demandNode j))) +
            if p = p₀ then P.importCost p₀ t * ∑ j : Demand, δ j else 0 := fun p ↦ by
        dsimp [v']; rw [hc3 p, mul_add, Finset.mul_sum, Finset.mul_sum, add_sub_right_comm,
          ← Finset.sum_sub_distrib]
        congr 1
        · exact Finset.sum_congr rfl fun j _ ↦ by ring
        · split_ifs with hp
          · subst hp; rfl
          · ring
      simp_rw [hp_eq]; rw [Finset.sum_add_distrib]; simp
    rw [hsplit]
    have hs1 : (∑ p : Port, ∑ j : Demand, (-P.importCost p t) *
          ((1 - β j) * z₁ (portNode p) (demandNode j))) ≤
        ∑ j : Demand, Ci * ((1 - β j) * ξt₁ j) := by
      have ha : (∑ p : Port, ∑ j : Demand, (-P.importCost p t) *
            ((1 - β j) * z₁ (portNode p) (demandNode j))) ≤
          ∑ p : Port, ∑ j : Demand, Ci * ((1 - β j) * z₁ (portNode p) (demandNode j)) := by
        refine Finset.sum_le_sum fun p _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hnn := mul_nonneg (sub_nonneg.mpr (hβδ j).2.1) (hc6 (portNode p) (demandNode j))
        have hle_ci : |P.importCost p t| ≤ Ci :=
          Finset.single_le_sum (fun x _ ↦ abs_nonneg (P.importCost x t)) (Finset.mem_univ p)
        exact (mul_le_mul_of_nonneg_right (neg_le_abs _) hnn).trans
          (mul_le_mul_of_nonneg_right hle_ci hnn)
      refine ha.trans ?_
      rw [Finset.sum_comm]
      refine Finset.sum_le_sum fun j _ ↦ ?_
      rw [← Finset.mul_sum, ← Finset.mul_sum]
      refine mul_le_mul_of_nonneg_left ?_ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
      have hzP : (∑ p : Port, z₁ (portNode p) (demandNode j)) ≤ ξt₁ j := by
        rw [← hc4 j]; exact le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ ↦ hc6 _ _)
      exact mul_le_mul_of_nonneg_left hzP (sub_nonneg.mpr (hβδ j).2.1)
    have hs2 : P.importCost p₀ t * (∑ j : Demand, δ j) ≤ ∑ j : Demand, Ci * δ j := by
      have hδ_nn : 0 ≤ ∑ j : Demand, δ j := Finset.sum_nonneg fun j _ ↦ (hβδ j).2.2.1
      have hle_ci : |P.importCost p₀ t| ≤ Ci :=
        Finset.single_le_sum (fun x _ ↦ abs_nonneg (P.importCost x t)) (Finset.mem_univ p₀)
      rw [← Finset.mul_sum]
      exact (mul_le_mul_of_nonneg_right (le_abs_self _) hδ_nn).trans
        (mul_le_mul_of_nonneg_right hle_ci hδ_nn)
    refine (add_le_add hs1 hs2).trans_eq ?_
    rw [← Finset.sum_add_distrib, Finset.mul_sum]
    exact Finset.sum_congr rfl fun j _ ↦ by rw [← mul_add, (hβδ j).2.2.2.2]
  have htr_d :
      (∑ j : Demand, (((∑ i : Supply, P.transCost (supplyNode i) (demandNode j) t *
          z' (supplyNode i) (demandNode j)) +
        (∑ p : Port, P.transCost (portNode p) (demandNode j) t *
          z' (portNode p) (demandNode j))) - P.revenue j t * ξt₂ j)) -
      (∑ j : Demand, (((∑ i : Supply, P.transCost (supplyNode i) (demandNode j) t *
          z₁ (supplyNode i) (demandNode j)) +
        (∑ p : Port, P.transCost (portNode p) (demandNode j) t *
          z₁ (portNode p) (demandNode j))) - P.revenue j t * ξt₁ j)) ≤
      (Ct + Cr) * ∑ j : Demand, |ξt₁ j - ξt₂ j| := by
    rw [← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_le_sum fun j _ ↦ ?_
    have hs_d : (∑ i : Supply, P.transCost (supplyNode i) (demandNode j) t *
          z' (supplyNode i) (demandNode j)) -
        (∑ i : Supply, P.transCost (supplyNode i) (demandNode j) t *
          z₁ (supplyNode i) (demandNode j)) ≤
        Ct * ((1 - β j) * ∑ i : Supply, z₁ (supplyNode i) (demandNode j)) := by
      rw [← Finset.sum_sub_distrib, Finset.mul_sum, Finset.mul_sum]
      refine Finset.sum_le_sum fun i _ ↦ ?_
      have heq : P.transCost (supplyNode i) (demandNode j) t * z' (supplyNode i) (demandNode j) -
          P.transCost (supplyNode i) (demandNode j) t * z₁ (supplyNode i) (demandNode j) =
          (-P.transCost (supplyNode i) (demandNode j) t) *
            ((1 - β j) * z₁ (supplyNode i) (demandNode j)) := by
        simp only [z', supplyNode_def, demandNode_def]; ring
      rw [heq]
      have hnn := mul_nonneg (sub_nonneg.mpr (hβδ j).2.1) (hc6 (supplyNode i) (demandNode j))
      exact (mul_le_mul_of_nonneg_right (neg_le_abs _) hnn).trans
        (mul_le_mul_of_nonneg_right ((trans_abs_le_sum P t j).1 i) hnn)
    have hp_d' : (∑ p : Port, P.transCost (portNode p) (demandNode j) t *
          z' (portNode p) (demandNode j)) -
        (∑ p : Port, P.transCost (portNode p) (demandNode j) t *
          z₁ (portNode p) (demandNode j)) ≤
        Ct * ((1 - β j) * ∑ p : Port, z₁ (portNode p) (demandNode j)) + Ct * δ j := by
      have hp_eq : (∑ p : Port, P.transCost (portNode p) (demandNode j) t *
            z' (portNode p) (demandNode j)) -
          (∑ p : Port, P.transCost (portNode p) (demandNode j) t *
            z₁ (portNode p) (demandNode j)) =
          (∑ p : Port, (-P.transCost (portNode p) (demandNode j) t) *
            ((1 - β j) * z₁ (portNode p) (demandNode j))) +
            P.transCost (portNode p₀) (demandNode j) t * δ j := by
        rw [← Finset.sum_sub_distrib]
        have hpt : ∀ p : Port, P.transCost (portNode p) (demandNode j) t *
              z' (portNode p) (demandNode j) -
            P.transCost (portNode p) (demandNode j) t * z₁ (portNode p) (demandNode j) =
            (-P.transCost (portNode p) (demandNode j) t) *
              ((1 - β j) * z₁ (portNode p) (demandNode j)) +
              if p = p₀ then P.transCost (portNode p₀) (demandNode j) t * δ j else 0 := fun p ↦ by
          simp only [z', portNode_def, demandNode_def]
          split_ifs with hp
          · subst hp; ring
          · ring
        simp_rw [hpt]; rw [Finset.sum_add_distrib]; simp
      rw [hp_eq]
      refine add_le_add ?_ ?_
      · rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_le_sum fun p _ ↦ ?_
        have hnn := mul_nonneg (sub_nonneg.mpr (hβδ j).2.1) (hc6 (portNode p) (demandNode j))
        exact (mul_le_mul_of_nonneg_right (neg_le_abs _) hnn).trans
          (mul_le_mul_of_nonneg_right ((trans_abs_le_sum P t j).2 p) hnn)
      · exact (mul_le_mul_of_nonneg_right (le_abs_self _) (hβδ j).2.2.1).trans
          (mul_le_mul_of_nonneg_right ((trans_abs_le_sum P t j).2 p₀) (hβδ j).2.2.1)
    have hrev_d : P.revenue j t * ξt₁ j - P.revenue j t * ξt₂ j ≤ Cr * |ξt₁ j - ξt₂ j| := by
      have heq : P.revenue j t * ξt₁ j - P.revenue j t * ξt₂ j = P.revenue j t * (ξt₁ j - ξt₂ j) :=
        by ring
      rw [heq]
      have h1 : P.revenue j t * (ξt₁ j - ξt₂ j) ≤ |P.revenue j t| * |ξt₁ j - ξt₂ j| := by
        rw [← abs_mul]; exact le_abs_self _
      exact h1.trans (mul_le_mul_of_nonneg_right
        (Finset.single_le_sum (fun k _ ↦ abs_nonneg (P.revenue k t)) (Finset.mem_univ j))
        (abs_nonneg _))
    have hsum_t : Ct * ((1 - β j) * ∑ i : Supply, z₁ (supplyNode i) (demandNode j)) +
        (Ct * ((1 - β j) * ∑ p : Port, z₁ (portNode p) (demandNode j)) + Ct * δ j) =
        Ct * |ξt₁ j - ξt₂ j| := by
      calc _ = Ct * ((1 - β j) * ((∑ i : Supply, z₁ (supplyNode i) (demandNode j)) +
              (∑ p : Port, z₁ (portNode p) (demandNode j))) + δ j) := by ring
        _ = Ct * ((1 - β j) * ξt₁ j + δ j) := by rw [hc4 j]
        _ = Ct * |ξt₁ j - ξt₂ j| := by rw [(hβδ j).2.2.2.2]
    linarith [hs_d, hp_d', hrev_d, hsum_t]
  have hLip_ge : Cp + Ci + Ct + Cr ≤ periodLipConst P t := by
    have hCt_nn : 0 ≤ Ct := Finset.sum_nonneg fun _ _ ↦ add_nonneg
      (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)
    dsimp [periodLipConst, Cp, Ci, Ct, Cr]; linarith
  exact (by linarith [hp_d, hi_d, htr_d] : _ ≤ (Cp + Ci + Ct + Cr) * _).trans
    (mul_le_mul_of_nonneg_right hLip_ge (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _))

/-- Global `ℓ₁`-Lipschitz inequality for `periodRecourseValue` on the nonnegative orthant. -/
theorem abs_periodRecourseValue_sub_le {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (t : Fin T)
    {y₁ y₂ : Supply → Fin T → ℝ} (hy₁ : ∀ i t', 0 ≤ y₁ i t') (hy₂ : ∀ i t', 0 ≤ y₂ i t')
    {ξt₁ ξt₂ : Demand → ℝ} (hξ₁ : ∀ j, 0 ≤ ξt₁ j) (hξ₂ : ∀ j, 0 ≤ ξt₂ j) :
    |periodRecourseValue P y₁ ξt₁ t - periodRecourseValue P y₂ ξt₂ t| ≤
      periodLipConst P t * ((∑ i : Supply, |cumCapacity y₁ i t - cumCapacity y₂ i t|) +
        (∑ j : Demand, |ξt₁ j - ξt₂ j|)) := by
  have half : ∀ (ya yb : Supply → Fin T → ℝ) (ξa ξb : Demand → ℝ),
      (∀ i t', 0 ≤ ya i t') → (∀ i t', 0 ≤ yb i t') → (∀ j, 0 ≤ ξa j) → (∀ j, 0 ≤ ξb j) →
      periodRecourseValue P yb ξb t - periodRecourseValue P ya ξa t ≤
        periodLipConst P t * ((∑ i : Supply, |cumCapacity ya i t - cumCapacity yb i t|) +
          (∑ j : Demand, |ξa j - ξb j|)) := fun ya yb ξa ξb hya hyb hξa hξb ↦ by
    linarith [periodRecourseValue_sub_le_of_y P t hya hyb hξa,
      periodRecourseValue_sub_le_of_xi P t hyb hξa hξb]
  rw [abs_sub_le_iff]
  refine ⟨?_, half y₁ y₂ ξt₁ ξt₂ hy₁ hy₂ hξ₁ hξ₂⟩
  have hrev := half y₂ y₁ ξt₂ ξt₁ hy₂ hy₁ hξ₂ hξ₁
  have hsymY : (∑ i : Supply, |cumCapacity y₂ i t - cumCapacity y₁ i t|) =
      ∑ i : Supply, |cumCapacity y₁ i t - cumCapacity y₂ i t| :=
    Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _
  have hsymX : (∑ j : Demand, |ξt₂ j - ξt₁ j|) = ∑ j : Demand, |ξt₁ j - ξt₂ j| :=
    Finset.sum_congr rfl fun _ _ ↦ abs_sub_comm _ _
  rwa [hsymY, hsymX] at hrev

/-- Global `ℓ₁`-Lipschitz bound for `recourseValue` in `(y, ξ)` on the nonnegative orthant. -/
theorem exists_lipschitz_recourseValue_pair {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ {y₁ y₂ : Supply → Fin T → ℝ} {ξ₁ ξ₂ : Demand → Fin T → ℝ},
      (∀ i t, 0 ≤ y₁ i t) → (∀ i t, 0 ≤ y₂ i t) →
      (∀ j t, 0 ≤ ξ₁ j t) → (∀ j t, 0 ≤ ξ₂ j t) →
      |recourseValue P y₁ ξ₁ - recourseValue P y₂ ξ₂| ≤
        L * ((∑ i : Supply, ∑ t : Fin T, |y₁ i t - y₂ i t|) +
          (∑ j : Demand, ∑ t : Fin T, |ξ₁ j t - ξ₂ j t|)) := by
  let L : ℝ := ∑ t : Fin T, periodLipConst P t
  refine ⟨L, Finset.sum_nonneg fun t _ ↦ periodLipConst_nonneg P t,
    fun {y₁ y₂ ξ₁ ξ₂} hy₁ hy₂ hξ₁ hξ₂ ↦ ?_⟩
  rw [recourseValue_eq_sum_periodRecourseValue P hy₁ hξ₁,
    recourseValue_eq_sum_periodRecourseValue P hy₂ hξ₂, ← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum fun t _ ↦
    abs_periodRecourseValue_sub_le P t hy₁ hy₂ (fun j ↦ hξ₁ j t) (fun j ↦ hξ₂ j t)).trans ?_)
  have hY : ∀ t : Fin T, (∑ i : Supply, |cumCapacity y₁ i t - cumCapacity y₂ i t|) ≤
      ∑ i : Supply, ∑ t' : Fin T, |y₁ i t' - y₂ i t'| := fun t ↦
    Finset.sum_le_sum fun i _ ↦ abs_cumCapacity_sub_le y₁ y₂ i t
  have hX : ∀ t : Fin T, (∑ j : Demand, |ξ₁ j t - ξ₂ j t|) ≤
      ∑ j : Demand, ∑ t' : Fin T, |ξ₁ j t' - ξ₂ j t'| := fun t ↦
    Finset.sum_le_sum fun j _ ↦
      Finset.single_le_sum (fun t' _ ↦ abs_nonneg (ξ₁ j t' - ξ₂ j t')) (Finset.mem_univ t)
  refine (Finset.sum_le_sum fun t _ ↦ mul_le_mul_of_nonneg_left
    (add_le_add (hY t) (hX t)) (periodLipConst_nonneg P t)).trans_eq ?_
  rw [← Finset.sum_mul]

/-- Joint continuity of `(y, ξt) ↦ periodRecourseValue P y ξt t` on the nonnegative orthant. -/
theorem continuousOn_periodRecourseValue {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (t : Fin T) :
    ContinuousOn (fun p : (Supply → Fin T → ℝ) × (Demand → ℝ) ↦ periodRecourseValue P p.1 p.2 t)
      {p | (∀ i t', 0 ≤ p.1 i t') ∧ (∀ j, 0 ≤ p.2 j)} := by
  rw [Metric.continuousOn_iff]
  rintro ⟨y₁, ξt₁⟩ ⟨hy₁, hξ₁⟩ ε hε
  let N : ℝ := (Fintype.card Supply : ℝ) * (T : ℝ) + (Fintype.card Demand : ℝ)
  let K : ℝ := periodLipConst P t * N + 1
  have hN_nn : 0 ≤ N := add_nonneg (mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)
  have hK : 0 < K := add_pos_of_nonneg_of_pos (mul_nonneg (periodLipConst_nonneg P t) hN_nn)
    zero_lt_one
  refine ⟨ε / K, div_pos hε hK, fun ⟨y₂, ξt₂⟩ ⟨hy₂, hξ₂⟩ hdist ↦ ?_⟩
  rw [Real.dist_eq]
  have hy_c : ∀ i t', |y₁ i t' - y₂ i t'| ≤ dist (y₂, ξt₂) (y₁, ξt₁) := fun i t' ↦ by
    rw [abs_sub_comm, ← Real.dist_eq]
    exact ((dist_le_pi_dist (y₂ i) (y₁ i) t').trans (dist_le_pi_dist y₂ y₁ i)).trans
      (le_max_left _ _)
  have hx_c : ∀ j, |ξt₁ j - ξt₂ j| ≤ dist (y₂, ξt₂) (y₁, ξt₁) := fun j ↦ by
    rw [abs_sub_comm, ← Real.dist_eq]
    exact (dist_le_pi_dist ξt₂ ξt₁ j).trans (le_max_right _ _)
  have hsum_le : (∑ i : Supply, |cumCapacity y₁ i t - cumCapacity y₂ i t|) +
      (∑ j : Demand, |ξt₁ j - ξt₂ j|) ≤ N * dist (y₂, ξt₂) (y₁, ξt₁) := by
    have hs1 : (∑ i : Supply, |cumCapacity y₁ i t - cumCapacity y₂ i t|) ≤
        ((Fintype.card Supply : ℝ) * (T : ℝ)) * dist (y₂, ξt₂) (y₁, ξt₁) := by
      refine (Finset.sum_le_sum fun i _ ↦ (abs_cumCapacity_sub_le y₁ y₂ i t).trans
        (Finset.sum_le_sum fun t' _ ↦ hy_c i t')).trans_eq ?_
      simp [mul_assoc]
    have hs2 : (∑ j : Demand, |ξt₁ j - ξt₂ j|) ≤
        (Fintype.card Demand : ℝ) * dist (y₂, ξt₂) (y₁, ξt₁) := by
      refine (Finset.sum_le_sum fun j _ ↦ hx_c j).trans_eq ?_; simp
    dsimp [N]; linarith
  have h1 : |periodRecourseValue P y₂ ξt₂ t - periodRecourseValue P y₁ ξt₁ t| ≤
      periodLipConst P t * (N * dist (y₂, ξt₂) (y₁, ξt₁)) := by
    rw [abs_sub_comm]
    exact (abs_periodRecourseValue_sub_le P t hy₁ hy₂ hξ₁ hξ₂).trans
      (mul_le_mul_of_nonneg_left hsum_le (periodLipConst_nonneg P t))
  have hd_nn : 0 ≤ dist (y₂, ξt₂) (y₁, ξt₁) := dist_nonneg
  have h2 : periodLipConst P t * (N * dist (y₂, ξt₂) (y₁, ξt₁)) ≤
      K * dist (y₂, ξt₂) (y₁, ξt₁) := by
    have : periodLipConst P t * (N * dist (y₂, ξt₂) (y₁, ξt₁)) =
        (periodLipConst P t * N) * dist (y₂, ξt₂) (y₁, ξt₁) := by ring
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ hd_nn
    dsimp [K]; linarith
  have h3 : K * dist (y₂, ξt₂) (y₁, ξt₁) < K * (ε / K) := mul_lt_mul_of_pos_left hdist hK
  have h4 : K * (ε / K) = ε := mul_div_cancel₀ ε hK.ne'
  linarith

/-- Joint continuity of `(y, ξ) ↦ recourseValue P y ξ` on the nonnegative orthant. -/
theorem continuousOn_recourseValue_pair {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) :
    ContinuousOn (fun p : (Supply → Fin T → ℝ) × (Demand → Fin T → ℝ) ↦ recourseValue P p.1 p.2)
      {p | (∀ i t, 0 ≤ p.1 i t) ∧ (∀ j t, 0 ≤ p.2 j t)} := by
  obtain ⟨L, hL_nn, hLip⟩ := exists_lipschitz_recourseValue_pair P
  rw [Metric.continuousOn_iff]
  rintro ⟨y₁, ξ₁⟩ ⟨hy₁, hξ₁⟩ ε hε
  let M : ℝ := ((Fintype.card Supply : ℝ) + (Fintype.card Demand : ℝ)) * (T : ℝ)
  let K : ℝ := L * M + 1
  have hM_nn : 0 ≤ M := mul_nonneg (add_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))
    (Nat.cast_nonneg _)
  have hK : 0 < K := add_pos_of_nonneg_of_pos (mul_nonneg hL_nn hM_nn) zero_lt_one
  refine ⟨ε / K, div_pos hε hK, fun ⟨y₂, ξ₂⟩ ⟨hy₂, hξ₂⟩ hdist ↦ ?_⟩
  rw [Real.dist_eq]
  have hy_c : ∀ i t, |y₂ i t - y₁ i t| ≤ dist (y₂, ξ₂) (y₁, ξ₁) := fun i t ↦ by
    rw [← Real.dist_eq]
    exact ((dist_le_pi_dist (y₂ i) (y₁ i) t).trans (dist_le_pi_dist y₂ y₁ i)).trans
      (le_max_left _ _)
  have hx_c : ∀ j t, |ξ₂ j t - ξ₁ j t| ≤ dist (y₂, ξ₂) (y₁, ξ₁) := fun j t ↦ by
    rw [← Real.dist_eq]
    exact ((dist_le_pi_dist (ξ₂ j) (ξ₁ j) t).trans (dist_le_pi_dist ξ₂ ξ₁ j)).trans
      (le_max_right _ _)
  have hsum_le : (∑ i : Supply, ∑ t : Fin T, |y₂ i t - y₁ i t|) +
      (∑ j : Demand, ∑ t : Fin T, |ξ₂ j t - ξ₁ j t|) ≤ M * dist (y₂, ξ₂) (y₁, ξ₁) := by
    have hs1 : (∑ i : Supply, ∑ t : Fin T, |y₂ i t - y₁ i t|) ≤
        ((Fintype.card Supply : ℝ) * (T : ℝ)) * dist (y₂, ξ₂) (y₁, ξ₁) := by
      refine (Finset.sum_le_sum fun i _ ↦ Finset.sum_le_sum fun t _ ↦ hy_c i t).trans_eq ?_
      simp [mul_assoc]
    have hs2 : (∑ j : Demand, ∑ t : Fin T, |ξ₂ j t - ξ₁ j t|) ≤
        ((Fintype.card Demand : ℝ) * (T : ℝ)) * dist (y₂, ξ₂) (y₁, ξ₁) := by
      refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun t _ ↦ hx_c j t).trans_eq ?_
      simp [mul_assoc]
    calc _ ≤ ((Fintype.card Supply : ℝ) * (T : ℝ)) * dist (y₂, ξ₂) (y₁, ξ₁) +
          ((Fintype.card Demand : ℝ) * (T : ℝ)) * dist (y₂, ξ₂) (y₁, ξ₁) := add_le_add hs1 hs2
      _ = M * dist (y₂, ξ₂) (y₁, ξ₁) := by dsimp [M]; ring
  have h1 : |recourseValue P y₂ ξ₂ - recourseValue P y₁ ξ₁| ≤
      L * (M * dist (y₂, ξ₂) (y₁, ξ₁)) :=
    (hLip hy₂ hy₁ hξ₂ hξ₁).trans (mul_le_mul_of_nonneg_left hsum_le hL_nn)
  have hd_nn : 0 ≤ dist (y₂, ξ₂) (y₁, ξ₁) := dist_nonneg
  have h2 : L * (M * dist (y₂, ξ₂) (y₁, ξ₁)) ≤ K * dist (y₂, ξ₂) (y₁, ξ₁) := by
    have : L * (M * dist (y₂, ξ₂) (y₁, ξ₁)) = (L * M) * dist (y₂, ξ₂) (y₁, ξ₁) := by ring
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ hd_nn
    dsimp [K]; linarith
  have h3 : K * dist (y₂, ξ₂) (y₁, ξ₁) < K * (ε / K) := mul_lt_mul_of_pos_left hdist hK
  have h4 : K * (ε / K) = ε := mul_div_cancel₀ ε hK.ne'
  linarith

/-- Continuity of `ξ ↦ recourseValue P y ξ` on the nonnegative demand orthant for `y ≥ 0`. -/
theorem continuousOn_recourseValue_xi {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t) :
    ContinuousOn (recourseValue P y) {ξ : Demand → Fin T → ℝ | ∀ j t, 0 ≤ ξ j t} := by
  obtain ⟨L, hL_nn, hLip⟩ := exists_lipschitz_recourseValue_pair P
  rw [Metric.continuousOn_iff]
  rintro ξ₁ hξ₁ ε hε
  let M : ℝ := (Fintype.card Demand : ℝ) * (T : ℝ)
  let K : ℝ := L * M + 1
  have hM_nn : 0 ≤ M := mul_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _)
  have hK : 0 < K := add_pos_of_nonneg_of_pos (mul_nonneg hL_nn hM_nn) zero_lt_one
  refine ⟨ε / K, div_pos hε hK, fun ξ₂ hξ₂ hdist ↦ ?_⟩
  rw [Real.dist_eq]
  have hx_c : ∀ j t, |ξ₂ j t - ξ₁ j t| ≤ dist ξ₂ ξ₁ := fun j t ↦ by
    rw [← Real.dist_eq]
    exact (dist_le_pi_dist (ξ₂ j) (ξ₁ j) t).trans (dist_le_pi_dist ξ₂ ξ₁ j)
  have hsum_le : (∑ i : Supply, ∑ t : Fin T, |y i t - y i t|) +
      (∑ j : Demand, ∑ t : Fin T, |ξ₂ j t - ξ₁ j t|) ≤ M * dist ξ₂ ξ₁ := by
    have hs1 : (∑ i : Supply, ∑ t : Fin T, |y i t - y i t|) = 0 := by simp
    have hs2 : (∑ j : Demand, ∑ t : Fin T, |ξ₂ j t - ξ₁ j t|) ≤ M * dist ξ₂ ξ₁ := by
      refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun t _ ↦ hx_c j t).trans_eq ?_
      simp [M, mul_assoc]
    linarith
  have h1 : |recourseValue P y ξ₂ - recourseValue P y ξ₁| ≤ L * (M * dist ξ₂ ξ₁) :=
    (hLip hy hy hξ₂ hξ₁).trans (mul_le_mul_of_nonneg_left hsum_le hL_nn)
  have hd_nn : 0 ≤ dist ξ₂ ξ₁ := dist_nonneg
  have h2 : L * (M * dist ξ₂ ξ₁) ≤ K * dist ξ₂ ξ₁ := by
    have : L * (M * dist ξ₂ ξ₁) = (L * M) * dist ξ₂ ξ₁ := by ring
    rw [this]
    refine mul_le_mul_of_nonneg_right ?_ hd_nn
    dsimp [K]; linarith
  have h3 : K * dist ξ₂ ξ₁ < K * (ε / K) := mul_lt_mul_of_pos_left hdist hK
  have h4 : K * (ε / K) = ε := mul_div_cancel₀ ε hK.ne'
  linarith

/-! ### 2. Demand Support, Moment Ambiguity Set, and Two-Stage DRO -/

/-- Box support set `S = {ξ | ∀ j t, P.demandLow j t ≤ ξ j t ≤ P.demandHigh j t}`. -/
def demandSupport {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) : Set (Demand → Fin T → ℝ) :=
  {ξ | ∀ j t, P.demandLow j t ≤ ξ j t ∧ ξ j t ≤ P.demandHigh j t}

lemma demandSupport_def {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) :
    demandSupport P = {ξ | ∀ j t, P.demandLow j t ≤ ξ j t ∧ ξ j t ≤ P.demandHigh j t} := by rfl

@[simp, grind =]
lemma mem_demandSupport_iff {Supply Port Demand : Type*} {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} {ξ : Demand → Fin T → ℝ} :
    ξ ∈ demandSupport P ↔ ∀ j t, P.demandLow j t ≤ ξ j t ∧ ξ j t ≤ P.demandHigh j t := .rfl

theorem demandSupport_eq_univ_pi {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) :
    demandSupport P =
      Set.pi Set.univ fun j ↦
        Set.pi Set.univ fun t ↦ Set.Icc (P.demandLow j t) (P.demandHigh j t) := by
  rw [demandSupport_def P]
  ext ξ; simp only [Set.mem_ofPred_eq, Set.mem_pi, Set.mem_univ, forall_true_left, Set.mem_Icc]

theorem demandSupport_nonempty {Supply Port Demand : Type*} {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T}
    (h : ∀ j t, P.demandLow j t ≤ P.demandHigh j t) : (demandSupport P).Nonempty :=
  ⟨P.demandLow, fun j t ↦ ⟨le_rfl, h j t⟩⟩

theorem isCompact_demandSupport {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) : IsCompact (demandSupport P) := by
  rw [demandSupport_eq_univ_pi P]
  exact isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc

theorem convex_demandSupport {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) : Convex ℝ (demandSupport P) := by
  rw [demandSupport_eq_univ_pi P]
  exact convex_pi fun _ _ ↦ convex_pi fun _ _ ↦ convex_Icc _ _

theorem isClosed_demandSupport {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) : IsClosed (demandSupport P) := by
  rw [demandSupport_eq_univ_pi P]
  exact isClosed_set_pi fun _ _ ↦ isClosed_set_pi fun _ _ ↦ isClosed_Icc

theorem measurableSet_demandSupport {Supply Port Demand : Type*} [Countable Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) : MeasurableSet (demandSupport P) := by
  rw [demandSupport_eq_univ_pi P]
  exact MeasurableSet.univ_pi fun _ ↦ MeasurableSet.univ_pi fun _ ↦ measurableSet_Icc

/-- Moment-based Borel probability ambiguity set supported on `demandSupport P`. -/
def ambiguitySet {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (m : Demand → Fin T → ℝ) : Set (Measure (Demand → Fin T → ℝ)) :=
  {μ | IsProbabilityMeasure μ ∧ μ (demandSupport P)ᶜ = 0 ∧
    ∀ j t, m j t - P.meanRadius j t ≤ (∫ ξ, ξ j t ∂μ) ∧
      (∫ ξ, ξ j t ∂μ) ≤ m j t + P.meanRadius j t}

lemma ambiguitySet_def {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (m : Demand → Fin T → ℝ) :
    ambiguitySet P m = {μ | IsProbabilityMeasure μ ∧ μ (demandSupport P)ᶜ = 0 ∧
      ∀ j t, m j t - P.meanRadius j t ≤ (∫ ξ, ξ j t ∂μ) ∧
        (∫ ξ, ξ j t ∂μ) ≤ m j t + P.meanRadius j t} := by rfl

@[simp, grind =]
lemma mem_ambiguitySet_iff {Supply Port Demand : Type*} {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} {m : Demand → Fin T → ℝ}
    {μ : Measure (Demand → Fin T → ℝ)} :
    μ ∈ ambiguitySet P m ↔ IsProbabilityMeasure μ ∧ μ (demandSupport P)ᶜ = 0 ∧
      ∀ j t, m j t - P.meanRadius j t ≤ (∫ ξ, ξ j t ∂μ) ∧
        (∫ ξ, ξ j t ∂μ) ≤ m j t + P.meanRadius j t := .rfl

theorem integrable_eval_of_support {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) {μ : Measure (Demand → Fin T → ℝ)}
    [IsFiniteMeasure μ] (hsupp : μ (demandSupport P)ᶜ = 0) (j : Demand) (t : Fin T) :
    Integrable (fun ξ : Demand → Fin T → ℝ ↦ ξ j t) μ := by
  have hmeas : Measurable (fun ξ : Demand → Fin T → ℝ ↦ ξ j t) :=
    (measurable_pi_apply t).comp (measurable_pi_apply j)
  refine Optimization.integrable_of_boundedOn_support hsupp hmeas.aestronglyMeasurable
    (C := max |P.demandLow j t| |P.demandHigh j t|) fun ξ hξ ↦ ?_
  obtain ⟨hlo, hhi⟩ := hξ j t
  rw [abs_le]
  refine ⟨?_, hhi.trans ((le_abs_self _).trans (le_max_right _ _))⟩
  have h1 : -P.demandLow j t ≤ |P.demandLow j t| := neg_le_abs _
  have h2 : |P.demandLow j t| ≤ max |P.demandLow j t| |P.demandHigh j t| := le_max_left _ _
  linarith

/-- Signed coordinate moment function for `Optimization.momentAmbiguitySet`. -/
def momentConstraintFn {Demand : Type*} {T : ℕ} :
    (Demand × Fin T) ⊕ (Demand × Fin T) → (Demand → Fin T → ℝ) → ℝ
  | Sum.inl p, ξ => ξ p.1 p.2
  | Sum.inr p, ξ => -ξ p.1 p.2

@[simp] lemma momentConstraintFn_inl {Demand : Type*} {T : ℕ} (p : Demand × Fin T)
    (ξ : Demand → Fin T → ℝ) : momentConstraintFn (Sum.inl p) ξ = ξ p.1 p.2 := by rfl

@[simp] lemma momentConstraintFn_inr {Demand : Type*} {T : ℕ} (p : Demand × Fin T)
    (ξ : Demand → Fin T → ℝ) : momentConstraintFn (Sum.inr p) ξ = -ξ p.1 p.2 := by rfl

/-- Right-hand-side vector for `Optimization.momentAmbiguitySet`. -/
def momentConstraintRHS {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (m : Demand → Fin T → ℝ) :
    (Demand × Fin T) ⊕ (Demand × Fin T) → ℝ
  | Sum.inl p => m p.1 p.2 + P.meanRadius p.1 p.2
  | Sum.inr p => -(m p.1 p.2 - P.meanRadius p.1 p.2)

@[simp] lemma momentConstraintRHS_inl {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (m : Demand → Fin T → ℝ)
    (p : Demand × Fin T) :
    momentConstraintRHS P m (Sum.inl p) = m p.1 p.2 + P.meanRadius p.1 p.2 := by rfl

@[simp] lemma momentConstraintRHS_inr {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (m : Demand → Fin T → ℝ)
    (p : Demand × Fin T) :
    momentConstraintRHS P m (Sum.inr p) = -(m p.1 p.2 - P.meanRadius p.1 p.2) := by rfl

/-- Exact bridge identifying `ambiguitySet P m` with `Optimization.momentAmbiguitySet`. -/
theorem ambiguitySet_eq_momentAmbiguitySet {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (m : Demand → Fin T → ℝ) :
    ambiguitySet P m =
      Optimization.momentAmbiguitySet (demandSupport P) momentConstraintFn
        (momentConstraintRHS P m) := by
  ext μ
  rw [mem_ambiguitySet_iff, Optimization.mem_momentAmbiguitySet_iff]
  constructor
  · rintro ⟨hprob, hsupp, hbds⟩
    refine ⟨hprob, hsupp, ?_, ?_⟩
    · rintro (⟨j, t⟩ | ⟨j, t⟩)
      · exact integrable_eval_of_support P hsupp j t
      · exact (integrable_eval_of_support P hsupp j t).neg
    · rintro (⟨j, t⟩ | ⟨j, t⟩)
      · exact (hbds j t).2
      · simp only [momentConstraintFn_inr, momentConstraintRHS_inr, integral_neg, neg_le_neg_iff]
        exact (hbds j t).1
  · rintro ⟨hprob, hsupp, _, hle⟩
    refine ⟨hprob, hsupp, fun j t ↦ ⟨?_, hle (Sum.inl (j, t))⟩⟩
    have hinr := hle (Sum.inr (j, t))
    simp only [momentConstraintFn_inr, momentConstraintRHS_inr, integral_neg, neg_le_neg_iff]
      at hinr
    exact hinr

/-- Characterization of when the Dirac measure at `ξ` belongs to `ambiguitySet P m`. -/
theorem dirac_mem_ambiguitySet_iff {Supply Port Demand : Type*} [Countable Demand] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} {m ξ : Demand → Fin T → ℝ} :
    Measure.dirac ξ ∈ ambiguitySet P m ↔
      ξ ∈ demandSupport P ∧
        ∀ j t, m j t - P.meanRadius j t ≤ ξ j t ∧ ξ j t ≤ m j t + P.meanRadius j t := by
  rw [ambiguitySet_eq_momentAmbiguitySet, Optimization.dirac_mem_momentAmbiguitySet_iff]
  refine and_congr_right fun _ ↦ ⟨fun h j t ↦ ?_, fun h k ↦ ?_⟩
  · have h1 := h (Sum.inl (j, t))
    have h2 := h (Sum.inr (j, t))
    simp only [momentConstraintFn_inl, momentConstraintRHS_inl] at h1
    simp only [momentConstraintFn_inr, momentConstraintRHS_inr, neg_le_neg_iff] at h2
    exact ⟨h2, h1⟩
  · rcases k with ⟨j, t⟩ | ⟨j, t⟩
    · exact (h j t).2
    · simp only [momentConstraintFn_inr, momentConstraintRHS_inr, neg_le_neg_iff]
      exact (h j t).1

/-- Exact nonemptiness criterion for `ambiguitySet P m` under `IsWellPosedProgram P`. -/
theorem ambiguitySet_nonempty_iff {Supply Port Demand : Type*} [Countable Demand] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {m : Demand → Fin T → ℝ} :
    (ambiguitySet P m).Nonempty ↔
      ∀ j t, P.demandLow j t ≤ m j t + P.meanRadius j t ∧
        m j t - P.meanRadius j t ≤ P.demandHigh j t := by
  constructor
  · rintro ⟨μ, hprob, hsupp, hbds⟩ j t
    have hint := integrable_eval_of_support P hsupp j t
    have hlo : P.demandLow j t ≤ ∫ ξ, ξ j t ∂μ := by
      simpa using integral_mono_ae (integrable_const _) hint
        ((ae_iff.mpr hsupp).mono fun ξ hξ ↦ (hξ j t).1)
    have hhi : ∫ ξ, ξ j t ∂μ ≤ P.demandHigh j t := by
      simpa using integral_mono_ae hint (integrable_const _)
        ((ae_iff.mpr hsupp).mono fun ξ hξ ↦ (hξ j t).2)
    exact ⟨hlo.trans (hbds j t).2, (hbds j t).1.trans hhi⟩
  · intro hcompat
    let ξ₀ : Demand → Fin T → ℝ :=
      fun j t ↦ max (P.demandLow j t) (min (P.demandHigh j t) (m j t))
    refine ⟨Measure.dirac ξ₀, dirac_mem_ambiguitySet_iff.mpr ⟨fun j t ↦ ?_, fun j t ↦ ?_⟩⟩
    · exact ⟨le_max_left _ _, max_le (hP.demandLow_le_demandHigh j t) (min_le_left _ _)⟩
    · have hrad := hP.meanRadius_nonneg j t
      obtain ⟨hc1, hc2⟩ := hcompat j t
      dsimp [ξ₀]
      exact ⟨le_trans (le_min hc2 (by linarith)) (le_max_right _ _),
        max_le hc1 ((min_le_right _ _).trans (by linarith))⟩

/-- Uniform boundedness of `|recourseValue P y ξ|` over the compact box `demandSupport P`. -/
theorem exists_bound_recourseValue_on_demandSupport {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t) :
    ∃ C : ℝ, ∀ ξ ∈ demandSupport P, |recourseValue P y ξ| ≤ C := by
  have hsub : demandSupport P ⊆ {ξ : Demand → Fin T → ℝ | ∀ j t, 0 ≤ ξ j t} :=
    fun ξ hξ j t ↦ (hP.demandLow_nonneg j t).trans (hξ j t).1
  have hcont := continuous_abs.comp_continuousOn ((continuousOn_recourseValue_xi P hy).mono hsub)
  obtain ⟨ξ₀, hξ₀⟩ := demandSupport_nonempty hP.demandLow_le_demandHigh
  obtain ⟨ξ_max, _, hmax⟩ := (isCompact_demandSupport P).exists_isMaxOn ⟨ξ₀, hξ₀⟩ hcont
  exact ⟨|recourseValue P y ξ_max|, fun ξ hξ ↦ isMaxOn_iff.mp hmax ξ hξ⟩

/-- Bochner integrability of `recourseValue P y` under every probability measure in
`ambiguitySet P m`. -/
theorem integrable_recourseValue_of_mem_ambiguitySet {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t)
    {m : Demand → Fin T → ℝ} {μ : Measure (Demand → Fin T → ℝ)} (hμ : μ ∈ ambiguitySet P m) :
    Integrable (recourseValue P y) μ := by
  obtain ⟨hprob, hsupp, _⟩ := hμ
  have hsub : demandSupport P ⊆ {ξ : Demand → Fin T → ℝ | ∀ j t, 0 ≤ ξ j t} :=
    fun ξ hξ j t ↦ (hP.demandLow_nonneg j t).trans (hξ j t).1
  have haesm_rest : AEStronglyMeasurable (recourseValue P y) (μ.restrict (demandSupport P)) :=
    ((continuousOn_recourseValue_xi P hy).mono hsub).aestronglyMeasurable_of_isCompact
      (isCompact_demandSupport P) (measurableSet_demandSupport P)
  rw [Measure.restrict_eq_self_of_ae_mem (ae_iff.mpr hsupp)] at haesm_rest
  obtain ⟨C, hC⟩ := exists_bound_recourseValue_on_demandSupport hP hy
  exact Optimization.integrable_of_boundedOn_support hsupp haesm_rest hC

/-- Worst-case expected operational recourse cost over `ambiguitySet P m`. -/
noncomputable def worstCaseExpectedCost {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (m : Demand → Fin T → ℝ) (y : Supply → Fin T → ℝ) : ℝ :=
  sSup ((fun μ ↦ ∫ ξ, recourseValue P y ξ ∂μ) '' ambiguitySet P m)

lemma worstCaseExpectedCost_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (m : Demand → Fin T → ℝ) (y : Supply → Fin T → ℝ) :
    worstCaseExpectedCost P m y =
      sSup ((fun μ ↦ ∫ ξ, recourseValue P y ξ ∂μ) '' ambiguitySet P m) := by rfl

/-- Upper-boundedness of expected recourse costs across `ambiguitySet P m`, guarding `sSup`. -/
theorem bddAbove_expectedRecourseValue {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t) (m : Demand → Fin T → ℝ) :
    BddAbove ((fun μ ↦ ∫ ξ, recourseValue P y ξ ∂μ) '' ambiguitySet P m) := by
  obtain ⟨C, hC⟩ := exists_bound_recourseValue_on_demandSupport hP hy
  refine ⟨C, ?_⟩
  rintro _ ⟨μ, hμ, rfl⟩
  have hprob : IsProbabilityMeasure μ := hμ.1
  calc ∫ ξ, recourseValue P y ξ ∂μ
      ≤ ∫ _, C ∂μ := integral_mono_ae (integrable_recourseValue_of_mem_ambiguitySet hP hy hμ)
          (integrable_const C) ((ae_iff.mpr hμ.2.1).mono fun ξ hξ ↦ (le_abs_self _).trans (hC ξ hξ))
    _ = C := by simp

theorem integral_recourseValue_le_worstCaseExpectedCost {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t)
    {m : Demand → Fin T → ℝ} {μ : Measure (Demand → Fin T → ℝ)} (hμ : μ ∈ ambiguitySet P m) :
    ∫ ξ, recourseValue P y ξ ∂μ ≤ worstCaseExpectedCost P m y :=
  le_csSup (bddAbove_expectedRecourseValue hP hy m) ⟨μ, hμ, rfl⟩

/-- Two-stage distributionally robust objective combining investment cost and worst-case
expected operational cost. -/
noncomputable def robustObjective {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (μ : (Supply → Fin T → ℝ) → (Supply → Fin T → ℝ) → Demand → Fin T → ℝ)
    (x y : Supply → Fin T → ℝ) : ℝ :=
  firstStageCost P x y + worstCaseExpectedCost P (μ x y) y

lemma robustObjective_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (μ : (Supply → Fin T → ℝ) → (Supply → Fin T → ℝ) → Demand → Fin T → ℝ)
    (x y : Supply → Fin T → ℝ) :
    robustObjective P μ x y = firstStageCost P x y + worstCaseExpectedCost P (μ x y) y := by rfl

@[simp] lemma robustObjective_apply {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (μ : (Supply → Fin T → ℝ) → (Supply → Fin T → ℝ) → Demand → Fin T → ℝ)
    (x y : Supply → Fin T → ℝ) :
    robustObjective P μ x y = firstStageCost P x y + worstCaseExpectedCost P (μ x y) y := by rfl

/-- Optimality predicate for the two-stage decision-dependent distributionally robust problem. -/
def IsRobustOptimal {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (μ : (Supply → Fin T → ℝ) → (Supply → Fin T → ℝ) → Demand → Fin T → ℝ)
    (x y : Supply → Fin T → ℝ) : Prop :=
  IsFirstStageFeasible P x y ∧
    ∀ x' y', IsFirstStageFeasible P x' y' → robustObjective P μ x y ≤ robustObjective P μ x' y'

lemma isRobustOptimal_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (μ : (Supply → Fin T → ℝ) → (Supply → Fin T → ℝ) → Demand → Fin T → ℝ)
    (x y : Supply → Fin T → ℝ) :
    IsRobustOptimal P μ x y = (IsFirstStageFeasible P x y ∧
      ∀ x' y', IsFirstStageFeasible P x' y' →
        robustObjective P μ x y ≤ robustObjective P μ x' y') := by rfl

@[simp, grind =]
lemma isRobustOptimal_iff {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T}
    {μ : (Supply → Fin T → ℝ) → (Supply → Fin T → ℝ) → Demand → Fin T → ℝ}
    {x y : Supply → Fin T → ℝ} :
    IsRobustOptimal P μ x y ↔ IsFirstStageFeasible P x y ∧
      ∀ x' y', IsFirstStageFeasible P x' y' →
        robustObjective P μ x y ≤ robustObjective P μ x' y' := .rfl

/-- Total distributionally robust objective under a capacity-range moment map `μCap`. -/
noncomputable def capRobustObjective {Supply Port Demand RangeIdx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (μCap : (Supply → Fin T → RangeIdx → ℝ) → Demand → Fin T → ℝ)
    (x y : Supply → Fin T → ℝ) (e : Supply → Fin T → RangeIdx → ℝ) : ℝ :=
  firstStageCost P x y + worstCaseExpectedCost P (μCap e) y

lemma capRobustObjective_def {Supply Port Demand RangeIdx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (μCap : (Supply → Fin T → RangeIdx → ℝ) → Demand → Fin T → ℝ)
    (x y : Supply → Fin T → ℝ) (e : Supply → Fin T → RangeIdx → ℝ) :
    capRobustObjective P μCap x y e =
      firstStageCost P x y + worstCaseExpectedCost P (μCap e) y := by rfl

@[simp] lemma capRobustObjective_apply {Supply Port Demand RangeIdx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (μCap : (Supply → Fin T → RangeIdx → ℝ) → Demand → Fin T → ℝ)
    (x y : Supply → Fin T → ℝ) (e : Supply → Fin T → RangeIdx → ℝ) :
    capRobustObjective P μCap x y e =
      firstStageCost P x y + worstCaseExpectedCost P (μCap e) y := by rfl

/-- Optimality predicate for the capacity-based distributionally robust expansion problem. -/
def IsCapRobustOptimal {Supply Port Demand RangeIdx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Fintype RangeIdx] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (l u : Supply → Fin T → RangeIdx → ℝ) (M : ℝ)
    (μCap : (Supply → Fin T → RangeIdx → ℝ) → Demand → Fin T → ℝ)
    (x y : Supply → Fin T → ℝ) (e : Supply → Fin T → RangeIdx → ℝ) : Prop :=
  IsCapFirstStageFeasible P l u M x y e ∧
    ∀ x' y' e', IsCapFirstStageFeasible P l u M x' y' e' →
      capRobustObjective P μCap x y e ≤ capRobustObjective P μCap x' y' e'

lemma isCapRobustOptimal_def {Supply Port Demand RangeIdx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Fintype RangeIdx] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T)
    (l u : Supply → Fin T → RangeIdx → ℝ) (M : ℝ)
    (μCap : (Supply → Fin T → RangeIdx → ℝ) → Demand → Fin T → ℝ)
    (x y : Supply → Fin T → ℝ) (e : Supply → Fin T → RangeIdx → ℝ) :
    IsCapRobustOptimal P l u M μCap x y e = (IsCapFirstStageFeasible P l u M x y e ∧
      ∀ x' y' e', IsCapFirstStageFeasible P l u M x' y' e' →
        capRobustObjective P μCap x y e ≤ capRobustObjective P μCap x' y' e') := by rfl

@[simp, grind =]
lemma isCapRobustOptimal_iff {Supply Port Demand RangeIdx : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Fintype RangeIdx] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T}
    {l u : Supply → Fin T → RangeIdx → ℝ} {M : ℝ}
    {μCap : (Supply → Fin T → RangeIdx → ℝ) → Demand → Fin T → ℝ}
    {x y : Supply → Fin T → ℝ} {e : Supply → Fin T → RangeIdx → ℝ} :
    IsCapRobustOptimal P l u M μCap x y e ↔ IsCapFirstStageFeasible P l u M x y e ∧
      ∀ x' y' e', IsCapFirstStageFeasible P l u M x' y' e' →
        capRobustObjective P μCap x y e ≤ capRobustObjective P μCap x' y' e' := .rfl

end Papers.arxiv_2501_03744
