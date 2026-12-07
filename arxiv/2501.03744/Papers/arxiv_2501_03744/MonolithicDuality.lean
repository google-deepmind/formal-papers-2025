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
public import Papers.arxiv_2501_03744.Ambiguity

import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Mathlib.MeasureTheory.Measure.Dirac.Def

/-!
# Moment Strong Duality and Theorem 1 (Monolithic Reformulation)

This module proves unconditional strong duality for the inner distributionally robust expectation
problem and establishes **Theorem 1** (monolithic reformulation), building on
`Papers.arxiv_2501_03744.Ambiguity` and `PaperLib.Optimization.MomentDuality.Basic`:

1. **Dual inner model and explicit multiplier bounds**: `IsMomentDualFeasible`,
   `momentDualObjective`, `validBetaBound`, and the box-Lipschitz clamping bound showing dual
   multipliers can be restricted to `[0, validBetaBound P t]`.
2. **Unconditional box-moment strong duality**: constructs perturbed Slater Dirac measures
   together with a continuous coordinatewise pushforward contraction to prove
   `exists_momentDualObjective_eq_worstCaseExpectedCost`,
   `worstCaseExpectedCost_eq_sInf_momentDualObjective`, and
   `worstCaseExpectedCost_eq_sInf_momentDualObjective_bounded` for all compatible moments
   including boundary and degenerate (`ε = 0`) cases.
3. **Theorem 1 (`monolithic_reformulation`)**: equivalence between `IsRobustOptimal` and the
   monolithic dualized first-stage optimization problem.

## Main declarations

- `IsMomentDualFeasible`, `momentDualObjective`, `validBetaBound`, `validBetaBound_pos`.
- `expectedRecourseValue_le_momentDualObjective`, `worstCaseExpectedCost_le_momentDualObjective`.
- `exists_momentDualObjective_eq_worstCaseExpectedCost`,
  `worstCaseExpectedCost_eq_sInf_momentDualObjective`,
  `worstCaseExpectedCost_eq_sInf_momentDualObjective_bounded`.
- `monolithic_reformulation`, `monolithic_reformulation_bounded`.

## Source correspondence

Corresponds to `arXiv:2501.03744v2`:
- Section 2.1: `(5)` (`IsMomentDualFeasible`, `momentDualObjective`), Theorem 1 / `(6)`
  (`monolithic_reformulation`).

## Formalization Notes

See `README.md#formalization-notes` regarding the `(5b)` index typo `\xi_{it}` for `\xi_{jt}` and
explicit dual bound `validBetaBound`.
-/

public section

open MeasureTheory Set
open scoped BigOperators

namespace Papers.arxiv_2501_03744

/-! ### 1. Dual Inner Model and Unconditional Box-Moment Strong Duality -/

/-- Feasibility predicate for the semi-infinite moment dual variables `(α, β₁, β₂)`: `β₁, β₂ ≥ 0`
and `recourseValue P y ξ ≤ α + ∑_{t,j} (β₁ j t - β₂ j t) * ξ j t` for all `ξ ∈ demandSupport P`. -/
def IsMomentDualFeasible {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (y : Supply → Fin T → ℝ)
    (α : ℝ) (β₁ β₂ : Demand → Fin T → ℝ) : Prop :=
  (∀ j t, 0 ≤ β₁ j t) ∧ (∀ j t, 0 ≤ β₂ j t) ∧
    ∀ ξ ∈ demandSupport P,
      recourseValue P y ξ ≤ α + ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ j t

lemma isMomentDualFeasible_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (y : Supply → Fin T → ℝ)
    (α : ℝ) (β₁ β₂ : Demand → Fin T → ℝ) :
    IsMomentDualFeasible P y α β₁ β₂ =
      ((∀ j t, 0 ≤ β₁ j t) ∧ (∀ j t, 0 ≤ β₂ j t) ∧
        ∀ ξ ∈ demandSupport P,
          recourseValue P y ξ ≤ α + ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ j t) := by rfl

@[simp, grind =]
lemma isMomentDualFeasible_iff {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} {y : Supply → Fin T → ℝ}
    {α : ℝ} {β₁ β₂ : Demand → Fin T → ℝ} :
    IsMomentDualFeasible P y α β₁ β₂ ↔
      (∀ j t, 0 ≤ β₁ j t) ∧ (∀ j t, 0 ≤ β₂ j t) ∧
        ∀ ξ ∈ demandSupport P,
          recourseValue P y ξ ≤ α + ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ j t := .rfl

/-- Objective function of the semi-infinite moment dual problem. -/
def momentDualObjective {Supply Port Demand : Type*} [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (m : Demand → Fin T → ℝ)
    (α : ℝ) (β₁ β₂ : Demand → Fin T → ℝ) : ℝ :=
  α + ∑ t : Fin T, ∑ j : Demand,
    (β₁ j t * (m j t + P.meanRadius j t) - β₂ j t * (m j t - P.meanRadius j t))

lemma momentDualObjective_def {Supply Port Demand : Type*} [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (m : Demand → Fin T → ℝ)
    (α : ℝ) (β₁ β₂ : Demand → Fin T → ℝ) :
    momentDualObjective P m α β₁ β₂ = α + ∑ t : Fin T, ∑ j : Demand,
      (β₁ j t * (m j t + P.meanRadius j t) - β₂ j t * (m j t - P.meanRadius j t)) := by rfl

@[simp] lemma momentDualObjective_apply {Supply Port Demand : Type*} [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (m : Demand → Fin T → ℝ)
    (α : ℝ) (β₁ β₂ : Demand → Fin T → ℝ) :
    momentDualObjective P m α β₁ β₂ = α + ∑ t : Fin T, ∑ j : Demand,
      (β₁ j t * (m j t + P.meanRadius j t) - β₂ j t * (m j t - P.meanRadius j t)) := by rfl

/-- Explicit global upper bound on optimal dual multipliers `β¹, β²` derived from the
single-period `ℓ₁`-Lipschitz constant `periodLipConst P t`. -/
def validBetaBound {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (t : Fin T) : ℝ :=
  periodLipConst P t + 1

lemma validBetaBound_def {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (t : Fin T) :
    validBetaBound P t = periodLipConst P t + 1 := by rfl

/-- Strict positivity of the explicit dual multiplier bound `validBetaBound P t`. -/
theorem validBetaBound_pos {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (t : Fin T) :
    0 < validBetaBound P t :=
  add_pos_of_nonneg_of_pos (periodLipConst_nonneg P t) zero_lt_one

/-- Weak duality between `worstCaseExpectedCost` and `momentDualObjective`. -/
theorem expectedRecourseValue_le_momentDualObjective {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t) {m : Demand → Fin T → ℝ}
    {μ : Measure (Demand → Fin T → ℝ)} (hμ : μ ∈ ambiguitySet P m)
    {α : ℝ} {β₁ β₂ : Demand → Fin T → ℝ} (hdual : IsMomentDualFeasible P y α β₁ β₂) :
    ∫ ξ, recourseValue P y ξ ∂μ ≤ momentDualObjective P m α β₁ β₂ := by
  have hint_f : Integrable (recourseValue P y) μ :=
    integrable_recourseValue_of_mem_ambiguitySet hP hy hμ
  obtain ⟨hprob, hsupp, hbds⟩ := mem_ambiguitySet_iff.mp hμ
  obtain ⟨hβ₁, hβ₂, hα⟩ := hdual
  have hint_c : ∀ t : Fin T, ∀ j : Demand,
      Integrable (fun ξ : Demand → Fin T → ℝ ↦ (β₁ j t - β₂ j t) * ξ j t) μ := fun t j ↦
    (integrable_eval_of_support P hsupp j t).const_mul _
  have hint_sum : Integrable (fun ξ : Demand → Fin T → ℝ ↦
      α + ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ j t) μ :=
    (integrable_const α).add (integrable_finsetSum _ fun t _ ↦
      integrable_finsetSum _ fun j _ ↦ hint_c t j)
  have hmono : ∫ ξ, recourseValue P y ξ ∂μ ≤
      ∫ ξ, (α + ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ j t) ∂μ :=
    integral_mono_ae hint_f hint_sum ((ae_iff.mpr hsupp).mono fun ξ hξ ↦ hα ξ hξ)
  have heval : ∫ ξ, (α + ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ j t) ∂μ =
      α + ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ∫ ξ, ξ j t ∂μ := by
    rw [integral_add (integrable_const α) (integrable_finsetSum _ fun t _ ↦
      integrable_finsetSum _ fun j _ ↦ hint_c t j),
      integral_const, smul_eq_mul, measureReal_def, hprob.measure_univ, ENNReal.toReal_one, one_mul]
    congr 1
    rw [integral_finsetSum _ fun t _ ↦ integrable_finsetSum _ fun j _ ↦ hint_c t j]
    refine Finset.sum_congr rfl fun t _ ↦ ?_
    rw [integral_finsetSum _ fun j _ ↦ hint_c t j]
    exact Finset.sum_congr rfl fun j _ ↦ integral_const_mul _ _
  have hbound : ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ∫ ξ, ξ j t ∂μ ≤
      ∑ t : Fin T, ∑ j : Demand,
        (β₁ j t * (m j t + P.meanRadius j t) - β₂ j t * (m j t - P.meanRadius j t)) := by
    refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
    have h1 : β₁ j t * ∫ ξ, ξ j t ∂μ ≤ β₁ j t * (m j t + P.meanRadius j t) :=
      mul_le_mul_of_nonneg_left (hbds j t).2 (hβ₁ j t)
    have h2 : β₂ j t * (m j t - P.meanRadius j t) ≤ β₂ j t * ∫ ξ, ξ j t ∂μ :=
      mul_le_mul_of_nonneg_left (hbds j t).1 (hβ₂ j t)
    linarith
  rw [momentDualObjective_apply]
  linarith

/-- Weak duality for the worst-case expected operational cost: for any nonempty `ambiguitySet P m`
and dual-feasible `(α, β₁, β₂)`, `worstCaseExpectedCost P m y ≤ momentDualObjective P m α β₁ β₂`. -/
theorem worstCaseExpectedCost_le_momentDualObjective {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t) {m : Demand → Fin T → ℝ}
    (hne : (ambiguitySet P m).Nonempty)
    {α : ℝ} {β₁ β₂ : Demand → Fin T → ℝ} (hdual : IsMomentDualFeasible P y α β₁ β₂) :
    worstCaseExpectedCost P m y ≤ momentDualObjective P m α β₁ β₂ := by
  rw [worstCaseExpectedCost_def]
  exact csSup_le (hne.image _) fun _ ⟨_, hμ, heq⟩ ↦
    heq ▸ expectedRecourseValue_le_momentDualObjective hP hy hμ hdual

private lemma continuous_eval_demand {Demand : Type*} {T : ℕ} (j : Demand) (t : Fin T) :
    Continuous (fun ξ : Demand → Fin T → ℝ ↦ ξ j t) :=
  (continuous_apply t : Continuous (fun f : Fin T → ℝ ↦ f t)).comp (continuous_apply j)

private lemma dual_clamp_step {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [DecidableEq Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t)
    {m : Demand → Fin T → ℝ}
    (hm_compat : ∀ j t, P.demandLow j t ≤ m j t + P.meanRadius j t ∧
      m j t - P.meanRadius j t ≤ P.demandHigh j t)
    {α : ℝ} {β₁ β₂ : Demand → Fin T → ℝ} (hdual : IsMomentDualFeasible P y α β₁ β₂)
    (j₀ : Demand) (t₀ : Fin T) :
    ∃ α' γ' : ℝ,
      |γ'| ≤ periodLipConst P t₀ ∧
      (let β₁' := Function.update (fun j t ↦ β₁ j t) j₀ (Function.update (β₁ j₀) t₀ (max γ' 0))
       let β₂' := Function.update (fun j t ↦ β₂ j t) j₀ (Function.update (β₂ j₀) t₀ (max (-γ') 0))
       IsMomentDualFeasible P y α' β₁' β₂' ∧
         momentDualObjective P m α' β₁' β₂' ≤ momentDualObjective P m α β₁ β₂) := by
  obtain ⟨hβ₁, hβ₂, hα⟩ := hdual
  let L : ℝ := periodLipConst P t₀
  let γ : ℝ := β₁ j₀ t₀ - β₂ j₀ t₀
  let γ' : ℝ := max (-L) (min L γ)
  have hL_nn : 0 ≤ L := periodLipConst_nonneg P t₀
  have hγ'_bdd : |γ'| ≤ L := by
    rw [abs_le]; refine ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  let g : (Demand → Fin T → ℝ) → ℝ := fun ξ ↦
    recourseValue P y ξ - ∑ t : Fin T, ∑ j : Demand,
      (if (j = j₀ ∧ t = t₀) then γ' else (β₁ j t - β₂ j t)) * ξ j t
  have hcont_g : ContinuousOn g (demandSupport P) := by
    have hsub : demandSupport P ⊆ {ξ : Demand → Fin T → ℝ | ∀ j t, 0 ≤ ξ j t} :=
      fun ξ hξ j t ↦ (hP.demandLow_nonneg j t).trans (mem_demandSupport_iff.mp hξ j t).1
    refine ((continuousOn_recourseValue_xi P hy).mono hsub).sub ?_
    refine continuousOn_finsetSum _ fun t _ ↦ continuousOn_finsetSum _ fun j _ ↦ ?_
    exact (continuous_const.mul (continuous_eval_demand j t)).continuousOn
  obtain ⟨ξ₀, hξ₀⟩ := demandSupport_nonempty hP.demandLow_le_demandHigh
  obtain ⟨ξ_max, hξ_max_mem, hξ_max⟩ := (isCompact_demandSupport P).exists_isMaxOn ⟨ξ₀, hξ₀⟩ hcont_g
  let α' : ℝ := g ξ_max
  let β₁' := Function.update (fun j t ↦ β₁ j t) j₀ (Function.update (β₁ j₀) t₀ (max γ' 0))
  let β₂' := Function.update (fun j t ↦ β₂ j t) j₀ (Function.update (β₂ j₀) t₀ (max (-γ') 0))
  refine ⟨α', γ', hγ'_bdd, ?_⟩
  dsimp only
  have hβ_upd : ∀ j t, β₁' j t - β₂' j t =
      if (j = j₀ ∧ t = t₀) then γ' else (β₁ j t - β₂ j t) := by
    intro j t; dsimp [β₁', β₂']
    by_cases hj : j = j₀
    · subst hj
      by_cases ht : t = t₀
      · subst ht; simp only [Function.update_self, and_self, ↓reduceIte]
        rcases le_total γ' 0 with h | h
        · rw [max_eq_right h, max_eq_left (neg_nonneg.mpr h), zero_sub, neg_neg]
        · rw [max_eq_left h, max_eq_right (neg_nonpos.mpr h), sub_zero]
      · simp [ht]
    · simp [hj]
  have hfeas' : IsMomentDualFeasible P y α' β₁' β₂' := by
    refine ⟨fun j t ↦ ?_, fun j t ↦ ?_, fun ξ hξ ↦ ?_⟩
    · dsimp [β₁']; by_cases hj : j = j₀
      · subst hj; by_cases ht : t = t₀
        · subst ht; simp
        · simp [ht, hβ₁]
      · simp [hj, hβ₁]
    · dsimp [β₂']; by_cases hj : j = j₀
      · subst hj; by_cases ht : t = t₀
        · subst ht; simp
        · simp [ht, hβ₂]
      · simp [hj, hβ₂]
    · have hle := isMaxOn_iff.mp hξ_max ξ hξ
      have hsum : (∑ t : Fin T, ∑ j : Demand, (β₁' j t - β₂' j t) * ξ j t) =
          ∑ t : Fin T, ∑ j : Demand,
            (if (j = j₀ ∧ t = t₀) then γ' else (β₁ j t - β₂ j t)) * ξ j t :=
        Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ by rw [hβ_upd j t]
      dsimp [α', g] at hle ⊢; linarith
  refine ⟨hfeas', ?_⟩
  have hLip_coord : ∀ (ξa ξb : Demand → Fin T → ℝ), ξa ∈ demandSupport P → ξb ∈ demandSupport P →
      (∀ j t, (j ≠ j₀ ∨ t ≠ t₀) → ξa j t = ξb j t) →
      |recourseValue P y ξa - recourseValue P y ξb| ≤ L * |ξa j₀ t₀ - ξb j₀ t₀| := by
    intro ξa ξb hξa hξb heq_other
    have hξa_nn : ∀ j, 0 ≤ ξa j t₀ :=
      fun j ↦ (hP.demandLow_nonneg j t₀).trans (mem_demandSupport_iff.mp hξa j t₀).1
    have hξb_nn : ∀ j, 0 ≤ ξb j t₀ :=
      fun j ↦ (hP.demandLow_nonneg j t₀).trans (mem_demandSupport_iff.mp hξb j t₀).1
    have h_sep_eq : recourseValue P y ξa - recourseValue P y ξb =
        periodRecourseValue P y (fun j ↦ ξa j t₀) t₀ -
        periodRecourseValue P y (fun j ↦ ξb j t₀) t₀ := by
      rw [recourseValue_eq_sum_periodRecourseValue P hy
          (fun j t ↦ (hP.demandLow_nonneg j t).trans (mem_demandSupport_iff.mp hξa j t).1),
        recourseValue_eq_sum_periodRecourseValue P hy
          (fun j t ↦ (hP.demandLow_nonneg j t).trans (mem_demandSupport_iff.mp hξb j t).1),
        ← Finset.sum_sub_distrib]
      refine Finset.sum_eq_single t₀ (fun t _ ht ↦ ?_) (fun h ↦ absurd (Finset.mem_univ t₀) h)
      have hfun : (fun j ↦ ξa j t) = (fun j ↦ ξb j t) :=
        funext fun j ↦ heq_other j t (Or.inr ht)
      rw [hfun, sub_self]
    rw [h_sep_eq]
    refine (abs_periodRecourseValue_sub_le P t₀ hy hy hξa_nn hξb_nn).trans_eq ?_
    have hzero_y : (∑ i : Supply, |cumCapacity y i t₀ - cumCapacity y i t₀|) = 0 := by simp
    have hsingle_x : (∑ j : Demand, |ξa j t₀ - ξb j t₀|) = |ξa j₀ t₀ - ξb j₀ t₀| :=
      Finset.sum_eq_single j₀ (fun j _ hj ↦ by rw [heq_other j t₀ (Or.inl hj), sub_self, abs_zero])
        (fun h ↦ absurd (Finset.mem_univ j₀) h)
    rw [hzero_y, zero_add, hsingle_x]
  by_cases h_in : -L ≤ γ ∧ γ ≤ L
  · have hγ'_eq : γ' = γ := by
      dsimp [γ']; rw [min_eq_right h_in.2, max_eq_right h_in.1]
    have hα'_le : α' ≤ α := by
      have h1 := hα ξ_max hξ_max_mem
      have h2 : (∑ t : Fin T, ∑ j : Demand,
            (if (j = j₀ ∧ t = t₀) then γ' else (β₁ j t - β₂ j t)) * ξ_max j t) =
          ∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ_max j t := by
        refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
        split_ifs with hjt
        · rcases hjt with ⟨rfl, rfl⟩; rw [hγ'_eq]
        · rfl
      dsimp [α', g]; linarith
    have hobj_diff : momentDualObjective P m α' β₁' β₂' - momentDualObjective P m α β₁ β₂ =
        (α' - α) + ((max γ' 0 * (m j₀ t₀ + P.meanRadius j₀ t₀) -
            max (-γ') 0 * (m j₀ t₀ - P.meanRadius j₀ t₀)) -
          (β₁ j₀ t₀ * (m j₀ t₀ + P.meanRadius j₀ t₀) -
            β₂ j₀ t₀ * (m j₀ t₀ - P.meanRadius j₀ t₀))) := by
      simp only [momentDualObjective_apply]
      have hsum_d : (∑ t : Fin T, ∑ j : Demand,
            (β₁' j t * (m j t + P.meanRadius j t) - β₂' j t * (m j t - P.meanRadius j t))) -
          (∑ t : Fin T, ∑ j : Demand,
            (β₁ j t * (m j t + P.meanRadius j t) - β₂ j t * (m j t - P.meanRadius j t))) =
          (max γ' 0 * (m j₀ t₀ + P.meanRadius j₀ t₀) -
            max (-γ') 0 * (m j₀ t₀ - P.meanRadius j₀ t₀)) -
          (β₁ j₀ t₀ * (m j₀ t₀ + P.meanRadius j₀ t₀) -
            β₂ j₀ t₀ * (m j₀ t₀ - P.meanRadius j₀ t₀)) := by
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single t₀ ?_ (fun h ↦ absurd (Finset.mem_univ t₀) h)]
        · rw [← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single j₀ ?_ (fun h ↦ absurd (Finset.mem_univ j₀) h)]
          · dsimp [β₁', β₂']; simp only [Function.update_self]
          · intro j _ hj; dsimp [β₁', β₂']; simp [hj]
        · intro t _ ht; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_eq_zero fun j _ ↦ by
            dsimp [β₁', β₂']; by_cases hj : j = j₀ <;> simp [hj, ht]
      linarith
    have hterm_le : max γ' 0 * (m j₀ t₀ + P.meanRadius j₀ t₀) -
          max (-γ') 0 * (m j₀ t₀ - P.meanRadius j₀ t₀) ≤
        β₁ j₀ t₀ * (m j₀ t₀ + P.meanRadius j₀ t₀) -
          β₂ j₀ t₀ * (m j₀ t₀ - P.meanRadius j₀ t₀) := by
      have hε := hP.meanRadius_nonneg j₀ t₀
      have h1 := hβ₁ j₀ t₀
      have h2 := hβ₂ j₀ t₀
      rw [hγ'_eq]; dsimp [γ]
      by_cases hge : 0 ≤ β₁ j₀ t₀ - β₂ j₀ t₀
      · rw [max_eq_left hge, max_eq_right (by linarith)]
        have hp1 : (β₁ j₀ t₀ - β₂ j₀ t₀) * (m j₀ t₀ + P.meanRadius j₀ t₀) - 0 -
            (β₁ j₀ t₀ * (m j₀ t₀ + P.meanRadius j₀ t₀) -
              β₂ j₀ t₀ * (m j₀ t₀ - P.meanRadius j₀ t₀)) =
            -2 * β₂ j₀ t₀ * P.meanRadius j₀ t₀ := by ring
        have hm2 : 0 ≤ 2 * β₂ j₀ t₀ * P.meanRadius j₀ t₀ := by positivity
        linarith
      · push Not at hge
        rw [max_eq_right hge.le, max_eq_left (by linarith)]
        have hp1 : 0 * (m j₀ t₀ + P.meanRadius j₀ t₀) -
            -(β₁ j₀ t₀ - β₂ j₀ t₀) * (m j₀ t₀ - P.meanRadius j₀ t₀) -
            (β₁ j₀ t₀ * (m j₀ t₀ + P.meanRadius j₀ t₀) -
              β₂ j₀ t₀ * (m j₀ t₀ - P.meanRadius j₀ t₀)) =
            -2 * β₁ j₀ t₀ * P.meanRadius j₀ t₀ := by ring
        have hm1 : 0 ≤ 2 * β₁ j₀ t₀ * P.meanRadius j₀ t₀ := by positivity
        linarith
    linarith
  · rw [not_and_or, not_le, not_le] at h_in
    rcases h_in with hlt | hgt
    · have hγ'_eq : γ' = -L := by
        have hmin : min L γ = γ := min_eq_right (hlt.le.trans (by linarith))
        dsimp [γ']; rw [hmin, max_eq_left hlt.le]
      let ξ_up : Demand → Fin T → ℝ := Function.update ξ_max j₀
        (Function.update (ξ_max j₀) t₀ (P.demandHigh j₀ t₀))
      have hξ_up_mem : ξ_up ∈ demandSupport P := by
        refine mem_demandSupport_iff.mpr fun j t ↦ ?_
        dsimp [ξ_up]; by_cases hj : j = j₀
        · subst hj; by_cases ht : t = t₀
          · subst ht; simp [hP.demandLow_le_demandHigh]
          · simp [ht, mem_demandSupport_iff.mp hξ_max_mem j t]
        · simp [hj, mem_demandSupport_iff.mp hξ_max_mem j t]
      have h_eq_other : ∀ j t, (j ≠ j₀ ∨ t ≠ t₀) → ξ_up j t = ξ_max j t := by
        intro j t hne; dsimp [ξ_up]; rcases hne with hj | ht
        · simp [hj]
        · by_cases hj : j = j₀ <;> simp [hj, ht]
      have hLip_up := hLip_coord ξ_up ξ_max hξ_up_mem hξ_max_mem h_eq_other
      have h_diff_le : recourseValue P y ξ_max - recourseValue P y ξ_up ≤
          L * (P.demandHigh j₀ t₀ - ξ_max j₀ t₀) := by
        have hpos : 0 ≤ P.demandHigh j₀ t₀ - ξ_max j₀ t₀ :=
          sub_nonneg.mpr (mem_demandSupport_iff.mp hξ_max_mem j₀ t₀).2
        have hξ_eq : ξ_up j₀ t₀ = P.demandHigh j₀ t₀ := by dsimp [ξ_up]; simp
        rw [hξ_eq, abs_of_nonneg hpos] at hLip_up
        linarith [(abs_le.mp hLip_up).1]
      have hα_up := hα ξ_up hξ_up_mem
      have hsum_diff : (∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ_up j t) -
          (∑ t : Fin T, ∑ j : Demand,
            (if (j = j₀ ∧ t = t₀) then γ' else (β₁ j t - β₂ j t)) * ξ_max j t) =
          γ * P.demandHigh j₀ t₀ - γ' * ξ_max j₀ t₀ := by
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single t₀ ?_ (fun h ↦ absurd (Finset.mem_univ t₀) h)]
        · rw [← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single j₀ ?_ (fun h ↦ absurd (Finset.mem_univ j₀) h)]
          · have h1 : ξ_up j₀ t₀ = P.demandHigh j₀ t₀ := by dsimp [ξ_up]; simp
            simp only [and_self, ↓reduceIte, h1]; rfl
          · intro j _ hj; simp [hj, h_eq_other j t₀ (Or.inl hj)]
        · intro t _ ht; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_eq_zero fun j _ ↦ by
            simp [ht, h_eq_other j t (Or.inr ht)]
      have hα'_bound : α' ≤ α + γ * P.demandHigh j₀ t₀ + L * P.demandHigh j₀ t₀ := by
        dsimp [α', g]
        rw [hγ'_eq] at hsum_diff ⊢
        linarith [hα_up, h_diff_le, hsum_diff]
      have hobj_diff : momentDualObjective P m α' β₁' β₂' - momentDualObjective P m α β₁ β₂ =
          (α' - α) + ((max (-L) 0 * (m j₀ t₀ + P.meanRadius j₀ t₀) -
              max (-(-L)) 0 * (m j₀ t₀ - P.meanRadius j₀ t₀)) -
            (β₁ j₀ t₀ * (m j₀ t₀ + P.meanRadius j₀ t₀) -
              β₂ j₀ t₀ * (m j₀ t₀ - P.meanRadius j₀ t₀))) := by
        simp only [momentDualObjective_apply]
        have hsum_d : (∑ t : Fin T, ∑ j : Demand,
              (β₁' j t * (m j t + P.meanRadius j t) - β₂' j t * (m j t - P.meanRadius j t))) -
            (∑ t : Fin T, ∑ j : Demand,
              (β₁ j t * (m j t + P.meanRadius j t) - β₂ j t * (m j t - P.meanRadius j t))) =
            (max γ' 0 * (m j₀ t₀ + P.meanRadius j₀ t₀) -
              max (-γ') 0 * (m j₀ t₀ - P.meanRadius j₀ t₀)) -
            (β₁ j₀ t₀ * (m j₀ t₀ + P.meanRadius j₀ t₀) -
              β₂ j₀ t₀ * (m j₀ t₀ - P.meanRadius j₀ t₀)) := by
          rw [← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single t₀ ?_ (fun h ↦ absurd (Finset.mem_univ t₀) h)]
          · rw [← Finset.sum_sub_distrib]
            rw [Finset.sum_eq_single j₀ ?_ (fun h ↦ absurd (Finset.mem_univ j₀) h)]
            · dsimp [β₁', β₂']; simp only [Function.update_self]
            · intro j _ hj; dsimp [β₁', β₂']; simp [hj]
          · intro t _ ht; rw [← Finset.sum_sub_distrib]
            exact Finset.sum_eq_zero fun j _ ↦ by
              dsimp [β₁', β₂']; by_cases hj : j = j₀ <;> simp [hj, ht]
        rw [hγ'_eq] at hsum_d; linarith
      have hmax1 : max (-L) 0 = 0 := max_eq_right (by linarith)
      have hmax2 : max (-(-L)) 0 = L := by rw [neg_neg]; exact max_eq_left hL_nn
      rw [hmax1, hmax2, zero_mul, zero_sub] at hobj_diff
      have hc2 := (hm_compat j₀ t₀).2
      have hε := hP.meanRadius_nonneg j₀ t₀
      have hβ1 := hβ₁ j₀ t₀
      have hcalc : -L * (m j₀ t₀ - P.meanRadius j₀ t₀) -
            (β₁ j₀ t₀ * (m j₀ t₀ + P.meanRadius j₀ t₀) -
              β₂ j₀ t₀ * (m j₀ t₀ - P.meanRadius j₀ t₀)) +
            (γ * P.demandHigh j₀ t₀ + L * P.demandHigh j₀ t₀) =
          (γ + L) * (P.demandHigh j₀ t₀ - (m j₀ t₀ - P.meanRadius j₀ t₀)) -
            2 * β₁ j₀ t₀ * P.meanRadius j₀ t₀ := by dsimp [γ]; ring
      have hneg1 : (γ + L) * (P.demandHigh j₀ t₀ - (m j₀ t₀ - P.meanRadius j₀ t₀)) ≤ 0 :=
        mul_nonpos_of_nonpos_of_nonneg (by linarith) (sub_nonneg.mpr hc2)
      have hneg2 : 0 ≤ 2 * β₁ j₀ t₀ * P.meanRadius j₀ t₀ := by positivity
      linarith
    · have hγ'_eq : γ' = L := by
        have hmin : min L γ = L := min_eq_left hgt.le
        dsimp [γ']; rw [hmin, max_eq_right (by linarith)]
      let ξ_lo : Demand → Fin T → ℝ := Function.update ξ_max j₀
        (Function.update (ξ_max j₀) t₀ (P.demandLow j₀ t₀))
      have hξ_lo_mem : ξ_lo ∈ demandSupport P := by
        refine mem_demandSupport_iff.mpr fun j t ↦ ?_
        dsimp [ξ_lo]; by_cases hj : j = j₀
        · subst hj; by_cases ht : t = t₀
          · subst ht; simp [hP.demandLow_le_demandHigh]
          · simp [ht, mem_demandSupport_iff.mp hξ_max_mem j t]
        · simp [hj, mem_demandSupport_iff.mp hξ_max_mem j t]
      have h_eq_other : ∀ j t, (j ≠ j₀ ∨ t ≠ t₀) → ξ_lo j t = ξ_max j t := by
        intro j t hne; dsimp [ξ_lo]; rcases hne with hj | ht
        · simp [hj]
        · by_cases hj : j = j₀ <;> simp [hj, ht]
      have hLip_lo := hLip_coord ξ_lo ξ_max hξ_lo_mem hξ_max_mem h_eq_other
      have h_diff_le : recourseValue P y ξ_max - recourseValue P y ξ_lo ≤
          L * (ξ_max j₀ t₀ - P.demandLow j₀ t₀) := by
        have hpos : 0 ≤ ξ_max j₀ t₀ - P.demandLow j₀ t₀ :=
          sub_nonneg.mpr (mem_demandSupport_iff.mp hξ_max_mem j₀ t₀).1
        have hξ_eq : ξ_lo j₀ t₀ = P.demandLow j₀ t₀ := by dsimp [ξ_lo]; simp
        rw [hξ_eq, abs_sub_comm (P.demandLow j₀ t₀) (ξ_max j₀ t₀), abs_of_nonneg hpos] at hLip_lo
        linarith [(abs_le.mp hLip_lo).1]
      have hα_lo := hα ξ_lo hξ_lo_mem
      have hsum_diff : (∑ t : Fin T, ∑ j : Demand, (β₁ j t - β₂ j t) * ξ_lo j t) -
          (∑ t : Fin T, ∑ j : Demand,
            (if (j = j₀ ∧ t = t₀) then γ' else (β₁ j t - β₂ j t)) * ξ_max j t) =
          γ * P.demandLow j₀ t₀ - γ' * ξ_max j₀ t₀ := by
        rw [← Finset.sum_sub_distrib]
        rw [Finset.sum_eq_single t₀ ?_ (fun h ↦ absurd (Finset.mem_univ t₀) h)]
        · rw [← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single j₀ ?_ (fun h ↦ absurd (Finset.mem_univ j₀) h)]
          · have h1 : ξ_lo j₀ t₀ = P.demandLow j₀ t₀ := by dsimp [ξ_lo]; simp
            simp only [and_self, ↓reduceIte, h1]; rfl
          · intro j _ hj; simp [hj, h_eq_other j t₀ (Or.inl hj)]
        · intro t _ ht; rw [← Finset.sum_sub_distrib]
          exact Finset.sum_eq_zero fun j _ ↦ by
            simp [ht, h_eq_other j t (Or.inr ht)]
      have hα'_bound : α' ≤ α + γ * P.demandLow j₀ t₀ - L * P.demandLow j₀ t₀ := by
        dsimp [α', g]
        rw [hγ'_eq] at hsum_diff ⊢
        linarith [hα_lo, h_diff_le, hsum_diff]
      have hobj_diff : momentDualObjective P m α' β₁' β₂' - momentDualObjective P m α β₁ β₂ =
          (α' - α) + ((max L 0 * (m j₀ t₀ + P.meanRadius j₀ t₀) -
              max (-L) 0 * (m j₀ t₀ - P.meanRadius j₀ t₀)) -
            (β₁ j₀ t₀ * (m j₀ t₀ + P.meanRadius j₀ t₀) -
              β₂ j₀ t₀ * (m j₀ t₀ - P.meanRadius j₀ t₀))) := by
        simp only [momentDualObjective_apply]
        have hsum_d : (∑ t : Fin T, ∑ j : Demand,
              (β₁' j t * (m j t + P.meanRadius j t) - β₂' j t * (m j t - P.meanRadius j t))) -
            (∑ t : Fin T, ∑ j : Demand,
              (β₁ j t * (m j t + P.meanRadius j t) - β₂ j t * (m j t - P.meanRadius j t))) =
            (max γ' 0 * (m j₀ t₀ + P.meanRadius j₀ t₀) -
              max (-γ') 0 * (m j₀ t₀ - P.meanRadius j₀ t₀)) -
            (β₁ j₀ t₀ * (m j₀ t₀ + P.meanRadius j₀ t₀) -
              β₂ j₀ t₀ * (m j₀ t₀ - P.meanRadius j₀ t₀)) := by
          rw [← Finset.sum_sub_distrib]
          rw [Finset.sum_eq_single t₀ ?_ (fun h ↦ absurd (Finset.mem_univ t₀) h)]
          · rw [← Finset.sum_sub_distrib]
            rw [Finset.sum_eq_single j₀ ?_ (fun h ↦ absurd (Finset.mem_univ j₀) h)]
            · dsimp [β₁', β₂']; simp only [Function.update_self]
            · intro j _ hj; dsimp [β₁', β₂']; simp [hj]
          · intro t _ ht; rw [← Finset.sum_sub_distrib]
            exact Finset.sum_eq_zero fun j _ ↦ by
              dsimp [β₁', β₂']; by_cases hj : j = j₀ <;> simp [hj, ht]
        rw [hγ'_eq] at hsum_d; linarith
      have hmax1 : max L 0 = L := max_eq_left hL_nn
      have hmax2 : max (-L) 0 = 0 := max_eq_right (by linarith)
      rw [hmax1, hmax2, zero_mul, sub_zero] at hobj_diff
      have hc1 := (hm_compat j₀ t₀).1
      have hε := hP.meanRadius_nonneg j₀ t₀
      have hβ2 := hβ₂ j₀ t₀
      have hcalc : L * (m j₀ t₀ + P.meanRadius j₀ t₀) -
            (β₁ j₀ t₀ * (m j₀ t₀ + P.meanRadius j₀ t₀) -
              β₂ j₀ t₀ * (m j₀ t₀ - P.meanRadius j₀ t₀)) +
            (γ * P.demandLow j₀ t₀ - L * P.demandLow j₀ t₀) =
          (γ - L) * (P.demandLow j₀ t₀ - (m j₀ t₀ + P.meanRadius j₀ t₀)) -
            2 * β₂ j₀ t₀ * P.meanRadius j₀ t₀ := by dsimp [γ]; ring
      have hneg1 : (γ - L) * (P.demandLow j₀ t₀ - (m j₀ t₀ + P.meanRadius j₀ t₀)) ≤ 0 :=
        mul_nonpos_of_nonneg_of_nonpos (by linarith) (sub_nonpos.mpr hc1)
      have hneg2 : 0 ≤ 2 * β₂ j₀ t₀ * P.meanRadius j₀ t₀ := by positivity
      linarith

private lemma dual_clamp_all {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t)
    {m : Demand → Fin T → ℝ}
    (hm_compat : ∀ j t, P.demandLow j t ≤ m j t + P.meanRadius j t ∧
      m j t - P.meanRadius j t ≤ P.demandHigh j t)
    {α : ℝ} {β₁ β₂ : Demand → Fin T → ℝ} (hdual : IsMomentDualFeasible P y α β₁ β₂) :
    ∃ α' β₁' β₂',
      (∀ j t, β₁' j t ≤ validBetaBound P t ∧ β₂' j t ≤ validBetaBound P t) ∧
      IsMomentDualFeasible P y α' β₁' β₂' ∧
      momentDualObjective P m α' β₁' β₂' ≤ momentDualObjective P m α β₁ β₂ := by
  classical
  let coords : List (Demand × Fin T) := (Finset.univ : Finset (Demand × Fin T)).toList
  have hgen : ∀ (l : List (Demand × Fin T)) (α₀ : ℝ) (β₁₀ β₂₀ : Demand → Fin T → ℝ),
      IsMomentDualFeasible P y α₀ β₁₀ β₂₀ →
      ∃ α' β₁' β₂',
        (∀ p ∈ l, β₁' p.1 p.2 ≤ validBetaBound P p.2 ∧ β₂' p.1 p.2 ≤ validBetaBound P p.2) ∧
        (∀ j t, (j, t) ∉ l → β₁' j t = β₁₀ j t ∧ β₂' j t = β₂₀ j t) ∧
        IsMomentDualFeasible P y α' β₁' β₂' ∧
        momentDualObjective P m α' β₁' β₂' ≤ momentDualObjective P m α₀ β₁₀ β₂₀ := by
    intro l
    induction l with
    | nil =>
      intro α₀ β₁₀ β₂₀ h0
      exact ⟨α₀, β₁₀, β₂₀, by simp, fun _ _ _ ↦ ⟨rfl, rfl⟩, h0, le_rfl⟩
    | cons hd tl ih =>
      intro α₀ β₁₀ β₂₀ h0
      rcases hd with ⟨j₀, t₀⟩
      obtain ⟨α₁, γ', hγ', hfeas₁, hobj₁⟩ :=
        dual_clamp_step hP hy hm_compat h0 j₀ t₀
      let β₁₁ := Function.update (fun j t ↦ β₁₀ j t) j₀ (Function.update (β₁₀ j₀) t₀ (max γ' 0))
      let β₂₁ := Function.update (fun j t ↦ β₂₀ j t) j₀ (Function.update (β₂₀ j₀) t₀ (max (-γ') 0))
      obtain ⟨α', β₁', β₂', htl_bd, hnot, hfeas', hobj'⟩ := ih α₁ β₁₁ β₂₁ hfeas₁
      refine ⟨α', β₁', β₂', ?_, fun j t hmem ↦ ?_, hfeas', hobj'.trans hobj₁⟩
      · rintro ⟨j, t⟩ hp
        simp only [List.mem_cons] at hp
        rcases hp with heq | hmem
        · cases heq
          by_cases hjt : (j₀, t₀) ∈ tl
          · exact htl_bd (j₀, t₀) hjt
          · obtain ⟨e1, e2⟩ := hnot j₀ t₀ hjt
            have hb1 : β₁₁ j₀ t₀ ≤ validBetaBound P t₀ := by
              dsimp [β₁₁]; simp only [Function.update_self]
              have h1 : γ' ≤ validBetaBound P t₀ :=
                (le_abs_self γ').trans (hγ'.trans (le_add_of_nonneg_right zero_le_one))
              exact max_le h1 (validBetaBound_pos P t₀).le
            have hb2 : β₂₁ j₀ t₀ ≤ validBetaBound P t₀ := by
              dsimp [β₂₁]; simp only [Function.update_self]
              have h2 : -γ' ≤ validBetaBound P t₀ :=
                (neg_le_abs γ').trans (hγ'.trans (le_add_of_nonneg_right zero_le_one))
              exact max_le h2 (validBetaBound_pos P t₀).le
            rw [e1, e2]; exact ⟨hb1, hb2⟩
        · exact htl_bd (j, t) hmem
      · simp only [List.mem_cons, not_or] at hmem
        obtain ⟨hne, hntl⟩ := hmem
        obtain ⟨e1, e2⟩ := hnot j t hntl
        have hupd : β₁₁ j t = β₁₀ j t ∧ β₂₁ j t = β₂₀ j t := by
          dsimp [β₁₁, β₂₁]
          by_cases hj : j = j₀
          · subst hj; have ht : t ≠ t₀ := fun h ↦ hne (by subst h; rfl)
            simp [ht]
          · simp [hj]
        rw [e1, e2]; exact hupd
  obtain ⟨α', β₁', β₂', hbd, _, hfeas', hobj'⟩ := hgen coords α β₁ β₂ hdual
  refine ⟨α', β₁', β₂', fun j t ↦ hbd (j, t) (Finset.mem_toList.mpr (Finset.mem_univ _)),
    hfeas', hobj'⟩

private lemma coord_pushforward_bound (lo hi a a' x : ℝ)
    (hlo : lo ≤ x) (hx : x ≤ hi) (halo : lo ≤ a) (hahi : a ≤ hi)
    (ha'lo : lo ≤ a') (ha'hi : a' ≤ hi) :
    let y : ℝ :=
      if a' ≤ a then
        if a = lo then x else lo + ((a' - lo) / (a - lo)) * (x - lo)
      else
        if a = hi then x else hi - ((hi - a') / (hi - a)) * (hi - x)
    (lo ≤ y ∧ y ≤ hi) ∧
    (a' ≤ a → a ≠ lo → y = lo + ((a' - lo) / (a - lo)) * (x - lo) ∧
      |x - y| = (1 - (a' - lo) / (a - lo)) * (x - lo)) ∧
    (a < a' → a ≠ hi → y = hi - ((hi - a') / (hi - a)) * (hi - x) ∧
      |x - y| = (1 - (hi - a') / (hi - a)) * (hi - x)) := by
  dsimp only
  split_ifs with h1 h2 h3
  · refine ⟨⟨hlo, hx⟩, fun _ hne ↦ absurd h2 hne, fun hlt _ ↦ absurd h1 hlt.not_ge⟩
  · have hpos : 0 < a - lo := sub_pos.mpr (lt_of_le_of_ne halo (Ne.symm h2))
    have hr0 : 0 ≤ (a' - lo) / (a - lo) := div_nonneg (sub_nonneg.mpr ha'lo) hpos.le
    have hr1 : (a' - lo) / (a - lo) ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_right h1 _)
    have hy_lo : lo ≤ lo + ((a' - lo) / (a - lo)) * (x - lo) := by
      nlinarith [sub_nonneg.mpr hlo]
    have hy_le_x : lo + ((a' - lo) / (a - lo)) * (x - lo) ≤ x := by
      have hd : x - (lo + ((a' - lo) / (a - lo)) * (x - lo)) =
          (1 - (a' - lo) / (a - lo)) * (x - lo) := by ring
      nlinarith [sub_nonneg.mpr hlo]
    refine ⟨⟨hy_lo, hy_le_x.trans hx⟩, fun _ _ ↦ ⟨rfl, ?_⟩, fun hlt _ ↦ absurd h1 hlt.not_ge⟩
    have hd : x - (lo + ((a' - lo) / (a - lo)) * (x - lo)) =
        (1 - (a' - lo) / (a - lo)) * (x - lo) := by ring
    rw [hd, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hlo))]
  · refine ⟨⟨hlo, hx⟩, fun hle _ ↦ absurd hle h1, fun _ hne ↦ absurd h3 hne⟩
  · push Not at h1
    have hpos : 0 < hi - a := sub_pos.mpr (lt_of_le_of_ne hahi h3)
    have hr0 : 0 ≤ (hi - a') / (hi - a) := div_nonneg (sub_nonneg.mpr ha'hi) hpos.le
    have hr1 : (hi - a') / (hi - a) ≤ 1 := (div_le_one hpos).mpr (sub_le_sub_left h1.le _)
    have hy_hi : hi - ((hi - a') / (hi - a)) * (hi - x) ≤ hi := by
      nlinarith [sub_nonneg.mpr hx]
    have hx_le_y : x ≤ hi - ((hi - a') / (hi - a)) * (hi - x) := by
      have hd : (hi - ((hi - a') / (hi - a)) * (hi - x)) - x =
          (1 - (hi - a') / (hi - a)) * (hi - x) := by ring
      nlinarith [sub_nonneg.mpr hx]
    refine ⟨⟨hlo.trans hx_le_y, hy_hi⟩, fun hle _ ↦ absurd hle h1.not_ge, fun _ _ ↦ ⟨rfl, ?_⟩⟩
    rw [abs_sub_comm]
    have hd : (hi - ((hi - a') / (hi - a)) * (hi - x)) - x =
        (1 - (hi - a') / (hi - a)) * (hi - x) := by ring
    rw [hd, abs_of_nonneg (mul_nonneg (sub_nonneg.mpr hr1) (sub_nonneg.mpr hx))]

private lemma continuous_coordMap_aux (lo hi a a' : ℝ) :
    Continuous (fun x : ℝ ↦
      if a' ≤ a then
        if a = lo then x else lo + ((a' - lo) / (a - lo)) * (x - lo)
      else
        if a = hi then x else hi - ((hi - a') / (hi - a)) * (hi - x)) := by
  by_cases h1 : a' ≤ a
  · simp only [h1, ↓reduceIte]
    by_cases h2 : a = lo
    · simp only [h2, ↓reduceIte]; exact continuous_id
    · simp only [h2, ↓reduceIte]
      exact continuous_const.add (continuous_const.mul (continuous_id.sub continuous_const))
  · simp only [h1, ↓reduceIte]
    by_cases h3 : a = hi
    · simp only [h3, ↓reduceIte]; exact continuous_id
    · simp only [h3, ↓reduceIte]
      exact continuous_const.sub (continuous_const.mul (continuous_const.sub continuous_id))

private def perturbedProgram {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (δ : ℝ) :
    HydrogenExpansionProgram Supply Port Demand T :=
  { P with meanRadius := fun j t ↦ P.meanRadius j t + δ }

private lemma isWellPosedProgram_perturbedProgram {Supply Port Demand : Type*} {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {δ : ℝ} (hδ : 0 ≤ δ) : IsWellPosedProgram (perturbedProgram P δ) :=
  isWellPosedProgram_iff.mpr ⟨hP.capLimit_nonneg, hP.demandLow_nonneg, hP.demandLow_le_demandHigh,
    fun j t ↦ add_nonneg (hP.meanRadius_nonneg j t) hδ⟩

private lemma demandSupport_perturbedProgram {Supply Port Demand : Type*} {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (δ : ℝ) :
    demandSupport (perturbedProgram P δ) = demandSupport P := by
  ext ξ; simp [demandSupport_def, perturbedProgram]

private lemma recourseValue_perturbedProgram {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (δ : ℝ) (y : Supply → Fin T → ℝ) :
    recourseValue (perturbedProgram P δ) y = recourseValue P y := by
  ext ξ
  simp [recourseValue_def, subproblemObj_def, perturbedProgram]

private lemma validBetaBound_perturbedProgram {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (δ : ℝ) (t : Fin T) :
    validBetaBound (perturbedProgram P δ) t = validBetaBound P t := by
  simp [validBetaBound_def, periodLipConst_def, perturbedProgram]

private lemma isMomentDualFeasible_perturbedProgram {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] {T : ℕ}
    (P : HydrogenExpansionProgram Supply Port Demand T) (δ : ℝ)
    (y : Supply → Fin T → ℝ) (α : ℝ) (β₁ β₂ : Demand → Fin T → ℝ) :
    IsMomentDualFeasible (perturbedProgram P δ) y α β₁ β₂ ↔
      IsMomentDualFeasible P y α β₁ β₂ := by
  simp [isMomentDualFeasible_iff, demandSupport_perturbedProgram, recourseValue_perturbedProgram]

private lemma momentDual_perturbed_step {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t) {m : Demand → Fin T → ℝ}
    (hm_compat : ∀ j t, P.demandLow j t ≤ m j t + P.meanRadius j t ∧
      m j t - P.meanRadius j t ≤ P.demandHigh j t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ α' : ℝ, ∃ β₁' β₂' : Demand → Fin T → ℝ,
      IsMomentDualFeasible P y α' β₁' β₂' ∧
      (∀ j t, β₁' j t ≤ validBetaBound P t ∧ β₂' j t ≤ validBetaBound P t) ∧
      momentDualObjective (perturbedProgram P δ) m α' β₁' β₂' =
        worstCaseExpectedCost (perturbedProgram P δ) m y := by
  classical
  let ξ_mid : Demand → Fin T → ℝ :=
    fun j t ↦ max (P.demandLow j t) (min (P.demandHigh j t) (m j t))
  have hξ_mid_supp : ξ_mid ∈ demandSupport P := mem_demandSupport_iff.mpr fun j t ↦
    ⟨le_max_left _ _, max_le (hP.demandLow_le_demandHigh j t) (min_le_left _ _)⟩
  have hξ_mid_bds : ∀ j t, m j t - P.meanRadius j t ≤ ξ_mid j t ∧
      ξ_mid j t ≤ m j t + P.meanRadius j t := fun j t ↦ by
    have hrad := hP.meanRadius_nonneg j t
    obtain ⟨hc1, hc2⟩ := hm_compat j t
    dsimp [ξ_mid]
    exact ⟨le_trans (le_min hc2 (by linarith)) (le_max_right _ _),
      max_le hc1 ((min_le_right _ _).trans (by linarith))⟩
  let Q := perturbedProgram P δ
  have hQ := isWellPosedProgram_perturbedProgram hP hδ.le
  have hSlater : Optimization.IsMomentSlaterPoint (demandSupport Q) momentConstraintFn
      (momentConstraintRHS Q m) (Measure.dirac ξ_mid) := by
    have hsupp_q : ξ_mid ∈ demandSupport Q := by
      simpa [Q, demandSupport_perturbedProgram] using hξ_mid_supp
    refine ⟨inferInstance, ?_, ?_, ?_⟩
    · rw [Measure.dirac_apply, Set.indicator_of_notMem (Set.notMem_compl_iff.mpr hsupp_q)]
    · intro k; exact integrable_dirac (by simp)
    · rintro (⟨j, t⟩ | ⟨j, t⟩)
      · rw [integral_dirac]; simp only [momentConstraintFn_inl, momentConstraintRHS_inl, Q,
          perturbedProgram]
        linarith [(hξ_mid_bds j t).2]
      · rw [integral_dirac]; simp only [momentConstraintFn_inr, momentConstraintRHS_inr, Q,
          perturbedProgram]
        linarith [(hξ_mid_bds j t).1]
  have hint_q : ∀ μ ∈ Optimization.momentAmbiguitySet (demandSupport Q)
      momentConstraintFn (momentConstraintRHS Q m), Integrable (recourseValue Q y) μ := by
    intro μ hμ; rw [← ambiguitySet_eq_momentAmbiguitySet] at hμ
    exact integrable_recourseValue_of_mem_ambiguitySet hQ hy hμ
  have hbdd_q : BddAbove ((fun μ ↦ ∫ ξ, recourseValue Q y ξ ∂μ) ''
      Optimization.momentAmbiguitySet (demandSupport Q)
        momentConstraintFn (momentConstraintRHS Q m)) := by
    rw [← ambiguitySet_eq_momentAmbiguitySet]
    exact bddAbove_expectedRecourseValue hQ hy m
  obtain ⟨ψ, hψ0, hψbdd, hψeq⟩ :=
    Optimization.exists_momentDualObj_eq_sSup_integral_of_slater hSlater hint_q hbdd_q
  let β₁₀ : Demand → Fin T → ℝ := fun j t ↦ ψ (Sum.inl (j, t))
  let β₂₀ : Demand → Fin T → ℝ := fun j t ↦ ψ (Sum.inr (j, t))
  let α₀ : ℝ := sSup ((fun ξ ↦ recourseValue Q y ξ -
    ∑ k : (Demand × Fin T) ⊕ (Demand × Fin T), ψ k * momentConstraintFn k ξ) '' demandSupport Q)
  have hsum_rew : ∀ ξ : Demand → Fin T → ℝ,
      ∑ k : (Demand × Fin T) ⊕ (Demand × Fin T), ψ k * momentConstraintFn k ξ =
      ∑ t : Fin T, ∑ j : Demand, (β₁₀ j t - β₂₀ j t) * ξ j t := fun ξ ↦ by
    rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Fintype.sum_prod_type_right]
    refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
    simp only [momentConstraintFn_inl, momentConstraintFn_inr, β₁₀, β₂₀]; ring
  have hfeas₀ : IsMomentDualFeasible P y α₀ β₁₀ β₂₀ := by
    refine ⟨fun j t ↦ hψ0 (Sum.inl (j, t)), fun j t ↦ hψ0 (Sum.inr (j, t)), fun ξ hξ ↦ ?_⟩
    have hξ_q : ξ ∈ demandSupport Q := by
      simpa [Q, demandSupport_perturbedProgram] using hξ
    have hle : recourseValue Q y ξ -
        ∑ k : (Demand × Fin T) ⊕ (Demand × Fin T), ψ k * momentConstraintFn k ξ ≤ α₀ :=
      le_csSup hψbdd ⟨ξ, hξ_q, rfl⟩
    have hrec_eq : recourseValue Q y ξ = recourseValue P y ξ := by
      simp [Q, recourseValue_perturbedProgram]
    rw [hrec_eq, hsum_rew] at hle; linarith
  have hm_compat_q : ∀ j t, Q.demandLow j t ≤ m j t + Q.meanRadius j t ∧
      m j t - Q.meanRadius j t ≤ Q.demandHigh j t := fun j t ↦ by
    dsimp [Q, perturbedProgram]
    exact ⟨by linarith [(hm_compat j t).1], by linarith [(hm_compat j t).2]⟩
  have hfeas₀_Q : IsMomentDualFeasible Q y α₀ β₁₀ β₂₀ :=
    (isMomentDualFeasible_perturbedProgram P δ y α₀ β₁₀ β₂₀).mpr hfeas₀
  obtain ⟨α', β₁', β₂', hbd', hfeas', hobj'⟩ := dual_clamp_all hQ hy hm_compat_q hfeas₀_Q
  have hfeas'_P : IsMomentDualFeasible P y α' β₁' β₂' :=
    (isMomentDualFeasible_perturbedProgram P δ y α' β₁' β₂').mp hfeas'
  have hbd'_P : ∀ j t, β₁' j t ≤ validBetaBound P t ∧ β₂' j t ≤ validBetaBound P t := by
    simpa [Q, validBetaBound_perturbedProgram] using hbd'
  have hobj₀ : Optimization.momentDualObj (demandSupport Q) momentConstraintFn
      (momentConstraintRHS Q m) (recourseValue Q y) ψ =
      momentDualObjective Q m α₀ β₁₀ β₂₀ := by
    rw [Optimization.momentDualObj_apply, momentDualObjective_apply, add_comm]
    have hs : ∑ k : (Demand × Fin T) ⊕ (Demand × Fin T), ψ k * momentConstraintRHS Q m k =
        ∑ t : Fin T, ∑ j : Demand,
          (β₁₀ j t * (m j t + Q.meanRadius j t) - β₂₀ j t * (m j t - Q.meanRadius j t)) := by
      rw [Fintype.sum_sum_type, ← Finset.sum_add_distrib, Fintype.sum_prod_type_right]
      refine Finset.sum_congr rfl fun t _ ↦ Finset.sum_congr rfl fun j _ ↦ ?_
      simp only [momentConstraintRHS_inl, momentConstraintRHS_inr, β₁₀, β₂₀]; ring
    rw [hs]
  have hprimal_eq : worstCaseExpectedCost Q m y =
      sSup ((fun μ ↦ ∫ ξ, recourseValue Q y ξ ∂μ) ''
        Optimization.momentAmbiguitySet (demandSupport Q)
          momentConstraintFn (momentConstraintRHS Q m)) := by
    rw [worstCaseExpectedCost_def, ambiguitySet_eq_momentAmbiguitySet]
  have hne_q : (ambiguitySet Q m).Nonempty := by
    have hsupp_q : ξ_mid ∈ demandSupport Q := by
      simpa [Q, demandSupport_perturbedProgram] using hξ_mid_supp
    refine ⟨Measure.dirac ξ_mid, dirac_mem_ambiguitySet_iff.mpr ⟨hsupp_q, fun j t ↦ ?_⟩⟩
    dsimp [Q, perturbedProgram]
    exact ⟨by linarith [(hξ_mid_bds j t).1], by linarith [(hξ_mid_bds j t).2]⟩
  have hge : worstCaseExpectedCost Q m y ≤ momentDualObjective Q m α' β₁' β₂' :=
    worstCaseExpectedCost_le_momentDualObjective hQ hy hne_q hfeas'
  have hle : momentDualObjective Q m α' β₁' β₂' ≤ worstCaseExpectedCost Q m y :=
    hobj'.trans (hobj₀.symm.trans (hψeq.trans hprimal_eq.symm)).le
  exact ⟨α', β₁', β₂', hfeas'_P, hbd'_P, le_antisymm hle hge⟩

private lemma worstCaseExpectedCost_perturbed_le {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t) {m : Demand → Fin T → ℝ}
    (hm_compat : ∀ j t, P.demandLow j t ≤ m j t + P.meanRadius j t ∧
      m j t - P.meanRadius j t ≤ P.demandHigh j t)
    {L : ℝ} (hL_nn : 0 ≤ L)
    (hLip : ∀ {y₁ y₂ : Supply → Fin T → ℝ} {ξ₁ ξ₂ : Demand → Fin T → ℝ},
      (∀ i t, 0 ≤ y₁ i t) → (∀ i t, 0 ≤ y₂ i t) →
      (∀ j t, 0 ≤ ξ₁ j t) → (∀ j t, 0 ≤ ξ₂ j t) →
      |recourseValue P y₁ ξ₁ - recourseValue P y₂ ξ₂| ≤
        L * (∑ i, ∑ t, |y₁ i t - y₂ i t| + ∑ j, ∑ t, |ξ₁ j t - ξ₂ j t|))
    {δ : ℝ} (hδ : 0 < δ) :
    worstCaseExpectedCost (perturbedProgram P δ) m y ≤
      worstCaseExpectedCost P m y + L * ((Fintype.card Demand : ℝ) * (T : ℝ)) * δ := by
  classical
  let Q := perturbedProgram P δ
  have hQ := isWellPosedProgram_perturbedProgram hP hδ.le
  let ξ_mid : Demand → Fin T → ℝ :=
    fun j t ↦ max (P.demandLow j t) (min (P.demandHigh j t) (m j t))
  have hξ_mid_supp : ξ_mid ∈ demandSupport P := mem_demandSupport_iff.mpr fun j t ↦
    ⟨le_max_left _ _, max_le (hP.demandLow_le_demandHigh j t) (min_le_left _ _)⟩
  have hξ_mid_bds : ∀ j t, m j t - P.meanRadius j t ≤ ξ_mid j t ∧
      ξ_mid j t ≤ m j t + P.meanRadius j t := fun j t ↦ by
    have hrad := hP.meanRadius_nonneg j t
    obtain ⟨hc1, hc2⟩ := hm_compat j t
    dsimp [ξ_mid]
    exact ⟨le_trans (le_min hc2 (by linarith)) (le_max_right _ _),
      max_le hc1 ((min_le_right _ _).trans (by linarith))⟩
  have hne_q : (ambiguitySet Q m).Nonempty := by
    have hsupp_q : ξ_mid ∈ demandSupport Q := by
      simpa [Q, demandSupport_perturbedProgram] using hξ_mid_supp
    refine ⟨Measure.dirac ξ_mid, dirac_mem_ambiguitySet_iff.mpr ⟨hsupp_q, fun j t ↦ ?_⟩⟩
    dsimp [Q, perturbedProgram]
    exact ⟨by linarith [(hξ_mid_bds j t).1], by linarith [(hξ_mid_bds j t).2]⟩
  rw [worstCaseExpectedCost_def]
  refine csSup_le (hne_q.image _) ?_
  rintro _ ⟨μ, hμ, rfl⟩
  obtain ⟨hprob, hsupp, hbds⟩ := mem_ambiguitySet_iff.mp hμ
  let a : Demand → Fin T → ℝ := fun j t ↦ ∫ ξ, ξ j t ∂μ
  have ha_supp : ∀ j t, P.demandLow j t ≤ a j t ∧ a j t ≤ P.demandHigh j t := fun j t ↦ by
    have hint := integrable_eval_of_support Q hsupp j t
    have hconst : ∫ _ : Demand → Fin T → ℝ, P.demandLow j t ∂μ = P.demandLow j t := by
      rw [integral_const, smul_eq_mul, measureReal_def, hprob.measure_univ, ENNReal.toReal_one,
        one_mul]
    have hconstH : ∫ _ : Demand → Fin T → ℝ, P.demandHigh j t ∂μ = P.demandHigh j t := by
      rw [integral_const, smul_eq_mul, measureReal_def, hprob.measure_univ, ENNReal.toReal_one,
        one_mul]
    refine ⟨?_, ?_⟩
    · have h1 := integral_mono_ae (integrable_const (P.demandLow j t)) hint
        ((ae_iff.mpr hsupp).mono fun ξ hξ ↦ (mem_demandSupport_iff.mp hξ j t).1)
      rwa [hconst] at h1
    · have h2 := integral_mono_ae hint (integrable_const (P.demandHigh j t))
        ((ae_iff.mpr hsupp).mono fun ξ hξ ↦ (mem_demandSupport_iff.mp hξ j t).2)
      rwa [hconstH] at h2
  let a' : Demand → Fin T → ℝ := fun j t ↦
    max (m j t - P.meanRadius j t) (min (m j t + P.meanRadius j t) (a j t))
  have ha'_mem : ∀ j t, m j t - P.meanRadius j t ≤ a' j t ∧ a' j t ≤ m j t + P.meanRadius j t :=
    fun j t ↦ by
      have hrad := hP.meanRadius_nonneg j t
      dsimp [a']; exact ⟨le_max_left _ _, max_le (by linarith) (min_le_left _ _)⟩
  have ha'_supp : ∀ j t, P.demandLow j t ≤ a' j t ∧ a' j t ≤ P.demandHigh j t := fun j t ↦ by
    dsimp [a']
    exact ⟨le_max_of_le_right (le_min (hm_compat j t).1 (ha_supp j t).1),
      max_le (hm_compat j t).2 ((min_le_right _ _).trans (ha_supp j t).2)⟩
  have ha_dist : ∀ j t, |a j t - a' j t| ≤ δ := fun j t ↦ by
    obtain ⟨hlo, hhi⟩ := hbds j t
    dsimp [Q, perturbedProgram] at hlo hhi
    dsimp [a']; rw [abs_le]
    by_cases h1 : a j t ≤ m j t + P.meanRadius j t
    · rw [min_eq_right h1]
      by_cases h2 : m j t - P.meanRadius j t ≤ a j t
      · rw [max_eq_right h2, sub_self]; exact ⟨by linarith, hδ.le⟩
      · push Not at h2; rw [max_eq_left h2.le]; constructor <;> linarith
    · push Not at h1
      rw [min_eq_left h1.le, max_eq_right (by linarith [hP.meanRadius_nonneg j t])]
      constructor <;> linarith
  let coordMap (j : Demand) (t : Fin T) (x : ℝ) : ℝ :=
    if a' j t ≤ a j t then
      if a j t = P.demandLow j t then x
      else P.demandLow j t +
        ((a' j t - P.demandLow j t) / (a j t - P.demandLow j t)) * (x - P.demandLow j t)
    else
      if a j t = P.demandHigh j t then x
      else P.demandHigh j t -
        ((P.demandHigh j t - a' j t) / (P.demandHigh j t - a j t)) * (P.demandHigh j t - x)
  let Φ : (Demand → Fin T → ℝ) → (Demand → Fin T → ℝ) := fun ξ j t ↦ coordMap j t (ξ j t)
  have hΦ_cont : Continuous Φ := continuous_pi fun j ↦ continuous_pi fun t ↦
    (continuous_coordMap_aux (P.demandLow j t) (P.demandHigh j t) (a j t) (a' j t)).comp
      (continuous_eval_demand j t)
  have hΦ_supp : ∀ ξ ∈ demandSupport P, Φ ξ ∈ demandSupport P := fun ξ hξ ↦
    mem_demandSupport_iff.mpr fun j t ↦
      (coord_pushforward_bound (P.demandLow j t) (P.demandHigh j t) (a j t) (a' j t)
        (ξ j t) (mem_demandSupport_iff.mp hξ j t).1 (mem_demandSupport_iff.mp hξ j t).2
        (ha_supp j t).1 (ha_supp j t).2 (ha'_supp j t).1 (ha'_supp j t).2).1
  let μ' : Measure (Demand → Fin T → ℝ) := μ.map Φ
  have hμ'_prob : IsProbabilityMeasure μ' := ⟨by
    rw [Measure.map_apply hΦ_cont.measurable MeasurableSet.univ, Set.preimage_univ,
      hprob.measure_univ]⟩
  have hμ'_supp : μ' (demandSupport P)ᶜ = 0 := by
    rw [Measure.map_apply hΦ_cont.measurable (measurableSet_demandSupport P).compl]
    have hsub : Φ ⁻¹' (demandSupport P)ᶜ ⊆ (demandSupport Q)ᶜ := fun ξ hξ hmem ↦ by
      have hmem' : ξ ∈ demandSupport P := by
        simpa [Q, demandSupport_perturbedProgram] using hmem
      exact hξ (hΦ_supp ξ hmem')
    exact measure_mono_null hsub hsupp
  have hμ'_bds : ∀ j t, m j t - P.meanRadius j t ≤ (∫ ξ, ξ j t ∂μ') ∧
      (∫ ξ, ξ j t ∂μ') ≤ m j t + P.meanRadius j t := by
    intro j t
    have hint_e' : Integrable (fun ξ : Demand → Fin T → ℝ ↦ ξ j t) μ' :=
      integrable_eval_of_support P hμ'_supp j t
    rw [integral_map hΦ_cont.aemeasurable hint_e'.aestronglyMeasurable]
    have hint_eval := integrable_eval_of_support Q hsupp j t
    have heval_eq : ∫ ξ, Φ ξ j t ∂μ = a' j t := by
      dsimp [Φ, coordMap]; split_ifs with h1 h2 h3
      · have heq : a' j t = a j t := le_antisymm h1 (h2.symm ▸ (ha'_supp j t).1)
        rw [heq]
      · have hpos : a j t - P.demandLow j t ≠ 0 := sub_ne_zero.mpr h2
        let c : ℝ := (a' j t - P.demandLow j t) / (a j t - P.demandLow j t)
        have hlin : (fun ξ : Demand → Fin T → ℝ ↦
            P.demandLow j t + c * (ξ j t - P.demandLow j t)) =
            fun ξ ↦ (P.demandLow j t - c * P.demandLow j t) + c * ξ j t := by ext ξ; ring
        rw [show (∫ ξ, P.demandLow j t +
              (a' j t - P.demandLow j t) / (a j t - P.demandLow j t) *
                (ξ j t - P.demandLow j t) ∂μ) =
            ∫ ξ, (P.demandLow j t - c * P.demandLow j t) + c * ξ j t ∂μ from
            congr_arg (fun f ↦ ∫ ξ, f ξ ∂μ) hlin,
          integral_add (integrable_const _) (hint_eval.const_mul c),
          integral_const, integral_const_mul, smul_eq_mul, measureReal_def, hprob.measure_univ,
          ENNReal.toReal_one, one_mul]
        change (P.demandLow j t - c * P.demandLow j t) + c * a j t = a' j t
        have hcalc : (P.demandLow j t - c * P.demandLow j t) + c * a j t =
            P.demandLow j t + c * (a j t - P.demandLow j t) := by ring
        rw [hcalc]; dsimp [c]; rw [div_mul_cancel₀ _ hpos]; ring
      · push Not at h1
        exact absurd h1 ((ha'_supp j t).2.trans h3.symm.le).not_gt
      · have hpos : P.demandHigh j t - a j t ≠ 0 := sub_ne_zero.mpr (Ne.symm h3)
        let c : ℝ := (P.demandHigh j t - a' j t) / (P.demandHigh j t - a j t)
        have hlin : (fun ξ : Demand → Fin T → ℝ ↦
            P.demandHigh j t - c * (P.demandHigh j t - ξ j t)) =
            fun ξ ↦ (P.demandHigh j t - c * P.demandHigh j t) + c * ξ j t := by ext ξ; ring
        rw [show (∫ ξ, P.demandHigh j t -
              (P.demandHigh j t - a' j t) / (P.demandHigh j t - a j t) *
                (P.demandHigh j t - ξ j t) ∂μ) =
            ∫ ξ, (P.demandHigh j t - c * P.demandHigh j t) + c * ξ j t ∂μ from
            congr_arg (fun f ↦ ∫ ξ, f ξ ∂μ) hlin,
          integral_add (integrable_const _) (hint_eval.const_mul c),
          integral_const, integral_const_mul, smul_eq_mul, measureReal_def, hprob.measure_univ,
          ENNReal.toReal_one, one_mul]
        change (P.demandHigh j t - c * P.demandHigh j t) + c * a j t = a' j t
        have hcalc : (P.demandHigh j t - c * P.demandHigh j t) + c * a j t =
            P.demandHigh j t - c * (P.demandHigh j t - a j t) := by ring
        rw [hcalc]; dsimp [c]; rw [div_mul_cancel₀ _ hpos]; ring
    rw [heval_eq]; exact ha'_mem j t
  have hμ'_mem : μ' ∈ ambiguitySet P m := mem_ambiguitySet_iff.mpr ⟨hμ'_prob, hμ'_supp, hμ'_bds⟩
  have hint_rec_μ : Integrable (recourseValue P y) μ := by
    simpa [Q, recourseValue_perturbedProgram] using
      integrable_recourseValue_of_mem_ambiguitySet hQ hy hμ
  have hint_rec_μ' : Integrable (recourseValue P y) μ' :=
    integrable_recourseValue_of_mem_ambiguitySet hP hy hμ'_mem
  have haesm : AEStronglyMeasurable (recourseValue P y) μ' := hint_rec_μ'.aestronglyMeasurable
  have hint_comp : Integrable (fun ξ ↦ recourseValue P y (Φ ξ)) μ :=
    (integrable_map_measure haesm hΦ_cont.aemeasurable).mp hint_rec_μ'
  have hcoord_int_able : ∀ j t, Integrable (fun ξ ↦ |ξ j t - Φ ξ j t|) μ := fun j t ↦ by
    have h_eval := integrable_eval_of_support Q hsupp j t
    have hm_p := (integrable_eval_of_support P hμ'_supp j t).aestronglyMeasurable
    have h_phi : Integrable (fun ξ ↦ Φ ξ j t) μ :=
      (integrable_map_measure hm_p hΦ_cont.aemeasurable).mp
        (integrable_eval_of_support P hμ'_supp j t)
    exact (h_eval.sub h_phi).abs
  have hcoord_int : ∀ j t, ∫ ξ, |ξ j t - Φ ξ j t| ∂μ = |a j t - a' j t| := fun j t ↦ by
    have hint_eval := integrable_eval_of_support Q hsupp j t
    have h1 : ∀ᵐ ξ ∂μ, |ξ j t - Φ ξ j t| =
        if a' j t ≤ a j t then
          if a j t = P.demandLow j t then 0
          else (1 - (a' j t - P.demandLow j t) / (a j t - P.demandLow j t)) *
            (ξ j t - P.demandLow j t)
        else
          if a j t = P.demandHigh j t then 0
          else (1 - (P.demandHigh j t - a' j t) / (P.demandHigh j t - a j t)) *
            (P.demandHigh j t - ξ j t) := by
      refine (ae_iff.mpr hsupp).mono fun ξ hξ ↦ ?_
      have hξ' : ξ ∈ demandSupport P := by
        simpa [Q, demandSupport_perturbedProgram] using hξ
      have hcb := coord_pushforward_bound (P.demandLow j t) (P.demandHigh j t) (a j t) (a' j t)
        (ξ j t) (mem_demandSupport_iff.mp hξ' j t).1 (mem_demandSupport_iff.mp hξ' j t).2
        (ha_supp j t).1 (ha_supp j t).2 (ha'_supp j t).1 (ha'_supp j t).2
      split_ifs with h1 h2 h3
      · have h1' : a' j t ≤ P.demandLow j t := h2 ▸ h1
        have hcm : coordMap j t (ξ j t) = ξ j t := by
          dsimp [coordMap]
          simp only [h2, h1', ↓reduceIte]
        change |ξ j t - coordMap j t (ξ j t)| = 0
        rw [hcm, sub_self, abs_zero]
      · exact (hcb.2.1 h1 h2).2
      · push Not at h1
        exact absurd h1 ((ha'_supp j t).2.trans h3.symm.le).not_gt
      · push Not at h1; exact (hcb.2.2 h1 h3).2
    rw [integral_congr_ae h1]
    split_ifs with h1 h2 h3
    · have heq : a' j t = a j t := le_antisymm h1 (h2.symm ▸ (ha'_supp j t).1)
      simp [heq]
    · rw [integral_const_mul, integral_sub hint_eval (integrable_const _),
        integral_const, smul_eq_mul, measureReal_def, hprob.measure_univ,
        ENNReal.toReal_one, one_mul]
      have hpos : 0 < a j t - P.demandLow j t :=
        sub_pos.mpr (lt_of_le_of_ne (ha_supp j t).1 (Ne.symm h2))
      have hd : (1 - (a' j t - P.demandLow j t) / (a j t - P.demandLow j t)) *
          (a j t - P.demandLow j t) = a j t - a' j t := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']; ring
      rw [hd, abs_of_nonneg (sub_nonneg.mpr h1)]
    · push Not at h1
      exact absurd h1 ((ha'_supp j t).2.trans h3.symm.le).not_gt
    · push Not at h1
      rw [integral_const_mul, integral_sub (integrable_const _) hint_eval,
        integral_const, smul_eq_mul, measureReal_def, hprob.measure_univ,
        ENNReal.toReal_one, one_mul]
      have hpos : 0 < P.demandHigh j t - a j t :=
        sub_pos.mpr (lt_of_le_of_ne (ha_supp j t).2 h3)
      have hd : (1 - (P.demandHigh j t - a' j t) / (P.demandHigh j t - a j t)) *
          (P.demandHigh j t - a j t) = a' j t - a j t := by
        rw [sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne']; ring
      rw [hd, abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr h1.le)]
  have hbound_ae : ∀ᵐ ξ ∂μ, recourseValue P y ξ - recourseValue P y (Φ ξ) ≤
      L * ∑ j : Demand, ∑ t : Fin T, |ξ j t - Φ ξ j t| := by
    refine (ae_iff.mpr hsupp).mono fun ξ hξ ↦ ?_
    have hξ' : ξ ∈ demandSupport P := by
      simpa [Q, demandSupport_perturbedProgram] using hξ
    have hξ_nn : ∀ j t, 0 ≤ ξ j t :=
      fun j t ↦ (hP.demandLow_nonneg j t).trans (mem_demandSupport_iff.mp hξ' j t).1
    have hΦ_nn : ∀ j t, 0 ≤ Φ ξ j t :=
      fun j t ↦ (hP.demandLow_nonneg j t).trans (mem_demandSupport_iff.mp (hΦ_supp ξ hξ') j t).1
    have hL := hLip hy hy hξ_nn hΦ_nn
    have hy_zero : (∑ i : Supply, ∑ t : Fin T, |y i t - y i t|) = 0 := by simp
    rw [hy_zero, zero_add] at hL
    exact (le_abs_self _).trans hL
  have hint_rhs : Integrable (fun ξ ↦ L * ∑ j : Demand, ∑ t : Fin T, |ξ j t - Φ ξ j t|) μ :=
    (integrable_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun t _ ↦
      hcoord_int_able j t).const_mul L
  have hsub_dir : ∫ ξ, recourseValue P y ξ ∂μ - ∫ ξ, recourseValue P y ξ ∂μ' ≤
      L * ((Fintype.card Demand : ℝ) * (T : ℝ)) * δ := by
    rw [show (∫ ξ, recourseValue P y ξ ∂μ') = ∫ ξ, recourseValue P y (Φ ξ) ∂μ from
      integral_map hΦ_cont.aemeasurable haesm, ← integral_sub hint_rec_μ hint_comp]
    calc ∫ ξ, (recourseValue P y ξ - recourseValue P y (Φ ξ)) ∂μ
        ≤ ∫ ξ, (L * ∑ j : Demand, ∑ t : Fin T, |ξ j t - Φ ξ j t|) ∂μ :=
          integral_mono_ae (hint_rec_μ.sub hint_comp) hint_rhs hbound_ae
      _ = L * ∑ j : Demand, ∑ t : Fin T, ∫ ξ, |ξ j t - Φ ξ j t| ∂μ := by
          rw [integral_const_mul]
          congr 1
          rw [integral_finsetSum _ fun j _ ↦ integrable_finsetSum _ fun t _ ↦
            hcoord_int_able j t]
          exact Finset.sum_congr rfl fun j _ ↦ integral_finsetSum _ fun t _ ↦
            hcoord_int_able j t
      _ = L * ∑ j : Demand, ∑ t : Fin T, |a j t - a' j t| := by
          congr 1
          exact Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun t _ ↦ hcoord_int j t
      _ ≤ L * ((Fintype.card Demand : ℝ) * (T : ℝ) * δ) := by
          refine mul_le_mul_of_nonneg_left ?_ hL_nn
          refine (Finset.sum_le_sum fun j _ ↦ Finset.sum_le_sum fun t _ ↦ ha_dist j t).trans_eq ?_
          simp [mul_assoc]
      _ = L * ((Fintype.card Demand : ℝ) * (T : ℝ)) * δ := by ring
  have hle_sup : ∫ ξ, recourseValue P y ξ ∂μ' ≤ worstCaseExpectedCost P m y :=
    integral_recourseValue_le_worstCaseExpectedCost hP hy hμ'_mem
  have hrec_q : recourseValue Q y = recourseValue P y := recourseValue_perturbedProgram P δ y
  rw [hrec_q]; linarith

private lemma continuous_dualSupAlpha {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t) :
    Continuous (fun p : (Demand → Fin T → ℝ) × (Demand → Fin T → ℝ) ↦
      sSup ((fun ξ ↦ recourseValue P y ξ -
        ∑ t : Fin T, ∑ j : Demand, (p.1 j t - p.2 j t) * ξ j t) '' demandSupport P)) := by
  let M : ℝ := ∑ t : Fin T, ∑ j : Demand, P.demandHigh j t
  rw [Metric.continuous_iff]
  rintro ⟨a₁, a₂⟩ ε hε
  let N : ℝ := 2 * ((Fintype.card Demand : ℝ) * (T : ℝ)) * (M + 1) + 1
  have hM_nn : 0 ≤ M := Finset.sum_nonneg fun t _ ↦ Finset.sum_nonneg fun j _ ↦
    (hP.demandLow_nonneg j t).trans (hP.demandLow_le_demandHigh j t)
  have hN_pos : 0 < N := by dsimp [N]; positivity
  refine ⟨ε / N, div_pos hε hN_pos, fun ⟨b₁, b₂⟩ hdist ↦ ?_⟩
  rw [Real.dist_eq]
  have hdiff_pt : ∀ ξ ∈ demandSupport P,
      |(recourseValue P y ξ - ∑ t : Fin T, ∑ j : Demand, (b₁ j t - b₂ j t) * ξ j t) -
        (recourseValue P y ξ - ∑ t : Fin T, ∑ j : Demand, (a₁ j t - a₂ j t) * ξ j t)| ≤
      (N - 1) * dist (b₁, b₂) (a₁, a₂) := by
    intro ξ hξ
    have hξ_bound : ∀ j t, |ξ j t| ≤ M := fun j t ↦ by
      rw [abs_of_nonneg ((hP.demandLow_nonneg j t).trans (mem_demandSupport_iff.mp hξ j t).1)]
      refine (mem_demandSupport_iff.mp hξ j t).2.trans ?_
      have h1 : P.demandHigh j t ≤ ∑ j' : Demand, P.demandHigh j' t :=
        Finset.single_le_sum (fun j' _ ↦
          (hP.demandLow_nonneg j' t).trans (hP.demandLow_le_demandHigh j' t)) (Finset.mem_univ j)
      exact h1.trans (Finset.single_le_sum (fun t' _ ↦ Finset.sum_nonneg fun j' _ ↦
        (hP.demandLow_nonneg j' t').trans (hP.demandLow_le_demandHigh j' t')) (Finset.mem_univ t))
    have hb1 : ∀ j t, |b₁ j t - a₁ j t| ≤ dist (b₁, b₂) (a₁, a₂) := fun j t ↦ by
      rw [← Real.dist_eq]
      exact ((dist_le_pi_dist (b₁ j) (a₁ j) t).trans (dist_le_pi_dist b₁ a₁ j)).trans
        (le_max_left _ _)
    have hb2 : ∀ j t, |b₂ j t - a₂ j t| ≤ dist (b₁, b₂) (a₁, a₂) := fun j t ↦ by
      rw [← Real.dist_eq]
      exact ((dist_le_pi_dist (b₂ j) (a₂ j) t).trans (dist_le_pi_dist b₂ a₂ j)).trans
        (le_max_right _ _)
    have heq : (recourseValue P y ξ - ∑ t : Fin T, ∑ j : Demand, (b₁ j t - b₂ j t) * ξ j t) -
          (recourseValue P y ξ - ∑ t : Fin T, ∑ j : Demand, (a₁ j t - a₂ j t) * ξ j t) =
        ∑ t : Fin T, ∑ j : Demand, ((a₁ j t - b₁ j t) - (a₂ j t - b₂ j t)) * ξ j t := by
      have hcancel : (recourseValue P y ξ - ∑ t : Fin T, ∑ j : Demand, (b₁ j t - b₂ j t) * ξ j t) -
          (recourseValue P y ξ - ∑ t : Fin T, ∑ j : Demand, (a₁ j t - a₂ j t) * ξ j t) =
          (∑ t : Fin T, ∑ j : Demand, (a₁ j t - a₂ j t) * ξ j t) -
            (∑ t : Fin T, ∑ j : Demand, (b₁ j t - b₂ j t) * ξ j t) := by ring
      rw [hcancel, ← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun t _ ↦ ?_
      rw [← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    rw [heq]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    calc ∑ t : Fin T, |∑ j : Demand, ((a₁ j t - b₁ j t) - (a₂ j t - b₂ j t)) * ξ j t|
        ≤ ∑ t : Fin T, ∑ j : Demand, (2 * dist (b₁, b₂) (a₁, a₂)) * M := by
          refine Finset.sum_le_sum fun t _ ↦ (Finset.abs_sum_le_sum_abs _ _).trans
            (Finset.sum_le_sum fun j _ ↦ ?_)
          rw [abs_mul]
          have ha1 : |a₁ j t - b₁ j t| ≤ dist (b₁, b₂) (a₁, a₂) := by
            rw [abs_sub_comm]; exact hb1 j t
          have ha2 : |a₂ j t - b₂ j t| ≤ dist (b₁, b₂) (a₁, a₂) := by
            rw [abs_sub_comm]; exact hb2 j t
          have htri : |(a₁ j t - b₁ j t) - (a₂ j t - b₂ j t)| ≤ 2 * dist (b₁, b₂) (a₁, a₂) :=
            (abs_sub _ _).trans (by linarith)
          exact mul_le_mul htri (hξ_bound j t) (abs_nonneg _) (by positivity)
      _ = 2 * ((Fintype.card Demand : ℝ) * (T : ℝ)) * M * dist (b₁, b₂) (a₁, a₂) := by
          simp; ring
      _ ≤ (N - 1) * dist (b₁, b₂) (a₁, a₂) := by
          refine mul_le_mul_of_nonneg_right ?_ dist_nonneg
          dsimp [N]; nlinarith
  have hbdd_set : ∀ (p₁ p₂ : Demand → Fin T → ℝ), BddAbove ((fun ξ ↦ recourseValue P y ξ -
      ∑ t : Fin T, ∑ j : Demand, (p₁ j t - p₂ j t) * ξ j t) '' demandSupport P) := by
    intro p₁ p₂
    have hsub : demandSupport P ⊆ {ξ : Demand → Fin T → ℝ | ∀ j t, 0 ≤ ξ j t} :=
      fun ξ hξ j t ↦ (hP.demandLow_nonneg j t).trans (mem_demandSupport_iff.mp hξ j t).1
    have hlin_cont : Continuous (fun ξ : Demand → Fin T → ℝ ↦
        ∑ t : Fin T, ∑ j : Demand, (p₁ j t - p₂ j t) * ξ j t) :=
      continuous_finsetSum Finset.univ fun t _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
        continuous_const.mul (continuous_eval_demand j t)
    have hc := ((continuousOn_recourseValue_xi P hy).mono hsub).sub hlin_cont.continuousOn
    exact (isCompact_demandSupport P).bddAbove_image hc
  have hs1 : sSup ((fun ξ ↦ recourseValue P y ξ -
        ∑ t : Fin T, ∑ j : Demand, (b₁ j t - b₂ j t) * ξ j t) '' demandSupport P) ≤
      sSup ((fun ξ ↦ recourseValue P y ξ -
        ∑ t : Fin T, ∑ j : Demand, (a₁ j t - a₂ j t) * ξ j t) '' demandSupport P) +
        (N - 1) * dist (b₁, b₂) (a₁, a₂) := by
    refine csSup_le ((demandSupport_nonempty hP.demandLow_le_demandHigh).image _) ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    have h1 := (abs_le.mp (hdiff_pt ξ hξ)).2
    have h2 := le_csSup (hbdd_set a₁ a₂) ⟨ξ, hξ, rfl⟩
    linarith
  have hs2 : sSup ((fun ξ ↦ recourseValue P y ξ -
        ∑ t : Fin T, ∑ j : Demand, (a₁ j t - a₂ j t) * ξ j t) '' demandSupport P) ≤
      sSup ((fun ξ ↦ recourseValue P y ξ -
        ∑ t : Fin T, ∑ j : Demand, (b₁ j t - b₂ j t) * ξ j t) '' demandSupport P) +
        (N - 1) * dist (b₁, b₂) (a₁, a₂) := by
    refine csSup_le ((demandSupport_nonempty hP.demandLow_le_demandHigh).image _) ?_
    rintro _ ⟨ξ, hξ, rfl⟩
    have h1 := (abs_le.mp (hdiff_pt ξ hξ)).1
    have h2 := le_csSup (hbdd_set b₁ b₂) ⟨ξ, hξ, rfl⟩
    linarith
  have hd_nn : 0 ≤ dist (b₁, b₂) (a₁, a₂) := dist_nonneg
  have h3 : (N - 1) * dist (b₁, b₂) (a₁, a₂) ≤ N * dist (b₁, b₂) (a₁, a₂) :=
    mul_le_mul_of_nonneg_right (by linarith) hd_nn
  have h4 : N * dist (b₁, b₂) (a₁, a₂) < N * (ε / N) := mul_lt_mul_of_pos_left hdist hN_pos
  have h5 : N * (ε / N) = ε := mul_div_cancel₀ ε hN_pos.ne'
  rw [abs_lt]; constructor <;> linarith

/-- Unconditional moment strong duality: for any well-posed program `P`, `y ≥ 0`, and compatible
moment `m` (`ambiguitySet P m` nonempty), there exists an optimal dual multiplier `(α, β₁, β₂)`
with `0 ≤ β₁, β₂ ≤ validBetaBound P` attaining `worstCaseExpectedCost P m y`. -/
theorem exists_momentDualObjective_eq_worstCaseExpectedCost {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t) {m : Demand → Fin T → ℝ}
    (hne : (ambiguitySet P m).Nonempty) :
    ∃ α : ℝ, ∃ β₁ β₂ : Demand → Fin T → ℝ,
      IsMomentDualFeasible P y α β₁ β₂ ∧
      (∀ j t, β₁ j t ≤ validBetaBound P t ∧ β₂ j t ≤ validBetaBound P t) ∧
      momentDualObjective P m α β₁ β₂ = worstCaseExpectedCost P m y := by
  classical
  have hm_compat := (ambiguitySet_nonempty_iff hP).mp hne
  have hstep (n : ℕ) : ∃ α_n : ℝ, ∃ β₁_n β₂_n : Demand → Fin T → ℝ,
      IsMomentDualFeasible P y α_n β₁_n β₂_n ∧
      (∀ j t, β₁_n j t ≤ validBetaBound P t ∧ β₂_n j t ≤ validBetaBound P t) ∧
      momentDualObjective (perturbedProgram P (1 / ((n : ℝ) + 1))) m α_n β₁_n β₂_n =
        worstCaseExpectedCost (perturbedProgram P (1 / ((n : ℝ) + 1))) m y :=
    momentDual_perturbed_step hP hy hm_compat (by positivity)
  choose α_n β₁_n β₂_n h_step_spec using hstep
  obtain ⟨L, hL_nn, hLip⟩ := exists_lipschitz_recourseValue_pair P
  have hconv : ∀ n : ℕ, worstCaseExpectedCost (perturbedProgram P (1 / ((n : ℝ) + 1))) m y ≤
      worstCaseExpectedCost P m y +
        L * ((Fintype.card Demand : ℝ) * (T : ℝ)) * (1 / ((n : ℝ) + 1)) := fun n ↦
    worstCaseExpectedCost_perturbed_le hP hy hm_compat hL_nn hLip (by positivity)
  let K_β : Set ((Demand → Fin T → ℝ) × (Demand → Fin T → ℝ)) :=
    (Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun t ↦ Set.Icc 0 (validBetaBound P t)) ×ˢ
    (Set.pi Set.univ fun _ ↦ Set.pi Set.univ fun t ↦ Set.Icc 0 (validBetaBound P t))
  have hK_comp : IsCompact K_β :=
    (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc).prod
      (isCompact_univ_pi fun _ ↦ isCompact_univ_pi fun _ ↦ isCompact_Icc)
  have hmem_K : ∀ n, (β₁_n n, β₂_n n) ∈ K_β := fun n ↦
    ⟨fun j _ t _ ↦ ⟨(h_step_spec n).1.1 j t, ((h_step_spec n).2.1 j t).1⟩,
     fun j _ t _ ↦ ⟨(h_step_spec n).1.2.1 j t, ((h_step_spec n).2.1 j t).2⟩⟩
  obtain ⟨⟨β₁_star, β₂_star⟩, hmem_star, φ, hφ_mono, hφ_lim⟩ := hK_comp.tendsto_subseq hmem_K
  let g_inf (p : (Demand → Fin T → ℝ) × (Demand → Fin T → ℝ)) : ℝ :=
    sSup ((fun ξ ↦ recourseValue P y ξ -
      ∑ t : Fin T, ∑ j : Demand, (p.1 j t - p.2 j t) * ξ j t) '' demandSupport P)
  have hg_cont : Continuous g_inf := continuous_dualSupAlpha hP hy
  let α_star : ℝ := g_inf (β₁_star, β₂_star)
  have hfeas_star : IsMomentDualFeasible P y α_star β₁_star β₂_star := by
    refine ⟨fun j t ↦ (hmem_star.1 j trivial t trivial).1,
      fun j t ↦ (hmem_star.2 j trivial t trivial).1, fun ξ hξ ↦ ?_⟩
    have hbdd_set : BddAbove ((fun ξ ↦ recourseValue P y ξ -
        ∑ t : Fin T, ∑ j : Demand, (β₁_star j t - β₂_star j t) * ξ j t) '' demandSupport P) := by
      have hsub : demandSupport P ⊆ {ξ : Demand → Fin T → ℝ | ∀ j t, 0 ≤ ξ j t} :=
        fun ξ hξ j t ↦ (hP.demandLow_nonneg j t).trans (mem_demandSupport_iff.mp hξ j t).1
      have hlin_cont : Continuous (fun ξ : Demand → Fin T → ℝ ↦
          ∑ t : Fin T, ∑ j : Demand, (β₁_star j t - β₂_star j t) * ξ j t) :=
        continuous_finsetSum Finset.univ fun t _ ↦ continuous_finsetSum Finset.univ fun j _ ↦
          continuous_const.mul (continuous_eval_demand j t)
      have hc := ((continuousOn_recourseValue_xi P hy).mono hsub).sub hlin_cont.continuousOn
      exact (isCompact_demandSupport P).bddAbove_image hc
    have hle := le_csSup hbdd_set ⟨ξ, hξ, rfl⟩
    dsimp [α_star, g_inf] at hle ⊢; linarith
  have hbd_star : ∀ j t, β₁_star j t ≤ validBetaBound P t ∧ β₂_star j t ≤ validBetaBound P t :=
    fun j t ↦ ⟨(hmem_star.1 j trivial t trivial).2, (hmem_star.2 j trivial t trivial).2⟩
  have hlim_dual : Filter.Tendsto (fun k ↦ momentDualObjective P m (g_inf (β₁_n (φ k), β₂_n (φ k)))
        (β₁_n (φ k)) (β₂_n (φ k))) Filter.atTop
      (nhds (momentDualObjective P m α_star β₁_star β₂_star)) := by
    have hcont_sum : Continuous (fun p : (Demand → Fin T → ℝ) × (Demand → Fin T → ℝ) ↦
        ∑ t : Fin T, ∑ j : Demand,
          (p.1 j t * (m j t + P.meanRadius j t) - p.2 j t * (m j t - P.meanRadius j t))) := by
      refine continuous_finsetSum Finset.univ fun t _ ↦
        continuous_finsetSum Finset.univ fun j _ ↦ ?_
      have c1 : Continuous (fun p : (Demand → Fin T → ℝ) × (Demand → Fin T → ℝ) ↦ p.1 j t) :=
        (continuous_eval_demand j t).comp continuous_fst
      have c2 : Continuous (fun p : (Demand → Fin T → ℝ) × (Demand → Fin T → ℝ) ↦ p.2 j t) :=
        (continuous_eval_demand j t).comp continuous_snd
      exact (c1.mul continuous_const).sub (c2.mul continuous_const)
    have hcont_obj : Continuous (fun p : (Demand → Fin T → ℝ) × (Demand → Fin T → ℝ) ↦
        momentDualObjective P m (g_inf p) p.1 p.2) := by
      change Continuous (fun p : (Demand → Fin T → ℝ) × (Demand → Fin T → ℝ) ↦
        g_inf p + ∑ t : Fin T, ∑ j : Demand,
          (p.1 j t * (m j t + P.meanRadius j t) - p.2 j t * (m j t - P.meanRadius j t)))
      exact hg_cont.add hcont_sum
    exact hcont_obj.continuousAt.tendsto.comp hφ_lim
  have hlim_rhs : Filter.Tendsto (fun k ↦
      worstCaseExpectedCost P m y +
        L * ((Fintype.card Demand : ℝ) * (T : ℝ)) * (1 / ((φ k : ℝ) + 1)))
      Filter.atTop (nhds (worstCaseExpectedCost P m y)) := by
    have ht0 : Filter.Tendsto (fun k : ℕ ↦ (1 : ℝ) / ((φ k : ℝ) + 1)) Filter.atTop (nhds 0) :=
      (tendsto_one_div_add_atTop_nhds_zero_nat.comp hφ_mono.tendsto_atTop)
    have ht1 : Filter.Tendsto (fun k : ℕ ↦
        worstCaseExpectedCost P m y +
          L * ((Fintype.card Demand : ℝ) * (T : ℝ)) * (1 / ((φ k : ℝ) + 1)))
        Filter.atTop (nhds (worstCaseExpectedCost P m y +
          L * ((Fintype.card Demand : ℝ) * (T : ℝ)) * 0)) :=
      tendsto_const_nhds.add (tendsto_const_nhds.mul ht0)
    simpa using ht1
  have hstep_le : ∀ k : ℕ, momentDualObjective P m (g_inf (β₁_n (φ k), β₂_n (φ k)))
        (β₁_n (φ k)) (β₂_n (φ k)) ≤
      worstCaseExpectedCost P m y +
        L * ((Fintype.card Demand : ℝ) * (T : ℝ)) * (1 / ((φ k : ℝ) + 1)) := by
    intro k
    have hg_le : g_inf (β₁_n (φ k), β₂_n (φ k)) ≤ α_n (φ k) := by
      refine csSup_le ((demandSupport_nonempty hP.demandLow_le_demandHigh).image _) ?_
      rintro _ ⟨ξ, hξ, rfl⟩
      have hfeas_k := (h_step_spec (φ k)).1.2.2 ξ hξ
      linarith
    have hm_le : momentDualObjective P m (g_inf (β₁_n (φ k), β₂_n (φ k)))
          (β₁_n (φ k)) (β₂_n (φ k)) ≤
        momentDualObjective (perturbedProgram P (1 / ((φ k : ℝ) + 1))) m
          (α_n (φ k)) (β₁_n (φ k)) (β₂_n (φ k)) := by
      simp only [momentDualObjective_apply, perturbedProgram]
      have hsum_le : ∑ t : Fin T, ∑ j : Demand,
            (β₁_n (φ k) j t * (m j t + P.meanRadius j t) -
              β₂_n (φ k) j t * (m j t - P.meanRadius j t)) ≤
          ∑ t : Fin T, ∑ j : Demand,
            (β₁_n (φ k) j t * (m j t + (P.meanRadius j t + 1 / ((φ k : ℝ) + 1))) -
              β₂_n (φ k) j t * (m j t - (P.meanRadius j t + 1 / ((φ k : ℝ) + 1)))) := by
        refine Finset.sum_le_sum fun t _ ↦ Finset.sum_le_sum fun j _ ↦ ?_
        have hb1 := (h_step_spec (φ k)).1.1 j t
        have hb2 := (h_step_spec (φ k)).1.2.1 j t
        have hpos : (0 : ℝ) ≤ 1 / ((φ k : ℝ) + 1) := by positivity
        nlinarith
      linarith
    exact hm_le.trans ((h_step_spec (φ k)).2.2.le.trans (hconv (φ k)))
  have hle_star : momentDualObjective P m α_star β₁_star β₂_star ≤ worstCaseExpectedCost P m y :=
    le_of_tendsto_of_tendsto' hlim_dual hlim_rhs hstep_le
  have hge_star : worstCaseExpectedCost P m y ≤ momentDualObjective P m α_star β₁_star β₂_star :=
    worstCaseExpectedCost_le_momentDualObjective hP hy hne hfeas_star
  exact ⟨α_star, β₁_star, β₂_star, hfeas_star, hbd_star, le_antisymm hle_star hge_star⟩

/-- Strong moment duality in infimum form: `worstCaseExpectedCost P m y` equals the infimum of
`momentDualObjective P m α β₁ β₂` over all `(α, β₁, β₂)` satisfying `IsMomentDualFeasible P y`. -/
theorem worstCaseExpectedCost_eq_sInf_momentDualObjective {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t) {m : Demand → Fin T → ℝ}
    (hne : (ambiguitySet P m).Nonempty) :
    worstCaseExpectedCost P m y =
      sInf {v : ℝ | ∃ α β₁ β₂, IsMomentDualFeasible P y α β₁ β₂ ∧
        v = momentDualObjective P m α β₁ β₂} := by
  obtain ⟨α_star, β₁_star, β₂_star, hfeas_star, _, heq_star⟩ :=
    exists_momentDualObjective_eq_worstCaseExpectedCost hP hy hne
  have hL : IsLeast {v : ℝ | ∃ α β₁ β₂, IsMomentDualFeasible P y α β₁ β₂ ∧
      v = momentDualObjective P m α β₁ β₂} (worstCaseExpectedCost P m y) := by
    refine ⟨⟨α_star, β₁_star, β₂_star, hfeas_star, heq_star.symm⟩, ?_⟩
    rintro _ ⟨α, β₁, β₂, hfeas, rfl⟩
    exact worstCaseExpectedCost_le_momentDualObjective hP hy hne hfeas
  exact hL.csInf_eq.symm

/-- Strong moment duality with bounded dual multipliers: `worstCaseExpectedCost P m y` equals the
infimum of `momentDualObjective` over dual-feasible `(α, β₁, β₂)` bounded by `validBetaBound P`. -/
theorem worstCaseExpectedCost_eq_sInf_momentDualObjective_bounded {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    {y : Supply → Fin T → ℝ} (hy : ∀ i t, 0 ≤ y i t) {m : Demand → Fin T → ℝ}
    (hne : (ambiguitySet P m).Nonempty) :
    worstCaseExpectedCost P m y =
      sInf {v : ℝ | ∃ α β₁ β₂, IsMomentDualFeasible P y α β₁ β₂ ∧
        (∀ j t, β₁ j t ≤ validBetaBound P t ∧ β₂ j t ≤ validBetaBound P t) ∧
        v = momentDualObjective P m α β₁ β₂} := by
  obtain ⟨α_star, β₁_star, β₂_star, hfeas_star, hbd_star, heq_star⟩ :=
    exists_momentDualObjective_eq_worstCaseExpectedCost hP hy hne
  have hL : IsLeast {v : ℝ | ∃ α β₁ β₂, IsMomentDualFeasible P y α β₁ β₂ ∧
      (∀ j t, β₁ j t ≤ validBetaBound P t ∧ β₂ j t ≤ validBetaBound P t) ∧
      v = momentDualObjective P m α β₁ β₂} (worstCaseExpectedCost P m y) := by
    refine ⟨⟨α_star, β₁_star, β₂_star, hfeas_star, hbd_star, heq_star.symm⟩, ?_⟩
    rintro _ ⟨α, β₁, β₂, hfeas, _, rfl⟩
    exact worstCaseExpectedCost_le_momentDualObjective hP hy hne hfeas
  exact hL.csInf_eq.symm

/-! ### 2. Theorem 1: Monolithic Reformulation -/

/-- Monolithic dualized reformulation with explicit Lipschitz dual multiplier bounds: for any
well-posed program `P` and moment map `μ` making every first-stage feasible `(x, y)` admit a
nonempty ambiguity set, `(x, y)` satisfies `IsRobustOptimal P μ x y` if and only if `(x, y)`
extends to an optimal solution `(x, y, α, β₁, β₂)` of the joint first-stage and moment-dual
minimization problem satisfying `β₁, β₂ ≤ validBetaBound P`. -/
theorem monolithic_reformulation_bounded {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    (μ : (Supply → Fin T → ℝ) → (Supply → Fin T → ℝ) → Demand → Fin T → ℝ)
    (h_ne : ∀ x y, IsFirstStageFeasible P x y → (ambiguitySet P (μ x y)).Nonempty)
    (x y : Supply → Fin T → ℝ) :
    IsRobustOptimal P μ x y ↔
      ∃ α : ℝ, ∃ β₁ β₂ : Demand → Fin T → ℝ,
        IsFirstStageFeasible P x y ∧ IsMomentDualFeasible P y α β₁ β₂ ∧
        (∀ j t, β₁ j t ≤ validBetaBound P t ∧ β₂ j t ≤ validBetaBound P t) ∧
        ∀ x' y' α' β₁' β₂', IsFirstStageFeasible P x' y' →
          IsMomentDualFeasible P y' α' β₁' β₂' →
          firstStageCost P x y + momentDualObjective P (μ x y) α β₁ β₂ ≤
            firstStageCost P x' y' + momentDualObjective P (μ x' y') α' β₁' β₂' := by
  constructor
  · intro hrob
    rcases isRobustOptimal_iff.mp hrob with ⟨hfeas, hopt⟩
    obtain ⟨α, β₁, β₂, hdual, hbd, heq⟩ :=
      exists_momentDualObjective_eq_worstCaseExpectedCost hP hfeas.y_nonneg (h_ne x y hfeas)
    refine ⟨α, β₁, β₂, hfeas, hdual, hbd, fun x' y' α' β₁' β₂' hfeas' hdual' ↦ ?_⟩
    have hle' := worstCaseExpectedCost_le_momentDualObjective hP hfeas'.y_nonneg
      (h_ne x' y' hfeas') hdual'
    have hro := hopt x' y' hfeas'
    rw [robustObjective_apply, robustObjective_apply] at hro
    linarith
  · rintro ⟨α, β₁, β₂, hfeas, hdual, _, hopt⟩
    refine isRobustOptimal_iff.mpr ⟨hfeas, fun x' y' hfeas' ↦ ?_⟩
    obtain ⟨α', β₁', β₂', hdual', _, heq'⟩ :=
      exists_momentDualObjective_eq_worstCaseExpectedCost hP hfeas'.y_nonneg (h_ne x' y' hfeas')
    have hle := worstCaseExpectedCost_le_momentDualObjective hP hfeas.y_nonneg
      (h_ne x y hfeas) hdual
    have hm := hopt x' y' α' β₁' β₂' hfeas' hdual'
    rw [robustObjective_apply, robustObjective_apply]
    linarith

/-- Monolithic dualized reformulation: for any well-posed program `P` and moment map `μ` making
every first-stage feasible `(x, y)` admit a nonempty ambiguity set, `(x, y)` satisfies
`IsRobustOptimal P μ x y` if and only if `(x, y)` extends to an optimal solution `(x, y, α, β₁, β₂)`
of the joint first-stage and moment-dual minimization problem. -/
theorem monolithic_reformulation {Supply Port Demand : Type*}
    [Fintype Supply] [Fintype Port] [Fintype Demand] [Nonempty Port] {T : ℕ}
    {P : HydrogenExpansionProgram Supply Port Demand T} (hP : IsWellPosedProgram P)
    (μ : (Supply → Fin T → ℝ) → (Supply → Fin T → ℝ) → Demand → Fin T → ℝ)
    (h_ne : ∀ x y, IsFirstStageFeasible P x y → (ambiguitySet P (μ x y)).Nonempty)
    (x y : Supply → Fin T → ℝ) :
    IsRobustOptimal P μ x y ↔
      ∃ α : ℝ, ∃ β₁ β₂ : Demand → Fin T → ℝ,
        IsFirstStageFeasible P x y ∧ IsMomentDualFeasible P y α β₁ β₂ ∧
        ∀ x' y' α' β₁' β₂', IsFirstStageFeasible P x' y' →
          IsMomentDualFeasible P y' α' β₁' β₂' →
          firstStageCost P x y + momentDualObjective P (μ x y) α β₁ β₂ ≤
            firstStageCost P x' y' + momentDualObjective P (μ x' y') α' β₁' β₂' := by
  constructor
  · intro hopt
    obtain ⟨α, β₁, β₂, hfeas, hdual, _, hmin⟩ :=
      (monolithic_reformulation_bounded hP μ h_ne x y).mp hopt
    exact ⟨α, β₁, β₂, hfeas, hdual, hmin⟩
  · rintro ⟨α, β₁, β₂, hfeas, hdual, hopt⟩
    refine isRobustOptimal_iff.mpr ⟨hfeas, fun x' y' hfeas' ↦ ?_⟩
    obtain ⟨α', β₁', β₂', hdual', _, heq'⟩ :=
      exists_momentDualObjective_eq_worstCaseExpectedCost hP hfeas'.y_nonneg (h_ne x' y' hfeas')
    have hle := worstCaseExpectedCost_le_momentDualObjective hP hfeas.y_nonneg
      (h_ne x y hfeas) hdual
    have hm := hopt x' y' α' β₁' β₂' hfeas' hdual'
    rw [robustObjective_apply, robustObjective_apply]
    linarith

end Papers.arxiv_2501_03744
