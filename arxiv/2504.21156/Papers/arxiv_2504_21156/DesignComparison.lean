module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ravi Jagadeesan, Davide Viviano,
   "Publication Design with Incentives in Mind", arXiv:2504.21156 (v2),
   https://arxiv.org/abs/2504.21156. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2504_21156.VerifiableDesigns

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-!
# Optimal Comparison of Verifiable Research Designs

This module formalizes the social planner's choice between two verifiable, unbiased, worthwhile
research designs `E` (more precise, costlier) and `O` (noisier, lower-cost):

1. **Precision-cost examples**: sample-size variance-cost comparison and marginal Gaussian signal
   law of an observational study with independent Gaussian random bias.
2. **Optimal two-design verifiable rule**: construction and joint constrained optimality of
   `verifiableTwoDesignRule`, implementing `plannerChosenDesign` via its optimal symmetric threshold
   rule while rejecting the unchosen design.
3. **Worthwhileness transfer and cheap experiments**: preservation of worthwhileness under
   `PlannerPreferred` and strict planner preference for `E` whenever `E` is cheap.
4. **Attention-cost threshold for expensive designs**: positivity, exact indifference threshold
   `attentionCostThreshold`, decoupled cubic remainder `upsilonRemainder`, and remainder bounds.
5. **Polynomial sufficient criteria**: interpretable sufficient conditions for `E` to be
   planner-preferred to `O` and vice versa, both when `O` is expensive and when `O` is cheap.
6. **Calibration and internalized-cost remarks**: exact calibration equivalence between `gammaStar`
   and `c_a`, the shifted attention-cost threshold `c_a + 1`, and polynomial criteria when the
   planner internalizes research execution costs.
7. **Joint non-vacuity witnesses**: explicit non-degenerate parameter configurations inhabiting each
   comparison regime.

## Main declarations

* `Papers.arxiv_2504_21156.sampleSizeDesign_comparison`,
  `Papers.arxiv_2504_21156.observationalRandomBias_law`:
  precision-cost tradeoffs from sample size and Gaussian random effects.
* `Papers.arxiv_2504_21156.plannerChosenDesign`,
  `Papers.arxiv_2504_21156.verifiableTwoDesignRule`,
  `Papers.arxiv_2504_21156.verifiableTwoDesignRule_isOptimal`:
  optimal verifiable two-design publication rule.
* `Papers.arxiv_2504_21156.isWorthwhile_of_plannerPreferred`,
  `Papers.arxiv_2504_21156.isWorthwhile_of_plannerPreferred_isCheap`,
  `Papers.arxiv_2504_21156.plannerPreferred_of_isCheap`:
  worthwhileness transfer and optimality of cheap precise experiments.
* `Papers.arxiv_2504_21156.attentionCostThreshold`,
  `Papers.arxiv_2504_21156.attentionCostThreshold_pos`,
  `Papers.arxiv_2504_21156.plannerPreferred_iff_lt_attentionCostThreshold`,
  `Papers.arxiv_2504_21156.attentionCostThreshold_remainder_bounds`,
  `Papers.arxiv_2504_21156.upsilonRemainder`,
  `Papers.arxiv_2504_21156.upsilonRemainder_nonneg`,
  `Papers.arxiv_2504_21156.upsilonRemainder_le_cube`,
  `Papers.arxiv_2504_21156.attentionCostThreshold_eq_sub_upsilonRemainder`:
  exact attention-cost cutoff, decoupled cubic remainder `upsilonRemainder`, and remainder bounds.
* `Papers.arxiv_2504_21156.plannerPreferred_of_postVarRed_sub_ge`,
  `Papers.arxiv_2504_21156.plannerPreferred_symm_of_postVarRed_sub_le`,
  `Papers.arxiv_2504_21156.plannerPreferred_of_isCheap_right_postVarRed_sub_ge`,
  `Papers.arxiv_2504_21156.plannerPreferred_symm_of_isCheap_right_postVarRed_sub_le`:
  polynomial sufficient conditions for design preference across expensive and cheap `O`.
* `Papers.arxiv_2504_21156.gammaStar_eq_iff_c_a_eq`,
  `Papers.arxiv_2504_21156.internalizedCostLoss_lt_iff`,
  `Papers.arxiv_2504_21156.internalizedCostLoss_lt_of_postVarRed_sub_ge`,
  `Papers.arxiv_2504_21156.internalizedCostLoss_symm_lt_of_postVarRed_sub_le`:
  parameter calibration identity, internalized research cost cutoff, and polynomial criteria.
* `Papers.arxiv_2504_21156.exists_inTwoDesignSetting_isCheap`,
  `Papers.arxiv_2504_21156.exists_inTwoDesignSetting_expensive_postVarRed_sub_ge`,
  `Papers.arxiv_2504_21156.exists_inTwoDesignSetting_expensive_postVarRed_sub_le`,
  `Papers.arxiv_2504_21156.exists_inTwoDesignSetting_isExpensive_isCheap`,
  `Papers.arxiv_2504_21156.exists_inTwoDesignSetting_isExpensive_isCheap_symm`:
  joint non-vacuity witnesses across all comparison regimes.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2504.21156v2`):
  `\label{set:1}`, Example 1 (`main_arxiv.tex:656–659`), Definition 4
  (`main_arxiv.tex:693–699`), Remarks 1–2
  (`main_arxiv.tex:771–775`).

## Formalization Notes

None beyond the `+ c_a p(X, \Delta)` attention-cost sign convention documented in
`Papers/arxiv_2504_21156/Defs.lean` and `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_21156

open Filter MeasureTheory ProbabilityTheory Set
open scoped NNReal ENNReal Topology

/-! ### Section 1: Examples of precision-cost tradeoffs and random-bias observational laws -/

/-- Increasing sample size from `nO > 0` to `nE > nO` under positive per-observation noise scale
`σ₀ > 0` and positive marginal sampling cost `cVar > 0` strictly lowers sampling variance
`σ₀^2 / nE < σ₀^2 / nO` while strictly raising total research cost
`c₀ + cVar * nO < c₀ + cVar * nE`. -/
theorem sampleSizeDesign_comparison {σ₀ c₀ cVar : ℝ} (hσ : 0 < σ₀) (hcVar : 0 < cVar)
    {nO nE : ℕ} (hnO : 0 < nO) (hn : nO < nE) :
    σ₀ ^ 2 / (nE : ℝ) < σ₀ ^ 2 / (nO : ℝ) ∧
      c₀ + cVar * (nO : ℝ) < c₀ + cVar * (nE : ℝ) := by
  have hnO_pos : (0 : ℝ) < nO := Nat.cast_pos.mpr hnO
  have hn_lt : (nO : ℝ) < nE := Nat.cast_lt.mpr hn
  exact ⟨div_lt_div_of_pos_left (sq_pos_of_pos hσ) hnO_pos hn_lt,
    by linarith [mul_lt_mul_of_pos_left hn_lt hcVar]⟩

/-- For an observational study `X(O) = θ + b_O + ε_O` with independent Gaussian random effect
`b_O ~ 𝒩(0, σ_B^2)` and sampling noise `ε_O ~ 𝒩(0, σ_O^2)`, the conditional distribution of `X(O)`
given `θ` is `𝒩(θ, σ_B^2 + σ_O^2)` (unbiased around `θ` with total variance `σ_B^2 + σ_O^2`). -/
theorem observationalRandomBias_law (θ : ℝ) (σO σB : ℝ≥0) :
    ((gaussianReal (0 : ℝ) (σB ^ 2)).prod (gaussianReal (0 : ℝ) (σO ^ 2))).map
        (fun p : ℝ × ℝ ↦ θ + p.1 + p.2) =
      gaussianReal θ (σB ^ 2 + σO ^ 2) := by
  let μ := (gaussianReal (0 : ℝ) (σB ^ 2)).prod (gaussianReal (0 : ℝ) (σO ^ 2))
  have h1 : HasLaw (Prod.fst : ℝ × ℝ → ℝ) (gaussianReal 0 (σB ^ 2)) μ :=
    (measurePreserving_fst (μ := gaussianReal 0 (σB ^ 2)) (ν := gaussianReal 0 (σO ^ 2))).hasLaw
  have h2 : HasLaw (Prod.snd : ℝ × ℝ → ℝ) (gaussianReal 0 (σO ^ 2)) μ :=
    (measurePreserving_snd (μ := gaussianReal 0 (σB ^ 2)) (ν := gaussianReal 0 (σO ^ 2))).hasLaw
  have hind : IndepFun (Prod.fst : ℝ × ℝ → ℝ) Prod.snd μ :=
    indepFun_prod measurable_id measurable_id
  have hsum := gaussianReal_add_gaussianReal_of_indepFun hind h1 h2
  rw [zero_add] at hsum
  have hcomp : (fun p : ℝ × ℝ ↦ θ + p.1 + p.2) =
      (fun s : ℝ ↦ s + θ) ∘ (Prod.fst + Prod.snd : ℝ × ℝ → ℝ) := by
    ext p; dsimp; ring
  change μ.map (fun p : ℝ × ℝ ↦ θ + p.1 + p.2) = gaussianReal θ (σB ^ 2 + σO ^ 2)
  rw [hcomp, ← Measure.map_map (by fun_prop) (by fun_prop), hsum,
    gaussianReal_map_add_const, zero_add]

/-! ### Section 2: Optimal verifiable two-design publication rule -/

/-- Social planner's chosen design `Δ^{planner} ∈ argmin_{Δ ∈ {E, O}} ℒ⋆_Δ` when designs are
verifiable (`E` is chosen on ties). -/
noncomputable def plannerChosenDesign (η c_a : ℝ) (E O : ResearchDesign) : ResearchDesign :=
  if optimalDesignLoss η c_a E ≤ optimalDesignLoss η c_a O then E else O

/-- Definitional unfolding of `plannerChosenDesign`. -/
theorem plannerChosenDesign_def (η c_a : ℝ) (E O : ResearchDesign) :
    plannerChosenDesign η c_a E O =
      if optimalDesignLoss η c_a E ≤ optimalDesignLoss η c_a O then E else O := by rfl

/-- Optimal design-contingent publication rule `p⋆(X, Δ) = 1{Δ = Δ^{planner}} p⋆_Δ(X)` when the
social planner observes and verifies `Δ ∈ {E, O}`. -/
noncomputable def verifiableTwoDesignRule (η c_a : ℝ) (E O : ResearchDesign)
    (Δ : ResearchDesign) (x : ℝ) : ℝ :=
  @ite _ (Δ = plannerChosenDesign η c_a E O) (Classical.propDecidable _)
    (thresholdRule (optCutoff η c_a Δ) x) 0

/-- Definitional unfolding of `verifiableTwoDesignRule`. -/
theorem verifiableTwoDesignRule_def (η c_a : ℝ) (E O : ResearchDesign)
    (Δ : ResearchDesign) (x : ℝ) :
    verifiableTwoDesignRule η c_a E O Δ x =
      @ite _ (Δ = plannerChosenDesign η c_a E O) (Classical.propDecidable _)
        (thresholdRule (optCutoff η c_a Δ) x) 0 := by
  rfl

/-- At `plannerChosenDesign η c_a E O`, `verifiableTwoDesignRule` coincides with that design's
constrained optimal threshold rule. -/
@[simp]
theorem verifiableTwoDesignRule_self (η c_a : ℝ) (E O : ResearchDesign) :
    verifiableTwoDesignRule η c_a E O (plannerChosenDesign η c_a E O) =
      thresholdRule (optCutoff η c_a (plannerChosenDesign η c_a E O)) := by
  ext x; simp [verifiableTwoDesignRule_def]

/-- On any design `Δ ≠ plannerChosenDesign η c_a E O`, `verifiableTwoDesignRule` rejects all
submissions (`0`). -/
theorem verifiableTwoDesignRule_of_ne (η c_a : ℝ) (E O : ResearchDesign) {Δ : ResearchDesign}
    (hΔ : Δ ≠ plannerChosenDesign η c_a E O) :
    verifiableTwoDesignRule η c_a E O Δ = fun _ ↦ 0 := by
  ext x; simp [verifiableTwoDesignRule_def, hΔ]

/-- On any design `Δ ≠ plannerChosenDesign η c_a E O`, the researcher's expected payoff under
`verifiableTwoDesignRule` is `-Δ.cost`. -/
theorem expectedResearcherPayoff_verifiableTwoDesignRule_of_ne (η c_a : ℝ) (E O : ResearchDesign)
    {Δ : ResearchDesign} (hΔ : Δ ≠ plannerChosenDesign η c_a E O) :
    expectedResearcherPayoff η Δ (verifiableTwoDesignRule η c_a E O Δ) = -Δ.cost := by
  have hzero : IsPublicationRule (fun _ : ℝ ↦ (0 : ℝ)) :=
    isPublicationRule_iff.mpr ⟨measurable_const, fun _ ↦ ⟨le_rfl, zero_le_one⟩⟩
  rw [verifiableTwoDesignRule_of_ne η c_a E O hΔ,
    expectedResearcherPayoff_eq_integral_obsLaw η Δ hzero]
  simp

/-- Under `InTwoDesignSetting η c_a E O`, `verifiableTwoDesignRule` selects a design in `{E, O}`,
is an individually rational publication rule at `plannerChosenDesign η c_a E O` achieving
`min (optimalDesignLoss η c_a E) (optimalDesignLoss η c_a O)`, and minimizes expected planner loss
across both designs `{E, O}` and all individually rational publication rules. -/
theorem verifiableTwoDesignRule_isOptimal {η c_a : ℝ} {E O : ResearchDesign}
    (hset : InTwoDesignSetting η c_a E O) :
    let dStar := plannerChosenDesign η c_a E O
    let pStar := verifiableTwoDesignRule η c_a E O
    dStar ∈ ({E, O} : Set ResearchDesign) ∧
      IsPublicationRule (pStar dStar) ∧
      0 ≤ expectedResearcherPayoff η dStar (pStar dStar) ∧
      expectedPlannerLoss η c_a dStar (pStar dStar) =
        min (optimalDesignLoss η c_a E) (optimalDesignLoss η c_a O) ∧
      ∀ Δ₀ ∈ ({E, O} : Set ResearchDesign), ∀ q : ℝ → ℝ,
        IsPublicationRule q → 0 ≤ expectedResearcherPayoff η Δ₀ q →
          expectedPlannerLoss η c_a dStar (pStar dStar) ≤ expectedPlannerLoss η c_a Δ₀ q := by
  obtain ⟨hη, hc_a, _, hE_cost1, hE_unb, hO_unb, _, _, _, hcost_lt⟩ :=
    inTwoDesignSetting_def η c_a E O ▸ hset
  have hO_cost1 : O.cost ≤ 1 := hcost_lt.le.trans hE_cost1
  dsimp only
  let dStar := plannerChosenDesign η c_a E O
  have hmem : dStar ∈ ({E, O} : Set ResearchDesign) := by
    dsimp [dStar]; rw [plannerChosenDesign_def]; split_ifs <;> simp
  have hd_unb : IsUnbiased dStar := by
    rcases hmem with heq | heq <;> [exact heq ▸ hE_unb; exact heq ▸ hO_unb]
  have hd_cost1 : dStar.cost ≤ 1 := by
    rcases hmem with heq | heq <;> [exact heq ▸ hE_cost1; exact heq ▸ hO_cost1]
  have hopt := isConstrainedOptimalRule_thresholdRule_optCutoff hη hc_a hd_unb hd_cost1
  obtain ⟨hrule, hIR, _⟩ := isConstrainedOptimalRule_def η c_a dStar _ ▸ hopt
  have hloss_min : expectedPlannerLoss η c_a dStar (thresholdRule (optCutoff η c_a dStar)) =
      min (optimalDesignLoss η c_a E) (optimalDesignLoss η c_a O) := by
    rw [← optimalDesignLoss_eq_expectedPlannerLoss_optCutoff hη hc_a hd_unb hd_cost1]
    dsimp [dStar]
    rw [plannerChosenDesign_def]
    split_ifs with hle
    · exact (min_eq_left hle).symm
    · exact (min_eq_right (le_of_not_ge hle)).symm
  refine ⟨hmem, ?_, ?_, ?_, ?_⟩
  · simpa [dStar] using hrule
  · simpa [dStar] using hIR
  · simpa [dStar] using hloss_min
  · intro Δ₀ hΔ₀ q hq hq_IR
    rw [verifiableTwoDesignRule_self, hloss_min]
    rcases hΔ₀ with hEq | hEq
    · rw [hEq] at hq_IR ⊢
      have hoptE := isConstrainedOptimalRule_thresholdRule_optCutoff hη hc_a hE_unb hE_cost1
      have hleE := (isConstrainedOptimalRule_def η c_a E _ ▸ hoptE).2.2 q hq hq_IR
      rw [← optimalDesignLoss_eq_expectedPlannerLoss_optCutoff hη hc_a hE_unb hE_cost1] at hleE
      exact (min_le_left _ _).trans hleE
    · rw [hEq] at hq_IR ⊢
      have hoptO := isConstrainedOptimalRule_thresholdRule_optCutoff hη hc_a hO_unb hO_cost1
      have hleO := (isConstrainedOptimalRule_def η c_a O _ ▸ hoptO).2.2 q hq hq_IR
      rw [← optimalDesignLoss_eq_expectedPlannerLoss_optCutoff hη hc_a hO_unb hO_cost1] at hleO
      exact (min_le_right _ _).trans hleO

/-! ### Section 3: Worthwhileness transfer and planner preference for cheap experiments -/

/-- For `0 < η`, posterior variance reduction `postVarRed η S` is strictly decreasing in residual
variance `(S : ℝ)^2`. -/
theorem postVarRed_lt_of_sq_lt {η : ℝ} (hη : 0 < η) {S₁ S₂ : ℝ≥0}
    (hsq : (S₁ : ℝ) ^ 2 < (S₂ : ℝ) ^ 2) :
    postVarRed η S₂ < postVarRed η S₁ := by
  rw [postVarRed_eq_div hη.ne', postVarRed_eq_div hη.ne']
  exact div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)

/-- If design `Δ` is planner-preferred to a worthwhile design `Δ'`, then `Δ` is worthwhile. -/
theorem isWorthwhile_of_plannerPreferred {η c_a : ℝ} {Δ Δ' : ResearchDesign}
    (hpref : PlannerPreferred η c_a Δ Δ') (hw : IsWorthwhile η c_a Δ') :
    IsWorthwhile η c_a Δ :=
  isWorthwhile_iff.mpr ((plannerPreferred_iff.mp hpref).le.trans (isWorthwhile_iff.mp hw))

/-- If design `Δ` is planner-preferred to a cheap design `Δ'` (`0 < η`, `0 < c_a`), then `Δ` is
worthwhile. -/
theorem isWorthwhile_of_plannerPreferred_isCheap {η c_a : ℝ} (hη : 0 < η) (hc_a : 0 < c_a)
    {Δ Δ' : ResearchDesign} (hpref : PlannerPreferred η c_a Δ Δ') (hcheap : IsCheap η c_a Δ') :
    IsWorthwhile η c_a Δ :=
  isWorthwhile_of_plannerPreferred hpref (isWorthwhile_of_isCheap hη hc_a hcheap)

/-- In `InTwoDesignSetting η c_a E O`, if the more precise design `E` is cheap, then `E` is
planner-preferred to `O`. -/
theorem plannerPreferred_of_isCheap {η c_a : ℝ} {E O : ResearchDesign}
    (hset : InTwoDesignSetting η c_a E O) (hcheap : IsCheap η c_a E) :
    PlannerPreferred η c_a E O := by
  obtain ⟨hη, hc_a, hO_cost0, hE_cost1, hE_unb, hO_unb, _, _, hsq_lt, hcost_lt⟩ :=
    inTwoDesignSetting_def η c_a E O ▸ hset
  rw [plannerPreferred_iff]
  let E' := zeroCostCounterpart E
  let O' := zeroCostCounterpart O
  have hE'_unb : IsUnbiased E' := isUnbiased_zeroCostCounterpart E
  have hO'_unb : IsUnbiased O' := isUnbiased_zeroCostCounterpart O
  have hE'_cheap : IsCheap η c_a E' := by
    rw [isCheap_iff]
    exact ⟨hE'_unb, by simpa [E'] using tailProb_pos hη hE'_unb (gammaStar η c_a E'.stdErr)⟩
  have htail_eq : tailProb η E' (gammaStar η c_a E'.stdErr) =
      tailProb η E (gammaStar η c_a E.stdErr) := by
    rw [tailProb_eq_obsLaw, tailProb_eq_obsLaw, obsLaw_def, obsLaw_def,
      isUnbiased_iff.mp hE'_unb, isUnbiased_iff.mp hE_unb]
    simp [E']
  have hloss_E : optimalDesignLoss η c_a E = optimalDesignLoss η c_a E' := by
    rw [optimalDesignLoss_of_isCheap hη hc_a hcheap, optimalDesignLoss_of_isCheap hη hc_a hE'_cheap,
      htail_eq]
    simp [E']
  have hpvr_lt : postVarRed η O'.stdErr < postVarRed η E'.stdErr :=
    postVarRed_lt_of_sq_lt hη (by simpa [E', O'] using hsq_lt)
  have hlt_zero : optimalDesignLoss η c_a E' < optimalDesignLoss η c_a O' :=
    optimalDesignLoss_strictAnti_postVarRed hη hc_a hO'_unb hE'_unb
      (by simp [E', O']) (by simp [E']) hpvr_lt
  have hle_O : optimalDesignLoss η c_a O' ≤ optimalDesignLoss η c_a O :=
    optimalDesignLoss_mono_cost hη hc_a hO'_unb hO_unb (by simp [O'])
      (by simpa [O'] using hO_cost0) (hcost_lt.le.trans hE_cost1)
  linarith

/-! ### Section 4: Attention-cost threshold for comparing two expensive designs -/

private lemma upsilon_mem_Icc {t : ℝ} (ht : t ∈ Set.Icc 0 1) :
    upsilon t ∈ Set.Icc (1 - (1 - t) ^ 3) 1 := by
  rcases eq_or_lt_of_le ht.1 with rfl | ht0
  · simp [upsilon_zero]
  · rcases eq_or_lt_of_le ht.2 with rfl | ht1
    · simp [upsilon_one]
    · exact ⟨(upsilon_gt_one_sub_cube ⟨ht0, ht1⟩).le, (upsilon_lt_one ⟨ht0, ht1⟩).le⟩

/-- Critical attention-cost threshold `c_a⋆(E, O, η)` separating preference for `E` from preference
for `O` when both designs are expensive. -/
noncomputable def attentionCostThreshold (η : ℝ) (E O : ResearchDesign) : ℝ :=
  (postVarRed η E.stdErr * upsilon E.cost - postVarRed η O.stdErr * upsilon O.cost) /
    (E.cost - O.cost)

/-- Definitional unfolding of `attentionCostThreshold`. -/
theorem attentionCostThreshold_def (η : ℝ) (E O : ResearchDesign) :
    attentionCostThreshold η E O =
      (postVarRed η E.stdErr * upsilon E.cost - postVarRed η O.stdErr * upsilon O.cost) /
        (E.cost - O.cost) := by rfl

/-- When `0 < η`, `0 ≤ O.cost < E.cost ≤ 1`, and `(E.stdErr : ℝ)^2 < (O.stdErr : ℝ)^2`, the critical
attention-cost threshold `attentionCostThreshold η E O` is strictly positive. -/
theorem attentionCostThreshold_pos {η : ℝ} (hη : 0 < η) {E O : ResearchDesign}
    (hO0 : 0 ≤ O.cost) (hcost_lt : O.cost < E.cost) (hE1 : E.cost ≤ 1)
    (hsq_lt : (E.stdErr : ℝ) ^ 2 < (O.stdErr : ℝ) ^ 2) :
    0 < attentionCostThreshold η E O := by
  rw [attentionCostThreshold_def]
  have hpvr_O : 0 < postVarRed η O.stdErr := postVarRed_pos hη O.stdErr
  have hpvr_lt : postVarRed η O.stdErr < postVarRed η E.stdErr := postVarRed_lt_of_sq_lt hη hsq_lt
  have hups_lt : upsilon O.cost < upsilon E.cost :=
    strictMonoOn_upsilon_Icc ⟨hO0, hcost_lt.le.trans hE1⟩ ⟨hO0.trans hcost_lt.le, hE1⟩ hcost_lt
  have hups_O_nn : 0 ≤ upsilon O.cost := by
    rw [← upsilon_zero]
    rcases eq_or_lt_of_le hO0 with h0 | h0
    · rw [← h0]
    · exact (strictMonoOn_upsilon_Icc ⟨le_rfl, zero_le_one⟩ ⟨hO0, hcost_lt.le.trans hE1⟩ h0).le
  have hups_E_pos : 0 < upsilon E.cost := hups_O_nn.trans_lt hups_lt
  have hmul1 : postVarRed η O.stdErr * upsilon O.cost < postVarRed η O.stdErr * upsilon E.cost :=
    mul_lt_mul_of_pos_left hups_lt hpvr_O
  have hmul2 : postVarRed η O.stdErr * upsilon E.cost < postVarRed η E.stdErr * upsilon E.cost :=
    mul_lt_mul_of_pos_right hpvr_lt hups_E_pos
  exact div_pos (by linarith) (by linarith)

/-- In `InTwoDesignSetting η c_a E O` with both `E` and `O` expensive, `E` is planner-preferred to
`O` if and only if `c_a < attentionCostThreshold η E O`. -/
theorem plannerPreferred_iff_lt_attentionCostThreshold {η c_a : ℝ} {E O : ResearchDesign}
    (hset : InTwoDesignSetting η c_a E O) (hexpE : IsExpensive η c_a E)
    (hexpO : IsExpensive η c_a O) :
    PlannerPreferred η c_a E O ↔ c_a < attentionCostThreshold η E O := by
  obtain ⟨hη, hc_a, _, hE_cost1, _, _, _, _, _, hcost_lt⟩ :=
    inTwoDesignSetting_def η c_a E O ▸ hset
  have hO_cost1 : O.cost ≤ 1 := hcost_lt.le.trans hE_cost1
  rw [plannerPreferred_iff, optimalDesignLoss_of_isExpensive hη hc_a hE_cost1 hexpE,
    optimalDesignLoss_of_isExpensive hη hc_a hO_cost1 hexpO, attentionCostThreshold_def,
    lt_div_iff₀ (sub_pos.mpr hcost_lt)]
  constructor <;> intro h <;> linarith

/-- Cubic remainder decomposition of `attentionCostThreshold`: for `0 < η` and
`0 ≤ O.cost < E.cost ≤ 1`, there exist nonnegative remainders `rE ≤ (1 - E.cost)^3` and
`rO ≤ (1 - O.cost)^3` such that
`attentionCostThreshold η E O = (postVarRed E - postVarRed O) / (E.cost - O.cost) -
η^2 * (rE - rO) / (E.cost - O.cost)`. -/
theorem attentionCostThreshold_remainder_bounds {η : ℝ} (hη : 0 < η) {E O : ResearchDesign}
    (hO0 : 0 ≤ O.cost) (hcost_lt : O.cost < E.cost) (hE1 : E.cost ≤ 1) :
    ∃ rE rO : ℝ,
      0 ≤ rE ∧ rE ≤ (1 - E.cost) ^ 3 ∧
      0 ≤ rO ∧ rO ≤ (1 - O.cost) ^ 3 ∧
      attentionCostThreshold η E O =
        (postVarRed η E.stdErr - postVarRed η O.stdErr) / (E.cost - O.cost) -
          η ^ 2 * (rE - rO) / (E.cost - O.cost) := by
  let rE := postVarRed η E.stdErr / η ^ 2 * (1 - upsilon E.cost)
  let rO := postVarRed η O.stdErr / η ^ 2 * (1 - upsilon O.cost)
  have hE_Icc : E.cost ∈ Set.Icc 0 1 := ⟨hO0.trans hcost_lt.le, hE1⟩
  have hO_Icc : O.cost ∈ Set.Icc 0 1 := ⟨hO0, hcost_lt.le.trans hE1⟩
  have huE := upsilon_mem_Icc hE_Icc
  have huO := upsilon_mem_Icc hO_Icc
  have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
  have hrat_E : postVarRed η E.stdErr / η ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (postVarRed_pos hη E.stdErr).le hη2.le,
      (div_le_one hη2).mpr (postVarRed_le_sq hη E.stdErr)⟩
  have hrat_O : postVarRed η O.stdErr / η ^ 2 ∈ Set.Icc (0 : ℝ) 1 :=
    ⟨div_nonneg (postVarRed_pos hη O.stdErr).le hη2.le,
      (div_le_one hη2).mpr (postVarRed_le_sq hη O.stdErr)⟩
  refine ⟨rE, rO, mul_nonneg hrat_E.1 (by linarith [huE.2]), ?_,
    mul_nonneg hrat_O.1 (by linarith [huO.2]), ?_, ?_⟩
  · calc
      rE ≤ 1 * (1 - E.cost) ^ 3 :=
        mul_le_mul hrat_E.2 (by linarith [huE.1]) (by linarith [huE.2]) zero_le_one
      _ = (1 - E.cost) ^ 3 := one_mul _
  · calc
      rO ≤ 1 * (1 - O.cost) ^ 3 :=
        mul_le_mul hrat_O.2 (by linarith [huO.1]) (by linarith [huO.2]) zero_le_one
      _ = (1 - O.cost) ^ 3 := one_mul _
  · rw [attentionCostThreshold_def]
    dsimp [rE, rO]
    have hne : E.cost - O.cost ≠ 0 := (sub_pos.mpr hcost_lt).ne'
    have hη2_ne : η ^ 2 ≠ 0 := hη2.ne'
    field_simp [hne, hη2_ne]
    ring

/-- Decoupled `O((1 - C_Δ)^3)` remainder `(postVarRed η Δ.stdErr / η^2) * (1 - upsilon Δ.cost)`
in the cubic approximation of `attentionCostThreshold`. -/
noncomputable def upsilonRemainder (η : ℝ) (Δ : ResearchDesign) : ℝ :=
  (postVarRed η Δ.stdErr / η ^ 2) * (1 - upsilon Δ.cost)

/-- Definitional unfolding of `upsilonRemainder`. -/
theorem upsilonRemainder_def (η : ℝ) (Δ : ResearchDesign) :
    upsilonRemainder η Δ = (postVarRed η Δ.stdErr / η ^ 2) * (1 - upsilon Δ.cost) := by rfl

/-- For `0 < η` and `0 ≤ Δ.cost ≤ 1`, the remainder `upsilonRemainder η Δ` is nonnegative. -/
theorem upsilonRemainder_nonneg {η : ℝ} (hη : 0 < η) {Δ : ResearchDesign}
    (h0 : 0 ≤ Δ.cost) (h1 : Δ.cost ≤ 1) : 0 ≤ upsilonRemainder η Δ := by
  have hu := upsilon_mem_Icc ⟨h0, h1⟩
  have hrat : 0 ≤ postVarRed η Δ.stdErr / η ^ 2 :=
    div_nonneg (postVarRed_pos hη Δ.stdErr).le (sq_nonneg η)
  rw [upsilonRemainder_def]
  exact mul_nonneg hrat (by linarith [hu.2])

/-- For `0 < η` and `0 ≤ Δ.cost ≤ 1`, the remainder `upsilonRemainder η Δ` satisfies
`upsilonRemainder η Δ ≤ (1 - Δ.cost)^3`. -/
theorem upsilonRemainder_le_cube {η : ℝ} (hη : 0 < η) {Δ : ResearchDesign}
    (h0 : 0 ≤ Δ.cost) (h1 : Δ.cost ≤ 1) : upsilonRemainder η Δ ≤ (1 - Δ.cost) ^ 3 := by
  have hu := upsilon_mem_Icc ⟨h0, h1⟩
  have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
  have hrat_le : postVarRed η Δ.stdErr / η ^ 2 ≤ 1 :=
    (div_le_one hη2).mpr (postVarRed_le_sq hη Δ.stdErr)
  rw [upsilonRemainder_def]
  calc
    (postVarRed η Δ.stdErr / η ^ 2) * (1 - upsilon Δ.cost)
        ≤ 1 * (1 - Δ.cost) ^ 3 :=
          mul_le_mul hrat_le (by linarith [hu.1]) (by linarith [hu.2]) zero_le_one
    _ = (1 - Δ.cost) ^ 3 := one_mul _

/-- Exact decomposition of `attentionCostThreshold η E O` in terms of the decoupled remainder
`upsilonRemainder`. -/
theorem attentionCostThreshold_eq_sub_upsilonRemainder {η : ℝ} (hη : 0 < η)
    {E O : ResearchDesign} (hne : O.cost ≠ E.cost) :
    attentionCostThreshold η E O =
      (postVarRed η E.stdErr - postVarRed η O.stdErr) / (E.cost - O.cost) -
        η ^ 2 * (upsilonRemainder η E - upsilonRemainder η O) / (E.cost - O.cost) := by
  have hsub_ne : E.cost - O.cost ≠ 0 := sub_ne_zero.mpr hne.symm
  have hη2_ne : η ^ 2 ≠ 0 := (sq_pos_of_pos hη).ne'
  rw [attentionCostThreshold_def, upsilonRemainder_def, upsilonRemainder_def]
  field_simp [hsub_ne, hη2_ne]
  ring

/-! ### Section 5: Polynomial sufficient criteria for comparing two designs -/

private lemma self_le_upsilon {t : ℝ} (ht : t ∈ Set.Icc 0 1) : t ≤ upsilon t := by
  have hu := upsilon_mem_Icc ht
  have hcube : (1 - t) ^ 3 ≤ 1 - t := by
    nlinarith [ht.1, ht.2, sq_nonneg (1 - t)]
  linarith [hu.1]

/-- In `InTwoDesignSetting η c_a E O` with both `E` and `O` expensive, if
`(1 - O.cost / E.cost) * c_a ≤ postVarRed η E.stdErr - postVarRed η O.stdErr`, then `E` is
planner-preferred to `O`. -/
theorem plannerPreferred_of_postVarRed_sub_ge {η c_a : ℝ} {E O : ResearchDesign}
    (hset : InTwoDesignSetting η c_a E O) (hexpE : IsExpensive η c_a E)
    (hexpO : IsExpensive η c_a O)
    (hge : (1 - O.cost / E.cost) * c_a ≤ postVarRed η E.stdErr - postVarRed η O.stdErr) :
    PlannerPreferred η c_a E O := by
  obtain ⟨hη, hc_a, hO0, hE1, _, _, _, _, hsq_lt, hcost_lt⟩ :=
    inTwoDesignSetting_def η c_a E O ▸ hset
  have hE0 : 0 < E.cost := hO0.trans_lt hcost_lt
  have hO1 : O.cost ≤ 1 := hcost_lt.le.trans hE1
  rw [plannerPreferred_iff, optimalDesignLoss_of_isExpensive hη hc_a hE1 hexpE,
    optimalDesignLoss_of_isExpensive hη hc_a hO1 hexpO]
  have hups_lt : upsilon O.cost < upsilon E.cost :=
    strictMonoOn_upsilon_Icc ⟨hO0, hO1⟩ ⟨hE0.le, hE1⟩ hcost_lt
  have hmul_O : postVarRed η O.stdErr * upsilon O.cost < postVarRed η O.stdErr * upsilon E.cost :=
    mul_lt_mul_of_pos_left hups_lt (postVarRed_pos hη O.stdErr)
  have hpvr_diff_pos : 0 < postVarRed η E.stdErr - postVarRed η O.stdErr :=
    sub_pos.mpr (postVarRed_lt_of_sq_lt hη hsq_lt)
  have hups_ge_cost : E.cost ≤ upsilon E.cost := self_le_upsilon ⟨hE0.le, hE1⟩
  have hmul_diff :
      (postVarRed η E.stdErr - postVarRed η O.stdErr) * E.cost ≤
        (postVarRed η E.stdErr - postVarRed η O.stdErr) * upsilon E.cost :=
    mul_le_mul_of_nonneg_left hups_ge_cost hpvr_diff_pos.le
  have hcost_ca : (E.cost - O.cost) * c_a ≤
      (postVarRed η E.stdErr - postVarRed η O.stdErr) * E.cost := by
    have hm := mul_le_mul_of_nonneg_right hge hE0.le
    have hlhs : (1 - O.cost / E.cost) * c_a * E.cost = (E.cost - O.cost) * c_a := by
      field_simp [hE0.ne']
    rwa [hlhs] at hm
  linarith

/-- In `InTwoDesignSetting η c_a E O` with both `E` and `O` expensive, if
`postVarRed η E.stdErr - postVarRed η O.stdErr ≤ (E.cost - (1 + 2 * O.cost) / 3) * c_a`, then `O` is
planner-preferred to `E`. -/
theorem plannerPreferred_symm_of_postVarRed_sub_le {η c_a : ℝ} {E O : ResearchDesign}
    (hset : InTwoDesignSetting η c_a E O) (hexpE : IsExpensive η c_a E)
    (hexpO : IsExpensive η c_a O)
    (hle : postVarRed η E.stdErr - postVarRed η O.stdErr ≤
      (E.cost - (1 + 2 * O.cost) / 3) * c_a) :
    PlannerPreferred η c_a O E := by
  obtain ⟨hη, hc_a, hO_cost0, hE1, _, hO_unb, _, _, _, hcost_lt⟩ :=
    inTwoDesignSetting_def η c_a E O ▸ hset
  have hO0 : 0 < O.cost := cost_pos_of_isExpensive hη hexpO
  have hO_Ioo : O.cost ∈ Set.Ioo 0 1 := ⟨hO0, hcost_lt.trans_le hE1⟩
  have hE0 : 0 ≤ E.cost := hO_cost0.trans hcost_lt.le
  rw [plannerPreferred_iff, optimalDesignLoss_of_isExpensive hη hc_a hO_Ioo.2.le hexpO,
    optimalDesignLoss_of_isExpensive hη hc_a hE1 hexpE]
  have huE_le : upsilon E.cost ≤ 1 := (upsilon_mem_Icc ⟨hE0, hE1⟩).2
  have hpvr_E_le : postVarRed η E.stdErr * upsilon E.cost ≤ postVarRed η E.stdErr :=
    mul_le_of_le_one_right (postVarRed_pos hη E.stdErr).le huE_le
  have hpvr_O_pos : 0 < postVarRed η O.stdErr := postVarRed_pos hη O.stdErr
  have huO_gt := upsilon_gt_one_sub_third_mul_sq hO_Ioo
  have hmul_O_gt :
      postVarRed η O.stdErr *
          (1 - (1 - O.cost) * stdNormalQuantile (1 - O.cost / 2) ^ 2 / 3) <
        postVarRed η O.stdErr * upsilon O.cost :=
    mul_lt_mul_of_pos_left huO_gt hpvr_O_pos
  let σO : ℝ := √((O.stdErr : ℝ) ^ 2 + η ^ 2)
  have hσO_pos : 0 < σO := Real.sqrt_pos.mpr (by positivity)
  let zO : ℝ := gammaStar η c_a O.stdErr / σO
  have hzO_pos : 0 < zO := div_pos (gammaStar_pos hη hc_a O.stdErr) hσO_pos
  have htail_le : 2 * (1 - cdf (gaussianReal 0 1) zO) ≤ O.cost := by
    have heq := tailProb_eq_two_mul_one_sub_cdf hη hO_unb (gammaStar_pos hη hc_a O.stdErr).le
    linarith [(isExpensive_iff.mp hexpO).2]
  have hcdf_ge : 1 - O.cost / 2 ≤ cdf (gaussianReal 0 1) zO := by linarith
  have hcdf_lt1 : cdf (gaussianReal 0 1) zO < 1 :=
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero zO
  have harg_Ioo : 1 - O.cost / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hO_Ioo.2], by linarith⟩
  have hcdf_Ioo : cdf (gaussianReal 0 1) zO ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨harg_Ioo.1.trans_le hcdf_ge, hcdf_lt1⟩
  have hquant_le : stdNormalQuantile (1 - O.cost / 2) ≤ zO := by
    have hm := strictMonoOn_stdNormalQuantile.monotoneOn harg_Ioo hcdf_Ioo hcdf_ge
    rwa [stdNormalQuantile_cdf_gaussianReal] at hm
  have hquant_pos : 0 < stdNormalQuantile (1 - O.cost / 2) := by
    rw [← stdNormalQuantile_one_half]
    exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩ harg_Ioo
      (by linarith [hO_Ioo.2])
  have hquant_sq_le : stdNormalQuantile (1 - O.cost / 2) ^ 2 ≤ zO ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_pos hquant_pos, abs_of_pos hzO_pos]; exact hquant_le)
  have hzO_sq : postVarRed η O.stdErr * zO ^ 2 = c_a := by
    dsimp [zO, σO]
    rw [postVarRed_eq_div hη.ne', div_pow, Real.sq_sqrt (by positivity), gammaStar_def]
    field_simp [show (O.stdErr : ℝ) ^ 2 + η ^ 2 ≠ 0 by positivity, show η ^ 2 ≠ 0 by positivity]
    rw [Real.sq_sqrt hc_a.le]
  have hq_bound :
      postVarRed η O.stdErr * (1 - O.cost) * stdNormalQuantile (1 - O.cost / 2) ^ 2 / 3 ≤
        (1 - O.cost) * c_a / 3 := by
    have hfac_nn : 0 ≤ postVarRed η O.stdErr * (1 - O.cost) / 3 :=
      div_nonneg (mul_nonneg hpvr_O_pos.le (by linarith [hO_Ioo.2])) (by positivity)
    have hm := mul_le_mul_of_nonneg_left hquant_sq_le hfac_nn
    have hlhs : postVarRed η O.stdErr * (1 - O.cost) / 3 * stdNormalQuantile (1 - O.cost / 2) ^ 2 =
        postVarRed η O.stdErr * (1 - O.cost) * stdNormalQuantile (1 - O.cost / 2) ^ 2 / 3 := by
      ring
    have hrhs : postVarRed η O.stdErr * (1 - O.cost) / 3 * zO ^ 2 = (1 - O.cost) * c_a / 3 := by
      calc
        postVarRed η O.stdErr * (1 - O.cost) / 3 * zO ^ 2
            = (1 - O.cost) * (postVarRed η O.stdErr * zO ^ 2) / 3 := by ring
        _ = (1 - O.cost) * c_a / 3 := by rw [hzO_sq]
    rwa [hlhs, hrhs] at hm
  have hO_split :
      postVarRed η O.stdErr *
          (1 - (1 - O.cost) * stdNormalQuantile (1 - O.cost / 2) ^ 2 / 3) =
        postVarRed η O.stdErr -
          postVarRed η O.stdErr * (1 - O.cost) * stdNormalQuantile (1 - O.cost / 2) ^ 2 / 3 := by
    ring
  rw [hO_split] at hmul_O_gt
  linarith

private lemma bindingCostCounterpart_props {η c_a : ℝ} {E O : ResearchDesign}
    (hset : InTwoDesignSetting η c_a E O) (hexpE : IsExpensive η c_a E)
    (hcheapO : IsCheap η c_a O) :
    let O' : ResearchDesign :=
      { stdErr := O.stdErr, bias := 0, cost := tailProb η O (gammaStar η c_a O.stdErr) }
    InTwoDesignSetting η c_a E O' ∧
      IsExpensive η c_a O' ∧
      optimalDesignLoss η c_a O' = optimalDesignLoss η c_a O := by
  obtain ⟨hη, hc_a, _, hE1, hE_unb, hO_unb, hwE, hwO, hsq_lt, _⟩ :=
    inTwoDesignSetting_def η c_a E O ▸ hset
  dsimp only
  let qO := tailProb η O (gammaStar η c_a O.stdErr)
  let O' : ResearchDesign := { stdErr := O.stdErr, bias := 0, cost := qO }
  have hO'_unb : IsUnbiased O' := isUnbiased_iff.mpr rfl
  have htail_O' : tailProb η O' (gammaStar η c_a O'.stdErr) = qO := by
    dsimp [qO]
    rw [tailProb_eq_obsLaw, tailProb_eq_obsLaw, obsLaw_def, obsLaw_def,
      isUnbiased_iff.mp hO'_unb, isUnbiased_iff.mp hO_unb]
  have hexpO' : IsExpensive η c_a O' := isExpensive_iff.mpr ⟨hO'_unb, htail_O'.le⟩
  have hqO_lt_E : qO < E.cost := by
    have hσE_pos : 0 < √((E.stdErr : ℝ) ^ 2 + η ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hσO_pos : 0 < √((O.stdErr : ℝ) ^ 2 + η ^ 2) := Real.sqrt_pos.mpr (by positivity)
    have hσ_lt : √((E.stdErr : ℝ) ^ 2 + η ^ 2) < √((O.stdErr : ℝ) ^ 2 + η ^ 2) :=
      Real.sqrt_lt_sqrt (by positivity) (by linarith)
    have hz_lt :
        gammaStar η c_a E.stdErr / √((E.stdErr : ℝ) ^ 2 + η ^ 2) <
          gammaStar η c_a O.stdErr / √((O.stdErr : ℝ) ^ 2 + η ^ 2) := by
      have hzE : gammaStar η c_a E.stdErr / √((E.stdErr : ℝ) ^ 2 + η ^ 2) =
          √((E.stdErr : ℝ) ^ 2 + η ^ 2) * (√c_a / η ^ 2) := by
        rw [gammaStar_def]
        have hsq := Real.sq_sqrt (show 0 ≤ (E.stdErr : ℝ) ^ 2 + η ^ 2 by positivity)
        field_simp [hσE_pos.ne', show η ^ 2 ≠ 0 by positivity]
        linarith
      have hzO : gammaStar η c_a O.stdErr / √((O.stdErr : ℝ) ^ 2 + η ^ 2) =
          √((O.stdErr : ℝ) ^ 2 + η ^ 2) * (√c_a / η ^ 2) := by
        rw [gammaStar_def]
        have hsq := Real.sq_sqrt (show 0 ≤ (O.stdErr : ℝ) ^ 2 + η ^ 2 by positivity)
        field_simp [hσO_pos.ne', show η ^ 2 ≠ 0 by positivity]
        linarith
      rw [hzE, hzO]
      exact mul_lt_mul_of_pos_right hσ_lt (div_pos (Real.sqrt_pos.mpr hc_a) (sq_pos_of_pos hη))
    have hcdf_lt := TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero hz_lt
    have hqE_eq := tailProb_eq_two_mul_one_sub_cdf hη hE_unb (gammaStar_pos hη hc_a E.stdErr).le
    have hqO_eq := tailProb_eq_two_mul_one_sub_cdf hη hO_unb (gammaStar_pos hη hc_a O.stdErr).le
    have hqO_lt_qE : qO < tailProb η E (gammaStar η c_a E.stdErr) := by
      dsimp [qO]; linarith
    exact hqO_lt_qE.trans_le (isExpensive_iff.mp hexpE).2
  have hloss_eq : optimalDesignLoss η c_a O' = optimalDesignLoss η c_a O := by
    rw [optimalDesignLoss_of_isExpensive hη hc_a (hqO_lt_E.le.trans hE1) hexpO',
      optimalDesignLoss_of_isCheap hη hc_a hcheapO]
  have hwO' : IsWorthwhile η c_a O' :=
    isWorthwhile_iff.mpr (hloss_eq.trans_le (isWorthwhile_iff.mp hwO))
  have hset' : InTwoDesignSetting η c_a E O' := by
    rw [inTwoDesignSetting_def]
    exact ⟨hη, hc_a, (tailProb_pos hη hO_unb _).le, hE1, hE_unb, hO'_unb, hwE, hwO', hsq_lt,
      hqO_lt_E⟩
  exact ⟨hset', hexpO', hloss_eq⟩

/-- In `InTwoDesignSetting η c_a E O` with `E` expensive and `O` cheap, if
`(1 - tailProb η O γ⋆_O / E.cost) * c_a ≤ postVarRed η E.stdErr - postVarRed η O.stdErr`, then `E`
is planner-preferred to `O`. -/
theorem plannerPreferred_of_isCheap_right_postVarRed_sub_ge {η c_a : ℝ} {E O : ResearchDesign}
    (hset : InTwoDesignSetting η c_a E O) (hexpE : IsExpensive η c_a E)
    (hcheapO : IsCheap η c_a O)
    (hge : (1 - tailProb η O (gammaStar η c_a O.stdErr) / E.cost) * c_a ≤
      postVarRed η E.stdErr - postVarRed η O.stdErr) :
    PlannerPreferred η c_a E O := by
  obtain ⟨hset', hexpO', hloss_eq⟩ := bindingCostCounterpart_props hset hexpE hcheapO
  have hpref := plannerPreferred_of_postVarRed_sub_ge hset' hexpE hexpO' hge
  rwa [plannerPreferred_iff, hloss_eq, ← plannerPreferred_iff] at hpref

/-- In `InTwoDesignSetting η c_a E O` with `E` expensive and `O` cheap, if
`postVarRed η E.stdErr - postVarRed η O.stdErr ≤
(E.cost - (1 + 2 * tailProb η O γ⋆_O) / 3) * c_a`, then `O` is planner-preferred to `E`. -/
theorem plannerPreferred_symm_of_isCheap_right_postVarRed_sub_le {η c_a : ℝ}
    {E O : ResearchDesign} (hset : InTwoDesignSetting η c_a E O) (hexpE : IsExpensive η c_a E)
    (hcheapO : IsCheap η c_a O)
    (hle : postVarRed η E.stdErr - postVarRed η O.stdErr ≤
      (E.cost - (1 + 2 * tailProb η O (gammaStar η c_a O.stdErr)) / 3) * c_a) :
    PlannerPreferred η c_a O E := by
  obtain ⟨hset', hexpO', hloss_eq⟩ := bindingCostCounterpart_props hset hexpE hcheapO
  have hpref := plannerPreferred_symm_of_postVarRed_sub_le hset' hexpE hexpO' hle
  rwa [plannerPreferred_iff, hloss_eq, ← plannerPreferred_iff] at hpref

/-! ### Section 6: Parameter calibration and internalized research cost remarks -/

/-- Parameter calibration equivalence: for `0 < η`, `0 ≤ c_a`, and `0 ≤ q`, the first-best cutoff
`gammaStar η c_a S` equals `q` if and only if `c_a = (q * η^2 / (S^2 + η^2))^2`. -/
theorem gammaStar_eq_iff_c_a_eq {η c_a q : ℝ} (hη : 0 < η) (hc_a : 0 ≤ c_a) (hq : 0 ≤ q)
    (S : ℝ≥0) :
    gammaStar η c_a S = q ↔ c_a = (q * η ^ 2 / ((S : ℝ) ^ 2 + η ^ 2)) ^ 2 := by
  rw [gammaStar_def]
  have hden : 0 < (S : ℝ) ^ 2 + η ^ 2 := by positivity
  have hη2 : 0 < η ^ 2 := sq_pos_of_pos hη
  have hfac : 0 < ((S : ℝ) ^ 2 + η ^ 2) / η ^ 2 := div_pos hden hη2
  have heq_sqrt : ((S : ℝ) ^ 2 + η ^ 2) / η ^ 2 * √c_a = q ↔
      √c_a = q * η ^ 2 / ((S : ℝ) ^ 2 + η ^ 2) := by
    constructor <;> intro h
    · field_simp [hden.ne', hη2.ne'] at h ⊢; linarith
    · rw [h]; field_simp [hden.ne', hη2.ne']
  rw [heq_sqrt, Real.sqrt_eq_iff_eq_sq hc_a (by positivity)]

/-- When the planner internalizes private research execution costs (`ℒ⋆_Δ + C_Δ`), in
`InTwoDesignSetting η c_a E O` with both `E` and `O` expensive, `E` achieves strictly lower
internalized total loss than `O` if and only if `c_a + 1 < attentionCostThreshold η E O`. -/
theorem internalizedCostLoss_lt_iff {η c_a : ℝ} {E O : ResearchDesign}
    (hset : InTwoDesignSetting η c_a E O) (hexpE : IsExpensive η c_a E)
    (hexpO : IsExpensive η c_a O) :
    optimalDesignLoss η c_a E + E.cost < optimalDesignLoss η c_a O + O.cost ↔
      c_a + 1 < attentionCostThreshold η E O := by
  obtain ⟨hη, hc_a, _, hE1, _, _, _, _, _, hcost_lt⟩ :=
    inTwoDesignSetting_def η c_a E O ▸ hset
  have hO1 : O.cost ≤ 1 := hcost_lt.le.trans hE1
  rw [optimalDesignLoss_of_isExpensive hη hc_a hE1 hexpE,
    optimalDesignLoss_of_isExpensive hη hc_a hO1 hexpO, attentionCostThreshold_def,
    lt_div_iff₀ (sub_pos.mpr hcost_lt)]
  constructor <;> intro h <;> linarith

/-- When the planner internalizes private research execution costs (`ℒ⋆_Δ + C_Δ`), in
`InTwoDesignSetting η c_a E O` with both `E` and `O` expensive, if
`(1 - O.cost / E.cost) * (c_a + 1) ≤ postVarRed η E.stdErr - postVarRed η O.stdErr`, then `E`
achieves strictly lower internalized total loss than `O`. -/
theorem internalizedCostLoss_lt_of_postVarRed_sub_ge {η c_a : ℝ} {E O : ResearchDesign}
    (hset : InTwoDesignSetting η c_a E O) (hexpE : IsExpensive η c_a E)
    (hexpO : IsExpensive η c_a O)
    (hge : (1 - O.cost / E.cost) * (c_a + 1) ≤
      postVarRed η E.stdErr - postVarRed η O.stdErr) :
    optimalDesignLoss η c_a E + E.cost < optimalDesignLoss η c_a O + O.cost := by
  obtain ⟨hη, hc_a, hO0, hE1, _, _, _, _, hsq_lt, hcost_lt⟩ :=
    inTwoDesignSetting_def η c_a E O ▸ hset
  have hE0 : 0 < E.cost := hO0.trans_lt hcost_lt
  have hO1 : O.cost ≤ 1 := hcost_lt.le.trans hE1
  rw [optimalDesignLoss_of_isExpensive hη hc_a hE1 hexpE,
    optimalDesignLoss_of_isExpensive hη hc_a hO1 hexpO]
  have hups_lt : upsilon O.cost < upsilon E.cost :=
    strictMonoOn_upsilon_Icc ⟨hO0, hO1⟩ ⟨hE0.le, hE1⟩ hcost_lt
  have hmul_O : postVarRed η O.stdErr * upsilon O.cost <
      postVarRed η O.stdErr * upsilon E.cost :=
    mul_lt_mul_of_pos_left hups_lt (postVarRed_pos hη O.stdErr)
  have hpvr_diff_pos : 0 < postVarRed η E.stdErr - postVarRed η O.stdErr :=
    sub_pos.mpr (postVarRed_lt_of_sq_lt hη hsq_lt)
  have hups_ge_cost : E.cost ≤ upsilon E.cost := self_le_upsilon ⟨hE0.le, hE1⟩
  have hmul_diff :
      (postVarRed η E.stdErr - postVarRed η O.stdErr) * E.cost ≤
        (postVarRed η E.stdErr - postVarRed η O.stdErr) * upsilon E.cost :=
    mul_le_mul_of_nonneg_left hups_ge_cost hpvr_diff_pos.le
  have hcost_ca : (E.cost - O.cost) * (c_a + 1) ≤
      (postVarRed η E.stdErr - postVarRed η O.stdErr) * E.cost := by
    have hm := mul_le_mul_of_nonneg_right hge hE0.le
    have hlhs : (1 - O.cost / E.cost) * (c_a + 1) * E.cost =
        (E.cost - O.cost) * (c_a + 1) := by
      field_simp [hE0.ne']
    rwa [hlhs] at hm
  linarith

private lemma expensive_upsilon_diff_lt {η c_a : ℝ} (hη : 0 < η) (hc_a : 0 < c_a)
    {E O : ResearchDesign} (hE0 : 0 ≤ E.cost) (hE1 : E.cost ≤ 1)
    (hO_Ioo : O.cost ∈ Set.Ioo 0 1) (hexpO : IsExpensive η c_a O) :
    postVarRed η E.stdErr * upsilon E.cost - postVarRed η O.stdErr * upsilon O.cost <
      postVarRed η E.stdErr - postVarRed η O.stdErr + (1 - O.cost) * c_a / 3 := by
  have hO_unb : IsUnbiased O := (isExpensive_iff.mp hexpO).1
  have huE_le : upsilon E.cost ≤ 1 := (upsilon_mem_Icc ⟨hE0, hE1⟩).2
  have hpvr_E_le : postVarRed η E.stdErr * upsilon E.cost ≤ postVarRed η E.stdErr :=
    mul_le_of_le_one_right (postVarRed_pos hη E.stdErr).le huE_le
  have hpvr_O_pos : 0 < postVarRed η O.stdErr := postVarRed_pos hη O.stdErr
  have huO_gt := upsilon_gt_one_sub_third_mul_sq hO_Ioo
  have hmul_O_gt :
      postVarRed η O.stdErr *
          (1 - (1 - O.cost) * stdNormalQuantile (1 - O.cost / 2) ^ 2 / 3) <
        postVarRed η O.stdErr * upsilon O.cost :=
    mul_lt_mul_of_pos_left huO_gt hpvr_O_pos
  let σO : ℝ := √((O.stdErr : ℝ) ^ 2 + η ^ 2)
  have hσO_pos : 0 < σO := Real.sqrt_pos.mpr (by positivity)
  let zO : ℝ := gammaStar η c_a O.stdErr / σO
  have hzO_pos : 0 < zO := div_pos (gammaStar_pos hη hc_a O.stdErr) hσO_pos
  have htail_le : 2 * (1 - cdf (gaussianReal 0 1) zO) ≤ O.cost := by
    have heq := tailProb_eq_two_mul_one_sub_cdf hη hO_unb (gammaStar_pos hη hc_a O.stdErr).le
    linarith [(isExpensive_iff.mp hexpO).2]
  have hcdf_ge : 1 - O.cost / 2 ≤ cdf (gaussianReal 0 1) zO := by linarith
  have hcdf_lt1 : cdf (gaussianReal 0 1) zO < 1 :=
    TauCeti.Probability.cdf_gaussianReal_lt_one 0 one_ne_zero zO
  have harg_Ioo : 1 - O.cost / 2 ∈ Set.Ioo (0 : ℝ) 1 := ⟨by linarith [hO_Ioo.2], by linarith⟩
  have hcdf_Ioo : cdf (gaussianReal 0 1) zO ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨harg_Ioo.1.trans_le hcdf_ge, hcdf_lt1⟩
  have hquant_le : stdNormalQuantile (1 - O.cost / 2) ≤ zO := by
    have hm := strictMonoOn_stdNormalQuantile.monotoneOn harg_Ioo hcdf_Ioo hcdf_ge
    rwa [stdNormalQuantile_cdf_gaussianReal] at hm
  have hquant_pos : 0 < stdNormalQuantile (1 - O.cost / 2) := by
    rw [← stdNormalQuantile_one_half]
    exact strictMonoOn_stdNormalQuantile ⟨by norm_num, by norm_num⟩ harg_Ioo
      (by linarith [hO_Ioo.2])
  have hquant_sq_le : stdNormalQuantile (1 - O.cost / 2) ^ 2 ≤ zO ^ 2 :=
    sq_le_sq.mpr (by rw [abs_of_pos hquant_pos, abs_of_pos hzO_pos]; exact hquant_le)
  have hzO_sq : postVarRed η O.stdErr * zO ^ 2 = c_a := by
    dsimp [zO, σO]
    rw [postVarRed_eq_div hη.ne', div_pow, Real.sq_sqrt (by positivity), gammaStar_def]
    field_simp [show (O.stdErr : ℝ) ^ 2 + η ^ 2 ≠ 0 by positivity, show η ^ 2 ≠ 0 by positivity]
    rw [Real.sq_sqrt hc_a.le]
  have hq_bound :
      postVarRed η O.stdErr * (1 - O.cost) * stdNormalQuantile (1 - O.cost / 2) ^ 2 / 3 ≤
        (1 - O.cost) * c_a / 3 := by
    have hfac_nn : 0 ≤ postVarRed η O.stdErr * (1 - O.cost) / 3 :=
      div_nonneg (mul_nonneg hpvr_O_pos.le (by linarith [hO_Ioo.2])) (by positivity)
    have hm := mul_le_mul_of_nonneg_left hquant_sq_le hfac_nn
    have hlhs :
        postVarRed η O.stdErr * (1 - O.cost) / 3 * stdNormalQuantile (1 - O.cost / 2) ^ 2 =
          postVarRed η O.stdErr * (1 - O.cost) * stdNormalQuantile (1 - O.cost / 2) ^ 2 / 3 := by
      ring
    have hrhs : postVarRed η O.stdErr * (1 - O.cost) / 3 * zO ^ 2 = (1 - O.cost) * c_a / 3 := by
      calc
        postVarRed η O.stdErr * (1 - O.cost) / 3 * zO ^ 2
            = (1 - O.cost) * (postVarRed η O.stdErr * zO ^ 2) / 3 := by ring
        _ = (1 - O.cost) * c_a / 3 := by rw [hzO_sq]
    rwa [hlhs, hrhs] at hm
  have hO_split :
      postVarRed η O.stdErr *
          (1 - (1 - O.cost) * stdNormalQuantile (1 - O.cost / 2) ^ 2 / 3) =
        postVarRed η O.stdErr -
          postVarRed η O.stdErr * (1 - O.cost) * stdNormalQuantile (1 - O.cost / 2) ^ 2 / 3 := by
    ring
  rw [hO_split] at hmul_O_gt
  linarith

/-- When the planner internalizes private research execution costs (`ℒ⋆_Δ + C_Δ`), in
`InTwoDesignSetting η c_a E O` with both `E` and `O` expensive, if
`postVarRed η E.stdErr - postVarRed η O.stdErr ≤
(E.cost - (1 + 2 * O.cost) / 3) * c_a + (E.cost - O.cost)`, then `O` achieves strictly lower
internalized total loss than `E`. -/
theorem internalizedCostLoss_symm_lt_of_postVarRed_sub_le {η c_a : ℝ} {E O : ResearchDesign}
    (hset : InTwoDesignSetting η c_a E O) (hexpE : IsExpensive η c_a E)
    (hexpO : IsExpensive η c_a O)
    (hle : postVarRed η E.stdErr - postVarRed η O.stdErr ≤
      (E.cost - (1 + 2 * O.cost) / 3) * c_a + (E.cost - O.cost)) :
    optimalDesignLoss η c_a O + O.cost < optimalDesignLoss η c_a E + E.cost := by
  obtain ⟨hη, hc_a, hO_cost0, hE1, _, _, _, _, _, hcost_lt⟩ :=
    inTwoDesignSetting_def η c_a E O ▸ hset
  have hO0 : 0 < O.cost := cost_pos_of_isExpensive hη hexpO
  have hO_Ioo : O.cost ∈ Set.Ioo 0 1 := ⟨hO0, hcost_lt.trans_le hE1⟩
  have hE0 : 0 ≤ E.cost := hO_cost0.trans hcost_lt.le
  have hdiff := expensive_upsilon_diff_lt hη hc_a hE0 hE1 hO_Ioo hexpO
  rw [optimalDesignLoss_of_isExpensive hη hc_a hO_Ioo.2.le hexpO,
    optimalDesignLoss_of_isExpensive hη hc_a hE1 hexpE]
  linarith

/-! ### Section 7: Joint intended-domain non-vacuity witnesses -/

private lemma z_div_sigma_eq {η c_a : ℝ} (hη : 0 < η) (S : ℝ≥0) :
    gammaStar η c_a S / √((S : ℝ) ^ 2 + η ^ 2) =
      √((S : ℝ) ^ 2 + η ^ 2) * √c_a / η ^ 2 := by
  have hpos : 0 < √((S : ℝ) ^ 2 + η ^ 2) := Real.sqrt_pos.mpr (by positivity)
  have hsq : (S : ℝ) ^ 2 + η ^ 2 = √((S : ℝ) ^ 2 + η ^ 2) ^ 2 :=
    (Real.sq_sqrt (by positivity)).symm
  rw [gammaStar_def]
  nth_rw 1 [hsq]
  field_simp [hpos.ne', (sq_pos_of_pos hη).ne']

private lemma one_sub_le_two_mul_one_sub_cdf {z : ℝ} (hz : 0 ≤ z) :
    1 - z ≤ 2 * (1 - cdf (gaussianReal 0 1) z) := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]; norm_num
  · have hcont : ContinuousOn (cdf (gaussianReal 0 1)) (Set.Icc 0 z) := fun x _ ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x)
        |>.continuousAt.continuousWithinAt
    obtain ⟨ξ, _, hsl⟩ := exists_hasDerivAt_eq_slope (cdf (gaussianReal 0 1)) _ hz_pos hcont
      fun x _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, sub_zero] at hsl
    have hφ_le : gaussianPDFReal 0 1 ξ ≤ 1 / 2 := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      have hexp : Real.exp (-(ξ ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hsqrt_gt : 2 < √(2 * Real.pi) := by
        have h4 : (4 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
        have hsq4 : √(4 : ℝ) = 2 := by
          rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        calc
          (2 : ℝ) = √4 := hsq4.symm
          _ < √(2 * Real.pi) := Real.sqrt_lt_sqrt (by positivity) h4
      have hinv : (√(2 * Real.pi))⁻¹ ≤ 1 / 2 := by
        rw [one_div]; exact (inv_strictAnti₀ two_pos hsqrt_gt).le
      have hpos_inv : 0 ≤ (√(2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
      exact (mul_le_of_le_one_right hpos_inv hexp).trans hinv
    have hcdf_le : cdf (gaussianReal 0 1) z - 1 / 2 ≤ z / 2 := by
      have hm := (div_le_iff₀ hz_pos).mp (hsl ▸ hφ_le)
      linarith
    linarith

private lemma two_mul_one_sub_cdf_le_of_half_le {z : ℝ} (hz : 1 / 2 ≤ z) :
    2 * (1 - cdf (gaussianReal 0 1) z) ≤ 49 / 72 := by
  let c : ℝ := (√(2 * Real.pi))⁻¹
  let F : ℝ → ℝ := fun x ↦ cdf (gaussianReal 0 1) x - 1 / 2 - c * (x - x ^ 3 / 6)
  have hF0 : F 0 = 0 := by
    simp [F, TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]
  have hF_deriv : ∀ x : ℝ, HasDerivAt F (gaussianPDFReal 0 1 x - c * (1 - x ^ 2 / 2)) x := by
    intro x
    have hpow : HasDerivAt (fun y : ℝ ↦ y ^ 3) (3 * x ^ 2) x := by
      simpa using (hasDerivAt_pow 3 x)
    have hd_poly : HasDerivAt (fun y : ℝ ↦ y - y ^ 3 / 6) (1 - x ^ 2 / 2) x :=
      ((hasDerivAt_id x).sub (hpow.div_const 6)).congr_deriv (by ring)
    exact ((TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x).sub_const (1 / 2)).sub
      (hd_poly.const_mul c)
  have hcont : ContinuousOn F (Set.Icc 0 (1 / 2)) := fun x _ ↦
    (hF_deriv x).continuousAt.continuousWithinAt
  obtain ⟨ξ, _, hsl⟩ := exists_hasDerivAt_eq_slope F _ (by norm_num : (0 : ℝ) < 1 / 2) hcont
    fun x _ ↦ hF_deriv x
  rw [hF0, sub_zero, sub_zero] at hsl
  have hd_nn : 0 ≤ gaussianPDFReal 0 1 ξ - c * (1 - ξ ^ 2 / 2) := by
    rw [TauCeti.Probability.gaussianPDFReal_zero_one]
    have hexp : 1 - ξ ^ 2 / 2 ≤ Real.exp (-(ξ ^ 2 / 2)) := by
      linarith [Real.add_one_le_exp (-(ξ ^ 2 / 2))]
    have hc_nn : 0 ≤ c := inv_nonneg.mpr (Real.sqrt_nonneg _)
    change 0 ≤ c * Real.exp (-(ξ ^ 2 / 2)) - c * (1 - ξ ^ 2 / 2)
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left hexp hc_nn)
  have hF_half_nn : 0 ≤ F (1 / 2) := by
    have hdiv : 0 ≤ F (1 / 2) / (1 / 2) := hsl ▸ hd_nn
    linarith [(div_nonneg_iff.mp hdiv).resolve_right (by norm_num)]
  have hc_gt : 1 / 3 < c := by
    dsimp [c]
    rw [one_div]
    have hsqrt_lt : √(2 * Real.pi) < 3 := by
      have h8 : 2 * Real.pi < 9 := by linarith [Real.pi_lt_four]
      have hsq9 : √(9 : ℝ) = 3 := by
        rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      exact (Real.sqrt_lt_sqrt (by positivity) h8).trans_eq hsq9
    exact inv_strictAnti₀ (Real.sqrt_pos.mpr (by positivity)) hsqrt_lt
  have hcdf_half : 1 / 2 + 23 / 144 < cdf (gaussianReal 0 1) (1 / 2) := by
    have hF_eval : F (1 / 2) = cdf (gaussianReal 0 1) (1 / 2) - 1 / 2 - c * (23 / 48) := by
      dsimp [F]; ring
    have hmul : 1 / 3 * (23 / 48 : ℝ) < c * (23 / 48) :=
      mul_lt_mul_of_pos_right hc_gt (by norm_num)
    linarith
  have hcdf_z : cdf (gaussianReal 0 1) (1 / 2) ≤ cdf (gaussianReal 0 1) z :=
    (TauCeti.Probability.strictMono_cdf_gaussianReal 0 one_ne_zero).monotone hz
  linarith

private lemma isExpensive_of_quarter_postVarRed_le {η c_a : ℝ} (hη : 0 < η) (hc_a : 0 < c_a)
    {Δ : ResearchDesign} (hΔ : IsUnbiased Δ) (hcost : 49 / 72 ≤ Δ.cost)
    (hca : postVarRed η Δ.stdErr / 4 ≤ c_a) :
    IsExpensive η c_a Δ := by
  rw [isExpensive_iff]
  refine ⟨hΔ, ?_⟩
  rw [tailProb_eq_two_mul_one_sub_cdf hη hΔ (gammaStar_pos hη hc_a Δ.stdErr).le]
  let z := gammaStar η c_a Δ.stdErr / √((Δ.stdErr : ℝ) ^ 2 + η ^ 2)
  have hz_pos : 0 < z :=
    div_pos (gammaStar_pos hη hc_a Δ.stdErr) (Real.sqrt_pos.mpr (by positivity))
  have hz_sq : z ^ 2 = c_a / postVarRed η Δ.stdErr := by
    dsimp [z]
    rw [postVarRed_eq_div hη.ne', div_pow, Real.sq_sqrt (by positivity), gammaStar_def]
    field_simp [show (Δ.stdErr : ℝ) ^ 2 + η ^ 2 ≠ 0 by positivity, show η ^ 2 ≠ 0 by positivity]
    rw [Real.sq_sqrt hc_a.le]
  have hz_ge : 1 / 2 ≤ z := by
    have hsq_ge : (1 / 2 : ℝ) ^ 2 ≤ z ^ 2 := by
      rw [hz_sq, le_div_iff₀ (postVarRed_pos hη Δ.stdErr)]
      linarith
    have habs := sq_le_sq.mp hsq_ge
    rwa [abs_of_pos (by norm_num), abs_of_pos hz_pos] at habs
  exact (two_mul_one_sub_cdf_le_of_half_le hz_ge).trans hcost

/-- Non-vacuity witness for `plannerPreferred_of_isCheap`: explicit non-degenerate designs `E` and
`O` (`0 < E.stdErr < O.stdErr`, `0 < O.cost < E.cost < 1`) jointly satisfying
`InTwoDesignSetting η c_a E O` and `IsCheap η c_a E`. -/
theorem exists_inTwoDesignSetting_isCheap :
    ∃ (η c_a : ℝ) (E O : ResearchDesign),
      0 < E.stdErr ∧ E.stdErr < O.stdErr ∧ 0 < O.cost ∧ O.cost < E.cost ∧ E.cost < 1 ∧
      InTwoDesignSetting η c_a E O ∧ IsCheap η c_a E := by
  let E : ResearchDesign := { stdErr := 1, bias := 0, cost := 3 / 4 }
  let O : ResearchDesign := { stdErr := 2, bias := 0, cost := 1 / 2 }
  refine ⟨2, 1 / 100, E, O, by simp [E], NNReal.coe_lt_coe.mp (by norm_num [E, O]),
    by norm_num [O], by norm_num [E, O], by norm_num [E], ?_⟩
  have hE_unb : IsUnbiased E := isUnbiased_iff.mpr rfl
  have hO_unb : IsUnbiased O := isUnbiased_iff.mpr rfl
  have hsqrt100 : √(1 / 100 : ℝ) = 1 / 10 := by
    rw [show (1 / 100 : ℝ) = (1 / 10) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hsq9 : √(9 : ℝ) = 3 := by
    rw [show (9 : ℝ) = 3 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
  have hE_cheap : IsCheap 2 (1 / 100) E := by
    rw [isCheap_iff]
    refine ⟨hE_unb, ?_⟩
    rw [tailProb_eq_two_mul_one_sub_cdf two_pos hE_unb
      (gammaStar_pos two_pos (by norm_num) E.stdErr).le]
    let zE := gammaStar 2 (1 / 100) E.stdErr / √((E.stdErr : ℝ) ^ 2 + 2 ^ 2)
    have hzE_nn : 0 ≤ zE := by dsimp [zE]; rw [gammaStar_def]; positivity
    have hzE_lt : zE < 1 / 4 := by
      dsimp [zE]
      rw [z_div_sigma_eq two_pos E.stdErr, hsqrt100]
      have hsqrt5 : √((E.stdErr : ℝ) ^ 2 + 2 ^ 2) < 3 :=
        (Real.sqrt_lt_sqrt (by positivity) (by norm_num [E])).trans_eq hsq9
      have hnum : √((E.stdErr : ℝ) ^ 2 + 2 ^ 2) * (1 / 10) < 3 * (1 / 10) :=
        mul_lt_mul_of_pos_right hsqrt5 (by norm_num)
      linarith
    have hlb := one_sub_le_two_mul_one_sub_cdf hzE_nn
    change E.cost < 2 * (1 - cdf (gaussianReal 0 1) zE)
    dsimp [E]; linarith
  have hO_cheap : IsCheap 2 (1 / 100) O := by
    rw [isCheap_iff]
    refine ⟨hO_unb, ?_⟩
    rw [tailProb_eq_two_mul_one_sub_cdf two_pos hO_unb
      (gammaStar_pos two_pos (by norm_num) O.stdErr).le]
    let zO := gammaStar 2 (1 / 100) O.stdErr / √((O.stdErr : ℝ) ^ 2 + 2 ^ 2)
    have hzO_nn : 0 ≤ zO := by dsimp [zO]; rw [gammaStar_def]; positivity
    have hzO_lt : zO < 1 / 2 := by
      dsimp [zO]
      rw [z_div_sigma_eq two_pos O.stdErr, hsqrt100]
      have hsqrt8 : √((O.stdErr : ℝ) ^ 2 + 2 ^ 2) < 3 :=
        (Real.sqrt_lt_sqrt (by positivity) (by norm_num [O])).trans_eq hsq9
      have hnum : √((O.stdErr : ℝ) ^ 2 + 2 ^ 2) * (1 / 10) < 3 * (1 / 10) :=
        mul_lt_mul_of_pos_right hsqrt8 (by norm_num)
      linarith
    have hlb := one_sub_le_two_mul_one_sub_cdf hzO_nn
    change O.cost < 2 * (1 - cdf (gaussianReal 0 1) zO)
    dsimp [O]; linarith
  refine ⟨?_, hE_cheap⟩
  rw [inTwoDesignSetting_def]
  exact ⟨two_pos, by norm_num, by norm_num [O], by norm_num [E], hE_unb, hO_unb,
    isWorthwhile_of_isCheap two_pos (by norm_num) hE_cheap,
    isWorthwhile_of_isCheap two_pos (by norm_num) hO_cheap,
    by norm_num [E, O], by norm_num [E, O]⟩

/-- Non-vacuity witness for `plannerPreferred_of_postVarRed_sub_ge`: explicit non-degenerate
expensive designs `E` and `O` (`0 < E.stdErr < O.stdErr`, `0 < O.cost < E.cost < 1`) jointly
satisfying `InTwoDesignSetting η c_a E O`, `IsExpensive η c_a E`, `IsExpensive η c_a O`, and
`(1 - O.cost / E.cost) * c_a ≤ postVarRed η E.stdErr - postVarRed η O.stdErr`. -/
theorem exists_inTwoDesignSetting_expensive_postVarRed_sub_ge :
    ∃ (η c_a : ℝ) (E O : ResearchDesign),
      0 < E.stdErr ∧ E.stdErr < O.stdErr ∧ 0 < O.cost ∧ O.cost < E.cost ∧ E.cost < 1 ∧
      InTwoDesignSetting η c_a E O ∧ IsExpensive η c_a E ∧ IsExpensive η c_a O ∧
      (1 - O.cost / E.cost) * c_a ≤ postVarRed η E.stdErr - postVarRed η O.stdErr := by
  let E : ResearchDesign := { stdErr := 2, bias := 0, cost := 9 / 10 }
  let O : ResearchDesign := { stdErr := 4, bias := 0, cost := 4 / 5 }
  refine ⟨4, 4, E, O, by simp [E], NNReal.coe_lt_coe.mp (by norm_num [E, O]),
    by norm_num [O], by norm_num [E, O], by norm_num [E], ?_⟩
  have hE_unb : IsUnbiased E := isUnbiased_iff.mpr rfl
  have hO_unb : IsUnbiased O := isUnbiased_iff.mpr rfl
  have hpvrE : postVarRed 4 E.stdErr = 64 / 5 := by
    rw [postVarRed_eq_div (by norm_num)]; norm_num [E]
  have hpvrO : postVarRed 4 O.stdErr = 8 := by
    rw [postVarRed_eq_div (by norm_num)]; norm_num [O]
  have hexpE : IsExpensive 4 4 E :=
    isExpensive_of_quarter_postVarRed_le (by norm_num) (by norm_num) hE_unb
      (by norm_num [E]) (by rw [hpvrE]; norm_num)
  have hexpO : IsExpensive 4 4 O :=
    isExpensive_of_quarter_postVarRed_le (by norm_num) (by norm_num) hO_unb
      (by norm_num [O]) (by rw [hpvrO]; norm_num)
  have hwE : IsWorthwhile 4 4 E :=
    isWorthwhile_of_postVarRed_ge (by norm_num) (by norm_num) (by norm_num [E]) hexpE
      (by rw [hpvrE]; norm_num [E])
  have hwO : IsWorthwhile 4 4 O :=
    isWorthwhile_of_postVarRed_ge (by norm_num) (by norm_num) (by norm_num [O]) hexpO
      (by rw [hpvrO]; norm_num [O])
  refine ⟨?_, hexpE, hexpO, by rw [hpvrE, hpvrO]; norm_num [E, O]⟩
  rw [inTwoDesignSetting_def]
  exact ⟨by norm_num, by norm_num, by norm_num [O], by norm_num [E], hE_unb, hO_unb, hwE, hwO,
    by norm_num [E, O], by norm_num [E, O]⟩

/-- Non-vacuity witness for `plannerPreferred_symm_of_postVarRed_sub_le`: explicit non-degenerate
expensive designs `E` and `O` (`0 < E.stdErr < O.stdErr`, `0 < O.cost < E.cost < 1`) jointly
satisfying `InTwoDesignSetting η c_a E O`, `IsExpensive η c_a E`, `IsExpensive η c_a O`, and
`postVarRed η E.stdErr - postVarRed η O.stdErr ≤ (E.cost - (1 + 2 * O.cost) / 3) * c_a`. -/
theorem exists_inTwoDesignSetting_expensive_postVarRed_sub_le :
    ∃ (η c_a : ℝ) (E O : ResearchDesign),
      0 < E.stdErr ∧ E.stdErr < O.stdErr ∧ 0 < O.cost ∧ O.cost < E.cost ∧ E.cost < 1 ∧
      InTwoDesignSetting η c_a E O ∧ IsExpensive η c_a E ∧ IsExpensive η c_a O ∧
      postVarRed η E.stdErr - postVarRed η O.stdErr ≤
        (E.cost - (1 + 2 * O.cost) / 3) * c_a := by
  let sO : ℝ≥0 := NNReal.mk (11 / 5) (by norm_num)
  let E : ResearchDesign := { stdErr := 2, bias := 0, cost := 9 / 10 }
  let O : ResearchDesign := { stdErr := sO, bias := 0, cost := 7 / 10 }
  have hsO_coe : (O.stdErr : ℝ) = 11 / 5 := rfl
  refine ⟨4, 10, E, O, by simp [E], ?_, by norm_num [O], by norm_num [E, O], by norm_num [E], ?_⟩
  · exact NNReal.coe_lt_coe.mp (by rw [hsO_coe]; norm_num [E])
  · have hE_unb : IsUnbiased E := isUnbiased_iff.mpr rfl
    have hO_unb : IsUnbiased O := isUnbiased_iff.mpr rfl
    have hpvrE : postVarRed 4 E.stdErr = 64 / 5 := by
      rw [postVarRed_eq_div (by norm_num)]; norm_num [E]
    have hpvrO : postVarRed 4 O.stdErr = 6400 / 521 := by
      rw [postVarRed_eq_div (by norm_num), hsO_coe]; norm_num
    have hexpE : IsExpensive 4 10 E :=
      isExpensive_of_quarter_postVarRed_le (by norm_num) (by norm_num) hE_unb
        (by norm_num [E]) (by rw [hpvrE]; norm_num)
    have hexpO : IsExpensive 4 10 O :=
      isExpensive_of_quarter_postVarRed_le (by norm_num) (by norm_num) hO_unb
        (by norm_num [O]) (by rw [hpvrO]; norm_num)
    have hwE : IsWorthwhile 4 10 E :=
      isWorthwhile_of_postVarRed_ge (by norm_num) (by norm_num) (by norm_num [E]) hexpE
        (by rw [hpvrE]; norm_num [E])
    have hwO : IsWorthwhile 4 10 O :=
      isWorthwhile_of_postVarRed_ge (by norm_num) (by norm_num) (by norm_num [O]) hexpO
        (by rw [hpvrO]; norm_num [O])
    refine ⟨?_, hexpE, hexpO, by rw [hpvrE, hpvrO]; norm_num [E, O]⟩
    rw [inTwoDesignSetting_def]
    exact ⟨by norm_num, by norm_num, by norm_num [O], by norm_num [E], hE_unb, hO_unb, hwE, hwO,
      by rw [hsO_coe]; norm_num [E], by norm_num [E, O]⟩

/-- Non-vacuity witness for the expensive-`E`, cheap-`O` regime: explicit non-degenerate designs `E`
and `O` (`0 < E.stdErr < O.stdErr`, `0 < O.cost < E.cost < 1`) jointly satisfying
`InTwoDesignSetting η c_a E O`, `IsExpensive η c_a E`, and `IsCheap η c_a O`. -/
theorem exists_inTwoDesignSetting_isExpensive_isCheap :
    ∃ (η c_a : ℝ) (E O : ResearchDesign),
      0 < E.stdErr ∧ E.stdErr < O.stdErr ∧ 0 < O.cost ∧ O.cost < E.cost ∧ E.cost < 1 ∧
      InTwoDesignSetting η c_a E O ∧ IsExpensive η c_a E ∧ IsCheap η c_a O := by
  let E : ResearchDesign := { stdErr := 2, bias := 0, cost := 9 / 10 }
  let O : ResearchDesign := { stdErr := 4, bias := 0, cost := 1 / 10 }
  refine ⟨4, 4, E, O, by simp [E], NNReal.coe_lt_coe.mp (by norm_num [E, O]),
    by norm_num [O], by norm_num [E, O], by norm_num [E], ?_⟩
  have hE_unb : IsUnbiased E := isUnbiased_iff.mpr rfl
  have hO_unb : IsUnbiased O := isUnbiased_iff.mpr rfl
  have hpvrE : postVarRed 4 E.stdErr = 64 / 5 := by
    rw [postVarRed_eq_div (by norm_num)]; norm_num [E]
  have hexpE : IsExpensive 4 4 E :=
    isExpensive_of_quarter_postVarRed_le (by norm_num) (by norm_num) hE_unb
      (by norm_num [E]) (by rw [hpvrE]; norm_num)
  have hwE : IsWorthwhile 4 4 E :=
    isWorthwhile_of_postVarRed_ge (by norm_num) (by norm_num) (by norm_num [E]) hexpE
      (by rw [hpvrE]; norm_num [E])
  have hO_cheap : IsCheap 4 4 O := by
    rw [isCheap_iff]
    refine ⟨hO_unb, ?_⟩
    rw [tailProb_eq_two_mul_one_sub_cdf (by norm_num) hO_unb
      (gammaStar_pos (by norm_num) (by norm_num) O.stdErr).le]
    let zO := gammaStar 4 4 O.stdErr / √((O.stdErr : ℝ) ^ 2 + 4 ^ 2)
    have hzO_nn : 0 ≤ zO := by dsimp [zO]; rw [gammaStar_def]; positivity
    have hzO_lt : zO < 4 / 5 := by
      dsimp [zO]
      rw [z_div_sigma_eq (by norm_num) O.stdErr]
      have hsqrt4 : √(4 : ℝ) = 2 := by
        rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsq36 : √(36 : ℝ) = 6 := by
        rw [show (36 : ℝ) = 6 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
      have hsqrt32 : √((O.stdErr : ℝ) ^ 2 + 4 ^ 2) < 6 :=
        (Real.sqrt_lt_sqrt (by positivity) (by norm_num [O])).trans_eq hsq36
      have hnum : √((O.stdErr : ℝ) ^ 2 + 4 ^ 2) * 2 < 6 * 2 :=
        mul_lt_mul_of_pos_right hsqrt32 (by norm_num)
      rw [hsqrt4]
      norm_num [O] at hnum ⊢
      linarith
    have hlb := one_sub_le_two_mul_one_sub_cdf hzO_nn
    change O.cost < 2 * (1 - cdf (gaussianReal 0 1) zO)
    dsimp [O]; linarith
  refine ⟨?_, hexpE, hO_cheap⟩
  rw [inTwoDesignSetting_def]
  exact ⟨by norm_num, by norm_num, by norm_num [O], by norm_num [E], hE_unb, hO_unb, hwE,
    isWorthwhile_of_isCheap (by norm_num) (by norm_num) hO_cheap,
    by norm_num [E, O], by norm_num [E, O]⟩

private lemma one_sub_six_sevenths_le_two_mul_one_sub_cdf {z : ℝ} (hz : 0 ≤ z) :
    1 - (6 / 7) * z ≤ 2 * (1 - cdf (gaussianReal 0 1) z) := by
  rcases eq_or_lt_of_le hz with rfl | hz_pos
  · rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero]; norm_num
  · have hcont : ContinuousOn (cdf (gaussianReal 0 1)) (Set.Icc 0 z) := fun x _ ↦
      (TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x)
        |>.continuousAt.continuousWithinAt
    obtain ⟨ξ, _, hsl⟩ := exists_hasDerivAt_eq_slope (cdf (gaussianReal 0 1)) _ hz_pos hcont
      fun x _ ↦ TauCeti.Probability.hasDerivAt_cdf_gaussianReal 0 one_ne_zero x
    rw [TauCeti.Probability.cdf_gaussianReal_self 0 one_ne_zero, sub_zero] at hsl
    have hφ_le : gaussianPDFReal 0 1 ξ ≤ 3 / 7 := by
      rw [TauCeti.Probability.gaussianPDFReal_zero_one]
      have hexp : Real.exp (-(ξ ^ 2 / 2)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (neg_nonpos.mpr (by positivity))
      have hsqrt_gt : 7 / 3 < √(2 * Real.pi) := by
        have hlt : (49 / 9 : ℝ) < 2 * Real.pi := by linarith [Real.pi_gt_three]
        have hsq : √(49 / 9 : ℝ) = 7 / 3 := by
          rw [show (49 / 9 : ℝ) = (7 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
        calc
          (7 / 3 : ℝ) = √(49 / 9) := hsq.symm
          _ < √(2 * Real.pi) := Real.sqrt_lt_sqrt (by positivity) hlt
      have hinv : (√(2 * Real.pi))⁻¹ ≤ 3 / 7 := by
        rw [show (3 / 7 : ℝ) = (7 / 3)⁻¹ by norm_num]
        exact (inv_strictAnti₀ (by norm_num) hsqrt_gt).le
      have hpos_inv : 0 ≤ (√(2 * Real.pi))⁻¹ := inv_nonneg.mpr (Real.sqrt_nonneg _)
      exact (mul_le_of_le_one_right hpos_inv hexp).trans hinv
    have hcdf_le : cdf (gaussianReal 0 1) z - 1 / 2 ≤ (3 / 7) * z := by
      have hm := (div_le_iff₀ hz_pos).mp (hsl ▸ hφ_le)
      linarith
    linarith

/-- Non-vacuity witness for `plannerPreferred_symm_of_isCheap_right_postVarRed_sub_le`: explicit
non-degenerate designs `E` and `O` (`0 < E.stdErr < O.stdErr`, `0 < O.cost < E.cost < 1`) jointly
satisfying `InTwoDesignSetting η c_a E O`, `IsExpensive η c_a E`, `IsCheap η c_a O`, and
`postVarRed η E.stdErr - postVarRed η O.stdErr ≤
(E.cost - (1 + 2 * tailProb η O (gammaStar η c_a O.stdErr)) / 3) * c_a`. -/
theorem exists_inTwoDesignSetting_isExpensive_isCheap_symm :
    ∃ (η c_a : ℝ) (E O : ResearchDesign),
      0 < E.stdErr ∧ E.stdErr < O.stdErr ∧ 0 < O.cost ∧ O.cost < E.cost ∧ E.cost < 1 ∧
      InTwoDesignSetting η c_a E O ∧ IsExpensive η c_a E ∧ IsCheap η c_a O ∧
      postVarRed η E.stdErr - postVarRed η O.stdErr ≤
        (E.cost - (1 + 2 * tailProb η O (gammaStar η c_a O.stdErr)) / 3) * c_a := by
  let sO : ℝ≥0 := NNReal.mk (11 / 5) (by norm_num)
  let E : ResearchDesign := { stdErr := 2, bias := 0, cost := 9 / 10 }
  let O : ResearchDesign := { stdErr := sO, bias := 0, cost := 1 / 10 }
  have hsO_coe : (O.stdErr : ℝ) = 11 / 5 := rfl
  refine ⟨4, 10, E, O, by simp [E], ?_, by norm_num [O], by norm_num [E, O], by norm_num [E], ?_⟩
  · exact NNReal.coe_lt_coe.mp (by rw [hsO_coe]; norm_num [E])
  · have hE_unb : IsUnbiased E := isUnbiased_iff.mpr rfl
    have hO_unb : IsUnbiased O := isUnbiased_iff.mpr rfl
    have hpvrE : postVarRed 4 E.stdErr = 64 / 5 := by
      rw [postVarRed_eq_div (by norm_num)]; norm_num [E]
    have hpvrO : postVarRed 4 O.stdErr = 6400 / 521 := by
      rw [postVarRed_eq_div (by norm_num), hsO_coe]; norm_num
    have hexpE : IsExpensive 4 10 E :=
      isExpensive_of_quarter_postVarRed_le (by norm_num) (by norm_num) hE_unb
        (by norm_num [E]) (by rw [hpvrE]; norm_num)
    have hwE : IsWorthwhile 4 10 E :=
      isWorthwhile_of_postVarRed_ge (by norm_num) (by norm_num) (by norm_num [E]) hexpE
        (by rw [hpvrE]; norm_num [E])
    let zO := gammaStar 4 10 O.stdErr / √((O.stdErr : ℝ) ^ 2 + 4 ^ 2)
    have hzO_eq : zO = √((O.stdErr : ℝ) ^ 2 + 4 ^ 2) * √10 / 16 := by
      dsimp [zO]
      rw [z_div_sigma_eq (by norm_num) O.stdErr]
      ring
    have hzO_nn : 0 ≤ zO := by dsimp [zO]; rw [gammaStar_def]; positivity
    have htail_eq :
        tailProb 4 O (gammaStar 4 10 O.stdErr) = 2 * (1 - cdf (gaussianReal 0 1) zO) :=
      tailProb_eq_two_mul_one_sub_cdf (by norm_num) hO_unb
        (gammaStar_pos (by norm_num) (by norm_num) O.stdErr).le
    have hsqrt_O_lt : √((O.stdErr : ℝ) ^ 2 + 4 ^ 2) < 23 / 5 := by
      have hsq : √((23 / 5 : ℝ) ^ 2) = 23 / 5 := Real.sqrt_sq (by norm_num)
      refine (Real.sqrt_lt_sqrt (by positivity) ?_).trans_eq hsq
      rw [hsO_coe]; norm_num
    have hsqrt_10_lt : √(10 : ℝ) < 16 / 5 := by
      have hsq : √((16 / 5 : ℝ) ^ 2) = 16 / 5 := Real.sqrt_sq (by norm_num)
      exact (Real.sqrt_lt_sqrt (by positivity) (by norm_num)).trans_eq hsq
    have hzO_lt : zO < 23 / 25 := by
      rw [hzO_eq]
      have hmul : √((O.stdErr : ℝ) ^ 2 + 4 ^ 2) * √10 < (23 / 5) * (16 / 5) :=
        mul_lt_mul'' hsqrt_O_lt hsqrt_10_lt (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)
      linarith
    have hO_cheap : IsCheap 4 10 O := by
      rw [isCheap_iff, htail_eq]
      refine ⟨hO_unb, ?_⟩
      have hlb := one_sub_six_sevenths_le_two_mul_one_sub_cdf hzO_nn
      dsimp [O]; linarith
    have hsqrt_O_gt : 4 < √((O.stdErr : ℝ) ^ 2 + 4 ^ 2) := by
      have hsq : √((4 : ℝ) ^ 2) = 4 := Real.sqrt_sq (by norm_num)
      refine hsq.symm.trans_lt (Real.sqrt_lt_sqrt (by positivity) ?_)
      rw [hsO_coe]; norm_num
    have hsqrt_10_gt : 3 < √(10 : ℝ) := by
      have hsq : √((3 : ℝ) ^ 2) = 3 := Real.sqrt_sq (by norm_num)
      exact hsq.symm.trans_lt (Real.sqrt_lt_sqrt (by positivity) (by norm_num))
    have hzO_ge : 1 / 2 ≤ zO := by
      rw [hzO_eq]
      have hmul : (4 : ℝ) * 3 < √((O.stdErr : ℝ) ^ 2 + 4 ^ 2) * √10 :=
        mul_lt_mul'' hsqrt_O_gt hsqrt_10_gt (by norm_num) (by norm_num)
      norm_num at hmul
      linarith
    have htail_le : tailProb 4 O (gammaStar 4 10 O.stdErr) ≤ 49 / 72 := by
      rw [htail_eq]
      exact two_mul_one_sub_cdf_le_of_half_le hzO_ge
    refine ⟨?_, hexpE, hO_cheap, ?_⟩
    · rw [inTwoDesignSetting_def]
      exact ⟨by norm_num, by norm_num, by norm_num [O], by norm_num [E], hE_unb, hO_unb, hwE,
        isWorthwhile_of_isCheap (by norm_num) (by norm_num) hO_cheap,
        by rw [hsO_coe]; norm_num [E], by norm_num [E, O]⟩
    · rw [hpvrE, hpvrO]
      dsimp [E]
      linarith

end Papers.arxiv_2504_21156
