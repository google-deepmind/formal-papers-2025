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

public import PaperLib.Probability.Cdf.QuantileConvergence
public import Mathlib.MeasureTheory.Measure.Prod
public import Mathlib.Probability.Distributions.Gaussian.Real
public import TauCeti.MeasureTheory.MeasurableSpace.Option

/-!
# Core Definitions for Publication Design with Incentives in Mind

This module defines the canonical probability spaces, research designs, Bayesian audience actions,
planner loss functionals, researcher payoff functionals, threshold and linearly smoothed cutoff
publication rules, and equilibrium concepts for verifiable and unverifiable research designs.

## Main declarations

* `Papers.arxiv_2504_21156.ResearchDesign`: a research design with standard error, bias, and
  private execution cost.
* `Papers.arxiv_2504_21156.noiseJointMeasure`: joint Gaussian distribution of the true parameter
  and sampling noise on `ℝ × ℝ`.
* `Papers.arxiv_2504_21156.audienceActionPublished`, `Papers.arxiv_2504_21156.audienceAction`:
  Bayesian posterior mean action conditional on publication and non-publication.
* `Papers.arxiv_2504_21156.plannerLoss`, `Papers.arxiv_2504_21156.expectedPlannerLoss`:
  planner quadratic estimation loss plus attention cost.
* `Papers.arxiv_2504_21156.IsConstrainedOptimalRule`, `Papers.arxiv_2504_21156.optCutoff`:
  constrained optimal publication rules and optimal symmetric threshold under verifiable designs.
* `Papers.arxiv_2504_21156.IsCheap`, `Papers.arxiv_2504_21156.IsExpensive`,
  `Papers.arxiv_2504_21156.IsWorthwhile`, `Papers.arxiv_2504_21156.PlannerPreferred`:
  design classification and welfare comparison predicates.
* `Papers.arxiv_2504_21156.postVarRed`, `Papers.arxiv_2504_21156.upsilon`:
  posterior variance reduction and truncated-normal gain function.
* `Papers.arxiv_2504_21156.linearlySmoothedCutoff`,
  `Papers.arxiv_2504_21156.IsPlannerPreferredBestResponse`,
  `Papers.arxiv_2504_21156.IsOptimalManipRule`:
  linearly smoothed cutoff rules and planner-preferred equilibrium under unverifiable designs.
* `Papers.arxiv_2504_21156.incentiveCost`:
  incentive cost of implementing a verifiable experiment relative to zero-cost execution.

## Source correspondence

* `main_arxiv.tex` (`arXiv:2504.21156v2`):
  `\label{sec:setup}`,
  `\label{set:pre_analysis}`.

## Formalization Notes

* Equation `\label{eqn:loss}` (`main_arxiv.tex:286`) prints `- c_a p(X, \Delta)` instead of
  `+ c_a p(X, \Delta)`; all formal lemmas and theorems in the paper (`\label{lem:loss}`, and
  subsequent results) add `+ c_a p(X, \Delta)` to the loss.
* Equation `\label{eqn:p_star_manipulation}` (`main_arxiv.tex:982`) prints `\argmax` instead of
  `\argmin` for the planner's expected loss minimization stated on `main_arxiv.tex:973`.
  Both discrepancies are documented with counterexamples in `README.md#formalization-notes`.
-/

public section

namespace Papers.arxiv_2504_21156

open MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

/-! ### Section 2: Model primitives, Gaussian joint law, audience action, and payoffs -/

/-- A research design `Δ` characterized by its residual standard error `S_Δ ≥ 0` (so variance is
`S_Δ^2`), audience-unobserved bias `β_Δ ∈ ℝ`, and private researcher execution cost `C_Δ ∈ ℝ`. -/
@[ext]
structure ResearchDesign where
  /-- Residual standard error `S_Δ ≥ 0` of the design. -/
  stdErr : ℝ≥0
  /-- Audience-unobserved bias `β_Δ ∈ ℝ` of the design. -/
  bias : ℝ
  /-- Private researcher cost `C_Δ ∈ ℝ` of executing the design. -/
  cost : ℝ

/-- Variance `S_Δ^2` of a research design as a nonnegative real number. -/
def ResearchDesign.variance (Δ : ResearchDesign) : ℝ≥0 :=
  Δ.stdErr ^ 2

theorem ResearchDesign.variance_def (Δ : ResearchDesign) :
    Δ.variance = Δ.stdErr ^ 2 := by rfl

@[simp]
theorem ResearchDesign.coe_variance (Δ : ResearchDesign) :
    (Δ.variance : ℝ) = (Δ.stdErr : ℝ) ^ 2 := by
  simp [ResearchDesign.variance]

/-- A research design is unbiased when its audience-unobserved bias vanishes (`β_Δ = 0`). -/
def IsUnbiased (Δ : ResearchDesign) : Prop :=
  Δ.bias = 0

theorem isUnbiased_def (Δ : ResearchDesign) : IsUnbiased Δ = (Δ.bias = 0) := by rfl

@[simp]
theorem isUnbiased_iff {Δ : ResearchDesign} : IsUnbiased Δ ↔ Δ.bias = 0 := by rfl

/-- Canonical product Gaussian measure `𝒩(0, η^2) ⊗ 𝒩(0, S^2)` on `(θ, ε) ∈ ℝ × ℝ`. -/
noncomputable def noiseJointMeasure (η : ℝ) (S : ℝ≥0) : Measure (ℝ × ℝ) :=
  (gaussianReal (0 : ℝ) ⟨η ^ 2, sq_nonneg η⟩).prod (gaussianReal (0 : ℝ) (S ^ 2))

theorem noiseJointMeasure_def (η : ℝ) (S : ℝ≥0) :
    noiseJointMeasure η S =
      (gaussianReal (0 : ℝ) ⟨η ^ 2, sq_nonneg η⟩).prod (gaussianReal (0 : ℝ) (S ^ 2)) := by rfl

/-- The joint noise distribution `noiseJointMeasure η S` is a probability measure. -/
instance instIsProbabilityMeasureNoiseJointMeasure (η : ℝ) (S : ℝ≥0) :
    IsProbabilityMeasure (noiseJointMeasure η S) := by
  rw [noiseJointMeasure_def]
  have h1 := instIsProbabilityMeasureGaussianReal (0 : ℝ) ⟨η ^ 2, sq_nonneg η⟩
  have h2 := instIsProbabilityMeasureGaussianReal (0 : ℝ) (S ^ 2)
  exact Measure.prod.instIsProbabilityMeasure _ _

/-- Realized study statistic `X(Δ) = θ + β_Δ + ε` on the canonical `(θ, ε)` sample space. -/
def obsX (Δ : ResearchDesign) (ω : ℝ × ℝ) : ℝ :=
  ω.1 + Δ.bias + ω.2

theorem obsX_def (Δ : ResearchDesign) :
    obsX Δ = fun ω : ℝ × ℝ ↦ ω.1 + Δ.bias + ω.2 := by rfl

@[simp]
theorem obsX_apply (Δ : ResearchDesign) (ω : ℝ × ℝ) :
    obsX Δ ω = ω.1 + Δ.bias + ω.2 := by rfl

/-- Marginal Gaussian law `𝒩(β_Δ, η^2 + S_Δ^2)` of the observed statistic `X(Δ)`. -/
noncomputable def obsLaw (η : ℝ) (Δ : ResearchDesign) : Measure ℝ :=
  gaussianReal Δ.bias (⟨η ^ 2, sq_nonneg η⟩ + Δ.stdErr ^ 2)

theorem obsLaw_def (η : ℝ) (Δ : ResearchDesign) :
    obsLaw η Δ = gaussianReal Δ.bias (⟨η ^ 2, sq_nonneg η⟩ + Δ.stdErr ^ 2) := by rfl

/-- The marginal observation law `obsLaw η Δ` is a probability measure. -/
instance instIsProbabilityMeasureObsLaw (η : ℝ) (Δ : ResearchDesign) :
    IsProbabilityMeasure (obsLaw η Δ) := by
  unfold obsLaw
  infer_instance

/-- Proportional Bayesian shrinkage weight `ω = η^2 / (S^2 + η^2)`. -/
noncomputable def posteriorWeight (η : ℝ) (S : ℝ≥0) : ℝ :=
  η ^ 2 / ((S : ℝ) ^ 2 + η ^ 2)

theorem posteriorWeight_def (η : ℝ) (S : ℝ≥0) :
    posteriorWeight η S = η ^ 2 / ((S : ℝ) ^ 2 + η ^ 2) := by rfl

/-- Bayesian audience posterior mean `X η^2 / (S^2 + η^2)` conditional on publication, formed
under the audience belief `β_Δ = 0`. -/
noncomputable def audienceActionPublished (η : ℝ) (S : ℝ≥0) (x : ℝ) : ℝ :=
  x * η ^ 2 / ((S : ℝ) ^ 2 + η ^ 2)

theorem audienceActionPublished_def (η : ℝ) (S : ℝ≥0) (x : ℝ) :
    audienceActionPublished η S x = x * η ^ 2 / ((S : ℝ) ^ 2 + η ^ 2) := by rfl

@[simp]
theorem audienceActionPublished_eq_mul_posteriorWeight (η : ℝ) (S : ℝ≥0) (x : ℝ) :
    audienceActionPublished η S x = posteriorWeight η S * x := by
  unfold audienceActionPublished posteriorWeight
  ring

/-- Audience optimal action `a_p⋆(X, Δ)` as a function of the study outcome and whether the study
is published (`true` yields `X η^2 / (S^2 + η^2)`, `false` yields `0`). -/
noncomputable def audienceAction (η : ℝ) (S : ℝ≥0) (x : ℝ) (published : Bool) : ℝ :=
  if published then audienceActionPublished η S x else 0

theorem audienceAction_def (η : ℝ) (S : ℝ≥0) (x : ℝ) (published : Bool) :
    audienceAction η S x published =
      if published then audienceActionPublished η S x else 0 := by rfl

@[simp]
theorem audienceAction_true (η : ℝ) (S : ℝ≥0) (x : ℝ) :
    audienceAction η S x true = audienceActionPublished η S x := by rfl

@[simp]
theorem audienceAction_false (η : ℝ) (S : ℝ≥0) (x : ℝ) :
    audienceAction η S x false = 0 := by rfl

/-- Planner expected loss conditional on `(X, θ)` when the study is published with probability
`pVal ∈ [0, 1]`, combining quadratic audience estimation error and attention cost `+ c_a * pVal`. -/
noncomputable def plannerLoss (η c_a : ℝ) (S : ℝ≥0) (pVal x θ : ℝ) : ℝ :=
  pVal * (θ - audienceActionPublished η S x) ^ 2 + (1 - pVal) * θ ^ 2 + c_a * pVal

theorem plannerLoss_def (η c_a : ℝ) (S : ℝ≥0) (pVal x θ : ℝ) :
    plannerLoss η c_a S pVal x θ =
      pVal * (θ - audienceActionPublished η S x) ^ 2 + (1 - pVal) * θ ^ 2 + c_a * pVal := by rfl

/-- Literal sign-flipped loss expression printed in Equation (2) (`main_arxiv.tex:286`) with
`- c_a * pVal`, retained solely to demonstrate its discrepancy with Lemma 1 in
`README.md#formalization-notes`. -/
noncomputable def literalPrintedLoss (η c_a : ℝ) (S : ℝ≥0) (pVal x θ : ℝ) : ℝ :=
  pVal * (θ - audienceActionPublished η S x) ^ 2 + (1 - pVal) * θ ^ 2 - c_a * pVal

theorem literalPrintedLoss_def (η c_a : ℝ) (S : ℝ≥0) (pVal x θ : ℝ) :
    literalPrintedLoss η c_a S pVal x θ =
      pVal * (θ - audienceActionPublished η S x) ^ 2 + (1 - pVal) * θ ^ 2 - c_a * pVal := by rfl

/-- Researcher payoff `pVal - C_Δ` given publication probability `pVal` and execution cost `C_Δ`. -/
def researcherPayoff (cost pVal : ℝ) : ℝ :=
  pVal - cost

theorem researcherPayoff_def (cost pVal : ℝ) :
    researcherPayoff cost pVal = pVal - cost := by rfl

@[simp]
theorem researcherPayoff_apply (cost pVal : ℝ) :
    researcherPayoff cost pVal = pVal - cost := by rfl

/-- A single-design (or design-blind) publication rule is a Borel measurable function
`p : ℝ → ℝ` taking values in `[0, 1]`. -/
def IsPublicationRule (p : ℝ → ℝ) : Prop :=
  Measurable p ∧ ∀ x, p x ∈ Set.Icc (0 : ℝ) 1

theorem isPublicationRule_def (p : ℝ → ℝ) :
    IsPublicationRule p = (Measurable p ∧ ∀ x, p x ∈ Set.Icc (0 : ℝ) 1) := by rfl

@[simp]
theorem isPublicationRule_iff {p : ℝ → ℝ} :
    IsPublicationRule p ↔ Measurable p ∧ ∀ x, p x ∈ Set.Icc (0 : ℝ) 1 := by rfl

/-! ### Section 3: Verifiable designs, constrained optimal rules, worthwhileness, comparisons -/

/-- Ex-ante expected planner loss `𝔼[ℒ_p(X(Δ), Δ, θ)]` when implementing design `Δ` under rule
`p`. -/
noncomputable def expectedPlannerLoss (η c_a : ℝ) (Δ : ResearchDesign) (p : ℝ → ℝ) : ℝ :=
  ∫ ω, plannerLoss η c_a Δ.stdErr (p (obsX Δ ω)) (obsX Δ ω) ω.1 ∂noiseJointMeasure η Δ.stdErr

theorem expectedPlannerLoss_def (η c_a : ℝ) (Δ : ResearchDesign) (p : ℝ → ℝ) :
    expectedPlannerLoss η c_a Δ p =
      ∫ ω, plannerLoss η c_a Δ.stdErr (p (obsX Δ ω)) (obsX Δ ω) ω.1
        ∂noiseJointMeasure η Δ.stdErr := by rfl

/-- Ex-ante expected researcher payoff `𝔼[v_p(X(Δ), Δ)]` when implementing design `Δ` under rule
`p`. -/
noncomputable def expectedResearcherPayoff (η : ℝ) (Δ : ResearchDesign) (p : ℝ → ℝ) : ℝ :=
  ∫ ω, researcherPayoff Δ.cost (p (obsX Δ ω)) ∂noiseJointMeasure η Δ.stdErr

theorem expectedResearcherPayoff_def (η : ℝ) (Δ : ResearchDesign) (p : ℝ → ℝ) :
    expectedResearcherPayoff η Δ p =
      ∫ ω, researcherPayoff Δ.cost (p (obsX Δ ω)) ∂noiseJointMeasure η Δ.stdErr := by rfl

/-- A constrained optimal publication rule for design `Δ` is a Borel measurable
`[0, 1]`-valued rule satisfying researcher individual rationality `𝔼[v_p(X(Δ), Δ)] ≥ 0` that
minimizes `𝔼[ℒ_p(X(Δ), Δ, θ)]` among all individually rational publication rules. -/
def IsConstrainedOptimalRule (η c_a : ℝ) (Δ : ResearchDesign) (p : ℝ → ℝ) : Prop :=
  IsPublicationRule p ∧
    0 ≤ expectedResearcherPayoff η Δ p ∧
    ∀ q, IsPublicationRule q → 0 ≤ expectedResearcherPayoff η Δ q →
      expectedPlannerLoss η c_a Δ p ≤ expectedPlannerLoss η c_a Δ q

theorem isConstrainedOptimalRule_def (η c_a : ℝ) (Δ : ResearchDesign) (p : ℝ → ℝ) :
    IsConstrainedOptimalRule η c_a Δ p =
      (IsPublicationRule p ∧
        0 ≤ expectedResearcherPayoff η Δ p ∧
        ∀ q, IsPublicationRule q → 0 ≤ expectedResearcherPayoff η Δ q →
          expectedPlannerLoss η c_a Δ p ≤ expectedPlannerLoss η c_a Δ q) := by rfl

/-- Symmetric threshold publication rule `1{|x| ≥ t}`. -/
noncomputable def thresholdRule (t x : ℝ) : ℝ :=
  if t ≤ |x| then 1 else 0

theorem thresholdRule_def (t x : ℝ) :
    thresholdRule t x = if t ≤ |x| then 1 else 0 := by rfl

@[simp]
theorem thresholdRule_of_le {t x : ℝ} (h : t ≤ |x|) : thresholdRule t x = 1 := by
  unfold thresholdRule
  split_ifs
  rfl

@[simp]
theorem thresholdRule_of_lt {t x : ℝ} (h : |x| < t) : thresholdRule t x = 0 := by
  unfold thresholdRule
  split_ifs with hle
  · linarith
  · rfl

/-- First-best unconstrained publication threshold `γ⋆_Δ = ((S^2 + η^2) / η^2) √c_a`. -/
noncomputable def gammaStar (η c_a : ℝ) (S : ℝ≥0) : ℝ :=
  (((S : ℝ) ^ 2 + η ^ 2) / η ^ 2) * √c_a

theorem gammaStar_def (η c_a : ℝ) (S : ℝ≥0) :
    gammaStar η c_a S = (((S : ℝ) ^ 2 + η ^ 2) / η ^ 2) * √c_a := by rfl

/-- Extended-real standard normal quantile `Φ⁻¹(u) ∈ [-∞, +∞]`, defined canonically as the
infimum in `EReal` of `{x : ℝ | u ≤ Φ(x)}` so that `Φ⁻¹(0) = -∞` without finite `sInf`
truncation. -/
noncomputable def erealStdNormalQuantile (u : ℝ) : EReal :=
  sInf (Real.toEReal '' {x : ℝ | u ≤ cdf (gaussianReal 0 1) x})

theorem erealStdNormalQuantile_def (u : ℝ) :
    erealStdNormalQuantile u =
      sInf (Real.toEReal '' {x : ℝ | u ≤ cdf (gaussianReal 0 1) x}) := by rfl

/-- Optimal constrained publication threshold `t⋆_Δ = min(γ⋆_Δ, |Φ⁻¹(C_Δ/2)| √(S_Δ^2 + η^2))`
evaluated via the extended-real quantile so both `C_Δ = 0` (`|Φ⁻¹(0)| = ∞`, giving `γ⋆_Δ`) and
`0 < C_Δ ≤ 1` (giving `min(γ⋆_Δ, |stdNormalQuantile (C_Δ/2)| √(S_Δ^2 + η^2))`) are exact. -/
noncomputable def optCutoff (η c_a : ℝ) (Δ : ResearchDesign) : ℝ :=
  (min (ENNReal.ofReal (gammaStar η c_a Δ.stdErr))
    ((erealStdNormalQuantile (Δ.cost / 2)).abs *
      ENNReal.ofReal √((Δ.stdErr : ℝ) ^ 2 + η ^ 2))).toReal

theorem optCutoff_def (η c_a : ℝ) (Δ : ResearchDesign) :
    optCutoff η c_a Δ =
      (min (ENNReal.ofReal (gammaStar η c_a Δ.stdErr))
        ((erealStdNormalQuantile (Δ.cost / 2)).abs *
          ENNReal.ofReal √((Δ.stdErr : ℝ) ^ 2 + η ^ 2))).toReal := by rfl

/-- Two-sided tail probability `ℙ(|X(Δ)| ≥ t)` under the study joint distribution. -/
noncomputable def tailProb (η : ℝ) (Δ : ResearchDesign) (t : ℝ) : ℝ :=
  (noiseJointMeasure η Δ.stdErr).real {ω | t ≤ |obsX Δ ω|}

theorem tailProb_def (η : ℝ) (Δ : ResearchDesign) (t : ℝ) :
    tailProb η Δ t = (noiseJointMeasure η Δ.stdErr).real {ω | t ≤ |obsX Δ ω|} := by rfl

/-- An unbiased design `Δ` is cheap if `C_Δ < ℙ(|X(Δ)| ≥ γ⋆_Δ)`. -/
def IsCheap (η c_a : ℝ) (Δ : ResearchDesign) : Prop :=
  IsUnbiased Δ ∧ Δ.cost < tailProb η Δ (gammaStar η c_a Δ.stdErr)

theorem isCheap_def (η c_a : ℝ) (Δ : ResearchDesign) :
    IsCheap η c_a Δ = (IsUnbiased Δ ∧ Δ.cost < tailProb η Δ (gammaStar η c_a Δ.stdErr)) := by rfl

@[simp]
theorem isCheap_iff {η c_a : ℝ} {Δ : ResearchDesign} :
    IsCheap η c_a Δ ↔ IsUnbiased Δ ∧ Δ.cost < tailProb η Δ (gammaStar η c_a Δ.stdErr) := by rfl

/-- An unbiased design `Δ` is expensive if it is not cheap, i.e.,
`ℙ(|X(Δ)| ≥ γ⋆_Δ) ≤ C_Δ`. -/
def IsExpensive (η c_a : ℝ) (Δ : ResearchDesign) : Prop :=
  IsUnbiased Δ ∧ tailProb η Δ (gammaStar η c_a Δ.stdErr) ≤ Δ.cost

theorem isExpensive_def (η c_a : ℝ) (Δ : ResearchDesign) :
    IsExpensive η c_a Δ =
      (IsUnbiased Δ ∧ tailProb η Δ (gammaStar η c_a Δ.stdErr) ≤ Δ.cost) := by rfl

@[simp]
theorem isExpensive_iff {η c_a : ℝ} {Δ : ResearchDesign} :
    IsExpensive η c_a Δ ↔
      IsUnbiased Δ ∧ tailProb η Δ (gammaStar η c_a Δ.stdErr) ≤ Δ.cost := by rfl

/-- Planner's constrained optimal expected loss `ℒ⋆_Δ`, defined as the infimum of
`𝔼[ℒ_p(X(Δ), Δ, θ)]` over all individually rational Borel publication rules `p`. -/
noncomputable def optimalDesignLoss (η c_a : ℝ) (Δ : ResearchDesign) : ℝ :=
  sInf (expectedPlannerLoss η c_a Δ ''
    {p | IsPublicationRule p ∧ 0 ≤ expectedResearcherPayoff η Δ p})

theorem optimalDesignLoss_def (η c_a : ℝ) (Δ : ResearchDesign) :
    optimalDesignLoss η c_a Δ =
      sInf (expectedPlannerLoss η c_a Δ ''
        {p | IsPublicationRule p ∧ 0 ≤ expectedResearcherPayoff η Δ p}) := by rfl

/-- A design `Δ` is worthwhile if its constrained optimal expected loss is at most the no-study
prior variance `η^2` (`ℒ⋆_Δ ≤ η^2`). -/
def IsWorthwhile (η c_a : ℝ) (Δ : ResearchDesign) : Prop :=
  optimalDesignLoss η c_a Δ ≤ η ^ 2

theorem isWorthwhile_def (η c_a : ℝ) (Δ : ResearchDesign) :
    IsWorthwhile η c_a Δ = (optimalDesignLoss η c_a Δ ≤ η ^ 2) := by rfl

@[simp]
theorem isWorthwhile_iff {η c_a : ℝ} {Δ : ResearchDesign} :
    IsWorthwhile η c_a Δ ↔ optimalDesignLoss η c_a Δ ≤ η ^ 2 := by rfl

/-- Posterior variance reduction `PostVarRed(Δ) = η^2 - S_Δ^2 η^2 / (S_Δ^2 + η^2)`. -/
noncomputable def postVarRed (η : ℝ) (S : ℝ≥0) : ℝ :=
  η ^ 2 - (S : ℝ) ^ 2 * η ^ 2 / ((S : ℝ) ^ 2 + η ^ 2)

theorem postVarRed_def (η : ℝ) (S : ℝ≥0) :
    postVarRed η S = η ^ 2 - (S : ℝ) ^ 2 * η ^ 2 / ((S : ℝ) ^ 2 + η ^ 2) := by rfl

/-- Truncated-normal variance gain function
`Υ(t) = 2 Φ⁻¹(1 - t/2) φ(Φ⁻¹(1 - t/2)) + t` from Lemma `\label{lem:threshold}`. -/
noncomputable def upsilon (t : ℝ) : ℝ :=
  2 * stdNormalQuantile (1 - t / 2) * gaussianPDFReal 0 1 (stdNormalQuantile (1 - t / 2)) + t

theorem upsilon_def (t : ℝ) :
    upsilon t =
      2 * stdNormalQuantile (1 - t / 2) *
        gaussianPDFReal 0 1 (stdNormalQuantile (1 - t / 2)) + t := by rfl

/-- Design `Δ` is planner-preferred to design `Δ'` if `ℒ⋆_Δ < ℒ⋆_{Δ'}`. -/
def PlannerPreferred (η c_a : ℝ) (Δ Δ' : ResearchDesign) : Prop :=
  optimalDesignLoss η c_a Δ < optimalDesignLoss η c_a Δ'

theorem plannerPreferred_def (η c_a : ℝ) (Δ Δ' : ResearchDesign) :
    PlannerPreferred η c_a Δ Δ' = (optimalDesignLoss η c_a Δ < optimalDesignLoss η c_a Δ') := by
  rfl

@[simp]
theorem plannerPreferred_iff {η c_a : ℝ} {Δ Δ' : ResearchDesign} :
    PlannerPreferred η c_a Δ Δ' ↔ optimalDesignLoss η c_a Δ < optimalDesignLoss η c_a Δ' := by rfl

/-- Standing hypotheses of Setting `\label{set:1}` comparing a more precise, costlier design `E`
against a noisier, lower-cost design `O`, both unbiased and worthwhile. -/
def InTwoDesignSetting (η c_a : ℝ) (E O : ResearchDesign) : Prop :=
  0 < η ∧ 0 < c_a ∧ 0 ≤ O.cost ∧ E.cost ≤ 1 ∧
    IsUnbiased E ∧ IsUnbiased O ∧
    IsWorthwhile η c_a E ∧ IsWorthwhile η c_a O ∧
    (E.stdErr : ℝ) ^ 2 < (O.stdErr : ℝ) ^ 2 ∧ O.cost < E.cost

theorem inTwoDesignSetting_def (η c_a : ℝ) (E O : ResearchDesign) :
    InTwoDesignSetting η c_a E O =
      (0 < η ∧ 0 < c_a ∧ 0 ≤ O.cost ∧ E.cost ≤ 1 ∧
        IsUnbiased E ∧ IsUnbiased O ∧
        IsWorthwhile η c_a E ∧ IsWorthwhile η c_a O ∧
        (E.stdErr : ℝ) ^ 2 < (O.stdErr : ℝ) ^ 2 ∧ O.cost < E.cost) := by rfl

/-! ### Section 4: Unverifiable designs, linearly smoothed cutoffs, and manipulation equilibrium -/

/-- Linearly smoothed cutoff publication rule `p_{X⋆, k}(X)` with cutoff `xStar` and slope `k`
(`main_arxiv.tex:989–996`). -/
noncomputable def linearlySmoothedCutoff (xStar k x : ℝ) : ℝ :=
  if |x| ≤ xStar - 1 / k then 0
  else if |x| < xStar then 1 - k * (xStar - |x|)
  else 1

theorem linearlySmoothedCutoff_def (xStar k x : ℝ) :
    linearlySmoothedCutoff xStar k x =
      if |x| ≤ xStar - 1 / k then 0
      else if |x| < xStar then 1 - k * (xStar - |x|)
      else 1 := by rfl

theorem linearlySmoothedCutoff_of_le {xStar k x : ℝ} (h : |x| ≤ xStar - 1 / k) :
    linearlySmoothedCutoff xStar k x = 0 := by
  unfold linearlySmoothedCutoff
  split_ifs
  rfl

theorem linearlySmoothedCutoff_of_mem_Ioo {xStar k x : ℝ}
    (h1 : xStar - 1 / k < |x|) (h2 : |x| < xStar) :
    linearlySmoothedCutoff xStar k x = 1 - k * (xStar - |x|) := by
  unfold linearlySmoothedCutoff
  split_ifs <;> linarith

theorem linearlySmoothedCutoff_of_ge {xStar k x : ℝ} (hk : 0 < k) (h : xStar ≤ |x|) :
    linearlySmoothedCutoff xStar k x = 1 := by
  have hpos : 0 < 1 / k := div_pos one_pos hk
  unfold linearlySmoothedCutoff
  split_ifs <;> linarith

/-- Realized researcher type `Y = θ + ε` in Setting `\label{set:model_p_hacking}`. -/
def researcherType (ω : ℝ × ℝ) : ℝ :=
  ω.1 + ω.2

theorem researcherType_def : researcherType = fun ω : ℝ × ℝ ↦ ω.1 + ω.2 := by rfl

@[simp]
theorem researcherType_apply (ω : ℝ × ℝ) : researcherType ω = ω.1 + ω.2 := by rfl

/-- Standing parameter domain of Setting `\label{set:model_p_hacking}`: `η > 0`, `c_a > 0`,
manipulation cost `0 < c_m`, and fixed research cost `0 ≤ C_0 < 1`. -/
def InManipSetting (η c_a c_m C_0 : ℝ) : Prop :=
  0 < η ∧ 0 < c_a ∧ 0 < c_m ∧ 0 ≤ C_0 ∧ C_0 < 1

theorem inManipSetting_def (η c_a c_m C_0 : ℝ) :
    InManipSetting η c_a c_m C_0 = (0 < η ∧ 0 < c_a ∧ 0 < c_m ∧ 0 ≤ C_0 ∧ C_0 < 1) := by rfl

/-- Realized researcher payoff at type `y = θ + ε` under publication rule `p` for choice
`d : Option ℝ`, where `none` represents not conducting a study (payoff `0`) and `some β` chooses
design `Δ = β` with cost `c_m |β| + C_0`. -/
def manipResearcherPayoff (c_m C_0 : ℝ) (p : ℝ → ℝ) (y : ℝ) : Option ℝ → ℝ
  | none => 0
  | some β => p (y + β) - (c_m * |β| + C_0)

@[simp]
theorem manipResearcherPayoff_none (c_m C_0 : ℝ) (p : ℝ → ℝ) (y : ℝ) :
    manipResearcherPayoff c_m C_0 p y none = 0 := by rfl

@[simp]
theorem manipResearcherPayoff_some (c_m C_0 : ℝ) (p : ℝ → ℝ) (y β : ℝ) :
    manipResearcherPayoff c_m C_0 p y (some β) = p (y + β) - (c_m * |β| + C_0) := by rfl

/-- Indirect utility `max(0, sup_{β ∈ ℝ} (p(y + β) - c_m |β| - C_0))` of researcher type `y`
under publication rule `p`. -/
noncomputable def indirectUtility (c_m C_0 : ℝ) (p : ℝ → ℝ) (y : ℝ) : ℝ :=
  max 0 (⨆ β : ℝ, (p (y + β) - (c_m * |β| + C_0)))

theorem indirectUtility_def (c_m C_0 : ℝ) (p : ℝ → ℝ) (y : ℝ) :
    indirectUtility c_m C_0 p y = max 0 (⨆ β : ℝ, (p (y + β) - (c_m * |β| + C_0))) := by rfl

/-- Ex-post planner loss at `ω = (θ, ε)` under publication rule `p` and researcher choice
`d : Option ℝ` (`none` leaves the study unpublished with loss `θ^2`; `some β` reports
`X = θ + ε + β`). -/
noncomputable def manipPlannerLoss (η c_a : ℝ) (S : ℝ≥0) (p : ℝ → ℝ) (ω : ℝ × ℝ) :
    Option ℝ → ℝ
  | none => ω.1 ^ 2
  | some β => plannerLoss η c_a S (p (ω.1 + ω.2 + β)) (ω.1 + ω.2 + β) ω.1

@[simp]
theorem manipPlannerLoss_none (η c_a : ℝ) (S : ℝ≥0) (p : ℝ → ℝ) (ω : ℝ × ℝ) :
    manipPlannerLoss η c_a S p ω none = ω.1 ^ 2 := by rfl

@[simp]
theorem manipPlannerLoss_some (η c_a : ℝ) (S : ℝ≥0) (p : ℝ → ℝ) (ω : ℝ × ℝ) (β : ℝ) :
    manipPlannerLoss η c_a S p ω (some β) =
      plannerLoss η c_a S (p (ω.1 + ω.2 + β)) (ω.1 + ω.2 + β) ω.1 := by rfl

/-- Planner expected loss conditional on researcher type `y = θ + ε` from Lemma
`\label{lem:lossThmAsymmetric}`. -/
noncomputable def manipCondLoss (η c_a : ℝ) (S : ℝ≥0) (p : ℝ → ℝ) (y : ℝ) : Option ℝ → ℝ
  | none => posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S * (S : ℝ) ^ 2
  | some β =>
      (posteriorWeight η S ^ 2 * (β ^ 2 - y ^ 2) + c_a) * p (y + β) +
        posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S * (S : ℝ) ^ 2

@[simp]
theorem manipCondLoss_none (η c_a : ℝ) (S : ℝ≥0) (p : ℝ → ℝ) (y : ℝ) :
    manipCondLoss η c_a S p y none =
      posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S * (S : ℝ) ^ 2 := by rfl

@[simp]
theorem manipCondLoss_some (η c_a : ℝ) (S : ℝ≥0) (p : ℝ → ℝ) (y β : ℝ) :
    manipCondLoss η c_a S p y (some β) =
      (posteriorWeight η S ^ 2 * (β ^ 2 - y ^ 2) + c_a) * p (y + β) +
        posteriorWeight η S ^ 2 * y ^ 2 + posteriorWeight η S * (S : ℝ) ^ 2 := by rfl

/-- A measurable strategy `σ : ℝ → Option ℝ` is a planner-preferred researcher best response to
publication rule `p` if for almost every type `y` (under Lebesgue measure, equivalently under the
Gaussian type law), `σ y` maximizes realized researcher payoff and breaks researcher indifferences
in favor of minimizing the planner's conditional expected loss (`main_arxiv.tex:308, 982`). -/
def IsPlannerPreferredBestResponse (η c_a c_m C_0 : ℝ) (S : ℝ≥0)
    (p : ℝ → ℝ) (σ : ℝ → Option ℝ) : Prop :=
  Measurable σ ∧
    (∀ᵐ y ∂volume, ∀ d : Option ℝ,
      manipResearcherPayoff c_m C_0 p y d ≤ manipResearcherPayoff c_m C_0 p y (σ y)) ∧
    (∀ᵐ y ∂volume, ∀ d : Option ℝ,
      manipResearcherPayoff c_m C_0 p y (σ y) ≤ manipResearcherPayoff c_m C_0 p y d →
        manipCondLoss η c_a S p y (σ y) ≤ manipCondLoss η c_a S p y d)

theorem isPlannerPreferredBestResponse_def (η c_a c_m C_0 : ℝ) (S : ℝ≥0)
    (p : ℝ → ℝ) (σ : ℝ → Option ℝ) :
    IsPlannerPreferredBestResponse η c_a c_m C_0 S p σ =
      (Measurable σ ∧
        (∀ᵐ y ∂volume, ∀ d : Option ℝ,
          manipResearcherPayoff c_m C_0 p y d ≤ manipResearcherPayoff c_m C_0 p y (σ y)) ∧
        (∀ᵐ y ∂volume, ∀ d : Option ℝ,
          manipResearcherPayoff c_m C_0 p y (σ y) ≤ manipResearcherPayoff c_m C_0 p y d →
            manipCondLoss η c_a S p y (σ y) ≤ manipCondLoss η c_a S p y d)) := by rfl

/-- Ex-ante expected planner loss `𝔼_{θ, ε}[ℒ_p(X(Δ⋆_p), Δ⋆_p, θ)]` under publication rule `p`
and researcher strategy `σ`. -/
noncomputable def expectedManipLoss (η c_a : ℝ) (S : ℝ≥0)
    (p : ℝ → ℝ) (σ : ℝ → Option ℝ) : ℝ :=
  ∫ ω, manipPlannerLoss η c_a S p ω (σ (researcherType ω)) ∂noiseJointMeasure η S

theorem expectedManipLoss_def (η c_a : ℝ) (S : ℝ≥0) (p : ℝ → ℝ) (σ : ℝ → Option ℝ) :
    expectedManipLoss η c_a S p σ =
      ∫ ω, manipPlannerLoss η c_a S p ω (σ (researcherType ω)) ∂noiseJointMeasure η S := by rfl

/-- A pair `(p, σ)` is an optimal publication rule and equilibrium response in Setting
`\label{set:model_p_hacking}` if `p` is a Borel publication rule, `σ` is a planner-preferred best
response to `p`, and `(p, σ)` minimizes `expectedManipLoss` over all publication rules `q` and
planner-preferred best responses `τ`. -/
def IsOptimalManipEquilibrium (η c_a c_m C_0 : ℝ) (S : ℝ≥0)
    (p : ℝ → ℝ) (σ : ℝ → Option ℝ) : Prop :=
  IsPublicationRule p ∧
    IsPlannerPreferredBestResponse η c_a c_m C_0 S p σ ∧
    ∀ q τ, IsPublicationRule q → IsPlannerPreferredBestResponse η c_a c_m C_0 S q τ →
      expectedManipLoss η c_a S p σ ≤ expectedManipLoss η c_a S q τ

theorem isOptimalManipEquilibrium_def (η c_a c_m C_0 : ℝ) (S : ℝ≥0)
    (p : ℝ → ℝ) (σ : ℝ → Option ℝ) :
    IsOptimalManipEquilibrium η c_a c_m C_0 S p σ =
      (IsPublicationRule p ∧
        IsPlannerPreferredBestResponse η c_a c_m C_0 S p σ ∧
        ∀ q τ, IsPublicationRule q → IsPlannerPreferredBestResponse η c_a c_m C_0 S q τ →
          expectedManipLoss η c_a S p σ ≤ expectedManipLoss η c_a S q τ) := by rfl

/-- A publication rule `p` is optimal in Setting `\label{set:model_p_hacking}` if it admits a
planner-preferred researcher best response `σ` forming an optimal equilibrium. -/
def IsOptimalManipRule (η c_a c_m C_0 : ℝ) (S : ℝ≥0) (p : ℝ → ℝ) : Prop :=
  ∃ σ, IsOptimalManipEquilibrium η c_a c_m C_0 S p σ

theorem isOptimalManipRule_def (η c_a c_m C_0 : ℝ) (S : ℝ≥0) (p : ℝ → ℝ) :
    IsOptimalManipRule η c_a c_m C_0 S p =
      (∃ σ, IsOptimalManipEquilibrium η c_a c_m C_0 S p σ) := by rfl

/-- Realized manipulation bias `β` for a choice `d : Option ℝ` (`0` if no study is conducted). -/
def chosenBias : Option ℝ → ℝ
  | none => 0
  | some β => β

@[simp]
theorem chosenBias_none : chosenBias none = 0 := by rfl

@[simp]
theorem chosenBias_some (β : ℝ) : chosenBias (some β) = β := by rfl

/-- Equilibrium publication probability for type `y` and choice `d : Option ℝ` (`0` if `none`,
`p (y + β)` if `some β`). -/
def equilibriumPubProb (p : ℝ → ℝ) (y : ℝ) : Option ℝ → ℝ
  | none => 0
  | some β => p (y + β)

@[simp]
theorem equilibriumPubProb_none (p : ℝ → ℝ) (y : ℝ) : equilibriumPubProb p y none = 0 := by rfl

@[simp]
theorem equilibriumPubProb_some (p : ℝ → ℝ) (y β : ℝ) :
    equilibriumPubProb p y (some β) = p (y + β) := by rfl

/-- Minimum conditional excess loss `ℒ⋆(Y, v)` from Equation `\label{eq:lstar}`
(`main_arxiv.tex:2154`):
`inf_{(p, β) ∈ [0, 1] × ℝ : p - c_m |β| = v} ((ω^2 (β^2 - Y^2) + c_a) p)`. -/
noncomputable def condLossStar (η c_a c_m : ℝ) (S : ℝ≥0) (y v : ℝ) : ℝ :=
  sInf ((fun pb : ℝ × ℝ ↦ (posteriorWeight η S ^ 2 * (pb.2 ^ 2 - y ^ 2) + c_a) * pb.1) ''
    {pb : ℝ × ℝ | pb.1 ∈ Set.Icc 0 1 ∧ pb.1 - c_m * |pb.2| = v})

theorem condLossStar_def (η c_a c_m : ℝ) (S : ℝ≥0) (y v : ℝ) :
    condLossStar η c_a c_m S y v =
      sInf ((fun pb : ℝ × ℝ ↦ (posteriorWeight η S ^ 2 * (pb.2 ^ 2 - y ^ 2) + c_a) * pb.1) ''
        {pb : ℝ × ℝ | pb.1 ∈ Set.Icc 0 1 ∧ pb.1 - c_m * |pb.2| = v}) := by rfl

/-- Closed-form publication probability optimizer `p̃(Y, v)` in Lemma
`\label{lem:asymmetrichelp}`. -/
noncomputable def optManipPubProb (η c_a c_m : ℝ) (S : ℝ≥0) (y v : ℝ) : ℝ :=
  if |y| ≤ gammaStar η c_a S then v
  else min 1 ((2 * v + √(v ^ 2 + 3 * c_m ^ 2 * (y ^ 2 - gammaStar η c_a S ^ 2))) / 3)

theorem optManipPubProb_def (η c_a c_m : ℝ) (S : ℝ≥0) (y v : ℝ) :
    optManipPubProb η c_a c_m S y v =
      if |y| ≤ gammaStar η c_a S then v
      else min 1 ((2 * v + √(v ^ 2 + 3 * c_m ^ 2 * (y ^ 2 - gammaStar η c_a S ^ 2))) / 3) := by
  rfl

/-- Closed-form nonnegative manipulation magnitude `β_Δ(Y, v) = (p̃(Y, v) - v) / c_m` in Lemma
`\label{lem:asymmetrichelp}`. -/
noncomputable def optManipBias (η c_a c_m : ℝ) (S : ℝ≥0) (y v : ℝ) : ℝ :=
  (optManipPubProb η c_a c_m S y v - v) / c_m

theorem optManipBias_def (η c_a c_m : ℝ) (S : ℝ≥0) (y v : ℝ) :
    optManipBias η c_a c_m S y v = (optManipPubProb η c_a c_m S y v - v) / c_m := by rfl

/-! ### Section 5: Pre-specification versus manipulation and incentive costs -/

/-- Zero-cost counterfactual unbiased design `E'` sharing the standard error of `E` (`C_{E'} = 0`,
`β_{E'} = 0`, `S_{E'} = S_E`). -/
def zeroCostCounterpart (E : ResearchDesign) : ResearchDesign :=
  { stdErr := E.stdErr, bias := 0, cost := 0 }

theorem zeroCostCounterpart_def (E : ResearchDesign) :
    zeroCostCounterpart E = { stdErr := E.stdErr, bias := 0, cost := 0 } := by rfl

@[simp]
theorem zeroCostCounterpart_stdErr (E : ResearchDesign) :
    (zeroCostCounterpart E).stdErr = E.stdErr := by rfl

@[simp]
theorem zeroCostCounterpart_bias (E : ResearchDesign) :
    (zeroCostCounterpart E).bias = 0 := by rfl

@[simp]
theorem zeroCostCounterpart_cost (E : ResearchDesign) :
    (zeroCostCounterpart E).cost = 0 := by rfl

theorem isUnbiased_zeroCostCounterpart (E : ResearchDesign) :
    IsUnbiased (zeroCostCounterpart E) := by
  simp [IsUnbiased, zeroCostCounterpart]

/-- Incentive cost `IC(E) = ℒ⋆_E - ℒ⋆_{E'}` of an unbiased design `E` relative to its zero-cost
counterpart `E'` (`main_arxiv.tex:1155–1156`). -/
noncomputable def incentiveCost (η c_a : ℝ) (E : ResearchDesign) : ℝ :=
  optimalDesignLoss η c_a E - optimalDesignLoss η c_a (zeroCostCounterpart E)

theorem incentiveCost_def (η c_a : ℝ) (E : ResearchDesign) :
    incentiveCost η c_a E =
      optimalDesignLoss η c_a E - optimalDesignLoss η c_a (zeroCostCounterpart E) := by rfl

/-- Optimal planner expected loss `ℒ⋆_M` under manipulable observational studies in Setting
`\label{set:pre_analysis}` (Scenario B, where fixed research cost is `C_0 = 0`). -/
noncomputable def optimalManipLoss (η c_a c_m : ℝ) (S : ℝ≥0) : ℝ :=
  sInf {L : ℝ | ∃ p σ, IsPublicationRule p ∧
    IsPlannerPreferredBestResponse η c_a c_m 0 S p σ ∧
    L = expectedManipLoss η c_a S p σ}

theorem optimalManipLoss_def (η c_a c_m : ℝ) (S : ℝ≥0) :
    optimalManipLoss η c_a c_m S =
      sInf {L : ℝ | ∃ p σ, IsPublicationRule p ∧
        IsPlannerPreferredBestResponse η c_a c_m 0 S p σ ∧
        L = expectedManipLoss η c_a S p σ} := by rfl

end Papers.arxiv_2504_21156
