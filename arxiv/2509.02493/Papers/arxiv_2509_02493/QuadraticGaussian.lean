module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Raj Kiriti Velicheti, Subhonmesh Bose,
   Tamer Başar, "Harnessing Information in Incentive Design", arXiv:2509.02493 (v1),
   https://arxiv.org/abs/2509.02493. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.InformationTheory.Entropy.Differential
public import Mathlib.Probability.Distributions.Gaussian.Real
public import Mathlib.Probability.Kernel.Composition.MeasureCompProd

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Probability.Kernel.Composition.IntegralCompProd

/-!
# Quadratic Gaussian Incentive Design Games

Formalization of the scalar quadratic Gaussian incentive design games studied in
Velicheti, Bose, and Başar, *Harnessing Information in Incentive Design* (`arXiv:2509.02493v1`):
the full-information team problem and Stackelberg equilibrium (`G₁`), the affine mean feedback
game and price of ignorance (`G₂`), the additive Gaussian signaling game with Bayesian posterior
disintegration and persuasion threshold (`G₃`), and costly Gaussian monitoring via differential
entropy reduction (`G₄`).

## Main declarations

* `qgCostP`, `qgCostA`, `qgPrior`: quadratic stage costs and Gaussian prior measure `N(z₀, σ₀^2)`.
* `qgTeamU`, `qgTeamV`, `qgOptSlope`, `qgPolicyG1`, `qgOptCostPG1`, `qgOptCostAG1`: full-info
  team solution, unique optimal affine slope, and Stackelberg optimality.
* `qgMeanPolicyG2`, `qgBestRespG2`, `qgOptCostPG2`, `qgOptCostAG2`: affine mean feedback
  equilibrium and nonnegative price of ignorance vanishing iff `σ₀ = 0` or `β = √3 - 1`.
* `qgChannelJoint`, `qgPosteriorMean`, `qgPosteriorVar`, `qgPosteriorKernel`,
  `qgPersuasionSlope`, `qgCostAG3`, `qgCostPG3`: additive Gaussian channel, `compProd` Bayesian
  posterior disintegration, moment identities, persuasion slope limits, and revelation regimes.
* `qgCostPG4`, `gaussianDiffEntropy_reduction`, `gaussianDiffEntropy_ref_mean_invariant`,
  `qgCostPG4_half_base2_kappa_two_gt`: Gaussian differential entropy reduction via
  `InformationTheory.diffEntropy`, costly monitoring objective, and `β = 1` vs `β = 1 / 2` bounds.

## Source correspondence

* `\label{sec:QG}` (`arxivCDC.tex`, lines 801–933): module scope.
* `\label{Eq: Quad_costs}` (806–813): `qgCostP`, `qgCostA`, `qgPrior`, prior moments.
* `\label{Eq: g1_gamma_lq}` (815–831): `qgTeamU`, `qgTeamV`, `qgOptSlope`, `qgPolicyG1`,
  `qgSlope_unique_iff`, `qgOptCostPG1`, `qgOptCostAG1`, `qgOptCostPG1_le_integral`.
* `\label{eq: affine_feedback}`, `\label{eq:G2.A.cost.QG}` (835–862):
  `qgMeanPolicyG2`, `qgBestRespG2`, `qgOptCostPG2`, `qgOptCostAG2`, price of ignorance
  (`qgOptCostPG2_sub_qgOptCostPG1_factored`, `qgOptCostPG2_eq_qgOptCostPG1_iff`).
* `\label{eq:QG.posterior}`, `\label{eq:JA3.QG}` (865–904): `qgChannelJoint`, `qgPosteriorMean`,
  `qgPosteriorVar`, `qgPosteriorKernel`, `map_qgChannelJoint_eq_compProd`,
  `integral_qgChannelJoint_eq_iterated`, `qgPersuasionSlope`, `qgCostAG3`, `qgCostPG3`,
  monotonicity and `σ_w → 0, ∞` limits.
* Costly monitoring (906–932): `gaussianDiffEntropy_reduction`,
  `gaussianDiffEntropy_ref_mean_invariant`, `qgCostPG4`, `qgCostPG4_beta_one_gap`,
  `exists_qgCostPG4_lt_qgOptCostPG2_half`, `qgOptCostPG2_lt_qgOptCostPG4_half`,
  `qgCostPG4_half_base2_kappa_two_gt`.

## Formalization Notes

* Line 906 of `arxivCDC.tex` (`arXiv:2509.02493v1`) writes the
  posterior mean of `N(0, 1)` under `s = θ + w` (`w ~ N(0, σ_w^2)`) as `σ_w^2 s / (1 + σ_w^2)`,
  whereas by Bayes' rule with `σ₀ = 1` it is `s / (1 + σ_w^2)` (`qgPosteriorMean_ref`). These
  differ whenever `s ≠ 0`, `0 < σ_w`, and `σ_w ≠ 1` (`qgPosteriorMean_ref_ne_source_formula`),
  while `InformationTheory.diffEntropy` depends only on the posterior variance
  (`gaussianDiffEntropy_ref_mean_invariant`), leaving `qgCostPG4` unchanged.
* Lines 909 and 913 specify `(κ / 2) log (1 + σ_w⁻²)`, whereas Figure 4 (`g4_principal4_lq.png`,
  lines 924–932) plots `κ log₂ (1 + σ_w⁻²)`, placing the `β = 0.5, κ = 2` dashed curve above
  `qgOptCostPG2` (`qgCostPG4_half_base2_kappa_two_gt`).
-/

public section

open Filter MeasureTheory ProbabilityTheory Real
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2509_02493

/-! ### Stage Costs and Gaussian Prior Moments -/

/-- Principal's quadratic stage cost `(θ - u - v)^2 + 2 u^2 + β v^2`. -/
def qgCostP (β u v θ : ℝ) : ℝ := (θ - u - v) ^ 2 + 2 * u ^ 2 + β * v ^ 2

/-- Definitional equality for `qgCostP`. -/
theorem qgCostP_def : qgCostP = fun β u v θ ↦ (θ - u - v) ^ 2 + 2 * u ^ 2 + β * v ^ 2 := by
  unfold qgCostP; rfl

/-- Evaluation lemma for `qgCostP`. -/
@[simp] theorem qgCostP_apply (β u v θ : ℝ) :
    qgCostP β u v θ = (θ - u - v) ^ 2 + 2 * u ^ 2 + β * v ^ 2 := by unfold qgCostP; rfl

/-- Agent's quadratic stage cost `(θ - u - v)^2 + v^2`. -/
def qgCostA (u v θ : ℝ) : ℝ := (θ - u - v) ^ 2 + v ^ 2

/-- Definitional equality for `qgCostA`. -/
theorem qgCostA_def : qgCostA = fun u v θ ↦ (θ - u - v) ^ 2 + v ^ 2 := by unfold qgCostA; rfl

/-- Evaluation lemma for `qgCostA`. -/
@[simp] theorem qgCostA_apply (u v θ : ℝ) :
    qgCostA u v θ = (θ - u - v) ^ 2 + v ^ 2 := by unfold qgCostA; rfl

/-- Gaussian prior measure `N(z₀, σ₀^2)` on the state space `ℝ`. -/
noncomputable def qgPrior (z₀ σ₀ : ℝ) : Measure ℝ :=
  ProbabilityTheory.gaussianReal z₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))

/-- Definitional equality for `qgPrior`. -/
theorem qgPrior_def : qgPrior = fun z₀ σ₀ ↦
    ProbabilityTheory.gaussianReal z₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)) := by
  unfold qgPrior; rfl

/-- Evaluation lemma for `qgPrior`. -/
@[simp] theorem qgPrior_apply (z₀ σ₀ : ℝ) :
    qgPrior z₀ σ₀ = ProbabilityTheory.gaussianReal z₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)) := by
  unfold qgPrior; rfl

/-- `qgPrior z₀ σ₀` is a probability measure. -/
theorem isProbabilityMeasure_qgPrior (z₀ σ₀ : ℝ) :
    IsProbabilityMeasure (qgPrior z₀ σ₀) := by rw [qgPrior_apply]; infer_instance

local instance instIsProbabilityMeasureQgPrior (z₀ σ₀ : ℝ) :
    IsProbabilityMeasure (qgPrior z₀ σ₀) := isProbabilityMeasure_qgPrior z₀ σ₀

private lemma integrable_add' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x + g x) μ := hf.add hg

private lemma integrable_sub' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) : Integrable (fun x ↦ f x - g x) μ := hf.sub hg

private lemma integral_add' {α : Type*} [MeasurableSpace α] {μ : Measure α} {f g : α → ℝ}
    (hf : Integrable f μ) (hg : Integrable g μ) :
    ∫ x, f x + g x ∂μ = ∫ x, f x ∂μ + ∫ x, g x ∂μ := integral_add hf hg

private lemma integrable_id_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x) (ProbabilityTheory.gaussianReal μ v) :=
  (ProbabilityTheory.memLp_id_gaussianReal' 2 (by norm_num)).integrable one_le_two

private lemma integrable_sq_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    Integrable (fun x : ℝ ↦ x ^ 2) (ProbabilityTheory.gaussianReal μ v) :=
  (ProbabilityTheory.memLp_id_gaussianReal' 2 (by norm_num)).integrable_sq

private lemma integral_sq_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    ∫ x, x ^ 2 ∂ProbabilityTheory.gaussianReal μ v = μ ^ 2 + (v : ℝ) := by
  have hv := ProbabilityTheory.variance_fun_id_gaussianReal (μ := μ) (v := v)
  have hsub := ProbabilityTheory.variance_eq_sub
    (ProbabilityTheory.memLp_id_gaussianReal (μ := μ) (v := v) 2)
  change Var[id; ProbabilityTheory.gaussianReal μ v] =
    (∫ x, x ^ 2 ∂ProbabilityTheory.gaussianReal μ v) -
      (∫ x, x ∂ProbabilityTheory.gaussianReal μ v) ^ 2 at hsub
  rw [ProbabilityTheory.integral_id_gaussianReal] at hsub
  have hvar : Var[id; ProbabilityTheory.gaussianReal μ v] = (v : ℝ) := by
    change Var[fun x ↦ x; ProbabilityTheory.gaussianReal μ v] = (v : ℝ); exact hv
  linarith

private lemma integral_sub_sq_gaussianReal (μ : ℝ) (v : ℝ≥0) :
    ∫ x, (x - μ) ^ 2 ∂ProbabilityTheory.gaussianReal μ v = (v : ℝ) := by
  have hv := ProbabilityTheory.variance_fun_id_gaussianReal (μ := μ) (v := v)
  rw [ProbabilityTheory.variance_eq_integral measurable_id'.aemeasurable,
    ProbabilityTheory.integral_id_gaussianReal] at hv
  exact hv

/-- The mean of the Gaussian prior `qgPrior z₀ σ₀` equals `z₀`. -/
theorem integral_id_qgPrior (z₀ σ₀ : ℝ) : ∫ θ, θ ∂qgPrior z₀ σ₀ = z₀ := by
  rw [qgPrior_apply, ProbabilityTheory.integral_id_gaussianReal]

/-- The second moment of the Gaussian prior `qgPrior z₀ σ₀` equals `z₀^2 + σ₀^2`. -/
theorem integral_sq_qgPrior (z₀ σ₀ : ℝ) : ∫ θ, θ ^ 2 ∂qgPrior z₀ σ₀ = z₀ ^ 2 + σ₀ ^ 2 := by
  rw [qgPrior_apply, integral_sq_gaussianReal]; rfl

/-! ### Game 1: Full-Information Team Solution and Affine Incentive Policy -/

/-- Principal's team-optimal action `β θ / (3 β + 2)`. -/
noncomputable def qgTeamU (β θ : ℝ) : ℝ := β * θ / (3 * β + 2)

/-- Definitional equality for `qgTeamU`. -/
theorem qgTeamU_def : qgTeamU = fun β θ ↦ β * θ / (3 * β + 2) := by unfold qgTeamU; rfl

/-- Evaluation lemma for `qgTeamU`. -/
@[simp] theorem qgTeamU_apply (β θ : ℝ) :
    qgTeamU β θ = β * θ / (3 * β + 2) := by unfold qgTeamU; rfl

/-- Agent's team-optimal action `2 θ / (3 β + 2)`. -/
noncomputable def qgTeamV (β θ : ℝ) : ℝ := 2 * θ / (3 * β + 2)

/-- Definitional equality for `qgTeamV`. -/
theorem qgTeamV_def : qgTeamV = fun β θ ↦ 2 * θ / (3 * β + 2) := by unfold qgTeamV; rfl

/-- Evaluation lemma for `qgTeamV`. -/
@[simp] theorem qgTeamV_apply (β θ : ℝ) :
    qgTeamV β θ = 2 * θ / (3 * β + 2) := by unfold qgTeamV; rfl

/-- Exact sum-of-squares excess of `qgCostP` above the team solution `(qgTeamU, qgTeamV)`. -/
theorem qgCostP_sub_qgTeam_eq {β : ℝ} (hβ : 0 ≤ β) (u v θ : ℝ) :
    qgCostP β u v θ - qgCostP β (qgTeamU β θ) (qgTeamV β θ) θ =
      (u - qgTeamU β θ + (v - qgTeamV β θ)) ^ 2 +
        2 * (u - qgTeamU β θ) ^ 2 + β * (v - qgTeamV β θ) ^ 2 := by
  have hden : 3 * β + 2 ≠ 0 := by linarith
  simp only [qgCostP_apply, qgTeamU_apply, qgTeamV_apply]; field_simp; ring

/-- For `0 ≤ β`, `(qgTeamU β θ, qgTeamV β θ)` globally minimizes `qgCostP β · · θ`. -/
theorem qgCostP_qgTeam_le {β : ℝ} (hβ : 0 ≤ β) (u v θ : ℝ) :
    qgCostP β (qgTeamU β θ) (qgTeamV β θ) θ ≤ qgCostP β u v θ := by
  linarith [qgCostP_sub_qgTeam_eq hβ u v θ, show 0 ≤ (u - qgTeamU β θ + (v - qgTeamV β θ)) ^ 2 +
    2 * (u - qgTeamU β θ) ^ 2 + β * (v - qgTeamV β θ) ^ 2 by positivity]

/-- For `0 ≤ β`, `(qgTeamU β θ, qgTeamV β θ)` is the unique minimizer of `qgCostP β · · θ`. -/
theorem qgCostP_qgTeam_eq_iff {β : ℝ} (hβ : 0 ≤ β) (u v θ : ℝ) :
    qgCostP β u v θ = qgCostP β (qgTeamU β θ) (qgTeamV β θ) θ ↔
      u = qgTeamU β θ ∧ v = qgTeamV β θ := by
  constructor
  · intro heq
    have h0 : (u - qgTeamU β θ + (v - qgTeamV β θ)) ^ 2 +
        2 * (u - qgTeamU β θ) ^ 2 + β * (v - qgTeamV β θ) ^ 2 = 0 := by
      linarith [qgCostP_sub_qgTeam_eq hβ u v θ]
    have hu : u = qgTeamU β θ := sub_eq_zero.mp <| sq_eq_zero_iff.mp <| by
      linarith [sq_nonneg (u - qgTeamU β θ + (v - qgTeamV β θ)),
        show 0 ≤ 2 * (u - qgTeamU β θ) ^ 2 by positivity,
        show 0 ≤ β * (v - qgTeamV β θ) ^ 2 by positivity]
    have huv : u - qgTeamU β θ + (v - qgTeamV β θ) = 0 := sq_eq_zero_iff.mp <| by
      linarith [sq_nonneg (u - qgTeamU β θ + (v - qgTeamV β θ)),
        show 0 ≤ 2 * (u - qgTeamU β θ) ^ 2 by positivity,
        show 0 ≤ β * (v - qgTeamV β θ) ^ 2 by positivity]
    exact ⟨hu, by linarith⟩
  · rintro ⟨rfl, rfl⟩; rfl

/-- Optimal affine incentive slope `(1 - β) / β` inducing the team response. -/
noncomputable def qgOptSlope (β : ℝ) : ℝ := (1 - β) / β

/-- Definitional equality for `qgOptSlope`. -/
theorem qgOptSlope_def : qgOptSlope = fun β ↦ (1 - β) / β := by unfold qgOptSlope; rfl

/-- Evaluation lemma for `qgOptSlope`. -/
@[simp] theorem qgOptSlope_apply (β : ℝ) : qgOptSlope β = (1 - β) / β := by unfold qgOptSlope; rfl

/-- Principal's affine incentive policy `u^t + Q* (v - v^t)` under full state observation. -/
noncomputable def qgPolicyG1 (β θ v : ℝ) : ℝ :=
  qgTeamU β θ + qgOptSlope β * (v - qgTeamV β θ)

/-- Definitional equality for `qgPolicyG1`. -/
theorem qgPolicyG1_def :
    qgPolicyG1 = fun β θ v ↦ qgTeamU β θ + qgOptSlope β * (v - qgTeamV β θ) := by
  unfold qgPolicyG1; rfl

/-- Evaluation lemma for `qgPolicyG1`. -/
@[simp] theorem qgPolicyG1_apply (β θ v : ℝ) :
    qgPolicyG1 β θ v = qgTeamU β θ + qgOptSlope β * (v - qgTeamV β θ) := by unfold qgPolicyG1; rfl

/-- At the team response `qgTeamV β θ`, `qgPolicyG1` outputs `qgTeamU β θ`. -/
theorem qgPolicyG1_at_teamV (β θ : ℝ) : qgPolicyG1 β θ (qgTeamV β θ) = qgTeamU β θ := by simp

/-- Exact quadratic excess of the Agent's cost under `qgPolicyG1` relative to `qgTeamV β θ`. -/
theorem qgCostA_qgPolicyG1_sub_eq {β : ℝ} (hβ : 0 < β) (θ v : ℝ) :
    qgCostA (qgPolicyG1 β θ v) v θ -
        qgCostA (qgPolicyG1 β θ (qgTeamV β θ)) (qgTeamV β θ) θ =
      (1 / β ^ 2 + 1) * (v - qgTeamV β θ) ^ 2 := by
  have hβ0 : β ≠ 0 := hβ.ne'; have hden : 3 * β + 2 ≠ 0 := by linarith
  simp only [qgCostA_apply, qgPolicyG1_apply, qgTeamU_apply, qgTeamV_apply, qgOptSlope_apply]
  field_simp; ring

/-- For `0 < β`, `qgTeamV β θ` is an optimal Agent response to `qgPolicyG1 β θ`. -/
theorem qgCostA_qgPolicyG1_le {β : ℝ} (hβ : 0 < β) (θ v : ℝ) :
    qgCostA (qgPolicyG1 β θ (qgTeamV β θ)) (qgTeamV β θ) θ ≤ qgCostA (qgPolicyG1 β θ v) v θ := by
  linarith [qgCostA_qgPolicyG1_sub_eq hβ θ v,
    show 0 ≤ (1 / β ^ 2 + 1) * (v - qgTeamV β θ) ^ 2 by positivity]

/-- For `0 < β`, `qgTeamV β θ` is the unique optimal Agent response to `qgPolicyG1 β θ`. -/
theorem qgCostA_qgPolicyG1_eq_iff {β : ℝ} (hβ : 0 < β) (θ v : ℝ) :
    qgCostA (qgPolicyG1 β θ v) v θ =
        qgCostA (qgPolicyG1 β θ (qgTeamV β θ)) (qgTeamV β θ) θ ↔
      v = qgTeamV β θ := by
  rw [← sub_eq_zero, qgCostA_qgPolicyG1_sub_eq hβ θ v, mul_eq_zero]
  rw [or_iff_right (by positivity), sq_eq_zero_iff, sub_eq_zero]

/-- For `0 < β` and `θ ≠ 0`, `qgOptSlope β` is the unique affine slope `Q` making `qgTeamV β θ`
an optimal Agent response to `v ↦ qgTeamU β θ + Q * (v - qgTeamV β θ)`. -/
theorem qgSlope_unique_iff {β θ : ℝ} (hβ : 0 < β) (hθ : θ ≠ 0) (Q : ℝ) :
    (∀ v : ℝ, qgCostA (qgTeamU β θ) (qgTeamV β θ) θ ≤
      qgCostA (qgTeamU β θ + Q * (v - qgTeamV β θ)) v θ) ↔ Q = qgOptSlope β := by
  have hβ0 : β ≠ 0 := hβ.ne'; have hden : 3 * β + 2 ≠ 0 := by linarith
  have hexp (v : ℝ) : qgCostA (qgTeamU β θ + Q * (v - qgTeamV β θ)) v θ -
      qgCostA (qgTeamU β θ) (qgTeamV β θ) θ =
      2 * qgTeamV β θ * (1 - β * (Q + 1)) * (v - qgTeamV β θ) +
        ((Q + 1) ^ 2 + 1) * (v - qgTeamV β θ) ^ 2 := by
    simp only [qgCostA_apply, qgTeamU_apply, qgTeamV_apply]; field_simp; ring
  constructor
  · intro hopt; by_contra hne
    set A : ℝ := 2 * qgTeamV β θ * (1 - β * (Q + 1)); set B : ℝ := (Q + 1) ^ 2 + 1
    have hB : 0 < B := by positivity
    have hv_ne : qgTeamV β θ ≠ 0 := by
      simp only [qgTeamV_apply, ne_eq, div_eq_zero_iff, mul_eq_zero, OfNat.ofNat_ne_zero,
        false_or]
      exact not_or.mpr ⟨hθ, hden⟩
    have hlin : 1 - β * (Q + 1) ≠ 0 := fun h0 ↦ hne (by rw [qgOptSlope_apply]; field_simp; linarith)
    have hA : A ≠ 0 := mul_ne_zero (mul_ne_zero two_ne_zero hv_ne) hlin
    have hval := hopt (qgTeamV β θ - A / (2 * B))
    have hdiff := hexp (qgTeamV β θ - A / (2 * B))
    rw [show qgTeamV β θ - A / (2 * B) - qgTeamV β θ = -A / (2 * B) by ring] at hval hdiff
    have hneg : A * (-A / (2 * B)) + B * (-A / (2 * B)) ^ 2 = -A ^ 2 / (4 * B) := by
      field_simp; ring
    have hlt : -A ^ 2 / (4 * B) < 0 :=
      div_neg_of_neg_of_pos (neg_lt_zero.mpr (sq_pos_iff.mpr hA)) (by positivity)
    linarith
  · rintro rfl v; simpa [qgPolicyG1_apply, qgPolicyG1_at_teamV] using qgCostA_qgPolicyG1_le hβ θ v

/-- Closed-form Principal equilibrium expected cost in the full-information game. -/
noncomputable def qgOptCostPG1 (β z₀ σ₀ : ℝ) : ℝ := 2 * β * (z₀ ^ 2 + σ₀ ^ 2) / (3 * β + 2)

/-- Definitional equality for `qgOptCostPG1`. -/
theorem qgOptCostPG1_def :
    qgOptCostPG1 = fun β z₀ σ₀ ↦ 2 * β * (z₀ ^ 2 + σ₀ ^ 2) / (3 * β + 2) := by
  unfold qgOptCostPG1; rfl

/-- Evaluation lemma for `qgOptCostPG1`. -/
@[simp] theorem qgOptCostPG1_apply (β z₀ σ₀ : ℝ) :
    qgOptCostPG1 β z₀ σ₀ = 2 * β * (z₀ ^ 2 + σ₀ ^ 2) / (3 * β + 2) := by
  unfold qgOptCostPG1; rfl

/-- Closed-form Agent equilibrium expected cost in the full-information game. -/
noncomputable def qgOptCostAG1 (β z₀ σ₀ : ℝ) : ℝ :=
  4 * (β ^ 2 + 1) * (z₀ ^ 2 + σ₀ ^ 2) / (3 * β + 2) ^ 2

/-- Definitional equality for `qgOptCostAG1`. -/
theorem qgOptCostAG1_def :
    qgOptCostAG1 = fun β z₀ σ₀ ↦ 4 * (β ^ 2 + 1) * (z₀ ^ 2 + σ₀ ^ 2) / (3 * β + 2) ^ 2 := by
  unfold qgOptCostAG1; rfl

/-- Evaluation lemma for `qgOptCostAG1`. -/
@[simp] theorem qgOptCostAG1_apply (β z₀ σ₀ : ℝ) :
    qgOptCostAG1 β z₀ σ₀ = 4 * (β ^ 2 + 1) * (z₀ ^ 2 + σ₀ ^ 2) / (3 * β + 2) ^ 2 := by
  unfold qgOptCostAG1; rfl

private lemma qgCostP_team_eq {β : ℝ} (hβ : 0 ≤ β) (θ : ℝ) :
    qgCostP β (qgTeamU β θ) (qgTeamV β θ) θ = 2 * β / (3 * β + 2) * θ ^ 2 := by
  have hden : 3 * β + 2 ≠ 0 := by linarith
  simp only [qgCostP_apply, qgTeamU_apply, qgTeamV_apply]; field_simp; ring

private lemma qgCostA_team_eq {β : ℝ} (hβ : 0 ≤ β) (θ : ℝ) :
    qgCostA (qgTeamU β θ) (qgTeamV β θ) θ = 4 * (β ^ 2 + 1) / (3 * β + 2) ^ 2 * θ ^ 2 := by
  have hden : 3 * β + 2 ≠ 0 := by linarith
  simp only [qgCostA_apply, qgTeamU_apply, qgTeamV_apply]; field_simp; ring

/-- Expected Principal equilibrium cost under `qgPrior z₀ σ₀` in the full-information game. -/
theorem integral_qgCostP_G1 {β : ℝ} (hβ : 0 < β) (z₀ σ₀ : ℝ) :
    ∫ θ, qgCostP β (qgPolicyG1 β θ (qgTeamV β θ)) (qgTeamV β θ) θ ∂qgPrior z₀ σ₀ =
      qgOptCostPG1 β z₀ σ₀ := by
  simp_rw [qgPolicyG1_at_teamV, qgCostP_team_eq hβ.le, integral_const_mul, integral_sq_qgPrior,
    qgOptCostPG1_apply]; ring

/-- Expected Agent equilibrium cost under `qgPrior z₀ σ₀` in the full-information game. -/
theorem integral_qgCostA_G1 {β : ℝ} (hβ : 0 < β) (z₀ σ₀ : ℝ) :
    ∫ θ, qgCostA (qgPolicyG1 β θ (qgTeamV β θ)) (qgTeamV β θ) θ ∂qgPrior z₀ σ₀ =
      qgOptCostAG1 β z₀ σ₀ := by
  simp_rw [qgPolicyG1_at_teamV, qgCostA_team_eq hβ.le, integral_const_mul, integral_sq_qgPrior,
    qgOptCostAG1_apply]; ring

/-- Global Stackelberg optimality of `qgOptCostPG1` over arbitrary deterministic policies `γ` and
agent responses `v`. -/
theorem qgOptCostPG1_le_integral {β : ℝ} (hβ : 0 < β) (z₀ σ₀ : ℝ) (γ : ℝ → ℝ → ℝ) (v : ℝ → ℝ)
    (hint : Integrable (fun θ ↦ qgCostP β (γ (v θ) θ) (v θ) θ) (qgPrior z₀ σ₀)) :
    qgOptCostPG1 β z₀ σ₀ ≤ ∫ θ, qgCostP β (γ (v θ) θ) (v θ) θ ∂qgPrior z₀ σ₀ := by
  rw [← integral_qgCostP_G1 hβ z₀ σ₀]
  have hint_team : Integrable (fun θ ↦ qgCostP β (qgPolicyG1 β θ (qgTeamV β θ)) (qgTeamV β θ) θ)
      (qgPrior z₀ σ₀) := by
    simp_rw [qgPolicyG1_at_teamV, qgCostP_team_eq hβ.le]
    exact (integrable_sq_gaussianReal z₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))).const_mul _
  refine integral_mono hint_team hint fun θ ↦ ?_
  rw [qgPolicyG1_at_teamV]; exact qgCostP_qgTeam_le hβ.le (γ (v θ) θ) (v θ) θ

/-! ### Game 2: Affine Mean Feedback Equilibrium and Price of Ignorance -/

/-- Principal's affine mean feedback policy replacing the unobserved state with mean `z₀`. -/
noncomputable def qgMeanPolicyG2 (β z₀ v : ℝ) : ℝ :=
  (β ^ 2 * z₀ - (β - 1) * (v * (3 * β + 2) - 2 * z₀)) / (β * (3 * β + 2))

/-- Definitional equality for `qgMeanPolicyG2`. -/
theorem qgMeanPolicyG2_def : qgMeanPolicyG2 = fun β z₀ v ↦
    (β ^ 2 * z₀ - (β - 1) * (v * (3 * β + 2) - 2 * z₀)) / (β * (3 * β + 2)) := by
  unfold qgMeanPolicyG2; rfl

/-- Evaluation lemma for `qgMeanPolicyG2`. -/
@[simp] theorem qgMeanPolicyG2_apply (β z₀ v : ℝ) : qgMeanPolicyG2 β z₀ v =
    (β ^ 2 * z₀ - (β - 1) * (v * (3 * β + 2) - 2 * z₀)) / (β * (3 * β + 2)) := by
  unfold qgMeanPolicyG2; rfl

/-- `qgMeanPolicyG2` equals `qgPolicyG1` evaluated at the prior mean `z₀`. -/
theorem qgMeanPolicyG2_eq_qgPolicyG1 {β : ℝ} (hβ : 0 < β) (z₀ v : ℝ) :
    qgMeanPolicyG2 β z₀ v = qgPolicyG1 β z₀ v := by
  have hβ0 : β ≠ 0 := hβ.ne'; have hden : 3 * β + 2 ≠ 0 := by linarith
  simp only [qgMeanPolicyG2_apply, qgPolicyG1_apply, qgTeamU_apply, qgOptSlope_apply, qgTeamV_apply]
  field_simp; ring

/-- Agent's optimal response `v*(θ)` to the affine mean feedback policy `qgMeanPolicyG2 β z₀`. -/
noncomputable def qgBestRespG2 (β z₀ θ : ℝ) : ℝ :=
  (β * (3 * β + 2) * θ - (β ^ 2 + 2 * β - 2) * z₀) / ((β ^ 2 + 1) * (3 * β + 2))

/-- Definitional equality for `qgBestRespG2`. -/
theorem qgBestRespG2_def : qgBestRespG2 = fun β z₀ θ ↦
    (β * (3 * β + 2) * θ - (β ^ 2 + 2 * β - 2) * z₀) / ((β ^ 2 + 1) * (3 * β + 2)) := by
  unfold qgBestRespG2; rfl

/-- Evaluation lemma for `qgBestRespG2`. -/
@[simp] theorem qgBestRespG2_apply (β z₀ θ : ℝ) : qgBestRespG2 β z₀ θ =
    (β * (3 * β + 2) * θ - (β ^ 2 + 2 * β - 2) * z₀) / ((β ^ 2 + 1) * (3 * β + 2)) := by
  unfold qgBestRespG2; rfl

/-- Exact quadratic excess of the Agent's cost under `qgMeanPolicyG2` over `qgBestRespG2`. -/
theorem qgCostA_qgMeanPolicyG2_sub_eq {β : ℝ} (hβ : 0 < β) (z₀ θ v : ℝ) :
    qgCostA (qgMeanPolicyG2 β z₀ v) v θ -
        qgCostA (qgMeanPolicyG2 β z₀ (qgBestRespG2 β z₀ θ)) (qgBestRespG2 β z₀ θ) θ =
      ((β ^ 2 + 1) / β ^ 2) * (v - qgBestRespG2 β z₀ θ) ^ 2 := by
  have hβ0 : β ≠ 0 := hβ.ne'; have hden : 3 * β + 2 ≠ 0 := by linarith
  have hden2 : β ^ 2 + 1 ≠ 0 := by positivity
  simp only [qgCostA_apply, qgMeanPolicyG2_apply, qgBestRespG2_apply]; field_simp; ring

/-- For `0 < β`, `qgBestRespG2 β z₀ θ` minimizes the Agent's cost against `qgMeanPolicyG2`. -/
theorem qgCostA_qgBestRespG2_le {β : ℝ} (hβ : 0 < β) (z₀ θ v : ℝ) :
    qgCostA (qgMeanPolicyG2 β z₀ (qgBestRespG2 β z₀ θ)) (qgBestRespG2 β z₀ θ) θ ≤
      qgCostA (qgMeanPolicyG2 β z₀ v) v θ := by
  linarith [qgCostA_qgMeanPolicyG2_sub_eq hβ z₀ θ v,
    show 0 ≤ ((β ^ 2 + 1) / β ^ 2) * (v - qgBestRespG2 β z₀ θ) ^ 2 by positivity]

/-- For `0 < β`, `qgBestRespG2 β z₀ θ` is the unique minimizer against `qgMeanPolicyG2`. -/
theorem qgCostA_qgBestRespG2_eq_iff {β : ℝ} (hβ : 0 < β) (z₀ θ v : ℝ) :
    qgCostA (qgMeanPolicyG2 β z₀ v) v θ =
        qgCostA (qgMeanPolicyG2 β z₀ (qgBestRespG2 β z₀ θ)) (qgBestRespG2 β z₀ θ) θ ↔
      v = qgBestRespG2 β z₀ θ := by
  rw [← sub_eq_zero, qgCostA_qgMeanPolicyG2_sub_eq hβ z₀ θ v, mul_eq_zero]
  rw [or_iff_right (by positivity), sq_eq_zero_iff, sub_eq_zero]

/-- Closed-form Principal expected cost under affine mean feedback. -/
noncomputable def qgOptCostPG2 (β z₀ σ₀ : ℝ) : ℝ :=
  2 * β / (3 * β + 2) * z₀ ^ 2 +
    (β ^ 4 + β ^ 3 + 2 * β ^ 2 - 4 * β + 2) / (β ^ 4 + 2 * β ^ 2 + 1) * σ₀ ^ 2

/-- Definitional equality for `qgOptCostPG2`. -/
theorem qgOptCostPG2_def : qgOptCostPG2 = fun β z₀ σ₀ ↦ 2 * β / (3 * β + 2) * z₀ ^ 2 +
    (β ^ 4 + β ^ 3 + 2 * β ^ 2 - 4 * β + 2) / (β ^ 4 + 2 * β ^ 2 + 1) * σ₀ ^ 2 := by
  unfold qgOptCostPG2; rfl

/-- Evaluation lemma for `qgOptCostPG2`. -/
@[simp] theorem qgOptCostPG2_apply (β z₀ σ₀ : ℝ) : qgOptCostPG2 β z₀ σ₀ =
    2 * β / (3 * β + 2) * z₀ ^ 2 +
      (β ^ 4 + β ^ 3 + 2 * β ^ 2 - 4 * β + 2) / (β ^ 4 + 2 * β ^ 2 + 1) * σ₀ ^ 2 := by
  unfold qgOptCostPG2; rfl

/-- Closed-form Agent expected cost under affine mean feedback. -/
noncomputable def qgOptCostAG2 (β z₀ σ₀ : ℝ) : ℝ :=
  4 * (β ^ 2 + 1) / (9 * β ^ 2 + 12 * β + 4) * z₀ ^ 2 + β ^ 2 / (β ^ 2 + 1) * σ₀ ^ 2

/-- Definitional equality for `qgOptCostAG2`. -/
theorem qgOptCostAG2_def : qgOptCostAG2 = fun β z₀ σ₀ ↦
    4 * (β ^ 2 + 1) / (9 * β ^ 2 + 12 * β + 4) * z₀ ^ 2 + β ^ 2 / (β ^ 2 + 1) * σ₀ ^ 2 := by
  unfold qgOptCostAG2; rfl

/-- Evaluation lemma for `qgOptCostAG2`. -/
@[simp] theorem qgOptCostAG2_apply (β z₀ σ₀ : ℝ) : qgOptCostAG2 β z₀ σ₀ =
    4 * (β ^ 2 + 1) / (9 * β ^ 2 + 12 * β + 4) * z₀ ^ 2 + β ^ 2 / (β ^ 2 + 1) * σ₀ ^ 2 := by
  unfold qgOptCostAG2; rfl

private lemma qgCostP_G2_pointwise {β : ℝ} (hβ : 0 < β) (m θ : ℝ) :
    qgCostP β (qgMeanPolicyG2 β m (qgBestRespG2 β m θ)) (qgBestRespG2 β m θ) θ =
      2 * β / (3 * β + 2) * m ^ 2 + 2 * (2 * β / (3 * β + 2)) * (m * (θ - m)) +
        (β ^ 4 + β ^ 3 + 2 * β ^ 2 - 4 * β + 2) / (β ^ 4 + 2 * β ^ 2 + 1) * (θ - m) ^ 2 := by
  have hβ0 : β ≠ 0 := hβ.ne'; have hden : 3 * β + 2 ≠ 0 := by linarith
  have hden2 : β ^ 2 + 1 ≠ 0 := by positivity
  have hden4 : β ^ 4 + 2 * β ^ 2 + 1 ≠ 0 := by positivity
  simp only [qgCostP_apply, qgMeanPolicyG2_apply, qgBestRespG2_apply]; field_simp; ring

private lemma qgCostA_G2_pointwise {β : ℝ} (hβ : 0 < β) (m θ : ℝ) :
    qgCostA (qgMeanPolicyG2 β m (qgBestRespG2 β m θ)) (qgBestRespG2 β m θ) θ =
      4 * (β ^ 2 + 1) / (9 * β ^ 2 + 12 * β + 4) * m ^ 2 + 4 * β / (3 * β + 2) * (m * (θ - m)) +
        β ^ 2 / (β ^ 2 + 1) * (θ - m) ^ 2 := by
  have hβ0 : β ≠ 0 := hβ.ne'; have hden : 3 * β + 2 ≠ 0 := by linarith
  have hden2 : β ^ 2 + 1 ≠ 0 := by positivity
  have hden9 : 9 * β ^ 2 + 12 * β + 4 ≠ 0 := by
    rw [show 9 * β ^ 2 + 12 * β + 4 = (3 * β + 2) ^ 2 by ring]; positivity
  simp only [qgCostA_apply, qgMeanPolicyG2_apply, qgBestRespG2_apply]; field_simp; ring

private lemma integral_quad_prior_eq (z₀ σ₀ c₀ c₁ c₂ : ℝ) :
    ∫ θ, c₀ + c₁ * (z₀ * (θ - z₀)) + c₂ * (θ - z₀) ^ 2 ∂qgPrior z₀ σ₀ = c₀ + c₂ * σ₀ ^ 2 := by
  have hid : Integrable (fun θ : ℝ ↦ θ) (qgPrior z₀ σ₀) :=
    integrable_id_gaussianReal z₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))
  have hlin : Integrable (fun θ : ℝ ↦ c₁ * (z₀ * (θ - z₀))) (qgPrior z₀ σ₀) :=
    ((hid.sub (integrable_const z₀)).const_mul z₀).const_mul c₁
  have hsq : Integrable (fun θ : ℝ ↦ c₂ * (θ - z₀) ^ 2) (qgPrior z₀ σ₀) :=
    ((ProbabilityTheory.memLp_id_gaussianReal 2).sub (memLp_const z₀)).integrable_sq.const_mul c₂
  rw [integral_add' (integrable_add' (integrable_const c₀) hlin) hsq,
    integral_add' (integrable_const c₀) hlin, integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul, integral_const_mul]
  have hzero : ∫ θ, (θ - z₀) ∂qgPrior z₀ σ₀ = 0 := by
    rw [integral_sub hid (integrable_const z₀), integral_id_qgPrior, integral_const]; simp
  have hvar : ∫ θ, (θ - z₀) ^ 2 ∂qgPrior z₀ σ₀ = σ₀ ^ 2 := by
    rw [qgPrior_apply, integral_sub_sq_gaussianReal]; rfl
  rw [hzero, hvar]; ring

/-- Expected Principal equilibrium cost under `qgPrior z₀ σ₀` in the affine mean feedback game. -/
theorem integral_qgCostP_G2 {β : ℝ} (hβ : 0 < β) (z₀ σ₀ : ℝ) :
    ∫ θ, qgCostP β (qgMeanPolicyG2 β z₀ (qgBestRespG2 β z₀ θ))
        (qgBestRespG2 β z₀ θ) θ ∂qgPrior z₀ σ₀ = qgOptCostPG2 β z₀ σ₀ := by
  simp_rw [qgCostP_G2_pointwise hβ z₀]; rw [integral_quad_prior_eq, qgOptCostPG2_apply]

/-- Expected Agent equilibrium cost under `qgPrior z₀ σ₀` in the affine mean feedback game. -/
theorem integral_qgCostA_G2 {β : ℝ} (hβ : 0 < β) (z₀ σ₀ : ℝ) :
    ∫ θ, qgCostA (qgMeanPolicyG2 β z₀ (qgBestRespG2 β z₀ θ))
        (qgBestRespG2 β z₀ θ) θ ∂qgPrior z₀ σ₀ = qgOptCostAG2 β z₀ σ₀ := by
  simp_rw [qgCostA_G2_pointwise hβ z₀]; rw [integral_quad_prior_eq, qgOptCostAG2_apply]

/-- Price of ignorance `qgOptCostPG2 - qgOptCostPG1` expanded in rational form for `0 ≤ β`. -/
theorem qgOptCostPG2_sub_qgOptCostPG1 {β : ℝ} (hβ : 0 ≤ β) (z₀ σ₀ : ℝ) :
    qgOptCostPG2 β z₀ σ₀ - qgOptCostPG1 β z₀ σ₀ =
      (β ^ 5 + 5 * β ^ 4 + 4 * β ^ 3 - 8 * β ^ 2 - 4 * β + 4) /
        (3 * β ^ 5 + 2 * β ^ 4 + 6 * β ^ 3 + 4 * β ^ 2 + 3 * β + 2) * σ₀ ^ 2 := by
  have hden1 : 3 * β + 2 ≠ 0 := by linarith
  have hden2 : β ^ 4 + 2 * β ^ 2 + 1 ≠ 0 := by positivity
  have hden3 : 3 * β ^ 5 + 2 * β ^ 4 + 6 * β ^ 3 + 4 * β ^ 2 + 3 * β + 2 ≠ 0 := by
    rw [show 3 * β ^ 5 + 2 * β ^ 4 + 6 * β ^ 3 + 4 * β ^ 2 + 3 * β + 2 =
      (3 * β + 2) * (β ^ 2 + 1) ^ 2 by ring]; positivity
  simp only [qgOptCostPG2_apply, qgOptCostPG1_apply]; field_simp; ring

/-- Factored form of the price of ignorance `qgOptCostPG2 - qgOptCostPG1` for `0 ≤ β`. -/
theorem qgOptCostPG2_sub_qgOptCostPG1_factored {β : ℝ} (hβ : 0 ≤ β) (z₀ σ₀ : ℝ) :
    qgOptCostPG2 β z₀ σ₀ - qgOptCostPG1 β z₀ σ₀ =
      (β + 1) * (β ^ 2 + 2 * β - 2) ^ 2 / ((3 * β + 2) * (β ^ 2 + 1) ^ 2) * σ₀ ^ 2 := by
  rw [qgOptCostPG2_sub_qgOptCostPG1 hβ z₀ σ₀]
  have hden1 : (3 * β + 2) * (β ^ 2 + 1) ^ 2 ≠ 0 := by positivity
  have hden2 : 3 * β ^ 5 + 2 * β ^ 4 + 6 * β ^ 3 + 4 * β ^ 2 + 3 * β + 2 ≠ 0 := by
    rw [show 3 * β ^ 5 + 2 * β ^ 4 + 6 * β ^ 3 + 4 * β ^ 2 + 3 * β + 2 =
      (3 * β + 2) * (β ^ 2 + 1) ^ 2 by ring]; positivity
  field_simp; ring

/-- For `0 ≤ β`, the Principal's affine mean feedback cost is at least the full-information
optimal cost. -/
theorem qgOptCostPG1_le_qgOptCostPG2 {β : ℝ} (hβ : 0 ≤ β) (z₀ σ₀ : ℝ) :
    qgOptCostPG1 β z₀ σ₀ ≤ qgOptCostPG2 β z₀ σ₀ := by
  linarith [qgOptCostPG2_sub_qgOptCostPG1_factored hβ z₀ σ₀,
    show 0 ≤ (β + 1) * (β ^ 2 + 2 * β - 2) ^ 2 / ((3 * β + 2) * (β ^ 2 + 1) ^ 2) * σ₀ ^ 2
      by positivity]

/-- For `0 ≤ β`, the price of ignorance vanishes if and only if `σ₀ = 0` or `β = √3 - 1`. -/
theorem qgOptCostPG2_eq_qgOptCostPG1_iff {β : ℝ} (hβ : 0 ≤ β) (z₀ σ₀ : ℝ) :
    qgOptCostPG2 β z₀ σ₀ = qgOptCostPG1 β z₀ σ₀ ↔ σ₀ = 0 ∨ β = Real.sqrt 3 - 1 := by
  rw [← sub_eq_zero, qgOptCostPG2_sub_qgOptCostPG1_factored hβ z₀ σ₀, mul_eq_zero,
    div_eq_zero_iff, mul_eq_zero]
  have hden : (3 * β + 2) * (β ^ 2 + 1) ^ 2 ≠ 0 := by positivity
  have hβ1 : β + 1 ≠ 0 := by linarith
  have hquad : β ^ 2 + 2 * β - 2 = 0 ↔ β = Real.sqrt 3 - 1 := by
    rw [show β ^ 2 + 2 * β - 2 = (β + 1) ^ 2 - (Real.sqrt 3) ^ 2 by
        rw [Real.sq_sqrt (by norm_num)]; ring,
      sub_eq_zero, sq_eq_sq₀ (by linarith) (Real.sqrt_nonneg 3)]
    constructor <;> intro h <;> linarith
  simp [hden, hβ1, hquad, or_comm]

/-! ### Game 3: Additive Gaussian Channel, Posterior Disintegration, and Persuasion -/

/-- Joint product distribution of state `θ ~ N(z₀, σ₀^2)` and noise `w ~ N(0, σ_w^2)`. -/
noncomputable def qgChannelJoint (z₀ σ₀ σ_w : ℝ) : Measure (ℝ × ℝ) :=
  (qgPrior z₀ σ₀).prod (ProbabilityTheory.gaussianReal 0 (NNReal.mk (σ_w ^ 2) (sq_nonneg σ_w)))

/-- Definitional equality for `qgChannelJoint`. -/
theorem qgChannelJoint_def : qgChannelJoint = fun z₀ σ₀ σ_w ↦
    (qgPrior z₀ σ₀).prod (ProbabilityTheory.gaussianReal 0 (NNReal.mk (σ_w ^ 2) (sq_nonneg σ_w))) :=
  by unfold qgChannelJoint; rfl

/-- Evaluation lemma for `qgChannelJoint`. -/
@[simp] theorem qgChannelJoint_apply (z₀ σ₀ σ_w : ℝ) :
    qgChannelJoint z₀ σ₀ σ_w = (qgPrior z₀ σ₀).prod
      (ProbabilityTheory.gaussianReal 0 (NNReal.mk (σ_w ^ 2) (sq_nonneg σ_w))) := by
  unfold qgChannelJoint; rfl

/-- `qgChannelJoint z₀ σ₀ σ_w` is a probability measure. -/
theorem isProbabilityMeasure_qgChannelJoint (z₀ σ₀ σ_w : ℝ) :
    IsProbabilityMeasure (qgChannelJoint z₀ σ₀ σ_w) := by
  rw [qgChannelJoint_apply]; infer_instance

local instance instIsProbabilityMeasureQgChannelJoint (z₀ σ₀ σ_w : ℝ) :
    IsProbabilityMeasure (qgChannelJoint z₀ σ₀ σ_w) :=
  isProbabilityMeasure_qgChannelJoint z₀ σ₀ σ_w

/-- Posterior mean `z_s = (σ_w^2 z₀ + σ₀^2 s) / (σ₀^2 + σ_w^2)` given signal `s`. -/
noncomputable def qgPosteriorMean (z₀ σ₀ σ_w s : ℝ) : ℝ :=
  (σ_w ^ 2 * z₀ + σ₀ ^ 2 * s) / (σ₀ ^ 2 + σ_w ^ 2)

/-- Definitional equality for `qgPosteriorMean`. -/
theorem qgPosteriorMean_def :
    qgPosteriorMean = fun z₀ σ₀ σ_w s ↦ (σ_w ^ 2 * z₀ + σ₀ ^ 2 * s) / (σ₀ ^ 2 + σ_w ^ 2) := by
  unfold qgPosteriorMean; rfl

/-- Evaluation lemma for `qgPosteriorMean`. -/
@[simp] theorem qgPosteriorMean_apply (z₀ σ₀ σ_w s : ℝ) :
    qgPosteriorMean z₀ σ₀ σ_w s = (σ_w ^ 2 * z₀ + σ₀ ^ 2 * s) / (σ₀ ^ 2 + σ_w ^ 2) := by
  unfold qgPosteriorMean; rfl

/-- Posterior variance `σ_s^2 = σ₀^2 σ_w^2 / (σ₀^2 + σ_w^2)` given noise parameter `σ_w`. -/
noncomputable def qgPosteriorVar (σ₀ σ_w : ℝ) : ℝ := σ₀ ^ 2 * σ_w ^ 2 / (σ₀ ^ 2 + σ_w ^ 2)

/-- Definitional equality for `qgPosteriorVar`. -/
theorem qgPosteriorVar_def :
    qgPosteriorVar = fun σ₀ σ_w ↦ σ₀ ^ 2 * σ_w ^ 2 / (σ₀ ^ 2 + σ_w ^ 2) := by
  unfold qgPosteriorVar; rfl

/-- Evaluation lemma for `qgPosteriorVar`. -/
@[simp] theorem qgPosteriorVar_apply (σ₀ σ_w : ℝ) :
    qgPosteriorVar σ₀ σ_w = σ₀ ^ 2 * σ_w ^ 2 / (σ₀ ^ 2 + σ_w ^ 2) := by
  unfold qgPosteriorVar; rfl

/-- Nonnegativity of `qgPosteriorVar`. -/
theorem qgPosteriorVar_nonneg (σ₀ σ_w : ℝ) : 0 ≤ qgPosteriorVar σ₀ σ_w := by
  rw [qgPosteriorVar_apply]; positivity

/-- Markov kernel mapping observed signal `s` to the Gaussian posterior `N(z_s, σ_s^2)`. -/
noncomputable def qgPosteriorKernel (z₀ σ₀ σ_w : ℝ) : ProbabilityTheory.Kernel ℝ ℝ where
  toFun s := ProbabilityTheory.gaussianReal (qgPosteriorMean z₀ σ₀ σ_w s)
    (NNReal.mk (qgPosteriorVar σ₀ σ_w) (qgPosteriorVar_nonneg σ₀ σ_w))
  measurable' := by
    have hm_mean : Measurable (fun s : ℝ ↦ qgPosteriorMean z₀ σ₀ σ_w s) := by
      simp_rw [qgPosteriorMean_apply]
      exact (measurable_const.add (measurable_id.const_mul _)).div_const _
    exact ProbabilityTheory.measurable_gaussianReal.comp (hm_mean.prodMk measurable_const)

/-- Definitional equality for the underlying function of `qgPosteriorKernel`. -/
theorem qgPosteriorKernel_def (z₀ σ₀ σ_w : ℝ) :
    (qgPosteriorKernel z₀ σ₀ σ_w : ℝ → Measure ℝ) = fun s ↦
      ProbabilityTheory.gaussianReal (qgPosteriorMean z₀ σ₀ σ_w s)
        (NNReal.mk (qgPosteriorVar σ₀ σ_w) (qgPosteriorVar_nonneg σ₀ σ_w)) := by
  unfold qgPosteriorKernel; rfl

/-- Evaluation lemma for `qgPosteriorKernel`. -/
@[simp] theorem qgPosteriorKernel_apply (z₀ σ₀ σ_w s : ℝ) :
    qgPosteriorKernel z₀ σ₀ σ_w s =
      ProbabilityTheory.gaussianReal (qgPosteriorMean z₀ σ₀ σ_w s)
        (NNReal.mk (qgPosteriorVar σ₀ σ_w) (qgPosteriorVar_nonneg σ₀ σ_w)) := by
  unfold qgPosteriorKernel; rfl

/-- `qgPosteriorKernel z₀ σ₀ σ_w` is a Markov kernel. -/
theorem isMarkovKernel_qgPosteriorKernel (z₀ σ₀ σ_w : ℝ) :
    ProbabilityTheory.IsMarkovKernel (qgPosteriorKernel z₀ σ₀ σ_w) :=
  ⟨fun s ↦ by rw [qgPosteriorKernel_apply]; infer_instance⟩

local instance instIsMarkovKernelQgPosteriorKernel (z₀ σ₀ σ_w : ℝ) :
    ProbabilityTheory.IsMarkovKernel (qgPosteriorKernel z₀ σ₀ σ_w) :=
  isMarkovKernel_qgPosteriorKernel z₀ σ₀ σ_w

/-- Pointwise Bayesian Gaussian density factorization for `(θ, s)` with `s = θ + w`. -/
theorem gaussianPDFReal_channel_factorization {σ₀ σ_w : ℝ} (hσ₀ : 0 < σ₀) (hσ_w : 0 < σ_w)
    (z₀ θ s : ℝ) :
    ProbabilityTheory.gaussianPDFReal z₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)) θ *
        ProbabilityTheory.gaussianPDFReal 0 (NNReal.mk (σ_w ^ 2) (sq_nonneg σ_w)) (s - θ) =
      ProbabilityTheory.gaussianPDFReal z₀
          (NNReal.mk (σ₀ ^ 2 + σ_w ^ 2) (add_nonneg (sq_nonneg σ₀) (sq_nonneg σ_w))) s *
        ProbabilityTheory.gaussianPDFReal (qgPosteriorMean z₀ σ₀ σ_w s)
          (NNReal.mk (qgPosteriorVar σ₀ σ_w) (qgPosteriorVar_nonneg σ₀ σ_w)) θ := by
  rw [ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def,
    ProbabilityTheory.gaussianPDFReal_def, ProbabilityTheory.gaussianPDFReal_def]
  simp only [qgPosteriorMean_apply, qgPosteriorVar_apply, NNReal.coe_mk]
  have hv₀ : σ₀ ^ 2 ≠ 0 := (sq_pos_of_pos hσ₀).ne'
  have hvw : σ_w ^ 2 ≠ 0 := (sq_pos_of_pos hσ_w).ne'
  have hsum : σ₀ ^ 2 + σ_w ^ 2 ≠ 0 := by positivity
  have hpref : (√(2 * π * σ₀ ^ 2))⁻¹ * (√(2 * π * σ_w ^ 2))⁻¹ =
      (√(2 * π * (σ₀ ^ 2 + σ_w ^ 2)))⁻¹ *
        (√(2 * π * (σ₀ ^ 2 * σ_w ^ 2 / (σ₀ ^ 2 + σ_w ^ 2))))⁻¹ := by
    rw [← mul_inv, ← mul_inv, ← Real.sqrt_mul (by positivity), ← Real.sqrt_mul (by positivity)]
    congr 2; field_simp
  have hexp : -(θ - z₀) ^ 2 / (2 * σ₀ ^ 2) + -(s - θ - 0) ^ 2 / (2 * σ_w ^ 2) =
      -(s - z₀) ^ 2 / (2 * (σ₀ ^ 2 + σ_w ^ 2)) +
        -(θ - (σ_w ^ 2 * z₀ + σ₀ ^ 2 * s) / (σ₀ ^ 2 + σ_w ^ 2)) ^ 2 /
          (2 * (σ₀ ^ 2 * σ_w ^ 2 / (σ₀ ^ 2 + σ_w ^ 2))) := by field_simp; ring
  rw [mul_mul_mul_comm, hpref, ← Real.exp_add, hexp, Real.exp_add]; ring

/-- Measure-theoretic Bayesian disintegration of the joint `(signal, state)` law under the
additive Gaussian channel as a `compProd` of the signal marginal and `qgPosteriorKernel`. -/
theorem map_qgChannelJoint_eq_compProd {σ₀ σ_w : ℝ} (hσ₀ : 0 < σ₀) (hσ_w : 0 < σ_w) (z₀ : ℝ) :
    (qgChannelJoint z₀ σ₀ σ_w).map (fun p ↦ (p.1 + p.2, p.1)) =
      (ProbabilityTheory.gaussianReal z₀
          (NNReal.mk (σ₀ ^ 2 + σ_w ^ 2) (add_nonneg (sq_nonneg σ₀) (sq_nonneg σ_w)))).compProd
        (qgPosteriorKernel z₀ σ₀ σ_w) := by
  let v₀ : ℝ≥0 := NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀)
  let vw : ℝ≥0 := NNReal.mk (σ_w ^ 2) (sq_nonneg σ_w)
  let vs : ℝ≥0 := NNReal.mk (σ₀ ^ 2 + σ_w ^ 2) (add_nonneg (sq_nonneg σ₀) (sq_nonneg σ_w))
  let vp : ℝ≥0 := NNReal.mk (qgPosteriorVar σ₀ σ_w) (qgPosteriorVar_nonneg σ₀ σ_w)
  have hv₀ : v₀ ≠ 0 := ne_of_apply_ne NNReal.toReal (by simp [v₀, hσ₀.ne'])
  have hvw : vw ≠ 0 := ne_of_apply_ne NNReal.toReal (by simp [vw, hσ_w.ne'])
  have hvs : vs ≠ 0 := ne_of_apply_ne NNReal.toReal (by dsimp [vs]; positivity)
  have hvp : vp ≠ 0 :=
    ne_of_apply_ne NNReal.toReal (by dsimp [vp]; rw [qgPosteriorVar_apply]; positivity)
  ext A hA
  have hmap_meas : Measurable (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1)) := by fun_prop
  have hind_meas : Measurable (fun p : ℝ × ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) p) :=
    measurable_one.indicator hA
  have hind_comp : AEMeasurable (fun p : ℝ × ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 + p.2, p.1))
      ((ProbabilityTheory.gaussianReal z₀ v₀).prod (ProbabilityTheory.gaussianReal 0 vw)) :=
    (hind_meas.comp hmap_meas).aemeasurable
  rw [Measure.map_apply hmap_meas hA, Measure.compProd_apply hA]
  have hpre : (qgChannelJoint z₀ σ₀ σ_w) ((fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1)) ⁻¹' A) =
      ∫⁻ p, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 + p.2, p.1) ∂qgChannelJoint z₀ σ₀ σ_w := by
    rw [← lintegral_indicator_one (hmap_meas hA)]; rfl
  rw [hpre, qgChannelJoint_apply, qgPrior_apply]
  change ∫⁻ p, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (p.1 + p.2, p.1)
      ∂(ProbabilityTheory.gaussianReal z₀ v₀).prod (ProbabilityTheory.gaussianReal 0 vw) =
    ∫⁻ a, (qgPosteriorKernel z₀ σ₀ σ_w a) (Prod.mk a ⁻¹' A) ∂ProbabilityTheory.gaussianReal z₀ vs
  rw [lintegral_prod _ hind_comp]
  have hinner (θ : ℝ) :
      ∫⁻ w, A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (θ + w, θ) ∂ProbabilityTheory.gaussianReal 0 vw =
        ∫⁻ s, ProbabilityTheory.gaussianPDF 0 vw (s - θ) *
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, θ) ∂volume := by
    have hm_in : AEMeasurable (fun w : ℝ ↦ A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (θ + w, θ))
        volume :=
      (hind_meas.comp ((measurable_const.add measurable_id).prodMk measurable_const)).aemeasurable
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero 0 hvw, lintegral_withDensity_eq_lintegral_mul₀
      (ProbabilityTheory.measurable_gaussianPDF 0 vw).aemeasurable hm_in]
    have hshift := lintegral_sub_right_eq_self (μ := volume)
      (fun s : ℝ ↦ ProbabilityTheory.gaussianPDF 0 vw s *
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (θ + s, θ)) θ
    simpa [add_sub_cancel] using hshift.symm
  simp_rw [hinner]
  have hm_out : AEMeasurable (fun θ : ℝ ↦ ∫⁻ s, ProbabilityTheory.gaussianPDF 0 vw (s - θ) *
      A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, θ) ∂volume) volume :=
    (Measurable.lintegral_prod_right' <|
      ((ProbabilityTheory.measurable_gaussianPDF 0 vw).comp
        (measurable_snd.sub measurable_fst)).mul
        (hind_meas.comp (measurable_snd.prodMk measurable_fst))).aemeasurable
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero z₀ hv₀, lintegral_withDensity_eq_lintegral_mul₀
    (ProbabilityTheory.measurable_gaussianPDF z₀ v₀).aemeasurable hm_out]
  have hprod_eq (θ : ℝ) : ProbabilityTheory.gaussianPDF z₀ v₀ θ *
      ∫⁻ s, ProbabilityTheory.gaussianPDF 0 vw (s - θ) *
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, θ) ∂volume =
      ∫⁻ s, (ProbabilityTheory.gaussianPDF z₀ v₀ θ * ProbabilityTheory.gaussianPDF 0 vw (s - θ)) *
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, θ) ∂volume := by
    have hm_s : Measurable (fun s : ℝ ↦ ProbabilityTheory.gaussianPDF 0 vw (s - θ) *
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, θ)) :=
      ((ProbabilityTheory.measurable_gaussianPDF 0 vw).comp
        (measurable_id.sub measurable_const)).mul
        (hind_meas.comp (measurable_id.prodMk measurable_const))
    rw [← lintegral_const_mul _ hm_s]
    congr 1; ext s; ring
  simp only [Pi.mul_apply]
  simp_rw [hprod_eq]
  rw [lintegral_lintegral_swap
    ((((ProbabilityTheory.measurable_gaussianPDF z₀ v₀).comp measurable_fst).mul
      ((ProbabilityTheory.measurable_gaussianPDF 0 vw).comp
        (measurable_snd.sub measurable_fst))).mul
      (hind_meas.comp (measurable_snd.prodMk measurable_fst))).aemeasurable]
  have hfac (s θ : ℝ) :
      ProbabilityTheory.gaussianPDF z₀ v₀ θ * ProbabilityTheory.gaussianPDF 0 vw (s - θ) =
        ProbabilityTheory.gaussianPDF z₀ vs s *
          ProbabilityTheory.gaussianPDF (qgPosteriorMean z₀ σ₀ σ_w s) vp θ := by
    simp only [ProbabilityTheory.gaussianPDF_def]
    rw [← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _),
      ← ENNReal.ofReal_mul (ProbabilityTheory.gaussianPDFReal_nonneg _ _ _),
      gaussianPDFReal_channel_factorization hσ₀ hσ_w z₀ θ s]
  have hrhs (s : ℝ) :
      ∫⁻ θ, (ProbabilityTheory.gaussianPDF z₀ v₀ θ * ProbabilityTheory.gaussianPDF 0 vw (s - θ)) *
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, θ) ∂volume =
        ProbabilityTheory.gaussianPDF z₀ vs s *
          qgPosteriorKernel z₀ σ₀ σ_w s (Prod.mk s ⁻¹' A) := by
    simp_rw [hfac s, mul_assoc]
    have hm_θ : Measurable (fun θ : ℝ ↦
        ProbabilityTheory.gaussianPDF (qgPosteriorMean z₀ σ₀ σ_w s) vp θ *
          A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, θ)) :=
      (ProbabilityTheory.measurable_gaussianPDF _ vp).mul
        (hind_meas.comp (measurable_const.prodMk measurable_id))
    rw [lintegral_const_mul _ hm_θ]
    congr 1
    rw [qgPosteriorKernel_apply]
    change ∫⁻ θ, ProbabilityTheory.gaussianPDF (qgPosteriorMean z₀ σ₀ σ_w s) vp θ *
        A.indicator (fun _ ↦ (1 : ℝ≥0∞)) (s, θ) ∂volume =
      (ProbabilityTheory.gaussianReal (qgPosteriorMean z₀ σ₀ σ_w s) vp) (Prod.mk s ⁻¹' A)
    rw [ProbabilityTheory.gaussianReal_of_var_ne_zero _ hvp,
      MeasureTheory.withDensity_apply _ (measurable_prodMk_left hA),
      ← lintegral_indicator (measurable_prodMk_left hA)]
    refine lintegral_congr fun θ ↦ ?_
    by_cases hmem : (s, θ) ∈ A <;> simp [Set.mem_preimage, hmem]
  simp_rw [hrhs]
  rw [ProbabilityTheory.gaussianReal_of_var_ne_zero z₀ hvs,
    lintegral_withDensity_eq_lintegral_mul₀
      (ProbabilityTheory.measurable_gaussianPDF z₀ vs).aemeasurable
      (ProbabilityTheory.Kernel.measurable_kernel_prodMk_left hA).aemeasurable]
  simp only [Pi.mul_apply]

/-- Marginal distribution of the additive channel signal `s = θ + w` is `N(z₀, σ₀^2 + σ_w^2)`. -/
theorem map_signal_qgChannelJoint (z₀ σ₀ σ_w : ℝ) :
    (qgChannelJoint z₀ σ₀ σ_w).map (fun p ↦ p.1 + p.2) =
      ProbabilityTheory.gaussianReal z₀
        (NNReal.mk (σ₀ ^ 2 + σ_w ^ 2) (add_nonneg (sq_nonneg σ₀) (sq_nonneg σ_w))) := by
  have h0 : NNReal.mk ((0 : ℝ) ^ 2) (sq_nonneg (0 : ℝ)) = 0 := by ext; simp
  by_cases hσ₀ : σ₀ = 0
  · subst hσ₀
    rw [qgChannelJoint_apply, qgPrior_apply, h0, ProbabilityTheory.gaussianReal_zero_var]
    have hmap : (Measure.dirac z₀).prod
        (ProbabilityTheory.gaussianReal 0 (NNReal.mk (σ_w ^ 2) (sq_nonneg σ_w))) =
        (ProbabilityTheory.gaussianReal 0 (NNReal.mk (σ_w ^ 2) (sq_nonneg σ_w))).map
          (fun w ↦ (z₀, w)) := by
      ext s hs; rw [Measure.prod_apply hs, lintegral_dirac, Measure.map_apply (by fun_prop) hs]
    rw [hmap, Measure.map_map (by fun_prop) (by fun_prop)]
    have hcomp : ((fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ fun w : ℝ ↦ (z₀, w)) = (z₀ + ·) := rfl
    rw [hcomp, ProbabilityTheory.gaussianReal_map_const_add, zero_add]
    congr 1; ext; simp
  · by_cases hσ_w : σ_w = 0
    · subst hσ_w
      rw [qgChannelJoint_apply, qgPrior_apply, h0, ProbabilityTheory.gaussianReal_zero_var]
      have hmap : (ProbabilityTheory.gaussianReal z₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))).prod
          (Measure.dirac 0) =
          (ProbabilityTheory.gaussianReal z₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))).map
            (fun θ ↦ (θ, (0 : ℝ))) := by
        ext s hs
        rw [Measure.prod_apply_symm hs, lintegral_dirac, Measure.map_apply (by fun_prop) hs]
      rw [hmap, Measure.map_map (by fun_prop) (by fun_prop)]
      have hcomp : ((fun p : ℝ × ℝ ↦ p.1 + p.2) ∘ fun θ : ℝ ↦ (θ, (0 : ℝ))) = (· + 0) := rfl
      rw [hcomp, ProbabilityTheory.gaussianReal_map_add_const, add_zero]
      congr 1; ext; simp
    · have hjoint : qgChannelJoint z₀ σ₀ σ_w = qgChannelJoint z₀ |σ₀| |σ_w| := by
        simp [qgChannelJoint_apply, qgPrior_apply, sq_abs]
      have hdis := map_qgChannelJoint_eq_compProd (abs_pos.mpr hσ₀) (abs_pos.mpr hσ_w) z₀
      have hfst := congrArg Measure.fst hdis
      change ((qgChannelJoint z₀ |σ₀| |σ_w|).map (fun p ↦ (p.1 + p.2, p.1))).map Prod.fst = _
        at hfst
      rw [Measure.map_map measurable_fst (by fun_prop), Measure.fst_compProd] at hfst
      simpa [Function.comp_def, hjoint, sq_abs] using hfst

/-- Iterated expectation identity disintegrating functions of `(θ + w, θ)` into the signal
marginal and the Gaussian posterior kernel. -/
theorem integral_qgChannelJoint_eq_iterated {σ₀ σ_w : ℝ} (hσ₀ : 0 < σ₀) (hσ_w : 0 < σ_w)
    (z₀ : ℝ) {g : ℝ × ℝ → ℝ}
    (hg_meas : AEStronglyMeasurable g
      ((qgChannelJoint z₀ σ₀ σ_w).map fun p ↦ (p.1 + p.2, p.1)))
    (hg_int : Integrable (fun p ↦ g (p.1 + p.2, p.1)) (qgChannelJoint z₀ σ₀ σ_w)) :
    ∫ p, g (p.1 + p.2, p.1) ∂qgChannelJoint z₀ σ₀ σ_w =
      ∫ s, (∫ θ, g (s, θ) ∂ProbabilityTheory.gaussianReal (qgPosteriorMean z₀ σ₀ σ_w s)
          (NNReal.mk (qgPosteriorVar σ₀ σ_w) (qgPosteriorVar_nonneg σ₀ σ_w)))
        ∂ProbabilityTheory.gaussianReal z₀
          (NNReal.mk (σ₀ ^ 2 + σ_w ^ 2) (add_nonneg (sq_nonneg σ₀) (sq_nonneg σ_w))) := by
  have hmap_meas : AEMeasurable (fun p : ℝ × ℝ ↦ (p.1 + p.2, p.1)) (qgChannelJoint z₀ σ₀ σ_w) :=
    ((measurable_fst.add measurable_snd).prodMk measurable_fst).aemeasurable
  rw [← integral_map hmap_meas hg_meas]
  have hint_map : Integrable g ((qgChannelJoint z₀ σ₀ σ_w).map fun p ↦ (p.1 + p.2, p.1)) :=
    (integrable_map_measure hg_meas hmap_meas).mpr hg_int
  rw [map_qgChannelJoint_eq_compProd hσ₀ hσ_w z₀] at hint_map ⊢
  simpa only [qgPosteriorKernel_apply] using Measure.integral_compProd hint_map

private lemma integrable_fst_qgChannelJoint (z₀ σ₀ σ_w : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ p.1) (qgChannelJoint z₀ σ₀ σ_w) := by
  simpa [qgChannelJoint_apply, mul_one] using
    (integrable_id_gaussianReal z₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))).mul_prod
      (integrable_const (1 : ℝ))

private lemma integrable_snd_qgChannelJoint (z₀ σ₀ σ_w : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ p.2) (qgChannelJoint z₀ σ₀ σ_w) := by
  simpa [qgChannelJoint_apply, one_mul] using (integrable_const (1 : ℝ)).mul_prod
    (integrable_id_gaussianReal 0 (NNReal.mk (σ_w ^ 2) (sq_nonneg σ_w)))

private lemma integrable_fst_sq_qgChannelJoint (z₀ σ₀ σ_w : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 ^ 2) (qgChannelJoint z₀ σ₀ σ_w) := by
  simpa [qgChannelJoint_apply, mul_one] using
    (integrable_sq_gaussianReal z₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))).mul_prod
      (integrable_const (1 : ℝ))

private lemma integrable_snd_sq_qgChannelJoint (z₀ σ₀ σ_w : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ p.2 ^ 2) (qgChannelJoint z₀ σ₀ σ_w) := by
  simpa [qgChannelJoint_apply, one_mul] using (integrable_const (1 : ℝ)).mul_prod
    (integrable_sq_gaussianReal 0 (NNReal.mk (σ_w ^ 2) (sq_nonneg σ_w)))

private lemma integrable_fst_mul_snd_qgChannelJoint (z₀ σ₀ σ_w : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 * p.2) (qgChannelJoint z₀ σ₀ σ_w) := by
  simpa [qgChannelJoint_apply] using
    (integrable_id_gaussianReal z₀ (NNReal.mk (σ₀ ^ 2) (sq_nonneg σ₀))).mul_prod
      (integrable_id_gaussianReal 0 (NNReal.mk (σ_w ^ 2) (sq_nonneg σ_w)))

private lemma integral_fst_qgChannelJoint (z₀ σ₀ σ_w : ℝ) :
    ∫ p : ℝ × ℝ, p.1 ∂qgChannelJoint z₀ σ₀ σ_w = z₀ := by
  simpa [qgChannelJoint_apply, qgPrior_apply, ProbabilityTheory.integral_id_gaussianReal] using
    integral_prod_mul (μ := qgPrior z₀ σ₀) (ν := ProbabilityTheory.gaussianReal 0
      (NNReal.mk (σ_w ^ 2) (sq_nonneg σ_w))) (fun θ : ℝ ↦ θ) (fun _ : ℝ ↦ (1 : ℝ))

private lemma integral_snd_qgChannelJoint (z₀ σ₀ σ_w : ℝ) :
    ∫ p : ℝ × ℝ, p.2 ∂qgChannelJoint z₀ σ₀ σ_w = 0 := by
  simpa [qgChannelJoint_apply, ProbabilityTheory.integral_id_gaussianReal] using
    integral_prod_mul (μ := qgPrior z₀ σ₀) (ν := ProbabilityTheory.gaussianReal 0
      (NNReal.mk (σ_w ^ 2) (sq_nonneg σ_w))) (fun _ : ℝ ↦ (1 : ℝ)) (fun w : ℝ ↦ w)

private lemma integral_fst_sq_qgChannelJoint (z₀ σ₀ σ_w : ℝ) :
    ∫ p : ℝ × ℝ, p.1 ^ 2 ∂qgChannelJoint z₀ σ₀ σ_w = z₀ ^ 2 + σ₀ ^ 2 := by
  have h := integral_prod_mul (μ := qgPrior z₀ σ₀) (ν := ProbabilityTheory.gaussianReal 0
    (NNReal.mk (σ_w ^ 2) (sq_nonneg σ_w))) (fun θ : ℝ ↦ θ ^ 2) (fun _ : ℝ ↦ (1 : ℝ))
  simp only [mul_one, integral_const, probReal_univ, smul_eq_mul] at h
  rw [integral_sq_qgPrior] at h; rw [qgChannelJoint_apply]; exact h

private lemma integral_snd_sq_qgChannelJoint (z₀ σ₀ σ_w : ℝ) :
    ∫ p : ℝ × ℝ, p.2 ^ 2 ∂qgChannelJoint z₀ σ₀ σ_w = σ_w ^ 2 := by
  have h := integral_prod_mul (μ := qgPrior z₀ σ₀) (ν := ProbabilityTheory.gaussianReal 0
    (NNReal.mk (σ_w ^ 2) (sq_nonneg σ_w))) (fun _ : ℝ ↦ (1 : ℝ)) (fun w : ℝ ↦ w ^ 2)
  simp only [one_mul, integral_const, probReal_univ, smul_eq_mul] at h
  rw [integral_sq_gaussianReal, NNReal.coe_mk, zero_pow two_ne_zero, zero_add] at h
  rw [qgChannelJoint_apply]; exact h

private lemma integral_fst_mul_snd_qgChannelJoint (z₀ σ₀ σ_w : ℝ) :
    ∫ p : ℝ × ℝ, p.1 * p.2 ∂qgChannelJoint z₀ σ₀ σ_w = 0 := by
  simpa [qgChannelJoint_apply, ProbabilityTheory.integral_id_gaussianReal] using
    integral_prod_mul (μ := qgPrior z₀ σ₀) (ν := ProbabilityTheory.gaussianReal 0
      (NNReal.mk (σ_w ^ 2) (sq_nonneg σ_w))) (fun θ : ℝ ↦ θ) (fun w : ℝ ↦ w)

private lemma integrable_qgPosteriorMean_mul_state (z₀ σ₀ σ_w : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ p.1 * qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2))
      (qgChannelJoint z₀ σ₀ σ_w) := by
  have hrew (p : ℝ × ℝ) : p.1 * qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2) =
      (σ_w ^ 2 * z₀ / (σ₀ ^ 2 + σ_w ^ 2)) * p.1 + (σ₀ ^ 2 / (σ₀ ^ 2 + σ_w ^ 2)) * p.1 ^ 2 +
        (σ₀ ^ 2 / (σ₀ ^ 2 + σ_w ^ 2)) * (p.1 * p.2) := by simp only [qgPosteriorMean_apply]; ring
  simp_rw [hrew]
  exact (((integrable_fst_qgChannelJoint z₀ σ₀ σ_w).const_mul _).add
    ((integrable_fst_sq_qgChannelJoint z₀ σ₀ σ_w).const_mul _)).add
    ((integrable_fst_mul_snd_qgChannelJoint z₀ σ₀ σ_w).const_mul _)

private lemma integrable_qgPosteriorMean_sq (z₀ σ₀ σ_w : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2) ^ 2)
      (qgChannelJoint z₀ σ₀ σ_w) := by
  set a : ℝ := σ_w ^ 2 * z₀ / (σ₀ ^ 2 + σ_w ^ 2); set b : ℝ := σ₀ ^ 2 / (σ₀ ^ 2 + σ_w ^ 2)
  have hrew (p : ℝ × ℝ) : qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2) ^ 2 =
      a ^ 2 + 2 * a * b * p.1 + 2 * a * b * p.2 + b ^ 2 * p.1 ^ 2 + 2 * b ^ 2 * (p.1 * p.2) +
        b ^ 2 * p.2 ^ 2 := by simp only [qgPosteriorMean_apply, a, b]; ring
  simp_rw [hrew]
  exact (((((integrable_const _).add ((integrable_fst_qgChannelJoint z₀ σ₀ σ_w).const_mul _)).add
    ((integrable_snd_qgChannelJoint z₀ σ₀ σ_w).const_mul _)).add
    ((integrable_fst_sq_qgChannelJoint z₀ σ₀ σ_w).const_mul _)).add
    ((integrable_fst_mul_snd_qgChannelJoint z₀ σ₀ σ_w).const_mul _)).add
    ((integrable_snd_sq_qgChannelJoint z₀ σ₀ σ_w).const_mul _)

/-- First moment identity `E[θ * z_s] = z₀^2 + σ₀^4 / (σ₀^2 + σ_w^2)` under the channel. -/
theorem integral_state_mul_qgPosteriorMean {σ₀ σ_w : ℝ} (hσ : 0 < σ₀ ^ 2 + σ_w ^ 2) (z₀ : ℝ) :
    ∫ p, p.1 * qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2) ∂qgChannelJoint z₀ σ₀ σ_w =
      z₀ ^ 2 + σ₀ ^ 4 / (σ₀ ^ 2 + σ_w ^ 2) := by
  have hrew (p : ℝ × ℝ) : p.1 * qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2) =
      (σ_w ^ 2 * z₀ / (σ₀ ^ 2 + σ_w ^ 2)) * p.1 + (σ₀ ^ 2 / (σ₀ ^ 2 + σ_w ^ 2)) * p.1 ^ 2 +
        (σ₀ ^ 2 / (σ₀ ^ 2 + σ_w ^ 2)) * (p.1 * p.2) := by simp only [qgPosteriorMean_apply]; ring
  have h1 := integrable_add' ((integrable_fst_qgChannelJoint z₀ σ₀ σ_w).const_mul
      (σ_w ^ 2 * z₀ / (σ₀ ^ 2 + σ_w ^ 2)))
    ((integrable_fst_sq_qgChannelJoint z₀ σ₀ σ_w).const_mul (σ₀ ^ 2 / (σ₀ ^ 2 + σ_w ^ 2)))
  simp_rw [hrew]
  rw [integral_add' h1 ((integrable_fst_mul_snd_qgChannelJoint z₀ σ₀ σ_w).const_mul _),
    integral_add' ((integrable_fst_qgChannelJoint z₀ σ₀ σ_w).const_mul _)
      ((integrable_fst_sq_qgChannelJoint z₀ σ₀ σ_w).const_mul _)]
  simp only [integral_const_mul, integral_fst_qgChannelJoint, integral_fst_sq_qgChannelJoint,
    integral_fst_mul_snd_qgChannelJoint]
  have hne : σ₀ ^ 2 + σ_w ^ 2 ≠ 0 := hσ.ne'
  field_simp; ring

/-- Second moment identity `E[z_s^2] = z₀^2 + σ₀^4 / (σ₀^2 + σ_w^2)` under the channel. -/
theorem integral_qgPosteriorMean_sq {σ₀ σ_w : ℝ} (hσ : 0 < σ₀ ^ 2 + σ_w ^ 2) (z₀ : ℝ) :
    ∫ p, (qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2)) ^ 2 ∂qgChannelJoint z₀ σ₀ σ_w =
      z₀ ^ 2 + σ₀ ^ 4 / (σ₀ ^ 2 + σ_w ^ 2) := by
  set a : ℝ := σ_w ^ 2 * z₀ / (σ₀ ^ 2 + σ_w ^ 2); set b : ℝ := σ₀ ^ 2 / (σ₀ ^ 2 + σ_w ^ 2)
  have hrew (p : ℝ × ℝ) : qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2) ^ 2 =
      a ^ 2 + 2 * a * b * p.1 + 2 * a * b * p.2 + b ^ 2 * p.1 ^ 2 + 2 * b ^ 2 * (p.1 * p.2) +
        b ^ 2 * p.2 ^ 2 := by simp only [qgPosteriorMean_apply, a, b]; ring
  have h1 := integrable_add' (integrable_const (a ^ 2))
    ((integrable_fst_qgChannelJoint z₀ σ₀ σ_w).const_mul (2 * a * b))
  have h2 := integrable_add' h1 ((integrable_snd_qgChannelJoint z₀ σ₀ σ_w).const_mul (2 * a * b))
  have h3 := integrable_add' h2 ((integrable_fst_sq_qgChannelJoint z₀ σ₀ σ_w).const_mul (b ^ 2))
  have h4 := integrable_add' h3
    ((integrable_fst_mul_snd_qgChannelJoint z₀ σ₀ σ_w).const_mul (2 * b ^ 2))
  simp_rw [hrew]
  rw [integral_add' h4 ((integrable_snd_sq_qgChannelJoint z₀ σ₀ σ_w).const_mul _),
    integral_add' h3 ((integrable_fst_mul_snd_qgChannelJoint z₀ σ₀ σ_w).const_mul _),
    integral_add' h2 ((integrable_fst_sq_qgChannelJoint z₀ σ₀ σ_w).const_mul _),
    integral_add' h1 ((integrable_snd_qgChannelJoint z₀ σ₀ σ_w).const_mul _),
    integral_add' (integrable_const _) ((integrable_fst_qgChannelJoint z₀ σ₀ σ_w).const_mul _),
    integral_const]
  simp only [probReal_univ, smul_eq_mul, one_mul, integral_const_mul,
    integral_fst_qgChannelJoint, integral_snd_qgChannelJoint, integral_fst_sq_qgChannelJoint,
    integral_snd_sq_qgChannelJoint, integral_fst_mul_snd_qgChannelJoint]
  have hne : σ₀ ^ 2 + σ_w ^ 2 ≠ 0 := hσ.ne'
  dsimp only [a, b]; field_simp; ring

/-- Persuasion slope function `f(β) = 4(β^2 + 1)/(9β^2 + 12β + 4) - β^2/(β^2 + 1)`. -/
noncomputable def qgPersuasionSlope (β : ℝ) : ℝ :=
  4 * (β ^ 2 + 1) / (9 * β ^ 2 + 12 * β + 4) - β ^ 2 / (β ^ 2 + 1)

/-- Definitional equality for `qgPersuasionSlope`. -/
theorem qgPersuasionSlope_def : qgPersuasionSlope =
    fun β ↦ 4 * (β ^ 2 + 1) / (9 * β ^ 2 + 12 * β + 4) - β ^ 2 / (β ^ 2 + 1) := by
  unfold qgPersuasionSlope; rfl

/-- Evaluation lemma for `qgPersuasionSlope`. -/
@[simp] theorem qgPersuasionSlope_apply (β : ℝ) :
    qgPersuasionSlope β = 4 * (β ^ 2 + 1) / (9 * β ^ 2 + 12 * β + 4) - β ^ 2 / (β ^ 2 + 1) := by
  unfold qgPersuasionSlope; rfl

/-- Constant term `η = qgOptCostAG2 β z₀ σ₀` in the Agent's Gaussian persuasion cost. -/
noncomputable def qgPersuasionBase (β z₀ σ₀ : ℝ) : ℝ := qgOptCostAG2 β z₀ σ₀

/-- Definitional equality for `qgPersuasionBase`. -/
theorem qgPersuasionBase_def : qgPersuasionBase = fun β z₀ σ₀ ↦ qgOptCostAG2 β z₀ σ₀ := by
  unfold qgPersuasionBase; rfl

/-- Evaluation lemma for `qgPersuasionBase`. -/
@[simp] theorem qgPersuasionBase_apply (β z₀ σ₀ : ℝ) :
    qgPersuasionBase β z₀ σ₀ = qgOptCostAG2 β z₀ σ₀ := by unfold qgPersuasionBase; rfl

/-- Closed-form expected Agent cost in the additive Gaussian signaling game. -/
noncomputable def qgCostAG3 (β z₀ σ₀ σ_w : ℝ) : ℝ :=
  (σ₀ ^ 4 / (σ₀ ^ 2 + σ_w ^ 2)) * qgPersuasionSlope β + qgOptCostAG2 β z₀ σ₀

/-- Definitional equality for `qgCostAG3`. -/
theorem qgCostAG3_def : qgCostAG3 = fun β z₀ σ₀ σ_w ↦
    (σ₀ ^ 4 / (σ₀ ^ 2 + σ_w ^ 2)) * qgPersuasionSlope β + qgOptCostAG2 β z₀ σ₀ := by
  unfold qgCostAG3; rfl

/-- Evaluation lemma for `qgCostAG3`. -/
@[simp] theorem qgCostAG3_apply (β z₀ σ₀ σ_w : ℝ) :
    qgCostAG3 β z₀ σ₀ σ_w =
      (σ₀ ^ 4 / (σ₀ ^ 2 + σ_w ^ 2)) * qgPersuasionSlope β + qgOptCostAG2 β z₀ σ₀ := by
  unfold qgCostAG3; rfl

/-- Closed-form expected Principal cost in the additive Gaussian signaling game. -/
noncomputable def qgCostPG3 (β z₀ σ₀ σ_w : ℝ) : ℝ :=
  2 * β / (3 * β + 2) * (z₀ ^ 2 + σ₀ ^ 4 / (σ₀ ^ 2 + σ_w ^ 2)) +
    (β ^ 4 + β ^ 3 + 2 * β ^ 2 - 4 * β + 2) / (β ^ 4 + 2 * β ^ 2 + 1) *
      (σ₀ ^ 2 * σ_w ^ 2 / (σ₀ ^ 2 + σ_w ^ 2))

/-- Definitional equality for `qgCostPG3`. -/
theorem qgCostPG3_def : qgCostPG3 = fun β z₀ σ₀ σ_w ↦
    2 * β / (3 * β + 2) * (z₀ ^ 2 + σ₀ ^ 4 / (σ₀ ^ 2 + σ_w ^ 2)) +
      (β ^ 4 + β ^ 3 + 2 * β ^ 2 - 4 * β + 2) / (β ^ 4 + 2 * β ^ 2 + 1) *
        (σ₀ ^ 2 * σ_w ^ 2 / (σ₀ ^ 2 + σ_w ^ 2)) := by unfold qgCostPG3; rfl

/-- Evaluation lemma for `qgCostPG3`. -/
@[simp] theorem qgCostPG3_apply (β z₀ σ₀ σ_w : ℝ) :
    qgCostPG3 β z₀ σ₀ σ_w =
      2 * β / (3 * β + 2) * (z₀ ^ 2 + σ₀ ^ 4 / (σ₀ ^ 2 + σ_w ^ 2)) +
        (β ^ 4 + β ^ 3 + 2 * β ^ 2 - 4 * β + 2) / (β ^ 4 + 2 * β ^ 2 + 1) *
          (σ₀ ^ 2 * σ_w ^ 2 / (σ₀ ^ 2 + σ_w ^ 2)) := by unfold qgCostPG3; rfl

private lemma integral_quad_channel_eq {σ₀ σ_w : ℝ} (hσ : 0 < σ₀ ^ 2 + σ_w ^ 2)
    (z₀ c₀ c₁ c₂ : ℝ) :
    ∫ p, c₀ * qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2) ^ 2 +
        c₁ * (qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2) *
          (p.1 - qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2))) +
        c₂ * (p.1 - qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2)) ^ 2 ∂qgChannelJoint z₀ σ₀ σ_w =
      c₀ * (z₀ ^ 2 + σ₀ ^ 4 / (σ₀ ^ 2 + σ_w ^ 2)) +
        c₂ * (σ₀ ^ 2 * σ_w ^ 2 / (σ₀ ^ 2 + σ_w ^ 2)) := by
  have hm_sq : Integrable (fun p : ℝ × ℝ ↦ c₀ * qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2) ^ 2)
      (qgChannelJoint z₀ σ₀ σ_w) := (integrable_qgPosteriorMean_sq z₀ σ₀ σ_w).const_mul _
  have hcross_eq (p : ℝ × ℝ) : qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2) *
      (p.1 - qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2)) =
      p.1 * qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2) -
        qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2) ^ 2 := by ring
  have hcross_int : Integrable (fun p : ℝ × ℝ ↦ c₁ * (qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2) *
      (p.1 - qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2)))) (qgChannelJoint z₀ σ₀ σ_w) := by
    simp_rw [hcross_eq]
    exact (integrable_sub' (integrable_qgPosteriorMean_mul_state z₀ σ₀ σ_w)
      (integrable_qgPosteriorMean_sq z₀ σ₀ σ_w)).const_mul _
  have hvar_eq (p : ℝ × ℝ) : (p.1 - qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2)) ^ 2 =
      p.1 ^ 2 - 2 * (p.1 * qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2)) +
        qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2) ^ 2 := by ring
  have hvar_int : Integrable (fun p : ℝ × ℝ ↦
      c₂ * (p.1 - qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2)) ^ 2) (qgChannelJoint z₀ σ₀ σ_w) := by
    simp_rw [hvar_eq]
    exact (integrable_add' (integrable_sub' (integrable_fst_sq_qgChannelJoint z₀ σ₀ σ_w)
      ((integrable_qgPosteriorMean_mul_state z₀ σ₀ σ_w).const_mul 2))
      (integrable_qgPosteriorMean_sq z₀ σ₀ σ_w)).const_mul _
  rw [integral_add' (integrable_add' hm_sq hcross_int) hvar_int, integral_add' hm_sq hcross_int,
    integral_const_mul, integral_const_mul, integral_const_mul]
  have hcross_val : ∫ p, qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2) *
      (p.1 - qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2)) ∂qgChannelJoint z₀ σ₀ σ_w = 0 := by
    simp_rw [hcross_eq]
    rw [integral_sub (integrable_qgPosteriorMean_mul_state z₀ σ₀ σ_w)
        (integrable_qgPosteriorMean_sq z₀ σ₀ σ_w),
      integral_state_mul_qgPosteriorMean hσ z₀, integral_qgPosteriorMean_sq hσ z₀, sub_self]
  have hvar_val : ∫ p, (p.1 - qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2)) ^ 2
      ∂qgChannelJoint z₀ σ₀ σ_w = σ₀ ^ 2 * σ_w ^ 2 / (σ₀ ^ 2 + σ_w ^ 2) := by
    simp_rw [hvar_eq]
    rw [integral_add' (integrable_sub' (integrable_fst_sq_qgChannelJoint z₀ σ₀ σ_w)
        ((integrable_qgPosteriorMean_mul_state z₀ σ₀ σ_w).const_mul 2))
        (integrable_qgPosteriorMean_sq z₀ σ₀ σ_w),
      integral_sub (integrable_fst_sq_qgChannelJoint z₀ σ₀ σ_w)
        ((integrable_qgPosteriorMean_mul_state z₀ σ₀ σ_w).const_mul 2),
      integral_const_mul, integral_fst_sq_qgChannelJoint,
      integral_state_mul_qgPosteriorMean hσ z₀, integral_qgPosteriorMean_sq hσ z₀]
    have hne : σ₀ ^ 2 + σ_w ^ 2 ≠ 0 := hσ.ne'
    field_simp; ring
  rw [integral_qgPosteriorMean_sq hσ z₀, hcross_val, hvar_val]; ring

/-- Expected Agent equilibrium cost under the additive Gaussian signaling channel equals
`qgCostAG3`. -/
theorem integral_qgCostA_G3 {β σ₀ σ_w : ℝ} (hβ : 0 < β) (hσ : 0 < σ₀ ^ 2 + σ_w ^ 2) (z₀ : ℝ) :
    ∫ p, qgCostA
        (qgMeanPolicyG2 β (qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2))
          (qgBestRespG2 β (qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2)) p.1))
        (qgBestRespG2 β (qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2)) p.1)
        p.1 ∂qgChannelJoint z₀ σ₀ σ_w = qgCostAG3 β z₀ σ₀ σ_w := by
  simp_rw [qgCostA_G2_pointwise hβ]; rw [integral_quad_channel_eq hσ z₀]
  simp only [qgCostAG3_apply, qgPersuasionSlope_apply, qgOptCostAG2_apply]
  have hne : σ₀ ^ 2 + σ_w ^ 2 ≠ 0 := hσ.ne'
  have hden : 9 * β ^ 2 + 12 * β + 4 ≠ 0 := by
    rw [show 9 * β ^ 2 + 12 * β + 4 = (3 * β + 2) ^ 2 by ring]; positivity
  have hden2 : β ^ 2 + 1 ≠ 0 := by positivity
  field_simp; ring

/-- Expected Principal equilibrium cost under the additive Gaussian signaling channel equals
`qgCostPG3`. -/
theorem integral_qgCostP_G3 {β σ₀ σ_w : ℝ} (hβ : 0 < β) (hσ : 0 < σ₀ ^ 2 + σ_w ^ 2) (z₀ : ℝ) :
    ∫ p, qgCostP β
        (qgMeanPolicyG2 β (qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2))
          (qgBestRespG2 β (qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2)) p.1))
        (qgBestRespG2 β (qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2)) p.1)
        p.1 ∂qgChannelJoint z₀ σ₀ σ_w = qgCostPG3 β z₀ σ₀ σ_w := by
  simp_rw [qgCostP_G2_pointwise hβ]; rw [integral_quad_channel_eq hσ z₀, qgCostPG3_apply]

/-- `qgPersuasionSlope` is continuous on `[0, ∞)`. -/
theorem continuousOn_qgPersuasionSlope : ContinuousOn qgPersuasionSlope (Set.Ici 0) := by
  simp_rw [qgPersuasionSlope_def]
  refine ContinuousOn.sub ?_ (ContinuousOn.div (by fun_prop) (by fun_prop) fun β _ ↦ by positivity)
  refine ContinuousOn.div (by fun_prop) (by fun_prop) fun β hβ ↦ ?_
  have hβ0 : 0 ≤ β := hβ
  rw [show 9 * β ^ 2 + 12 * β + 4 = (3 * β + 2) ^ 2 by ring]; positivity

/-- `qgPersuasionSlope β` approaches `1` as `β → 0`. -/
theorem tendsto_qgPersuasionSlope_zero : Filter.Tendsto qgPersuasionSlope (𝓝 0) (𝓝 1) := by
  have hcont : ContinuousAt qgPersuasionSlope 0 := by
    simp_rw [qgPersuasionSlope_def]
    exact ContinuousAt.sub (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
      (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
  simpa [qgPersuasionSlope_apply] using hcont.tendsto

/-- `qgPersuasionSlope β` approaches `-5 / 9` as `β → ∞`. -/
theorem tendsto_qgPersuasionSlope_atTop :
    Filter.Tendsto qgPersuasionSlope Filter.atTop (𝓝 (-5 / 9)) := by
  let g : ℝ → ℝ := fun t ↦ 4 * (1 + t ^ 2) / (9 + 12 * t + 4 * t ^ 2) - 1 / (1 + t ^ 2)
  have hg : ContinuousAt g 0 := ContinuousAt.sub
    (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
    (ContinuousAt.div (by fun_prop) (by fun_prop) (by norm_num))
  have hcomp : Filter.Tendsto (fun β : ℝ ↦ g β⁻¹) Filter.atTop (𝓝 (g 0)) :=
    hg.tendsto.comp tendsto_inv_atTop_zero
  have hlim : Filter.Tendsto (fun β : ℝ ↦ g β⁻¹) Filter.atTop (𝓝 (-5 / 9)) := by
    rwa [show g 0 = -5 / 9 by dsimp only [g]; norm_num] at hcomp
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with β hβ
  have hβ0 : β ≠ 0 := hβ.ne'
  have h9 : 9 * β ^ 2 + 12 * β + 4 ≠ 0 := by
    rw [show 9 * β ^ 2 + 12 * β + 4 = (3 * β + 2) ^ 2 by ring]; positivity
  have h1p : β ^ 2 + 1 ≠ 0 := by positivity
  simp only [g, qgPersuasionSlope_apply]; field_simp

/-- When `qgPersuasionSlope β ≤ 0`, full revelation (`σ_w = 0`) minimizes `qgCostAG3`. -/
theorem qgCostAG3_zero_le {β : ℝ} (hf : qgPersuasionSlope β ≤ 0) (z₀ σ₀ σ_w : ℝ) :
    qgCostAG3 β z₀ σ₀ 0 ≤ qgCostAG3 β z₀ σ₀ σ_w := by
  simp only [qgCostAG3_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  by_cases hσ₀ : σ₀ = 0
  · subst hσ₀; simp
  · have hfrac : σ₀ ^ 4 / (σ₀ ^ 2 + σ_w ^ 2) ≤ σ₀ ^ 4 / σ₀ ^ 2 :=
      div_le_div_of_nonneg_left (by positivity) (sq_pos_iff.mpr hσ₀) (by linarith [sq_nonneg σ_w])
    linarith [mul_le_mul_of_nonpos_right hfrac hf]

/-- When `qgPersuasionSlope β < 0`, `σ₀ ≠ 0`, and `σ_w ≠ 0`, full revelation (`σ_w = 0`) strictly
improves over noisy signaling in `qgCostAG3`. -/
theorem qgCostAG3_zero_lt {β σ₀ σ_w : ℝ} (hf : qgPersuasionSlope β < 0)
    (hσ₀ : σ₀ ≠ 0) (hσ_w : σ_w ≠ 0) (z₀ : ℝ) :
    qgCostAG3 β z₀ σ₀ 0 < qgCostAG3 β z₀ σ₀ σ_w := by
  simp only [qgCostAG3_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  have hfrac : σ₀ ^ 4 / (σ₀ ^ 2 + σ_w ^ 2) < σ₀ ^ 4 / σ₀ ^ 2 :=
    div_lt_div_of_pos_left (by positivity) (sq_pos_iff.mpr hσ₀) (by linarith [sq_pos_iff.mpr hσ_w])
  linarith [mul_lt_mul_of_neg_right hfrac hf]

/-- At `σ_w = 0`, `qgCostAG3` recovers `qgOptCostAG1`. -/
theorem qgCostAG3_zero {β : ℝ} (hβ : 0 < β) (z₀ σ₀ : ℝ) :
    qgCostAG3 β z₀ σ₀ 0 = qgOptCostAG1 β z₀ σ₀ := by
  have h9 : 9 * β ^ 2 + 12 * β + 4 ≠ 0 := by
    rw [show 9 * β ^ 2 + 12 * β + 4 = (3 * β + 2) ^ 2 by ring]; positivity
  have h1 : β ^ 2 + 1 ≠ 0 := by positivity
  simp only [qgCostAG3_apply, qgPersuasionSlope_apply, qgOptCostAG2_apply, qgOptCostAG1_apply,
    ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero]
  by_cases hσ₀ : σ₀ = 0
  · subst hσ₀
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, zero_mul,
      zero_add, mul_zero, add_zero]
    field_simp; ring
  · have hσ₀2 : σ₀ ^ 2 ≠ 0 := pow_ne_zero 2 hσ₀
    field_simp; ring

/-- At `σ_w = 0`, `qgCostPG3` recovers `qgOptCostPG1`. -/
theorem qgCostPG3_zero {β : ℝ} (hβ : 0 < β) (z₀ σ₀ : ℝ) :
    qgCostPG3 β z₀ σ₀ 0 = qgOptCostPG1 β z₀ σ₀ := by
  have hden : 3 * β + 2 ≠ 0 := by linarith
  simp only [qgCostPG3_apply, qgOptCostPG1_apply, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, add_zero, mul_zero, zero_div]
  by_cases hσ₀ : σ₀ = 0
  · subst hσ₀
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, div_zero, add_zero]
    ring
  · have hσ₀2 : σ₀ ^ 2 ≠ 0 := pow_ne_zero 2 hσ₀
    field_simp

/-- When `0 < qgPersuasionSlope β` and `σ₀ ≠ 0`, `qgCostAG3 β z₀ σ₀` is strictly decreasing on
`(0, ∞)`. -/
theorem strictAntiOn_qgCostAG3 {β σ₀ : ℝ} (hf : 0 < qgPersuasionSlope β) (hσ₀ : σ₀ ≠ 0)
    (z₀ : ℝ) : StrictAntiOn (qgCostAG3 β z₀ σ₀) (Set.Ioi 0) := by
  intro x hx y hy hxy
  simp only [qgCostAG3_apply]
  have hsq : x ^ 2 < y ^ 2 := sq_lt_sq' (by linarith [Set.mem_Ioi.mp hx]) hxy
  have hfrac : σ₀ ^ 4 / (σ₀ ^ 2 + y ^ 2) < σ₀ ^ 4 / (σ₀ ^ 2 + x ^ 2) :=
    div_lt_div_of_pos_left (by positivity) (by positivity) (by linarith)
  linarith [mul_lt_mul_of_pos_right hfrac hf]

/-- When `0 < qgPersuasionSlope β` and `σ₀ ≠ 0`, every finite `σ_w` gives cost strictly above
the uninformative limit `qgOptCostAG2`. -/
theorem qgOptCostAG2_lt_qgCostAG3 {β σ₀ : ℝ} (hf : 0 < qgPersuasionSlope β) (hσ₀ : σ₀ ≠ 0)
    (z₀ σ_w : ℝ) : qgOptCostAG2 β z₀ σ₀ < qgCostAG3 β z₀ σ₀ σ_w := by
  simp only [qgCostAG3_apply]
  linarith [mul_pos (div_pos (show 0 < σ₀ ^ 4 by positivity)
    (show 0 < σ₀ ^ 2 + σ_w ^ 2 by positivity)) hf]

/-- As `σ_w → ∞`, `qgCostAG3 β z₀ σ₀ σ_w` converges to the no-revelation cost `qgOptCostAG2`. -/
theorem tendsto_qgCostAG3_atTop (β z₀ σ₀ : ℝ) :
    Filter.Tendsto (qgCostAG3 β z₀ σ₀) Filter.atTop (𝓝 (qgOptCostAG2 β z₀ σ₀)) := by
  simp_rw [qgCostAG3_def]
  have hden : Filter.Tendsto (fun σ_w : ℝ ↦ σ₀ ^ 2 + σ_w ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun σ_w ↦ le_add_of_nonneg_left (sq_nonneg σ₀))
      (tendsto_pow_atTop (by norm_num))
  have hdiv : Filter.Tendsto (fun σ_w : ℝ ↦ σ₀ ^ 4 / (σ₀ ^ 2 + σ_w ^ 2)) Filter.atTop (𝓝 0) :=
    (tendsto_const_nhds (x := σ₀ ^ 4)).div_atTop hden
  simpa using
    (hdiv.mul_const (qgPersuasionSlope β)).add (tendsto_const_nhds (x := qgOptCostAG2 β z₀ σ₀))

/-- As `σ_w → ∞`, `qgCostPG3 β z₀ σ₀ σ_w` converges to the no-revelation cost `qgOptCostPG2`. -/
theorem tendsto_qgCostPG3_atTop (β z₀ σ₀ : ℝ) :
    Filter.Tendsto (qgCostPG3 β z₀ σ₀) Filter.atTop (𝓝 (qgOptCostPG2 β z₀ σ₀)) := by
  have hden : Filter.Tendsto (fun σ_w : ℝ ↦ σ₀ ^ 2 + σ_w ^ 2) Filter.atTop Filter.atTop :=
    Filter.tendsto_atTop_mono (fun σ_w ↦ le_add_of_nonneg_left (sq_nonneg σ₀))
      (tendsto_pow_atTop (by norm_num))
  have h1 : Filter.Tendsto (fun σ_w : ℝ ↦ σ₀ ^ 4 / (σ₀ ^ 2 + σ_w ^ 2)) Filter.atTop (𝓝 0) :=
    (tendsto_const_nhds (x := σ₀ ^ 4)).div_atTop hden
  set C : ℝ := 2 * β / (3 * β + 2) -
    (β ^ 4 + β ^ 3 + 2 * β ^ 2 - 4 * β + 2) / (β ^ 4 + 2 * β ^ 2 + 1)
  have hlim : Filter.Tendsto (fun σ_w : ℝ ↦ qgOptCostPG2 β z₀ σ₀ +
      C * (σ₀ ^ 4 / (σ₀ ^ 2 + σ_w ^ 2))) Filter.atTop (𝓝 (qgOptCostPG2 β z₀ σ₀)) := by
    simpa using (tendsto_const_nhds (x := qgOptCostPG2 β z₀ σ₀)).add (h1.const_mul C)
  refine hlim.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (0 : ℝ)] with σ_w hσ_w
  have hden0 : σ₀ ^ 2 + σ_w ^ 2 ≠ 0 := by positivity
  simp only [qgCostPG3_apply, qgOptCostPG2_apply, C]
  field_simp; ring

/-! ### Game 4: Costly Gaussian Monitoring, Differential Entropy, and Comparisons -/

/-- Entropy reduction in `EReal` from `N(0, 1)` to any Gaussian with posterior variance
`σ_w^2 / (1 + σ_w^2)` equals `(1 / 2) log (1 + σ_w⁻¹ ^ 2)`. -/
theorem gaussianDiffEntropy_reduction (m : ℝ) {σ_w : ℝ} (hσ_w : 0 < σ_w) :
    InformationTheory.diffEntropy (ProbabilityTheory.gaussianReal 0 1) -
        InformationTheory.diffEntropy (ProbabilityTheory.gaussianReal m
          (NNReal.mk (σ_w ^ 2 / (1 + σ_w ^ 2)) (by positivity))) =
      (((1 / 2 : ℝ) * Real.log (1 + σ_w⁻¹ ^ 2) : ℝ) : EReal) := by
  have hv_ne : NNReal.mk (σ_w ^ 2 / (1 + σ_w ^ 2)) (by positivity) ≠ 0 :=
    ne_of_apply_ne NNReal.toReal (by dsimp; positivity)
  rw [InformationTheory.diffEntropy_gaussianReal 0 (one_ne_zero : (1 : ℝ≥0) ≠ 0),
    InformationTheory.diffEntropy_gaussianReal m hv_ne, ← EReal.coe_sub]
  congr 1
  simp only [NNReal.coe_one, mul_one, NNReal.coe_mk]
  have hpi : 0 < 2 * π * Real.exp 1 := by positivity
  rw [show (2 : ℝ)⁻¹ * Real.log (2 * π * Real.exp 1) -
      2⁻¹ * Real.log (2 * π * Real.exp 1 * (σ_w ^ 2 / (1 + σ_w ^ 2))) =
    (1 / 2 : ℝ) * (Real.log (2 * π * Real.exp 1) -
      Real.log (2 * π * Real.exp 1 * (σ_w ^ 2 / (1 + σ_w ^ 2)))) by ring,
    ← Real.log_div hpi.ne' (by positivity)]
  have harg : (2 * π * Real.exp 1) / (2 * π * Real.exp 1 * (σ_w ^ 2 / (1 + σ_w ^ 2))) =
      1 + σ_w⁻¹ ^ 2 := by
    have hσ0 : σ_w ≠ 0 := hσ_w.ne'
    have hpi0 : 2 * π * Real.exp 1 ≠ 0 := hpi.ne'
    field_simp; ring
  rw [harg]

/-- Under the `N(0, 1)` reference prior, `qgPosteriorMean 0 1 σ_w s = s / (1 + σ_w^2)`. -/
theorem qgPosteriorMean_ref (σ_w s : ℝ) : qgPosteriorMean 0 1 σ_w s = s / (1 + σ_w ^ 2) := by
  simp only [qgPosteriorMean_apply]; ring

/-- The Bayes posterior mean `s / (1 + σ_w^2)` under `N(0, 1)` differs from `σ_w^2 s / (1 + σ_w^2)`
whenever `s ≠ 0`, `0 < σ_w`, and `σ_w ≠ 1`. -/
theorem qgPosteriorMean_ref_ne_source_formula {σ_w s : ℝ} (hσ_w : 0 < σ_w) (hσ_w1 : σ_w ≠ 1)
    (hs : s ≠ 0) : s / (1 + σ_w ^ 2) ≠ σ_w ^ 2 * s / (1 + σ_w ^ 2) := by
  intro heq
  have hden : 1 + σ_w ^ 2 ≠ 0 := by positivity
  have hmul := congrArg (· * (1 + σ_w ^ 2)) heq
  rw [div_mul_cancel₀ _ hden, div_mul_cancel₀ _ hden] at hmul
  have hsq : σ_w ^ 2 = 1 := by
    rcases mul_eq_zero.mp (show (1 - σ_w ^ 2) * s = 0 by linarith) with h1 | h0
    · linarith
    · exact absurd h0 hs
  exact hσ_w1 (by nlinarith)

/-- Gaussian differential entropy `InformationTheory.diffEntropy` at posterior variance
`qgPosteriorVar 1 σ_w` is invariant to the posterior mean formula (evaluating to `⊥` at
`σ_w = 0`). -/
theorem gaussianDiffEntropy_ref_mean_invariant (σ_w s : ℝ) :
    InformationTheory.diffEntropy (ProbabilityTheory.gaussianReal (s / (1 + σ_w ^ 2))
        (NNReal.mk (qgPosteriorVar 1 σ_w) (qgPosteriorVar_nonneg 1 σ_w))) =
      InformationTheory.diffEntropy (ProbabilityTheory.gaussianReal (σ_w ^ 2 * s / (1 + σ_w ^ 2))
        (NNReal.mk (qgPosteriorVar 1 σ_w) (qgPosteriorVar_nonneg 1 σ_w))) := by
  by_cases hσ_w : σ_w = 0
  · subst hσ_w
    have hv0 : NNReal.mk (qgPosteriorVar 1 0) (qgPosteriorVar_nonneg 1 0) = 0 := by
      ext; simp [qgPosteriorVar_apply]
    rw [hv0, InformationTheory.diffEntropy_gaussianReal_zero,
      InformationTheory.diffEntropy_gaussianReal_zero]
  · have hv : NNReal.mk (qgPosteriorVar 1 σ_w) (qgPosteriorVar_nonneg 1 σ_w) ≠ 0 :=
      ne_of_apply_ne NNReal.toReal (by dsimp; rw [qgPosteriorVar_apply]; positivity)
    rw [InformationTheory.diffEntropy_gaussianReal _ hv,
      InformationTheory.diffEntropy_gaussianReal _ hv]

/-- Principal's total expected cost in the costly Gaussian monitoring game. -/
noncomputable def qgCostPG4 (β κ z₀ σ₀ σ_w : ℝ) : ℝ :=
  2 * β / (3 * β + 2) * (z₀ ^ 2 + σ₀ ^ 4 / (σ₀ ^ 2 + σ_w ^ 2)) +
    κ / 2 * Real.log (1 + (σ_w ^ 2)⁻¹) +
    (β ^ 4 + β ^ 3 + 2 * β ^ 2 - 4 * β + 2) / (β ^ 4 + 2 * β ^ 2 + 1) *
      (σ₀ ^ 2 * σ_w ^ 2 / (σ₀ ^ 2 + σ_w ^ 2))

/-- Definitional equality for `qgCostPG4`. -/
theorem qgCostPG4_def : qgCostPG4 = fun β κ z₀ σ₀ σ_w ↦
    2 * β / (3 * β + 2) * (z₀ ^ 2 + σ₀ ^ 4 / (σ₀ ^ 2 + σ_w ^ 2)) +
      κ / 2 * Real.log (1 + (σ_w ^ 2)⁻¹) +
      (β ^ 4 + β ^ 3 + 2 * β ^ 2 - 4 * β + 2) / (β ^ 4 + 2 * β ^ 2 + 1) *
        (σ₀ ^ 2 * σ_w ^ 2 / (σ₀ ^ 2 + σ_w ^ 2)) := by unfold qgCostPG4; rfl

/-- Evaluation lemma for `qgCostPG4`. -/
@[simp] theorem qgCostPG4_apply (β κ z₀ σ₀ σ_w : ℝ) :
    qgCostPG4 β κ z₀ σ₀ σ_w =
      2 * β / (3 * β + 2) * (z₀ ^ 2 + σ₀ ^ 4 / (σ₀ ^ 2 + σ_w ^ 2)) +
        κ / 2 * Real.log (1 + (σ_w ^ 2)⁻¹) +
        (β ^ 4 + β ^ 3 + 2 * β ^ 2 - 4 * β + 2) / (β ^ 4 + 2 * β ^ 2 + 1) *
          (σ₀ ^ 2 * σ_w ^ 2 / (σ₀ ^ 2 + σ_w ^ 2)) := by unfold qgCostPG4; rfl

/-- `qgCostPG4` equals the channel expectation of `qgCostP` plus `κ` times the Gaussian
differential entropy reduction measured via `InformationTheory.diffEntropy`. -/
theorem qgCostPG4_eq_integral_add_entropy_cost {β σ_w : ℝ} (hβ : 0 < β) (hσ_w : 0 < σ_w)
    (κ z₀ σ₀ m' : ℝ) :
    qgCostPG4 β κ z₀ σ₀ σ_w =
      (∫ p, qgCostP β
          (qgMeanPolicyG2 β (qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2))
            (qgBestRespG2 β (qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2)) p.1))
          (qgBestRespG2 β (qgPosteriorMean z₀ σ₀ σ_w (p.1 + p.2)) p.1)
          p.1 ∂qgChannelJoint z₀ σ₀ σ_w) +
        κ * (InformationTheory.diffEntropy (ProbabilityTheory.gaussianReal 0 1) -
          InformationTheory.diffEntropy (ProbabilityTheory.gaussianReal m'
            (NNReal.mk (qgPosteriorVar 1 σ_w) (qgPosteriorVar_nonneg 1 σ_w)))).toReal := by
  have hσ : 0 < σ₀ ^ 2 + σ_w ^ 2 := by positivity
  have hvar : NNReal.mk (qgPosteriorVar 1 σ_w) (qgPosteriorVar_nonneg 1 σ_w) =
      NNReal.mk (σ_w ^ 2 / (1 + σ_w ^ 2)) (by positivity) := by
    ext; simp [qgPosteriorVar_apply]
  rw [integral_qgCostP_G3 hβ hσ z₀, hvar, gaussianDiffEntropy_reduction m' hσ_w, EReal.toReal_coe,
    qgCostPG4_apply, qgCostPG3_apply, ← inv_pow]
  ring

/-- Value of `qgPersuasionSlope` at `β = 1`. -/
theorem qgPersuasionSlope_one : qgPersuasionSlope 1 = -9 / 50 := by
  simp only [qgPersuasionSlope_apply]; norm_num

/-- At `β = 1`, `qgPersuasionSlope 1 < 0`, so the Agent prefers full revelation. -/
theorem qgPersuasionSlope_one_lt_zero : qgPersuasionSlope 1 < 0 := by
  rw [qgPersuasionSlope_one]; norm_num

private lemma qgCostPG4_beta_one_sub (κ σ_w : ℝ) :
    qgCostPG4 1 κ 1 2 σ_w - qgOptCostPG1 1 1 2 =
      2 * σ_w ^ 2 / (5 * (4 + σ_w ^ 2)) + κ / 2 * Real.log (1 + (σ_w ^ 2)⁻¹) := by
  simp only [qgCostPG4_apply, qgOptCostPG1_apply]
  have hden : 4 + σ_w ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- At `β = 1, z₀ = 1, σ₀ = 2` and any `κ > 0`, `qgCostPG4` is uniformly bounded away from
`qgOptCostPG1 1 1 2` over all `σ_w > 0`. -/
theorem qgCostPG4_beta_one_gap {κ : ℝ} (hκ : 0 < κ) :
    ∃ δ > 0, ∀ σ_w > 0, qgOptCostPG1 1 1 2 + δ ≤ qgCostPG4 1 κ 1 2 σ_w := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  refine ⟨min (2 / 25) (κ / 2 * Real.log 2), by positivity, fun σ_w hσ_w ↦ ?_⟩
  have hdiff := qgCostPG4_beta_one_sub κ σ_w
  have hV : 0 < σ_w ^ 2 := sq_pos_of_pos hσ_w
  have hlog_nonneg : 0 ≤ κ / 2 * Real.log (1 + (σ_w ^ 2)⁻¹) :=
    mul_nonneg (by positivity) (Real.log_nonneg (le_add_of_nonneg_right (by positivity)))
  have hfrac_nonneg : 0 ≤ 2 * σ_w ^ 2 / (5 * (4 + σ_w ^ 2)) := by positivity
  by_cases hle : 1 ≤ σ_w ^ 2
  · have h1 : 2 / 25 ≤ 2 * σ_w ^ 2 / (5 * (4 + σ_w ^ 2)) := by
      rw [div_le_div_iff₀ (by norm_num) (by positivity)]; linarith
    linarith [min_le_left (2 / 25) (κ / 2 * Real.log 2)]
  · have hlog : Real.log 2 ≤ Real.log (1 + (σ_w ^ 2)⁻¹) :=
      Real.log_le_log (by norm_num) (by linarith [(one_lt_inv₀ hV).mpr (lt_of_not_ge hle)])
    have hmul : κ / 2 * Real.log 2 ≤ κ / 2 * Real.log (1 + (σ_w ^ 2)⁻¹) :=
      mul_le_mul_of_nonneg_left hlog (by positivity)
    linarith [min_le_right (2 / 25) (κ / 2 * Real.log 2)]

/-- At `β = 1, z₀ = 1, σ₀ = 2` and any `κ > 0`, the full-revelation cost is strictly below the
infimum over all costly Gaussian monitoring noises `σ_w > 0`. -/
theorem qgOptCostPG1_lt_sInf_qgCostPG4_beta_one {κ : ℝ} (hκ : 0 < κ) :
    qgOptCostPG1 1 1 2 < sInf (qgCostPG4 1 κ 1 2 '' Set.Ioi 0) := by
  obtain ⟨δ, hδ, hgap⟩ := qgCostPG4_beta_one_gap hκ
  have hne : (qgCostPG4 1 κ 1 2 '' Set.Ioi 0).Nonempty := ⟨qgCostPG4 1 κ 1 2 1, 1, by norm_num, rfl⟩
  linarith [le_csInf hne (by rintro y ⟨σ_w, hσ_w, rfl⟩; exact hgap σ_w (Set.mem_Ioi.mp hσ_w))]

/-- Value of `qgPersuasionSlope` at `β = 1 / 2`. -/
theorem qgPersuasionSlope_half : qgPersuasionSlope (1 / 2) = 51 / 245 := by
  simp only [qgPersuasionSlope_apply]; norm_num

/-- At `β = 1 / 2`, `0 < qgPersuasionSlope (1 / 2)`, so the Agent prefers no revelation. -/
theorem qgPersuasionSlope_half_pos : 0 < qgPersuasionSlope (1 / 2) := by
  rw [qgPersuasionSlope_half]; norm_num

private lemma qgCostPG4_half_sub (κ σ_w : ℝ) :
    qgCostPG4 (1 / 2) κ 1 2 σ_w - qgOptCostPG2 (1 / 2) 1 2 =
      -(432 / (175 * (4 + σ_w ^ 2))) + κ / 2 * Real.log (1 + (σ_w ^ 2)⁻¹) := by
  simp only [qgCostPG4_apply, qgOptCostPG2_apply]
  have hden : 4 + σ_w ^ 2 ≠ 0 := by positivity
  field_simp; ring

/-- At `β = 1 / 2, z₀ = 1, σ₀ = 2`, whenever `0 < κ < 864 / 175`, there exists a noise level
`σ_w > 0` strictly outperforming the no-revelation equilibrium. -/
theorem exists_qgCostPG4_lt_qgOptCostPG2_half {κ : ℝ} (hκ₀ : 0 < κ) (hκ₁ : κ < 864 / 175) :
    ∃ σ_w > 0, qgCostPG4 (1 / 2) κ 1 2 σ_w < qgOptCostPG2 (1 / 2) 1 2 := by
  let V : ℝ := 700 * κ / (864 - 175 * κ) + 1
  have hden : 0 < 864 - 175 * κ := by linarith
  have hV_pos : 0 < V := by positivity
  refine ⟨Real.sqrt V, Real.sqrt_pos.mpr hV_pos, ?_⟩
  rw [← sub_lt_zero, qgCostPG4_half_sub, Real.sq_sqrt hV_pos.le]
  have hlog : Real.log (1 + V⁻¹) ≤ V⁻¹ := by
    linarith [Real.log_le_sub_one_of_pos (x := 1 + V⁻¹) (by positivity)]
  have hmul : κ / 2 * Real.log (1 + V⁻¹) ≤ κ / 2 * V⁻¹ :=
    mul_le_mul_of_nonneg_left hlog (by positivity)
  have hstrict : κ / 2 * V⁻¹ < 432 / (175 * (4 + V)) := by
    rw [show κ / 2 * V⁻¹ = κ / (2 * V) by field_simp,
      div_lt_div_iff₀ (by positivity) (by positivity)]
    have hV_bound : 4 * 175 * κ < (864 - 175 * κ) * V := by
      dsimp only [V]; have hden0 : 864 - 175 * κ ≠ 0 := hden.ne'; field_simp; linarith
    linarith
  linarith

/-- At `β = 1 / 2, z₀ = 1, σ₀ = 2`, whenever `864 / 175 ≤ κ`, every positive noise level `σ_w`
incurs strictly higher cost than the no-revelation equilibrium. -/
theorem qgOptCostPG2_lt_qgCostPG4_half {κ σ_w : ℝ} (hκ : 864 / 175 ≤ κ) (hσ_w : 0 < σ_w) :
    qgOptCostPG2 (1 / 2) 1 2 < qgCostPG4 (1 / 2) κ 1 2 σ_w := by
  have hV : 0 < σ_w ^ 2 := sq_pos_of_pos hσ_w
  rw [← sub_pos, qgCostPG4_half_sub]
  have hlog : 1 / (1 + σ_w ^ 2) ≤ Real.log (1 + (σ_w ^ 2)⁻¹) := by
    have h := Real.one_sub_inv_le_log_of_pos (x := 1 + (σ_w ^ 2)⁻¹) (by positivity)
    have hid : 1 - (1 + (σ_w ^ 2)⁻¹)⁻¹ = 1 / (1 + σ_w ^ 2) := by
      have h1 : 1 + (σ_w ^ 2)⁻¹ ≠ 0 := by positivity
      have h2 : σ_w ^ 2 ≠ 0 := hV.ne'
      have h3 : 1 + σ_w ^ 2 ≠ 0 := by positivity
      field_simp; ring
    rwa [hid] at h
  have hlt : 1 / (4 + σ_w ^ 2) < 1 / (1 + σ_w ^ 2) :=
    div_lt_div_of_pos_left one_pos (by positivity) (by linarith)
  have h4 : 4 + σ_w ^ 2 ≠ 0 := by positivity
  have h1 : 432 / (175 * (4 + σ_w ^ 2)) < 432 / 175 * (1 / (1 + σ_w ^ 2)) := by
    rw [show 432 / (175 * (4 + σ_w ^ 2)) = 432 / 175 * (1 / (4 + σ_w ^ 2)) by field_simp]
    exact mul_lt_mul_of_pos_left hlt (by norm_num)
  have h2 : 432 / 175 * (1 / (1 + σ_w ^ 2)) ≤ κ / 2 * Real.log (1 + (σ_w ^ 2)⁻¹) :=
    mul_le_mul (by linarith) hlog (by positivity) (by positivity)
  linarith

/-- When the monitoring penalty is scaled to `κ * log₂ (1 + σ_w⁻²)` (matching the Figure 4 plot
`g4_principal4_lq.png`, vs. `(κ / 2) log (1 + σ_w⁻²)` in `arxivCDC.tex`, lines 909 and 913),
the effective coefficient at `κ = 2` is `4 / log 2 ≥ 864 / 175`, so `β = 1 / 2` lies everywhere
strictly above `qgOptCostPG2` (`σ_w > 0`). -/
theorem qgCostPG4_half_base2_kappa_two_gt {σ_w : ℝ} (hσ_w : 0 < σ_w) :
    qgOptCostPG2 (1 / 2) 1 2 < qgCostPG4 (1 / 2) (2 * 2 / Real.log 2) 1 2 σ_w := by
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hκ : 864 / 175 ≤ 2 * 2 / Real.log 2 := by
    rw [le_div_iff₀ hlog2]; linarith [Real.log_two_lt_d9]
  exact qgOptCostPG2_lt_qgCostPG4_half hκ hσ_w

end Papers.arxiv_2509_02493
