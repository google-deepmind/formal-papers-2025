module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ziyu Li, Chen Fei, Weiyin Fei, "Research on
   Optimal Control Problem Based on Reinforcement Learning under Knightian Uncertainty",
   arXiv:2506.13207v2, https://arxiv.org/abs/2506.13207v2. Original paper copyright (c) 2026 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.MeasureTheory.Measure.ProbabilityMeasure
public import Papers.arxiv_2506_13207.ExplorationEquivalence

import PaperLib.InformationTheory.Entropy.Differential
import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog

/-!
# Exploration Cost, Vanishing Exploration, and Indoor Temperature Control Verification

This module formalizes Sections V-C and V-D (Eq. `\eqref{eq:23}`, Proposition 3, Proposition 4),
together with the Appendix B/C indoor temperature LQ control model verification and Remark 2 /
Fig. 3 variance-sensitivity refutation of `arXiv:2506.13207v2`, under standard Lean axioms:

1. **Exploration cost (`explorationCost`, Proposition 3)**:
   Defines the discounted exploration cost `\mathcal{C}^{u*, \theta*}(x)` of `\eqref{eq:23}` and
   proves `\mathcal{C}^{u*, \theta*}(x) = \lambda / (2 \rho)` for all `x : ℝ` under either
   Proposition 2 statement `(a)` or `(b)`, as well as under `I ^ 2 / K < M` and
   `2 * A + C ^ 2 * σHigh ^ 2 < ρ`.
2. **Vanishing exploration (`optimalGaussianFeedbackMeasure`, Proposition 4)**:
   Bridges `optimalGaussianFeedbackPolicy` to the `ProbabilityMeasure ℝ` family
   `optimalGaussianFeedbackMeasure` and proves that under Proposition 2 `(b)` (or `(a)` for any
   `lam₀ > 0`), as `lam → 0⁺`, `optimalGaussianFeedbackMeasure` converges weakly to
   `Measure.dirac (lqOptimalPolicyMean ... x)` in `ProbabilityMeasure ℝ` (via
   `InformationTheory.tendsto_gaussianReal_add_nhdsWithin_zero`) and
   `|exploratoryLQValue ... lam x - nonExploratoryLQValue ... x| → 0`.
3. **Appendix B/C indoor temperature LQ example and Remark 2 / Fig. 3 refutation**:
   Verifies `I ^ 2 / K < M`, `2 * A + C ^ 2 * σHigh ^ 2 < ρ`, unique Proposition 2 solvability,
   Proposition 3 exploration cost, and Proposition 4 vanishing exploration across all parameter
   regimes of Appendix C (`A = -1/5`, `F = 4/5`, `C = 1/2`, `D = 6/5`, `M = 10`, `K = 2`,
   `P = 1/2`, `Q = 1/5`, `I = 3/10`), and proves that on the Fig. 3 discount sweep
   `ρ ∈ {1/10, 3/10, 4/5, 3/2}` at `σHigh = 1, lam = 3/5`, the true concave HJB policy variance
   strictly increases with `ρ` (refuting Remark 2 / Table I Mode B / Fig. 3's claimed
   `∂Var/∂ρ < 0` and reported values `0.28` vs `0.07`).

## Source correspondence

Formalizes Section V-C (`\label{eq:23}`, Proposition 3, `document.tex`, lines 774–825),
Section V-D (Proposition 4, `document.tex`, lines 826–865), Remark 2 (`document.tex`, lines
702–704), and Appendices B–C (`document.tex`, lines 1068–1294) of
`document.tex` (`arXiv:2506.13207v2`).

## Formalization Notes

* **Remark 2, Table I Mode B, and Fig. 3 (`document.tex`, lines 702–704, 1098, 1169, 1260–1271)**:
  The paper claims `∂Var/∂ρ < 0`, reporting `σ² = 0.28` at `ρ = 0.1` and `σ² = 0.07` at `ρ = 1.5`
  on Appendix C (`σHigh = 1, lam = 0.6`). For the true HJB Riccati solution `k₂(ρ) < 0`,
  `not_remark2_policyVar_decreasing_of_pos_def` proves `lqOptimalPolicyVar` strictly increases
  with `ρ` under all standing positive-definite LQ assumptions, and
  `indoorTemp_remark2_fig3_refutation` proves strict increase across `ρ ∈ {1/10, 3/10, 4/5, 3/2}`
  with `Var(1/10) < 1 / 14 < 77 / 1000 < Var(3/2)` and explicit negations of the claimed trend.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Filter Set Finset TauCeti TauCeti.Probability
open scoped NNReal ENNReal Topology

namespace Papers.arxiv_2506_13207

/-! ### 1. Exploration cost (`\eqref{eq:23}`) and Proposition 3 -/

section ExplorationCost

private lemma sigmaFinite_nnvolume_ec : SigmaFinite nnvolume :=
  ⟨⟨⟨fun n : ℕ ↦ Set.Iic (n : ℝ≥0), fun _ ↦ trivial, fun n ↦ by
    have heq : Set.Iic (n : ℝ≥0) = Set.Icc 0 (n : ℝ≥0) := by ext s; simp
    rw [heq]; exact isCompact_Icc.measure_lt_top,
    by ext s; simp [exists_nat_ge]⟩⟩⟩

/-- Exploration cost `\mathcal{C}^{u*, \theta*}(x)` of `\eqref{eq:23}` (`document.tex`, lines
779–787): `(V^{ne}(x) - V(x)) - lam * gLowerExp σLow σHigh [∫_0^∞ e^{-ρ t} ∫ θ_t(u) log θ_t(u)]`.
-/
def explorationCost (A F C D M I K P Q σLow σHigh ρ lam x : ℝ)
    (θ : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ → ℝ) : ℝ :=
  (nonExploratoryLQValue A F C D M I K P Q σLow σHigh ρ x -
    exploratoryLQValue A F C D M I K P Q σLow σHigh ρ lam x) -
    lam * gLowerExp σLow σHigh (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
      (∫ u : ℝ, θ ϑ s ω u * Real.log (θ ϑ s ω u)) ∂nnvolume)

/-- Definitional unfolding of `explorationCost`. -/
theorem explorationCost_def (A F C D M I K P Q σLow σHigh ρ lam x : ℝ)
    (θ : VolatilityProcess → ℝ≥0 → SingleWienerSpace → ℝ → ℝ) :
    explorationCost A F C D M I K P Q σLow σHigh ρ lam x θ =
      (nonExploratoryLQValue A F C D M I K P Q σLow σHigh ρ x -
        exploratoryLQValue A F C D M I K P Q σLow σHigh ρ lam x) -
        lam * gLowerExp σLow σHigh (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
          (∫ u : ℝ, θ ϑ s ω u * Real.log (θ ϑ s ω u)) ∂nnvolume) := by rfl

/-- Exact negative differential entropy integral
`∫ u, θopt ϑ s ω u * log (θopt ϑ s ω u) = -(1 / 2) * log (2 * π * e * lqOptimalPolicyVar ...)`
for the optimal open-loop randomized Gaussian control `optimalExploratoryControl`. -/
theorem integral_mul_log_optimalExploratoryControl (A F C D I Q : ℝ) {K lam α₂ : ℝ}
    (hK : 0 < K) (hlam : 0 < lam) (σHigh : ℝ) (hα₂ : α₂ ≤ 0) (α₁ x : ℝ)
    (ϑ : VolatilityProcess) (s : ℝ≥0) (ω : SingleWienerSpace) :
    ∫ u : ℝ,
        optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x ϑ s ω u *
          Real.log (optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x ϑ s ω u) =
      -(1 / 2 : ℝ) * Real.log (2 * Real.pi * Real.exp 1 * lqOptimalPolicyVar lam K D σHigh α₂) := by
  have hv := lqOptimalPolicyVar_pos hlam hK D σHigh hα₂
  have hfn : (fun u : ℝ ↦
      optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x ϑ s ω u *
        Real.log (optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x ϑ s ω u)) =
      fun u : ℝ ↦
        gaussianPDFReal (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁
            (optimalExploratoryState A F C D I Q K σHigh lam α₂ α₁ x ϑ s ω))
          ⟨lqOptimalPolicyVar lam K D σHigh α₂, hv.le⟩ u *
        Real.log (gaussianPDFReal (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁
            (optimalExploratoryState A F C D I Q K σHigh lam α₂ α₁ x ϑ s ω))
          ⟨lqOptimalPolicyVar lam K D σHigh α₂, hv.le⟩ u) := by
    ext u
    rw [optimalExploratoryControl_apply,
      optimalGaussianFeedbackPolicy_eq_gaussianPDFReal F C D I Q hK hlam σHigh hα₂]
  rw [hfn]
  exact integral_mul_log_gaussianPDFReal _ hv

/-- Lower expectation of the discounted action negative-entropy integral along
`optimalExploratoryControl` evaluates deterministically to
`-(1 / (2 * ρ)) * log (2 * π * e * lam / lqConcaveCurv K D σHigh α₂)`. -/
theorem gLowerExp_discounted_entropy_optimalExploratoryControl
    {σLow σHigh ρ K lam α₂ : ℝ} (hσ : σLow ≤ σHigh) (hρ : 0 < ρ) (hK : 0 < K) (hlam : 0 < lam)
    (hα₂ : α₂ ≤ 0) (A F C D I Q α₁ x : ℝ) :
    gLowerExp σLow σHigh (fun ϑ ω ↦ ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
        (∫ u : ℝ, optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x ϑ s ω u *
          Real.log (optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x ϑ s ω u))
          ∂nnvolume) =
      -(1 / (2 * ρ)) * Real.log (2 * Real.pi * Real.exp 1 * lam / lqConcaveCurv K D σHigh α₂) := by
  have := sigmaFinite_nnvolume_ec
  let H₀ : ℝ := -(1 / 2 : ℝ) *
    Real.log (2 * Real.pi * Real.exp 1 * lqOptimalPolicyVar lam K D σHigh α₂)
  have hinner (ϑ : VolatilityProcess) (s : ℝ≥0) (ω : SingleWienerSpace) :
      ∫ u : ℝ, optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x ϑ s ω u *
        Real.log (optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x ϑ s ω u) = H₀ :=
    integral_mul_log_optimalExploratoryControl A F C D I Q hK hlam σHigh hα₂ α₁ x ϑ s ω
  have htime (ϑ : VolatilityProcess) (ω : SingleWienerSpace) :
      (∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
          (∫ u : ℝ, optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x ϑ s ω u *
            Real.log (optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x ϑ s ω u))
            ∂nnvolume) =
        (1 / ρ) * H₀ := by
    simp_rw [hinner]
    rw [integral_mul_const, integral_exp_neg_mul_nnvolume hρ]
  have hfn : (fun (ϑ : VolatilityProcess) (ω : SingleWienerSpace) ↦
      ∫ s : ℝ≥0, Real.exp (-ρ * (s : ℝ)) *
        (∫ u : ℝ, optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x ϑ s ω u *
          Real.log (optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x ϑ s ω u))
          ∂nnvolume) =
      fun _ _ ↦ (1 / ρ) * H₀ := by
    ext ϑ ω; exact htime ϑ ω
  rw [hfn, gLowerExp_const hσ ((1 / ρ) * H₀)]
  dsimp only [H₀]
  rw [lqOptimalPolicyVar_def]
  have harg : 2 * Real.pi * Real.exp 1 * (lam / lqConcaveCurv K D σHigh α₂) =
      2 * Real.pi * Real.exp 1 * lam / lqConcaveCurv K D σHigh α₂ := by ring
  rw [harg]
  ring

/-- Proposition 3 (`document.tex`, lines 790–821) under statement `(a)` of Proposition 2:
the exploration cost `\mathcal{C}^{u*, \theta*}(x)` equals `lam / (2 * ρ)` for every initial
state `x : ℝ`, independent of all model and Knightian uncertainty parameters. -/
theorem proposition3_explorationCost_of_statementA {σLow σHigh ρ K lam : ℝ}
    (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (hρ : 0 < ρ) (hK : 0 < K) (hlam : 0 < lam)
    {A F C D M I P Q α₂ α₁ α₀ : ℝ}
    (hA : IsProp2StatementA A F C D M I K P Q σLow σHigh ρ lam α₂ α₁ α₀) (x : ℝ) :
    explorationCost A F C D M I K P Q σLow σHigh ρ lam x
        (optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x) =
      lam / (2 * ρ) := by
  have hB := (proposition2_equivalence h₀ hσ hρ hK hlam A F C D M I P Q α₂ α₁ α₀).mp hA
  obtain ⟨hα₂, hallA⟩ := isProp2StatementA_iff.mp hA
  obtain ⟨_, hallB⟩ := isProp2StatementB_iff.mp hB
  let L : ℝ := Real.log (2 * Real.pi * Real.exp 1 * lam / lqConcaveCurv K D σHigh α₂)
  have hV : exploratoryLQValue A F C D M I K P Q σLow σHigh ρ lam x =
      quadValue α₂ α₁ (α₀ + (lam / (2 * ρ)) * (L - 1)) x := (hallA x).2.2
  have hVne : nonExploratoryLQValue A F C D M I K P Q σLow σHigh ρ x =
      quadValue α₂ α₁ α₀ x := (hallB x).2.2
  have hdiff : nonExploratoryLQValue A F C D M I K P Q σLow σHigh ρ x -
      exploratoryLQValue A F C D M I K P Q σLow σHigh ρ lam x =
      -(lam / (2 * ρ)) * (L - 1) := by
    rw [hV, hVne, quadValue_def, quadValue_def]; ring
  have hent := gLowerExp_discounted_entropy_optimalExploratoryControl hσ hρ hK hlam hα₂.le
    A F C D I Q α₁ x
  rw [explorationCost_def, hdiff, hent]
  dsimp only [L]
  ring

/-- Proposition 3 (`document.tex`, lines 790–821) under statement `(b)` of Proposition 2. -/
theorem proposition3_explorationCost_of_statementB {σLow σHigh ρ K lam : ℝ}
    (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (hρ : 0 < ρ) (hK : 0 < K) (hlam : 0 < lam)
    {A F C D M I P Q α₂ α₁ α₀ : ℝ}
    (hB : IsProp2StatementB A F C D M I K P Q σLow σHigh ρ α₂ α₁ α₀) (x : ℝ) :
    explorationCost A F C D M I K P Q σLow σHigh ρ lam x
        (optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x) =
      lam / (2 * ρ) :=
  proposition3_explorationCost_of_statementA h₀ hσ hρ hK hlam
    ((proposition2_equivalence h₀ hσ hρ hK hlam A F C D M I P Q α₂ α₁ α₀).mpr hB) x

/-- Positive-definite realization of Proposition 3 when `I ^ 2 / K < M` and
`2 * A + C ^ 2 * σHigh ^ 2 < ρ`. -/
theorem proposition3_explorationCost_of_pos_def {σLow σHigh ρ K lam : ℝ}
    (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (hρ : 0 < ρ) (hK : 0 < K) (hlam : 0 < lam)
    {A F C D M I P Q : ℝ} (hMI : I ^ 2 / K < M) (hopen : 2 * A + C ^ 2 * σHigh ^ 2 < ρ) :
    ∃ α₂ α₁ α₀ : ℝ,
      IsProp2StatementA A F C D M I K P Q σLow σHigh ρ lam α₂ α₁ α₀ ∧
      IsProp2StatementB A F C D M I K P Q σLow σHigh ρ α₂ α₁ α₀ ∧
      ∀ x : ℝ, explorationCost A F C D M I K P Q σLow σHigh ρ lam x
          (optimalExploratoryControl A F C D I Q K σHigh lam α₂ α₁ x) =
        lam / (2 * ρ) := by
  obtain ⟨⟨α₂, α₁, α₀⟩, ⟨hA, hB⟩, -⟩ :=
    proposition2_of_pos_def h₀ hσ hρ hK hlam hMI hopen
  exact ⟨α₂, α₁, α₀, hA, hB, fun x ↦
    proposition3_explorationCost_of_statementA h₀ hσ hρ hK hlam hA x⟩

end ExplorationCost

/-! ### 2. Vanishing exploration (`Proposition 4`, `document.tex`, lines 828–863) -/

section VanishingExploration

/-- Canonical `ProbabilityMeasure ℝ` realization of the optimal Gaussian randomized feedback policy
`optimalGaussianFeedbackPolicy F C D I Q K σHigh lam α₂ α₁ x` on `ℝ`. -/
def optimalGaussianFeedbackMeasure (F C D I Q K σHigh lam α₂ α₁ x : ℝ) : ProbabilityMeasure ℝ :=
  (gaussianReal (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ x)
    (lqOptimalPolicyVar lam K D σHigh α₂).toNNReal).toProbabilityMeasure

/-- Definitional unfolding of `optimalGaussianFeedbackMeasure`. -/
theorem optimalGaussianFeedbackMeasure_def (F C D I Q K σHigh lam α₂ α₁ x : ℝ) :
    optimalGaussianFeedbackMeasure F C D I Q K σHigh lam α₂ α₁ x =
      (gaussianReal (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ x)
        (lqOptimalPolicyVar lam K D σHigh α₂).toNNReal).toProbabilityMeasure := by
  rfl

/-- Density-measure bridge identifying `optimalGaussianFeedbackMeasure` with
`volume.withDensity (ENNReal.ofReal ∘ optimalGaussianFeedbackPolicy ...)` when `0 < K`, `0 < lam`,
and `α₂ ≤ 0`. -/
theorem optimalGaussianFeedbackMeasure_coe_eq_withDensity (F C D I Q : ℝ) {K lam α₂ : ℝ}
    (hK : 0 < K) (hlam : 0 < lam) (σHigh : ℝ) (hα₂ : α₂ ≤ 0) (α₁ x : ℝ) :
    (optimalGaussianFeedbackMeasure F C D I Q K σHigh lam α₂ α₁ x : Measure ℝ) =
      volume.withDensity (fun u ↦
        ENNReal.ofReal (optimalGaussianFeedbackPolicy F C D I Q K σHigh lam α₂ α₁ x u)) := by
  have hv := lqOptimalPolicyVar_pos hlam hK D σHigh hα₂
  let vNN : ℝ≥0 := ⟨lqOptimalPolicyVar lam K D σHigh α₂, hv.le⟩
  have hv_ne : vNN ≠ 0 := NNReal.coe_ne_zero.mp hv.ne'
  have hv_eq : (lqOptimalPolicyVar lam K D σHigh α₂).toNNReal = vNN := by
    ext; exact Real.coe_toNNReal _ hv.le
  rw [optimalGaussianFeedbackMeasure_def, Measure.coe_toProbabilityMeasure, hv_eq,
    gaussianReal_of_var_ne_zero _ hv_ne]
  congr 1; ext u
  rw [gaussianPDF_def, optimalGaussianFeedbackPolicy_eq_gaussianPDFReal F C D I Q hK hlam σHigh hα₂]

/-- Integration against `optimalGaussianFeedbackMeasure` coincides with Lebesgue integration against
the feedback density `optimalGaussianFeedbackPolicy` when `0 < K`, `0 < lam`, and `α₂ ≤ 0`. -/
theorem integral_optimalGaussianFeedbackMeasure (F C D I Q : ℝ) {K lam α₂ : ℝ}
    (hK : 0 < K) (hlam : 0 < lam) (σHigh : ℝ) (hα₂ : α₂ ≤ 0) (α₁ x : ℝ) (f : ℝ → ℝ) :
    ∫ u, f u ∂(optimalGaussianFeedbackMeasure F C D I Q K σHigh lam α₂ α₁ x : Measure ℝ) =
      ∫ u, optimalGaussianFeedbackPolicy F C D I Q K σHigh lam α₂ α₁ x u * f u := by
  have hv := lqOptimalPolicyVar_pos hlam hK D σHigh hα₂
  let vNN : ℝ≥0 := ⟨lqOptimalPolicyVar lam K D σHigh α₂, hv.le⟩
  have hv_ne : vNN ≠ 0 := NNReal.coe_ne_zero.mp hv.ne'
  have hv_eq : (lqOptimalPolicyVar lam K D σHigh α₂).toNNReal = vNN := by
    ext; exact Real.coe_toNNReal _ hv.le
  rw [optimalGaussianFeedbackMeasure_def, Measure.coe_toProbabilityMeasure, hv_eq,
    integral_gaussianReal_eq_integral_smul hv_ne]
  congr 1 with u
  rw [optimalGaussianFeedbackPolicy_eq_gaussianPDFReal F C D I Q hK hlam σHigh hα₂, smul_eq_mul]

/-- Weak convergence `optimalGaussianFeedbackMeasure ... lam → δ_{u*(x)}` in `ProbabilityMeasure ℝ`
as `lam → 0⁺`, whenever `0 < K` and `α₂ ≤ 0`. -/
theorem tendsto_optimalGaussianFeedbackMeasure_nhdsWithin_zero (F C D I Q : ℝ) {K α₂ : ℝ}
    (hK : 0 < K) (σHigh : ℝ) (hα₂ : α₂ ≤ 0) (α₁ x : ℝ) :
    Tendsto (fun lam : ℝ ↦ optimalGaussianFeedbackMeasure F C D I Q K σHigh lam α₂ α₁ x)
      (𝓝[>] 0)
      (𝓝 (Measure.dirac (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ x)).toProbabilityMeasure) := by
  let S := lqConcaveCurv K D σHigh α₂
  have hS : 0 < S := lqConcaveCurv_pos_of_nonpos hK D σHigh hα₂
  let m := lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ x
  have hdir : (gaussianReal m (0 : ℝ).toNNReal).toProbabilityMeasure =
      (Measure.dirac m).toProbabilityMeasure := by
    simp [Real.toNNReal_zero, gaussianReal_zero_var]
  have hg_base := InformationTheory.tendsto_gaussianReal_add_nhdsWithin_zero m le_rfl
  rw [hdir] at hg_base
  have hdiv : Tendsto (fun lam : ℝ ↦ lam / S) (𝓝[>] 0) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_of_tendsto_nhds_of_eventually_within _ ?_ ?_
    · have hc : Continuous (fun lam : ℝ ↦ lam / S) := continuous_id.div_const S
      have hc0 : Tendsto (fun lam : ℝ ↦ lam / S) (𝓝 0) (𝓝 ((0 : ℝ) / S)) :=
        hc.continuousAt.tendsto
      rw [zero_div] at hc0
      exact hc0.mono_left nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
      exact div_pos hlam hS
  have hcomp := hg_base.comp hdiv
  refine hcomp.congr fun lam ↦ ?_
  dsimp only [Function.comp_apply]
  have hv_eq : (0 + lam / S).toNNReal = (lqOptimalPolicyVar lam K D σHigh α₂).toNNReal := by
    rw [zero_add, lqOptimalPolicyVar_def]
  rw [optimalGaussianFeedbackMeasure_def, hv_eq]

/-- Proposition 4 (`document.tex`, lines 828–863) under statement `(b)` of Proposition 2:
for every initial state `x : ℝ`, as `lam → 0⁺`,
(1) `optimalGaussianFeedbackMeasure ... lam ... x → δ_{u*(x)}` weakly in `ProbabilityMeasure ℝ`,
(2) for every bounded continuous test function `f : ℝ →ᵇ ℝ`,
    `∫ u, θ*(u; x) * f u → f (u*(x))`, and
(3) `|exploratoryLQValue ... lam x - nonExploratoryLQValue ... x| → 0`. -/
theorem proposition4_vanishing_exploration_of_statementB {σLow σHigh ρ K : ℝ}
    (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (hρ : 0 < ρ) (hK : 0 < K)
    {A F C D M I P Q α₂ α₁ α₀ : ℝ}
    (hB : IsProp2StatementB A F C D M I K P Q σLow σHigh ρ α₂ α₁ α₀) (x : ℝ) :
    Tendsto (fun lam : ℝ ↦ optimalGaussianFeedbackMeasure F C D I Q K σHigh lam α₂ α₁ x)
        (𝓝[>] 0)
        (𝓝 (Measure.dirac (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ x)).toProbabilityMeasure) ∧
      (∀ f : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun lam : ℝ ↦
            ∫ u, optimalGaussianFeedbackPolicy F C D I Q K σHigh lam α₂ α₁ x u * f u)
          (𝓝[>] 0) (𝓝 (f (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ x)))) ∧
      Tendsto (fun lam : ℝ ↦
          |exploratoryLQValue A F C D M I K P Q σLow σHigh ρ lam x -
            nonExploratoryLQValue A F C D M I K P Q σLow σHigh ρ x|)
        (𝓝[>] 0) (𝓝 0) := by
  have hα₂ : α₂ < 0 := (isProp2StatementB_iff.mp hB).1
  have hweak := tendsto_optimalGaussianFeedbackMeasure_nhdsWithin_zero F C D I Q hK σHigh
    hα₂.le α₁ x
  refine ⟨hweak, fun f ↦ ?_, ?_⟩
  · have hf := (ProbabilityMeasure.tendsto_iff_forall_integral_tendsto.mp hweak) f
    have hdir : ∫ u, f u ∂((Measure.dirac
        (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ x)).toProbabilityMeasure : Measure ℝ) =
        f (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ x) := by
      rw [Measure.coe_toProbabilityMeasure, integral_dirac' _ _ f.continuous.stronglyMeasurable]
    rw [hdir] at hf
    refine hf.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    exact integral_optimalGaussianFeedbackMeasure F C D I Q hK hlam σHigh hα₂.le α₁ x f
  · let S := lqConcaveCurv K D σHigh α₂
    have hS : 0 < S := lqConcaveCurv_pos hK D σHigh hα₂
    let c : ℝ := 2 * Real.pi * Real.exp 1 / S
    have hc : 0 < c := by positivity
    have hlim_ml : Tendsto (fun lam : ℝ ↦ lam * Real.log lam) (𝓝[>] 0) (𝓝 0) := by
      have hc0 := Real.continuous_mul_log.continuousAt (x := (0 : ℝ))
      simpa [zero_mul] using hc0.tendsto.mono_left nhdsWithin_le_nhds
    have hlim_lin : Tendsto (fun lam : ℝ ↦
        (2 * ρ)⁻¹ * (lam * Real.log lam) + ((Real.log c - 1) / (2 * ρ)) * lam)
        (𝓝[>] 0) (𝓝 0) := by
      have hl1 := hlim_ml.const_mul (2 * ρ)⁻¹
      have hid0 : Tendsto (fun lam : ℝ ↦ lam) (𝓝 (0 : ℝ)) (𝓝 (0 : ℝ)) :=
        continuous_id.continuousAt.tendsto
      have hl2 := (hid0.mono_left (nhdsWithin_le_nhds (s := Set.Ioi (0 : ℝ)))).const_mul
        ((Real.log c - 1) / (2 * ρ))
      simpa only [mul_zero, add_zero] using hl1.add hl2
    have hlim_abs := hlim_lin.abs
    rw [abs_zero] at hlim_abs
    refine hlim_abs.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with lam (hlam : 0 < lam)
    have hA := (proposition2_equivalence h₀ hσ hρ hK hlam A F C D M I P Q α₂ α₁ α₀).mpr hB
    have hV : exploratoryLQValue A F C D M I K P Q σLow σHigh ρ lam x =
        quadValue α₂ α₁ (α₀ + (lam / (2 * ρ)) *
          (Real.log (2 * Real.pi * Real.exp 1 * lam / S) - 1)) x :=
      ((isProp2StatementA_iff.mp hA).2 x).2.2
    have hVne : nonExploratoryLQValue A F C D M I K P Q σLow σHigh ρ x =
        quadValue α₂ α₁ α₀ x :=
      ((isProp2StatementB_iff.mp hB).2 x).2.2
    have hlog : Real.log (2 * Real.pi * Real.exp 1 * lam / S) = Real.log c + Real.log lam := by
      have harg : 2 * Real.pi * Real.exp 1 * lam / S = c * lam := by dsimp only [c]; ring
      rw [harg, Real.log_mul hc.ne' hlam.ne']
    have hdiff : exploratoryLQValue A F C D M I K P Q σLow σHigh ρ lam x -
        nonExploratoryLQValue A F C D M I K P Q σLow σHigh ρ x =
        (2 * ρ)⁻¹ * (lam * Real.log lam) + ((Real.log c - 1) / (2 * ρ)) * lam := by
      rw [hV, hVne, quadValue_def, quadValue_def, hlog]
      field_simp [hρ.ne']; ring
    rw [hdiff]

/-- Proposition 4 (`document.tex`, lines 828–863) under statement `(a)` of Proposition 2 at any
fixed positive exploration weight `lam₀ > 0`. -/
theorem proposition4_vanishing_exploration_of_statementA {σLow σHigh ρ K lam₀ : ℝ}
    (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (hρ : 0 < ρ) (hK : 0 < K) (hlam₀ : 0 < lam₀)
    {A F C D M I P Q α₂ α₁ α₀ : ℝ}
    (hA : IsProp2StatementA A F C D M I K P Q σLow σHigh ρ lam₀ α₂ α₁ α₀) (x : ℝ) :
    Tendsto (fun lam : ℝ ↦ optimalGaussianFeedbackMeasure F C D I Q K σHigh lam α₂ α₁ x)
        (𝓝[>] 0)
        (𝓝 (Measure.dirac (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ x)).toProbabilityMeasure) ∧
      (∀ f : BoundedContinuousFunction ℝ ℝ,
        Tendsto (fun lam : ℝ ↦
            ∫ u, optimalGaussianFeedbackPolicy F C D I Q K σHigh lam α₂ α₁ x u * f u)
          (𝓝[>] 0) (𝓝 (f (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ x)))) ∧
      Tendsto (fun lam : ℝ ↦
          |exploratoryLQValue A F C D M I K P Q σLow σHigh ρ lam x -
            nonExploratoryLQValue A F C D M I K P Q σLow σHigh ρ x|)
        (𝓝[>] 0) (𝓝 0) :=
  proposition4_vanishing_exploration_of_statementB h₀ hσ hρ hK
    ((proposition2_equivalence h₀ hσ hρ hK hlam₀ A F C D M I P Q α₂ α₁ α₀).mp hA) x

/-- Positive-definite realization of Proposition 4 when `I ^ 2 / K < M` and
`2 * A + C ^ 2 * σHigh ^ 2 < ρ`. -/
theorem proposition4_vanishing_exploration_of_pos_def {σLow σHigh ρ K : ℝ}
    (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (hρ : 0 < ρ) (hK : 0 < K)
    {A F C D M I P Q : ℝ} (hMI : I ^ 2 / K < M) (hopen : 2 * A + C ^ 2 * σHigh ^ 2 < ρ) :
    ∃ α₂ α₁ α₀ : ℝ,
      IsProp2StatementB A F C D M I K P Q σLow σHigh ρ α₂ α₁ α₀ ∧
      ∀ x : ℝ,
        Tendsto (fun lam : ℝ ↦ optimalGaussianFeedbackMeasure F C D I Q K σHigh lam α₂ α₁ x)
            (𝓝[>] 0)
            (𝓝 (Measure.dirac
              (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ x)).toProbabilityMeasure) ∧
          (∀ f : BoundedContinuousFunction ℝ ℝ,
            Tendsto (fun lam : ℝ ↦
                ∫ u, optimalGaussianFeedbackPolicy F C D I Q K σHigh lam α₂ α₁ x u * f u)
              (𝓝[>] 0) (𝓝 (f (lqOptimalPolicyMean F C D I Q K σHigh α₂ α₁ x)))) ∧
          Tendsto (fun lam : ℝ ↦
              |exploratoryLQValue A F C D M I K P Q σLow σHigh ρ lam x -
                nonExploratoryLQValue A F C D M I K P Q σLow σHigh ρ x|)
            (𝓝[>] 0) (𝓝 0) := by
  obtain ⟨⟨α₂, α₁, α₀⟩, ⟨-, hB⟩, -⟩ :=
    proposition2_of_pos_def h₀ hσ hρ hK one_pos hMI hopen
  exact ⟨α₂, α₁, α₀, hB, fun x ↦
    proposition4_vanishing_exploration_of_statementB h₀ hσ hρ hK hB x⟩

end VanishingExploration

/-! ### 3. Appendix B/C indoor temperature LQ system verification and Remark 2 refutation -/

section IndoorTemperatureVerification

/-- Appendix C Table IV positive-definiteness and open-loop discount-dominance verification across
all simulated Knightian upper volatility bounds `σHigh ∈ [0, 1]` and discount rates `1 / 10 ≤ ρ`
(covering Figs. 1–5 with `A = -1/5`, `F = 4/5`, `C = 1/2`, `D = 6/5`, `M = 10`, `I = 3/10`,
`K = 2`, `P = 1/2`, `Q = 1/5`). -/
theorem indoorTemp_pos_def_and_open {σHigh ρ : ℝ} (hσ₀ : 0 ≤ σHigh) (hσ₁ : σHigh ≤ 1)
    (hρ : 1 / 10 ≤ ρ) :
    (0 : ℝ) < 2 ∧
      (3 / 10 : ℝ) ^ 2 / 2 < 10 ∧
      2 * (-1 / 5 : ℝ) + (1 / 2 : ℝ) ^ 2 * σHigh ^ 2 < ρ := by
  have hsq : σHigh ^ 2 ≤ 1 := by nlinarith
  exact ⟨by norm_num, by norm_num, by linarith⟩

/-- Complete theoretical well-posedness of the Appendix C indoor temperature LQ control system
(`A = -1/5, F = 4/5, C = 1/2, D = 6/5, M = 10, I = 3/10, K = 2, P = 1/2, Q = 1/5`) across all
`0 ≤ σLow ≤ σHigh ≤ 1`, `1 / 10 ≤ ρ`, and `0 < lam`: existence & uniqueness of Proposition 2 `(a)`
and `(b)` solutions, Proposition 3 exploration cost `lam / (2 * ρ)`, and Proposition 4 vanishing
exploration. -/
theorem indoorTemp_well_posed_all_figs {σLow σHigh ρ lam : ℝ}
    (h₀ : 0 ≤ σLow) (hσ : σLow ≤ σHigh) (hσ₁ : σHigh ≤ 1) (hρ : 1 / 10 ≤ ρ) (hlam : 0 < lam) :
    let A : ℝ := -1 / 5; let F : ℝ := 4 / 5; let C : ℝ := 1 / 2; let D : ℝ := 6 / 5
    let M : ℝ := 10; let I : ℝ := 3 / 10; let K : ℝ := 2; let P : ℝ := 1 / 2; let Q : ℝ := 1 / 5
    ∃! p : ℝ × ℝ × ℝ,
      IsProp2StatementA A F C D M I K P Q σLow σHigh ρ lam p.1 p.2.1 p.2.2 ∧
      IsProp2StatementB A F C D M I K P Q σLow σHigh ρ p.1 p.2.1 p.2.2 ∧
      (∀ x : ℝ, explorationCost A F C D M I K P Q σLow σHigh ρ lam x
          (optimalExploratoryControl A F C D I Q K σHigh lam p.1 p.2.1 x) =
        lam / (2 * ρ)) ∧
      (∀ x : ℝ,
        Tendsto (fun l : ℝ ↦ optimalGaussianFeedbackMeasure F C D I Q K σHigh l p.1 p.2.1 x)
            (𝓝[>] 0)
            (𝓝 (Measure.dirac
              (lqOptimalPolicyMean F C D I Q K σHigh p.1 p.2.1 x)).toProbabilityMeasure) ∧
          (∀ f : BoundedContinuousFunction ℝ ℝ,
            Tendsto (fun l : ℝ ↦
                ∫ u, optimalGaussianFeedbackPolicy F C D I Q K σHigh l p.1 p.2.1 x u * f u)
              (𝓝[>] 0) (𝓝 (f (lqOptimalPolicyMean F C D I Q K σHigh p.1 p.2.1 x)))) ∧
          Tendsto (fun l : ℝ ↦
              |exploratoryLQValue A F C D M I K P Q σLow σHigh ρ l x -
                nonExploratoryLQValue A F C D M I K P Q σLow σHigh ρ x|)
            (𝓝[>] 0) (𝓝 0)) := by
  dsimp only
  obtain ⟨hK, hMI, hopen⟩ := indoorTemp_pos_def_and_open (h₀.trans hσ) hσ₁ hρ
  have hρ_pos : 0 < ρ := lt_of_lt_of_le (by norm_num) hρ
  obtain ⟨⟨α₂, α₁, α₀⟩, ⟨hA, hB⟩, huniq⟩ :=
    proposition2_of_pos_def h₀ hσ hρ_pos hK hlam hMI hopen
  refine ⟨(α₂, α₁, α₀), ⟨hA, hB, fun x ↦
      proposition3_explorationCost_of_statementA h₀ hσ hρ_pos hK hlam hA x,
      fun x ↦ proposition4_vanishing_exploration_of_statementB h₀ hσ hρ_pos hK hB x⟩, ?_⟩
  rintro ⟨a₂, a₁, a₀⟩ ⟨haA, haB, -⟩
  exact huniq (a₂, a₁, a₀) ⟨haA, haB⟩

private lemma indoorTemp_riccati_bracket {ρ a b : ℝ} (hab : a < b) (hb : b ≤ 0)
    (hfa : 0 < (a * (4 / 5 + (1 / 2) * (6 / 5) * 1 ^ 2) - 3 / 10) ^ 2 /
        lqConcaveCurv 2 (6 / 5) 1 a + ((1 / 2) ^ 2 * 1 ^ 2 + 2 * (-1 / 5)) * a - 10 - ρ * a)
    (hfb : (b * (4 / 5 + (1 / 2) * (6 / 5) * 1 ^ 2) - 3 / 10) ^ 2 /
        lqConcaveCurv 2 (6 / 5) 1 b + ((1 / 2) ^ 2 * 1 ^ 2 + 2 * (-1 / 5)) * b - 10 - ρ * b < 0) :
    ∀ {k₂ : ℝ}, k₂ < 0 →
      ρ * k₂ = (k₂ * (4 / 5 + (1 / 2) * (6 / 5) * 1 ^ 2) - 3 / 10) ^ 2 /
          lqConcaveCurv 2 (6 / 5) 1 k₂ + ((1 / 2) ^ 2 * 1 ^ 2 + 2 * (-1 / 5)) * k₂ - 10 →
      a < k₂ ∧ k₂ < b := by
  intro k₂ hk₂ hric
  let f : ℝ → ℝ := fun k ↦
    (k * (4 / 5 + (1 / 2) * (6 / 5) * 1 ^ 2) - 3 / 10) ^ 2 / lqConcaveCurv 2 (6 / 5) 1 k +
      ((1 / 2) ^ 2 * 1 ^ 2 + 2 * (-1 / 5)) * k - 10 - ρ * k
  have hf_cont : ContinuousOn f (Set.Icc a b) := by
    have hnum : Continuous (fun k : ℝ ↦
        (k * (4 / 5 + (1 / 2) * (6 / 5) * 1 ^ 2) - 3 / 10) ^ 2) := by fun_prop
    have hden : Continuous (fun k : ℝ ↦ lqConcaveCurv 2 (6 / 5) 1 k) := by
      rw [funext (lqConcaveCurv_def 2 (6 / 5) 1)]
      fun_prop
    have hlin : Continuous (fun k : ℝ ↦
        ((1 / 2) ^ 2 * 1 ^ 2 + 2 * (-1 / 5)) * k - 10 - ρ * k) := by fun_prop
    have hdiv : ContinuousOn
        (fun k : ℝ ↦ (k * (4 / 5 + (1 / 2) * (6 / 5) * 1 ^ 2) - 3 / 10) ^ 2 /
          lqConcaveCurv 2 (6 / 5) 1 k) (Set.Icc a b) :=
      hnum.continuousOn.div hden.continuousOn fun k hk ↦
        (lqConcaveCurv_pos_of_nonpos two_pos (6 / 5) 1 (hk.2.trans hb)).ne'
    exact (hdiv.add hlin.continuousOn).congr fun k _ ↦ by dsimp only [Pi.add_apply, f]; ring
  obtain ⟨k', hk'_mem, hfk'⟩ := intermediate_value_Icc' hab.le hf_cont ⟨hfb.le, hfa.le⟩
  have hk'_ne_a : k' ≠ a := fun h ↦ by rw [h] at hfk'; exact hfa.ne' hfk'
  have hk'_ne_b : k' ≠ b := fun h ↦ by rw [h] at hfk'; exact hfb.ne hfk'
  have hk'_lt : k' < 0 := lt_of_lt_of_le (lt_of_le_of_ne hk'_mem.2 hk'_ne_b) hb
  have hric' : ρ * k' =
      (k' * (4 / 5 + (1 / 2) * (6 / 5) * 1 ^ 2) - 3 / 10) ^ 2 / lqConcaveCurv 2 (6 / 5) 1 k' +
        ((1 / 2) ^ 2 * 1 ^ 2 + 2 * (-1 / 5)) * k' - 10 := by
    dsimp only [f] at hfk'; linarith
  have hMI : (3 / 10 : ℝ) ^ 2 / 2 < 10 := by norm_num
  have huniq := concave_riccati_root_unique (-1 / 5) (4 / 5) (1 / 2) (6 / 5) 10 (3 / 10)
    two_pos hMI 1 ρ hk₂ hk'_lt hric hric'
  rw [huniq]
  exact ⟨lt_of_le_of_ne hk'_mem.1 hk'_ne_a.symm, lt_of_le_of_ne hk'_mem.2 hk'_ne_b⟩

/-- General refutation of Remark 2, Table I Mode B, and Table III (`document.tex`, lines
702–704, 1098, 1169): under all standing positive-definite LQ hypotheses (`0 < σLow ≤ σHigh`,
`0 < ρ₁ < ρ₂`, `0 < K`, `0 < lam`, `D ≠ 0`, `I ^ 2 / K < M`, and `2 * A + C ^ 2 * σHigh ^ 2 < ρ₁`),
the unique concave Proposition 2 exploratory HJB solutions satisfy `Var(ρ₁) < Var(ρ₂)`, refuting
`∂Var/∂ρ < 0` and `Var(ρ₂) ≤ Var(ρ₁)`. -/
theorem not_remark2_policyVar_decreasing_of_pos_def
    {σLow σHigh ρ₁ ρ₂ K lam D : ℝ} (h₀ : 0 < σLow) (hσ : σLow ≤ σHigh)
    (hρ₁ : 0 < ρ₁) (hρ₁₂ : ρ₁ < ρ₂) (hK : 0 < K) (hlam : 0 < lam) (hD : D ≠ 0)
    {A F C M I P Q : ℝ} (hMI : I ^ 2 / K < M) (hopen : 2 * A + C ^ 2 * σHigh ^ 2 < ρ₁) :
    ∃ k₂₁ k₂₂ α₁₁ α₁₂ α₀₁ α₀₂ : ℝ,
      IsProp2StatementA A F C D M I K P Q σLow σHigh ρ₁ lam k₂₁ α₁₁ α₀₁ ∧
      IsProp2StatementA A F C D M I K P Q σLow σHigh ρ₂ lam k₂₂ α₁₂ α₀₂ ∧
      lqOptimalPolicyVar lam K D σHigh k₂₁ < lqOptimalPolicyVar lam K D σHigh k₂₂ ∧
      ¬ (lqOptimalPolicyVar lam K D σHigh k₂₂ ≤ lqOptimalPolicyVar lam K D σHigh k₂₁) := by
  have hρ₂ : 0 < ρ₂ := hρ₁.trans hρ₁₂
  have hopen₂ : 2 * A + C ^ 2 * σHigh ^ 2 < ρ₂ := hopen.trans hρ₁₂
  have hσ_ne : σHigh ≠ 0 := (h₀.trans_le hσ).ne'
  obtain ⟨⟨k₂₁, α₁₁, α₀₁⟩, ⟨hA₁, -⟩, -⟩ :=
    proposition2_of_pos_def h₀.le hσ hρ₁ hK hlam hMI hopen
  obtain ⟨⟨k₂₂, α₁₂, α₀₂⟩, ⟨hA₂, -⟩, -⟩ :=
    proposition2_of_pos_def h₀.le hσ hρ₂ hK hlam hMI hopen₂
  obtain ⟨hr1, -⟩ :=
    (isProp2StatementA_iff_root_and_dom h₀.le hσ hρ₁ hK hlam A F C D M I P Q
      k₂₁ α₁₁ α₀₁).mp hA₁
  obtain ⟨hr2, -⟩ :=
    (isProp2StatementA_iff_root_and_dom h₀.le hσ hρ₂ hK hlam A F C D M I P Q
      k₂₂ α₁₂ α₀₂).mp hA₂
  obtain ⟨hk1, hric1, -, -⟩ := isExploratoryLQHJBRoot_iff.mp hr1
  obtain ⟨hk2, hric2, -, -⟩ := isExploratoryLQHJBRoot_iff.mp hr2
  have hlt := lqOptimalPolicyVar_strictMono_ρ A F C hD M I hK hMI hσ_ne hlam hρ₁₂
    hk1 hk2 hric1 hric2
  exact ⟨k₂₁, k₂₂, α₁₁, α₁₂, α₀₁, α₀₂, hA₁, hA₂, hlt, not_le_of_gt hlt⟩

/-- Concrete refutation of Remark 2, Table I Mode B, and Fig. 3 (`document.tex`, lines 702–704,
1098, 1169, 1260–1271) on the exact Appendix C parameters at `σHigh = 1` and `lam = 3 / 5`:
along the Fig. 3 discount sweep `ρ₁ = 1/10 < ρ₂ = 3/10 < ρ₃ = 4/5 < ρ₄ = 3/2`, the true
stabilizing concave HJB policy variance `lqOptimalPolicyVar` is strictly increasing rather than
decreasing, satisfies `Var(1/10) < 1 / 14 < 77 / 1000 < Var(3/2)`, and explicitly refutes
`Var(3/2) ≤ Var(1/10)` and the reported pair `(0.28, 0.07)`. -/
theorem indoorTemp_remark2_fig3_refutation {σLow : ℝ} (h₀ : 0 ≤ σLow) (hσ : σLow ≤ 1) :
    let A : ℝ := -1 / 5; let F : ℝ := 4 / 5; let C : ℝ := 1 / 2; let D : ℝ := 6 / 5
    let M : ℝ := 10; let I : ℝ := 3 / 10; let K : ℝ := 2; let P : ℝ := 1 / 2; let Q : ℝ := 1 / 5
    let σHigh : ℝ := 1; let lam : ℝ := 3 / 5
    ∃ k₂₁ k₂₂ k₂₃ k₂₄ α₁₁ α₁₂ α₁₃ α₁₄ α₀₁ α₀₂ α₀₃ α₀₄ : ℝ,
      IsProp2StatementA A F C D M I K P Q σLow σHigh (1 / 10) lam k₂₁ α₁₁ α₀₁ ∧
      IsProp2StatementA A F C D M I K P Q σLow σHigh (3 / 10) lam k₂₂ α₁₂ α₀₂ ∧
      IsProp2StatementA A F C D M I K P Q σLow σHigh (4 / 5) lam k₂₃ α₁₃ α₀₃ ∧
      IsProp2StatementA A F C D M I K P Q σLow σHigh (3 / 2) lam k₂₄ α₁₄ α₀₄ ∧
      lqOptimalPolicyVar lam K D σHigh k₂₁ < lqOptimalPolicyVar lam K D σHigh k₂₂ ∧
      lqOptimalPolicyVar lam K D σHigh k₂₂ < lqOptimalPolicyVar lam K D σHigh k₂₃ ∧
      lqOptimalPolicyVar lam K D σHigh k₂₃ < lqOptimalPolicyVar lam K D σHigh k₂₄ ∧
      lqOptimalPolicyVar lam K D σHigh k₂₁ < 1 / 14 ∧
      (77 / 1000 : ℝ) < lqOptimalPolicyVar lam K D σHigh k₂₄ ∧
      ¬ (lqOptimalPolicyVar lam K D σHigh k₂₄ < lqOptimalPolicyVar lam K D σHigh k₂₁) ∧
      ¬ (lqOptimalPolicyVar lam K D σHigh k₂₄ ≤ lqOptimalPolicyVar lam K D σHigh k₂₁) ∧
      ¬ (lqOptimalPolicyVar lam K D σHigh k₂₁ = 28 / 100 ∧
        lqOptimalPolicyVar lam K D σHigh k₂₄ = 7 / 100) := by
  dsimp only
  let A : ℝ := -1 / 5; let F : ℝ := 4 / 5; let C : ℝ := 1 / 2; let D : ℝ := 6 / 5
  let M : ℝ := 10; let I : ℝ := 3 / 10; let K : ℝ := 2; let P : ℝ := 1 / 2; let Q : ℝ := 1 / 5
  let σHigh : ℝ := 1; let lam : ℝ := 3 / 5
  have hK : (0 : ℝ) < K := by norm_num [K]
  have hMI : I ^ 2 / K < M := by norm_num [I, K, M]
  have hlam : (0 : ℝ) < lam := by norm_num [lam]
  have hopen1 : 2 * A + C ^ 2 * σHigh ^ 2 < (1 / 10 : ℝ) := by norm_num [A, C, σHigh]
  have hopen2 : 2 * A + C ^ 2 * σHigh ^ 2 < (3 / 10 : ℝ) := by norm_num [A, C, σHigh]
  have hopen3 : 2 * A + C ^ 2 * σHigh ^ 2 < (4 / 5 : ℝ) := by norm_num [A, C, σHigh]
  have hopen4 : 2 * A + C ^ 2 * σHigh ^ 2 < (3 / 2 : ℝ) := by norm_num [A, C, σHigh]
  obtain ⟨⟨k₂₁, α₁₁, α₀₁⟩, ⟨hA₁, -⟩, -⟩ :=
    proposition2_of_pos_def h₀ hσ (by norm_num) hK hlam hMI hopen1
  obtain ⟨⟨k₂₂, α₁₂, α₀₂⟩, ⟨hA₂, -⟩, -⟩ :=
    proposition2_of_pos_def h₀ hσ (by norm_num) hK hlam hMI hopen2
  obtain ⟨⟨k₂₃, α₁₃, α₀₃⟩, ⟨hA₃, -⟩, -⟩ :=
    proposition2_of_pos_def h₀ hσ (by norm_num) hK hlam hMI hopen3
  obtain ⟨⟨k₂₄, α₁₄, α₀₄⟩, ⟨hA₄, -⟩, -⟩ :=
    proposition2_of_pos_def h₀ hσ (by norm_num) hK hlam hMI hopen4
  obtain ⟨hr1, -⟩ :=
    (isProp2StatementA_iff_root_and_dom h₀ hσ (by norm_num) hK hlam A F C D M I P Q
      k₂₁ α₁₁ α₀₁).mp hA₁
  obtain ⟨hr2, -⟩ :=
    (isProp2StatementA_iff_root_and_dom h₀ hσ (by norm_num) hK hlam A F C D M I P Q
      k₂₂ α₁₂ α₀₂).mp hA₂
  obtain ⟨hr3, -⟩ :=
    (isProp2StatementA_iff_root_and_dom h₀ hσ (by norm_num) hK hlam A F C D M I P Q
      k₂₃ α₁₃ α₀₃).mp hA₃
  obtain ⟨hr4, -⟩ :=
    (isProp2StatementA_iff_root_and_dom h₀ hσ (by norm_num) hK hlam A F C D M I P Q
      k₂₄ α₁₄ α₀₄).mp hA₄
  obtain ⟨hk1, hric1, -, -⟩ := isExploratoryLQHJBRoot_iff.mp hr1
  obtain ⟨hk2, hric2, -, -⟩ := isExploratoryLQHJBRoot_iff.mp hr2
  obtain ⟨hk3, hric3, -, -⟩ := isExploratoryLQHJBRoot_iff.mp hr3
  obtain ⟨hk4, hric4, -, -⟩ := isExploratoryLQHJBRoot_iff.mp hr4
  have hm12 := lqOptimalPolicyVar_strictMono_ρ A F C (by norm_num [D]) M I hK hMI
    (by norm_num [σHigh]) hlam (by norm_num : (1 / 10 : ℝ) < 3 / 10) hk1 hk2 hric1 hric2
  have hm23 := lqOptimalPolicyVar_strictMono_ρ A F C (by norm_num [D]) M I hK hMI
    (by norm_num [σHigh]) hlam (by norm_num : (3 / 10 : ℝ) < 4 / 5) hk2 hk3 hric2 hric3
  have hm34 := lqOptimalPolicyVar_strictMono_ρ A F C (by norm_num [D]) M I hK hMI
    (by norm_num [σHigh]) hlam (by norm_num : (4 / 5 : ℝ) < 3 / 2) hk3 hk4 hric3 hric4
  have hm14 := hm12.trans (hm23.trans hm34)
  have hk1_lt : k₂₁ < -6 := (indoorTemp_riccati_bracket (by norm_num : (-8 : ℝ) < -6) (by norm_num)
    (by rw [lqConcaveCurv_def]; norm_num) (by rw [lqConcaveCurv_def]; norm_num) hk1 hric1).2
  have hk4_gt : -4 < k₂₄ := (indoorTemp_riccati_bracket (by norm_num : (-4 : ℝ) < 0) le_rfl
    (by rw [lqConcaveCurv_def]; norm_num) (by rw [lqConcaveCurv_def]; norm_num) hk4 hric4).1
  have hvar1_lt : lqOptimalPolicyVar lam K D σHigh k₂₁ < 1 / 14 := by
    rw [lqOptimalPolicyVar_def, lqConcaveCurv_def]
    have hS : (10 : ℝ) < K - k₂₁ * D ^ 2 * σHigh ^ 2 := by
      dsimp only [K, D, σHigh]; nlinarith
    have hdiv : lam / (K - k₂₁ * D ^ 2 * σHigh ^ 2) < lam / 10 :=
      div_lt_div_of_pos_left hlam (by norm_num) hS
    have hlam10 : lam / 10 < 1 / 14 := by norm_num [lam]
    linarith
  have hvar4_gt : (77 / 1000 : ℝ) < lqOptimalPolicyVar lam K D σHigh k₂₄ := by
    rw [lqOptimalPolicyVar_def, lqConcaveCurv_def]
    have hS_pos : 0 < K - k₂₄ * D ^ 2 * σHigh ^ 2 := by
      simpa only [lqConcaveCurv_def] using lqConcaveCurv_pos hK D σHigh hk4
    have hS_lt : K - k₂₄ * D ^ 2 * σHigh ^ 2 < (778 / 100 : ℝ) := by
      dsimp only [K, D, σHigh]; nlinarith
    have hdiv : lam / (778 / 100 : ℝ) < lam / (K - k₂₄ * D ^ 2 * σHigh ^ 2) :=
      div_lt_div_of_pos_left hlam hS_pos hS_lt
    have hnum : (77 / 1000 : ℝ) < lam / (778 / 100 : ℝ) := by norm_num [lam]
    linarith
  exact ⟨k₂₁, k₂₂, k₂₃, k₂₄, α₁₁, α₁₂, α₁₃, α₁₄, α₀₁, α₀₂, α₀₃, α₀₄,
    hA₁, hA₂, hA₃, hA₄, hm12, hm23, hm34, hvar1_lt, hvar4_gt,
    not_lt_of_gt hm14, not_le_of_gt hm14, fun ⟨h1, h4⟩ ↦ by linarith⟩

end IndoorTemperatureVerification

end Papers.arxiv_2506_13207

end
end
