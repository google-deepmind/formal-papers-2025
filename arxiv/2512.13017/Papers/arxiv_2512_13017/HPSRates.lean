module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vaibhav Rajoriya, Prateek Priyaranjan
   Pradhan, Ketan Rajawat, "Hinge-Proximal Stochastic Gradient Methods for Convex Optimization
   with Functional Constraints", arXiv:2512.13017, https://arxiv.org/abs/2512.13017. Original
   paper copyright (c) 2026 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2512_13017.HPS

import PaperLib.Optimization.Convex.FenchelRockafellar
import Mathlib.MeasureTheory.Integral.Bochner.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Analysis.Convex.EffectiveDomain
import TauCeti.Probability.ProbabilityMassFunction.Finite

/-!
# Hinge-Proximal Stochastic Gradient Descent: Convergence Rates and Sample Complexity

Formalization of the multi-step `O(1 / T + 1 / T ^ 2)` convergence rates under both componentwise
and aggregate-only strong convexity, Slater-parameter specializations, expected squared distance to
the feasible set, stochastic first-order oracle (SFO) complexity bounds, and non-smooth strongly
convex convergence for Hinge-Proximal SGD in Rajoriya, Pradhan, and Rajawat, *Hinge-Proximal
Stochastic Gradient Methods for Convex Optimization with Functional Constraints*
(`arXiv:2512.13017`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2512_13017.hps_expected_sq_dist_le`,
  `Papers.arxiv_2512_13017.hps_expected_sq_dist_le_slater`: multi-step expected squared-distance
  convergence rate under componentwise strong convexity (`Theorem \ref{hps-thm}`).
* `Papers.arxiv_2512_13017.hps_expected_sq_dist_le_of_aggregate_strongConvexOn`,
  `Papers.arxiv_2512_13017.hps_expected_sq_dist_le_of_aggregate_strongConvexOn_slater`:
  multi-step expected squared-distance convergence rate under aggregate-only strong convexity
  (Assumption `\ref{sc}` repair of `Theorem \ref{hps-thm}`).
* `Papers.arxiv_2512_13017.hps_expected_infDist_feasibleSet_sq_le`,
  `Papers.arxiv_2512_13017.hps_sfo_complexity`,
  `Papers.arxiv_2512_13017.hps_sfo_complexity_of_aggregate_strongConvexOn`: expected squared
  distance to the feasible set and `O(ε⁻¹ + ε⁻¹ᐟ²)` SFO complexity bounds.
* `Papers.arxiv_2512_13017.not_strongConvexOn_univ_and_bounded_subgrad_univ`,
  `Papers.arxiv_2512_13017.hpsStep_nonsmooth_expected_sq_dist_le`,
  `Papers.arxiv_2512_13017.hps_nonsmooth_expected_sq_dist_le`: impossibility of simultaneous
  global `μ`-strong convexity and global bounded subgradients on nontrivial spaces, plus the
  domain-scoped non-smooth strongly convex convergence repair (Supplementary Section C).

## Source correspondence

Read against `arxiv15.tex` (`arXiv:2512.13017`):

* `\label{hps-thm}`, `\eqref{hps-proof}`–`\eqref{hps-proof4}` (lines 442–498):
  `hps_expected_sq_dist_le`, `hps_expected_sq_dist_le_slater`,
  `hps_expected_sq_dist_le_of_aggregate_strongConvexOn`,
  `hps_expected_sq_dist_le_of_aggregate_strongConvexOn_slater`,
  `hps_expected_infDist_feasibleSet_sq_le`, `hps_sfo_complexity`,
  `hps_sfo_complexity_of_aggregate_strongConvexOn`.
* Supplementary Section C (`\label{nonsmooth}`, `\eqref{hps-ns}`, `\eqref{hps-ns2}`,
  lines 1097–1113): `not_strongConvexOn_univ_and_bounded_subgrad_univ`,
  `hpsStep_nonsmooth_expected_sq_dist_le`, `hps_nonsmooth_expected_sq_dist_le`.

## Formalization notes

* Proof of `\label{hps-thm}` (`\eqref{hps-t1}`, lines 470–473) invokes extended cocoercivity on
  each component `f_i`, whereas `\label{sc}` (line 353) only assumes aggregate `μ`-strong
  convexity of `f`. Both the componentwise schedule (`hps_expected_sq_dist_le`) and the
  aggregate-only schedule (`hps_expected_sq_dist_le_of_aggregate_strongConvexOn`) attain the
  stated rate.
* On line 493 of `arxiv15.tex`, expanding `4 * L ^ 2` for `L = 2 * max(γ * Lg, μ + Lf)` using
  `(μ + Lf) ^ 2 ≤ 4 * Lf ^ 2` yields `64 * max(γ ^ 2 * Lg ^ 2, Lf ^ 2) * Bx / (μ ^ 2 * T ^ 2)`
  rather than `16 * max(γ ^ 2 * Lg ^ 2, Lf ^ 2) * Bx / (μ ^ 2 * T ^ 2)`.
* Supplementary Section C (line 1105) assumes both global `μ`-strong convexity and globally bounded
  subgradients `G_f`, which is inconsistent on every `[Nontrivial H]`
  (`not_strongConvexOn_univ_and_bounded_subgrad_univ`); scoping subgradient bounds to
  `{z | h z ≠ ⊤}` and selecting `gStar ∈ ∂fAvg(xStar)` via Fenchel–Rockafellar duality
  eliminates `σ_⋆` and any external KKT hypothesis, yielding the sharp constant
  `2 * γ ^ 2 * GStar ^ 2 + 8 * Gf ^ 2 ≤ 4 * γ ^ 2 * GStar ^ 2 + 8 * σStar ^ 2 + 16 * Gf ^ 2`.
-/

public section

noncomputable section

open MeasureTheory Set Topology
open scoped BigOperators ENNReal NNReal InnerProductSpace

namespace Papers.arxiv_2512_13017

/-! ### Section 1: Multi-Step Convergence Rates, Feasible-Set Distance, and SFO Complexity -/

section MultiStepAndComplexity

/-- **Multi-step convergence rate of Hinge-Proximal SGD under componentwise strong convexity
(Theorem `\ref{hps-thm}`):** for any `γ ≥ (m : ℝ) * (Btilde / ν)` and `0 < μ ≤ Lf`, after `T ≥ 1`
indices (`T - 1` oracle calls), `hpsTraj` with `hpsStepsizeNN γ Lg μ Lf` satisfies
`𝔼[‖x_T - xStar‖ ^ 2] ≤ 16 * (γ ^ 2 * GStar ^ 2 + 2 * σStar ^ 2) / (μ ^ 2 * T) +
64 * max (γ ^ 2 * Lg ^ 2) (Lf ^ 2) * Bx / (μ ^ 2 * T ^ 2)`. -/
theorem hps_expected_sq_dist_le {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {m : ℕ} (hm : 0 < m) (p : PMF ι) {μ Lf Lg ν Btilde γ σStar GStar Bx : ℝ}
    (hμ : 0 < μ) (hμLf : μ ≤ Lf) (hν : 0 < ν) (hBx : 0 ≤ Bx)
    {f : ι → H → ℝ} {df : ι → H → H} {h : H → EReal}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H}
    (hf_sc : ∀ i : ι, StrongConvexOn univ μ (f i))
    (hf_smooth : ∀ i : ι, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    {xTil xStar x₁ : H} (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hmin : IsMinOn (constrainedObj (fun z ↦ ∑ i : ι, (p i).toReal * f i z) h)
      (feasibleSet g) xStar)
    (hgap : (∑ i : ι, (p i).toReal * f i xTil) + (h xTil).toReal -
      (∑ i : ι, (p i).toReal * f i xStar) - (h xStar).toReal ≤ Btilde)
    (hγ : (m : ℝ) * (Btilde / ν) ≤ γ)
    (hσ : ∑ i : ι, (p i).toReal * ‖df i xStar - ∑ k : ι, (p k).toReal • df k xStar‖ ^ 2 ≤
      σStar ^ 2)
    (hG : (m : ℝ)⁻¹ * ∑ j : Fin m, ‖dg j xStar‖ ^ 2 ≤ GStar ^ 2)
    (hx₁_bound : ‖x₁ - xStar‖ ^ 2 ≤ Bx) {T : ℕ} (hT : 1 ≤ T) :
    let pq := p.prod (@PMF.uniformFintype (Fin m) _ ⟨⟨0, hm⟩⟩)
    let η := hpsStepsizeNN γ Lg μ Lf
    ∫ ω, ‖hpsTraj df h γ g dg η x₁ (T - 1) ω - xStar‖ ^ 2
        ∂Measure.pi (fun _ : Fin (T - 1) ↦ pq.toMeasure) ≤
      16 * (γ ^ 2 * GStar ^ 2 + 2 * σStar ^ 2) / (μ ^ 2 * (T : ℝ)) +
        64 * max (γ ^ 2 * Lg ^ 2) (Lf ^ 2) * Bx / (μ ^ 2 * (T : ℝ) ^ 2) := by
  have hLf : 0 < Lf := lt_of_lt_of_le hμ hμLf
  have hsum_pos : 0 < μ + Lf := add_pos hμ hLf
  have hL : 0 < hpsTildeL γ Lg μ Lf := hpsTildeL_pos γ Lg hsum_pos
  have hL_ge : 2 * (μ + Lf) ≤ hpsTildeL γ Lg μ Lf := by
    rw [hpsTildeL_def]; exact mul_le_mul_of_nonneg_left (le_max_right _ _) (by norm_num)
  have hμ_le_a : μ ≤ 2 * μ * Lf / (μ + Lf) := by rw [le_div_iff₀ hsum_pos]; nlinarith
  have haL : 2 * μ * Lf / (μ + Lf) ≤ 2 * hpsTildeL γ Lg μ Lf := by
    have ha_le : 2 * μ * Lf / (μ + Lf) ≤ μ + Lf := by
      rw [div_le_iff₀ hsum_pos]; nlinarith [sq_nonneg (μ - Lf)]
    linarith
  have hcL : 2 ≤ 1 / (μ + Lf) * hpsTildeL γ Lg μ Lf := by
    rw [one_div_mul_eq_div, le_div_iff₀ hsum_pos]; linarith
  have hL_sq : hpsTildeL γ Lg μ Lf ^ 2 ≤ 16 * max (γ ^ 2 * Lg ^ 2) (Lf ^ 2) := by
    rw [hpsTildeL_def, mul_pow]
    rcases le_total (γ * Lg) (μ + Lf) with hle | hge
    · rw [max_eq_right hle]
      have h1 : (μ + Lf) ^ 2 ≤ 4 * Lf ^ 2 := by nlinarith
      linarith [le_max_right (γ ^ 2 * Lg ^ 2) (Lf ^ 2)]
    · rw [max_eq_left hge]
      have hnn : 0 ≤ γ ^ 2 * Lg ^ 2 := by positivity
      have h1 : (γ * Lg) ^ 2 ≤ 4 * (γ ^ 2 * Lg ^ 2) := by nlinarith
      linarith [le_max_left (γ ^ 2 * Lg ^ 2) (Lf ^ 2)]
  exact hpsTraj_smooth_rate (c_sm := 1 / (μ + Lf)) hm p hμ hBx hμ_le_a (by positivity) hL haL
    (by rw [hpsTildeL_def]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    hcL hL_sq
    (fun t ↦ hpsStepsizeNN_pos γ Lg hμ hLf t)
    (fun t ↦ by rw [coe_hpsStepsizeNN γ Lg hμ hLf t]; exact hpsStepsize_le_inv γ Lg hμ hLf t)
    (fun t _ ↦ by
      rw [coe_hpsStepsizeNN γ Lg hμ hLf t, hpsStepsize_eq_reclemStepsize γ Lg hsum_pos t])
    hx₁_bound
    (fun t _ x ↦ by
      have hexp := hpsStep_expected_sq_dist_le hm p hμ hLf hν
        (hpsStepsizeNN_pos γ Lg hμ hLf t) hf_sc hf_smooth hh_prop hh_conv hh_lsc hg_conv
        hg_smooth hxTil_top hxTil_slater hxStar_feas hxStar_top hmin hgap hγ hσ hG x
      dsimp only at hexp ⊢
      have hrew : 2 * (hpsStepsizeNN γ Lg μ Lf t : ℝ) * μ * Lf / (μ + Lf) =
          2 * μ * Lf / (μ + Lf) * (hpsStepsizeNN γ Lg μ Lf t : ℝ) := by ring
      simpa only [hrew] using hexp)
    hT

/-- Canonical Slater-parameter specialization of `hps_expected_sq_dist_le` with
`γ = hpsPenaltyParam m Btilde ν = 2 * m * Btilde / ν` (Theorem `\ref{hps-thm}`). -/
theorem hps_expected_sq_dist_le_slater {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {m : ℕ} (hm : 0 < m) (p : PMF ι)
    {μ Lf Lg ν Btilde σStar GStar Bx : ℝ}
    (hμ : 0 < μ) (hμLf : μ ≤ Lf) (hν : 0 < ν) (hBx : 0 ≤ Bx)
    {f : ι → H → ℝ} {df : ι → H → H} {h : H → EReal}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H}
    (hf_sc : ∀ i : ι, StrongConvexOn univ μ (f i))
    (hf_smooth : ∀ i : ι, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    {xTil xStar x₁ : H} (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hmin : IsMinOn (constrainedObj (fun z ↦ ∑ i : ι, (p i).toReal * f i z) h)
      (feasibleSet g) xStar)
    (hgap : (∑ i : ι, (p i).toReal * f i xTil) + (h xTil).toReal -
      (∑ i : ι, (p i).toReal * f i xStar) - (h xStar).toReal ≤ Btilde)
    (hσ : ∑ i : ι, (p i).toReal * ‖df i xStar - ∑ k : ι, (p k).toReal • df k xStar‖ ^ 2 ≤
      σStar ^ 2)
    (hG : (m : ℝ)⁻¹ * ∑ j : Fin m, ‖dg j xStar‖ ^ 2 ≤ GStar ^ 2)
    (hx₁_bound : ‖x₁ - xStar‖ ^ 2 ≤ Bx) {T : ℕ} (hT : 1 ≤ T) :
    let γ := hpsPenaltyParam m Btilde ν
    let pq := p.prod (@PMF.uniformFintype (Fin m) _ ⟨⟨0, hm⟩⟩)
    let η := hpsStepsizeNN γ Lg μ Lf
    ∫ ω, ‖hpsTraj df h γ g dg η x₁ (T - 1) ω - xStar‖ ^ 2
        ∂Measure.pi (fun _ : Fin (T - 1) ↦ pq.toMeasure) ≤
      16 * (γ ^ 2 * GStar ^ 2 + 2 * σStar ^ 2) / (μ ^ 2 * (T : ℝ)) +
        64 * max (γ ^ 2 * Lg ^ 2) (Lf ^ 2) * Bx / (μ ^ 2 * (T : ℝ) ^ 2) := by
  have hBtilde_nn : 0 ≤ Btilde :=
    slater_gap_nonneg hh_prop hν hxTil_top hxTil_slater hxStar_top hmin hgap
  exact hps_expected_sq_dist_le hm p hμ hμLf hν hBx hf_sc hf_smooth hh_prop hh_conv hh_lsc
    hg_conv hg_smooth hxTil_top hxTil_slater hxStar_feas hxStar_top hmin hgap
    (mul_div_le_hpsPenaltyParam m hBtilde_nn hν) hσ hG hx₁_bound hT

/-- **Multi-step convergence rate of Hinge-Proximal SGD under aggregate-only strong convexity
(Assumption `\ref{sc}` repair of Theorem `\ref{hps-thm}`):** when only the aggregate objective
`z ↦ ∑ i, (p i).toReal * f i z` is `μ`-strongly convex while each `f i` is convex and `Lf`-smooth,
running `hpsTraj` with `hpsAggStepsizeNN γ Lg μ Lf` achieves the `O(1 / T + 1 / T ^ 2)` rate
`16 * (γ ^ 2 * GStar ^ 2 + 2 * σStar ^ 2) / (μ ^ 2 * T) +
64 * max (γ ^ 2 * Lg ^ 2) (Lf ^ 2) * Bx / (μ ^ 2 * T ^ 2)` for `μ ≤ 4 * Lf`. -/
theorem hps_expected_sq_dist_le_of_aggregate_strongConvexOn {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {m : ℕ} (hm : 0 < m) (p : PMF ι)
    {μ Lf Lg ν Btilde γ σStar GStar Bx : ℝ}
    (hμ : 0 < μ) (hLf : 0 < Lf) (hμLf : μ ≤ 4 * Lf) (hν : 0 < ν) (hBx : 0 ≤ Bx)
    {f : ι → H → ℝ} {df : ι → H → H} {h : H → EReal}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H}
    (hf_conv : ∀ i : ι, ConvexOn ℝ univ (f i))
    (hf_smooth : ∀ i : ι, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hf_agg_sc : StrongConvexOn univ μ (fun z ↦ ∑ i : ι, (p i).toReal * f i z))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    {xTil xStar x₁ : H} (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hmin : IsMinOn (constrainedObj (fun z ↦ ∑ i : ι, (p i).toReal * f i z) h)
      (feasibleSet g) xStar)
    (hgap : (∑ i : ι, (p i).toReal * f i xTil) + (h xTil).toReal -
      (∑ i : ι, (p i).toReal * f i xStar) - (h xStar).toReal ≤ Btilde)
    (hγ : (m : ℝ) * (Btilde / ν) ≤ γ)
    (hσ : ∑ i : ι, (p i).toReal * ‖df i xStar - ∑ k : ι, (p k).toReal • df k xStar‖ ^ 2 ≤
      σStar ^ 2)
    (hG : (m : ℝ)⁻¹ * ∑ j : Fin m, ‖dg j xStar‖ ^ 2 ≤ GStar ^ 2)
    (hx₁_bound : ‖x₁ - xStar‖ ^ 2 ≤ Bx) {T : ℕ} (hT : 1 ≤ T) :
    let pq := p.prod (@PMF.uniformFintype (Fin m) _ ⟨⟨0, hm⟩⟩)
    let η := hpsAggStepsizeNN γ Lg μ Lf
    ∫ ω, ‖hpsTraj df h γ g dg η x₁ (T - 1) ω - xStar‖ ^ 2
        ∂Measure.pi (fun _ : Fin (T - 1) ↦ pq.toMeasure) ≤
      16 * (γ ^ 2 * GStar ^ 2 + 2 * σStar ^ 2) / (μ ^ 2 * (T : ℝ)) +
        64 * max (γ ^ 2 * Lg ^ 2) (Lf ^ 2) * Bx / (μ ^ 2 * (T : ℝ) ^ 2) := by
  have hL : 0 < hpsAggTildeL γ Lg Lf := hpsAggTildeL_pos γ Lg hLf
  have hL_ge : 4 * Lf ≤ hpsAggTildeL γ Lg Lf := by
    rw [hpsAggTildeL_def]
    linarith [mul_le_mul_of_nonneg_left
      (le_max_right (γ * Lg) (2 * Lf)) (by norm_num : (0 : ℝ) ≤ 2)]
  have hcL : 2 ≤ 1 / (2 * Lf) * hpsAggTildeL γ Lg Lf := by
    rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]; linarith
  have hL_sq : hpsAggTildeL γ Lg Lf ^ 2 ≤ 16 * max (γ ^ 2 * Lg ^ 2) (Lf ^ 2) := by
    rw [hpsAggTildeL_def, mul_pow]
    rcases le_total (γ * Lg) (2 * Lf) with hle | hge
    · rw [max_eq_right hle]
      have h1 : (2 * Lf) ^ 2 = 4 * Lf ^ 2 := by ring
      linarith [le_max_right (γ ^ 2 * Lg ^ 2) (Lf ^ 2)]
    · rw [max_eq_left hge]
      have hnn : 0 ≤ γ ^ 2 * Lg ^ 2 := by positivity
      have h1 : (γ * Lg) ^ 2 ≤ 4 * (γ ^ 2 * Lg ^ 2) := by nlinarith
      linarith [le_max_left (γ ^ 2 * Lg ^ 2) (Lf ^ 2)]
  have haL : μ ≤ 2 * hpsAggTildeL γ Lg Lf := by linarith
  exact hpsTraj_smooth_rate (c_sm := 1 / (2 * Lf)) hm p hμ hBx le_rfl (by positivity) hL haL
    (by rw [hpsAggTildeL_def]; exact mul_le_mul_of_nonneg_left (le_max_left _ _) (by norm_num))
    hcL hL_sq
    (fun t ↦ hpsAggStepsizeNN_pos γ Lg hμ.le hLf t)
    (fun t ↦ by
      rw [coe_hpsAggStepsizeNN γ Lg hμ.le hLf t]
      exact hpsAggStepsize_le_inv γ Lg hμ.le hLf t)
    (fun t _ ↦ by rw [coe_hpsAggStepsizeNN γ Lg hμ.le hLf t, hpsAggStepsize_def])
    hx₁_bound
    (fun t _ x ↦ by
      have hexp := hpsStep_expected_sq_dist_le_of_aggregate_strongConvexOn hm p hLf hν
        (hpsAggStepsizeNN_pos γ Lg hμ.le hLf t) hf_conv hf_smooth hf_agg_sc hh_prop hh_conv hh_lsc
        hg_conv hg_smooth hxTil_top hxTil_slater hxStar_feas hxStar_top hmin hgap hγ hσ hG x
      dsimp only at hexp ⊢
      have hrew : (hpsAggStepsizeNN γ Lg μ Lf t : ℝ) * μ =
          μ * (hpsAggStepsizeNN γ Lg μ Lf t : ℝ) := mul_comm _ _
      simpa only [hrew] using hexp)
    hT

/-- Canonical Slater-parameter specialization of
`hps_expected_sq_dist_le_of_aggregate_strongConvexOn` with
`γ = hpsPenaltyParam m Btilde ν = 2 * m * Btilde / ν`. -/
theorem hps_expected_sq_dist_le_of_aggregate_strongConvexOn_slater {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype ι]
    [MeasurableSpace ι] [DiscreteMeasurableSpace ι] {m : ℕ} (hm : 0 < m) (p : PMF ι)
    {μ Lf Lg ν Btilde σStar GStar Bx : ℝ}
    (hμ : 0 < μ) (hLf : 0 < Lf) (hμLf : μ ≤ 4 * Lf) (hν : 0 < ν) (hBx : 0 ≤ Bx)
    {f : ι → H → ℝ} {df : ι → H → H} {h : H → EReal}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H}
    (hf_conv : ∀ i : ι, ConvexOn ℝ univ (f i))
    (hf_smooth : ∀ i : ι, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hf_agg_sc : StrongConvexOn univ μ (fun z ↦ ∑ i : ι, (p i).toReal * f i z))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    {xTil xStar x₁ : H} (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hmin : IsMinOn (constrainedObj (fun z ↦ ∑ i : ι, (p i).toReal * f i z) h)
      (feasibleSet g) xStar)
    (hgap : (∑ i : ι, (p i).toReal * f i xTil) + (h xTil).toReal -
      (∑ i : ι, (p i).toReal * f i xStar) - (h xStar).toReal ≤ Btilde)
    (hσ : ∑ i : ι, (p i).toReal * ‖df i xStar - ∑ k : ι, (p k).toReal • df k xStar‖ ^ 2 ≤
      σStar ^ 2)
    (hG : (m : ℝ)⁻¹ * ∑ j : Fin m, ‖dg j xStar‖ ^ 2 ≤ GStar ^ 2)
    (hx₁_bound : ‖x₁ - xStar‖ ^ 2 ≤ Bx) {T : ℕ} (hT : 1 ≤ T) :
    let γ := hpsPenaltyParam m Btilde ν
    let pq := p.prod (@PMF.uniformFintype (Fin m) _ ⟨⟨0, hm⟩⟩)
    let η := hpsAggStepsizeNN γ Lg μ Lf
    ∫ ω, ‖hpsTraj df h γ g dg η x₁ (T - 1) ω - xStar‖ ^ 2
        ∂Measure.pi (fun _ : Fin (T - 1) ↦ pq.toMeasure) ≤
      16 * (γ ^ 2 * GStar ^ 2 + 2 * σStar ^ 2) / (μ ^ 2 * (T : ℝ)) +
        64 * max (γ ^ 2 * Lg ^ 2) (Lf ^ 2) * Bx / (μ ^ 2 * (T : ℝ) ^ 2) := by
  have hBtilde_nn : 0 ≤ Btilde :=
    slater_gap_nonneg hh_prop hν hxTil_top hxTil_slater hxStar_top hmin hgap
  exact hps_expected_sq_dist_le_of_aggregate_strongConvexOn hm p hμ hLf hμLf hν hBx
    hf_conv hf_smooth hf_agg_sc hh_prop hh_conv hh_lsc hg_conv hg_smooth hxTil_top hxTil_slater
    hxStar_feas hxStar_top hmin hgap (mul_div_le_hpsPenaltyParam m hBtilde_nn hν)
    hσ hG hx₁_bound hT

/-- **Expected squared distance to the feasible set (`arxiv15.tex`, line 498):** since
`xStar ∈ feasibleSet g`, `Metric.infDist x (feasibleSet g) ≤ ‖x - xStar‖` for every `x`, so
`𝔼[dist(x_T, feasibleSet g) ^ 2] ≤ 𝔼[‖x_T - xStar‖ ^ 2]`. -/
theorem hps_expected_infDist_feasibleSet_sq_le {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [Finite ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {m : ℕ} (hm : 0 < m) (p : PMF ι)
    (df : ι → H → H) (h : H → EReal) (γ : ℝ) (g : Fin m → H → ℝ) (dg : Fin m → H → H)
    (η : ℕ → ℝ≥0) (x₁ : H) {xStar : H} (hxStar_feas : xStar ∈ feasibleSet g) (k : ℕ) :
    let pq := p.prod (@PMF.uniformFintype (Fin m) _ ⟨⟨0, hm⟩⟩)
    ∫ ω, Metric.infDist (hpsTraj df h γ g dg η x₁ k ω) (feasibleSet g) ^ 2
        ∂Measure.pi (fun _ : Fin k ↦ pq.toMeasure) ≤
      ∫ ω, ‖hpsTraj df h γ g dg η x₁ k ω - xStar‖ ^ 2
        ∂Measure.pi (fun _ : Fin k ↦ pq.toMeasure) := by
  intro pq
  refine integral_pi_toMeasure_mono pq k fun ω ↦ pow_le_pow_left₀ Metric.infDist_nonneg ?_ 2
  simpa only [dist_eq_norm] using Metric.infDist_le_dist_of_mem hxStar_feas

/-- Shared complexity-inversion helper converting any `O(1 / T + 1 / T^2)` rate under
`γ = hpsPenaltyParam m Btilde ν` into the explicit `O(ε⁻¹ + ε⁻¹ᐟ²)` SFO call bound. -/
private lemma sfo_complexity_of_rate (m : ℕ) {μ Lf Lg ν Btilde σStar GStar Bx ε : ℝ}
    (hμ : 0 < μ) (hLf : 0 ≤ Lf) (hLg : 0 ≤ Lg) (hν : 0 < ν) (hBtilde_nn : 0 ≤ Btilde)
    (hBx : 0 ≤ Bx) (hε : 0 < ε) (rate : ℕ → ℝ)
    (hrate : ∀ T : ℕ, 1 ≤ T →
      let γ := hpsPenaltyParam m Btilde ν
      rate T ≤ 16 * (γ ^ 2 * GStar ^ 2 + 2 * σStar ^ 2) / (μ ^ 2 * (T : ℝ)) +
        64 * max (γ ^ 2 * Lg ^ 2) (Lf ^ 2) * Bx / (μ ^ 2 * (T : ℝ) ^ 2)) :
    let γ := hpsPenaltyParam m Btilde ν
    let C₁ := 16 * (γ ^ 2 * GStar ^ 2 + 2 * σStar ^ 2) / μ ^ 2
    let C₂ := 64 * max (γ ^ 2 * Lg ^ 2) (Lf ^ 2) * Bx / μ ^ 2
    let T := max 1 (max (Nat.ceil (2 * C₁ / ε)) (Nat.ceil (Real.sqrt (2 * C₂ / ε))))
    rate T ≤ ε ∧
      (((T - 1 : ℕ) : ℝ) ≤
        (128 * Btilde ^ 2 / ν ^ 2 * GStar ^ 2 * (m : ℝ) ^ 2 + 64 * σStar ^ 2) / (μ ^ 2 * ε) +
          (16 * Real.sqrt (2 * Bx) * Btilde / ν * (m : ℝ) * (Lg / μ) +
            8 * Real.sqrt (2 * Bx) * (Lf / μ)) / Real.sqrt ε + 1) := by
  intro γ C₁ C₂ T
  have hT_ge1 : 1 ≤ T := le_max_left 1 _
  have hγ_nn : 0 ≤ γ := hpsPenaltyParam_nonneg m hBtilde_nn hν.le
  have hC₁_nn : 0 ≤ C₁ := by positivity
  have hC₂_nn : 0 ≤ C₂ := by positivity
  have hT_C₁ : 2 * C₁ / ε ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_left _ _).trans (le_max_right 1 _)))
  have hT_C₂ : Real.sqrt (2 * C₂ / ε) ≤ (T : ℝ) :=
    (Nat.le_ceil _).trans (Nat.cast_le.2 ((le_max_right _ _).trans (le_max_right 1 _)))
  refine ⟨?_, ?_⟩
  · have hr := hrate T hT_ge1; dsimp only at hr
    rw [show 16 * (γ ^ 2 * GStar ^ 2 + 2 * σStar ^ 2) / (μ ^ 2 * (T : ℝ)) +
        64 * max (γ ^ 2 * Lg ^ 2) (Lf ^ 2) * Bx / (μ ^ 2 * (T : ℝ) ^ 2) =
      C₁ / (T : ℝ) + C₂ / (T : ℝ) ^ 2 by dsimp only [C₁, C₂, γ]; ring] at hr
    exact hr.trans (div_add_div_sq_le_of_ge hε hC₂_nn hT_ge1 hT_C₁ hT_C₂)
  · have hT_sub_ub : ((T - 1 : ℕ) : ℝ) ≤ 2 * C₁ / ε + Real.sqrt (2 * C₂ / ε) + 1 := by
      have hnn1 : 0 ≤ 2 * C₁ / ε := by positivity
      have hnn2 : 0 ≤ Real.sqrt (2 * C₂ / ε) := Real.sqrt_nonneg _
      have h1 : (T : ℝ) ≤ max (1 : ℝ) (2 * C₁ / ε + Real.sqrt (2 * C₂ / ε) + 1) := by
        dsimp only [T]; rw [Nat.cast_max, Nat.cast_one, Nat.cast_max]
        refine max_le_max le_rfl (max_le ?_ ?_)
        · linarith [(Nat.ceil_lt_add_one hnn1).le]
        · linarith [(Nat.ceil_lt_add_one hnn2).le]
      rw [max_eq_right (by linarith)] at h1
      linarith [show ((T - 1 : ℕ) : ℝ) ≤ (T : ℝ) from Nat.cast_le.2 (Nat.sub_le T 1)]
    have hC₁_eq : 2 * C₁ / ε =
        (128 * Btilde ^ 2 / ν ^ 2 * GStar ^ 2 * (m : ℝ) ^ 2 + 64 * σStar ^ 2) / (μ ^ 2 * ε) := by
      dsimp only [C₁, γ]; rw [hpsPenaltyParam_def]; field_simp [hμ.ne', hν.ne', hε.ne']; ring
    have hC₂_ub : Real.sqrt (2 * C₂ / ε) ≤
        (16 * Real.sqrt (2 * Bx) * Btilde / ν * (m : ℝ) * (Lg / μ) +
          8 * Real.sqrt (2 * Bx) * (Lf / μ)) / Real.sqrt ε := by
      have hmax_ub : max (γ ^ 2 * Lg ^ 2) (Lf ^ 2) ≤ (γ * Lg + Lf) ^ 2 :=
        max_le (by nlinarith [mul_nonneg hγ_nn hLg, hLf, sq_nonneg Lf])
          (by nlinarith [mul_nonneg hγ_nn hLg, hLf, sq_nonneg (γ * Lg)])
      have h2C₂_le : 2 * C₂ / ε ≤ ((8 * (γ * Lg + Lf) / μ) ^ 2 * (2 * Bx)) / ε := by
        refine div_le_div_of_nonneg_right ?_ hε.le
        have h1 : 2 * C₂ = 128 * max (γ ^ 2 * Lg ^ 2) (Lf ^ 2) / μ ^ 2 * Bx := by
          dsimp only [C₂]; ring
        have h2 : 128 * max (γ ^ 2 * Lg ^ 2) (Lf ^ 2) / μ ^ 2 * Bx ≤
            128 * (γ * Lg + Lf) ^ 2 / μ ^ 2 * Bx :=
          mul_le_mul_of_nonneg_right
            (div_le_div_of_nonneg_right
              (mul_le_mul_of_nonneg_left hmax_ub (by norm_num : (0 : ℝ) ≤ 128)) (sq_nonneg μ)) hBx
        have h3 : 128 * (γ * Lg + Lf) ^ 2 / μ ^ 2 * Bx =
            (8 * (γ * Lg + Lf) / μ) ^ 2 * (2 * Bx) := by ring
        linarith
      calc Real.sqrt (2 * C₂ / ε)
          ≤ Real.sqrt (((8 * (γ * Lg + Lf) / μ) ^ 2 * (2 * Bx)) / ε) := Real.sqrt_le_sqrt h2C₂_le
        _ = (8 * (γ * Lg + Lf) / μ * Real.sqrt (2 * Bx)) / Real.sqrt ε := by
            rw [Real.sqrt_div (by positivity), Real.sqrt_mul (sq_nonneg _),
              Real.sqrt_sq (by positivity)]
        _ = (16 * Real.sqrt (2 * Bx) * Btilde / ν * (m : ℝ) * (Lg / μ) +
              8 * Real.sqrt (2 * Bx) * (Lf / μ)) / Real.sqrt ε := by
            congr 1; dsimp only [γ]; rw [hpsPenaltyParam_def]; ring
    linarith

/-- **Stochastic First-Order Oracle (SFO) complexity of Hinge-Proximal SGD under componentwise
strong convexity (Theorem `\ref{hps-thm}`):** setting `γ = hpsPenaltyParam m Btilde ν` and
choosing `T ≥ max(2 * C₁ / ε, √(2 * C₂ / ε))` (`T ≥ 1`) guarantees `𝔼[‖x_T - xStar‖ ^ 2] ≤ ε`
with at most `T - 1 = O((GStar^2 * m^2 + σStar^2)/(μ^2 * ε) + (m * κ_g + κ_f)/√ε)` SFO calls. -/
theorem hps_sfo_complexity {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [CompleteSpace H] [Fintype ι] [MeasurableSpace ι] [DiscreteMeasurableSpace ι]
    {m : ℕ} (hm : 0 < m) (p : PMF ι) {μ Lf Lg ν Btilde σStar GStar Bx ε : ℝ}
    (hμ : 0 < μ) (hμLf : μ ≤ Lf) (hν : 0 < ν) (hBx : 0 ≤ Bx) (hε : 0 < ε)
    {f : ι → H → ℝ} {df : ι → H → H} {h : H → EReal}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H}
    (hf_sc : ∀ i : ι, StrongConvexOn univ μ (f i))
    (hf_smooth : ∀ i : ι, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    {xTil xStar x₁ : H} (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hmin : IsMinOn (constrainedObj (fun z ↦ ∑ i : ι, (p i).toReal * f i z) h)
      (feasibleSet g) xStar)
    (hgap : (∑ i : ι, (p i).toReal * f i xTil) + (h xTil).toReal -
      (∑ i : ι, (p i).toReal * f i xStar) - (h xStar).toReal ≤ Btilde)
    (hσ : ∑ i : ι, (p i).toReal * ‖df i xStar - ∑ k : ι, (p k).toReal • df k xStar‖ ^ 2 ≤
      σStar ^ 2)
    (hG : (m : ℝ)⁻¹ * ∑ j : Fin m, ‖dg j xStar‖ ^ 2 ≤ GStar ^ 2)
    (hx₁_bound : ‖x₁ - xStar‖ ^ 2 ≤ Bx) :
    let γ := hpsPenaltyParam m Btilde ν
    let C₁ := 16 * (γ ^ 2 * GStar ^ 2 + 2 * σStar ^ 2) / μ ^ 2
    let C₂ := 64 * max (γ ^ 2 * Lg ^ 2) (Lf ^ 2) * Bx / μ ^ 2
    let T := max 1 (max (Nat.ceil (2 * C₁ / ε)) (Nat.ceil (Real.sqrt (2 * C₂ / ε))))
    let pq := p.prod (@PMF.uniformFintype (Fin m) _ ⟨⟨0, hm⟩⟩)
    let η := hpsStepsizeNN γ Lg μ Lf
    (∫ ω, ‖hpsTraj df h γ g dg η x₁ (T - 1) ω - xStar‖ ^ 2
        ∂Measure.pi (fun _ : Fin (T - 1) ↦ pq.toMeasure) ≤ ε) ∧
      (((T - 1 : ℕ) : ℝ) ≤
        (128 * Btilde ^ 2 / ν ^ 2 * GStar ^ 2 * (m : ℝ) ^ 2 + 64 * σStar ^ 2) / (μ ^ 2 * ε) +
          (16 * Real.sqrt (2 * Bx) * Btilde / ν * (m : ℝ) * (Lg / μ) +
            8 * Real.sqrt (2 * Bx) * (Lf / μ)) / Real.sqrt ε + 1) := by
  have hLg : 0 ≤ Lg := (hg_smooth ⟨0, hm⟩).1
  have hBtilde_nn : 0 ≤ Btilde :=
    slater_gap_nonneg hh_prop hν hxTil_top hxTil_slater hxStar_top hmin hgap
  exact sfo_complexity_of_rate m hμ (lt_of_lt_of_le hμ hμLf).le hLg hν hBtilde_nn hBx hε
    (fun T ↦ ∫ ω, ‖hpsTraj df h (hpsPenaltyParam m Btilde ν) g dg
      (hpsStepsizeNN (hpsPenaltyParam m Btilde ν) Lg μ Lf) x₁ (T - 1) ω - xStar‖ ^ 2
      ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod (@PMF.uniformFintype (Fin m) _
        ⟨⟨0, hm⟩⟩)).toMeasure))
    (fun T hT ↦ hps_expected_sq_dist_le_slater hm p hμ hμLf hν hBx hf_sc hf_smooth hh_prop
      hh_conv hh_lsc hg_conv hg_smooth hxTil_top hxTil_slater hxStar_feas hxStar_top hmin hgap
      hσ hG hx₁_bound hT)

/-- **SFO complexity of Hinge-Proximal SGD under aggregate-only strong convexity
(Assumption `\ref{sc}` repair of Theorem `\ref{hps-thm}`):** achieves the same
`O((GStar^2 * m^2 + σStar^2)/(μ^2 * ε) + (m * κ_g + κ_f)/√ε)` SFO complexity under aggregate-only
`μ`-strong convexity using `hpsAggStepsizeNN`. -/
theorem hps_sfo_complexity_of_aggregate_strongConvexOn {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {m : ℕ} (hm : 0 < m) (p : PMF ι)
    {μ Lf Lg ν Btilde σStar GStar Bx ε : ℝ}
    (hμ : 0 < μ) (hLf : 0 < Lf) (hμLf : μ ≤ 4 * Lf) (hν : 0 < ν)
    (hBx : 0 ≤ Bx) (hε : 0 < ε)
    {f : ι → H → ℝ} {df : ι → H → H} {h : H → EReal}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H}
    (hf_conv : ∀ i : ι, ConvexOn ℝ univ (f i))
    (hf_smooth : ∀ i : ι, TauCeti.HasLipschitzGrad Lf (f i) (df i))
    (hf_agg_sc : StrongConvexOn univ μ (fun z ↦ ∑ i : ι, (p i).toReal * f i z))
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    {xTil xStar x₁ : H} (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hmin : IsMinOn (constrainedObj (fun z ↦ ∑ i : ι, (p i).toReal * f i z) h)
      (feasibleSet g) xStar)
    (hgap : (∑ i : ι, (p i).toReal * f i xTil) + (h xTil).toReal -
      (∑ i : ι, (p i).toReal * f i xStar) - (h xStar).toReal ≤ Btilde)
    (hσ : ∑ i : ι, (p i).toReal * ‖df i xStar - ∑ k : ι, (p k).toReal • df k xStar‖ ^ 2 ≤
      σStar ^ 2)
    (hG : (m : ℝ)⁻¹ * ∑ j : Fin m, ‖dg j xStar‖ ^ 2 ≤ GStar ^ 2)
    (hx₁_bound : ‖x₁ - xStar‖ ^ 2 ≤ Bx) :
    let γ := hpsPenaltyParam m Btilde ν
    let C₁ := 16 * (γ ^ 2 * GStar ^ 2 + 2 * σStar ^ 2) / μ ^ 2
    let C₂ := 64 * max (γ ^ 2 * Lg ^ 2) (Lf ^ 2) * Bx / μ ^ 2
    let T := max 1 (max (Nat.ceil (2 * C₁ / ε)) (Nat.ceil (Real.sqrt (2 * C₂ / ε))))
    let pq := p.prod (@PMF.uniformFintype (Fin m) _ ⟨⟨0, hm⟩⟩)
    let η := hpsAggStepsizeNN γ Lg μ Lf
    (∫ ω, ‖hpsTraj df h γ g dg η x₁ (T - 1) ω - xStar‖ ^ 2
        ∂Measure.pi (fun _ : Fin (T - 1) ↦ pq.toMeasure) ≤ ε) ∧
      (((T - 1 : ℕ) : ℝ) ≤
        (128 * Btilde ^ 2 / ν ^ 2 * GStar ^ 2 * (m : ℝ) ^ 2 + 64 * σStar ^ 2) / (μ ^ 2 * ε) +
          (16 * Real.sqrt (2 * Bx) * Btilde / ν * (m : ℝ) * (Lg / μ) +
            8 * Real.sqrt (2 * Bx) * (Lf / μ)) / Real.sqrt ε + 1) := by
  have hLg : 0 ≤ Lg := (hg_smooth ⟨0, hm⟩).1
  have hBtilde_nn : 0 ≤ Btilde :=
    slater_gap_nonneg hh_prop hν hxTil_top hxTil_slater hxStar_top hmin hgap
  exact sfo_complexity_of_rate m hμ hLf.le hLg hν hBtilde_nn hBx hε
    (fun T ↦ ∫ ω, ‖hpsTraj df h (hpsPenaltyParam m Btilde ν) g dg
      (hpsAggStepsizeNN (hpsPenaltyParam m Btilde ν) Lg μ Lf) x₁ (T - 1) ω - xStar‖ ^ 2
      ∂Measure.pi (fun _ : Fin (T - 1) ↦ (p.prod (@PMF.uniformFintype (Fin m) _
        ⟨⟨0, hm⟩⟩)).toMeasure))
    (fun T hT ↦ hps_expected_sq_dist_le_of_aggregate_strongConvexOn_slater hm p hμ hLf hμLf
      hν hBx hf_conv hf_smooth hf_agg_sc hh_prop hh_conv hh_lsc hg_conv hg_smooth hxTil_top
      hxTil_slater hxStar_feas hxStar_top hmin hgap hσ hG hx₁_bound hT)

end MultiStepAndComplexity

/-! ### Section 2: Non-Smooth Strongly Convex Objectives (Supplementary Section C) -/

section NonsmoothObjective

/-- Subgradient strong monotonicity of a `μ`-strongly convex real function `f` on a convex set `S`:
if `u, v ∈ S` admit subgradients `gu, gv` valid across `S`, then
`μ * ‖u - v‖ ^ 2 ≤ ⟪gu - gv, u - v⟫_ℝ`. -/
private lemma mul_norm_sq_le_inner_subgrad_sub_of_strongConvexOn_convex {H : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] {S : Set H} (hS : Convex ℝ S)
    {μ : ℝ} {f : H → ℝ} {u v gu gv : H}
    (hf_sc : StrongConvexOn S μ f) (hu : u ∈ S) (hv : v ∈ S)
    (hgu : ∀ w ∈ S, f u + ⟪gu, w - u⟫_ℝ ≤ f w)
    (hgv : ∀ w ∈ S, f v + ⟪gv, w - v⟫_ℝ ≤ f w) :
    μ * ‖u - v‖ ^ 2 ≤ ⟪gu - gv, u - v⟫_ℝ := by
  have half_ineq {a b ga : H} (ha : a ∈ S) (hb : b ∈ S)
      (hga : ∀ w ∈ S, f a + ⟪ga, w - a⟫_ℝ ≤ f w) :
      f a + ⟪ga, b - a⟫_ℝ + μ / 2 * ‖b - a‖ ^ 2 ≤ f b := by
    suffices μ / 2 * ‖b - a‖ ^ 2 ≤ f b - f a - ⟪ga, b - a⟫_ℝ by linarith
    set A := μ / 2 * ‖b - a‖ ^ 2
    set D := f b - f a - ⟪ga, b - a⟫_ℝ
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    set t := min (1 / 2 : ℝ) (ε / (|A| + 1))
    have ht_pos : 0 < t := lt_min (by norm_num) (div_pos hε (by positivity))
    have h1t_nn : 0 ≤ 1 - t := sub_nonneg.2 ((min_le_left _ _).trans (by norm_num))
    have hw_S : (1 - t) • a + t • b ∈ S := hS ha hb h1t_nn ht_pos.le (by ring)
    have hw_f : f a + t * ⟪ga, b - a⟫_ℝ ≤ f ((1 - t) • a + t • b) := by
      have hs := hga _ hw_S
      rwa [show ((1 - t) • a + t • b) - a = t • (b - a) by module, real_inner_smul_right] at hs
    have hw_sc : f ((1 - t) • a + t • b) ≤ (1 - t) * f a + t * f b - t * (1 - t) * A := by
      have hc := hf_sc.2 ha hb h1t_nn ht_pos.le (by ring)
      simp only [smul_eq_mul] at hc
      rw [norm_sub_rev a b] at hc
      have hmul : μ / 2 * ((1 - t) * t) * ‖b - a‖ ^ 2 = t * (1 - t) * A := by
        dsimp only [A]; ring
      linarith
    have h1t_A : (1 - t) * A ≤ D := le_of_mul_le_mul_left (by dsimp only [D]; nlinarith) ht_pos
    have ht_err : t * (|A| + 1) ≤ ε := (le_div_iff₀ (by positivity)).1 (min_le_right _ _)
    have htA_le : t * A ≤ t * (|A| + 1) :=
      mul_le_mul_of_nonneg_left (by linarith [le_abs_self A]) ht_pos.le
    linarith
  have huv := half_ineq hu hv hgu
  have hvu := half_ineq hv hu hgv
  rw [norm_sub_rev] at huv
  have hinner_add : ⟪gu, v - u⟫_ℝ + ⟪gv, u - v⟫_ℝ = -⟪gu - gv, u - v⟫_ℝ := by
    rw [show v - u = -(u - v) by abel, inner_neg_right, inner_sub_left]; ring
  have hmu_half : μ / 2 * ‖u - v‖ ^ 2 + μ / 2 * ‖u - v‖ ^ 2 = μ * ‖u - v‖ ^ 2 := by ring
  linarith

/-- Variance identity bounding `‖∑ i, (p i).toReal • df i z‖ ≤ |Gf|` from
`∑ i, (p i).toReal * ‖df i z‖ ^ 2 ≤ Gf ^ 2`. -/
private lemma norm_pmf_sum_subgrad_le {H ι : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    [Fintype ι] (p : PMF ι) {Gf : ℝ} {dfz : ι → H}
    (hGf : ∑ i : ι, (p i).toReal * ‖dfz i‖ ^ 2 ≤ Gf ^ 2) :
    ‖∑ i : ι, (p i).toReal • dfz i‖ ≤ |Gf| := by
  set gF : H := ∑ i : ι, (p i).toReal • dfz i
  have hp1 : ∑ i : ι, (p i).toReal = 1 := PMF.sum_toReal_eq_one p
  have hvar_nn : 0 ≤ ∑ i : ι, (p i).toReal * ‖dfz i - gF‖ ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _)
  have hid : ∑ i : ι, (p i).toReal * ‖dfz i - gF‖ ^ 2 =
      (∑ i : ι, (p i).toReal * ‖dfz i‖ ^ 2) - ‖gF‖ ^ 2 := by
    have hpt (i : ι) : (p i).toReal * ‖dfz i - gF‖ ^ 2 =
        (p i).toReal * ‖dfz i‖ ^ 2 - 2 * ⟪(p i).toReal • dfz i, gF⟫_ℝ +
          (p i).toReal * ‖gF‖ ^ 2 := by
      rw [norm_sub_sq_real, real_inner_smul_left]; ring
    simp_rw [hpt, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
      ← sum_inner, ← Finset.sum_mul, hp1, one_mul]
    rw [show ∑ i : ι, (p i).toReal • dfz i = gF from rfl, real_inner_self_eq_norm_sq]
    ring
  have hsq : ‖gF‖ ^ 2 ≤ |Gf| ^ 2 := by rw [sq_abs]; linarith
  nlinarith [norm_nonneg gF, abs_nonneg Gf]

/-- **Impossibility of global strong convexity with globally bounded subgradients (domain
incompatibility):**
on any `[Nontrivial H]`, no `μ > 0` aggregate objective `fAvg(z) = ∑ i, (p i).toReal * f i z` can
simultaneously be `μ`-strongly convex on `Set.univ` and admit globally bounded subgradients
`∑ i, (p i).toReal * ‖df i z‖ ^ 2 ≤ Gf ^ 2` for all `z : H`. -/
theorem not_strongConvexOn_univ_and_bounded_subgrad_univ {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [Nontrivial H] [Fintype ι]
    (p : PMF ι) {μ Gf : ℝ} (hμ : 0 < μ) {f : ι → H → ℝ} {df : ι → H → H}
    (hf_agg_sc : StrongConvexOn univ μ (fun z ↦ ∑ i : ι, (p i).toReal * f i z))
    (hdf_sub : ∀ (i : ι) (z : H),
      df i z ∈ TauCeti.subdifferential (innerₗ H) (fun u ↦ (f i u : EReal)) z)
    (hGf : ∀ z : H, ∑ i : ι, (p i).toReal * ‖df i z‖ ^ 2 ≤ Gf ^ 2) : False := by
  let fAvg : H → ℝ := fun z ↦ ∑ i : ι, (p i).toReal * f i z
  let gF : H → H := fun z ↦ ∑ i : ι, (p i).toReal • df i z
  have hgF_sub (z w : H) : fAvg z + ⟪gF z, w - z⟫_ℝ ≤ fAvg w := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left
        ((TauCeti.mem_subdifferential_coe_iff (innerₗ H) (f i)).1 (hdf_sub i z) w)
        (ENNReal.toReal_nonneg : 0 ≤ (p i).toReal)
    simp_rw [mul_add, Finset.sum_add_distrib, innerₗ_apply_apply] at hsum
    have hrew : ∑ i : ι, (p i).toReal * ⟪w - z, df i z⟫_ℝ = ⟪gF z, w - z⟫_ℝ := by
      dsimp only [gF]; rw [sum_inner]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_smul_left, real_inner_comm]
    dsimp only [fAvg]; linarith
  obtain ⟨x₀, hx₀⟩ := exists_ne (0 : H)
  have hx₀_pos : 0 < ‖x₀‖ := norm_pos_iff.2 hx₀
  set R : ℝ := (4 * |Gf| + 2) / μ
  have hR_pos : 0 < R := div_pos (by positivity) hμ
  set x : H := (R / ‖x₀‖) • x₀
  have hx_norm : ‖x‖ = R := by
    rw [norm_smul, Real.norm_of_nonneg (div_nonneg hR_pos.le hx₀_pos.le),
      div_mul_cancel₀ _ hx₀_pos.ne']
  have hmono := mul_norm_sq_le_inner_subgrad_sub_of_strongConvexOn_convex convex_univ hf_agg_sc
    (mem_univ x) (mem_univ (0 : H)) (fun w _ ↦ hgF_sub x w) (fun w _ ↦ hgF_sub 0 w)
  rw [sub_zero] at hmono
  have hin : ⟪gF x - gF 0, x⟫_ℝ ≤ 2 * |Gf| * R := by
    have h1 := real_inner_le_norm (gF x - gF 0) x
    have h2 : ‖gF x - gF 0‖ ≤ ‖gF x‖ + ‖gF 0‖ := norm_sub_le _ _
    have hx_le : ‖gF x‖ ≤ |Gf| := norm_pmf_sum_subgrad_le p (hGf x)
    have h0_le : ‖gF 0‖ ≤ |Gf| := norm_pmf_sum_subgrad_le p (hGf 0)
    rw [hx_norm] at h1
    nlinarith
  have hR_le : μ * R ^ 2 ≤ 2 * |Gf| * R := by rw [hx_norm] at hmono; linarith
  have hcontra : μ * R ≤ 2 * |Gf| := by nlinarith
  rw [show μ * R = 4 * |Gf| + 2 by dsimp only [R]; field_simp [hμ.ne']] at hcontra
  linarith [abs_nonneg Gf]

/-- Derives KKT penalty-component subgradients `yStarComp j ∈ ∂φ_j(xStar)` together with a
dual-selected aggregate subgradient `gStar ∈ ∂_{C₀} fAvg(xStar)` satisfying `‖gStar‖ ^ 2 ≤ Gf ^ 2`,
`gStar + m⁻¹ • ∑ j, yStarComp j = 0`, and uniform variance `≤ γ ^ 2 * GStar ^ 2`, from Slater's
condition (`\ref{slater}`), constrained optimality `hmin`, optimality gap `≤ Btilde`, and penalty
threshold `(m : ℝ) * (Btilde / ν) ≤ γ` without external KKT or `σ_⋆` callbacks. -/
private lemma exists_kkt_nonsmooth_subgradients_slater {H ι : Type*}
    [NormedAddCommGroup H] [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype ι]
    {m : ℕ} (hm : 0 < m) (p : PMF ι) {μ ν Btilde γ Gf GStar : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    {f : ι → H → ℝ} {df : ι → H → H} {h : H → EReal}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H} {xTil xStar : H}
    (hf_agg_sc : StrongConvexOn univ μ (fun z ↦ ∑ i : ι, (p i).toReal * f i z))
    (hdf_sub : ∀ (i : ι) (z : H), h z ≠ ⊤ →
      df i z ∈ TauCeti.subdifferential (innerₗ H) (fun u ↦ (f i u : EReal)) z)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hdg : ∀ j : Fin m, HasFDerivAt (g j) (innerSL ℝ (dg j xStar)) xStar)
    (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hmin : IsMinOn (constrainedObj (fun z ↦ ∑ i : ι, (p i).toReal * f i z) h)
      (feasibleSet g) xStar)
    (hgap : (∑ i : ι, (p i).toReal * f i xTil) + (h xTil).toReal -
      (∑ i : ι, (p i).toReal * f i xStar) - (h xStar).toReal ≤ Btilde)
    (hγ : (m : ℝ) * (Btilde / ν) ≤ γ)
    (hG : (m : ℝ)⁻¹ * ∑ j : Fin m, ‖dg j xStar‖ ^ 2 ≤ GStar ^ 2)
    (hGf : ∀ z : H, h z ≠ ⊤ → ∑ i : ι, (p i).toReal * ‖df i z‖ ^ 2 ≤ Gf ^ 2) :
    ∃ (gStar : H) (yStarComp : Fin m → H),
      ‖gStar‖ ^ 2 ≤ Gf ^ 2 ∧
      (∀ u : H, h u ≠ ⊤ →
        (∑ i : ι, (p i).toReal * f i xStar) + ⟪gStar, u - xStar⟫_ℝ ≤
          ∑ i : ι, (p i).toReal * f i u) ∧
      (∀ j : Fin m,
        yStarComp j ∈ TauCeti.subdifferential (innerₗ H) (penaltyComponent h γ g j) xStar) ∧
      (gStar + (m : ℝ)⁻¹ • ∑ j : Fin m, yStarComp j = 0) ∧
      ((m : ℝ)⁻¹ * ∑ j : Fin m,
        ‖yStarComp j - (m : ℝ)⁻¹ • ∑ k : Fin m, yStarComp k‖ ^ 2 ≤ γ ^ 2 * GStar ^ 2) := by
  let fAvg : H → ℝ := fun z ↦ ∑ i : ι, (p i).toReal * f i z
  let C₀ : Set H := {u : H | h u ≠ ⊤}
  have hC₀_conv : Convex ℝ C₀ := TauCeti.convex_setOf_ne_top hh_conv
  have hgF_sub (z : H) (hz : h z ≠ ⊤) (u : H) :
      fAvg z + ⟪∑ i : ι, (p i).toReal • df i z, u - z⟫_ℝ ≤ fAvg u := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left
        ((TauCeti.mem_subdifferential_coe_iff (innerₗ H) (f i)).1 (hdf_sub i z hz) u)
        (ENNReal.toReal_nonneg : 0 ≤ (p i).toReal)
    simp_rw [mul_add, Finset.sum_add_distrib, innerₗ_apply_apply] at hsum
    have hrew : ∑ i : ι, (p i).toReal * ⟪u - z, df i z⟫_ℝ =
        ⟪∑ i : ι, (p i).toReal • df i z, u - z⟫_ℝ := by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_smul_left, real_inner_comm]
    dsimp only [fAvg]; linarith
  have hfAvg_lip_C₀ (z : C₀) (u : H) : fAvg z.1 - |Gf| * ‖u - z.1‖ ≤ fAvg u := by
    have hnorm : ‖∑ i : ι, (p i).toReal • df i z.1‖ ≤ |Gf| :=
      norm_pmf_sum_subgrad_le p (hGf z.1 z.2)
    have hcs := neg_le_of_abs_le ((abs_real_inner_le_norm _ (u - z.1)).trans
      (mul_le_mul_of_nonneg_right hnorm (norm_nonneg _)))
    linarith [hgF_sub z.1 z.2 u]
  have : Nonempty C₀ := ⟨⟨xTil, hxTil_top⟩⟩
  let fTil : H → ℝ := fun u ↦ ⨅ z : C₀, (fAvg z.1 + |Gf| * ‖u - z.1‖)
  have hfTil_bdd (u : H) : BddBelow (Set.range fun z : C₀ ↦ fAvg z.1 + |Gf| * ‖u - z.1‖) := by
    refine ⟨fAvg xTil - |Gf| * ‖u - xTil‖, ?_⟩
    rintro _ ⟨z, rfl⟩
    have htri : ‖z.1 - xTil‖ ≤ ‖u - z.1‖ + ‖u - xTil‖ := by
      simpa only [sub_add_sub_cancel, norm_sub_rev z.1 u] using norm_add_le (z.1 - u) (u - xTil)
    have htri' := mul_le_mul_of_nonneg_left htri (abs_nonneg Gf)
    rw [mul_add] at htri'
    have hlip := hfAvg_lip_C₀ ⟨xTil, hxTil_top⟩ z.1
    dsimp only at hlip ⊢
    linarith
  have lt_iInf_add_pos {u ε : ℝ} (w : H) (hε : 0 < ε)
      (hdef : u = fTil w) : ∃ z : C₀, fAvg z.1 + |Gf| * ‖w - z.1‖ < u + ε := by
    subst hdef
    by_contra! hle
    have hci : fTil w + ε ≤ fTil w := le_ciInf hle
    linarith
  have hfTil_eq {u : H} (hu : h u ≠ ⊤) : fTil u = fAvg u := by
    refine le_antisymm (ciInf_le (hfTil_bdd u) ⟨u, hu⟩ |>.trans_eq (by simp))
      (le_ciInf fun z ↦ ?_)
    have h1 := hfAvg_lip_C₀ ⟨u, hu⟩ z.1
    dsimp only at h1
    rw [norm_sub_rev z.1 u] at h1; linarith
  have hfTil_lip (u v : H) : fTil u - fTil v ≤ |Gf| * ‖u - v‖ := by
    suffices fTil u ≤ fTil v + |Gf| * ‖u - v‖ by linarith
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨z, hz⟩ := lt_iInf_add_pos v hε rfl
    have h1 := ciInf_le (hfTil_bdd u) z
    have htri : ‖u - z.1‖ ≤ ‖u - v‖ + ‖v - z.1‖ := by
      simpa only [sub_add_sub_cancel] using norm_add_le (u - v) (v - z.1)
    nlinarith [abs_nonneg Gf]
  have hfAvg_conv : ConvexOn ℝ univ fAvg := strongConvexOn_zero.1 (hf_agg_sc.mono hμ.le)
  have hfTil_conv : ConvexOn ℝ univ fTil := by
    refine ⟨convex_univ, fun u₁ _ u₂ _ a b ha hb hab ↦ ?_⟩
    rcases eq_or_lt_of_le ha with rfl | ha_pos
    · have hb1 : b = 1 := by linarith
      subst hb1; simp only [zero_smul, zero_add, one_smul, smul_eq_mul, zero_mul, one_mul, le_rfl]
    rcases eq_or_lt_of_le hb with rfl | hb_pos
    · have ha1 : a = 1 := by linarith
      subst ha1; simp only [zero_smul, add_zero, one_smul, smul_eq_mul, zero_mul, one_mul, le_rfl]
    refine le_of_forall_pos_le_add fun ε hε ↦ ?_
    obtain ⟨z₁, hz₁⟩ := lt_iInf_add_pos u₁ (div_pos hε (by positivity : 0 < 2 * a)) rfl
    obtain ⟨z₂, hz₂⟩ := lt_iInf_add_pos u₂ (div_pos hε (by positivity : 0 < 2 * b)) rfl
    have hz_mem : a • z₁.1 + b • z₂.1 ∈ C₀ := hC₀_conv z₁.2 z₂.2 ha hb hab
    have h1 := ciInf_le (hfTil_bdd (a • u₁ + b • u₂)) ⟨a • z₁.1 + b • z₂.1, hz_mem⟩
    have hfc := hfAvg_conv.2 (mem_univ z₁.1) (mem_univ z₂.1) ha hb hab
    have hnorm : ‖(a • u₁ + b • u₂) - (a • z₁.1 + b • z₂.1)‖ ≤
        a * ‖u₁ - z₁.1‖ + b * ‖u₂ - z₂.1‖ := by
      rw [show (a • u₁ + b • u₂) - (a • z₁.1 + b • z₂.1) =
        a • (u₁ - z₁.1) + b • (u₂ - z₂.1) by module]
      refine (norm_add_le _ _).trans_eq ?_
      rw [norm_smul, Real.norm_of_nonneg ha, norm_smul, Real.norm_of_nonneg hb]
    have hnorm' := mul_le_mul_of_nonneg_left hnorm (abs_nonneg Gf)
    have ha_err : a * (fAvg z₁.1 + |Gf| * ‖u₁ - z₁.1‖) ≤ a * fTil u₁ + ε / 2 := by
      have hm := mul_le_mul_of_nonneg_left hz₁.le ha
      have he : a * (ε / (2 * a)) = ε / 2 := by field_simp [ha_pos.ne']
      linarith
    have hb_err : b * (fAvg z₂.1 + |Gf| * ‖u₂ - z₂.1‖) ≤ b * fTil u₂ + ε / 2 := by
      have hm := mul_le_mul_of_nonneg_left hz₂.le hb
      have he : b * (ε / (2 * b)) = ε / 2 := by field_simp [hb_pos.ne']
      linarith
    simp only [smul_eq_mul] at hfc ⊢
    linarith
  have hobj_eq : constrainedObj fTil h = constrainedObj fAvg h := by
    ext u
    by_cases hu : h u = ⊤
    · simp [constrainedObj_def, hu]
    · simp [constrainedObj_def, hfTil_eq hu]
  have hmin' : IsMinOn (constrainedObj fTil h) (feasibleSet g) xStar := hobj_eq ▸ hmin
  have hgap' : fTil xTil + (h xTil).toReal - fTil xStar - (h xStar).toReal ≤ Btilde := by
    rwa [hfTil_eq hxTil_top, hfTil_eq hxStar_top]
  obtain ⟨lamStar, hlam_nn, hcompl, _, hlag⟩ :=
    exists_slater_multipliers hfTil_conv hh_prop hh_conv hg_conv hν hxTil_top hxTil_slater
      hxStar_feas hxStar_top hmin' hgap'
  let f₁ : H → EReal := fun u ↦ h u + ((∑ j : Fin m, lamStar j * g j u : ℝ) : EReal)
  let f₂ : H → EReal := fun u ↦ (fTil u : EReal)
  have hf₁_bot (u : H) : f₁ u ≠ ⊥ := EReal.add_ne_bot_iff.2 ⟨hh_prop.ne_bot u, EReal.coe_ne_bot _⟩
  have hf₂_bot (u : H) : f₂ u ≠ ⊥ := EReal.coe_ne_bot _
  have hf₁_epi : Convex ℝ {p : H × ℝ | f₁ p.1 ≤ p.2} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq] at hp hq ⊢
    have hp_h : h p.1 ≠ ⊤ := fun ht ↦
      EReal.coe_ne_top p.2 (top_le_iff.1 ((by
        rw [show f₁ p.1 = ⊤ by simp [f₁, ht, EReal.top_add_of_ne_bot]] : f₁ p.1 = ⊤) ▸ hp))
    have hq_h : h q.1 ≠ ⊤ := fun ht ↦
      EReal.coe_ne_top q.2 (top_le_iff.1 ((by
        rw [show f₁ q.1 = ⊤ by simp [f₁, ht, EReal.top_add_of_ne_bot]] : f₁ q.1 = ⊤) ▸ hq))
    have hp' : (h p.1).toReal + ∑ j : Fin m, lamStar j * g j p.1 ≤ p.2 := by
      dsimp only [f₁] at hp
      rw [← EReal.coe_toReal hp_h (hh_prop.ne_bot p.1), ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hp
      exact hp
    have hq' : (h q.1).toReal + ∑ j : Fin m, lamStar j * g j q.1 ≤ q.2 := by
      dsimp only [f₁] at hq
      rw [← EReal.coe_toReal hq_h (hh_prop.ne_bot q.1), ← EReal.coe_add,
        EReal.coe_le_coe_iff] at hq
      exact hq
    have hcomb := TauCeti.le_coe_of_convex_epigraph hh_conv hp_h hq_h ha hb hab
    have hg_sum : ∑ j : Fin m, lamStar j * g j (a • p.1 + b • q.1) ≤
        a * ∑ j : Fin m, lamStar j * g j p.1 + b * ∑ j : Fin m, lamStar j * g j q.1 := by
      have hterm (j : Fin m) : lamStar j * g j (a • p.1 + b • q.1) ≤
          a * (lamStar j * g j p.1) + b * (lamStar j * g j q.1) := by
        have hgj := (hg_conv j).2 (mem_univ p.1) (mem_univ q.1) ha hb hab
        simp only [smul_eq_mul] at hgj
        nlinarith [mul_le_mul_of_nonneg_left hgj (hlam_nn j)]
      simpa only [Finset.mul_sum, Finset.sum_add_distrib] using Finset.sum_le_sum fun j _ ↦ hterm j
    change h (a • p.1 + b • q.1) +
        ((∑ j : Fin m, lamStar j * g j (a • p.1 + b • q.1) : ℝ) : EReal) ≤
      ((a * p.2 + b * q.2 : ℝ) : EReal)
    refine (add_le_add hcomb (EReal.coe_le_coe_iff.2 hg_sum)).trans ?_
    rw [← EReal.coe_add, EReal.coe_le_coe_iff]
    linarith [mul_le_mul_of_nonneg_left hp' ha, mul_le_mul_of_nonneg_left hq' hb]
  have hf₂_epi : Convex ℝ {p : H × ℝ | f₂ p.1 ≤ p.2} := by
    intro p hp q hq a b ha hb hab
    simp only [Set.mem_ofPred_eq, f₂, EReal.coe_le_coe_iff, Prod.fst_add, Prod.smul_fst,
      Prod.snd_add, Prod.smul_snd, smul_eq_mul] at hp hq ⊢
    exact (hfTil_conv.2 (mem_univ p.1) (mem_univ q.1) ha hb hab).trans (by
      simp only [smul_eq_mul]; nlinarith)
  have hqual : TauCeti.HasFenchelQualification f₁ f₂ (ContinuousLinearMap.id ℝ H) := by
    refine TauCeti.hasFenchelQualification_iff.2 ⟨hf₁_bot, hf₂_bot, xStar, Metric.ball xStar 1,
      fTil xStar + |Gf|, Metric.ball_mem_nhds xStar one_pos,
      EReal.add_ne_top hxStar_top (EReal.coe_ne_top _), fun u hu ↦ EReal.coe_le_coe_iff.2 ?_⟩
    have hdist : ‖u - xStar‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hu
    have h1 := hfTil_lip u xStar
    nlinarith [abs_nonneg Gf]
  have hsum_prop : TauCeti.IsProper (fun u ↦ f₁ u + f₂ u) :=
    TauCeti.isProper_iff.2 ⟨fun u ↦ EReal.add_ne_bot_iff.2 ⟨hf₁_bot u, hf₂_bot u⟩, xStar,
      EReal.add_ne_top (EReal.add_ne_top hxStar_top (EReal.coe_ne_top _)) (EReal.coe_ne_top _)⟩
  have hzero_mem : (0 : StrongDual ℝ H) ∈
      TauCeti.subdifferential TauCeti.strongDualPairing (fun u ↦ f₁ u + f₂ u) xStar := by
    refine (TauCeti.zero_mem_subdifferential_iff_isMinOn TauCeti.strongDualPairing
      hsum_prop xStar).2 (isMinOn_univ_iff.2 fun u ↦ ?_)
    by_cases hu : h u = ⊤
    · simp only [f₁, f₂, hu]
      rw [EReal.top_add_of_ne_bot (EReal.coe_ne_bot _),
        EReal.top_add_of_ne_bot (hf₂_bot u)]
      exact le_top
    · have hl := hlag u hu
      have hzero_sum : ∑ j : Fin m, lamStar j * g j xStar = 0 :=
        Finset.sum_eq_zero fun j _ ↦ hcompl j
      dsimp only [f₁, f₂]
      rw [← EReal.coe_toReal hxStar_top (hh_prop.ne_bot xStar),
        ← EReal.coe_toReal hu (hh_prop.ne_bot u),
        hzero_sum, EReal.coe_zero, add_zero, ← EReal.coe_add, ← EReal.coe_add, ← EReal.coe_add,
        EReal.coe_le_coe_iff]
      linarith
  rw [hqual.subdifferential_add_eq hf₁_epi hf₂_epi xStar] at hzero_mem
  obtain ⟨w₁, hw₁, w₂, hw₂, hsum_w⟩ := Set.mem_add.1 hzero_mem
  have hw₁_eq : w₁ = -w₂ := eq_neg_of_add_eq_zero_left hsum_w
  subst hw₁_eq
  set gStar : H := (InnerProductSpace.toDual ℝ H).symm w₂
  have hgStar_apply (v : H) : w₂ v = ⟪gStar, v⟫_ℝ :=
    (InnerProductSpace.toDual_symm_apply).symm
  have hfTil_sub (u : H) : fTil xStar + ⟪gStar, u - xStar⟫_ℝ ≤ fTil u := by
    have h1 := TauCeti.add_le_of_mem_subdifferential TauCeti.strongDualPairing hw₂ u
    rwa [TauCeti.strongDualPairing_apply, hgStar_apply, ← EReal.coe_add,
      EReal.coe_le_coe_iff] at h1
  have hgStar_norm : ‖gStar‖ ^ 2 ≤ Gf ^ 2 := by
    have htest := hfTil_sub (xStar + gStar)
    rw [add_sub_cancel_left, real_inner_self_eq_norm_sq] at htest
    have h2 : ‖gStar‖ ^ 2 ≤ |Gf| * ‖gStar‖ := by
      calc ‖gStar‖ ^ 2 ≤ fTil (xStar + gStar) - fTil xStar := by linarith
        _ ≤ |Gf| * ‖(xStar + gStar) - xStar‖ := hfTil_lip _ _
        _ = |Gf| * ‖gStar‖ := by rw [add_sub_cancel_left]
    by_cases h0 : ‖gStar‖ = 0
    · rw [h0]; simp [sq_nonneg]
    · have hnorm_le : ‖gStar‖ ≤ |Gf| := by nlinarith [norm_pos_iff.2 (norm_ne_zero_iff.1 h0)]
      have hsq : ‖gStar‖ ^ 2 ≤ |Gf| ^ 2 := by nlinarith [norm_nonneg gStar, abs_nonneg Gf]
      rwa [sq_abs] at hsq
  have hgStar_C₀ (u : H) (hu : h u ≠ ⊤) : fAvg xStar + ⟪gStar, u - xStar⟫_ℝ ≤ fAvg u := by
    simpa only [hfTil_eq hxStar_top, hfTil_eq hu] using hfTil_sub u
  let linF : H → ℝ := fun u ↦ ⟪gStar, u⟫_ℝ
  have hlin_conv : ConvexOn ℝ univ linF := (innerSL ℝ gStar).toLinearMap.convexOn convex_univ
  have hlin_fderiv : HasFDerivAt linF (innerSL ℝ gStar) xStar := (innerSL ℝ gStar).hasFDerivAt
  have hlin_min : IsMinOn (constrainedObj linF h) (feasibleSet g) xStar := by
    refine isMinOn_iff.2 fun u hu ↦ ?_
    by_cases hu_top : h u = ⊤
    · simp [constrainedObj_def, hu_top]
    · have hsub := TauCeti.add_le_of_mem_subdifferential TauCeti.strongDualPairing hw₁ u
      have hzero_sum : ∑ j : Fin m, lamStar j * g j xStar = 0 :=
        Finset.sum_eq_zero fun j _ ↦ hcompl j
      have hf1_xStar : f₁ xStar = ((h xStar).toReal : EReal) := by
        simp only [f₁, hzero_sum, EReal.coe_zero, add_zero]
        exact (EReal.coe_toReal hxStar_top (hh_prop.ne_bot xStar)).symm
      have hf1_u : f₁ u = (((h u).toReal + ∑ j : Fin m, lamStar j * g j u : ℝ) : EReal) := by
        dsimp only [f₁]
        conv_lhs => rw [← EReal.coe_toReal hu_top (hh_prop.ne_bot u), ← EReal.coe_add]
      rw [hf1_xStar, hf1_u, TauCeti.strongDualPairing_apply, neg_apply,
        hgStar_apply, ← EReal.coe_add, EReal.coe_le_coe_iff] at hsub
      have hnonpos : ∑ j : Fin m, lamStar j * g j u ≤ 0 := Finset.sum_nonpos fun j _ ↦
        mul_nonpos_of_nonneg_of_nonpos (hlam_nn j) (mem_feasibleSet_iff.1 hu j)
      rw [← EReal.coe_toReal (constrainedObj_ne_top_iff.2 hxStar_top)
          (constrainedObj_ne_bot (hh_prop.ne_bot xStar)),
        ← EReal.coe_toReal (constrainedObj_ne_top_iff.2 hu_top)
          (constrainedObj_ne_bot (hh_prop.ne_bot u)),
        EReal.coe_le_coe_iff, constrainedObj_toReal hxStar_top (hh_prop.ne_bot xStar),
        constrainedObj_toReal hu_top (hh_prop.ne_bot u)]
      dsimp only [linF]
      rw [inner_sub_right] at hsub
      linarith
  have hlin_gap : linF xTil + (h xTil).toReal - linF xStar - (h xStar).toReal ≤ Btilde := by
    have htil := hgStar_C₀ xTil hxTil_top
    dsimp only [linF]; rw [inner_sub_right] at htil; linarith
  obtain ⟨_, _, _, yStarComp, _, _, _, hy_sub, _, hkkt_zero, _, hy_var⟩ :=
    exists_kkt_penaltyComponent_subgradients (df := fun _ ↦ gStar) hm hlin_conv hh_prop hh_conv
      hg_conv hν hxTil_top hxTil_slater hxStar_feas hxStar_top hlin_min hlin_gap hγ
      hlin_fderiv hdg
  exact ⟨gStar, yStarComp, hgStar_norm, hgStar_C₀, hy_sub, hkkt_zero,
    hy_var.trans (mul_le_mul_of_nonneg_left hG (sq_nonneg γ))⟩

/-- Expected drift helper for the non-smooth strongly convex analysis using a dual-selected
KKT aggregate subgradient `gStar` with `‖gStar‖ ^ 2 ≤ Gf ^ 2`. -/
private lemma hpsStep_nonsmooth_drift_le {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype ι] {m : ℕ} (hm : 0 < m) (p : PMF ι)
    {μ γ Lg Gf GStar : ℝ} {df : ι → H → H} {h : H → EReal}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H} {η : ℝ≥0}
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h) (hγ : 0 ≤ γ) (hη : 0 < η)
    (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    {xStar gStar : H} (hxStar_top : h xStar ≠ ⊤) (hgStar_norm : ‖gStar‖ ^ 2 ≤ Gf ^ 2)
    {yStarComp : Fin m → H}
    (hy_sub : ∀ j : Fin m,
      yStarComp j ∈ TauCeti.subdifferential (innerₗ H) (penaltyComponent h γ g j) xStar)
    (hkkt : gStar + (m : ℝ)⁻¹ • ∑ j : Fin m, yStarComp j = 0)
    (hy_var : (m : ℝ)⁻¹ * ∑ j : Fin m,
      ‖yStarComp j - (m : ℝ)⁻¹ • ∑ k : Fin m, yStarComp k‖ ^ 2 ≤ γ ^ 2 * GStar ^ 2)
    {x : H} (hGf_x : ∑ i : ι, (p i).toReal * ‖df i x‖ ^ 2 ≤ Gf ^ 2)
    (hmono : μ * ‖x - xStar‖ ^ 2 ≤
      ⟪(∑ i : ι, (p i).toReal • df i x) - gStar, x - xStar⟫_ℝ) :
    let q := @PMF.uniformFintype (Fin m) _ ⟨⟨0, hm⟩⟩
    ∑ ij : ι × Fin m, (p.prod q ij).toReal *
        ‖hpsStep df h γ g dg η x ij.1 ij.2 - xStar‖ ^ 2 ≤
      (1 - 2 * (η : ℝ) * μ) * ‖x - xStar‖ ^ 2 -
        (1 / 2 - (η : ℝ) * γ * Lg) *
          ∑ ij : ι × Fin m, (p.prod q ij).toReal *
            ‖hpsStep df h γ g dg η x ij.1 ij.2 - x‖ ^ 2 +
        (η : ℝ) ^ 2 * (2 * γ ^ 2 * GStar ^ 2 + 8 * Gf ^ 2) := by
  intro q
  have hη_pos : (0 : ℝ) < (η : ℝ) := NNReal.coe_pos.2 hη
  have hη_ne : (η : ℝ) ≠ 0 := hη_pos.ne'
  have hp1 : ∑ i : ι, (p i).toReal = 1 := PMF.sum_toReal_eq_one p
  have hq1 : ∑ j : Fin m, (q j).toReal = 1 := PMF.sum_toReal_eq_one q
  have hqp1 : ∑ ij : ι × Fin m, (p.prod q ij).toReal = 1 := PMF.sum_toReal_eq_one (p.prod q)
  set yStarAvg : H := (m : ℝ)⁻¹ • ∑ k : Fin m, yStarComp k
  set step : ι → Fin m → H := fun i j ↦ hpsStep df h γ g dg η x i j
  set tail : ι → Fin m → ℝ := fun i j ↦
    2 * (η : ℝ) * ⟪df i x - gStar, x - step i j⟫_ℝ +
      2 * (η : ℝ) * ⟪yStarComp j - yStarAvg, x - step i j⟫_ℝ
  have two_eta_inner (u v : H) :
      2 * (η : ℝ) * ⟪u, v⟫_ℝ ≤ 2 * (η : ℝ) ^ 2 * ‖u‖ ^ 2 + 1 / 2 * ‖v‖ ^ 2 := by
    have hy := mul_le_mul_of_nonneg_left
      (inner_le_young u v (by positivity : (0 : ℝ) < 2 * (η : ℝ))) (by positivity : (0 : ℝ) ≤ 2 * η)
    have hrew : 2 * (η : ℝ) * (2 * (η : ℝ) / 2 * ‖u‖ ^ 2 +
        1 / (2 * (2 * (η : ℝ))) * ‖v‖ ^ 2) =
        2 * (η : ℝ) ^ 2 * ‖u‖ ^ 2 + 1 / 2 * ‖v‖ ^ 2 := by field_simp [hη_ne]
    linarith
  have hpt (ij : ι × Fin m) :
      ‖step ij.1 ij.2 - xStar‖ ^ 2 ≤
        ‖x - xStar‖ ^ 2 - (1 - (η : ℝ) * γ * Lg) * ‖step ij.1 ij.2 - x‖ ^ 2 +
          2 * (η : ℝ) * ⟪df ij.1 x + yStarComp ij.2, xStar - x⟫_ℝ + tail ij.1 ij.2 := by
    have hdet := hpsStep_sq_dist_le (df := df) (i := ij.1) hh_prop hh_conv hh_lsc hγ hη
      (hg_conv ij.2) (hg_smooth ij.2) hxStar_top x
    dsimp only at hdet
    have hpen := penaltyComponent_toReal_sub_le_inner (w := step ij.1 ij.2) (hy_sub ij.2)
      (h_hpsStep_ne_top (df := df) (g := g) (dg := dg) hh_prop hh_conv hh_lsc hγ hη x ij.1 ij.2)
    have hpen_split : ⟪yStarComp ij.2, xStar - step ij.1 ij.2⟫_ℝ =
        ⟪yStarComp ij.2, xStar - x⟫_ℝ + ⟪yStarComp ij.2, x - step ij.1 ij.2⟫_ℝ := by
      rw [← inner_add_right]; congr 1; abel
    have hsum_vec : df ij.1 x + yStarComp ij.2 =
        (df ij.1 x - gStar) + (yStarComp ij.2 - yStarAvg) := by
      rw [show df ij.1 x + yStarComp ij.2 = df ij.1 x + yStarComp ij.2 - (gStar + yStarAvg) by
        rw [hkkt, sub_zero]]; abel
    have hcomb1 : 2 * (η : ℝ) * ⟪df ij.1 x, xStar - x⟫_ℝ +
        2 * (η : ℝ) * ⟪yStarComp ij.2, xStar - x⟫_ℝ =
        2 * (η : ℝ) * ⟪df ij.1 x + yStarComp ij.2, xStar - x⟫_ℝ := by rw [inner_add_left]; ring
    have hcomb2 : 2 * (η : ℝ) * ⟪yStarComp ij.2, x - step ij.1 ij.2⟫_ℝ +
        2 * (η : ℝ) * ⟪df ij.1 x, x - step ij.1 ij.2⟫_ℝ = tail ij.1 ij.2 := by
      dsimp only [tail]
      rw [add_comm (2 * (η : ℝ) * ⟪yStarComp ij.2, _⟫_ℝ), ← mul_add, ← inner_add_left,
        hsum_vec, inner_add_left, mul_add]
    have hpen_mul := mul_le_mul_of_nonneg_left hpen (by positivity : (0 : ℝ) ≤ 2 * (η : ℝ))
    rw [hpen_split, mul_add] at hpen_mul
    dsimp only [step] at hcomb1 hcomb2 hpen_mul ⊢; linarith
  have hrow_young (i : ι) :
      ∑ j : Fin m, (q j).toReal * tail i j ≤
        1 / 2 * ∑ j : Fin m, (q j).toReal * ‖step i j - x‖ ^ 2 +
          2 * (η : ℝ) ^ 2 * ‖df i x - gStar‖ ^ 2 +
          2 * (η : ℝ) ^ 2 * ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖yStarComp j - yStarAvg‖ ^ 2) := by
    set u_i : H := df i x - gStar
    set d_i : H := ∑ j : Fin m, (q j).toReal • (x - step i j)
    have hfirst_eq : ∑ j : Fin m, (q j).toReal * (2 * (η : ℝ) * ⟪u_i, x - step i j⟫_ℝ) =
        2 * (η : ℝ) * ⟪u_i, d_i⟫_ℝ := by
      dsimp only [d_i]; rw [inner_sum, Finset.mul_sum]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_smul_right]; ring
    have hy_mean_zero : ∑ j : Fin m, (q j).toReal • (yStarComp j - yStarAvg) = 0 := by
      simp_rw [smul_sub, Finset.sum_sub_distrib, ← Finset.sum_smul, hq1, one_smul]
      dsimp only [q, yStarAvg]
      simp_rw [@uniformFintype_fin_apply_toReal m ⟨⟨0, hm⟩⟩, ← Finset.smul_sum]
      exact sub_self _
    have hsecond_eq :
        ∑ j : Fin m, (q j).toReal * (2 * (η : ℝ) * ⟪yStarComp j - yStarAvg, x - step i j⟫_ℝ) =
          ∑ j : Fin m, (q j).toReal *
            (2 * (η : ℝ) * ⟪yStarComp j - yStarAvg, (x - step i j) - d_i⟫_ℝ) := by
      have hdiff :
          ∑ j : Fin m, (q j).toReal * (2 * (η : ℝ) * ⟪yStarComp j - yStarAvg, x - step i j⟫_ℝ) -
            ∑ j : Fin m, (q j).toReal *
              (2 * (η : ℝ) * ⟪yStarComp j - yStarAvg, (x - step i j) - d_i⟫_ℝ) =
          2 * (η : ℝ) * ⟪∑ j : Fin m, (q j).toReal • (yStarComp j - yStarAvg), d_i⟫_ℝ := by
        rw [← Finset.sum_sub_distrib, sum_inner, Finset.mul_sum]
        refine Finset.sum_congr rfl fun j _ ↦ ?_
        rw [real_inner_smul_left, ← mul_sub, ← mul_sub, ← inner_sub_right,
          show (x - step i j) - ((x - step i j) - d_i) = d_i by abel]; ring
      rw [hy_mean_zero, inner_zero_left, mul_zero] at hdiff; exact sub_eq_zero.1 hdiff
    have hsecond_le :
        ∑ j : Fin m, (q j).toReal *
            (2 * (η : ℝ) * ⟪yStarComp j - yStarAvg, (x - step i j) - d_i⟫_ℝ) ≤
          2 * (η : ℝ) ^ 2 * ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖yStarComp j - yStarAvg‖ ^ 2) +
            1 / 2 * ∑ j : Fin m, (q j).toReal * ‖(x - step i j) - d_i‖ ^ 2 := by
      refine (Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left
        (two_eta_inner (yStarComp j - yStarAvg) ((x - step i j) - d_i))
        ENNReal.toReal_nonneg).trans_eq ?_
      simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
      · dsimp only [q]; simp_rw [@uniformFintype_fin_apply_toReal m ⟨⟨0, hm⟩⟩]
        rw [Finset.mul_sum, Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
    have hpythag : ‖d_i‖ ^ 2 + ∑ j : Fin m, (q j).toReal * ‖(x - step i j) - d_i‖ ^ 2 =
        ∑ j : Fin m, (q j).toReal * ‖step i j - x‖ ^ 2 := by
      have h1 (j : Fin m) : (q j).toReal * ‖(x - step i j) - d_i‖ ^ 2 =
          (q j).toReal * ‖step i j - x‖ ^ 2 -
            2 * ⟪(q j).toReal • (x - step i j), d_i⟫_ℝ + (q j).toReal * ‖d_i‖ ^ 2 := by
        rw [norm_sub_sq_real, norm_sub_rev x (step i j), real_inner_smul_left]; ring
      have hinner_d : ∑ j : Fin m, ⟪(q j).toReal • (x - step i j), d_i⟫_ℝ = ‖d_i‖ ^ 2 := by
        rw [← sum_inner]; exact real_inner_self_eq_norm_sq d_i
      simp_rw [h1, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.mul_sum,
        ← Finset.sum_mul, hinner_d, hq1, one_mul]; ring
    dsimp only [tail]; simp_rw [mul_add, Finset.sum_add_distrib]
    linarith [hfirst_eq, two_eta_inner u_i d_i, hsecond_eq, hsecond_le, hpythag]
  have hsum_pt := Finset.sum_le_sum fun ij (_ : ij ∈ Finset.univ) ↦
    mul_le_mul_of_nonneg_left (hpt ij) (ENNReal.toReal_nonneg : 0 ≤ (p.prod q ij).toReal)
  have hterm_inner :
      ∑ ij : ι × Fin m,
          (p.prod q ij).toReal * (2 * (η : ℝ) * ⟪df ij.1 x + yStarComp ij.2, xStar - x⟫_ℝ) =
        -2 * (η : ℝ) * ⟪(∑ i : ι, (p i).toReal • df i x) - gStar, x - xStar⟫_ℝ := by
    have hfub :
        ∑ ij : ι × Fin m, (p.prod q ij).toReal * ⟪df ij.1 x + yStarComp ij.2, xStar - x⟫_ℝ =
          ∑ i : ι, (p i).toReal * ⟪df i x, xStar - x⟫_ℝ +
            ∑ j : Fin m, (q j).toReal * ⟪yStarComp j, xStar - x⟫_ℝ := by
      rw [Fintype.sum_prod_type]
      simp_rw [pmf_prod_apply_toReal, inner_add_left, mul_add, Finset.sum_add_distrib]; congr 1
      · refine Finset.sum_congr rfl fun _ _ ↦ ?_
        simp_rw [mul_assoc, ← Finset.mul_sum, ← Finset.sum_mul, hq1, one_mul]
      · rw [Finset.sum_comm]; refine Finset.sum_congr rfl fun _ _ ↦ ?_
        simp_rw [mul_assoc, ← Finset.sum_mul, hp1, one_mul]
    have hy_avg_inner : ∑ j : Fin m, (q j).toReal * ⟪yStarComp j, xStar - x⟫_ℝ =
        -⟪gStar, xStar - x⟫_ℝ := by
      have h1 : ∑ j : Fin m, (q j).toReal * ⟪yStarComp j, xStar - x⟫_ℝ =
          ⟪yStarAvg, xStar - x⟫_ℝ := by
        dsimp only [q, yStarAvg]
        simp_rw [@uniformFintype_fin_apply_toReal m ⟨⟨0, hm⟩⟩, ← real_inner_smul_left,
          ← sum_inner, ← Finset.smul_sum]
      rw [h1, eq_neg_of_add_eq_zero_right hkkt, inner_neg_left]
    have hdf_inner : ∑ i : ι, (p i).toReal * ⟪df i x, xStar - x⟫_ℝ =
        ⟪∑ i : ι, (p i).toReal • df i x, xStar - x⟫_ℝ := by
      rw [sum_inner]; exact Finset.sum_congr rfl fun _ _ ↦ (real_inner_smul_left _ _ _).symm
    rw [show ∑ ij : ι × Fin m,
        (p.prod q ij).toReal * (2 * (η : ℝ) * ⟪df ij.1 x + yStarComp ij.2, xStar - x⟫_ℝ) =
      2 * (η : ℝ) * ∑ ij : ι × Fin m,
        (p.prod q ij).toReal * ⟪df ij.1 x + yStarComp ij.2, xStar - x⟫_ℝ by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring,
      hfub, hy_avg_inner, hdf_inner]
    rw [show xStar - x = -(x - xStar) by abel, inner_neg_right, inner_neg_right, inner_sub_left]
    ring
  have hyoung_total :
      ∑ ij : ι × Fin m, (p.prod q ij).toReal * tail ij.1 ij.2 ≤
        1 / 2 * ∑ ij : ι × Fin m, (p.prod q ij).toReal * ‖step ij.1 ij.2 - x‖ ^ 2 +
          2 * (η : ℝ) ^ 2 * ∑ i : ι, (p i).toReal * ‖df i x - gStar‖ ^ 2 +
          2 * (η : ℝ) ^ 2 * ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖yStarComp j - yStarAvg‖ ^ 2) := by
    rw [Fintype.sum_prod_type]
    have hsum_i := Finset.sum_le_sum fun (i : ι) (_ : i ∈ (Finset.univ : Finset ι)) ↦
      mul_le_mul_of_nonneg_left (hrow_young i) (ENNReal.toReal_nonneg : 0 ≤ (p i).toReal)
    have hlhs : ∑ i : ι, (p i).toReal * ∑ j : Fin m, (q j).toReal * tail i j =
        ∑ i : ι, ∑ j : Fin m, (p.prod q (i, j)).toReal * tail i j := by
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun j _ ↦ by rw [pmf_prod_apply_toReal]; ring
    have hrhs :
        ∑ i : ι, (p i).toReal *
            (1 / 2 * ∑ j : Fin m, (q j).toReal * ‖step i j - x‖ ^ 2 +
              2 * (η : ℝ) ^ 2 * ‖df i x - gStar‖ ^ 2 +
              2 * (η : ℝ) ^ 2 * ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖yStarComp j - yStarAvg‖ ^ 2)) =
          1 / 2 * ∑ ij : ι × Fin m, (p.prod q ij).toReal * ‖step ij.1 ij.2 - x‖ ^ 2 +
            2 * (η : ℝ) ^ 2 * ∑ i : ι, (p i).toReal * ‖df i x - gStar‖ ^ 2 +
            2 * (η : ℝ) ^ 2 * ((m : ℝ)⁻¹ * ∑ j : Fin m, ‖yStarComp j - yStarAvg‖ ^ 2) := by
      simp_rw [mul_add, Finset.sum_add_distrib]; congr 1
      · congr 1
        · rw [Fintype.sum_prod_type, Finset.mul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
          rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ ↦ by rw [pmf_prod_apply_toReal]; ring
        · rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring
      · rw [← Finset.sum_mul, hp1, one_mul]
    rwa [hlhs, hrhs] at hsum_i
  have hsum_pt_rew :
      ∑ ij : ι × Fin m, (p.prod q ij).toReal *
          (‖x - xStar‖ ^ 2 - (1 - (η : ℝ) * γ * Lg) * ‖step ij.1 ij.2 - x‖ ^ 2 +
            2 * (η : ℝ) * ⟪df ij.1 x + yStarComp ij.2, xStar - x⟫_ℝ + tail ij.1 ij.2) =
        ‖x - xStar‖ ^ 2 -
          (1 - (η : ℝ) * γ * Lg) *
            ∑ ij : ι × Fin m, (p.prod q ij).toReal * ‖step ij.1 ij.2 - x‖ ^ 2 -
          2 * (η : ℝ) * ⟪(∑ i : ι, (p i).toReal • df i x) - gStar, x - xStar⟫_ℝ +
          ∑ ij : ι × Fin m, (p.prod q ij).toReal * tail ij.1 ij.2 := by
    simp_rw [mul_add, mul_sub, Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul,
      hqp1, one_mul]
    rw [show ∑ ij : ι × Fin m,
        (p.prod q ij).toReal * ((1 - (η : ℝ) * γ * Lg) * ‖step ij.1 ij.2 - x‖ ^ 2) =
      (1 - (η : ℝ) * γ * Lg) *
        ∑ ij : ι × Fin m, (p.prod q ij).toReal * ‖step ij.1 ij.2 - x‖ ^ 2 by
      rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun _ _ ↦ by ring, hterm_inner]; ring
  rw [hsum_pt_rew] at hsum_pt
  have hdiff_bound : ∑ i : ι, (p i).toReal * ‖df i x - gStar‖ ^ 2 ≤ 4 * Gf ^ 2 := by
    have hsum :
        ∑ i : ι, (p i).toReal * ‖df i x - gStar‖ ^ 2 ≤
          ∑ i : ι, ((p i).toReal * (2 * ‖df i x‖ ^ 2) + (p i).toReal * (2 * ‖gStar‖ ^ 2)) :=
      Finset.sum_le_sum fun i _ ↦ by
        have h1 : ‖df i x - gStar‖ ^ 2 ≤ 2 * ‖df i x‖ ^ 2 + 2 * ‖gStar‖ ^ 2 := by
          simpa [sub_eq_add_neg] using norm_add_sq_le_two_mul (df i x) (-gStar)
        have hm := mul_le_mul_of_nonneg_left h1 (ENNReal.toReal_nonneg : 0 ≤ (p i).toReal)
        linarith
    have hpull (φ : ι → ℝ) :
        ∑ i : ι, (p i).toReal * (2 * φ i) = 2 * ∑ i : ι, (p i).toReal * φ i := by
      rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun _ _ ↦ by ring
    rw [Finset.sum_add_distrib, hpull, hpull, ← Finset.sum_mul, hp1, one_mul] at hsum
    linarith
  have hm_mono := mul_le_mul_of_nonneg_left hmono (by positivity : (0 : ℝ) ≤ 2 * (η : ℝ))
  have hm_df := mul_le_mul_of_nonneg_left hdiff_bound (by positivity : (0 : ℝ) ≤ 2 * (η : ℝ) ^ 2)
  have hm_y := mul_le_mul_of_nonneg_left hy_var (by positivity : (0 : ℝ) ≤ 2 * (η : ℝ) ^ 2)
  dsimp only [step] at hsum_pt hyoung_total
  linarith

/-- **Single-step expected squared-distance recursion for non-smooth strongly convex `f`
(Supplementary Section C, `\eqref{hps-ns}`–`\eqref{hps-ns2}`):** under
Slater's condition (`\ref{slater}`), optimality `hmin`, penalty threshold
`(m : ℝ) * (Btilde / ν) ≤ γ`, domain-scoped subgradient membership and boundedness
`∑ i, (p i).toReal * ‖df i z‖ ^ 2 ≤ Gf ^ 2` for `h z ≠ ⊤`, aggregate `μ`-strong convexity,
and `η ≤ (hpsNonsmoothTildeL γ Lg μ)⁻¹`, every `x` with `h x ≠ ⊤` satisfies
`𝔼[‖hpsStep ... - xStar‖ ^ 2] ≤ (1 - 2 * η * μ) * ‖x - xStar‖ ^ 2 +
η ^ 2 * (2 * γ ^ 2 * GStar ^ 2 + 8 * Gf ^ 2)`. -/
theorem hpsStep_nonsmooth_expected_sq_dist_le {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype ι] {m : ℕ} (hm : 0 < m) (p : PMF ι)
    {μ Lg ν Btilde γ GStar Gf : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    {f : ι → H → ℝ} {df : ι → H → H} {h : H → EReal}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H} {η : ℝ≥0} (hη : 0 < η)
    (hη_le : (η : ℝ) ≤ (hpsNonsmoothTildeL γ Lg μ)⁻¹)
    (hf_agg_sc : StrongConvexOn univ μ (fun z ↦ ∑ i : ι, (p i).toReal * f i z))
    (hdf_sub : ∀ (i : ι) (z : H), h z ≠ ⊤ →
      df i z ∈ TauCeti.subdifferential (innerₗ H) (fun u ↦ (f i u : EReal)) z)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    {xTil xStar : H} (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hmin : IsMinOn (constrainedObj (fun z ↦ ∑ i : ι, (p i).toReal * f i z) h)
      (feasibleSet g) xStar)
    (hgap : (∑ i : ι, (p i).toReal * f i xTil) + (h xTil).toReal -
      (∑ i : ι, (p i).toReal * f i xStar) - (h xStar).toReal ≤ Btilde)
    (hγ : (m : ℝ) * (Btilde / ν) ≤ γ)
    (hG : (m : ℝ)⁻¹ * ∑ j : Fin m, ‖dg j xStar‖ ^ 2 ≤ GStar ^ 2)
    (hGf : ∀ z : H, h z ≠ ⊤ → ∑ i : ι, (p i).toReal * ‖df i z‖ ^ 2 ≤ Gf ^ 2)
    {x : H} (hx_top : h x ≠ ⊤) :
    let q := @PMF.uniformFintype (Fin m) _ ⟨⟨0, hm⟩⟩
    ∑ ij : ι × Fin m, (p.prod q ij).toReal *
        ‖hpsStep df h γ g dg η x ij.1 ij.2 - xStar‖ ^ 2 ≤
      (1 - 2 * (η : ℝ) * μ) * ‖x - xStar‖ ^ 2 +
        (η : ℝ) ^ 2 * (2 * γ ^ 2 * GStar ^ 2 + 8 * Gf ^ 2) := by
  intro q
  have hBtilde_nn : 0 ≤ Btilde :=
    slater_gap_nonneg hh_prop hν hxTil_top hxTil_slater hxStar_top hmin hgap
  have hγ_nn : 0 ≤ γ := (mul_nonneg (Nat.cast_nonneg m) (div_nonneg hBtilde_nn hν.le)).trans hγ
  obtain ⟨gStar, yStarComp, hgStar_norm, hgStar_C₀, hy_sub, hkkt, hy_var⟩ :=
    exists_kkt_nonsmooth_subgradients_slater hm p hμ hν hf_agg_sc hdf_sub hh_prop hh_conv hg_conv
      (fun j ↦ (hg_smooth j).hasFDerivAt xStar) hxTil_top hxTil_slater hxStar_feas hxStar_top hmin
      hgap hγ hG hGf
  let fAvg : H → ℝ := fun z ↦ ∑ i : ι, (p i).toReal * f i z
  have hgF_C₀ (w : H) (hw : h w ≠ ⊤) :
      fAvg x + ⟪∑ i : ι, (p i).toReal • df i x, w - x⟫_ℝ ≤ fAvg w := by
    have hsum := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left
        ((TauCeti.mem_subdifferential_coe_iff (innerₗ H) (f i)).1 (hdf_sub i x hx_top) w)
        (ENNReal.toReal_nonneg : 0 ≤ (p i).toReal)
    simp_rw [mul_add, Finset.sum_add_distrib, innerₗ_apply_apply] at hsum
    have hrew : ∑ i : ι, (p i).toReal * ⟪w - x, df i x⟫_ℝ =
        ⟪∑ i : ι, (p i).toReal • df i x, w - x⟫_ℝ := by
      rw [sum_inner]
      exact Finset.sum_congr rfl fun _ _ ↦ by rw [real_inner_smul_left, real_inner_comm]
    dsimp only [fAvg]; linarith
  have hC₀_conv : Convex ℝ {z : H | h z ≠ ⊤} := TauCeti.convex_setOf_ne_top hh_conv
  have hfAvg_sc_C₀ : StrongConvexOn {z : H | h z ≠ ⊤} μ fAvg :=
    ⟨hC₀_conv, fun u _ v _ a b ha hb hab ↦ hf_agg_sc.2 (mem_univ u) (mem_univ v) ha hb hab⟩
  have hmono := mul_norm_sq_le_inner_subgrad_sub_of_strongConvexOn_convex hC₀_conv hfAvg_sc_C₀
    hx_top hxStar_top hgF_C₀ hgStar_C₀
  have hdr := hpsStep_nonsmooth_drift_le hm p hh_prop hh_conv hh_lsc hγ_nn hη hg_conv hg_smooth
    hxStar_top hgStar_norm hy_sub hkkt hy_var (hGf x hx_top) hmono
  dsimp only at hdr
  have hL_pos : 0 < hpsNonsmoothTildeL γ Lg μ := hpsNonsmoothTildeL_pos γ Lg hμ
  have hηL : (η : ℝ) * hpsNonsmoothTildeL γ Lg μ ≤ 1 := by
    rw [inv_eq_one_div] at hη_le; exact (le_div_iff₀ hL_pos).1 hη_le
  have hc1_nn : 0 ≤ 1 / 2 - (η : ℝ) * γ * Lg := by
    have h1 : 2 * γ * Lg ≤ hpsNonsmoothTildeL γ Lg μ := by
      rw [hpsNonsmoothTildeL_def]; exact le_max_left _ _
    linarith [mul_le_mul_of_nonneg_left h1 (NNReal.coe_nonneg η)]
  have hdrop : 0 ≤ (1 / 2 - (η : ℝ) * γ * Lg) *
      ∑ ij : ι × Fin m, (p.prod q ij).toReal *
        ‖hpsStep df h γ g dg η x ij.1 ij.2 - x‖ ^ 2 :=
    mul_nonneg hc1_nn (Finset.sum_nonneg fun _ _ ↦ mul_nonneg ENNReal.toReal_nonneg (sq_nonneg _))
  linarith

/-- **Multi-step convergence rate of Hinge-Proximal SGD for non-smooth strongly convex `f`
(Supplementary Section C, line 1112):** under Slater's condition
(`\ref{slater}`), optimality `hmin`, penalty threshold `(m : ℝ) * (Btilde / ν) ≤ γ`, domain-scoped
subgradient boundedness on `{z | h z ≠ ⊤}`, aggregate `μ`-strong convexity, and `h x₁ ≠ ⊤`,
running `hpsTraj` with `hpsNonsmoothStepsizeNN γ Lg μ` achieves
`𝔼[‖x_T - xStar‖ ^ 2] ≤ (2 * γ ^ 2 * GStar ^ 2 + 8 * Gf ^ 2) / (μ ^ 2 * T) +
4 * Bx * max (γ ^ 2 * Lg ^ 2) (μ ^ 2) / (μ ^ 2 * T ^ 2)`. -/
theorem hps_nonsmooth_expected_sq_dist_le {H ι : Type*} [NormedAddCommGroup H]
    [InnerProductSpace ℝ H] [CompleteSpace H] [Fintype ι] [MeasurableSpace ι]
    [DiscreteMeasurableSpace ι] {m : ℕ} (hm : 0 < m) (p : PMF ι)
    {μ Lg ν Btilde γ GStar Gf Bx : ℝ} (hμ : 0 < μ) (hν : 0 < ν)
    {f : ι → H → ℝ} {df : ι → H → H} {h : H → EReal}
    {g : Fin m → H → ℝ} {dg : Fin m → H → H}
    (hf_agg_sc : StrongConvexOn univ μ (fun z ↦ ∑ i : ι, (p i).toReal * f i z))
    (hdf_sub : ∀ (i : ι) (z : H), h z ≠ ⊤ →
      df i z ∈ TauCeti.subdifferential (innerₗ H) (fun u ↦ (f i u : EReal)) z)
    (hh_prop : TauCeti.IsProper h) (hh_conv : Convex ℝ {p : H × ℝ | h p.1 ≤ p.2})
    (hh_lsc : LowerSemicontinuous h)
    (hg_conv : ∀ j : Fin m, ConvexOn ℝ univ (g j))
    (hg_smooth : ∀ j : Fin m, TauCeti.HasLipschitzGrad Lg (g j) (dg j))
    {xTil xStar x₁ : H} (hxTil_top : h xTil ≠ ⊤) (hxTil_slater : ∀ j : Fin m, g j xTil ≤ -ν)
    (hxStar_feas : xStar ∈ feasibleSet g) (hxStar_top : h xStar ≠ ⊤)
    (hmin : IsMinOn (constrainedObj (fun z ↦ ∑ i : ι, (p i).toReal * f i z) h)
      (feasibleSet g) xStar)
    (hgap : (∑ i : ι, (p i).toReal * f i xTil) + (h xTil).toReal -
      (∑ i : ι, (p i).toReal * f i xStar) - (h xStar).toReal ≤ Btilde)
    (hγ : (m : ℝ) * (Btilde / ν) ≤ γ)
    (hG : (m : ℝ)⁻¹ * ∑ j : Fin m, ‖dg j xStar‖ ^ 2 ≤ GStar ^ 2)
    (hGf : ∀ z : H, h z ≠ ⊤ → ∑ i : ι, (p i).toReal * ‖df i z‖ ^ 2 ≤ Gf ^ 2)
    (hx₁_top : h x₁ ≠ ⊤) (hx₁_bound : ‖x₁ - xStar‖ ^ 2 ≤ Bx) {T : ℕ} (hT : 1 ≤ T) :
    let pq := p.prod (@PMF.uniformFintype (Fin m) _ ⟨⟨0, hm⟩⟩)
    let η := hpsNonsmoothStepsizeNN γ Lg μ
    ∫ ω, ‖hpsTraj df h γ g dg η x₁ (T - 1) ω - xStar‖ ^ 2
        ∂Measure.pi (fun _ : Fin (T - 1) ↦ pq.toMeasure) ≤
      (2 * γ ^ 2 * GStar ^ 2 + 8 * Gf ^ 2) / (μ ^ 2 * (T : ℝ)) +
        4 * Bx * max (γ ^ 2 * Lg ^ 2) (μ ^ 2) / (μ ^ 2 * (T : ℝ) ^ 2) := by
  intro pq η
  have hLg : 0 ≤ Lg := (hg_smooth ⟨0, hm⟩).1
  have hBtilde_nn : 0 ≤ Btilde :=
    slater_gap_nonneg hh_prop hν hxTil_top hxTil_slater hxStar_top hmin hgap
  have hγ_nn : 0 ≤ γ := (mul_nonneg (Nat.cast_nonneg m) (div_nonneg hBtilde_nn hν.le)).trans hγ
  set a : ℝ := 2 * μ
  set L : ℝ := hpsNonsmoothTildeL γ Lg μ
  set B : ℝ := 2 * γ ^ 2 * GStar ^ 2 + 8 * Gf ^ 2
  have ha_pos : 0 < a := by positivity
  have hL_pos : 0 < L := hpsNonsmoothTildeL_pos γ Lg hμ
  have haL : a ≤ 2 * L := by
    have h1 : 2 * μ ≤ L := by dsimp only [L]; rw [hpsNonsmoothTildeL_def]; exact le_max_right _ _
    dsimp only [a]; linarith
  have hB_nn : 0 ≤ B := by positivity
  have hη_eq (t : ℕ) (_ : 1 ≤ t) : (η t : ℝ) = reclemStepsize a L t := by
    dsimp only [η, a, L]; rw [coe_hpsNonsmoothStepsizeNN γ Lg hμ t, hpsNonsmoothStepsize_def]
  have hstep (t : ℕ) (_ : 1 ≤ t) (x : H) (hx : h x ≠ ⊤) :
      ∑ ij : ι × Fin m, (pq ij).toReal *
          ‖hpsStep df h γ g dg (η t) x ij.1 ij.2 - xStar‖ ^ 2 ≤
        (1 - a * (η t : ℝ)) * ‖x - xStar‖ ^ 2 + (η t : ℝ) ^ 2 * B := by
    have hη_pos : 0 < η t := hpsNonsmoothStepsizeNN_pos γ Lg hμ t
    have hη_le : (η t : ℝ) ≤ L⁻¹ := by
      dsimp only [η, L]; rw [coe_hpsNonsmoothStepsizeNN γ Lg hμ t]
      exact hpsNonsmoothStepsize_le_inv γ Lg hμ t
    have hexp := hpsStep_nonsmooth_expected_sq_dist_le hm p hμ hν hη_pos hη_le hf_agg_sc hdf_sub
      hh_prop hh_conv hh_lsc hg_conv hg_smooth hxTil_top hxTil_slater hxStar_feas hxStar_top hmin
      hgap hγ hG hGf hx
    dsimp only [pq, a, B] at hexp ⊢; linarith
  have hmain := hpsTraj_reclem_bound_on (P := fun z ↦ h z ≠ ⊤) hm p ha_pos hL_pos haL hB_nn hη_eq
    hx₁_top (fun t _ _ _ _ _ ↦
      h_hpsStep_ne_top hh_prop hh_conv hh_lsc hγ_nn (hpsNonsmoothStepsizeNN_pos γ Lg hμ t) _ _ _)
    hx₁_bound hstep hT
  dsimp only at hmain
  have hμ_ne : μ ≠ 0 := hμ.ne'
  have hT_ne : (T : ℝ) ≠ 0 :=
    Nat.cast_ne_zero.2 (Nat.ne_of_gt (Nat.lt_of_lt_of_le Nat.zero_lt_one hT))
  have hterm1 : 4 * B / (a ^ 2 * (T : ℝ)) =
      (2 * γ ^ 2 * GStar ^ 2 + 8 * Gf ^ 2) / (μ ^ 2 * (T : ℝ)) := by
    dsimp only [a, B]; field_simp [hμ_ne, hT_ne]; ring
  have hL_sq_eq : L ^ 2 = 4 * max (γ ^ 2 * Lg ^ 2) (μ ^ 2) := by
    dsimp only [L]; rw [hpsNonsmoothTildeL_def]
    rcases le_total (2 * γ * Lg) (2 * μ) with hle | hge
    · rw [max_eq_right hle]
      have hsq := pow_le_pow_left₀ (mul_nonneg hγ_nn hLg) (by linarith : γ * Lg ≤ μ) 2
      rw [max_eq_right (by linarith [show (γ * Lg) ^ 2 = γ ^ 2 * Lg ^ 2 by ring])]; ring
    · rw [max_eq_left hge]
      have hsq := pow_le_pow_left₀ hμ.le (by linarith : μ ≤ γ * Lg) 2
      rw [max_eq_left (by linarith [show (γ * Lg) ^ 2 = γ ^ 2 * Lg ^ 2 by ring])]; ring
  have hterm2 : (4 * L ^ 2 / (a ^ 2 * (T : ℝ) ^ 2)) * Bx =
      4 * Bx * max (γ ^ 2 * Lg ^ 2) (μ ^ 2) / (μ ^ 2 * (T : ℝ) ^ 2) := by
    rw [hL_sq_eq]; dsimp only [a]; field_simp [hμ_ne, hT_ne]; ring
  linarith

end NonsmoothObjective

end Papers.arxiv_2512_13017

end
