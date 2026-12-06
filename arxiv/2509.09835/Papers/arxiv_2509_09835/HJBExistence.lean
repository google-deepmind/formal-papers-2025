module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Justin Gwee, Mihail Zervos, "A
   Risk-Sensitive Ergodic Singular Stochastic Control Problem", arXiv:2509.09835v1,
   https://arxiv.org/abs/2509.09835v1, DOI: https://doi.org/10.1137/24m166557x. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.ODE.RobinSturmLiouville.PrincipalEigenpair
public import Papers.arxiv_2509_09835.Formulation
public import Papers.arxiv_2509_09835.SturmLiouville

import PaperLib.Analysis.ODE.RobinSturmLiouville.ParameterContinuity
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Topology.Order.IntermediateValue
import Papers.arxiv_2509_09835.Examples

/-!
# Existence and Uniqueness of the Free-Boundary Pair (Section 4, Theorem 3(I))

Formalization of Theorem 3(I) (eqs. (39)–(40)) from Section 4 of Gwee
and Zervos (`arXiv:2509.09835v1`), under standard Lean axioms: matching map `hjbGamma`,
exponential Rayleigh lower bounds, two-step barrier `slEigenvalue_barrier_mono`, unique
existence `existsUnique_hjbFixedPointPair`, and Section 4 counterexamples.
-/

public section

open Filter MeasureTheory Set intervalIntegral
open scoped ContDiff Topology

namespace Papers.arxiv_2509_09835

/-! ### 1. Hamiltonian Matching Map `hjbGamma` and Threshold `hjbBetaStart` -/

section MatchingMap

/-- Common starting Hamiltonian level
$\max\{H_-(\alpha_-(\theta), \theta), H_+(\beta_+(\theta), \theta)\}$. -/
@[nolint defsWithUnderscore]
noncomputable def hjbLevelZero (b σ h kPos kNeg : ℝ → ℝ) (θ : ℝ) : ℝ :=
  max (HMinus b σ h kPos (alphaMinus b σ h kPos θ) θ)
    (HPlus b σ h kNeg (betaPlus b σ h kNeg θ) θ)

theorem hjbLevelZero_def (b σ h kPos kNeg : ℝ → ℝ) (θ : ℝ) :
    hjbLevelZero b σ h kPos kNeg θ = max (HMinus b σ h kPos (alphaMinus b σ h kPos θ) θ)
      (HPlus b σ h kNeg (betaPlus b σ h kNeg θ) θ) := by rfl

@[simp, grind =]
theorem hjbLevelZero_apply (b σ h kPos kNeg : ℝ → ℝ) (θ : ℝ) :
    hjbLevelZero b σ h kPos kNeg θ = max (HMinus b σ h kPos (alphaMinus b σ h kPos θ) θ)
      (HPlus b σ h kNeg (betaPlus b σ h kNeg θ) θ) := by rfl

theorem HMinus_alphaMinus_le_hjbLevelZero (b σ h kPos kNeg : ℝ → ℝ) (θ : ℝ) :
    HMinus b σ h kPos (alphaMinus b σ h kPos θ) θ ≤ hjbLevelZero b σ h kPos kNeg θ :=
  le_max_left _ _

theorem HPlus_betaPlus_le_hjbLevelZero (b σ h kPos kNeg : ℝ → ℝ) (θ : ℝ) :
    HPlus b σ h kNeg (betaPlus b σ h kNeg θ) θ ≤ hjbLevelZero b σ h kPos kNeg θ :=
  le_max_right _ _

theorem hjbLevelZero_nonneg {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    0 ≤ hjbLevelZero b σ h kPos kNeg θ :=
  ((isHPlusSplit_beta h2 hθ).nonneg_right (h2.continuous_HPlus_fst h1 θ)).trans
    (HPlus_betaPlus_le_hjbLevelZero b σ h kPos kNeg θ)

private lemma exists_hjbBetaStart {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) : ∃ β₀, betaPlus b σ h kNeg θ ≤ β₀ ∧
      HPlus b σ h kNeg β₀ θ = hjbLevelZero b σ h kPos kNeg θ := by
  let bp := betaPlus b σ h kNeg θ
  obtain ⟨R, hR⟩ := tendsto_atTop_atTop.1
    (h2.tendsto_HPlus_atTop hθ) (hjbLevelZero b σ h kPos kNeg θ)
  exact (intermediate_value_Icc (le_max_left bp R) (h2.continuous_HPlus_fst h1 θ).continuousOn
    ⟨HPlus_betaPlus_le_hjbLevelZero b σ h kPos kNeg θ,
      hR (max bp R) (le_max_right bp R)⟩).imp fun _ h ↦ ⟨h.1.1, h.2⟩

/-- Starting upper boundary $\beta_0(\theta) \ge \beta_+(\theta)$ where $H_+(\beta_0, \theta)$
reaches `hjbLevelZero`. -/
@[nolint defsWithUnderscore]
noncomputable def hjbBetaStart (b σ h kPos kNeg : ℝ → ℝ) (θ : ℝ) : ℝ :=
  @dite ℝ (∃ β₀ : ℝ, betaPlus b σ h kNeg θ ≤ β₀ ∧
      HPlus b σ h kNeg β₀ θ = hjbLevelZero b σ h kPos kNeg θ)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ betaPlus b σ h kNeg θ)

theorem hjbBetaStart_def (b σ h kPos kNeg : ℝ → ℝ) (θ : ℝ) :
    hjbBetaStart b σ h kPos kNeg θ = @dite ℝ (∃ β₀ : ℝ, betaPlus b σ h kNeg θ ≤ β₀ ∧
        HPlus b σ h kNeg β₀ θ = hjbLevelZero b σ h kPos kNeg θ)
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ betaPlus b σ h kNeg θ) := by rfl

theorem betaPlus_le_hjbBetaStart {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    betaPlus b σ h kNeg θ ≤ hjbBetaStart b σ h kPos kNeg θ := by
  have hex := exists_hjbBetaStart h1 h2 hθ
  rw [hjbBetaStart_def, @dite_eq_left _ (Classical.propDecidable _) hex]; exact hex.choose_spec.1

theorem HPlus_hjbBetaStart {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    HPlus b σ h kNeg (hjbBetaStart b σ h kPos kNeg θ) θ = hjbLevelZero b σ h kPos kNeg θ := by
  have hex := exists_hjbBetaStart h1 h2 hθ
  rw [hjbBetaStart_def, @dite_eq_left _ (Classical.propDecidable _) hex]; exact hex.choose_spec.2

theorem eq_hjbBetaStart_of_eq {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ β : ℝ} (hθ : 0 < θ) (hbp : betaPlus b σ h kNeg θ ≤ β)
    (heq : HPlus b σ h kNeg β θ = hjbLevelZero b σ h kPos kNeg θ) :
    β = hjbBetaStart b σ h kPos kNeg θ :=
  ((isHPlusSplit_beta h2 hθ).strictMonoOn_Ici (h2.continuous_HPlus_fst h1 θ)).injOn
    hbp (betaPlus_le_hjbBetaStart h1 h2 hθ) (heq.trans (HPlus_hjbBetaStart h1 h2 hθ).symm)

private lemma exists_hjbGamma {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ β : ℝ} (hθ : 0 < θ)
    (hβ : hjbBetaStart b σ h kPos kNeg θ ≤ β) :
    ∃ α ≤ alphaMinus b σ h kPos θ, HMinus b σ h kPos α θ = HPlus b σ h kNeg β θ := by
  let am := alphaMinus b σ h kPos θ; have hβ0 := betaPlus_le_hjbBetaStart h1 h2 hθ
  have hH_ge := (HMinus_alphaMinus_le_hjbLevelZero b σ h kPos kNeg θ).trans_eq
    (HPlus_hjbBetaStart h1 h2 hθ).symm |>.trans (((isHPlusSplit_beta h2 hθ).strictMonoOn_Ici
      (h2.continuous_HPlus_fst h1 θ)).monotoneOn hβ0 (hβ0.trans hβ) hβ)
  obtain ⟨L, hL⟩ := eventually_atBot.1
    ((h2.tendsto_HMinus_atBot hθ).eventually (eventually_ge_atTop (HPlus b σ h kNeg β θ)))
  exact (intermediate_value_Icc' (min_le_left am L) (h2.continuous_HMinus_fst h1 θ).continuousOn
    ⟨hH_ge, hL (min am L) (min_le_right am L)⟩).imp fun _ h ↦ ⟨h.1.2, h.2⟩

/-- Hamiltonian-matching free-boundary map $\Gamma(\beta) \le \alpha_-(\theta)$ defined for
$\beta \ge \beta_0(\theta)$ by $H_-(\Gamma(\beta), \theta) = H_+(\beta, \theta)$. -/
@[nolint defsWithUnderscore]
noncomputable def hjbGamma (b σ h kPos kNeg : ℝ → ℝ) (θ β : ℝ) : ℝ :=
  @dite ℝ (∃ α : ℝ, α ≤ alphaMinus b σ h kPos θ ∧
      HMinus b σ h kPos α θ = HPlus b σ h kNeg β θ)
    (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ alphaMinus b σ h kPos θ)

theorem hjbGamma_def (b σ h kPos kNeg : ℝ → ℝ) (θ β : ℝ) :
    hjbGamma b σ h kPos kNeg θ β = @dite ℝ (∃ α : ℝ, α ≤ alphaMinus b σ h kPos θ ∧
        HMinus b σ h kPos α θ = HPlus b σ h kNeg β θ)
      (Classical.propDecidable _) (fun h ↦ h.choose) (fun _ ↦ alphaMinus b σ h kPos θ) := by rfl

theorem hjbGamma_le_alphaMinus {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ β : ℝ} (hθ : 0 < θ)
    (hβ : hjbBetaStart b σ h kPos kNeg θ ≤ β) :
    hjbGamma b σ h kPos kNeg θ β ≤ alphaMinus b σ h kPos θ := by
  have hex := exists_hjbGamma h1 h2 hθ hβ
  rw [hjbGamma_def, @dite_eq_left _ (Classical.propDecidable _) hex]; exact hex.choose_spec.1

theorem HMinus_hjbGamma {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ β : ℝ} (hθ : 0 < θ)
    (hβ : hjbBetaStart b σ h kPos kNeg θ ≤ β) :
    HMinus b σ h kPos (hjbGamma b σ h kPos kNeg θ β) θ = HPlus b σ h kNeg β θ := by
  have hex := exists_hjbGamma h1 h2 hθ hβ
  rw [hjbGamma_def, @dite_eq_left _ (Classical.propDecidable _) hex]; exact hex.choose_spec.2

theorem eq_hjbGamma_of_eq {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ α β : ℝ} (hθ : 0 < θ) (hα : α ≤ alphaMinus b σ h kPos θ)
    (heq : HMinus b σ h kPos α θ = HPlus b σ h kNeg β θ) : α = hjbGamma b σ h kPos kNeg θ β := by
  have hex : ∃ α₀ ≤ alphaMinus b σ h kPos θ, HMinus b σ h kPos α₀ θ = HPlus b σ h kNeg β θ :=
    ⟨α, hα, heq⟩
  rw [hjbGamma_def, @dite_eq_left _ (Classical.propDecidable _) hex]
  exact ((isHMinusSplit_alpha h2 hθ).strictAntiOn_Iic (h2.continuous_HMinus_fst h1 θ)).injOn
    hα hex.choose_spec.1 (heq.trans hex.choose_spec.2.symm)

theorem hjbGamma_lt_alphaMinus {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ β : ℝ} (hθ : 0 < θ)
    (hβ : hjbBetaStart b σ h kPos kNeg θ < β) :
    hjbGamma b σ h kPos kNeg θ β < alphaMinus b σ h kPos θ := by
  have hβ0 := betaPlus_le_hjbBetaStart h1 h2 hθ
  have hltH := (HMinus_alphaMinus_le_hjbLevelZero b σ h kPos kNeg θ).trans_eq
    (HPlus_hjbBetaStart h1 h2 hθ).symm |>.trans_lt (((isHPlusSplit_beta h2 hθ).strictMonoOn_Ici
      (h2.continuous_HPlus_fst h1 θ)) hβ0 (hβ0.trans hβ.le) hβ)
    |>.trans_eq (HMinus_hjbGamma h1 h2 hθ hβ.le).symm
  exact lt_of_le_of_ne (hjbGamma_le_alphaMinus h1 h2 hθ hβ.le) fun heq ↦ lt_irrefl _ (heq ▸ hltH)

theorem hjbGamma_strictAntiOn {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    StrictAntiOn (hjbGamma b σ h kPos kNeg θ) (Ici (hjbBetaStart b σ h kPos kNeg θ)) := by
  have hmono := (isHPlusSplit_beta h2 hθ).strictMonoOn_Ici (h2.continuous_HPlus_fst h1 θ)
  have hanti := (isHMinusSplit_alpha h2 hθ).strictAntiOn_Iic (h2.continuous_HMinus_fst h1 θ)
  intro β₁ hβ₁ β₂ hβ₂ hlt; by_contra! hle
  have h1' := hmono ((betaPlus_le_hjbBetaStart h1 h2 hθ).trans hβ₁)
    ((betaPlus_le_hjbBetaStart h1 h2 hθ).trans hβ₂) hlt
  have h2' := hanti.antitoneOn (hjbGamma_le_alphaMinus h1 h2 hθ hβ₁)
    (hjbGamma_le_alphaMinus h1 h2 hθ hβ₂) hle
  dsimp only at h1'; rw [← HMinus_hjbGamma h1 h2 hθ hβ₁, ← HMinus_hjbGamma h1 h2 hθ hβ₂] at h1'
  exact absurd h1' (not_lt.mpr h2')

theorem hjbGamma_continuousOn {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    ContinuousOn (hjbGamma b σ h kPos kNeg θ) (Ici (hjbBetaStart b σ h kPos kNeg θ)) := by
  have hanti := (isHMinusSplit_alpha h2 hθ).strictAntiOn_Iic (h2.continuous_HMinus_fst h1 θ)
  intro β hβ; have hc := (h2.continuous_HPlus_fst h1 θ).continuousAt (x := β)
  have hα := hjbGamma_le_alphaMinus h1 h2 hθ hβ; have hH := HMinus_hjbGamma h1 h2 hθ hβ
  rw [ContinuousWithinAt, tendsto_order]; refine ⟨fun a ha ↦ ?_, fun c hc' ↦ ?_⟩
  · filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (hc.eventually
      (eventually_lt_nhds (lt_of_eq_of_lt hH.symm (hanti (ha.le.trans hα) hα ha))))] with
      β' hβ' hlt
    by_contra! hle; exact absurd (HMinus_hjbGamma h1 h2 hθ hβ' ▸ hlt)
      (not_lt.mpr (hanti.antitoneOn (hjbGamma_le_alphaMinus h1 h2 hθ hβ') (ha.le.trans hα) hle))
  · rcases lt_or_ge (alphaMinus b σ h kPos θ) c with htop | htop
    · filter_upwards [eventually_mem_nhdsWithin] with β' hβ'
      exact (hjbGamma_le_alphaMinus h1 h2 hθ hβ').trans_lt htop
    · filter_upwards [eventually_mem_nhdsWithin, nhdsWithin_le_nhds (hc.eventually
        (eventually_gt_nhds (lt_of_lt_of_eq (hanti hα htop hc') hH)))] with β' hβ' hgt
      by_contra! hle; exact absurd (HMinus_hjbGamma h1 h2 hθ hβ' ▸ hgt)
        (not_lt.mpr (hanti.antitoneOn htop (hjbGamma_le_alphaMinus h1 h2 hθ hβ') hle))

theorem tendsto_hjbGamma_atTop {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    Tendsto (hjbGamma b σ h kPos kNeg θ) atTop atBot := by
  have hanti := (isHMinusSplit_alpha h2 hθ).strictAntiOn_Iic (h2.continuous_HMinus_fst h1 θ)
  rw [tendsto_atBot]; intro M; let M' := min M (alphaMinus b σ h kPos θ)
  filter_upwards [eventually_ge_atTop (hjbBetaStart b σ h kPos kNeg θ), (h2.tendsto_HPlus_atTop hθ
    ).eventually (eventually_gt_atTop (HMinus b σ h kPos M' θ))] with β hβ hH
  rw [← HMinus_hjbGamma h1 h2 hθ hβ] at hH
  have hlt : hjbGamma b σ h kPos kNeg θ β < M' := by
    by_contra! hle; linarith [hanti.antitoneOn (min_le_right _ _)
      (hjbGamma_le_alphaMinus h1 h2 hθ hβ) hle]
  exact hlt.le.trans (min_le_left _ _)

end MatchingMap

/-! ### 2. Exponential Rayleigh Lower Bounds and Initial Bracket -/

section RayleighLowerBound

private lemma exp_integral_c1 {f : ℝ → ℝ} (hf : Continuous f) (α c : ℝ) :
    let ψ : ℝ → ℝ := fun x ↦ Real.exp (c * ∫ y in α..x, f y)
    ContDiff ℝ 1 ψ ∧ ∀ x : ℝ, HasDerivAt ψ (c * f x * ψ x) x := by
  intro ψ; let F : ℝ → ℝ := fun x ↦ ∫ y in α..x, f y
  have hF : ∀ x, HasDerivAt F (f x) x := fun x ↦ integral_hasDerivAt_right
    (hf.intervalIntegrable α x) (hf.stronglyMeasurableAtFilter volume (𝓝 x)) hf.continuousAt
  exact ⟨Real.contDiff_exp.comp (contDiff_const.mul (contDiff_one_iff_deriv.2 ⟨fun x ↦
    (hF x).differentiableAt, by rw [show deriv F = f from funext fun x ↦ (hF x).deriv]; exact hf⟩)),
    fun x ↦ ((hF x).const_mul c).exp.congr_deriv (by dsimp only [ψ, F]; ring)⟩

private lemma rayleigh_exp_aux {b σ h kPos kNeg k H : ℝ → ℝ} (h1 : Assumption1 b σ)
    (hk_c1 : ContDiff ℝ 1 k) (hH_c : Continuous H) (hh_cont : Continuous h) {α β θ s : ℝ}
    (hab : α < β) (hθ : 0 < θ) (hs : s ^ 2 = 1)
    (hH : ∀ x, H x = (1 / 2) * θ * σ x ^ 2 * k x ^ 2 +
      s * ((1 / 2) * σ x ^ 2 * deriv k x + b x * k x) + h x) :
    let ψ : ℝ → ℝ := fun x ↦ Real.exp (s * θ * ∫ y in α..x, k y)
    (slKappaLeft b σ kPos θ α + s * θ * scaleDensity b σ α * k α) +
        (slKappaRight b σ kNeg θ β - s * θ * scaleDensity b σ β * k β) * ψ β ^ 2 +
        ∫ y in α..β, slWeight b σ θ y * ψ y ^ 2 * H y ≤
      slEigenvalue b σ h kPos kNeg α β θ * ∫ y in α..β, slWeight b σ θ y * ψ y ^ 2 := by
  intro ψ; obtain ⟨hψ_c1, hψ_d⟩ := exp_integral_c1 hk_c1.continuous α (s * θ)
  have hw := (contDiff_one_slWeight h1 θ).continuous
  have hp := continuous_slPotential h1 hh_cont θ
  have hray := ODE.robinRayleighNumerator_le_robinPrincipalEigenvalue_of_contDiff
    (p := scaleDensity b σ) (r := slPotential b σ h θ) (w := slWeight b σ θ)
    (κa := slKappaLeft b σ kPos θ α) (κb := slKappaRight b σ kNeg θ β) hab
    (contDiff_one_scaleDensity h1).contDiffOn hp.continuousOn hw.continuousOn
    (fun x _ ↦ scaleDensity_pos b σ x) (fun x _ ↦ slWeight_pos h1 hθ x) hψ_c1
  rw [← slEigenvalue_apply] at hray
  have h1i : IntervalIntegrable (fun y ↦ slWeight b σ θ y * ψ y ^ 2 * H y) volume α β :=
    ((hw.mul (hψ_c1.continuous.pow 2)).mul hH_c).intervalIntegrable α β
  have h2i : IntervalIntegrable (fun y ↦
      slPotential b σ h θ y * ψ y ^ 2 - scaleDensity b σ y * deriv ψ y ^ 2) volume α β :=
    ((hp.mul (hψ_c1.continuous.pow 2)).sub ((continuous_scaleDensity h1).mul
      ((contDiff_one_iff_deriv.1 hψ_c1).2.pow 2))).intervalIntegrable α β
  have hG : ∀ x, HasDerivAt (fun t ↦ s * θ * scaleDensity b σ t * k t * ψ t ^ 2)
      (slWeight b σ θ x * ψ x ^ 2 * H x -
        (slPotential b σ h θ x * ψ x ^ 2 - scaleDensity b σ x * deriv ψ x ^ 2)) x := fun x ↦ by
    refine ((((hasDerivAt_scaleDensity h1 x).const_mul (s * θ)).mul
      (hk_c1.differentiable one_ne_zero x).hasDerivAt).mul ((hψ_d x).pow 2)).congr_deriv ?_
    dsimp only [Pi.mul_apply, Pi.pow_apply, ψ]; rw [(hψ_d x).deriv, hH x, slWeight_apply,
      slPotential_apply]; field_simp [h1.diff_ne_zero x]; ring_nf; simp only [hs]; ring
  have hftc := integral_eq_sub_of_hasDerivAt (fun x _ ↦ hG x) (h1i.sub h2i)
  rw [integral_sub h1i h2i] at hftc; dsimp only [ψ] at hray hftc ⊢
  rw [show Real.exp (s * θ * ∫ y in α..α, k y) = 1 by simp] at hray hftc; rw [sub_mul]; linarith

/-- Exponential Rayleigh-quotient lower bound using $\psi_+(x) =
\exp\bigl(\theta \int_\alpha^x k_-(y)\,\mathrm{d}y\bigr)$. -/
theorem rayleigh_lower_HPlus_integral {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {α β θ : ℝ} (hab : α < β) (hθ : 0 < θ) :
    let ψ : ℝ → ℝ := fun x ↦ Real.exp (θ * ∫ y in α..x, kNeg y)
    θ * scaleDensity b σ α * (kPos α + kNeg α) +
        ∫ y in α..β, slWeight b σ θ y * ψ y ^ 2 * HPlus b σ h kNeg y θ ≤
      slEigenvalue b σ h kPos kNeg α β θ * ∫ y in α..β, slWeight b σ θ y * ψ y ^ 2 := by
  have haux := rayleigh_exp_aux (kPos := kPos) (kNeg := kNeg) h1
    (h2.contDiff_kNeg.of_le one_le_two) (h2.continuous_HPlus_fst h1 θ) h2.continuous_h
    hab hθ (one_pow 2) fun x ↦ by rw [HPlus_apply]; ring
  dsimp only at haux; simp_rw [one_mul, slKappaLeft_apply, slKappaRight_apply] at haux; linarith

private lemma lt_slEigenvalue_of_exp_rayleigh {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    {ψ H : ℝ → ℝ} {α β θ L B : ℝ} (hab : α < β) (hθ : 0 < θ) (hψ_c : Continuous ψ)
    (hψ_p : ∀ y, 0 < ψ y) (hH_c : Continuous H) (hB : 0 < B)
    (hbnd : B + ∫ y in α..β, slWeight b σ θ y * ψ y ^ 2 * H y ≤
      slEigenvalue b σ h kPos kNeg α β θ * ∫ y in α..β, slWeight b σ θ y * ψ y ^ 2)
    (hL : ∀ y ∈ Icc α β, L ≤ H y) : L < slEigenvalue b σ h kPos kNeg α β θ := by
  have hw_c : Continuous (fun y ↦ slWeight b σ θ y * ψ y ^ 2) :=
    (contDiff_one_slWeight h1 θ).continuous.mul (hψ_c.pow 2)
  have hw_p : ∀ y ∈ Icc α β, 0 < slWeight b σ θ y * ψ y ^ 2 := fun y _ ↦
    mul_pos (slWeight_pos h1 hθ y) (sq_pos_of_ne_zero (hψ_p y).ne')
  have hint_pos := integral_pos hab hw_c.continuousOn
    (fun x hx ↦ (hw_p x (Ioc_subset_Icc_self hx)).le)
    ⟨(α + β) / 2, ⟨by linarith, by linarith⟩, hw_p _ ⟨by linarith, by linarith⟩⟩
  have hint_mono : L * (∫ y in α..β, slWeight b σ θ y * ψ y ^ 2) ≤
      ∫ y in α..β, slWeight b σ θ y * ψ y ^ 2 * H y := by
    rw [← intervalIntegral.integral_const_mul]
    exact integral_mono_on hab.le ((hw_c.const_mul L).intervalIntegrable α β)
      ((hw_c.mul hH_c).intervalIntegrable α β) fun y hy ↦ by
        rw [mul_comm L]; exact mul_le_mul_of_nonneg_left (hL y hy) (hw_p y hy).le
  exact lt_of_mul_lt_mul_right (by linarith) hint_pos.le

/-- If $L \le H_+(y, \theta)$ on $[\alpha, \beta]$, then $L < \uplambda(\alpha, \beta, \theta)$. -/
theorem lt_slEigenvalue_of_le_HPlus {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {α β θ L : ℝ} (hab : α < β) (hθ : 0 < θ)
    (hL : ∀ y ∈ Icc α β, L ≤ HPlus b σ h kNeg y θ) : L < slEigenvalue b σ h kPos kNeg α β θ :=
  lt_slEigenvalue_of_exp_rayleigh h1 hab hθ (exp_integral_c1 h2.continuous_kNeg α θ).1.continuous
    (fun _ ↦ Real.exp_pos _) (h2.continuous_HPlus_fst h1 θ)
    (mul_pos (mul_pos hθ (scaleDensity_pos b σ α)) (add_pos (h2.kPos_pos α) (h2.kNeg_pos α)))
    (rayleigh_lower_HPlus_integral h1 h2 hab hθ) hL

/-- Exponential Rayleigh-quotient lower bound using $\psi_-(x) =
\exp\bigl(-\theta \int_\alpha^x k_+(y)\,\mathrm{d}y\bigr)$. -/
theorem rayleigh_lower_HMinus_integral {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {α β θ : ℝ} (hab : α < β) (hθ : 0 < θ) :
    let ψ : ℝ → ℝ := fun x ↦ Real.exp (-θ * ∫ y in α..x, kPos y)
    θ * scaleDensity b σ β * (kPos β + kNeg β) * ψ β ^ 2 +
        ∫ y in α..β, slWeight b σ θ y * ψ y ^ 2 * HMinus b σ h kPos y θ ≤
      slEigenvalue b σ h kPos kNeg α β θ * ∫ y in α..β, slWeight b σ θ y * ψ y ^ 2 := by
  have haux := rayleigh_exp_aux (kPos := kPos) (kNeg := kNeg) h1
    (h2.contDiff_kPos.of_le one_le_two) (h2.continuous_HMinus_fst h1 θ) h2.continuous_h
    hab hθ (neg_one_sq) fun x ↦ by rw [HMinus_apply]; ring
  dsimp only at haux; simp_rw [neg_one_mul, slKappaLeft_apply, slKappaRight_apply] at haux
  linarith [show θ * scaleDensity b σ α * kPos α + -(θ * scaleDensity b σ α * kPos α) = 0 by ring,
    show θ * scaleDensity b σ β * kNeg β - -(θ * scaleDensity b σ β * kPos β) =
      θ * scaleDensity b σ β * (kPos β + kNeg β) by ring]

/-- If $L \le H_-(y, \theta)$ on $[\alpha, \beta]$, then $L < \uplambda(\alpha, \beta, \theta)$. -/
theorem lt_slEigenvalue_of_le_HMinus {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {α β θ L : ℝ} (hab : α < β) (hθ : 0 < θ)
    (hL : ∀ y ∈ Icc α β, L ≤ HMinus b σ h kPos y θ) : L < slEigenvalue b σ h kPos kNeg α β θ :=
  lt_slEigenvalue_of_exp_rayleigh h1 hab hθ
    (exp_integral_c1 h2.continuous_kPos α (-θ)).1.continuous (fun _ ↦ Real.exp_pos _)
    (h2.continuous_HMinus_fst h1 θ) (mul_pos (mul_pos (mul_pos hθ (scaleDensity_pos b σ β))
      (add_pos (h2.kPos_pos β) (h2.kNeg_pos β))) (sq_pos_of_ne_zero (Real.exp_pos _).ne'))
    (rayleigh_lower_HMinus_integral h1 h2 hab hθ) hL

theorem HMinus_lt_slEigenvalue_of_eq_alphaMinus {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {α β θ : ℝ} (hα : α = alphaMinus b σ h kPos θ)
    (hab : α < β) (hθ : 0 < θ) : HMinus b σ h kPos α θ < slEigenvalue b σ h kPos kNeg α β θ := by
  subst hα; have hsp := isHMinusSplit_alpha h2 hθ; have hc := h2.continuous_HMinus_fst h1 θ
  rcases lt_or_eq_of_le ((isHMinusSplit_iff _ _ _ _ _ _ _).1 hsp).1 with hlt | heq
  · rw [(hsp.eq_zero_of_lt hc hlt).1]; exact slEigenvalue_pos h1 h2 hab hθ
  · refine lt_slEigenvalue_of_le_HMinus h1 h2 hab hθ fun y _ ↦ ?_
    rcases le_or_gt y (alphaMinus b σ h kPos θ) with hy | hy
    · exact (hsp.strictAntiOn_Iic hc).antitoneOn hy le_rfl hy
    · rw [heq]; exact (hsp.strictMonoOn_Ici hc).monotoneOn le_rfl (heq ▸ hy.le) (heq ▸ hy.le)

theorem HPlus_lt_slEigenvalue_of_eq_betaPlus {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {α β θ : ℝ} (hβ : β = betaPlus b σ h kNeg θ)
    (hab : α < β) (hθ : 0 < θ) : HPlus b σ h kNeg β θ < slEigenvalue b σ h kPos kNeg α β θ := by
  subst hβ; have hsp := isHPlusSplit_beta h2 hθ; have hc := h2.continuous_HPlus_fst h1 θ
  rcases lt_or_eq_of_le ((isHPlusSplit_iff _ _ _ _ _ _ _).1 hsp).1 with hlt | heq
  · rw [(hsp.eq_zero_of_lt hc hlt).2]; exact slEigenvalue_pos h1 h2 hab hθ
  · refine lt_slEigenvalue_of_le_HPlus h1 h2 hab hθ fun y _ ↦ ?_
    rcases le_or_gt y (betaPlus b σ h kNeg θ) with hy | hy
    · rw [← heq]; exact (hsp.strictAntiOn_Iic hc).antitoneOn (heq ▸ hy) le_rfl (heq ▸ hy)
    · exact (hsp.strictMonoOn_Ici hc).monotoneOn le_rfl hy.le hy.le

theorem HPlus_lt_slEigenvalue_of_eq_levelZero {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {α β θ : ℝ} (hθ : 0 < θ)
    (hα : α ≤ alphaMinus b σ h kPos θ) (hβ : betaPlus b σ h kNeg θ ≤ β) (hab : α < β)
    (heq : HMinus b σ h kPos α θ = HPlus b σ h kNeg β θ)
    (hlz : HPlus b σ h kNeg β θ = hjbLevelZero b σ h kPos kNeg θ) :
    HPlus b σ h kNeg β θ < slEigenvalue b σ h kPos kNeg α β θ := by
  rcases max_choice (HMinus b σ h kPos (alphaMinus b σ h kPos θ) θ)
      (HPlus b σ h kNeg (betaPlus b σ h kNeg θ) θ) with hmax | hmax
  · have hα_eq : α = alphaMinus b σ h kPos θ := le_antisymm hα <| by
      by_contra! hlt
      have h1' := (isHMinusSplit_alpha h2 hθ).strictAntiOn_Iic
        (h2.continuous_HMinus_fst h1 θ) hlt.le le_rfl hlt
      dsimp only at h1'; rw [heq, hlz, hjbLevelZero_apply, hmax] at h1'; exact lt_irrefl _ h1'
    rw [← heq]; exact HMinus_lt_slEigenvalue_of_eq_alphaMinus h1 h2 hα_eq hab hθ
  · have hβ_eq : β = betaPlus b σ h kNeg θ := le_antisymm (by
      by_contra! hlt
      have h1' := (isHPlusSplit_beta h2 hθ).strictMonoOn_Ici
        (h2.continuous_HPlus_fst h1 θ) le_rfl hlt.le hlt
      dsimp only at h1'; rw [hlz, hjbLevelZero_apply, hmax] at h1'; exact lt_irrefl _ h1') hβ
    exact HPlus_lt_slEigenvalue_of_eq_betaPlus h1 h2 hβ_eq hab hθ

/-- When $\Gamma(\beta_0) \ge \beta_0$, there is a unique crossing $\beta_1 \ge \beta_0$ with
$\Gamma(\beta_1) = \beta_1$. -/
theorem existsUnique_hjbGamma_cross {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) (hle : hjbBetaStart b σ h kPos kNeg θ ≤
      hjbGamma b σ h kPos kNeg θ (hjbBetaStart b σ h kPos kNeg θ)) :
    ∃! β₁ : ℝ, hjbBetaStart b σ h kPos kNeg θ ≤ β₁ ∧ hjbGamma b σ h kPos kNeg θ β₁ = β₁ := by
  let β₀ := hjbBetaStart b σ h kPos kNeg θ
  let d : ℝ → ℝ := fun β ↦ hjbGamma b σ h kPos kNeg θ β - β
  have hanti : StrictAntiOn d (Ici β₀) := fun _ hx _ hy hxy ↦
    sub_lt_sub (hjbGamma_strictAntiOn h1 h2 hθ hx hy hxy) hxy
  have hd_R : d (max β₀ (alphaMinus b σ h kPos θ)) ≤ 0 := by
    have h1' := hjbGamma_le_alphaMinus h1 h2 hθ (le_max_left β₀ (alphaMinus b σ h kPos θ))
    dsimp only [d]; linarith [le_max_right β₀ (alphaMinus b σ h kPos θ)]
  obtain ⟨β₁, hβ₁, heq⟩ := intermediate_value_Icc' (le_max_left _ _)
    (((hjbGamma_continuousOn h1 h2 hθ).mono Icc_subset_Ici_self).sub continuousOn_id)
    ⟨hd_R, sub_nonneg.mpr hle⟩
  have heq₁ : hjbGamma b σ h kPos kNeg θ β₁ = β₁ := sub_eq_zero.mp heq
  exact ⟨β₁, ⟨hβ₁.1, heq₁⟩, fun β' ⟨hβ', heq'⟩ ↦
    hanti.injOn hβ' hβ₁.1 (by dsimp only [d]; rw [heq', heq₁, sub_self, sub_self])⟩

/-- Existence of a starting right boundary $\beta \ge \beta_0(\theta)$ with
$\Gamma(\beta) < \beta$ and $H_+(\beta, \theta) < \uplambda(\Gamma(\beta), \beta, \theta)$. -/
theorem exists_hjbBeta_low {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    ∃ β : ℝ, hjbBetaStart b σ h kPos kNeg θ ≤ β ∧ hjbGamma b σ h kPos kNeg θ β < β ∧
      HPlus b σ h kNeg β θ <
        slEigenvalue b σ h kPos kNeg (hjbGamma b σ h kPos kNeg θ β) β θ := by
  let β₀ := hjbBetaStart b σ h kPos kNeg θ
  by_cases hlt : hjbGamma b σ h kPos kNeg θ β₀ < β₀
  · exact ⟨β₀, le_rfl, hlt, HPlus_lt_slEigenvalue_of_eq_levelZero h1 h2 hθ
      (hjbGamma_le_alphaMinus h1 h2 hθ le_rfl) (betaPlus_le_hjbBetaStart h1 h2 hθ) hlt
      (HMinus_hjbGamma h1 h2 hθ le_rfl) (HPlus_hjbBetaStart h1 h2 hθ)⟩
  · obtain ⟨β₁, ⟨hβ₁_ge, hβ₁_eq⟩, _⟩ := existsUnique_hjbGamma_cross h1 h2 hθ (not_lt.mp hlt)
    obtain ⟨xw, _, hmaxw⟩ := isCompact_Icc.exists_isMaxOn ⟨β₁, ⟨by linarith, by linarith⟩⟩
      ((contDiff_one_slWeight h1 θ).continuous.continuousOn :
        ContinuousOn _ (Icc (β₁ - 1) (β₁ + 1)))
    let wmax := slWeight b σ θ xw; have hwmax : 0 < wmax := slWeight_pos h1 hθ xw
    let cl := slKappaLeft b σ kPos θ β₁ / 2; let cr := slKappaRight b σ kNeg θ β₁ / 2
    have hcl : 0 < cl := half_pos (slKappaLeft_pos hθ (h2.kPos_pos β₁))
    have hcr : 0 < cr := half_pos (slKappaRight_pos hθ (h2.kNeg_pos β₁))
    let H0 := max 1 (HPlus b σ h kNeg β₁ θ + 1)
    have hH0 : 0 < H0 := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
    let ε := min 1 ((cl + cr) / (2 * H0 * wmax))
    have hε : 0 < ε := lt_min one_pos (by positivity)
    have hΓ_t : Tendsto (hjbGamma b σ h kPos kNeg θ) (𝓝[>] β₁) (𝓝 β₁) := by
      have hΓ_t0 := (hjbGamma_continuousOn h1 h2 hθ β₁ hβ₁_ge).mono_left
        (nhdsWithin_mono β₁ fun (x : ℝ) (hx : x ∈ Ioi β₁) ↦ hβ₁_ge.trans hx.le)
      rwa [hβ₁_eq] at hΓ_t0
    have hκl := (hasDerivAt_slKappaLeft_arg (θ := θ) h1
      ((h2.contDiff_kPos.of_le one_le_two).differentiable one_ne_zero β₁)).continuousAt
    have hκr := (hasDerivAt_slKappaRight_arg (θ := θ) h1
      ((h2.contDiff_kNeg.of_le one_le_two).differentiable one_ne_zero β₁)).continuousAt
    have hev : ∀ᶠ β in 𝓝[>] β₁, β₁ < β ∧ β < β₁ + ε ∧ β₁ - ε < hjbGamma b σ h kPos kNeg θ β ∧
        cl < slKappaLeft b σ kPos θ (hjbGamma b σ h kPos kNeg θ β) ∧
        cr < slKappaRight b σ kNeg θ β ∧ HPlus b σ h kNeg β θ < H0 := by
      filter_upwards [eventually_mem_nhdsWithin,
        nhdsWithin_le_nhds (eventually_lt_nhds (by linarith : β₁ < β₁ + ε)),
        hΓ_t.eventually (eventually_gt_nhds (by linarith : β₁ - ε < β₁)),
        hΓ_t.eventually (hκl.eventually (eventually_gt_nhds
          (show cl < slKappaLeft b σ kPos θ β₁ from
            half_lt_self (slKappaLeft_pos hθ (h2.kPos_pos β₁))))),
        nhdsWithin_le_nhds (hκr.eventually (eventually_gt_nhds
          (show cr < slKappaRight b σ kNeg θ β₁ from
            half_lt_self (slKappaRight_pos (b := b) (σ := σ) hθ (h2.kNeg_pos β₁))))),
        nhdsWithin_le_nhds ((h2.continuous_HPlus_fst h1 θ).continuousAt.eventually
          (eventually_lt_nhds (lt_of_lt_of_le (lt_add_one _) (le_max_right 1 _))))] with
        β h1' h2' h3' h4' h5' h6'
      exact ⟨h1', h2', h3', h4', h5', h6'⟩
    have : (𝓝[>] β₁).NeBot := nhdsWithin_Ioi_neBot le_rfl
    obtain ⟨β, hβ_gt, hβ_hi, hΓ_lo, hκl_gt, hκr_gt, hH_lt⟩ := hev.exists
    have hβ_ge : β₀ ≤ β := hβ₁_ge.trans hβ_gt.le
    have hΓ_lt : hjbGamma b σ h kPos kNeg θ β < β := by
      have := hjbGamma_strictAntiOn h1 h2 hθ hβ₁_ge hβ_ge hβ_gt; linarith [hβ₁_eq]
    have hq : H0 < (slKappaLeft b σ kPos θ (hjbGamma b σ h kPos kNeg θ β) +
        slKappaRight b σ kNeg θ β) / ((β - hjbGamma b σ h kPos kNeg θ β) * wmax) := by
      rw [lt_div_iff₀ (mul_pos (sub_pos.mpr hΓ_lt) hwmax)]
      have hgap : β - hjbGamma b σ h kPos kNeg θ β < (cl + cr) / (H0 * wmax) := by
        have h1' : ε ≤ (cl + cr) / (2 * H0 * wmax) := min_le_right _ _
        have h2' : (cl + cr) / (H0 * wmax) = 2 * ((cl + cr) / (2 * H0 * wmax)) := by ring
        linarith
      have hm := mul_lt_mul_of_pos_right hgap (mul_pos hH0 hwmax)
      rw [div_mul_cancel₀ _ (mul_pos hH0 hwmax).ne'] at hm; linarith
    exact ⟨β, hβ_ge, hΓ_lt, hH_lt.trans (hq.trans_le (short_interval_le_slEigenvalue h1 h2 hΓ_lt hθ
      fun x hx ↦ hmaxw (Icc_subset_Icc (by linarith [min_le_left 1 ((cl + cr) / (2 * H0 * wmax))])
        (by linarith [min_le_left 1 ((cl + cr) / (2 * H0 * wmax))]) hx)))⟩

end RayleighLowerBound

/-! ### 3. Derivative-Free Barrier Monotonicity and Theorem 3(I) -/

section Theorem1I

/-- Free-boundary fixed-point system for Theorem 3(I) (eqs. (39)–(40)):
$\alpha < \alpha_-(\theta)$, $\beta_+(\theta) < \beta$, $\alpha < \beta$, and
$\uplambda(\alpha, \beta, \theta) = H_-(\alpha, \theta) = H_+(\beta, \theta)$. -/
@[nolint defsWithUnderscore]
def IsHJBFixedPointPair (b σ h kPos kNeg : ℝ → ℝ) (θ α β : ℝ) : Prop :=
  α < alphaMinus b σ h kPos θ ∧ betaPlus b σ h kNeg θ < β ∧ α < β ∧
    slEigenvalue b σ h kPos kNeg α β θ = HMinus b σ h kPos α θ ∧
    slEigenvalue b σ h kPos kNeg α β θ = HPlus b σ h kNeg β θ

theorem isHJBFixedPointPair_def (b σ h kPos kNeg : ℝ → ℝ) (θ α β : ℝ) :
    IsHJBFixedPointPair b σ h kPos kNeg θ α β =
      (α < alphaMinus b σ h kPos θ ∧ betaPlus b σ h kNeg θ < β ∧ α < β ∧
        slEigenvalue b σ h kPos kNeg α β θ = HMinus b σ h kPos α θ ∧
        slEigenvalue b σ h kPos kNeg α β θ = HPlus b σ h kNeg β θ) := by rfl

@[simp, grind =]
theorem isHJBFixedPointPair_iff (b σ h kPos kNeg : ℝ → ℝ) (θ α β : ℝ) :
    IsHJBFixedPointPair b σ h kPos kNeg θ α β ↔
      α < alphaMinus b σ h kPos θ ∧ betaPlus b σ h kNeg θ < β ∧ α < β ∧
        slEigenvalue b σ h kPos kNeg α β θ = HMinus b σ h kPos α θ ∧
        slEigenvalue b σ h kPos kNeg α β θ = HPlus b σ h kNeg β θ := Iff.rfl

private lemma continuousAt_slEigenfun_left {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {β₃ θ α₀ : ℝ} (hθ : 0 < θ) (hα₀ : α₀ < β₃) :
    ContinuousAt (fun α ↦ slEigenfun b σ h kPos kNeg α β₃ θ α) α₀ := by
  have hcu : ∀ {g : ℝ → ℝ}, TendstoUniformlyOn (fun _ : ℝ ↦ g) g (𝓝 α₀) (Icc (α₀ - 1) β₃) :=
    fun {g} ↦ Metric.tendstoUniformlyOn_iff.2 fun _ hε ↦
      Eventually.of_forall fun _ _ _ ↦ by simpa only [dist_self] using hε
  have hunif := ODE.tendsto_robinPrincipalEigenfun_uniform (P := ℝ) (F := 𝓝 α₀) (q₀ := α₀)
    (p := fun _ ↦ scaleDensity b σ) (r := fun _ ↦ slPotential b σ h θ)
    (w := fun _ ↦ slWeight b σ θ) (a := fun x ↦ x) (b := fun _ ↦ β₃)
    (κa := slKappaLeft b σ kPos θ) (κb := fun _ ↦ slKappaRight b σ kNeg θ β₃)
    (A := α₀ - 1) (B := β₃) hα₀ (by linarith) le_rfl (contDiff_one_scaleDensity h1)
    (scaleDensity_pos b σ) (continuous_slPotential h1 h2.continuous_h θ).continuousOn
    (contDiff_one_slWeight h1 θ).continuous.continuousOn (fun x _ ↦ slWeight_pos h1 hθ x)
    tendsto_id tendsto_const_nhds
    ((eventually_ge_nhds (by linarith : α₀ - 1 < α₀)).mono fun (x : ℝ) hx ↦ ⟨hx, le_rfl⟩)
    (hasDerivAt_slKappaLeft_arg (θ := θ) h1
      ((h2.contDiff_kPos.of_le one_le_two).differentiable one_ne_zero α₀)).continuousAt.tendsto
    tendsto_const_nhds (Eventually.of_forall fun _ ↦ (contDiff_one_scaleDensity h1).contDiffOn)
    (Eventually.of_forall fun _ ↦ (continuous_slPotential h1 h2.continuous_h θ).continuousOn)
    (Eventually.of_forall fun _ ↦ (contDiff_one_slWeight h1 θ).continuous.continuousOn)
    hcu hcu hcu
  let φ₀ := slEigenfun b σ h kPos kNeg α₀ β₃ θ
  have hproj : Tendsto (fun α ↦ φ₀ (Set.projIcc α₀ β₃ hα₀.le α)) (𝓝 α₀) (𝓝 (φ₀ α₀)) := by
    have hc : Continuous (fun α ↦ φ₀ (Set.projIcc α₀ β₃ hα₀.le α)) :=
      (contDiff_two_slEigenfun h1 h2 hα₀ hθ).continuous.comp
        (continuous_subtype_val.comp continuous_projIcc)
    simpa only [show (Set.projIcc α₀ β₃ hα₀.le α₀ : ℝ) = α₀ from
      congrArg Subtype.val (Set.projIcc_of_mem hα₀.le (left_mem_Icc.2 hα₀.le))] using
      hc.continuousAt.tendsto (x := α₀)
  rw [ContinuousAt, Metric.tendsto_nhds]; intro ε hε
  filter_upwards [eventually_lt_nhds hα₀, hunif (ε / 2) (half_pos hε),
    hproj.eventually (Metric.ball_mem_nhds (φ₀ α₀) (half_pos hε))] with α hα hφ_u hpj
  have h1' := (hφ_u α (left_mem_Icc.2 hα.le)).1
  rw [← slEigenfun_apply, ← slEigenfun_apply] at h1'; rw [Real.dist_eq] at hpj ⊢
  exact (abs_sub_le _ (φ₀ (Set.projIcc α₀ β₃ hα₀.le α)) _).trans_lt (by linarith)

private lemma slEigenvalue_left_barrier {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {α₃ α₂ β₃ θ : ℝ} (hθ : 0 < θ)
    (hα₃₂ : α₃ < α₂) (hα₂β₃ : α₂ < β₃) (hα₂_am : α₂ ≤ alphaMinus b σ h kPos θ)
    (hle : HMinus b σ h kPos α₃ θ ≤ slEigenvalue b σ h kPos kNeg α₃ β₃ θ) :
    HMinus b σ h kPos α₃ θ < slEigenvalue b σ h kPos kNeg α₂ β₃ θ := by
  let f : ℝ → ℝ := fun α ↦ slEigenvalue b σ h kPos kNeg α β₃ θ
  let C : ℝ → ℝ := fun α ↦
    (2 * θ * scaleDensity b σ α / σ α ^ 2) * slEigenfun b σ h kPos kNeg α β₃ θ α ^ 2
  have hC_cont : ContinuousOn C (Iio β₃) := fun α (hα : α < β₃) ↦
    (((continuousAt_const.mul (continuous_scaleDensity h1).continuousAt).div
      (h1.continuous_diff.pow 2).continuousAt (h1.sq_diff_ne_zero α)).mul
      ((continuousAt_slEigenfun_left h1 h2 hθ hα).pow 2)).continuousWithinAt
  let E : ℝ → ℝ := fun α ↦ Real.exp (-∫ s in α₃..α, C s)
  let D : ℝ → ℝ := fun α ↦ E α * (f α - HMinus b σ h kPos α₃ θ)
  have hD_deriv : ∀ α ∈ Icc α₃ α₂,
      HasDerivAt D (C α * E α * (HMinus b σ h kPos α₃ θ - HMinus b σ h kPos α θ)) α := fun α hα ↦ by
    have hαβ : α < β₃ := hα.2.trans_lt hα₂β₃
    have hF := integral_hasDerivAt_right
      ((hC_cont.mono fun _ hx ↦ lt_of_le_of_lt (uIcc_of_le hα.1 ▸ hx).2 hαβ).intervalIntegrable)
      (hC_cont.stronglyMeasurableAtFilter isOpen_Iio α hαβ)
      ((hC_cont.continuousWithinAt hαβ).continuousAt (isOpen_Iio.mem_nhds hαβ))
    have hE : HasDerivAt E (-C α * E α) α :=
      (hF.neg.exp).congr_deriv (by simp only [Pi.neg_apply]; ring)
    refine (hE.mul ((hasDerivAt_slEigenvalue_left h1 h2 hαβ hθ).sub_const _)).congr_deriv ?_
    dsimp only [E, f, C]; ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope D
    (fun α ↦ C α * E α * (HMinus b σ h kPos α₃ θ - HMinus b σ h kPos α θ)) hα₃₂
    (fun α hα ↦ (hD_deriv α hα).continuousAt.continuousWithinAt)
    fun α hα ↦ hD_deriv α (Ioo_subset_Icc_self hα)
  have hCc_pos := mul_pos (div_pos (mul_pos (mul_pos two_pos hθ) (scaleDensity_pos b σ c))
    (h1.sq_diff_pos c)) (sq_pos_of_ne_zero (slEigenfun_pos h1 h2 (hc.2.trans hα₂β₃) hθ c
      (left_mem_Icc.2 (hc.2.trans hα₂β₃).le)).ne')
  have hHc_lt := (isHMinusSplit_alpha h2 hθ).strictAntiOn_Iic (h2.continuous_HMinus_fst h1 θ)
    (hα₃₂.le.trans hα₂_am) (hc.2.le.trans hα₂_am) hc.1
  have hsp : 0 < (D α₂ - D α₃) / (α₂ - α₃) := by
    rw [← hslope]; exact mul_pos (mul_pos hCc_pos (Real.exp_pos _)) (sub_pos.mpr hHc_lt)
  have hD₂_gt : D α₃ < D α₂ := by linarith [(div_pos_iff_of_pos_right (sub_pos.mpr hα₃₂)).1 hsp]
  have hD₃_nn : 0 ≤ D α₃ := by
    dsimp only [D]; rw [show E α₃ = 1 by simp [E], one_mul]; exact sub_nonneg.mpr hle
  exact sub_pos.mp (pos_of_mul_pos_right (hD₃_nn.trans_lt hD₂_gt) (Real.exp_pos _).le)

private lemma slEigenvalue_right_barrier {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {α₂ β₂ β₃ θ : ℝ} (hθ : 0 < θ)
    (hα₂β₂ : α₂ < β₂) (hβ₂₃ : β₂ < β₃)
    (hH_le : ∀ β ∈ Icc β₂ β₃, HPlus b σ h kNeg β θ ≤ HPlus b σ h kNeg β₃ θ)
    (hgt : HPlus b σ h kNeg β₃ θ < slEigenvalue b σ h kPos kNeg α₂ β₃ θ) :
    slEigenvalue b σ h kPos kNeg α₂ β₃ θ < slEigenvalue b σ h kPos kNeg α₂ β₂ θ := by
  let g : ℝ → ℝ := fun β ↦ slEigenvalue b σ h kPos kNeg α₂ β θ
  let C : ℝ → ℝ := fun β ↦
    2 * θ * scaleDensity b σ β / σ β ^ 2 * slEigenfun b σ h kPos kNeg α₂ β θ β ^ 2
  have hg_d : ∀ β ∈ Icc β₂ β₃, HasDerivAt g (-(C β * (g β - HPlus b σ h kNeg β θ))) β :=
    fun β hβ ↦ hasDerivAt_slEigenvalue_right h1 h2 (hα₂β₂.trans_le hβ.1) hθ
  have hC_pos : ∀ β ∈ Icc β₂ β₃, 0 < C β := fun β hβ ↦ mul_pos
    (div_pos (mul_pos (mul_pos two_pos hθ) (scaleDensity_pos b σ β)) (h1.sq_diff_pos β))
    (sq_pos_of_ne_zero (slEigenfun_pos h1 h2 (hα₂β₂.trans_le hβ.1) hθ β
      (right_mem_Icc.2 (hα₂β₂.trans_le hβ.1).le)).ne')
  by_contra! hle
  have h_neg : -(C β₃ * (g β₃ - HPlus b σ h kNeg β₃ θ)) < 0 := by
    linarith [mul_pos (hC_pos β₃ (right_mem_Icc.2 hβ₂₃.le)) (sub_pos.mpr hgt)]
  obtain ⟨δ, hδ_p, hδ⟩ := Metric.mem_nhdsWithin_iff.1
    ((hasDerivAt_iff_tendsto_slope.1 (hg_d β₃ (right_mem_Icc.2 hβ₂₃.le))).eventually
      (Iio_mem_nhds h_neg))
  let β₁ := max ((β₂ + β₃) / 2) (β₃ - δ / 2)
  have hβ₁_mem : β₁ ∈ Icc β₂ β₃ := ⟨le_max_of_le_left (by linarith),
    max_le (by linarith) (by linarith)⟩
  have hβ₁_lt : β₁ < β₃ := max_lt (by linarith) (by linarith)
  have hs_neg : slope g β₃ β₁ < 0 := hδ ⟨by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt]
    exact ⟨by linarith [le_max_right ((β₂ + β₃) / 2) (β₃ - δ / 2)], by linarith⟩, hβ₁_lt.ne⟩
  rw [slope_def_field] at hs_neg
  have hβ₁_gt : g β₃ < g β₁ := by
    have hm := mul_lt_mul_of_neg_right hs_neg (sub_neg.mpr hβ₁_lt)
    rw [div_mul_cancel₀ _ (sub_neg.mpr hβ₁_lt).ne, zero_mul] at hm; linarith
  obtain ⟨m, hm, hmax⟩ := isCompact_Icc.exists_isMaxOn ⟨β₂, left_mem_Icc.2 hβ₂₃.le⟩
    fun β hβ ↦ (hg_d β hβ).continuousAt.continuousWithinAt
  have hgm : g β₃ < g m := hβ₁_gt.trans_le (hmax hβ₁_mem)
  have hm_gt : β₂ < m := lt_of_le_of_ne hm.1 fun h ↦ by linarith [h ▸ hgm]
  have hm_lt : m < β₃ := lt_of_le_of_ne hm.2 fun h ↦ by linarith [h ▸ hgm]
  have heq0 := (hmax.isLocalMax (Icc_mem_nhds hm_gt hm_lt)).hasDerivAt_eq_zero (hg_d m hm)
  have hm_eq : g m = HPlus b σ h kNeg m θ := eq_of_sub_eq_zero
    ((mul_eq_zero.1 (neg_eq_zero.1 heq0)).resolve_left (hC_pos m hm).ne')
  linarith [hH_le m hm]

/-- Derivative-free two-step barrier monotonicity: for $\beta_0(\theta) \le \beta_2 < \beta_3$
with $\Gamma(\beta_2) < \beta_2$, if $H_+(\beta_3, \theta) \le \uplambda(\Gamma(\beta_3),
\beta_3, \theta)$, then both $H_+(\beta_3, \theta) < \uplambda(\Gamma(\beta_2), \beta_2,
\theta)$ and $H_+(\beta_2, \theta) < \uplambda(\Gamma(\beta_2), \beta_2, \theta)$. -/
theorem slEigenvalue_barrier_mono {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {β₂ β₃ θ : ℝ} (hθ : 0 < θ)
    (hβ₂ : hjbBetaStart b σ h kPos kNeg θ ≤ β₂) (hβ₂₃ : β₂ < β₃)
    (hΓ₂ : hjbGamma b σ h kPos kNeg θ β₂ < β₂)
    (hle : HPlus b σ h kNeg β₃ θ ≤
      slEigenvalue b σ h kPos kNeg (hjbGamma b σ h kPos kNeg θ β₃) β₃ θ) :
    HPlus b σ h kNeg β₃ θ < slEigenvalue b σ h kPos kNeg (hjbGamma b σ h kPos kNeg θ β₂) β₂ θ ∧
      HPlus b σ h kNeg β₂ θ <
        slEigenvalue b σ h kPos kNeg (hjbGamma b σ h kPos kNeg θ β₂) β₂ θ := by
  let α₂ := hjbGamma b σ h kPos kNeg θ β₂; have hβ₃ := hβ₂.trans hβ₂₃.le
  have hstep1 : HPlus b σ h kNeg β₃ θ < slEigenvalue b σ h kPos kNeg α₂ β₃ θ := by
    rw [← HMinus_hjbGamma h1 h2 hθ hβ₃]
    exact slEigenvalue_left_barrier h1 h2 hθ (hjbGamma_strictAntiOn h1 h2 hθ hβ₂ hβ₃ hβ₂₃)
      (hΓ₂.trans hβ₂₃) (hjbGamma_le_alphaMinus h1 h2 hθ hβ₂) (by rwa [HMinus_hjbGamma h1 h2 hθ hβ₃])
  have hmono := (isHPlusSplit_beta h2 hθ).strictMonoOn_Ici (h2.continuous_HPlus_fst h1 θ)
  have hbp := betaPlus_le_hjbBetaStart h1 h2 hθ
  have hstep2 := slEigenvalue_right_barrier h1 h2 hθ hΓ₂ hβ₂₃
    (fun β hβ ↦ hmono.monotoneOn (hbp.trans (hβ₂.trans hβ.1)) (hbp.trans hβ₃) hβ.2) hstep1
  exact ⟨hstep1.trans hstep2,
    (hmono (hbp.trans hβ₂) (hbp.trans hβ₃) hβ₂₃).trans (hstep1.trans hstep2)⟩

private lemma isHJBFixedPointPair_iff_hjbGamma {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ α β : ℝ} (hθ : 0 < θ) :
    IsHJBFixedPointPair b σ h kPos kNeg θ α β ↔
      hjbBetaStart b σ h kPos kNeg θ < β ∧ α = hjbGamma b σ h kPos kNeg θ β ∧
        α < β ∧ slEigenvalue b σ h kPos kNeg α β θ = HPlus b σ h kNeg β θ := by
  rw [isHJBFixedPointPair_iff]; constructor
  · rintro ⟨hα, hβ, hαβ, hHm, hHp⟩
    have hmono := (isHPlusSplit_beta h2 hθ).strictMonoOn_Ici (h2.continuous_HPlus_fst h1 θ)
    have hHm_gt := (isHMinusSplit_alpha h2 hθ).strictAntiOn_Iic
      (h2.continuous_HMinus_fst h1 θ) hα.le le_rfl hα
    have hlz_lt : hjbLevelZero b σ h kPos kNeg θ < HPlus b σ h kNeg β θ := by
      rw [hjbLevelZero_apply]; exact max_lt (by linarith) (hmono le_rfl hβ.le hβ)
    have hβ₀_lt : hjbBetaStart b σ h kPos kNeg θ < β := by
      rw [← HPlus_hjbBetaStart h1 h2 hθ] at hlz_lt; by_contra! hle
      have := hmono.monotoneOn hβ.le (betaPlus_le_hjbBetaStart h1 h2 hθ) hle; linarith
    exact ⟨hβ₀_lt, eq_hjbGamma_of_eq h1 h2 hθ hα.le (by linarith), hαβ, hHp⟩
  · rintro ⟨hβ₀, rfl, hαβ, hHp⟩
    exact ⟨hjbGamma_lt_alphaMinus h1 h2 hθ hβ₀, (betaPlus_le_hjbBetaStart h1 h2 hθ).trans_lt hβ₀,
      hαβ, by rw [HMinus_hjbGamma h1 h2 hθ hβ₀.le, hHp], hHp⟩

/-- **Theorem 3(I)** (eqs. (39)–(40)): under `Assumption1` and
`Assumption2`, for every $\theta > 0$ there exists a unique free-boundary pair
$(\alpha_\star(\theta), \beta_\star(\theta))$ satisfying $\alpha_\star(\theta) <
\alpha_-(\theta)$, $\beta_+(\theta) < \beta_\star(\theta)$, $\alpha_\star(\theta) <
\beta_\star(\theta)$, and $\uplambda(\alpha_\star(\theta), \beta_\star(\theta), \theta) =
H_-(\alpha_\star(\theta), \theta) = H_+(\beta_\star(\theta), \theta)$. -/
theorem existsUnique_hjbFixedPointPair {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    ∃! p : ℝ × ℝ, IsHJBFixedPointPair b σ h kPos kNeg θ p.1 p.2 := by
  obtain ⟨β_low, hβ₀_low, hΓ_low, hlow_lt⟩ := exists_hjbBeta_low h1 h2 hθ
  let Λ_low := slEigenvalue b σ h kPos kNeg (hjbGamma b σ h kPos kNeg θ β_low) β_low θ
  obtain ⟨R, hR⟩ := tendsto_atTop_atTop.1 (h2.tendsto_HPlus_atTop hθ) (Λ_low + 1)
  let β_high := max (β_low + 1) R
  have hβ_lh : β_low < β_high := lt_of_lt_of_le (lt_add_one β_low) (le_max_left _ _)
  have hH_high_gt : Λ_low < HPlus b σ h kNeg β_high θ := by linarith [hR β_high (le_max_right _ _)]
  have hhigh_lt : slEigenvalue b σ h kPos kNeg (hjbGamma b σ h kPos kNeg θ β_high) β_high θ <
      HPlus b σ h kNeg β_high θ := by
    by_contra! hle
    exact absurd (hH_high_gt.trans (slEigenvalue_barrier_mono h1 h2 hθ hβ₀_low hβ_lh hΓ_low hle).1)
      (lt_irrefl _)
  let Φ : ℝ → ℝ := fun β ↦
    slEigenvalue b σ h kPos kNeg (hjbGamma b σ h kPos kNeg θ β) β θ - HPlus b σ h kNeg β θ
  have hΦ_cont : ContinuousOn Φ (Icc β_low β_high) := ((h2.slEigenvalue_continuousOn h1).comp
    (((hjbGamma_continuousOn h1 h2 hθ).mono fun (β : ℝ) (hβ : β ∈ Icc β_low β_high) ↦
      hβ₀_low.trans hβ.1).prodMk (continuousOn_id.prodMk continuousOn_const))
    fun (β : ℝ) (hβ : β ∈ Icc β_low β_high) ↦
      ⟨((hjbGamma_strictAntiOn h1 h2 hθ).antitoneOn hβ₀_low
        (hβ₀_low.trans hβ.1) hβ.1).trans_lt (hΓ_low.trans_le hβ.1), hθ⟩).sub
    (h2.continuous_HPlus_fst h1 θ).continuousOn
  obtain ⟨βs, hβs, hΦ_eq⟩ := intermediate_value_Icc' hβ_lh.le hΦ_cont
    ⟨(sub_neg.mpr hhigh_lt).le, (sub_pos.mpr hlow_lt).le⟩
  have hβs_gt : β_low < βs := lt_of_le_of_ne hβs.1 fun heq ↦ by
    have hlow' : 0 < Φ β_low := sub_pos.mpr hlow_lt; rw [← heq] at hΦ_eq; linarith
  have hβ₀_lt := hβ₀_low.trans_lt hβs_gt
  have hΓs_lt : hjbGamma b σ h kPos kNeg θ βs < βs :=
    (hjbGamma_strictAntiOn h1 h2 hθ hβ₀_low (hβ₀_low.trans hβs.1) hβs_gt).trans
      (hΓ_low.trans hβs_gt)
  refine ⟨(hjbGamma b σ h kPos kNeg θ βs, βs),
    (isHJBFixedPointPair_iff_hjbGamma h1 h2 hθ).mpr ⟨hβ₀_lt, rfl, hΓs_lt, sub_eq_zero.mp hΦ_eq⟩, ?_⟩
  rintro ⟨α', β'⟩ hp'; dsimp only at hp'
  obtain ⟨hβ₀', rfl, hΓ', hHp'⟩ := (isHJBFixedPointPair_iff_hjbGamma h1 h2 hθ).mp hp'
  have hβ_eq : β' = βs := by
    by_contra hne; rcases lt_or_gt_of_ne hne with hlt | hgt
    · have := (slEigenvalue_barrier_mono h1 h2 hθ hβ₀'.le hlt hΓ' (sub_eq_zero.mp hΦ_eq).ge).2
      linarith
    · have := (slEigenvalue_barrier_mono h1 h2 hθ hβ₀_lt.le hgt hΓs_lt hHp'.ge).2
      linarith [sub_eq_zero.mp hΦ_eq]
  subst hβ_eq; rfl

/-- Canonical lower optimal free boundary $\alpha_\star(\theta)$ from Theorem 3(I). -/
@[nolint defsWithUnderscore]
noncomputable def alphaStar (b σ h kPos kNeg : ℝ → ℝ) (θ : ℝ) : ℝ :=
  @dite ℝ (∃ p : ℝ × ℝ, IsHJBFixedPointPair b σ h kPos kNeg θ p.1 p.2)
    (Classical.propDecidable _) (fun hp ↦ hp.choose.1) (fun _ ↦ 0)

/-- Canonical upper optimal free boundary $\beta_\star(\theta)$ from Theorem 3(I). -/
@[nolint defsWithUnderscore]
noncomputable def betaStar (b σ h kPos kNeg : ℝ → ℝ) (θ : ℝ) : ℝ :=
  @dite ℝ (∃ p : ℝ × ℝ, IsHJBFixedPointPair b σ h kPos kNeg θ p.1 p.2)
    (Classical.propDecidable _) (fun hp ↦ hp.choose.2) (fun _ ↦ 0)

/-- Canonical optimal risk-sensitive value $\lambda_\star(\theta) =
\uplambda(\alpha_\star(\theta), \beta_\star(\theta), \theta)$ from eq. (40). -/
@[nolint defsWithUnderscore]
noncomputable def lambdaStar (b σ h kPos kNeg : ℝ → ℝ) (θ : ℝ) : ℝ :=
  slEigenvalue b σ h kPos kNeg (alphaStar b σ h kPos kNeg θ) (betaStar b σ h kPos kNeg θ) θ

theorem alphaStar_def (b σ h kPos kNeg : ℝ → ℝ) (θ : ℝ) : alphaStar b σ h kPos kNeg θ =
    @dite ℝ (∃ p : ℝ × ℝ, IsHJBFixedPointPair b σ h kPos kNeg θ p.1 p.2)
      (Classical.propDecidable _) (fun hp ↦ hp.choose.1) (fun _ ↦ 0) := by rfl

theorem betaStar_def (b σ h kPos kNeg : ℝ → ℝ) (θ : ℝ) : betaStar b σ h kPos kNeg θ =
    @dite ℝ (∃ p : ℝ × ℝ, IsHJBFixedPointPair b σ h kPos kNeg θ p.1 p.2)
      (Classical.propDecidable _) (fun hp ↦ hp.choose.2) (fun _ ↦ 0) := by rfl

theorem lambdaStar_def (b σ h kPos kNeg : ℝ → ℝ) (θ : ℝ) : lambdaStar b σ h kPos kNeg θ =
    slEigenvalue b σ h kPos kNeg (alphaStar b σ h kPos kNeg θ) (betaStar b σ h kPos kNeg θ) θ := by
  rfl

@[simp, grind =]
theorem lambdaStar_apply (b σ h kPos kNeg : ℝ → ℝ) (θ : ℝ) : lambdaStar b σ h kPos kNeg θ =
    slEigenvalue b σ h kPos kNeg (alphaStar b σ h kPos kNeg θ) (betaStar b σ h kPos kNeg θ) θ := by
  rfl

theorem isHJBFixedPointPair_star {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) : IsHJBFixedPointPair b σ h kPos kNeg θ
      (alphaStar b σ h kPos kNeg θ) (betaStar b σ h kPos kNeg θ) := by
  have hex := (existsUnique_hjbFixedPointPair h1 h2 hθ).exists
  rw [alphaStar_def, betaStar_def, @dite_eq_left _ (Classical.propDecidable _) hex,
    @dite_eq_left _ (Classical.propDecidable _) hex]; exact hex.choose_spec

theorem alphaStar_lt_alphaMinus {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    alphaStar b σ h kPos kNeg θ < alphaMinus b σ h kPos θ := (isHJBFixedPointPair_star h1 h2 hθ).1

theorem betaPlus_lt_betaStar {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    betaPlus b σ h kNeg θ < betaStar b σ h kPos kNeg θ := (isHJBFixedPointPair_star h1 h2 hθ).2.1

theorem alphaStar_lt_betaStar {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    alphaStar b σ h kPos kNeg θ < betaStar b σ h kPos kNeg θ :=
  (isHJBFixedPointPair_star h1 h2 hθ).2.2.1

theorem lambdaStar_eq_HMinus {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    lambdaStar b σ h kPos kNeg θ = HMinus b σ h kPos (alphaStar b σ h kPos kNeg θ) θ :=
  (isHJBFixedPointPair_star h1 h2 hθ).2.2.2.1

theorem lambdaStar_eq_HPlus {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    lambdaStar b σ h kPos kNeg θ = HPlus b σ h kNeg (betaStar b σ h kPos kNeg θ) θ :=
  (isHJBFixedPointPair_star h1 h2 hθ).2.2.2.2

theorem lambdaStar_pos {b σ h kPos kNeg : ℝ → ℝ} (h1 : Assumption1 b σ)
    (h2 : Assumption2 b σ h kPos kNeg) {θ : ℝ} (hθ : 0 < θ) :
    0 < lambdaStar b σ h kPos kNeg θ := by
  rw [lambdaStar_apply]; exact slEigenvalue_pos h1 h2 (alphaStar_lt_betaStar h1 h2 hθ) hθ

theorem eq_alphaStar_betaStar_of_isHJBFixedPointPair {b σ h kPos kNeg : ℝ → ℝ}
    (h1 : Assumption1 b σ) (h2 : Assumption2 b σ h kPos kNeg) {θ α β : ℝ} (hθ : 0 < θ)
    (hp : IsHJBFixedPointPair b σ h kPos kNeg θ α β) :
    α = alphaStar b σ h kPos kNeg θ ∧ β = betaStar b σ h kPos kNeg θ := by
  have huniq := (existsUnique_hjbFixedPointPair h1 h2 hθ).unique (y₁ := (α, β))
    (y₂ := (alphaStar b σ h kPos kNeg θ, betaStar b σ h kPos kNeg θ)) hp
    (isHJBFixedPointPair_star h1 h2 hθ)
  exact ⟨congrArg Prod.fst huniq, congrArg Prod.snd huniq⟩

end Theorem1I

/-! ### 4. Counterexamples to Auxiliary Steps in the Paper's Proof of Theorem 3(I) -/

section ErratumCounterexamples

/-- Counterexample in Example 3: for $c > 0$, $K > 0$, $\sigma_0 \ne 0$, and
$\theta > 0$, $\alpha_-(\theta) = \beta_+(\theta) = 0$ (so $\alpha_- < \beta_+$ fails) and
$H_+(\beta_+(\theta), \theta) = \frac{1}{2}\theta \sigma_0^2 K^2 > 0$ (disproving the
assumption $H_+(\beta_+) = 0$ in Section 4's proof of Theorem 3(I)). -/
theorem example3_HPlus_betaPlus_pos_and_alphaMinus_eq_betaPlus {σ₀ c K θ : ℝ}
    (hσ₀ : σ₀ ≠ 0) (hc : 0 < c) (hK : 0 < K) (hθ : 0 < θ) :
    let b : ℝ → ℝ := fun _ ↦ 0; let σ : ℝ → ℝ := fun _ ↦ σ₀
    let h : ℝ → ℝ := fun y ↦ c * y ^ 2; let kPos : ℝ → ℝ := fun _ ↦ K
    let kNeg : ℝ → ℝ := fun _ ↦ K
    Assumption1 b σ ∧ Assumption2 b σ h kPos kNeg ∧
      alphaMinus b σ h kPos θ = 0 ∧ betaPlus b σ h kNeg θ = 0 ∧
      alphaMinus b σ h kPos θ = betaPlus b σ h kNeg θ ∧
      HPlus b σ h kNeg (betaPlus b σ h kNeg θ) θ = (1 / 2) * θ * σ₀ ^ 2 * K ^ 2 ∧
      0 < HPlus b σ h kNeg (betaPlus b σ h kNeg θ) θ ∧
      HPlus b σ h kNeg (betaPlus b σ h kNeg θ) θ ≠ 0 := by
  intro b σ h kPos kNeg; obtain ⟨h1, h2⟩ := assumption1_and_assumption2_ex3 hσ₀ hc hK
  have ham := alphaMinus_ex3 hc hK σ₀ hθ; have hbp := betaPlus_ex3 hc hK σ₀ hθ
  have hHp : HPlus b σ h kNeg (betaPlus b σ h kNeg θ) θ = (1 / 2) * θ * σ₀ ^ 2 * K ^ 2 := by
    rw [hbp, HPlus_ex3]; ring
  have hpos : 0 < HPlus b σ h kNeg (betaPlus b σ h kNeg θ) θ :=
    hHp ▸ by positivity [sq_pos_of_ne_zero hσ₀]
  exact ⟨h1, h2, ham, hbp, ham.trans hbp.symm, hHp, hpos, hpos.ne'⟩

/-- Concrete Example 2 counterexample to $\Gamma(\beta_+) = \alpha_-$ in Section 4's proof of
Theorem 3(I): for $\gamma = 1, \mu = -10, \sigma_0 = 1, c = 1, K = 1, \theta = 10$, `Assumption1`
and `Assumption2` hold and $H_+(\beta_+(\theta), \theta) = 0$, yet
$H_-(\alpha, \theta) \ge \frac{59}{4} > 0$ for all $\alpha \le \alpha_-(\theta)$, so no
$\alpha \le \alpha_-(\theta)$ satisfies $H_-(\alpha, \theta) = H_+(\beta_+(\theta), \theta)$. -/
theorem example2_no_gamma_at_betaPlus :
    let b : ℝ → ℝ := fun y ↦ (1 : ℝ) * (-10 - y); let σ : ℝ → ℝ := fun _ ↦ (1 : ℝ)
    let h : ℝ → ℝ := fun y ↦ (1 : ℝ) * y ^ 2; let kPos : ℝ → ℝ := fun _ ↦ (1 : ℝ)
    let kNeg : ℝ → ℝ := fun _ ↦ (1 : ℝ); let θ : ℝ := 10
    Assumption1 b σ ∧ Assumption2 b σ h kPos kNeg ∧
      HPlus b σ h kNeg (betaPlus b σ h kNeg θ) θ = 0 ∧
      ∀ α : ℝ, α ≤ alphaMinus b σ h kPos θ →
        HMinus b σ h kPos α θ ≠ HPlus b σ h kNeg (betaPlus b σ h kNeg θ) θ := by
  intro b σ h kPos kNeg θ
  obtain ⟨h1, h2⟩ := assumption1_and_assumption2_ex2 (σ₀ := 1) (c := 1) (K := 1)
    one_ne_zero one_pos one_pos 1 (-10)
  have hbm_lt : betaMinus b σ h kNeg θ < betaPlus b σ h kNeg θ := by
    have hΔ : (1 / 2 : ℝ) * 10 * 1 ^ 2 * 1 ^ 2 - 1 ^ 2 * 1 ^ 2 / (4 * 1) + 1 * (-10) * 1 < 0 := by
      norm_num
    rw [betaMinus_ex2_of_neg one_pos 1 1 (-10) 1 10 hΔ,
      betaPlus_ex2_of_neg one_pos 1 1 (-10) 1 10 hΔ]
    linarith [Real.sqrt_pos.mpr (by norm_num : 0 < -((1 / 1 : ℝ) *
      ((1 / 2) * 10 * 1 ^ 2 * 1 ^ 2 - 1 ^ 2 * 1 ^ 2 / (4 * 1) + 1 * (-10) * 1)))]
  have hHp_zero : HPlus b σ h kNeg (betaPlus b σ h kNeg θ) θ = 0 :=
    ((isHPlusSplit_beta h2 (by norm_num : (0 : ℝ) < θ)).eq_zero_of_lt
      (h2.continuous_HPlus_fst h1 θ) hbm_lt).2
  refine ⟨h1, h2, hHp_zero, fun α _ ↦ ?_⟩
  rw [hHp_zero, HMinus_ex2 one_ne_zero]; linarith [sq_nonneg (α + 1 * 1 / (2 * 1))]

end ErratumCounterexamples

end Papers.arxiv_2509_09835
