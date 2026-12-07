module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Dalal Daw, Marko Nedeljkov, Sanja Ružičić,
   "Maximal dissipation and shallow water flow -- the dam-break problem", arXiv:2502.08329,
   https://arxiv.org/abs/2502.08329. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_08329.Defs
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic

import Mathlib.Analysis.Calculus.BumpFunction.Basic
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.Analysis.Calculus.ContDiff.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Stationary Shadow Waves and Optimal Right-Hand States Across a Bed Jump

Formalization of Sections 2 and 3 of Dalal Daw, Marko Nedeljkov, and Sanja Ružičić,
*Maximal dissipation and shallow water flow -- the dam-break problem* (`arXiv:2502.08329`),
establishing the distributional $\varepsilon \to 0^+$ Rankine--Hugoniot and energy-flux limits
for regularized simple shadow waves across a step bed jump, the cubic depth equation and
non-negative intermediate weight threshold $\overline{\chi}$, and Lemma 3.1 characterizing the
unique entropy-admissible stationary shadow wave minimizing energy production.

## Main declarations

* Distributional shadow-wave pairings & $\varepsilon \to 0^+$ limits:
  `shadowWaveCone_deriv_pairing`, `bedSlopeReg_source_pairing`, `exists_spatial_support_bound`,
  `tendsto_shadowWaveCone_deriv_pairing`, `tendsto_bedSlopeReg_source_pairing`,
  `tendsto_massFlux_pairing`, `mass_balance_of_tendsto_zero`,
  `tendsto_momentumFlux_source_pairing`, `isStationaryShadowWaveRH_of_tendsto_zero`,
  `tendsto_energyFlux_pairing`, `swEnergyFlux_sub_eq`,
  `hydrostaticEnergyFlux_le_iff_isJumpEntropyAdmissible`, `swEnergyFlux_le_of_tendsto_nonpos`,
  `swEnergyFlux_increase_counterexample`.
* Cubic depth balance & intermediate weight threshold:
  `shadowWave_cubic_eq`, `isStationaryShadowWaveRH_of_shadowWaveChi`,
  `one_add_two_mul_ge_three_rpow`, `shadowWaveChiMax_nonneg`,
  `shadowWaveChi_hbar_eq_shadowWaveChiMax`, `shadowWaveChi_nonneg_iff`,
  `exists_admissible_shadowWave_iff`.
* Lemma 3.1 (optimal right-hand state):
  `optimalRightDepth_pos`, `optimalRightDepth_le_sub`, `optimalRightDepth_lt_left`,
  `froudeSq_lt_one_of_exist`, `optimalRightState_posOneRarefaction_speed`,
  `existsUnique_optimal_right_state`, `tendsto_shadowWave_shockEnergyProduction`,
  `shockEnergyProduction_optimal_right_le`.

## Source correspondence

Compiled source: `shallow_variable_2.tex` (`arXiv:2502.08329`).
* Section 2:
  `shadowWaveCone_deriv_pairing`, `bedSlopeReg_source_pairing`, `tendsto_massFlux_pairing`,
  `mass_balance_of_tendsto_zero`, `tendsto_momentumFlux_source_pairing`,
  `isStationaryShadowWaveRH_of_tendsto_zero`, `shadowWave_cubic_eq`,
  `one_add_two_mul_ge_three_rpow`, `shadowWaveChiMax_nonneg`, `shadowWaveChi_nonneg_iff`,
  `exists_admissible_shadowWave_iff`.
* Section 3:
  `tendsto_energyFlux_pairing`, `swEnergyFlux_sub_eq`,
  `hydrostaticEnergyFlux_le_iff_isJumpEntropyAdmissible`, `swEnergyFlux_le_of_tendsto_nonpos`,
  `swEnergyFlux_increase_counterexample`, `optimalRightDepth_pos`, `optimalRightDepth_le_sub`,
  `optimalRightDepth_lt_left`, `froudeSq_lt_one_of_exist`,
  `optimalRightState_posOneRarefaction_speed`, `existsUnique_optimal_right_state`,
  `tendsto_shadowWave_shockEnergyProduction`, `shockEnergyProduction_optimal_right_le`.
-/

public section
noncomputable section

namespace Papers.arxiv_2502_08329

open MeasureTheory Set Filter Topology
open scoped ContDiff

/-! ### 1. Distributional shadow-wave pairings and $\varepsilon \to 0^+$ limits -/

section DistributionalLimits

private lemma contDiff_slice_x {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (t : ℝ) :
    ContDiff ℝ ∞ (fun x ↦ φ (x, t)) :=
  hφ.comp (contDiff_id.prodMk contDiff_const)

private lemma intervalIntegrable_deriv_slice_x {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    (t a b : ℝ) :
    IntervalIntegrable (fun x ↦ deriv (fun y ↦ φ (y, t)) x) volume a b :=
  ((contDiff_slice_x hφ t).continuous_deriv (by simp)).intervalIntegrable a b

private lemma integral_deriv_slice_x {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ) (t a b : ℝ) :
    ∫ x in a..b, deriv (fun y ↦ φ (y, t)) x = φ (b, t) - φ (a, t) := by
  have hdiff : Differentiable ℝ (fun x ↦ φ (x, t)) :=
    (contDiff_slice_x hφ t).differentiable (by simp)
  exact intervalIntegral.integral_eq_sub_of_hasDerivAt
    (fun x _ ↦ (hdiff x).hasDerivAt) (intervalIntegrable_deriv_slice_x hφ t a b)

private lemma measurable_shadowWaveCone (f₀ fm f₁ ε t : ℝ) :
    Measurable (shadowWaveCone f₀ fm f₁ ε t) := by
  have heq : shadowWaveCone f₀ fm f₁ ε t = fun x ↦
      if x ≤ -(ε * t / 2) then f₀ else if x ≤ ε * t / 2 then fm else f₁ :=
    funext fun x ↦ shadowWaveCone_def f₀ fm f₁ ε t x
  rw [heq]
  exact Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Iic measurable_const measurable_const)

private lemma measurable_bedSlopeReg (b₀ b₁ ε t : ℝ) :
    Measurable (bedSlopeReg b₀ b₁ ε t) := by
  have heq : bedSlopeReg b₀ b₁ ε t = fun x ↦
      if x ≤ -(ε * t / 2) then 0 else if x ≤ ε * t / 2 then (b₁ - b₀) / (ε * t) else 0 :=
    funext fun x ↦ bedSlopeReg_def b₀ b₁ ε t x
  rw [heq]
  exact Measurable.ite measurableSet_Iic measurable_const
    (Measurable.ite measurableSet_Iic measurable_const measurable_const)

private lemma intervalIntegrable_shadowWaveCone_mul {f₀ fm f₁ ε t a b : ℝ} {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) :
    IntervalIntegrable (fun x ↦ shadowWaveCone f₀ fm f₁ ε t x * ψ x) volume a b := by
  set C := max |f₀| (max |fm| |f₁|)
  have hdom : IntervalIntegrable (fun x ↦ C * ‖ψ x‖) volume a b :=
    (hψ.norm.const_mul C).intervalIntegrable a b
  refine hdom.mono_fun'
    ((measurable_shadowWaveCone f₀ fm f₁ ε t).mul hψ.measurable).aestronglyMeasurable
    (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  simp only [shadowWaveCone_def]
  split_ifs
  · exact le_max_left _ _
  · exact le_trans (le_max_left _ _) (le_max_right _ _)
  · exact le_trans (le_max_right _ _) (le_max_right _ _)

private lemma intervalIntegrable_cone_bedSlope_mul {h₀ xε h₁ b₀ b₁ ε t a b : ℝ} {ψ : ℝ → ℝ}
    (hψ : Continuous ψ) :
    IntervalIntegrable
      (fun x ↦ shadowWaveCone h₀ xε h₁ ε t x * bedSlopeReg b₀ b₁ ε t x * ψ x) volume a b := by
  set C := max |h₀| (max |xε| |h₁|) * max (0 : ℝ) |(b₁ - b₀) / (ε * t)|
  have hdom : IntervalIntegrable (fun x ↦ C * ‖ψ x‖) volume a b :=
    (hψ.norm.const_mul C).intervalIntegrable a b
  have hmeas : Measurable (fun x ↦ shadowWaveCone h₀ xε h₁ ε t x * bedSlopeReg b₀ b₁ ε t x * ψ x) :=
    ((measurable_shadowWaveCone h₀ xε h₁ ε t).mul (measurable_bedSlopeReg b₀ b₁ ε t)).mul
      hψ.measurable
  refine hdom.mono_fun' hmeas.aestronglyMeasurable (ae_of_all _ fun x ↦ ?_)
  dsimp only
  rw [Real.norm_eq_abs, abs_mul, abs_mul, Real.norm_eq_abs]
  refine mul_le_mul_of_nonneg_right ?_ (abs_nonneg _)
  have hc1 : |shadowWaveCone h₀ xε h₁ ε t x| ≤ max |h₀| (max |xε| |h₁|) := by
    simp only [shadowWaveCone_def]
    split_ifs
    · exact le_max_left _ _
    · exact le_trans (le_max_left _ _) (le_max_right _ _)
    · exact le_trans (le_max_right _ _) (le_max_right _ _)
  have hc2 : |bedSlopeReg b₀ b₁ ε t x| ≤ max (0 : ℝ) |(b₁ - b₀) / (ε * t)| := by
    simp only [bedSlopeReg_def]
    split_ifs
    · simp
    · exact le_max_right _ _
    · simp
  exact mul_le_mul hc1 hc2 (abs_nonneg _) (le_trans (abs_nonneg _) (le_max_left _ _))

/-- Exact spatial integration-by-parts pairing of a piecewise-constant simple shadow-wave cone
`shadowWaveCone f₀ fm f₁ ε t` against the spatial derivative $\partial_x \varphi(x, t)$ on
$[-R, R]$ for $R > \varepsilon t / 2$. -/
theorem shadowWaveCone_deriv_pairing {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {t ε R : ℝ} (ht : 0 < t) (hε : 0 < ε) (hR_gt : ε * t / 2 < R)
    (hR : ∀ x, R ≤ |x| → φ (x, t) = 0) (f₀ fm f₁ : ℝ) :
    -∫ x in (-R)..R, shadowWaveCone f₀ fm f₁ ε t x * deriv (fun y ↦ φ (y, t)) x =
      (f₁ - fm) * φ (ε * t / 2, t) + (fm - f₀) * φ (-(ε * t / 2), t) := by
  set a := ε * t / 2
  have ha : 0 < a := by positivity
  have hφ_cont : Continuous (fun x ↦ deriv (fun y ↦ φ (y, t)) x) :=
    (contDiff_slice_x hφ t).continuous_deriv (by simp)
  have hint := fun u v ↦ intervalIntegrable_shadowWaveCone_mul
    (f₀ := f₀) (fm := fm) (f₁ := f₁) (ε := ε) (t := t) (a := u) (b := v) hφ_cont
  have hsplit : ∫ x in (-R)..R, shadowWaveCone f₀ fm f₁ ε t x * deriv (fun y ↦ φ (y, t)) x =
      (∫ x in (-R)..(-a), shadowWaveCone f₀ fm f₁ ε t x * deriv (fun y ↦ φ (y, t)) x) +
      (∫ x in (-a)..a, shadowWaveCone f₀ fm f₁ ε t x * deriv (fun y ↦ φ (y, t)) x) +
      (∫ x in a..R, shadowWaveCone f₀ fm f₁ ε t x * deriv (fun y ↦ φ (y, t)) x) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint (-R) (-a)) (hint (-a) a),
      intervalIntegral.integral_add_adjacent_intervals (hint (-R) a) (hint a R)]
  have hL : ∫ x in (-R)..(-a), shadowWaveCone f₀ fm f₁ ε t x * deriv (fun y ↦ φ (y, t)) x =
      f₀ * (φ (-a, t) - φ (-R, t)) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have heq : EqOn (fun x ↦ shadowWaveCone f₀ fm f₁ ε t x * deriv (fun y ↦ φ (y, t)) x)
        (fun x ↦ f₀ * deriv (fun y ↦ φ (y, t)) x) (Ioc (-R) (-a)) := fun x hx ↦ by
      dsimp only
      rw [shadowWaveCone_of_le_left _ _ _ _ _ _ hx.2]
    rw [setIntegral_congr_fun measurableSet_Ioc heq,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_const_mul, integral_deriv_slice_x hφ t (-R) (-a)]
  have hM : ∫ x in (-a)..a, shadowWaveCone f₀ fm f₁ ε t x * deriv (fun y ↦ φ (y, t)) x =
      fm * (φ (a, t) - φ (-a, t)) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have heq : EqOn (fun x ↦ shadowWaveCone f₀ fm f₁ ε t x * deriv (fun y ↦ φ (y, t)) x)
        (fun x ↦ fm * deriv (fun y ↦ φ (y, t)) x) (Ioc (-a) a) := fun x hx ↦ by
      dsimp only
      rw [shadowWaveCone_of_mid _ _ _ _ _ _ hx.1 hx.2]
    rw [setIntegral_congr_fun measurableSet_Ioc heq,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_const_mul, integral_deriv_slice_x hφ t (-a) a]
  have hR_int : ∫ x in a..R, shadowWaveCone f₀ fm f₁ ε t x * deriv (fun y ↦ φ (y, t)) x =
      f₁ * (φ (R, t) - φ (a, t)) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have heq : EqOn (fun x ↦ shadowWaveCone f₀ fm f₁ ε t x * deriv (fun y ↦ φ (y, t)) x)
        (fun x ↦ f₁ * deriv (fun y ↦ φ (y, t)) x) (Ioc a R) := fun x hx ↦ by
      dsimp only
      rw [shadowWaveCone_of_gt_right _ _ _ _ _ _ (le_of_lt ha) hx.1]
    rw [setIntegral_congr_fun measurableSet_Ioc heq,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_const_mul, integral_deriv_slice_x hφ t a R]
  have hφ_negR : φ (-R, t) = 0 := hR (-R) (by rw [abs_neg, abs_of_pos (by linarith)])
  have hφ_posR : φ (R, t) = 0 := hR R (by rw [abs_of_pos (by linarith)])
  rw [hsplit, hL, hM, hR_int, hφ_negR, hφ_posR]
  ring

/-- Exact spatial pairing of the regularized bed-slope source term
$-g h_\varepsilon \partial_x b_\varepsilon$ against $\varphi(x, t)$ on $[-R, R]$ for
$R > \varepsilon t / 2$. -/
theorem bedSlopeReg_source_pairing {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {t ε R : ℝ} (ht : 0 < t) (hε : 0 < ε) (hR_gt : ε * t / 2 < R)
    (g b₀ b₁ h₀ xε h₁ : ℝ) :
    -g * ∫ x in (-R)..R,
        shadowWaveCone h₀ xε h₁ ε t x * bedSlopeReg b₀ b₁ ε t x * φ (x, t) =
      -g * (b₁ - b₀) * xε *
        ((1 / (ε * t)) * ∫ x in (-(ε * t / 2))..(ε * t / 2), φ (x, t)) := by
  set a := ε * t / 2
  have ha : 0 < a := by positivity
  have hφ_cont : Continuous (fun x ↦ φ (x, t)) := (contDiff_slice_x hφ t).continuous
  have hint := fun u v ↦ intervalIntegrable_cone_bedSlope_mul
    (h₀ := h₀) (xε := xε) (h₁ := h₁) (b₀ := b₀) (b₁ := b₁) (ε := ε) (t := t) (a := u) (b := v)
    hφ_cont
  have hsplit : ∫ x in (-R)..R,
      shadowWaveCone h₀ xε h₁ ε t x * bedSlopeReg b₀ b₁ ε t x * φ (x, t) =
      (∫ x in (-R)..(-a), shadowWaveCone h₀ xε h₁ ε t x * bedSlopeReg b₀ b₁ ε t x * φ (x, t)) +
      (∫ x in (-a)..a, shadowWaveCone h₀ xε h₁ ε t x * bedSlopeReg b₀ b₁ ε t x * φ (x, t)) +
      (∫ x in a..R, shadowWaveCone h₀ xε h₁ ε t x * bedSlopeReg b₀ b₁ ε t x * φ (x, t)) := by
    rw [intervalIntegral.integral_add_adjacent_intervals (hint (-R) (-a)) (hint (-a) a),
      intervalIntegral.integral_add_adjacent_intervals (hint (-R) a) (hint a R)]
  have hL : ∫ x in (-R)..(-a),
      shadowWaveCone h₀ xε h₁ ε t x * bedSlopeReg b₀ b₁ ε t x * φ (x, t) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have heq : EqOn (fun x ↦ shadowWaveCone h₀ xε h₁ ε t x * bedSlopeReg b₀ b₁ ε t x * φ (x, t))
        (fun _ ↦ (0 : ℝ)) (Ioc (-R) (-a)) := fun x hx ↦ by
      dsimp only
      rw [bedSlopeReg_of_le_left _ _ _ _ _ hx.2]; ring
    rw [setIntegral_congr_fun measurableSet_Ioc heq]
    simp
  have hM : ∫ x in (-a)..a,
      shadowWaveCone h₀ xε h₁ ε t x * bedSlopeReg b₀ b₁ ε t x * φ (x, t) =
      xε * ((b₁ - b₀) / (ε * t)) * ∫ x in (-a)..a, φ (x, t) := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have heq : EqOn (fun x ↦ shadowWaveCone h₀ xε h₁ ε t x * bedSlopeReg b₀ b₁ ε t x * φ (x, t))
        (fun x ↦ xε * ((b₁ - b₀) / (ε * t)) * φ (x, t)) (Ioc (-a) a) := fun x hx ↦ by
      dsimp only
      rw [shadowWaveCone_of_mid _ _ _ _ _ _ hx.1 hx.2, bedSlopeReg_of_mid _ _ _ _ _ hx.1 hx.2]
    rw [setIntegral_congr_fun measurableSet_Ioc heq,
      ← intervalIntegral.integral_of_le (by linarith),
      intervalIntegral.integral_const_mul]
  have hR_int : ∫ x in a..R,
      shadowWaveCone h₀ xε h₁ ε t x * bedSlopeReg b₀ b₁ ε t x * φ (x, t) = 0 := by
    rw [intervalIntegral.integral_of_le (by linarith)]
    have heq : EqOn (fun x ↦ shadowWaveCone h₀ xε h₁ ε t x * bedSlopeReg b₀ b₁ ε t x * φ (x, t))
        (fun _ ↦ (0 : ℝ)) (Ioc a R) := fun x hx ↦ by
      dsimp only
      rw [bedSlopeReg_of_gt_right _ _ _ _ _ (le_of_lt ha) hx.1]; ring
    rw [setIntegral_congr_fun measurableSet_Ioc heq]
    simp
  rw [hsplit, hL, hM, hR_int]
  ring

/-- Any compactly supported function on $\mathbb{R} \times \mathbb{R}$ vanishes for $|x| \ge R_0$
on each fixed time slice $t$. -/
theorem exists_spatial_support_bound {φ : ℝ × ℝ → ℝ} (hsupp : HasCompactSupport φ) (t : ℝ) :
    ∃ R₀ > 0, ∀ x, R₀ ≤ |x| → φ (x, t) = 0 := by
  obtain ⟨C, hC⟩ := hsupp.isBounded.subset_closedBall (0 : ℝ × ℝ)
  refine ⟨max C 1 + 1, by linarith [le_max_right C 1], fun x hx ↦ ?_⟩
  by_contra hne
  have hmem : (x, t) ∈ Metric.closedBall (0 : ℝ × ℝ) C :=
    hC (subset_tsupport φ (Function.mem_support.mpr hne))
  rw [Metric.mem_closedBall, dist_zero_right] at hmem
  have hle : |x| ≤ ‖(x, t)‖ := by
    rw [← Real.norm_eq_abs]
    exact norm_fst_le (x, t)
  have hC_le : C ≤ max C 1 := le_max_left C 1
  linarith

private lemma tendsto_cone_avg {ψ : ℝ → ℝ} (hψ : Continuous ψ) {t : ℝ} (ht : 0 < t) :
    Tendsto (fun ε ↦ (1 / (ε * t)) * ∫ x in (-(ε * t / 2))..(ε * t / 2), ψ x)
      (𝓝[>] 0) (𝓝 (ψ 0)) := by
  rw [Metric.tendsto_nhdsWithin_nhds]
  intro δ hδ
  obtain ⟨η, hη, hη_ball⟩ := Metric.continuousAt_iff.mp (hψ.continuousAt (x := 0)) (δ / 2)
    (half_pos hδ)
  refine ⟨2 * η / t, by positivity, fun ε hε_pos hdist ↦ ?_⟩
  have hε0 : 0 < ε := hε_pos
  have hε_lt : ε < 2 * η / t := by
    simpa [Real.dist_eq, abs_of_pos hε0] using hdist
  set a := ε * t / 2
  have ha_pos : 0 < a := by positivity
  have ha_lt : a < η := by
    have : ε * t < 2 * η := (lt_div_iff₀ ht).mp hε_lt
    dsimp [a]; linarith
  have hbound : ∀ x ∈ Icc (-a) a, ψ 0 - δ / 2 ≤ ψ x ∧ ψ x ≤ ψ 0 + δ / 2 := by
    intro x hx
    have hx_dist : dist x 0 < η := by
      rw [Real.dist_eq, sub_zero]
      exact lt_of_le_of_lt (abs_le.mpr hx) ha_lt
    have hdiff := hη_ball hx_dist
    rw [Real.dist_eq, abs_lt] at hdiff
    exact ⟨by linarith, by linarith⟩
  have hlow : (ψ 0 - δ / 2) * (2 * a) ≤ ∫ x in (-a)..a, ψ x := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (a := -a) (b := a) (by linarith)
      intervalIntegrable_const (hψ.intervalIntegrable (-a) a) (fun x hx ↦ (hbound x hx).1)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have hhigh : (∫ x in (-a)..a, ψ x) ≤ (ψ 0 + δ / 2) * (2 * a) := by
    have hmono := intervalIntegral.integral_mono_on (μ := volume) (a := -a) (b := a) (by linarith)
      (hψ.intervalIntegrable (-a) a) intervalIntegrable_const (fun x hx ↦ (hbound x hx).2)
    rw [intervalIntegral.integral_const, smul_eq_mul] at hmono
    linarith
  have h2a : 2 * a = ε * t := by dsimp [a]; ring
  have hεt_pos : 0 < ε * t := by positivity
  rw [h2a] at hlow hhigh
  have hdiv_low : ψ 0 - δ / 2 ≤ (1 / (ε * t)) * ∫ x in (-a)..a, ψ x := by
    rw [one_div, inv_mul_eq_div, le_div_iff₀ hεt_pos]
    exact hlow
  have hdiv_high : (1 / (ε * t)) * ∫ x in (-a)..a, ψ x ≤ ψ 0 + δ / 2 := by
    rw [one_div, inv_mul_eq_div, div_le_iff₀ hεt_pos]
    exact hhigh
  rw [Real.dist_eq, abs_lt]
  exact ⟨by linarith, by linarith⟩

/-- As $\varepsilon \to 0^+$, the spatial flux-derivative pairing of `shadowWaveCone f₀ fm f₁ ε t`
converges to $(f_1 - f_0)\varphi(0, t)$ independently of the intermediate cone value $f_m$. -/
theorem tendsto_shadowWaveCone_deriv_pairing {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {t R : ℝ} (ht : 0 < t) (hR_pos : 0 < R) (hR : ∀ x, R ≤ |x| → φ (x, t) = 0)
    (f₀ fm f₁ : ℝ) :
    Tendsto
      (fun ε ↦ -∫ x in (-R)..R, shadowWaveCone f₀ fm f₁ ε t x * deriv (fun y ↦ φ (y, t)) x)
      (𝓝[>] 0) (𝓝 ((f₁ - f₀) * φ (0, t))) := by
  have hcont : Continuous (fun x ↦ φ (x, t)) := (contDiff_slice_x hφ t).continuous
  have hpos_lim : Tendsto (fun ε ↦ φ (ε * t / 2, t)) (𝓝[>] 0) (𝓝 (φ (0, t))) := by
    have h0 : Tendsto (fun ε : ℝ ↦ ε * t / 2) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun ε : ℝ ↦ ε * t / 2) (𝓝 0) (𝓝 (0 * t / 2)) :=
        (continuous_id.mul continuous_const |>.div_const 2).continuousAt
      simpa using this.mono_left nhdsWithin_le_nhds
    exact hcont.continuousAt.tendsto.comp h0
  have hneg_lim : Tendsto (fun ε ↦ φ (-(ε * t / 2), t)) (𝓝[>] 0) (𝓝 (φ (0, t))) := by
    have h0 : Tendsto (fun ε : ℝ ↦ -(ε * t / 2)) (𝓝[>] 0) (𝓝 0) := by
      have : Tendsto (fun ε : ℝ ↦ -(ε * t / 2)) (𝓝 0) (𝓝 (-(0 * t / 2))) :=
        ((continuous_id.mul continuous_const |>.div_const 2).neg).continuousAt
      simpa using this.mono_left nhdsWithin_le_nhds
    exact hcont.continuousAt.tendsto.comp h0
  have hlim : Tendsto (fun ε ↦ (f₁ - fm) * φ (ε * t / 2, t) + (fm - f₀) * φ (-(ε * t / 2), t))
      (𝓝[>] 0) (𝓝 ((f₁ - f₀) * φ (0, t))) := by
    convert (hpos_lim.const_mul (f₁ - fm)).add (hneg_lim.const_mul (fm - f₀)) using 2
    ring
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * R / t)] with ε hε
  have hεt : ε * t / 2 < R := by
    have : ε * t < 2 * R := (lt_div_iff₀ ht).mp hε.2
    linarith
  exact (shadowWaveCone_deriv_pairing hφ ht hε.1 hεt hR f₀ fm f₁).symm

/-- As $\varepsilon \to 0^+$, the regularized bed-slope source pairing with constant intermediate
depth $\chi$ converges to $-g(b_1 - b_0)\chi\varphi(0, t)$. -/
theorem tendsto_bedSlopeReg_source_pairing {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {t R : ℝ} (ht : 0 < t) (hR_pos : 0 < R) (g b₀ b₁ h₀ χ h₁ : ℝ) :
    Tendsto
      (fun ε ↦ -g * ∫ x in (-R)..R,
        shadowWaveCone h₀ χ h₁ ε t x * bedSlopeReg b₀ b₁ ε t x * φ (x, t))
      (𝓝[>] 0) (𝓝 (-g * (b₁ - b₀) * χ * φ (0, t))) := by
  have hcont : Continuous (fun x ↦ φ (x, t)) := (contDiff_slice_x hφ t).continuous
  have hlim : Tendsto
      (fun ε ↦ -g * (b₁ - b₀) * χ *
        ((1 / (ε * t)) * ∫ x in (-(ε * t / 2))..(ε * t / 2), φ (x, t)))
      (𝓝[>] 0) (𝓝 (-g * (b₁ - b₀) * χ * φ (0, t))) :=
    (tendsto_cone_avg hcont ht).const_mul (-g * (b₁ - b₀) * χ)
  refine hlim.congr' ?_
  filter_upwards [Ioo_mem_nhdsGT (by positivity : (0 : ℝ) < 2 * R / t)] with ε hε
  have hεt : ε * t / 2 < R := by
    have : ε * t < 2 * R := (lt_div_iff₀ ht).mp hε.2
    linarith
  exact (bedSlopeReg_source_pairing hφ ht hε.1 hεt g b₀ b₁ h₀ χ h₁).symm

/-- Distributional $\varepsilon \to 0^+$ limit of the spatial mass-flux residual for a stationary
shadow wave ($v_\varepsilon = 0$). -/
theorem tendsto_massFlux_pairing {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {t R : ℝ} (ht : 0 < t) (hR_pos : 0 < R) (hR : ∀ x, R ≤ |x| → φ (x, t) = 0)
    (h₀ u₀ h₁ u₁ : ℝ) :
    Tendsto
      (fun ε ↦ -∫ x in (-R)..R,
        shadowWaveCone (h₀ * u₀) 0 (h₁ * u₁) ε t x * deriv (fun y ↦ φ (y, t)) x)
      (𝓝[>] 0) (𝓝 ((h₁ * u₁ - h₀ * u₀) * φ (0, t))) :=
  tendsto_shadowWaveCone_deriv_pairing hφ ht hR_pos hR (h₀ * u₀) 0 (h₁ * u₁)

private noncomputable def bump1D (c : ℝ) : ContDiffBump c :=
  ⟨1, 2, zero_lt_one, one_lt_two⟩

private noncomputable def bump2D : ℝ × ℝ → ℝ :=
  fun p ↦ (bump1D 0) p.1 * (bump1D 1) p.2

private lemma contDiff_bump2D : ContDiff ℝ ∞ bump2D := by
  have h1 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (bump1D 0) p.1) :=
    ((bump1D 0).contDiff (n := (⊤ : ℕ∞))).comp contDiff_fst
  have h2 : ContDiff ℝ ∞ (fun p : ℝ × ℝ ↦ (bump1D 1) p.2) :=
    ((bump1D 1).contDiff (n := (⊤ : ℕ∞))).comp contDiff_snd
  exact h1.mul h2

private lemma hasCompactSupport_bump2D : HasCompactSupport bump2D := by
  have hsub : tsupport bump2D ⊆ tsupport (bump1D 0) ×ˢ tsupport (bump1D 1) := by
    intro p hp
    refine ⟨?_, ?_⟩
    · by_contra h1
      have hnbhd : ∀ᶠ x in 𝓝 p.1, bump1D 0 x = 0 := notMem_tsupport_iff_eventuallyEq.mp h1
      have hnbhd2 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, bump2D q = 0 := by
        filter_upwards [continuous_fst.continuousAt.tendsto hnbhd] with q hq
        have hq' : bump1D 0 q.1 = 0 := hq
        simp [bump2D, hq']
      exact (notMem_tsupport_iff_eventuallyEq.mpr hnbhd2) hp
    · by_contra h2
      have hnbhd : ∀ᶠ y in 𝓝 p.2, bump1D 1 y = 0 := notMem_tsupport_iff_eventuallyEq.mp h2
      have hnbhd2 : ∀ᶠ q : ℝ × ℝ in 𝓝 p, bump2D q = 0 := by
        filter_upwards [continuous_snd.continuousAt.tendsto hnbhd] with q hq
        have hq' : bump1D 1 q.2 = 0 := hq
        simp [bump2D, hq']
      exact (notMem_tsupport_iff_eventuallyEq.mpr hnbhd2) hp
  exact ((bump1D 0).hasCompactSupport.prod (bump1D 1).hasCompactSupport).of_isClosed_subset
    (isClosed_tsupport bump2D) hsub

private lemma bump2D_apply_zero_one : bump2D ((0 : ℝ), (1 : ℝ)) = 1 := by
  have h1 : bump1D 0 0 = 1 :=
    (bump1D 0).one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  have h2 : bump1D 1 1 = 1 :=
    (bump1D 1).one_of_mem_closedBall (Metric.mem_closedBall_self zero_le_one)
  simp [bump2D, h1, h2]

private lemma bump2D_vanish_outer (x : ℝ) (hx : 2 ≤ |x|) : bump2D (x, 1) = 0 := by
  have h0 : bump1D 0 x = 0 := (bump1D 0).zero_of_le_dist (by simpa [Real.dist_eq, bump1D] using hx)
  simp [bump2D, h0]

/-- Vanishing of the $\varepsilon \to 0^+$ mass-flux residual against all smooth compactly
supported test functions implies the discharge jump relation $h_1 u_1 = h_0 u_0$. -/
theorem mass_balance_of_tendsto_zero {h₀ u₀ h₁ u₁ : ℝ}
    (hzero : ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ t > 0, ∀ R > 0, (∀ x, R ≤ |x| → φ (x, t) = 0) →
        Tendsto
          (fun ε ↦ -∫ x in (-R)..R,
            shadowWaveCone (h₀ * u₀) 0 (h₁ * u₁) ε t x * deriv (fun y ↦ φ (y, t)) x)
          (𝓝[>] 0) (𝓝 0)) :
    h₁ * u₁ = h₀ * u₀ := by
  have h1 := hzero bump2D contDiff_bump2D hasCompactSupport_bump2D 1 zero_lt_one 2
    zero_lt_two bump2D_vanish_outer
  have h2 := tendsto_massFlux_pairing contDiff_bump2D zero_lt_one zero_lt_two
    bump2D_vanish_outer h₀ u₀ h₁ u₁
  have heq := tendsto_nhds_unique h2 h1
  rw [bump2D_apply_zero_one, mul_one] at heq
  exact sub_eq_zero.mp heq

/-- Distributional $\varepsilon \to 0^+$ limit of the spatial momentum-flux plus bed-slope source
residual $\partial_x(h u^2 + \frac{g}{2}h^2) + g h \partial_x b$ for a stationary shadow wave
($x_\varepsilon = \chi$, $v_\varepsilon = 0$). -/
theorem tendsto_momentumFlux_source_pairing {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {t R : ℝ} (ht : 0 < t) (hR_pos : 0 < R) (hR : ∀ x, R ≤ |x| → φ (x, t) = 0)
    (g b₀ b₁ h₀ u₀ h₁ u₁ χ : ℝ) :
    Tendsto
      (fun ε ↦
        (-∫ x in (-R)..R,
          shadowWaveCone (h₀ * u₀ ^ 2 + g / 2 * h₀ ^ 2) (g / 2 * χ ^ 2)
            (h₁ * u₁ ^ 2 + g / 2 * h₁ ^ 2) ε t x * deriv (fun y ↦ φ (y, t)) x) -
        (-g * ∫ x in (-R)..R,
          shadowWaveCone h₀ χ h₁ ε t x * bedSlopeReg b₀ b₁ ε t x * φ (x, t)))
      (𝓝[>] 0)
      (𝓝 ((h₁ * u₁ ^ 2 + g / 2 * h₁ ^ 2 - h₀ * u₀ ^ 2 - g / 2 * h₀ ^ 2 +
        g * (b₁ - b₀) * χ) * φ (0, t))) := by
  have hflux := tendsto_shadowWaveCone_deriv_pairing hφ ht hR_pos hR
    (h₀ * u₀ ^ 2 + g / 2 * h₀ ^ 2) (g / 2 * χ ^ 2) (h₁ * u₁ ^ 2 + g / 2 * h₁ ^ 2)
  have hsrc := tendsto_bedSlopeReg_source_pairing hφ ht hR_pos g b₀ b₁ h₀ χ h₁
  convert hflux.sub hsrc using 2
  ring

/-- Vanishing of the $\varepsilon \to 0^+$ mass and momentum-source residuals for $\chi \ge 0$
yields `IsStationaryShadowWaveRH g b₀ b₁ ![h₀, u₀] ![h₁, u₁] χ`. -/
theorem isStationaryShadowWaveRH_of_tendsto_zero {g b₀ b₁ h₀ u₀ h₁ u₁ χ : ℝ} (hχ : 0 ≤ χ)
    (hmass : ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ t > 0, ∀ R > 0, (∀ x, R ≤ |x| → φ (x, t) = 0) →
        Tendsto
          (fun ε ↦ -∫ x in (-R)..R,
            shadowWaveCone (h₀ * u₀) 0 (h₁ * u₁) ε t x * deriv (fun y ↦ φ (y, t)) x)
          (𝓝[>] 0) (𝓝 0))
    (hmom : ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      ∀ t > 0, ∀ R > 0, (∀ x, R ≤ |x| → φ (x, t) = 0) →
        Tendsto
          (fun ε ↦
            (-∫ x in (-R)..R,
              shadowWaveCone (h₀ * u₀ ^ 2 + g / 2 * h₀ ^ 2) (g / 2 * χ ^ 2)
                (h₁ * u₁ ^ 2 + g / 2 * h₁ ^ 2) ε t x * deriv (fun y ↦ φ (y, t)) x) -
            (-g * ∫ x in (-R)..R,
              shadowWaveCone h₀ χ h₁ ε t x * bedSlopeReg b₀ b₁ ε t x * φ (x, t)))
          (𝓝[>] 0) (𝓝 0)) :
    IsStationaryShadowWaveRH g b₀ b₁ ![h₀, u₀] ![h₁, u₁] χ := by
  refine ⟨hχ, mass_balance_of_tendsto_zero hmass, ?_⟩
  have h1 := hmom bump2D contDiff_bump2D hasCompactSupport_bump2D 1 zero_lt_one 2
    zero_lt_two bump2D_vanish_outer
  have h2 := tendsto_momentumFlux_source_pairing contDiff_bump2D zero_lt_one zero_lt_two
    bump2D_vanish_outer g b₀ b₁ h₀ u₀ h₁ u₁ χ
  have heq := tendsto_nhds_unique h2 h1
  rw [bump2D_apply_zero_one, mul_one] at heq
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
  linarith

/-- Distributional $\varepsilon \to 0^+$ limit of the spatial energy-flux residual for a
stationary shadow wave ($v_\varepsilon = 0$). -/
theorem tendsto_energyFlux_pairing {φ : ℝ × ℝ → ℝ} (hφ : ContDiff ℝ ∞ φ)
    {t R : ℝ} (ht : 0 < t) (hR_pos : 0 < R) (hR : ∀ x, R ≤ |x| → φ (x, t) = 0)
    (g b₀ b₁ h₀ u₀ h₁ u₁ : ℝ) :
    Tendsto
      (fun ε ↦ -∫ x in (-R)..R,
        shadowWaveCone (swEnergyFlux g b₀ ![h₀, u₀]) 0 (swEnergyFlux g b₁ ![h₁, u₁]) ε t x *
          deriv (fun y ↦ φ (y, t)) x)
      (𝓝[>] 0)
      (𝓝 ((swEnergyFlux g b₁ ![h₁, u₁] - swEnergyFlux g b₀ ![h₀, u₀]) * φ (0, t))) :=
  tendsto_shadowWaveCone_deriv_pairing hφ ht hR_pos hR
    (swEnergyFlux g b₀ ![h₀, u₀]) 0 (swEnergyFlux g b₁ ![h₁, u₁])

/-- Exact decomposition of the jump in physical energy flux $Q(h_1, u_1) - Q(h_0, u_0)$ along
$h_1 u_1 = h_0 u_0$ into hydrostatic head jump plus kinetic head jump. -/
theorem swEnergyFlux_sub_eq {g b₀ b₁ h₀ u₀ h₁ u₁ : ℝ}
    (hh₀ : h₀ ≠ 0) (hh₁ : h₁ ≠ 0) (hmass : h₁ * u₁ = h₀ * u₀) :
    swEnergyFlux g b₁ ![h₁, u₁] - swEnergyFlux g b₀ ![h₀, u₀] =
      g * (h₀ * u₀) * ((h₁ + b₁) - (h₀ + b₀)) +
        (h₀ * u₀) ^ 3 / 2 * (1 / h₁ ^ 2 - 1 / h₀ ^ 2) := by
  have hu₁ : u₁ = h₀ * u₀ / h₁ := eq_div_of_mul_eq hh₁ (by linarith)
  simp only [swEnergyFlux_pair, hu₁]
  field_simp [hh₀, hh₁]
  ring

/-- Equivalence between the hydrostatic energy-flux dissipation inequality
$g u_1 h_1 (h_1 + b_1) \le g u_0 h_0 (h_0 + b_0)$ and `IsJumpEntropyAdmissible`
when $g > 0$, $h_0 > 0$, $u_0 > 0$, and $h_1 u_1 = h_0 u_0$. -/
theorem hydrostaticEnergyFlux_le_iff_isJumpEntropyAdmissible {g b₀ b₁ h₀ u₀ h₁ u₁ : ℝ}
    (hg : 0 < g) (hh₀ : 0 < h₀) (hu₀ : 0 < u₀) (hmass : h₁ * u₁ = h₀ * u₀) :
    g * u₁ * h₁ * (h₁ + b₁) ≤ g * u₀ * h₀ * (h₀ + b₀) ↔
      IsJumpEntropyAdmissible b₀ b₁ ![h₀, u₀] ![h₁, u₁] := by
  have hq_pos : 0 < g * (h₀ * u₀) := by positivity
  have hid : g * u₁ * h₁ * (h₁ + b₁) - g * u₀ * h₀ * (h₀ + b₀) =
      g * (h₀ * u₀) * ((h₁ + b₁) - (h₀ + b₀)) := by
    have : u₁ * h₁ = h₀ * u₀ := by linarith
    calc g * u₁ * h₁ * (h₁ + b₁) - g * u₀ * h₀ * (h₀ + b₀)
        = g * (u₁ * h₁) * (h₁ + b₁) - g * (h₀ * u₀) * (h₀ + b₀) := by ring
      _ = g * (h₀ * u₀) * ((h₁ + b₁) - (h₀ + b₀)) := by rw [this]; ring
  rw [isJumpEntropyAdmissible_iff]
  simp only [Matrix.cons_val_zero]
  constructor
  · intro hle
    have hneg : g * (h₀ * u₀) * ((h₁ + b₁) - (h₀ + b₀)) ≤ 0 := by linarith
    have hdiff : (h₁ + b₁) - (h₀ + b₀) ≤ 0 :=
      nonpos_of_mul_nonpos_right hneg hq_pos
    linarith
  · intro hadm
    have hneg : g * (h₀ * u₀) * ((h₁ + b₁) - (h₀ + b₀)) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (le_of_lt hq_pos) (by linarith)
    linarith

/-- Non-positivity of the $\varepsilon \to 0^+$ energy-flux residual against all non-negative
smooth compactly supported test functions yields
`swEnergyFlux g b₁ ![h₁, u₁] ≤ swEnergyFlux g b₀ ![h₀, u₀]`. -/
theorem swEnergyFlux_le_of_tendsto_nonpos {g b₀ b₁ h₀ u₀ h₁ u₁ : ℝ}
    (hnonpos : ∀ (φ : ℝ × ℝ → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ →
      (∀ p, 0 ≤ φ p) → ∀ t > 0, ∀ R > 0, (∀ x, R ≤ |x| → φ (x, t) = 0) →
        ∀ L : ℝ, Tendsto
          (fun ε ↦ -∫ x in (-R)..R,
            shadowWaveCone (swEnergyFlux g b₀ ![h₀, u₀]) 0
              (swEnergyFlux g b₁ ![h₁, u₁]) ε t x * deriv (fun y ↦ φ (y, t)) x)
          (𝓝[>] 0) (𝓝 L) → L ≤ 0) :
    swEnergyFlux g b₁ ![h₁, u₁] ≤ swEnergyFlux g b₀ ![h₀, u₀] := by
  have hb_nonneg : ∀ p : ℝ × ℝ, 0 ≤ bump2D p := fun p ↦
    mul_nonneg ((bump1D 0).nonneg) ((bump1D 1).nonneg)
  have hL := hnonpos bump2D contDiff_bump2D hasCompactSupport_bump2D hb_nonneg 1 zero_lt_one
    2 zero_lt_two bump2D_vanish_outer
    ((swEnergyFlux g b₁ ![h₁, u₁] - swEnergyFlux g b₀ ![h₀, u₀]) * bump2D ((0 : ℝ), (1 : ℝ)))
    (tendsto_energyFlux_pairing contDiff_bump2D zero_lt_one zero_lt_two
      bump2D_vanish_outer g b₀ b₁ h₀ u₀ h₁ u₁)
  rw [bump2D_apply_zero_one, mul_one] at hL
  linarith

/-- Concrete optimal Lemma 3.1 shadow wave (`g = 1`, `b₀ = 0`, `b₁ = 7/10`, `h₀ = 1`, `u₀ = 1/8`,
`h₁ = 1/4`, `u₁ = 1/2`) showing that even though the hydrostatic energy flux decreases
(`IsJumpEntropyAdmissible` holds), the full energy flux $Q_{b_1}(V_1) > Q_{b_0}(V_0)$ strictly
increases due to the kinetic jump $\frac{1}{2}(h_1 u_1^3 - h_0 u_0^3)$ omitted in Section 3. -/
theorem swEnergyFlux_increase_counterexample :
    let g : ℝ := 1
    let b₀ : ℝ := 0
    let b₁ : ℝ := 7 / 10
    let V₀ : Fin 2 → ℝ := ![1, 1 / 8]
    let V₁ : Fin 2 → ℝ := ![1 / 4, 1 / 2]
    let χ : ℝ := 135 / 224
    0 < g ∧ b₀ < b₁ ∧ 0 < V₀ 0 ∧ 0 < V₀ 1 ∧ 0 < V₁ 0 ∧
      IsStationaryShadowWaveRH g b₀ b₁ V₀ V₁ χ ∧
      IsJumpEntropyAdmissible b₀ b₁ V₀ V₁ ∧
      V₁ = optimalRightState g b₀ b₁ (V₀ 0) (V₀ 1) ∧
      g * V₁ 1 * V₁ 0 * (V₁ 0 + b₁) < g * V₀ 1 * V₀ 0 * (V₀ 0 + b₀) ∧
      swEnergyFlux g b₀ V₀ < swEnergyFlux g b₁ V₁ := by
  dsimp only
  have hrpow : ((1 : ℝ) ^ 2 * (1 / 8) ^ 2 / 1) ^ ((1 : ℝ) / 3) = 1 / 4 := by
    have hpow : (1 : ℝ) ^ 2 * (1 / 8) ^ 2 / 1 = ((1 / 4 : ℝ) ^ 3) := by norm_num
    rw [hpow, ← Real.rpow_natCast (1 / 4 : ℝ) 3, ← Real.rpow_mul (by norm_num)]
    norm_num
  have hopt_depth : optimalRightDepth 1 0 (7 / 10) 1 (1 / 8) = 1 / 4 := by
    rw [optimalRightDepth_def]
    dsimp only
    rw [hrpow]
    split_ifs with h
    · rfl
    · exfalso; norm_num at h
  have hopt_eq : (![1 / 4, 1 / 2] : Fin 2 → ℝ) = optimalRightState 1 0 (7 / 10) 1 (1 / 8) := by
    rw [optimalRightState_def, hopt_depth]
    dsimp only
    rw [jumpRightVelocity_of_ne_zero _ _ (by norm_num)]
    ext i; fin_cases i <;> norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, ?_, ?_, hopt_eq, ?_, ?_⟩
  · rw [isStationaryShadowWaveRH_iff]
    norm_num
  · rw [isJumpEntropyAdmissible_iff]
    norm_num
  · norm_num
  · simp only [swEnergyFlux_pair]
    norm_num

end DistributionalLimits

/-! ### 2. Cubic depth equation (Eq. (5)) and existence threshold (Eq. (6)) -/

section CubicAndExistence

/-- Any stationary shadow-wave Rankine--Hugoniot jump across a nonzero bed step $b_1 \neq b_0$
with $h_1 > 0$ satisfies $u_1 = u_0 h_0 / h_1$, $\chi = \text{shadowWaveChi}$, and the cubic
depth equation. -/
theorem shadowWave_cubic_eq {g b₀ b₁ h₀ u₀ h₁ u₁ χ : ℝ}
    (hg : 0 < g) (hh₁ : 0 < h₁) (hb : b₁ ≠ b₀)
    (hRH : IsStationaryShadowWaveRH g b₀ b₁ ![h₀, u₀] ![h₁, u₁] χ) :
    u₁ = u₀ * h₀ / h₁ ∧
      χ = shadowWaveChi g b₀ b₁ h₀ u₀ h₁ ∧
      h₁ ^ 3 - (h₀ ^ 2 + 2 / g * h₀ * u₀ ^ 2 - 2 * (b₁ - b₀) * χ) * h₁ +
        2 * h₀ ^ 2 * u₀ ^ 2 / g = 0 := by
  rcases hRH with ⟨_, hmass, hmom⟩
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one] at hmass hmom
  have hu₁ : u₁ = u₀ * h₀ / h₁ := eq_div_of_mul_eq hh₁.ne' (by linarith)
  have hsub : b₁ - b₀ ≠ 0 := sub_ne_zero.mpr hb
  rw [hu₁] at hmom
  have hχ : χ = shadowWaveChi g b₀ b₁ h₀ u₀ h₁ := by
    rw [shadowWaveChi_def]
    field_simp [hg.ne', hh₁.ne', hsub] at hmom ⊢
    linarith
  have hcub : h₁ ^ 3 - (h₀ ^ 2 + 2 / g * h₀ * u₀ ^ 2 - 2 * (b₁ - b₀) * χ) * h₁ +
      2 * h₀ ^ 2 * u₀ ^ 2 / g = 0 := by
    field_simp [hg.ne', hh₁.ne'] at hmom ⊢
    linarith
  exact ⟨hu₁, hχ, hcub⟩

/-- Converse construction: for $g > 0$, $h_1 > 0$, $b_1 \neq b_0$, if `shadowWaveChi` is
non-negative, then $(h_1, h_0 u_0 / h_1)$ satisfies `IsStationaryShadowWaveRH`. -/
theorem isStationaryShadowWaveRH_of_shadowWaveChi {g b₀ b₁ h₀ u₀ h₁ : ℝ}
    (hg : 0 < g) (hh₁ : 0 < h₁) (hb : b₁ ≠ b₀)
    (hχ : 0 ≤ shadowWaveChi g b₀ b₁ h₀ u₀ h₁) :
    IsStationaryShadowWaveRH g b₀ b₁ ![h₀, u₀] ![h₁, h₀ * u₀ / h₁]
      (shadowWaveChi g b₀ b₁ h₀ u₀ h₁) := by
  have hsub : b₁ - b₀ ≠ 0 := sub_ne_zero.mpr hb
  refine ⟨hχ, ?_, ?_⟩
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one]
    exact mul_div_cancel₀ _ hh₁.ne'
  · simp only [Matrix.cons_val_zero, Matrix.cons_val_one, shadowWaveChi_def]
    field_simp [hg.ne', hh₁.ne', hsub]
    ring

/-- Young-type cubic inequality $3 y^{2/3} \le 1 + 2 y$ for all $y \ge 0$. -/
theorem one_add_two_mul_ge_three_rpow {y : ℝ} (hy : 0 ≤ y) :
    3 * y ^ ((2 : ℝ) / 3) ≤ 1 + 2 * y := by
  set s := y ^ ((1 : ℝ) / 3)
  have hs : 0 ≤ s := Real.rpow_nonneg hy _
  have hs2 : s ^ 2 = y ^ ((2 : ℝ) / 3) := by
    dsimp [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
    norm_num
  have hs3 : s ^ 3 = y := by
    dsimp [s]
    rw [← Real.rpow_natCast, ← Real.rpow_mul hy]
    norm_num
  have hfac : 0 ≤ (s - 1) ^ 2 * (2 * s + 1) :=
    mul_nonneg (sq_nonneg _) (by linarith)
  linarith [show 1 + 2 * s ^ 3 - 3 * s ^ 2 = (s - 1) ^ 2 * (2 * s + 1) by ring]

/-- Non-negativity of the maximal shadow-wave intermediate weight $\overline{\chi} \ge 0$
across an upward step $b_1 > b_0$ for $g > 0$, $h_0 > 0$, $u_0 \ge 0$. -/
theorem shadowWaveChiMax_nonneg {g b₀ b₁ h₀ u₀ : ℝ}
    (hg : 0 < g) (hb : b₀ < b₁) (hh₀ : 0 < h₀) (hu₀ : 0 ≤ u₀) :
    0 ≤ shadowWaveChiMax g b₀ b₁ h₀ u₀ := by
  rw [shadowWaveChiMax_def]
  refine div_nonneg ?_ (by linarith)
  set y := froudeSq g h₀ u₀
  have hy : 0 ≤ y := div_nonneg (sq_nonneg u₀) (by positivity)
  have hy_rpow : h₀ ^ 2 * (3 * y ^ ((2 : ℝ) / 3)) =
      3 / g ^ ((2 : ℝ) / 3) * u₀ ^ ((4 : ℝ) / 3) * h₀ ^ ((4 : ℝ) / 3) := by
    have hr1 : y ^ ((2 : ℝ) / 3) =
        u₀ ^ ((4 : ℝ) / 3) / (g ^ ((2 : ℝ) / 3) * h₀ ^ ((2 : ℝ) / 3)) := by
      dsimp [y]
      rw [froudeSq_def, Real.div_rpow (sq_nonneg u₀) (by positivity),
        Real.mul_rpow (le_of_lt hg) (le_of_lt hh₀),
        ← Real.rpow_natCast u₀ 2, ← Real.rpow_mul hu₀]
      norm_num
    have hh_pow : h₀ ^ (2 : ℝ) = h₀ ^ ((4 : ℝ) / 3) * h₀ ^ ((2 : ℝ) / 3) := by
      rw [← Real.rpow_add hh₀]
      norm_num
    have hh_nat : h₀ ^ (2 : ℕ) = h₀ ^ ((4 : ℝ) / 3) * h₀ ^ ((2 : ℝ) / 3) := by
      simpa using hh_pow
    rw [hr1, hh_nat]
    have hg23 : g ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hg _).ne'
    have hh23 : h₀ ^ ((2 : ℝ) / 3) ≠ 0 := (Real.rpow_pos_of_pos hh₀ _).ne'
    field_simp [hg23, hh23]
  have hy_lin : h₀ ^ 2 * (1 + 2 * y) = h₀ ^ 2 + 2 / g * h₀ * u₀ ^ 2 := by
    dsimp [y]
    rw [froudeSq_def]
    field_simp [hg.ne', hh₀.ne']
  have h3 := mul_le_mul_of_nonneg_left (one_add_two_mul_ge_three_rpow hy) (sq_nonneg h₀)
  linarith

/-- Evaluation of $\chi(h_1)$ at the critical depth $\overline{h}_1 = (h_0^2 u_0^2 / g)^{1/3}$
coincides with $\overline{\chi}$. -/
theorem shadowWaveChi_hbar_eq_shadowWaveChiMax {g b₀ b₁ h₀ u₀ : ℝ}
    (hg : 0 < g) (hh₀ : 0 < h₀) (hu₀ : 0 < u₀) :
    shadowWaveChi g b₀ b₁ h₀ u₀ ((h₀ ^ 2 * u₀ ^ 2 / g) ^ ((1 : ℝ) / 3)) =
      shadowWaveChiMax g b₀ b₁ h₀ u₀ := by
  set hbar := (h₀ ^ 2 * u₀ ^ 2 / g) ^ ((1 : ℝ) / 3)
  have hbar_pos : 0 < hbar := Real.rpow_pos_of_pos (by positivity) _
  have hbar_sq : hbar ^ 2 =
      h₀ ^ ((4 : ℝ) / 3) * u₀ ^ ((4 : ℝ) / 3) / g ^ ((2 : ℝ) / 3) := by
    dsimp [hbar]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity),
      Real.div_rpow (by positivity) (le_of_lt hg),
      Real.mul_rpow (sq_nonneg h₀) (sq_nonneg u₀),
      ← Real.rpow_natCast h₀ 2, ← Real.rpow_mul (le_of_lt hh₀),
      ← Real.rpow_natCast u₀ 2, ← Real.rpow_mul (le_of_lt hu₀)]
    norm_num
  have hbar_cube : hbar ^ 3 = h₀ ^ 2 * u₀ ^ 2 / g := by
    dsimp [hbar]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hterm : 2 * h₀ ^ 2 * u₀ ^ 2 / (g * hbar) = 2 * hbar ^ 2 := by
    have h1 : h₀ ^ 2 * u₀ ^ 2 / g = hbar ^ 3 := hbar_cube.symm
    calc 2 * h₀ ^ 2 * u₀ ^ 2 / (g * hbar)
        = 2 * (h₀ ^ 2 * u₀ ^ 2 / g) / hbar := by ring
      _ = 2 * hbar ^ 3 / hbar := by rw [h1]
      _ = 2 * hbar ^ 2 := by field_simp [hbar_pos.ne']
  rw [shadowWaveChi_def, shadowWaveChiMax_def]
  dsimp only [hbar] at hterm hbar_sq
  rw [hterm, hbar_sq]
  ring

/-- Non-negativity characterization of $\chi(h_1)$ for $0 < h_1 < h_0$ across an upward step
$b_1 > b_0$: $\chi(h_1) \ge 0 \iff \frac{h_0}{2}(\sqrt{1 + 8y} - 1) \le h_1$ where
$y = u_0^2 / (g h_0)$. -/
theorem shadowWaveChi_nonneg_iff {g b₀ b₁ h₀ u₀ h₁ : ℝ}
    (hg : 0 < g) (hb : b₀ < b₁) (hh₀ : 0 < h₀) (hu₀ : 0 < u₀)
    (hh₁_pos : 0 < h₁) (hh₁_lt : h₁ < h₀) :
    0 ≤ shadowWaveChi g b₀ b₁ h₀ u₀ h₁ ↔
      (h₀ / 2) * (Real.sqrt (1 + 8 * froudeSq g h₀ u₀) - 1) ≤ h₁ := by
  set y := froudeSq g h₀ u₀
  have hy_pos : 0 < y := div_pos (sq_pos_of_pos hu₀) (mul_pos hg hh₀)
  have hu_sq : u₀ ^ 2 = y * (g * h₀) := (div_eq_iff (mul_pos hg hh₀).ne').mp rfl
  rw [shadowWaveChi_def, div_nonneg_iff]
  have hden_pos : 0 < 2 * (b₁ - b₀) := by linarith
  have hnum_iff :
      0 ≤ h₀ ^ 2 + 2 / g * h₀ * u₀ ^ 2 - h₁ ^ 2 - 2 * h₀ ^ 2 * u₀ ^ 2 / (g * h₁) ↔
        0 ≤ h₁ ^ 2 + h₀ * h₁ - 2 * y * h₀ ^ 2 := by
    have hident :
        h₁ * (h₀ ^ 2 + 2 / g * h₀ * u₀ ^ 2 - h₁ ^ 2 - 2 * h₀ ^ 2 * u₀ ^ 2 / (g * h₁)) =
          (h₀ - h₁) * (h₁ ^ 2 + h₀ * h₁ - 2 * y * h₀ ^ 2) := by
      rw [hu_sq]
      field_simp [hg.ne', hh₁_pos.ne']
      ring
    constructor
    · intro hnum
      have hprod : 0 ≤ (h₀ - h₁) * (h₁ ^ 2 + h₀ * h₁ - 2 * y * h₀ ^ 2) := by
        rw [← hident]
        exact mul_nonneg (le_of_lt hh₁_pos) hnum
      exact nonneg_of_mul_nonneg_right hprod (by linarith)
    · intro hquad
      have hprod : 0 ≤ h₁ * (h₀ ^ 2 + 2 / g * h₀ * u₀ ^ 2 - h₁ ^ 2 -
          2 * h₀ ^ 2 * u₀ ^ 2 / (g * h₁)) := by
        rw [hident]
        exact mul_nonneg (by linarith) hquad
      exact nonneg_of_mul_nonneg_right hprod hh₁_pos
  have hquad_iff :
      0 ≤ h₁ ^ 2 + h₀ * h₁ - 2 * y * h₀ ^ 2 ↔
        (h₀ / 2) * (Real.sqrt (1 + 8 * y) - 1) ≤ h₁ := by
    have hsq_eq : (h₀ * Real.sqrt (1 + 8 * y)) ^ 2 = h₀ ^ 2 * (1 + 8 * y) := by
      rw [mul_pow, Real.sq_sqrt (by linarith)]
    have hcomp : 4 * (h₁ ^ 2 + h₀ * h₁ - 2 * y * h₀ ^ 2) =
        (2 * h₁ + h₀) ^ 2 - (h₀ * Real.sqrt (1 + 8 * y)) ^ 2 := by
      rw [hsq_eq]; ring
    have hpos1 : 0 ≤ h₀ * Real.sqrt (1 + 8 * y) :=
      mul_nonneg (le_of_lt hh₀) (Real.sqrt_nonneg _)
    have hpos2 : 0 ≤ 2 * h₁ + h₀ := by linarith
    constructor
    · intro hq
      have hsq_le : (h₀ * Real.sqrt (1 + 8 * y)) ^ 2 ≤ (2 * h₁ + h₀) ^ 2 := by linarith
      have hlin := (sq_le_sq₀ hpos1 hpos2).mp hsq_le
      linarith
    · intro hlin
      have hlin' : h₀ * Real.sqrt (1 + 8 * y) ≤ 2 * h₁ + h₀ := by linarith
      have hsq_le := (sq_le_sq₀ hpos1 hpos2).mpr hlin'
      linarith
  constructor
  · rintro (⟨hnum, _⟩ | ⟨_, hden_le⟩)
    · exact hquad_iff.mp (hnum_iff.mp hnum)
    · linarith
  · intro hlin
    exact Or.inl ⟨hnum_iff.mpr (hquad_iff.mpr hlin), le_of_lt hden_pos⟩

/-- Existence criterion for an entropy-admissible stationary shadow wave across an upward bed jump
$0 < b_1 - b_0 < h_0$ with $u_0 > 0$:
$b_1 - b_0 \le \frac{h_0}{2}(3 - \sqrt{1 + 8y})$ and $y = u_0^2 / (g h_0) \le 1$. -/
theorem exists_admissible_shadowWave_iff {g b₀ b₁ h₀ u₀ : ℝ}
    (hg : 0 < g) (hb₀ : 0 < b₁ - b₀) (hb₁ : b₁ - b₀ < h₀) (hu₀ : 0 < u₀) :
    (∃ h₁ > 0, ∃ χ ≥ 0,
      IsStationaryShadowWaveRH g b₀ b₁ ![h₀, u₀] ![h₁, h₀ * u₀ / h₁] χ ∧
      IsJumpEntropyAdmissible b₀ b₁ ![h₀, u₀] ![h₁, h₀ * u₀ / h₁]) ↔
    b₁ - b₀ ≤ (h₀ / 2) * (3 - Real.sqrt (1 + 8 * froudeSq g h₀ u₀)) ∧
      froudeSq g h₀ u₀ ≤ 1 := by
  set y := froudeSq g h₀ u₀
  have hh₀ : 0 < h₀ := lt_trans hb₀ hb₁
  have hb_lt : b₀ < b₁ := sub_pos.mp hb₀
  constructor
  · rintro ⟨h₁, hh₁_pos, χ, hχ_nonneg, hRH, hadm⟩
    rw [isJumpEntropyAdmissible_iff] at hadm
    simp only [Matrix.cons_val_zero] at hadm
    have hh₁_le : h₁ ≤ h₀ - (b₁ - b₀) := by linarith
    have hh₁_lt : h₁ < h₀ := by linarith
    obtain ⟨_, hχ_eq, _⟩ := shadowWave_cubic_eq hg hh₁_pos (ne_of_gt hb_lt) hRH
    rw [hχ_eq] at hχ_nonneg
    have hlow := (shadowWaveChi_nonneg_iff hg hb_lt hh₀ hu₀ hh₁_pos hh₁_lt).mp hχ_nonneg
    have hb_bound : b₁ - b₀ ≤ (h₀ / 2) * (3 - Real.sqrt (1 + 8 * y)) := by linarith
    have hsqrt_lt : Real.sqrt (1 + 8 * y) < 3 := by
      have hpos : 0 < (h₀ / 2) * (3 - Real.sqrt (1 + 8 * y)) := lt_of_lt_of_le hb₀ hb_bound
      have : 0 < 3 - Real.sqrt (1 + 8 * y) := pos_of_mul_pos_right hpos (by linarith)
      linarith
    have hsq_lt : (Real.sqrt (1 + 8 * y)) ^ 2 < (3 : ℝ) ^ 2 :=
      (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mpr hsqrt_lt
    have hy_pos : 0 < y := div_pos (sq_pos_of_pos hu₀) (mul_pos hg hh₀)
    rw [Real.sq_sqrt (by linarith)] at hsq_lt
    exact ⟨hb_bound, by linarith⟩
  · rintro ⟨hb_bound, _⟩
    set h₁ := h₀ - (b₁ - b₀)
    have hh₁_pos : 0 < h₁ := by dsimp [h₁]; linarith
    have hh₁_lt : h₁ < h₀ := by dsimp [h₁]; linarith
    have hlow : (h₀ / 2) * (Real.sqrt (1 + 8 * y) - 1) ≤ h₁ := by
      dsimp [h₁]; linarith
    have hχ_nonneg : 0 ≤ shadowWaveChi g b₀ b₁ h₀ u₀ h₁ :=
      (shadowWaveChi_nonneg_iff hg hb_lt hh₀ hu₀ hh₁_pos hh₁_lt).mpr hlow
    refine ⟨h₁, hh₁_pos, shadowWaveChi g b₀ b₁ h₀ u₀ h₁, hχ_nonneg,
      isStationaryShadowWaveRH_of_shadowWaveChi hg hh₁_pos (ne_of_gt hb_lt) hχ_nonneg, ?_⟩
    rw [isJumpEntropyAdmissible_iff]
    simp only [Matrix.cons_val_zero, h₁]
    linarith

end CubicAndExistence

/-! ### 3. Lemma 3.1: Unique optimal right-hand state -/

section OptimalRightState

/-- Strict positivity of `optimalRightDepth g b₀ b₁ h₀ u₀` when $g > 0$, $h_0 > 0$,
$b_1 - b_0 < h_0$, and $u_0 > 0$. -/
theorem optimalRightDepth_pos {g b₀ b₁ h₀ u₀ : ℝ}
    (hg : 0 < g) (hh₀ : 0 < h₀) (hb₁ : b₁ - b₀ < h₀) (hu₀ : 0 < u₀) :
    0 < optimalRightDepth g b₀ b₁ h₀ u₀ := by
  rw [optimalRightDepth_def]
  dsimp only
  split_ifs
  · exact Real.rpow_pos_of_pos (by positivity) _
  · linarith

/-- The optimal right-hand depth satisfies the Lax entropy bound $h_1 \le h_0 - (b_1 - b_0)$. -/
theorem optimalRightDepth_le_sub (g b₀ b₁ h₀ u₀ : ℝ) :
    optimalRightDepth g b₀ b₁ h₀ u₀ ≤ h₀ - (b₁ - b₀) := by
  rw [optimalRightDepth_def]
  dsimp only
  split_ifs with h
  · exact h
  · exact le_rfl

/-- Across an upward step $b_1 > b_0$, `optimalRightDepth g b₀ b₁ h₀ u₀ < h₀`. -/
theorem optimalRightDepth_lt_left {g b₀ b₁ h₀ u₀ : ℝ} (hb₀ : 0 < b₁ - b₀) :
    optimalRightDepth g b₀ b₁ h₀ u₀ < h₀ := by
  linarith [optimalRightDepth_le_sub g b₀ b₁ h₀ u₀]

private lemma swEnergyFlux_mass_curve_diff {g b₁ h₀ u₀ a c : ℝ}
    (hg : 0 < g) (ha : 0 < a) (hc : 0 < c) :
    swEnergyFlux g b₁ ![a, h₀ * u₀ / a] - swEnergyFlux g b₁ ![c, h₀ * u₀ / c] =
      g * h₀ * u₀ * (a - c) *
        (2 * a ^ 2 * c ^ 2 - (h₀ ^ 2 * u₀ ^ 2 / g) * (a + c)) / (2 * a ^ 2 * c ^ 2) := by
  simp only [swEnergyFlux_pair]
  field_simp [hg.ne', ha.ne', hc.ne']
  ring

/-- Under the existence bound $0 < b_1 - b_0 < h_0$ and
$b_1 - b_0 \le \frac{h_0}{2}(3 - \sqrt{1 + 8 y})$, the Froude number squared $y = u_0^2/(g h_0)$
satisfies $y < 1$. -/
theorem froudeSq_lt_one_of_exist {g b₀ b₁ h₀ u₀ : ℝ}
    (hg : 0 < g) (hb₀ : 0 < b₁ - b₀) (hb₁ : b₁ - b₀ < h₀) (hu₀ : 0 < u₀)
    (hex : b₁ - b₀ ≤ (h₀ / 2) * (3 - Real.sqrt (1 + 8 * froudeSq g h₀ u₀))) :
    froudeSq g h₀ u₀ < 1 := by
  have hh₀ : 0 < h₀ := lt_trans hb₀ hb₁
  have hy_nonneg : 0 ≤ froudeSq g h₀ u₀ := by
    rw [froudeSq_def]; positivity
  have hpos : 0 < (h₀ / 2) * (3 - Real.sqrt (1 + 8 * froudeSq g h₀ u₀)) :=
    lt_of_lt_of_le hb₀ hex
  have hlt3 : Real.sqrt (1 + 8 * froudeSq g h₀ u₀) < 3 := by
    linarith [pos_of_mul_pos_right hpos (by positivity)]
  have hsq : (Real.sqrt (1 + 8 * froudeSq g h₀ u₀)) ^ 2 < (3 : ℝ) ^ 2 :=
    (sq_lt_sq₀ (Real.sqrt_nonneg _) (by norm_num)).mpr hlt3
  rw [Real.sq_sqrt (by linarith)] at hsq
  linarith

/-- The optimal right-hand state $V_1 = (h_1, h_0 u_0 / h_1)$ satisfies the non-negative
characteristic speed condition $\lambda_1(V_1) = u_1 - \sqrt{g h_1} \ge 0$, so it connects to
vacuum via a right-going $1$-rarefaction wave. -/
theorem optimalRightState_posOneRarefaction_speed {g b₀ b₁ h₀ u₀ : ℝ}
    (hg : 0 < g) (hh₀ : 0 < h₀) (hb₁ : b₁ - b₀ < h₀) (hu₀ : 0 < u₀) :
    IsPosOneRarefactionVacuum g (optimalRightState g b₀ b₁ h₀ u₀) := by
  set V₁ := optimalRightState g b₀ b₁ h₀ u₀
  set h₁ := optimalRightDepth g b₀ b₁ h₀ u₀
  set hbar := (h₀ ^ 2 * u₀ ^ 2 / g) ^ ((1 : ℝ) / 3)
  have hh₁_pos : 0 < h₁ := optimalRightDepth_pos hg hh₀ hb₁ hu₀
  have hh₁_le : h₁ ≤ hbar := by
    dsimp [h₁]
    rw [optimalRightDepth_def]
    dsimp only
    split_ifs with h
    · exact le_rfl
    · exact le_of_lt (not_le.mp h)
  have hbar_cube : hbar ^ 3 = h₀ ^ 2 * u₀ ^ 2 / g := by
    dsimp [hbar]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hh₁_cube : h₁ ^ 3 ≤ h₀ ^ 2 * u₀ ^ 2 / g := by
    calc h₁ ^ 3 ≤ hbar ^ 3 := pow_le_pow_left₀ hh₁_pos.le hh₁_le 3
      _ = h₀ ^ 2 * u₀ ^ 2 / g := hbar_cube
  have hu₁_pos : 0 < h₀ * u₀ / h₁ := by positivity
  have hsq : g * h₁ ≤ (h₀ * u₀ / h₁) ^ 2 := by
    have hmul : g * h₁ ^ 3 ≤ h₀ ^ 2 * u₀ ^ 2 := by
      have := mul_le_mul_of_nonneg_left hh₁_cube hg.le
      have hdiv : g * (h₀ ^ 2 * u₀ ^ 2 / g) = h₀ ^ 2 * u₀ ^ 2 := by field_simp [hg.ne']
      linarith
    rw [div_pow, le_div_iff₀ (sq_pos_of_pos hh₁_pos)]
    linarith [show g * h₁ * h₁ ^ 2 = g * h₁ ^ 3 by ring,
      show (h₀ * u₀) ^ 2 = h₀ ^ 2 * u₀ ^ 2 by ring]
  have hsqrt : Real.sqrt (g * h₁) ≤ h₀ * u₀ / h₁ := by
    have h1 := Real.sqrt_le_sqrt hsq
    rwa [Real.sqrt_sq hu₁_pos.le] at h1
  rw [isPosOneRarefactionVacuum_iff]
  refine ⟨?_, ?_, ?_⟩
  · simpa [V₁, h₁] using hh₁_pos
  · simpa [V₁, h₁, jumpRightVelocity_of_ne_zero _ _ hh₁_pos.ne'] using hu₁_pos
  · dsimp only [V₁]
    simp only [PDE.ShallowWater.swEigenvalues_zero, PDE.ShallowWater.waveSpeed_def,
      optimalRightState_zero, optimalRightState_one]
    change 0 ≤ jumpRightVelocity h₀ u₀ h₁ - Real.sqrt (g * h₁)
    rw [jumpRightVelocity_of_ne_zero _ _ hh₁_pos.ne']
    linarith

/-- Under the existence conditions $0 < b_1 - b_0 < h_0$, $u_0 > 0$, and
$b_1 - b_0 \le \frac{h_0}{2}(3 - \sqrt{1 + 8y})$ (where $y = u_0^2/(g h_0)$), the state
$V_1 = \mathrm{optimalRightState}\ g\ b_0\ b_1\ h_0\ u_0$ is the unique entropy-admissible
stationary shadow-wave right state minimizing the energy flux $Q_{b_1}(h_1, u_1)$ (and hence the
stationary energy production $Q_{b_1}(V_1) - Q_{b_0}(V_0)$). -/
theorem existsUnique_optimal_right_state {g b₀ b₁ h₀ u₀ : ℝ}
    (hg : 0 < g) (hb₀ : 0 < b₁ - b₀) (hb₁ : b₁ - b₀ < h₀) (hu₀ : 0 < u₀)
    (hex : b₁ - b₀ ≤ (h₀ / 2) * (3 - Real.sqrt (1 + 8 * froudeSq g h₀ u₀))) :
    let V₁ := optimalRightState g b₀ b₁ h₀ u₀
    0 < V₁ 0 ∧
      IsJumpEntropyAdmissible b₀ b₁ ![h₀, u₀] V₁ ∧
      0 ≤ shadowWaveChi g b₀ b₁ h₀ u₀ (V₁ 0) ∧
      IsStationaryShadowWaveRH g b₀ b₁ ![h₀, u₀] V₁ (shadowWaveChi g b₀ b₁ h₀ u₀ (V₁ 0)) ∧
      ∀ h₁ u₁ : ℝ,
        0 < h₁ →
        IsJumpEntropyAdmissible b₀ b₁ ![h₀, u₀] ![h₁, u₁] →
        (∃ χ, IsStationaryShadowWaveRH g b₀ b₁ ![h₀, u₀] ![h₁, u₁] χ) →
        swEnergyFlux g b₁ V₁ ≤ swEnergyFlux g b₁ ![h₁, u₁] ∧
          (swEnergyFlux g b₁ V₁ = swEnergyFlux g b₁ ![h₁, u₁] ↔ ![h₁, u₁] = V₁) := by
  intro V₁
  have hh₀ : 0 < h₀ := lt_trans hb₀ hb₁
  have hb_lt : b₀ < b₁ := sub_pos.mp hb₀
  set hopt := optimalRightDepth g b₀ b₁ h₀ u₀
  set hbar := (h₀ ^ 2 * u₀ ^ 2 / g) ^ ((1 : ℝ) / 3)
  have hopt_pos : 0 < hopt := optimalRightDepth_pos hg hh₀ hb₁ hu₀
  have hopt_le : hopt ≤ h₀ - (b₁ - b₀) := optimalRightDepth_le_sub g b₀ b₁ h₀ u₀
  have hopt_lt : hopt < h₀ := optimalRightDepth_lt_left hb₀
  have hbar_pos : 0 < hbar := Real.rpow_pos_of_pos (by positivity) _
  have hbar_cube : hbar ^ 3 = h₀ ^ 2 * u₀ ^ 2 / g := by
    dsimp [hbar]
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by positivity)]
    norm_num
  have hV₁_eq : V₁ = ![hopt, h₀ * u₀ / hopt] := by
    simp [V₁, optimalRightState_def, hopt, jumpRightVelocity_of_ne_zero _ _ hopt_pos.ne']
  have hadm_opt : IsJumpEntropyAdmissible b₀ b₁ ![h₀, u₀] V₁ := by
    rw [isJumpEntropyAdmissible_iff]
    simp only [hV₁_eq, Matrix.cons_val_zero]
    linarith
  have hχ_opt : 0 ≤ shadowWaveChi g b₀ b₁ h₀ u₀ (V₁ 0) := by
    simp only [hV₁_eq, Matrix.cons_val_zero]
    by_cases hcase : hbar ≤ h₀ - (b₁ - b₀)
    · have hhopt_eq : hopt = hbar := by
        dsimp [hopt]; rw [optimalRightDepth_def]; dsimp only
        exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hcase)
      rw [hhopt_eq, shadowWaveChi_hbar_eq_shadowWaveChiMax hg hh₀ hu₀]
      exact shadowWaveChiMax_nonneg hg hb_lt hh₀ (le_of_lt hu₀)
    · have hhopt_eq : hopt = h₀ - (b₁ - b₀) := by
        dsimp [hopt]; rw [optimalRightDepth_def]; dsimp only
        exact ite_eq_right_iff.mpr fun h ↦ False.elim (hcase h)
      rw [hhopt_eq]
      refine (shadowWaveChi_nonneg_iff hg hb_lt hh₀ hu₀ (by linarith) (by linarith)).mpr ?_
      linarith
  have hRH_opt : IsStationaryShadowWaveRH g b₀ b₁ ![h₀, u₀] V₁
      (shadowWaveChi g b₀ b₁ h₀ u₀ (V₁ 0)) := by
    simpa [hV₁_eq] using
      isStationaryShadowWaveRH_of_shadowWaveChi hg hopt_pos (ne_of_gt hb_lt) hχ_opt
  refine ⟨hopt_pos, hadm_opt, hχ_opt, hRH_opt, ?_⟩
  intro h₁ u₁ hh₁_pos hadm₁ ⟨χ₁, hRH₁⟩
  obtain ⟨hu₁_eq, _, _⟩ := shadowWave_cubic_eq hg hh₁_pos (ne_of_gt hb_lt) hRH₁
  have hu₁ : u₁ = h₀ * u₀ / h₁ := by rw [hu₁_eq]; ring
  rw [isJumpEntropyAdmissible_iff] at hadm₁
  simp only [Matrix.cons_val_zero] at hadm₁
  have hh₁_le : h₁ ≤ h₀ - (b₁ - b₀) := by linarith
  have hdiff_eq : swEnergyFlux g b₁ ![h₁, u₁] - swEnergyFlux g b₁ V₁ =
      g * h₀ * u₀ * (h₁ - hopt) * (2 * h₁ ^ 2 * hopt ^ 2 - hbar ^ 3 * (h₁ + hopt)) /
        (2 * h₁ ^ 2 * hopt ^ 2) := by
    rw [hu₁, hV₁_eq, swEnergyFlux_mass_curve_diff hg hh₁_pos hopt_pos, hbar_cube]
  have hden_pos : 0 < 2 * h₁ ^ 2 * hopt ^ 2 := by positivity
  have hghu_pos : 0 < g * h₀ * u₀ := by positivity
  by_cases hcase : hbar ≤ h₀ - (b₁ - b₀)
  · have hhopt_eq : hopt = hbar := by
      dsimp [hopt]; rw [optimalRightDepth_def]; dsimp only
      exact ite_eq_left_iff.mpr fun h ↦ False.elim (h hcase)
    have hfac_eq : swEnergyFlux g b₁ ![h₁, u₁] - swEnergyFlux g b₁ V₁ =
        (h₁ - hbar) ^ 2 * (g * h₀ * u₀ * (2 * h₁ + hbar) / (2 * h₁ ^ 2)) := by
      rw [hdiff_eq, hhopt_eq]
      have hpoly : (h₁ - hbar) * (2 * h₁ ^ 2 * hbar ^ 2 - hbar ^ 3 * (h₁ + hbar)) =
          hbar ^ 2 * ((h₁ - hbar) ^ 2 * (2 * h₁ + hbar)) := by ring
      calc g * h₀ * u₀ * (h₁ - hbar) * (2 * h₁ ^ 2 * hbar ^ 2 - hbar ^ 3 * (h₁ + hbar)) /
            (2 * h₁ ^ 2 * hbar ^ 2)
          = g * h₀ * u₀ * ((h₁ - hbar) * (2 * h₁ ^ 2 * hbar ^ 2 - hbar ^ 3 * (h₁ + hbar))) /
              (2 * h₁ ^ 2 * hbar ^ 2) := by ring
        _ = g * h₀ * u₀ * (hbar ^ 2 * ((h₁ - hbar) ^ 2 * (2 * h₁ + hbar))) /
              (2 * h₁ ^ 2 * hbar ^ 2) := by rw [hpoly]
        _ = (h₁ - hbar) ^ 2 * (g * h₀ * u₀ * (2 * h₁ + hbar) / (2 * h₁ ^ 2)) := by
              field_simp [hh₁_pos.ne', hbar_pos.ne']
    have hpos_factor : 0 < g * h₀ * u₀ * (2 * h₁ + hbar) / (2 * h₁ ^ 2) := by positivity
    have hnonneg : 0 ≤ swEnergyFlux g b₁ ![h₁, u₁] - swEnergyFlux g b₁ V₁ := by
      rw [hfac_eq]
      exact mul_nonneg (sq_nonneg _) (le_of_lt hpos_factor)
    refine ⟨by linarith, ?_⟩
    constructor
    · intro heq
      have hzero : (h₁ - hbar) ^ 2 * (g * h₀ * u₀ * (2 * h₁ + hbar) / (2 * h₁ ^ 2)) = 0 := by
        linarith [hfac_eq]
      have hh₁_eq : h₁ = hbar :=
        sub_eq_zero.mp (sq_eq_zero_iff.mp ((mul_eq_zero.mp hzero).resolve_right hpos_factor.ne'))
      ext i; fin_cases i
      · simp [hV₁_eq, hhopt_eq, hh₁_eq]
      · simp [hV₁_eq, hhopt_eq, hh₁_eq, hu₁]
    · intro hvec
      have hh₁_eq : h₁ = hopt := by simpa [hV₁_eq] using congr_fun hvec 0
      have hu₁_eq' : u₁ = h₀ * u₀ / hopt := by simpa [hV₁_eq] using congr_fun hvec 1
      simp [hV₁_eq, hh₁_eq, hu₁_eq']
  · push Not at hcase
    have hhopt_eq : hopt = h₀ - (b₁ - b₀) := by
      dsimp [hopt]; rw [optimalRightDepth_def]; dsimp only
      exact ite_eq_right_iff.mpr fun h ↦ False.elim (not_le.mpr hcase h)
    have hh₁_le_opt : h₁ ≤ hopt := by linarith
    have hopt_lt_bar : hopt < hbar := by linarith
    have hstrict_neg : 2 * h₁ ^ 2 * hopt ^ 2 - hbar ^ 3 * (h₁ + hopt) < 0 := by
      have h1 : h₁ ^ 2 * hopt < hbar ^ 3 := by
        have hsq : h₁ ^ 2 ≤ hopt ^ 2 :=
          (sq_le_sq₀ (le_of_lt hh₁_pos) (le_of_lt hopt_pos)).mpr hh₁_le_opt
        calc h₁ ^ 2 * hopt ≤ hopt ^ 2 * hopt :=
              mul_le_mul_of_nonneg_right hsq (le_of_lt hopt_pos)
          _ = hopt ^ 3 := by ring
          _ < hbar ^ 3 := pow_lt_pow_left₀ hopt_lt_bar (le_of_lt hopt_pos) (by norm_num)
      have h2 : h₁ * hopt ^ 2 < hbar ^ 3 := by
        calc h₁ * hopt ^ 2 ≤ hopt * hopt ^ 2 :=
              mul_le_mul_of_nonneg_right hh₁_le_opt (sq_nonneg hopt)
          _ = hopt ^ 3 := by ring
          _ < hbar ^ 3 := pow_lt_pow_left₀ hopt_lt_bar (le_of_lt hopt_pos) (by norm_num)
      have h3 : h₁ ^ 2 * hopt * hopt < hbar ^ 3 * hopt :=
        mul_lt_mul_of_pos_right h1 hopt_pos
      have h4 : h₁ * hopt ^ 2 * h₁ < hbar ^ 3 * h₁ :=
        mul_lt_mul_of_pos_right h2 hh₁_pos
      linarith [show 2 * h₁ ^ 2 * hopt ^ 2 = h₁ ^ 2 * hopt * hopt + h₁ * hopt ^ 2 * h₁ by ring,
        show hbar ^ 3 * (h₁ + hopt) = hbar ^ 3 * hopt + hbar ^ 3 * h₁ by ring]
    have hnonneg : 0 ≤ swEnergyFlux g b₁ ![h₁, u₁] - swEnergyFlux g b₁ V₁ := by
      rw [hdiff_eq]
      exact div_nonneg
        (mul_nonneg_of_nonpos_of_nonpos
          (mul_nonpos_of_nonneg_of_nonpos (le_of_lt hghu_pos) (by linarith))
          (le_of_lt hstrict_neg))
        (le_of_lt hden_pos)
    refine ⟨by linarith, ?_⟩
    constructor
    · intro heq
      have hnum0 : g * h₀ * u₀ * (h₁ - hopt) * (2 * h₁ ^ 2 * hopt ^ 2 - hbar ^ 3 * (h₁ + hopt)) =
          0 := by
        have hdiv0 : swEnergyFlux g b₁ ![h₁, u₁] - swEnergyFlux g b₁ V₁ = 0 := by linarith
        rw [hdiff_eq, div_eq_zero_iff] at hdiv0
        exact hdiv0.resolve_right hden_pos.ne'
      have hh₁_sub0 : h₁ - hopt = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hnum0).resolve_right hstrict_neg.ne)).resolve_left
          hghu_pos.ne'
      have hh₁_eq : h₁ = hopt := sub_eq_zero.mp hh₁_sub0
      ext i; fin_cases i
      · simp [hV₁_eq, hh₁_eq]
      · simp [hV₁_eq, hh₁_eq, hu₁]
    · intro hvec
      have hh₁_eq : h₁ = hopt := by simpa [hV₁_eq] using congr_fun hvec 0
      have hu₁_eq' : u₁ = h₀ * u₀ / hopt := by simpa [hV₁_eq] using congr_fun hvec 1
      simp [hV₁_eq, hh₁_eq, hu₁_eq']

/-- As $\varepsilon \to 0^+$, the total local shock energy production across the two boundaries
$x = \pm \frac{\varepsilon}{2} t$ of a stationary shadow wave with cone depth $\chi$ and zero
cone velocity converges to the physical energy-flux jump $Q_{b_1}(V_1) - Q_{b_0}(V_0)$. -/
theorem tendsto_shadowWave_shockEnergyProduction (g b₀ bm b₁ χ : ℝ) (V₀ V₁ : Fin 2 → ℝ) :
    Tendsto
      (fun ε ↦
        shockEnergyProduction g b₀ bm (-ε / 2) V₀ ![χ, 0] +
          shockEnergyProduction g bm b₁ (ε / 2) ![χ, 0] V₁)
      (𝓝[>] 0) (𝓝 (swEnergyFlux g b₁ V₁ - swEnergyFlux g b₀ V₀)) := by
  have hid :
      (fun ε ↦
        shockEnergyProduction g b₀ bm (-ε / 2) V₀ ![χ, 0] +
          shockEnergyProduction g bm b₁ (ε / 2) ![χ, 0] V₁) =
      fun ε ↦
        (swEnergyFlux g b₁ V₁ - swEnergyFlux g b₀ V₀) +
          ε * ((2 * swEnergy g bm ![χ, 0] - swEnergy g b₀ V₀ - swEnergy g b₁ V₁) / 2) := by
    ext ε
    simp only [shockEnergyProduction_def, swEnergyFlux_pair]
    ring
  rw [hid]
  have hcont :
      Continuous (fun ε : ℝ ↦
        (swEnergyFlux g b₁ V₁ - swEnergyFlux g b₀ V₀) +
          ε * ((2 * swEnergy g bm ![χ, 0] - swEnergy g b₀ V₀ - swEnergy g b₁ V₁) / 2)) :=
    continuous_const.add (continuous_id.mul continuous_const)
  have hlin :
      Tendsto
        (fun ε : ℝ ↦
          (swEnergyFlux g b₁ V₁ - swEnergyFlux g b₀ V₀) +
            ε * ((2 * swEnergy g bm ![χ, 0] - swEnergy g b₀ V₀ - swEnergy g b₁ V₁) / 2))
        (𝓝 0) (𝓝 (swEnergyFlux g b₁ V₁ - swEnergyFlux g b₀ V₀)) := by
    simpa using (hcont.continuousAt (x := (0 : ℝ))).tendsto
  exact hlin.mono_left nhdsWithin_le_nhds

/-- Stationary shock energy production at speed $c' = 0$ is uniquely minimized at
`V₁ = optimalRightState g b₀ b₁ h₀ u₀` among all positive-depth entropy-admissible stationary
shadow-wave right states. -/
theorem shockEnergyProduction_optimal_right_le {g b₀ b₁ h₀ u₀ h₁ u₁ : ℝ}
    (hg : 0 < g) (hb₀ : 0 < b₁ - b₀) (hb₁ : b₁ - b₀ < h₀) (hu₀ : 0 < u₀)
    (hex : b₁ - b₀ ≤ (h₀ / 2) * (3 - Real.sqrt (1 + 8 * froudeSq g h₀ u₀)))
    (hh₁ : 0 < h₁) (hadm : IsJumpEntropyAdmissible b₀ b₁ ![h₀, u₀] ![h₁, u₁])
    (hRH : ∃ χ, IsStationaryShadowWaveRH g b₀ b₁ ![h₀, u₀] ![h₁, u₁] χ) :
    let V₁ := optimalRightState g b₀ b₁ h₀ u₀
    shockEnergyProduction g b₀ b₁ 0 ![h₀, u₀] V₁ ≤
      shockEnergyProduction g b₀ b₁ 0 ![h₀, u₀] ![h₁, u₁] ∧
      (shockEnergyProduction g b₀ b₁ 0 ![h₀, u₀] V₁ =
        shockEnergyProduction g b₀ b₁ 0 ![h₀, u₀] ![h₁, u₁] ↔ ![h₁, u₁] = V₁) := by
  intro V₁
  obtain ⟨hle, heq⟩ :=
    (existsUnique_optimal_right_state hg hb₀ hb₁ hu₀ hex).2.2.2.2 h₁ u₁ hh₁ hadm hRH
  simp only [shockEnergyProduction_def, neg_zero, zero_mul, zero_add]
  refine ⟨sub_le_sub_right hle _, ?_⟩
  simpa only [sub_left_inj] using heq

end OptimalRightState

end Papers.arxiv_2502_08329
