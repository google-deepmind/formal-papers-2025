module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zbigniew Palmowski, Paweł Stępniak,
   "Pricing American Options Time-Capped by a Drawdown Event", arXiv:2509.00999 (v1),
   https://arxiv.org/abs/2509.00999v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_00999.Defs

import Papers.arxiv_2509_00999.ScaleHJB
import Mathlib.Tactic.Linter.Style
import PaperLib.Probability.OptimalStopping.BrownianOptionalSampling

/-!
# Fluctuation Identities and Two-Sided Exit Formulas

Probabilistic fluctuation identities for the Black–Scholes log-price process
$X_t = x + (r - \sigma^2 / 2) t + \sigma B_t$, establishing:
1. Martingale properties of $e^{-rt} W^{(r)}(X_t - a)$ and $e^{-rt} Z^{(r)}(X_t - a)$ via the
   exponential Brownian martingales $e^{-rt + X_t}$ and $e^{-rt + \gamma X_t}$.
2. Two-sided interval exit Laplace identities (Mijatović–Pistorius (2012), Eqs. (2.3)–(2.4)) and
   exact component evaluations for $V_1, V_2, V_3, V_4, V_6, V_7$ (Eqs. (31)–(34) and (51)–(52)).

`DrawdownExpectation.lean` builds on this module to evaluate $V_8$ (Eq. (53)) and $V_5$
(Eq. (38)).

## Main declarations

* `expPriceMartingale`, `gammaExpPriceMartingale`, `discountedScaleW`, `discountedScaleZ`,
  `martingale_discountedScaleW`, `martingale_discountedScaleZ`.
* `integral_indicator_exp_neg_mul_upperHitTime_driftWiener`,
  `integral_indicator_exp_neg_mul_lowerHitTime_driftWiener`.
* `expectation_valueComp1`, `expectation_valueComp2`, `expectation_valueComp3`,
  `expectation_valueComp4`, `expectation_valueComp6`, `expectation_valueComp7`.

## Source correspondence

* `mainrevisionarxiv.tex` (`arXiv:2509.00999v1`):
  * Equation (28): `martingale_discountedScaleW`, `martingale_discountedScaleZ`.
  * Equations (31)–(34): `expectation_valueComp1`, `expectation_valueComp2`,
    `expectation_valueComp3`, `expectation_valueComp4`.
  * Equations (51)–(52): `expectation_valueComp6`, `expectation_valueComp7`
    (while `DrawdownExpectation.lean` establishes Eq. (53) and Eq. (38)).
-/

public section

noncomputable section

namespace Papers.arxiv_2509_00999

open Filter MeasureTheory ProbabilityTheory Set TauCeti TauCeti.Probability
open scoped ENNReal NNReal Topology

/-! ### 1. Exponential and Scale-Function Martingales -/

section ScaleMartingales

variable {Ω : Type*}

/-- Discounted asset price $e^{-rt + X_t} = e^x e^{\sigma B_t - \sigma^2 t / 2}$. -/
@[nolint defsWithUnderscore]
def expPriceMartingale (x r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-r * (t : ℝ) + logPrice x r σ B t ω)

/-- Pointwise evaluation of `expPriceMartingale`. -/
lemma expPriceMartingale_apply (x r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    expPriceMartingale x r σ B t ω = Real.exp (-r * (t : ℝ) + logPrice x r σ B t ω) := by
  rfl

/-- Discounted $\gamma$-power asset price
$e^{-rt + \gamma X_t} = e^{\gamma x} e^{\gamma \sigma B_t - (\gamma \sigma)^2 t / 2}$. -/
@[nolint defsWithUnderscore]
def gammaExpPriceMartingale (x r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-r * (t : ℝ) + scaleGamma r σ * logPrice x r σ B t ω)

/-- Pointwise evaluation of `gammaExpPriceMartingale`. -/
lemma gammaExpPriceMartingale_apply (x r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    gammaExpPriceMartingale x r σ B t ω =
      Real.exp (-r * (t : ℝ) + scaleGamma r σ * logPrice x r σ B t ω) := by
  rfl

/-- Discounted first scale function $e^{-rt} W^{(r)}(X_t - a)$. -/
@[nolint defsWithUnderscore]
def discountedScaleW (x a r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-r * (t : ℝ)) * scaleW r σ (logPrice x r σ B t ω - a)

/-- Pointwise evaluation of `discountedScaleW`. -/
lemma discountedScaleW_apply (x a r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    discountedScaleW x a r σ B t ω =
      Real.exp (-r * (t : ℝ)) * scaleW r σ (logPrice x r σ B t ω - a) := by
  rfl

/-- Discounted second scale function $e^{-rt} Z^{(r)}(X_t - a)$. -/
@[nolint defsWithUnderscore]
def discountedScaleZ (x a r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) : ℝ :=
  Real.exp (-r * (t : ℝ)) * scaleZ r σ (logPrice x r σ B t ω - a)

/-- Pointwise evaluation of `discountedScaleZ`. -/
lemma discountedScaleZ_apply (x a r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    discountedScaleZ x a r σ B t ω =
      Real.exp (-r * (t : ℝ)) * scaleZ r σ (logPrice x r σ B t ω - a) := by
  rfl

lemma expPriceMartingale_eq_mul_exponentialMartingale (x r σ : ℝ) (B : ℝ≥0 → Ω → ℝ)
    (t : ℝ≥0) (ω : Ω) :
    expPriceMartingale x r σ B t ω = Real.exp x * exponentialMartingale σ B t ω := by
  rw [expPriceMartingale_apply, logPrice_apply, exponentialMartingale_def, ← Real.exp_add]
  congr 1; ring

lemma gammaExpPriceMartingale_eq_mul_exponentialMartingale {r σ : ℝ} (hσ : 0 < σ)
    (x : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    gammaExpPriceMartingale x r σ B t ω =
      Real.exp (scaleGamma r σ * x) * exponentialMartingale (scaleGamma r σ * σ) B t ω := by
  have hσ2 : σ ^ 2 ≠ 0 := (sq_pos_of_pos hσ).ne'
  rw [gammaExpPriceMartingale_apply, logPrice_apply, exponentialMartingale_def, ← Real.exp_add]
  congr 1
  rw [scaleGamma_def]
  field_simp [hσ2]; ring

lemma discountedScaleW_eq_linear_comb (x a r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    discountedScaleW x a r σ B t ω =
      scaleConst r σ * Real.exp (-a) * expPriceMartingale x r σ B t ω -
        scaleConst r σ * Real.exp (-scaleGamma r σ * a) * gammaExpPriceMartingale x r σ B t ω := by
  rw [discountedScaleW_apply, scaleW_def]
  have h1 : Real.exp (-r * (t : ℝ)) * Real.exp (logPrice x r σ B t ω - a) =
      Real.exp (-a) * expPriceMartingale x r σ B t ω := by
    rw [expPriceMartingale_apply, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-r * (t : ℝ)) * Real.exp (scaleGamma r σ * (logPrice x r σ B t ω - a)) =
      Real.exp (-scaleGamma r σ * a) * gammaExpPriceMartingale x r σ B t ω := by
    rw [gammaExpPriceMartingale_apply, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc Real.exp (-r * (t : ℝ)) *
        (scaleConst r σ * (Real.exp (logPrice x r σ B t ω - a) -
          Real.exp (scaleGamma r σ * (logPrice x r σ B t ω - a))))
      = scaleConst r σ * (Real.exp (-r * (t : ℝ)) * Real.exp (logPrice x r σ B t ω - a)) -
          scaleConst r σ * (Real.exp (-r * (t : ℝ)) *
            Real.exp (scaleGamma r σ * (logPrice x r σ B t ω - a))) := by ring
    _ = scaleConst r σ * Real.exp (-a) * expPriceMartingale x r σ B t ω -
          scaleConst r σ * Real.exp (-scaleGamma r σ * a) *
            gammaExpPriceMartingale x r σ B t ω := by rw [h1, h2]; ring

lemma discountedScaleZ_eq_linear_comb (x a r σ : ℝ) (B : ℝ≥0 → Ω → ℝ) (t : ℝ≥0) (ω : Ω) :
    discountedScaleZ x a r σ B t ω =
      (Real.exp (-scaleGamma r σ * a) / (1 - scaleGamma r σ)) *
          gammaExpPriceMartingale x r σ B t ω -
        (scaleGamma r σ * Real.exp (-a) / (1 - scaleGamma r σ)) *
          expPriceMartingale x r σ B t ω := by
  rw [discountedScaleZ_apply, scaleZ_def]
  have h1 : Real.exp (-r * (t : ℝ)) * Real.exp (logPrice x r σ B t ω - a) =
      Real.exp (-a) * expPriceMartingale x r σ B t ω := by
    rw [expPriceMartingale_apply, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  have h2 : Real.exp (-r * (t : ℝ)) * Real.exp (scaleGamma r σ * (logPrice x r σ B t ω - a)) =
      Real.exp (-scaleGamma r σ * a) * gammaExpPriceMartingale x r σ B t ω := by
    rw [gammaExpPriceMartingale_apply, ← Real.exp_add, ← Real.exp_add]; congr 1; ring
  calc Real.exp (-r * (t : ℝ)) *
        ((Real.exp (scaleGamma r σ * (logPrice x r σ B t ω - a)) -
          scaleGamma r σ * Real.exp (logPrice x r σ B t ω - a)) / (1 - scaleGamma r σ))
      = (1 / (1 - scaleGamma r σ)) *
          (Real.exp (-r * (t : ℝ)) * Real.exp (scaleGamma r σ * (logPrice x r σ B t ω - a))) -
        (scaleGamma r σ / (1 - scaleGamma r σ)) *
          (Real.exp (-r * (t : ℝ)) * Real.exp (logPrice x r σ B t ω - a)) := by ring
    _ = (Real.exp (-scaleGamma r σ * a) / (1 - scaleGamma r σ)) *
          gammaExpPriceMartingale x r σ B t ω -
        (scaleGamma r σ * Real.exp (-a) / (1 - scaleGamma r σ)) *
          expPriceMartingale x r σ B t ω := by rw [h1, h2]; ring

/-- `expPriceMartingale` is a martingale under `(ℱ, P)`. -/
theorem martingale_expPriceMartingale {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (x r σ : ℝ) :
    Martingale (expPriceMartingale x r σ B) ℱ P := by
  have heq : expPriceMartingale x r σ B =
      fun t ω ↦ Real.exp x * exponentialMartingale σ B t ω :=
    funext fun t ↦ funext fun ω ↦ expPriceMartingale_eq_mul_exponentialMartingale x r σ B t ω
  rw [heq]
  exact (hB.martingale_exponentialMartingale σ).smul (Real.exp x)

/-- `gammaExpPriceMartingale` is a martingale under `(ℱ, P)` for `σ > 0`. -/
theorem martingale_gammaExpPriceMartingale {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (x r : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Martingale (gammaExpPriceMartingale x r σ B) ℱ P := by
  have heq : gammaExpPriceMartingale x r σ B =
      fun t ω ↦ Real.exp (scaleGamma r σ * x) *
        exponentialMartingale (scaleGamma r σ * σ) B t ω :=
    funext fun t ↦ funext fun ω ↦ gammaExpPriceMartingale_eq_mul_exponentialMartingale hσ x B t ω
  rw [heq]
  exact (hB.martingale_exponentialMartingale (scaleGamma r σ * σ)).smul
    (Real.exp (scaleGamma r σ * x))

/-- Discounted first scale function `e^{-rt} W^{(r)}(X_t - a)` is a martingale. -/
theorem martingale_discountedScaleW {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (x a r : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Martingale (discountedScaleW x a r σ B) ℱ P := by
  have heq : discountedScaleW x a r σ B =
      fun t ω ↦ scaleConst r σ * Real.exp (-a) * expPriceMartingale x r σ B t ω -
        scaleConst r σ * Real.exp (-scaleGamma r σ * a) * gammaExpPriceMartingale x r σ B t ω :=
    funext fun t ↦ funext fun ω ↦ discountedScaleW_eq_linear_comb x a r σ B t ω
  rw [heq]
  exact ((martingale_expPriceMartingale hB x r σ).smul _).sub
    ((martingale_gammaExpPriceMartingale hB x r hσ).smul _)

/-- Discounted second scale function `e^{-rt} Z^{(r)}(X_t - a)` is a martingale. -/
theorem martingale_discountedScaleZ {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (x a r : ℝ) {σ : ℝ} (hσ : 0 < σ) :
    Martingale (discountedScaleZ x a r σ B) ℱ P := by
  have heq : discountedScaleZ x a r σ B =
      fun t ω ↦ (Real.exp (-scaleGamma r σ * a) / (1 - scaleGamma r σ)) *
          gammaExpPriceMartingale x r σ B t ω -
        (scaleGamma r σ * Real.exp (-a) / (1 - scaleGamma r σ)) *
          expPriceMartingale x r σ B t ω :=
    funext fun t ↦ funext fun ω ↦ discountedScaleZ_eq_linear_comb x a r σ B t ω
  rw [heq]
  exact ((martingale_gammaExpPriceMartingale hB x r hσ).smul _).sub
    ((martingale_expPriceMartingale hB x r σ).smul _)

end ScaleMartingales

/-! ### 2. Two-Sided Exit Identities and Continuation Components $V_1$–$V_4, V_6, V_7$ -/

section TwoSidedExitIdentities

variable {Ω : Type*}

private lemma continuous_discountedScaleW (x a r σ : ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) :
    Continuous (discountedScaleW x a r σ B · ω) := by
  have hW : Continuous (scaleW r σ) := by
    simp_rw [funext (scaleW_def r σ)]
    exact continuous_const.mul
      (Real.continuous_exp.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
  exact (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
    (hW.comp ((continuous_logPrice x r σ hcont).sub continuous_const))

private lemma continuous_discountedScaleZ (x a r σ : ℝ) {B : ℝ≥0 → Ω → ℝ} {ω : Ω}
    (hcont : Continuous (B · ω)) :
    Continuous (discountedScaleZ x a r σ B · ω) := by
  have hZ : Continuous (scaleZ r σ) := by
    simp_rw [funext (scaleZ_def r σ)]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).sub
      (continuous_const.mul Real.continuous_exp)).div_const _
  exact (Real.continuous_exp.comp (continuous_const.mul NNReal.continuous_coe)).mul
    (hZ.comp ((continuous_logPrice x r σ hcont).sub continuous_const))

private lemma loc_bdd_discountedScaleW {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    (x a r : ℝ) {σ : ℝ} (hσ : 0 < σ) (T : ℝ≥0) :
    ∃ Z : Ω → ℝ, Integrable Z P ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → |discountedScaleW x a r σ B t ω| ≤ Z ω := by
  obtain ⟨Z₁, hZ₁_int, hZ₁_bd⟩ := exists_integrable_bound_exponentialMartingale hB hcont σ T
  obtain ⟨Z₂, hZ₂_int, hZ₂_bd⟩ :=
    exists_integrable_bound_exponentialMartingale hB hcont (scaleGamma r σ * σ) T
  let c₁ : ℝ := |scaleConst r σ * Real.exp (-a) * Real.exp x|
  let c₂ : ℝ := |scaleConst r σ * Real.exp (-scaleGamma r σ * a) * Real.exp (scaleGamma r σ * x)|
  refine ⟨fun ω ↦ c₁ * Z₁ ω + c₂ * Z₂ ω, (hZ₁_int.const_mul c₁).add (hZ₂_int.const_mul c₂), ?_⟩
  filter_upwards [hZ₁_bd, hZ₂_bd] with ω h1 h2 t ht
  rw [discountedScaleW_eq_linear_comb, expPriceMartingale_eq_mul_exponentialMartingale,
    gammaExpPriceMartingale_eq_mul_exponentialMartingale hσ]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [← mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_left (h1 t ht) (abs_nonneg _)
  · rw [← mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_left (h2 t ht) (abs_nonneg _)

private lemma loc_bdd_discountedScaleZ {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    (x a r : ℝ) {σ : ℝ} (hσ : 0 < σ) (T : ℝ≥0) :
    ∃ Z : Ω → ℝ, Integrable Z P ∧
      ∀ᵐ ω ∂P, ∀ t : ℝ≥0, t ≤ T → |discountedScaleZ x a r σ B t ω| ≤ Z ω := by
  obtain ⟨Z₁, hZ₁_int, hZ₁_bd⟩ :=
    exists_integrable_bound_exponentialMartingale hB hcont (scaleGamma r σ * σ) T
  obtain ⟨Z₂, hZ₂_int, hZ₂_bd⟩ := exists_integrable_bound_exponentialMartingale hB hcont σ T
  let c₁ : ℝ :=
    |(Real.exp (-scaleGamma r σ * a) / (1 - scaleGamma r σ)) * Real.exp (scaleGamma r σ * x)|
  let c₂ : ℝ := |(scaleGamma r σ * Real.exp (-a) / (1 - scaleGamma r σ)) * Real.exp x|
  refine ⟨fun ω ↦ c₁ * Z₁ ω + c₂ * Z₂ ω, (hZ₁_int.const_mul c₁).add (hZ₂_int.const_mul c₂), ?_⟩
  filter_upwards [hZ₁_bd, hZ₂_bd] with ω h1 h2 t ht
  rw [discountedScaleZ_eq_linear_comb, gammaExpPriceMartingale_eq_mul_exponentialMartingale hσ,
    expPriceMartingale_eq_mul_exponentialMartingale]
  refine (abs_sub _ _).trans (add_le_add ?_ ?_)
  · rw [← mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_left (h1 t ht) (abs_nonneg _)
  · rw [← mul_assoc, abs_mul]
    exact mul_le_mul_of_nonneg_left (h2 t ht) (abs_nonneg _)

private lemma exitIntervalTime_split_ae {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ a x b : ℝ} (hσ : 0 < σ) (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    ∀ᵐ ω ∂P,
      let τlo := lowerHitTime (driftWiener r σ B) x a ω
      let τhi := upperHitTime (driftWiener r σ B) x b ω
      let ρ := exitIntervalTime (driftWiener r σ B) x a b ω
      ρ < ⊤ ∧ τlo ≠ τhi ∧
      (τhi < τlo → ρ = τhi ∧ logPrice x r σ B (τhi.untopD 0) ω = b) ∧
      (τlo < τhi → ρ = τlo ∧ logPrice x r σ B (τlo.untopD 0) ω = a) := by
  filter_upwards [hB.eval_zero_ae_eq_zero,
    ae_exitIntervalTime_driftWiener_lt_top (r := r) hB hcont hσ hax hxb] with ω hB0 hfin
  dsimp only
  have hW0 : driftWiener r σ B 0 ω = 0 := by simp [driftWiener_apply, hB0]
  have hW_cont : Continuous (driftWiener r σ B · ω) := continuous_driftWiener r σ (hcont ω)
  have hne : lowerHitTime (driftWiener r σ B) x a ω ≠ upperHitTime (driftWiener r σ B) x b ω := by
    intro heq
    have hhi_fin : upperHitTime (driftWiener r σ B) x b ω < ⊤ := by
      rw [exitIntervalTime_def, heq, min_self] at hfin; exact hfin
    have hlo_fin : lowerHitTime (driftWiener r σ B) x a ω < ⊤ := heq ▸ hhi_fin
    have h1 := (upperHitTime_spec_of_lt_top hW_cont hW0 hxb hhi_fin).1
    have h2 := (lowerHitTime_spec_of_lt_top hW_cont hW0 hax hlo_fin).1
    rw [heq] at h2
    linarith
  refine ⟨hfin, hne, fun hlt ↦ ?_, fun hlt ↦ ?_⟩
  · have hρ : exitIntervalTime (driftWiener r σ B) x a b ω =
        upperHitTime (driftWiener r σ B) x b ω := min_eq_right hlt.le
    have hhi_fin : upperHitTime (driftWiener r σ B) x b ω < ⊤ := hρ ▸ hfin
    have h1 := (upperHitTime_spec_of_lt_top hW_cont hW0 hxb hhi_fin).1
    refine ⟨hρ, ?_⟩
    rw [logPrice_eq_add_driftWiener, h1]
  · have hρ : exitIntervalTime (driftWiener r σ B) x a b ω =
        lowerHitTime (driftWiener r σ B) x a ω := min_eq_left hlt.le
    have hlo_fin : lowerHitTime (driftWiener r σ B) x a ω < ⊤ := hρ ▸ hfin
    have h2 := (lowerHitTime_spec_of_lt_top hW_cont hW0 hax hlo_fin).1
    refine ⟨hρ, ?_⟩
    rw [logPrice_eq_add_driftWiener, h2]

/-- Two-sided upper-exit Laplace transform (Mijatović–Pistorius (2012), Eq. (2.3)):
$\mathbb{E}_{x,\overline{x}}[e^{-r\tau^+_b}\mathbf{1}_{\{\tau^+_b < \tau^-_a\}}] =
\frac{W^{(r)}(x - a)}{W^{(r)}(b - a)}$ for $a < b$ and $a \le x \le b$. -/
theorem integral_indicator_exp_neg_mul_upperHitTime_driftWiener {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ a x b : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    ∫ ω in {ω | upperHitTime (driftWiener r σ B) x b ω <
        lowerHitTime (driftWiener r σ B) x a ω},
      Real.exp (-r * (((upperHitTime (driftWiener r σ B) x b ω).untopD 0 : ℝ≥0) : ℝ)) ∂P =
      scaleW r σ (x - a) / scaleW r σ (b - a) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let ρ := exitIntervalTime (driftWiener r σ B) x a b
  have hρ_st : IsStoppingTime ℱ ρ :=
    isStoppingTime_exitIntervalTime (adapted_driftWiener r σ hB.adapted)
      (fun ω ↦ continuous_driftWiener r σ (hcont ω)) x a b
  have hfin := ae_exitIntervalTime_driftWiener_lt_top (r := r) hB hcont hσ hax hxb
  let Cbd : ℝ := scaleW r σ (b - a)
  have hCbd_pos : 0 < Cbd := scaleW_pos hr hσ (sub_pos.mpr hab)
  have hdom : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ρ ω →
      |discountedScaleW x a r σ B t ω| ≤ Cbd := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0 t ht
    have hW0 : driftWiener r σ B 0 ω = 0 := by simp [driftWiener_apply, hB0]
    have hbds := exitIntervalTime_bounds_of_le (continuous_driftWiener r σ (hcont ω))
      hW0 hax hxb ht
    have hXt : a ≤ logPrice x r σ B t ω ∧ logPrice x r σ B t ω ≤ b := by
      rw [logPrice_eq_add_driftWiener]; exact hbds
    have hW_nonneg : 0 ≤ scaleW r σ (logPrice x r σ B t ω - a) :=
      scaleW_nonneg hr hσ (by linarith [hXt.1])
    have hW_le : scaleW r σ (logPrice x r σ B t ω - a) ≤ Cbd := by
      dsimp only [Cbd]
      rw [scaleW_def, scaleW_def]
      refine mul_le_mul_of_nonneg_left (sub_le_sub (Real.exp_le_exp.mpr (by linarith [hXt.2]))
        (Real.exp_le_exp.mpr ?_)) (scaleConst_pos hr hσ).le
      nlinarith [scaleGamma_neg hr hσ, hXt.2]
    have hexp_le : Real.exp (-r * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
    rw [discountedScaleW_apply, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le hW_nonneg)]
    calc Real.exp (-r * (t : ℝ)) * scaleW r σ (logPrice x r σ B t ω - a)
        ≤ 1 * Cbd := mul_le_mul hexp_le hW_le hW_nonneg zero_le_one
      _ = Cbd := one_mul Cbd
  have hopt := (integral_stoppedValueReal_eq_of_dominated
    (martingale_discountedScaleW hB x a r hσ)
    (fun ω ↦ continuous_discountedScaleW x a r σ (hcont ω))
    hρ_st hfin (loc_bdd_discountedScaleW hB hcont x a r hσ) (integrable_const Cbd) hdom).2
  have h0_ae : (fun ω ↦ discountedScaleW x a r σ B 0 ω) =ᵐ[P] fun _ ↦ scaleW r σ (x - a) :=
    hB.eval_zero_ae_eq_zero.mono fun ω hB0 ↦ by
      simp [discountedScaleW_apply, logPrice_apply, hB0]
  rw [integral_congr_ae h0_ae, integral_const, probReal_univ, smul_eq_mul, one_mul] at hopt
  let E := {ω | upperHitTime (driftWiener r σ B) x b ω < lowerHitTime (driftWiener r σ B) x a ω}
  have hB_meas : ∀ t, Measurable (driftWiener r σ B t) := fun t ↦ by
    simp_rw [funext (driftWiener_apply r σ B t)]
    exact (((hB.adapted t).mono (ℱ.le t) le_rfl).const_mul σ).const_add ((r - σ ^ 2 / 2) * (t : ℝ))
  have hE_meas : MeasurableSet E :=
    measurableSet_lt
      (measurable_upperHitTime hB_meas (fun ω ↦ continuous_driftWiener r σ (hcont ω)) x b)
      (measurable_lowerHitTime hB_meas (fun ω ↦ continuous_driftWiener r σ (hcont ω)) x a)
  have hstop_ae : stoppedValueReal (discountedScaleW x a r σ B) ρ =ᵐ[P]
      E.indicator (fun ω ↦ Cbd *
        Real.exp (-r * (((upperHitTime (driftWiener r σ B) x b ω).untopD 0 : ℝ≥0) : ℝ))) := by
    filter_upwards [exitIntervalTime_split_ae (r := r) hB hcont hσ hab hax hxb] with
      ω ⟨hρ_fin, hne, hhi, hlo⟩
    by_cases hωE : ω ∈ E
    · rw [indicator_of_mem hωE]
      obtain ⟨hρ_eq, hX_eq⟩ := hhi hωE
      have hρ_coe : ρ ω = ↑((upperHitTime (driftWiener r σ B) x b ω).untopD 0) := by
        dsimp only [ρ]; rw [hρ_eq]
        cases hval : upperHitTime (driftWiener r σ B) x b ω with
        | top => exact absurd (hρ_eq ▸ hval) hρ_fin.ne
        | coe u => rfl
      rw [stoppedValueReal_coe _ _ hρ_coe, discountedScaleW_apply, hX_eq]; dsimp only [Cbd]; ring
    · rw [indicator_of_notMem hωE]
      have hlt_lo : lowerHitTime (driftWiener r σ B) x a ω <
          upperHitTime (driftWiener r σ B) x b ω :=
        lt_of_le_of_ne (not_lt.mp hωE) hne
      obtain ⟨hρ_eq, hX_eq⟩ := hlo hlt_lo
      have hρ_coe : ρ ω = ↑((lowerHitTime (driftWiener r σ B) x a ω).untopD 0) := by
        dsimp only [ρ]; rw [hρ_eq]
        cases hval : lowerHitTime (driftWiener r σ B) x a ω with
        | top => exact absurd (hρ_eq ▸ hval) hρ_fin.ne
        | coe u => rfl
      rw [stoppedValueReal_coe _ _ hρ_coe, discountedScaleW_apply, hX_eq, sub_self, scaleW_zero,
        mul_zero]
  rw [integral_congr_ae hstop_ae, integral_indicator hE_meas, integral_const_mul] at hopt
  exact (eq_div_iff hCbd_pos.ne').mpr (by linarith)

/-- Two-sided lower-exit Laplace transform (Mijatović–Pistorius (2012), Eq. (2.4)):
$\mathbb{E}_{x,\overline{x}}[e^{-r\tau^-_a}\mathbf{1}_{\{\tau^-_a < \tau^+_b\}}] =
Z^{(r)}(x - a) - Z^{(r)}(b - a)\frac{W^{(r)}(x - a)}{W^{(r)}(b - a)}$ for $a < b$ and
$a \le x \le b$. -/
theorem integral_indicator_exp_neg_mul_lowerHitTime_driftWiener {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ a x b : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hab : a < b) (hax : a ≤ x) (hxb : x ≤ b) :
    ∫ ω in {ω | lowerHitTime (driftWiener r σ B) x a ω <
        upperHitTime (driftWiener r σ B) x b ω},
      Real.exp (-r * (((lowerHitTime (driftWiener r σ B) x a ω).untopD 0 : ℝ≥0) : ℝ)) ∂P =
      scaleZ r σ (x - a) - scaleZ r σ (b - a) * (scaleW r σ (x - a) / scaleW r σ (b - a)) := by
  have := (hB.hasLaw_eval 0).isProbabilityMeasure
  let ρ := exitIntervalTime (driftWiener r σ B) x a b
  have hρ_st : IsStoppingTime ℱ ρ :=
    isStoppingTime_exitIntervalTime (adapted_driftWiener r σ hB.adapted)
      (fun ω ↦ continuous_driftWiener r σ (hcont ω)) x a b
  have hfin := ae_exitIntervalTime_driftWiener_lt_top (r := r) hB hcont hσ hax hxb
  let Cbd : ℝ := scaleZ r σ (b - a)
  have hCbd_pos : 0 < Cbd := zero_lt_one.trans (scaleZ_gt_one hr hσ (sub_pos.mpr hab))
  have hdom : ∀ᵐ ω ∂P, ∀ t : ℝ≥0, (t : WithTop ℝ≥0) ≤ ρ ω →
      |discountedScaleZ x a r σ B t ω| ≤ Cbd := by
    filter_upwards [hB.eval_zero_ae_eq_zero] with ω hB0 t ht
    have hW0 : driftWiener r σ B 0 ω = 0 := by simp [driftWiener_apply, hB0]
    have hbds := exitIntervalTime_bounds_of_le (continuous_driftWiener r σ (hcont ω))
      hW0 hax hxb ht
    have hXt : a ≤ logPrice x r σ B t ω ∧ logPrice x r σ B t ω ≤ b := by
      rw [logPrice_eq_add_driftWiener]; exact hbds
    have hZ_ge : 1 ≤ scaleZ r σ (logPrice x r σ B t ω - a) :=
      scaleZ_ge_one hr hσ (by linarith [hXt.1])
    have hZ_le : scaleZ r σ (logPrice x r σ B t ω - a) ≤ Cbd := by
      dsimp only [Cbd]
      rw [scaleZ_eq_one_add_integral hr hσ, scaleZ_eq_one_add_integral hr hσ]
      refine add_le_add_right (mul_le_mul_of_nonneg_left ?_ hr.le) 1
      have hW_cont : Continuous (scaleW r σ) := by
        simp_rw [funext (scaleW_def r σ)]
        exact continuous_const.mul
          (Real.continuous_exp.sub (Real.continuous_exp.comp (continuous_const.mul continuous_id)))
      have h_adj := intervalIntegral.integral_add_adjacent_intervals
        (hW_cont.intervalIntegrable (μ := volume) 0 (logPrice x r σ B t ω - a))
        (hW_cont.intervalIntegrable (μ := volume) (logPrice x r σ B t ω - a) (b - a))
      have h_tail : 0 ≤ ∫ u in (logPrice x r σ B t ω - a)..(b - a), scaleW r σ u :=
        intervalIntegral.integral_nonneg (by linarith [hXt.2]) fun u hu ↦
          scaleW_nonneg hr hσ ((by linarith [hXt.1] : 0 ≤ logPrice x r σ B t ω - a).trans hu.1)
      linarith
    have hexp_le : Real.exp (-r * (t : ℝ)) ≤ 1 :=
      Real.exp_le_one_iff.mpr (by nlinarith [t.coe_nonneg])
    rw [discountedScaleZ_apply, abs_of_nonneg (mul_nonneg (Real.exp_pos _).le (by linarith))]
    calc Real.exp (-r * (t : ℝ)) * scaleZ r σ (logPrice x r σ B t ω - a)
        ≤ 1 * Cbd := mul_le_mul hexp_le hZ_le (by linarith) zero_le_one
      _ = Cbd := one_mul Cbd
  have hopt := (integral_stoppedValueReal_eq_of_dominated
    (martingale_discountedScaleZ hB x a r hσ)
    (fun ω ↦ continuous_discountedScaleZ x a r σ (hcont ω))
    hρ_st hfin (loc_bdd_discountedScaleZ hB hcont x a r hσ) (integrable_const Cbd) hdom).2
  have h0_ae : (fun ω ↦ discountedScaleZ x a r σ B 0 ω) =ᵐ[P] fun _ ↦ scaleZ r σ (x - a) :=
    hB.eval_zero_ae_eq_zero.mono fun ω hB0 ↦ by
      simp [discountedScaleZ_apply, logPrice_apply, hB0]
  rw [integral_congr_ae h0_ae, integral_const, probReal_univ, smul_eq_mul, one_mul] at hopt
  let Ehi := {ω | upperHitTime (driftWiener r σ B) x b ω < lowerHitTime (driftWiener r σ B) x a ω}
  let Elo := {ω | lowerHitTime (driftWiener r σ B) x a ω < upperHitTime (driftWiener r σ B) x b ω}
  have hB_meas : ∀ t, Measurable (driftWiener r σ B t) := fun t ↦ by
    simp_rw [funext (driftWiener_apply r σ B t)]
    exact (((hB.adapted t).mono (ℱ.le t) le_rfl).const_mul σ).const_add ((r - σ ^ 2 / 2) * (t : ℝ))
  have hm1 := measurable_upperHitTime hB_meas (fun ω ↦ continuous_driftWiener r σ (hcont ω)) x b
  have hm2 := measurable_lowerHitTime hB_meas (fun ω ↦ continuous_driftWiener r σ (hcont ω)) x a
  have hEhi_meas : MeasurableSet Ehi := measurableSet_lt hm1 hm2
  have hElo_meas : MeasurableSet Elo := measurableSet_lt hm2 hm1
  have hdisj : Disjoint Ehi Elo := Set.disjoint_left.mpr fun ω h1 h2 ↦
    lt_asymm (show upperHitTime (driftWiener r σ B) x b ω <
      lowerHitTime (driftWiener r σ B) x a ω from h1) h2
  have hstop_ae : stoppedValueReal (discountedScaleZ x a r σ B) ρ =ᵐ[P]
      fun ω ↦ Ehi.indicator (fun ω' ↦ Cbd *
        Real.exp (-r * (((upperHitTime (driftWiener r σ B) x b ω').untopD 0 : ℝ≥0) : ℝ))) ω +
      Elo.indicator (fun ω' ↦
        Real.exp (-r * (((lowerHitTime (driftWiener r σ B) x a ω').untopD 0 : ℝ≥0) : ℝ))) ω := by
    filter_upwards [exitIntervalTime_split_ae (r := r) hB hcont hσ hab hax hxb] with
      ω ⟨hρ_fin, hne, hhi, hlo⟩
    by_cases hωE : ω ∈ Ehi
    · have hnot : ω ∉ Elo := Set.disjoint_left.mp hdisj hωE
      rw [indicator_of_mem hωE, indicator_of_notMem hnot, add_zero]
      obtain ⟨hρ_eq, hX_eq⟩ := hhi hωE
      have hρ_coe : ρ ω = ↑((upperHitTime (driftWiener r σ B) x b ω).untopD 0) := by
        dsimp only [ρ]; rw [hρ_eq]
        cases hval : upperHitTime (driftWiener r σ B) x b ω with
        | top => exact absurd (hρ_eq ▸ hval) hρ_fin.ne
        | coe u => rfl
      rw [stoppedValueReal_coe _ _ hρ_coe, discountedScaleZ_apply, hX_eq]; dsimp only [Cbd]; ring
    · have hlt_lo : ω ∈ Elo := lt_of_le_of_ne (not_lt.mp hωE) hne
      rw [indicator_of_notMem hωE, indicator_of_mem hlt_lo, zero_add]
      obtain ⟨hρ_eq, hX_eq⟩ := hlo hlt_lo
      have hρ_coe : ρ ω = ↑((lowerHitTime (driftWiener r σ B) x a ω).untopD 0) := by
        dsimp only [ρ]; rw [hρ_eq]
        cases hval : lowerHitTime (driftWiener r σ B) x a ω with
        | top => exact absurd (hρ_eq ▸ hval) hρ_fin.ne
        | coe u => rfl
      rw [stoppedValueReal_coe _ _ hρ_coe, discountedScaleZ_apply, hX_eq, sub_self,
        scaleZ_zero hr hσ, mul_one]
  have hint_hi : Integrable (Ehi.indicator fun ω ↦ Cbd *
      Real.exp (-r * (((upperHitTime (driftWiener r σ B) x b ω).untopD 0 : ℝ≥0) : ℝ))) P := by
    refine ((integrable_const Cbd).indicator hEhi_meas).mono'
      (((measurable_const.mul (Real.continuous_exp.measurable.comp
        (measurable_const.mul (NNReal.continuous_coe.measurable.comp
          (hm1.untopD 0))))).indicator hEhi_meas).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    by_cases hωE : ω ∈ Ehi
    · rw [indicator_of_mem hωE, indicator_of_mem hωE, Real.norm_eq_abs,
        abs_of_nonneg (mul_nonneg hCbd_pos.le (Real.exp_pos _).le)]
      have hnn : (0 : ℝ) ≤ (((upperHitTime (driftWiener r σ B) x b ω).untopD 0 : ℝ≥0) : ℝ) :=
        NNReal.coe_nonneg _
      have hexp_le : Real.exp
          (-r * (((upperHitTime (driftWiener r σ B) x b ω).untopD 0 : ℝ≥0) : ℝ)) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith)
      nlinarith
    · simp [indicator_of_notMem hωE]
  have hint_lo : Integrable (Elo.indicator fun ω ↦
      Real.exp (-r * (((lowerHitTime (driftWiener r σ B) x a ω).untopD 0 : ℝ≥0) : ℝ))) P := by
    refine ((integrable_const (1 : ℝ)).indicator hElo_meas).mono'
      (((Real.continuous_exp.measurable.comp
        (measurable_const.mul (NNReal.continuous_coe.measurable.comp
          (hm2.untopD 0)))).indicator hElo_meas).aestronglyMeasurable)
      (Eventually.of_forall fun ω ↦ ?_)
    by_cases hωE : ω ∈ Elo
    · rw [indicator_of_mem hωE, indicator_of_mem hωE, Real.norm_eq_abs,
        abs_of_nonneg (Real.exp_pos _).le]
      have hnn : (0 : ℝ) ≤ (((lowerHitTime (driftWiener r σ B) x a ω).untopD 0 : ℝ≥0) : ℝ) :=
        NNReal.coe_nonneg _
      exact Real.exp_le_one_iff.mpr (by nlinarith)
    · simp [indicator_of_notMem hωE]
  rw [integral_congr_ae hstop_ae, integral_add hint_hi hint_lo,
    integral_indicator hEhi_meas, integral_indicator hElo_meas, integral_const_mul,
    integral_indicator_exp_neg_mul_upperHitTime_driftWiener hB hcont hr hσ hab hax hxb] at hopt
  dsimp only [Cbd] at hopt
  linarith

/-- Equation (31): probabilistic identity for $V_1(x, \overline{x})$. -/
theorem expectation_valueComp1 {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    (ha_lt : optimalBarrier r σ K c < xbar)
    (hax : optimalBarrier r σ K c ≤ x) (hxx : x ≤ xbar) :
    (K - Real.exp (optimalBarrier r σ K c)) *
      ∫ ω in {ω | lowerHitTime (driftWiener r σ B) x (optimalBarrier r σ K c) ω <
          upperHitTime (driftWiener r σ B) x xbar ω},
        Real.exp (-r * (((lowerHitTime (driftWiener r σ B) x
          (optimalBarrier r σ K c) ω).untopD 0 : ℝ≥0) : ℝ)) ∂P =
      valueComp1 r σ K c x xbar := by
  rw [integral_indicator_exp_neg_mul_lowerHitTime_driftWiener hB hcont hr hσ ha_lt hax hxx,
    valueComp1_def]

/-- Equation (33): probabilistic identity for $V_2(x, \overline{x})$. -/
theorem expectation_valueComp2 {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ)
    (ha_lt : optimalBarrier r σ K c < xbar)
    (hax : optimalBarrier r σ K c ≤ x) (hxx : x ≤ xbar) :
    ∫ ω in {ω | upperHitTime (driftWiener r σ B) x xbar ω <
        lowerHitTime (driftWiener r σ B) x (optimalBarrier r σ K c) ω},
      Real.exp (-r * (((upperHitTime (driftWiener r σ B) x xbar ω).untopD 0 : ℝ≥0) : ℝ)) ∂P =
      valueComp2 r σ K c x xbar := by
  rw [integral_indicator_exp_neg_mul_upperHitTime_driftWiener hB hcont hr hσ ha_lt hax hxx,
    valueComp2_def]

/-- Equation (32): probabilistic identity for $V_3(\overline{x})$. -/
theorem expectation_valueComp3 {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hc : 0 < c)
    (hax : optimalBarrier r σ K c ≤ xbar) (hxc : xbar ≤ optimalBarrier r σ K c + c) :
    (K - Real.exp (optimalBarrier r σ K c)) *
      ∫ ω in {ω | lowerHitTime (driftWiener r σ B) xbar (optimalBarrier r σ K c) ω <
          upperHitTime (driftWiener r σ B) xbar (optimalBarrier r σ K c + c) ω},
        Real.exp (-r * (((lowerHitTime (driftWiener r σ B) xbar
          (optimalBarrier r σ K c) ω).untopD 0 : ℝ≥0) : ℝ)) ∂P =
      valueComp3 r σ K c xbar := by
  rw [integral_indicator_exp_neg_mul_lowerHitTime_driftWiener hB hcont hr hσ
      (by linarith : optimalBarrier r σ K c < optimalBarrier r σ K c + c) hax hxc,
    valueComp3_def]
  simp only [add_sub_cancel_left]

/-- Equation (34): probabilistic identity for $V_4(\overline{x})$. -/
theorem expectation_valueComp4 {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hc : 0 < c)
    (hax : optimalBarrier r σ K c ≤ xbar) (hxc : xbar ≤ optimalBarrier r σ K c + c) :
    ∫ ω in {ω | upperHitTime (driftWiener r σ B) xbar (optimalBarrier r σ K c + c) ω <
        lowerHitTime (driftWiener r σ B) xbar (optimalBarrier r σ K c) ω},
      Real.exp (-r * (((upperHitTime (driftWiener r σ B) xbar
        (optimalBarrier r σ K c + c) ω).untopD 0 : ℝ≥0) : ℝ)) ∂P =
      valueComp4 r σ K c xbar := by
  rw [integral_indicator_exp_neg_mul_upperHitTime_driftWiener hB hcont hr hσ
      (by linarith : optimalBarrier r σ K c < optimalBarrier r σ K c + c) hax hxc,
    valueComp4_def]
  simp only [add_sub_cancel_left]

/-- Equation (51): probabilistic identity for $V_6(x, \overline{x})$. -/
theorem expectation_valueComp6 {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ K c x xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hc : 0 < c)
    (hlo : xbar - c ≤ x) (hhi : x ≤ xbar) :
    (K - Real.exp (xbar - c)) *
      ∫ ω in {ω | lowerHitTime (driftWiener r σ B) x (xbar - c) ω <
          upperHitTime (driftWiener r σ B) x xbar ω},
        Real.exp (-r * (((lowerHitTime (driftWiener r σ B) x (xbar - c) ω).untopD 0 : ℝ≥0) : ℝ))
          ∂P =
      valueComp6 r σ K c x xbar := by
  rw [integral_indicator_exp_neg_mul_lowerHitTime_driftWiener hB hcont hr hσ
      (by linarith : xbar - c < xbar) hlo hhi,
    valueComp6_def, show x - (xbar - c) = x + c - xbar by ring,
    show xbar - (xbar - c) = c by ring]
  ring

/-- Equation (52): probabilistic identity for $V_7(x, \overline{x})$. -/
theorem expectation_valueComp7 {mΩ : MeasurableSpace Ω}
    {ℱ : Filtration ℝ≥0 mΩ} {B : ℝ≥0 → Ω → ℝ} {P : Measure Ω}
    (hB : IsFilteredPreBrownianReal ℱ B P) (hcont : ∀ ω, Continuous (B · ω))
    {r σ c x xbar : ℝ} (hr : 0 < r) (hσ : 0 < σ) (hc : 0 < c)
    (hlo : xbar - c ≤ x) (hhi : x ≤ xbar) :
    ∫ ω in {ω | upperHitTime (driftWiener r σ B) x xbar ω <
        lowerHitTime (driftWiener r σ B) x (xbar - c) ω},
      Real.exp (-r * (((upperHitTime (driftWiener r σ B) x xbar ω).untopD 0 : ℝ≥0) : ℝ)) ∂P =
      valueComp7 r σ c x xbar := by
  rw [integral_indicator_exp_neg_mul_upperHitTime_driftWiener hB hcont hr hσ
      (by linarith : xbar - c < xbar) hlo hhi,
    valueComp7_def, show x - (xbar - c) = x + c - xbar by ring,
    show xbar - (xbar - c) = c by ring]

end TwoSidedExitIdentities

end Papers.arxiv_2509_00999
