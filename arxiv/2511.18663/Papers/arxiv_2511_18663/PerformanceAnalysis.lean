module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: J. D. Vega-Sánchez, V. H. Garzón Pacheco,
   N. V. Orozco Garzón, H. R. Carvajal Mora, F. J. López-Martínez, "Understanding the Role of
   Phase and Position Design in Fluid Reconfigurable Intelligent Surfaces", arXiv:2511.18663
   (v1), https://arxiv.org/abs/2511.18663. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import PaperLib.Analysis.SpecialFunctions.UpperIncompleteGamma
public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import TauCeti.Probability.Distributions.Mixture.Basic
public import TauCeti.Probability.Distributions.Nakagami.Basic

import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import TauCeti.Probability.Cdf
import TauCeti.Probability.Distributions.Nakagami.Moments

/-!
# Performance Analysis: Outage Probability, Nakagami-m Mixture, and EM Clustering

This module formalizes Section 4 (Performance Analysis) of
J. D. Vega-Sánchez, V. H. Garzón Pacheco, N. V. Orozco Garzón, H. R. Carvajal Mora, and
F. J. López-Martínez, *"Understanding the Role of Phase and Position Design in Fluid
Reconfigurable Intelligent Surfaces"* (`arXiv:2511.18663v1`), under standard Lean axioms.

## Main declarations

* `outageThreshold`, `outageProb`, `logb_one_add_mul_sq_lt_iff`, `outageProb_eq_cdf`,
  `outageProb_eq_cdf_of_map_eq_withDensity`: outage probability for a nonnegative channel
  magnitude random variable and its reduction to the CDF at the SNR threshold.
* `nakagamiMixturePDF`, `nakagamiMixtureMeasure`, `nakagamiMixturePDF_of_pos`,
  `nakagamiMixtureMeasure_eq_withDensity`, `cdf_nakagamiMixtureMeasure`,
  `cdf_nakagamiMixtureMeasure_eq_one_sub`, `integral_pow_nakagamiMixtureMeasure`,
  `integral_sq_nakagamiMixtureMeasure`: finite Nakagami-$m$ mixture density, measure, CDF, and
  moments.
* `paperEq11Expr`, `repairedOutageProbExpr`, `proposition1_repaired`,
  `paperEq11Expr_eq_repaired_of_one`, `paperEq11Expr_counterexample`: repaired closed-form outage
  probability under a Nakagami-$m$ mixture (Proposition 1 / Eq. (12)) and an explicit
  two-component counterexample to the unweighted sum formula.
* `emEStep`, `emMStepAlpha`, `emMStepOmega`, `emMStepDelta`, `emMStepDeltaUpdated`, `emMStepShape`,
  `emEStep_pos`, `sum_emEStep_eq_one`, `emMStepAlpha_global_max`, `emMStepOmega_global_max`,
  `emMStepDelta_neg_counterexample`, `emMStepDelta_neg_shape_counterexample`,
  `emMStepDelta_updated_nonneg`, `emMStepDeltaUpdated_pos_of_exists_ne`, `emMStepShape_pos`,
  `emMStepShape_quadratic`, `emMStepShape_updated_pos_and_quadratic`, `EmState`, `emStep`,
  `emIter`, `emIsConverged`, `emFittedPDF`, `emStep_invariant`, `emIter_invariant`,
  `emIter_fittedPDF_valid`, `emMStepOmega_mem_sampleSq_bounds`, `emLogLikelihood`,
  `emAlphaOmegaStep_logLikelihood_le`, `emAlphaOmegaStep`, `emAlphaOmegaIter`,
  `emAlphaOmegaIter_invariant`, `emAlphaOmegaIter_logLikelihood_mono`,
  `emAlphaOmegaIter_logLikelihood_tendsto`, `emAlphaOmegaIter_logLikelihood_diff_eventually_lt`:
  Expectation–Maximization (EM) unsupervised clustering updates, outer iteration & stopping
  criterion (`emIter`, `emIsConverged`), simplex and moment-bounds invariants, `(α, Ω)` marginal
  log-likelihood monotonicity and convergence, M-step optimality, updated-`Ω` radicand repair, and
  Greenwood–Durand quadratic identity.

## Source correspondence

* Section 4.1, Eq. (10): `outageThreshold`, `outageProb`, `logb_one_add_mul_sq_lt_iff`,
  `outageProb_eq_cdf`, `outageProb_eq_cdf_of_map_eq_withDensity`.
* Section 4.2, Eq. (11): `nakagamiMixturePDF`, `nakagamiMixturePDF_of_pos`,
  `nakagamiMixtureMeasure`, `nakagamiMixtureMeasure_eq_withDensity`, `cdf_nakagamiMixtureMeasure`,
  `cdf_nakagamiMixtureMeasure_eq_one_sub`, `integral_pow_nakagamiMixtureMeasure`,
  `integral_sq_nakagamiMixtureMeasure`.
* Section 4.2, Algorithm 3: `emEStep`, `emMStepAlpha`, `emMStepOmega`, `emMStepDelta`,
  `emMStepDeltaUpdated`, `emMStepShape`, `emMStepDelta_neg_counterexample`,
  `emMStepDelta_neg_shape_counterexample`, `emMStepDeltaUpdated_pos_of_exists_ne`,
  `emMStepShape_updated_pos_and_quadratic`, `EmState`, `emStep`, `emIter`, `emIsConverged`,
  `emIter_fittedPDF_valid`, `emAlphaOmegaStep_logLikelihood_le`,
  `emAlphaOmegaIter_logLikelihood_tendsto`.
* Section 4.2, Proposition 1 & Eq. (12): `paperEq11Expr`, `repairedOutageProbExpr`,
  `proposition1_repaired`, `paperEq11Expr_eq_repaired_of_one`, `paperEq11Expr_counterexample`.

## Formalization notes

* In Proposition 1 (Eq. (12) of `arXiv:2511.18663v1`), the outage probability of the
  $\mathcal{Q}$-component Nakagami-$m$ mixture is stated as
  $1 - \sum_{i=1}^{\mathcal{Q}} \Gamma(m_i, m_i(2^{R_{\mathrm{th}}} - 1) /
  (\Omega_i \overline{\gamma})) / \Gamma(m_i)$ without the mixture weights $\alpha_i$
  from Eq. (11). For $\mathcal{Q} = 1$ (where
  $\alpha_1 = 1$), both expressions agree (`paperEq11Expr_eq_repaired_of_one`), whereas for
  $\mathcal{Q} \ge 2$ the unweighted sum can even be negative: for $\mathcal{Q} = 2$,
  $\alpha = (1/2, 1/2)$, $m = (1, 1)$, $\Omega = (1, 1)$, $R_{\mathrm{th}} = 1$, and
  $\overline{\gamma} = 10$, Eq. (12) equals $1 - 2 e^{-1/10} < 0$, while the true outage
  probability is $1 - e^{-1/10} > 0$ (`paperEq11Expr_counterexample`).
* In Eq. (11), the intermediate component notation $\varphi_i(r; m_i, \alpha_i)$ writes
  $\alpha_i$ in place of $\Omega_i$ (as written in Algorithm 3), while the
  explicit formula on the right-hand side of Eq. (11) uses $\Omega_i$.
* In Algorithm 3 ($\Delta_i^{(k)}$), the summation upper limit is written $t$
  rather than the sample count $t_{\mathrm{sp}}$, and the log-moment difference uses the prior
  iterate $\Omega_i^{(k)}$ rather than the updated $\Omega_i^{(k+1)}$; using the prior iterate
  can make $\Delta_i^{(k)} < -3/4$ so that the Greenwood–Durand radicand $1 + 4\Delta_i^{(k)}/3$
  is strictly negative and the real square root is undefined over $\mathbb{R}$
  (`emMStepDelta_neg_counterexample`), or $-3/4 < \Delta_i^{(k)} < 0$ so that the radicand is
  positive and the shape update $m_i^{(k+1)} < 0$ is strictly negative
  (`emMStepDelta_neg_shape_counterexample`). Nonnegativity (`emMStepDelta_updated_nonneg`) and,
  whenever two samples have distinct squares, strict positivity
  (`emMStepDeltaUpdated_pos_of_exists_ne`) and positive quadratic shape updates
  (`emMStepShape_updated_pos_and_quadratic`) hold when evaluated at the updated mean power
  `emMStepOmega`.
* Algorithm 3 updates $m_i$ via the Greenwood–Durand approximation rather than exact ML
  maximization, so the full `emIter` trajectory does not carry a general convergence theorem for
  `emIsConverged`; holding $m$ fixed, the `(α, Ω)` EM trajectory `emAlphaOmegaIter` has
  monotone non-decreasing, bounded-above marginal log-likelihood converging to a finite limit
  (`emAlphaOmegaIter_logLikelihood_tendsto`).
-/

public section

noncomputable section

namespace Papers.arxiv_2511_18663

open Convexity MeasureTheory ProbabilityTheory Real Set
open scoped BigOperators ENNReal NNReal

/-! ### Outage Probability -/

/-- The channel magnitude outage threshold $\sqrt{(2^R - 1) / \overline{\gamma}}$ corresponding to
target rate $R$ and average transmit SNR $\overline{\gamma}$. -/
def outageThreshold (R γBar : ℝ) : ℝ :=
  Real.sqrt ((2 ^ R - 1) / γBar)

/-- Unfolding lemma for `outageThreshold`. -/
theorem outageThreshold_def (R γBar : ℝ) :
    outageThreshold R γBar = Real.sqrt ((2 ^ R - 1) / γBar) := by rfl

/-- The outage threshold is always nonnegative. -/
theorem outageThreshold_nonneg (R γBar : ℝ) : 0 ≤ outageThreshold R γBar :=
  Real.sqrt_nonneg _

/-- Squaring the outage threshold recovers $(2^R - 1) / \overline{\gamma}$ whenever $R \ge 0$
and $\overline{\gamma} > 0$. -/
theorem outageThreshold_sq {R γBar : ℝ} (hR : 0 ≤ R) (hγ : 0 < γBar) :
    (outageThreshold R γBar) ^ 2 = (2 ^ R - 1) / γBar := by
  rw [outageThreshold_def]
  have hpow : (1 : ℝ) ≤ (2 : ℝ) ^ R := by simpa using Real.rpow_le_rpow_of_exponent_le one_le_two hR
  exact Real.sq_sqrt (div_nonneg (sub_nonneg.mpr hpow) hγ.le)

/-- The outage threshold is strictly positive whenever $R > 0$ and $\overline{\gamma} > 0$. -/
theorem outageThreshold_pos {R γBar : ℝ} (hR : 0 < R) (hγ : 0 < γBar) :
    0 < outageThreshold R γBar := by
  rw [outageThreshold_def]
  have hpow : (1 : ℝ) < (2 : ℝ) ^ R := by simpa using Real.rpow_lt_rpow_of_exponent_lt one_lt_two hR
  exact Real.sqrt_pos.mpr (div_pos (sub_pos.mpr hpow) hγ)

/-- Outage probability $\Pr\{\log_2(1 + \overline{\gamma} Z^2) < R\}$ of a system with
equivalent channel magnitude random variable $Z$, average transmit SNR $\overline{\gamma}$, and
target rate $R$. -/
def outageProb {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℝ)
    (γBar R : ℝ) : ℝ :=
  P.real {ω | Real.logb 2 (1 + γBar * (Z ω) ^ 2) < R}

/-- Unfolding lemma for `outageProb`. -/
theorem outageProb_def {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℝ)
    (γBar R : ℝ) :
    outageProb P Z γBar R = P.real {ω | Real.logb 2 (1 + γBar * (Z ω) ^ 2) < R} := by rfl

/-- Outage probability is always nonnegative. -/
theorem outageProb_nonneg {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω) (Z : Ω → ℝ)
    (γBar R : ℝ) : 0 ≤ outageProb P Z γBar R :=
  measureReal_nonneg

/-- On a probability space, outage probability is at most $1$. -/
theorem outageProb_le_one {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] (Z : Ω → ℝ) (γBar R : ℝ) :
    outageProb P Z γBar R ≤ 1 :=
  (measureReal_mono (Set.subset_univ _)).trans_eq probReal_univ

/-- For $\overline{\gamma} > 0$ and $z \ge 0$, the rate outage inequality
$\log_2(1 + \overline{\gamma} z^2) < R$ holds if and only if
$z < \sqrt{(2^R - 1)/\overline{\gamma}}$. -/
theorem logb_one_add_mul_sq_lt_iff {γBar R z : ℝ} (hγ : 0 < γBar) (hz : 0 ≤ z) :
    Real.logb 2 (1 + γBar * z ^ 2) < R ↔ z < outageThreshold R γBar := by
  have hpos : 0 < 1 + γBar * z ^ 2 := by positivity
  rw [outageThreshold_def, Real.logb_lt_iff_lt_rpow one_lt_two hpos,
    add_comm 1 (γBar * z ^ 2), ← lt_sub_iff_add_lt, ← lt_div_iff₀' hγ, ← Real.lt_sqrt hz]

/-- Under $\overline{\gamma} > 0$ and $Z \ge 0$ almost surely, the outage probability equals the
probability of the sublevel event $\{Z < \mathrm{outageThreshold}\; R\; \overline{\gamma}\}$. -/
theorem outageProb_eq_measureReal_Iio {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    {Z : Ω → ℝ} (hZ_nonneg : ∀ᵐ ω ∂P, 0 ≤ Z ω) {γBar R : ℝ} (hγ : 0 < γBar) :
    outageProb P Z γBar R = P.real {ω | Z ω < outageThreshold R γBar} := by
  rw [outageProb_def]
  refine measureReal_congr ?_
  filter_upwards [hZ_nonneg] with ω hω
  exact logb_one_add_mul_sq_lt_iff hγ hω

/-- If $Z$ is nonnegative almost surely, a.e. measurable, and puts zero probability mass on the
threshold point, then the outage probability equals the cumulative distribution function of the
law of $Z$ evaluated at `outageThreshold R γBar`. -/
theorem outageProb_eq_cdf {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    (hZ_nonneg : ∀ᵐ ω ∂P, 0 ≤ Z ω) {γBar R : ℝ} (hγ : 0 < γBar)
    (hatom : P {ω | Z ω = outageThreshold R γBar} = 0) :
    outageProb P Z γBar R = cdf (P.map Z) (outageThreshold R γBar) := by
  rw [outageProb_eq_measureReal_Iio P hZ_nonneg hγ, Measure.cdf_map P Z hZ]
  refine congrArg ENNReal.toReal (le_antisymm ?_ ?_)
  · exact measure_mono fun ω (hω : Z ω < outageThreshold R γBar) ↦ hω.le
  · calc
      P (Z ⁻¹' Iic (outageThreshold R γBar))
          ≤ P ({ω | Z ω < outageThreshold R γBar} ∪ {ω | Z ω = outageThreshold R γBar}) :=
            measure_mono fun ω (hω : Z ω ≤ outageThreshold R γBar) ↦ lt_or_eq_of_le hω
      _ ≤ P {ω | Z ω < outageThreshold R γBar} + P {ω | Z ω = outageThreshold R γBar} :=
            measure_union_le _ _
      _ = P {ω | Z ω < outageThreshold R γBar} := by rw [hatom, add_zero]

/-- Whenever the law of $Z$ is absolutely continuous with respect to Lebesgue measure (presented
as `volume.withDensity f`), singletons carry zero mass and the outage probability equals the
CDF of $P.\mathrm{map}\; Z$ at `outageThreshold R γBar`. -/
theorem outageProb_eq_cdf_of_map_eq_withDensity {Ω : Type*} [MeasurableSpace Ω]
    (P : Measure Ω) [IsProbabilityMeasure P] {Z : Ω → ℝ} (hZ : AEMeasurable Z P)
    (hZ_nonneg : ∀ᵐ ω ∂P, 0 ≤ Z ω) {γBar R : ℝ} (hγ : 0 < γBar)
    {f : ℝ → ℝ≥0∞} (hf : P.map Z = volume.withDensity f) :
    outageProb P Z γBar R = cdf (P.map Z) (outageThreshold R γBar) := by
  refine outageProb_eq_cdf P hZ hZ_nonneg hγ ?_
  have hpre : {ω | Z ω = outageThreshold R γBar} = Z ⁻¹' {outageThreshold R γBar} := rfl
  rw [hpre, ← Measure.map_apply_of_aemeasurable hZ (measurableSet_singleton _), hf]
  exact withDensity_absolutelyContinuous volume f (measure_singleton _)

/-- Outage probability is monotone increasing in the target rate $R$. -/
theorem outageProb_mono_rate {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (Z : Ω → ℝ) (γBar : ℝ) {R₁ R₂ : ℝ} (hR : R₁ ≤ R₂) :
    outageProb P Z γBar R₁ ≤ outageProb P Z γBar R₂ := by
  simp only [outageProb_def]
  exact measureReal_mono (fun ω (hω : Real.logb 2 (1 + γBar * (Z ω) ^ 2) < R₁) ↦ hω.trans_le hR)

/-- For nonnegative SNR parameters $\gamma_1 \le \gamma_2$, outage probability is antitone in
$\overline{\gamma}$. -/
theorem outageProb_anti_snr {Ω : Type*} [MeasurableSpace Ω] (P : Measure Ω)
    [IsFiniteMeasure P] (Z : Ω → ℝ) (R : ℝ) {γ₁ γ₂ : ℝ} (hγ₁ : 0 ≤ γ₁) (hγ : γ₁ ≤ γ₂) :
    outageProb P Z γ₂ R ≤ outageProb P Z γ₁ R := by
  simp only [outageProb_def]
  refine measureReal_mono fun ω (hω : Real.logb 2 (1 + γ₂ * (Z ω) ^ 2) < R) ↦ ?_
  have hpos : 0 < 1 + γ₁ * (Z ω) ^ 2 := by positivity
  exact (Real.logb_le_logb_of_le one_lt_two hpos (by gcongr)).trans_lt hω

/-! ### Nakagami-m Mixture Distribution -/

/-- Probability density function of a $Q$-component Nakagami-$m$ mixture with weights $\alpha$,
shape parameters $m$, and mean powers $\Omega$. -/
def nakagamiMixturePDF (Q : ℕ) (α m Ω : Fin Q → ℝ) (r : ℝ) : ℝ :=
  ∑ i : Fin Q, α i * TauCeti.Probability.nakagamiPDFReal (m i) (Ω i) r

/-- Unfolding lemma for `nakagamiMixturePDF`. -/
theorem nakagamiMixturePDF_def (Q : ℕ) (α m Ω : Fin Q → ℝ) (r : ℝ) :
    nakagamiMixturePDF Q α m Ω r =
      ∑ i : Fin Q, α i * TauCeti.Probability.nakagamiPDFReal (m i) (Ω i) r := by rfl

/-- The Nakagami-$m$ mixture PDF is nonnegative whenever all mixture weights are nonnegative. -/
theorem nakagamiMixturePDF_nonneg {Q : ℕ} {α : Fin Q → ℝ} (hα : ∀ i, 0 ≤ α i)
    (m Ω : Fin Q → ℝ) (r : ℝ) : 0 ≤ nakagamiMixturePDF Q α m Ω r :=
  Finset.sum_nonneg fun i _ ↦
    mul_nonneg (hα i) (TauCeti.Probability.nakagamiPDFReal_nonneg (m i) (Ω i) r)

/-- The Nakagami-$m$ mixture PDF vanishes on the nonpositive half-line. -/
theorem nakagamiMixturePDF_of_nonpos (Q : ℕ) (α m Ω : Fin Q → ℝ) {r : ℝ} (hr : r ≤ 0) :
    nakagamiMixturePDF Q α m Ω r = 0 := by
  simp [nakagamiMixturePDF_def, TauCeti.Probability.nakagamiPDFReal_of_nonpos hr]

/-- The Nakagami-$m$ mixture PDF is Borel measurable in its real argument. -/
@[fun_prop]
theorem measurable_nakagamiMixturePDF (Q : ℕ) (α m Ω : Fin Q → ℝ) :
    Measurable (nakagamiMixturePDF Q α m Ω) := by
  unfold nakagamiMixturePDF
  exact Finset.measurable_sum _ fun i _ ↦
    measurable_const.mul (TauCeti.Probability.measurable_nakagamiPDFReal (m i) (Ω i))

/-- Explicit closed-form expression for the Nakagami-$m$ mixture PDF at $r > 0$ and positive
parameters $m_i > 0$, $\Omega_i > 0$. -/
theorem nakagamiMixturePDF_of_pos {Q : ℕ} (α : Fin Q → ℝ) {m Ω : Fin Q → ℝ}
    (hmΩ : ∀ i, 0 < m i ∧ 0 < Ω i) {r : ℝ} (hr : 0 < r) :
    nakagamiMixturePDF Q α m Ω r =
      ∑ i : Fin Q, α i * ((m i) ^ (m i) * r ^ (2 * m i) *
        Real.exp (-(m i * r ^ 2 / Ω i)) /
        ((2 : ℝ)⁻¹ * Real.Gamma (m i) * (Ω i) ^ (m i) * r)) := by
  rw [nakagamiMixturePDF_def]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  obtain ⟨hm, hΩ⟩ := hmΩ i
  rw [TauCeti.Probability.nakagamiPDFReal_of_pos hm hΩ hr]; congr 1
  have hΓ : Real.Gamma (m i) ≠ 0 := (Real.Gamma_pos_of_pos hm).ne'
  have hΩpow : (Ω i) ^ (m i) ≠ 0 := (Real.rpow_pos_of_pos hΩ (m i)).ne'
  have hr_ne : r ≠ 0 := hr.ne'
  rw [Real.div_rpow hm.le hΩ.le, Real.rpow_sub hr (2 * m i) 1, Real.rpow_one,
    show -(m i / Ω i * r ^ 2) = -(m i * r ^ 2 / Ω i) by ring]
  field_simp

/-- The Nakagami-$m$ mixture PDF integrates to $1$ on $\mathbb{R}$ when the weights sum to $1$
and all component parameters are positive. -/
theorem integral_nakagamiMixturePDF {Q : ℕ} {α m Ω : Fin Q → ℝ}
    (hα : ∑ i : Fin Q, α i = 1) (hmΩ : ∀ i, 0 < m i ∧ 0 < Ω i) :
    ∫ r, nakagamiMixturePDF Q α m Ω r = 1 := by
  unfold nakagamiMixturePDF
  have hint : ∀ i ∈ (Finset.univ : Finset (Fin Q)),
      Integrable (fun r ↦ α i * TauCeti.Probability.nakagamiPDFReal (m i) (Ω i) r) volume := by
    intro i _; obtain ⟨hm, hΩ⟩ := hmΩ i
    let _ := TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure hm hΩ
    have hdens : TauCeti.Probability.nakagamiMeasure (m i) (Ω i) = volume.withDensity
        (fun x ↦ ENNReal.ofReal (TauCeti.Probability.nakagamiPDFReal (m i) (Ω i) x)) := by
      rw [TauCeti.Probability.nakagamiMeasure_eq_withDensity]
      congr 1; ext x; exact TauCeti.Probability.nakagamiPDF_eq_ofReal (m i) (Ω i) x
    exact (TauCeti.Probability.integrable_of_eq_withDensity hdens
      (TauCeti.Probability.measurable_nakagamiPDFReal (m i) (Ω i)).aemeasurable
      (Filter.Eventually.of_forall
        (TauCeti.Probability.nakagamiPDFReal_nonneg (m i) (Ω i)))).const_mul (α i)
  rw [integral_finsetSum _ hint]
  simp_rw [integral_const_mul,
    fun i ↦ TauCeti.Probability.integral_nakagamiPDFReal (hmΩ i).1 (hmΩ i).2, mul_one]
  exact hα

/-- Probability measure of a $Q$-component Nakagami-$m$ mixture with simplex weights $\alpha$,
shape parameters $m$, and mean powers $\Omega$. -/
def nakagamiMixtureMeasure (Q : ℕ) (α : StdSimplex NNReal (Fin Q))
    (m Ω : Fin Q → ℝ) : Measure ℝ :=
  TauCeti.Probability.finiteMixtureMeasure α
    (fun i ↦ TauCeti.Probability.nakagamiMeasure (m i) (Ω i))

/-- Unfolding lemma for `nakagamiMixtureMeasure`. -/
theorem nakagamiMixtureMeasure_def (Q : ℕ) (α : StdSimplex NNReal (Fin Q))
    (m Ω : Fin Q → ℝ) :
    nakagamiMixtureMeasure Q α m Ω =
      TauCeti.Probability.finiteMixtureMeasure α
        (fun i ↦ TauCeti.Probability.nakagamiMeasure (m i) (Ω i)) := by rfl

/-- When all component shapes and mean powers are positive, the Nakagami-$m$ mixture measure is a
probability measure. -/
theorem isProbabilityMeasure_nakagamiMixtureMeasure (Q : ℕ)
    (α : StdSimplex NNReal (Fin Q)) (m Ω : Fin Q → ℝ)
    (hmΩ : ∀ i, 0 < m i ∧ 0 < Ω i) :
    IsProbabilityMeasure (nakagamiMixtureMeasure Q α m Ω) := by
  let _ : ∀ i : Fin Q,
      IsProbabilityMeasure (TauCeti.Probability.nakagamiMeasure (m i) (Ω i)) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure (hmΩ i).1 (hmΩ i).2
  exact TauCeti.Probability.isProbabilityMeasure_finiteMixtureMeasure

/-- The Nakagami-$m$ mixture measure has Lebesgue density `nakagamiMixturePDF`. -/
theorem nakagamiMixtureMeasure_eq_withDensity (Q : ℕ) (α : StdSimplex NNReal (Fin Q))
    (m Ω : Fin Q → ℝ) :
    nakagamiMixtureMeasure Q α m Ω =
      volume.withDensity
        (fun r ↦ ENNReal.ofReal (nakagamiMixturePDF Q (fun i ↦ (α.weights i : ℝ)) m Ω r)) := by
  ext s hs
  rw [nakagamiMixtureMeasure_def, TauCeti.Probability.finiteMixtureMeasure_def,
    _root_.sum_apply, withDensity_apply _ hs]
  simp_rw [_root_.smul_apply, smul_eq_mul,
    TauCeti.Probability.nakagamiMeasure_eq_withDensity, withDensity_apply _ hs,
    ← lintegral_const_mul _ (TauCeti.Probability.measurable_nakagamiPDF _ _)]
  rw [← lintegral_finsetSum _ fun i _ ↦
    (TauCeti.Probability.measurable_nakagamiPDF (m i) (Ω i)).const_mul _]
  refine setLIntegral_congr_fun hs fun r _ ↦ ?_
  rw [nakagamiMixturePDF_def,
    ENNReal.ofReal_sum_of_nonneg fun i _ ↦ mul_nonneg (NNReal.coe_nonneg _)
      (TauCeti.Probability.nakagamiPDFReal_nonneg (m i) (Ω i) r)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [TauCeti.Probability.nakagamiPDF_eq_ofReal,
    ENNReal.ofReal_mul (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal]

/-- A random variable distributed according to a Nakagami-$m$ mixture is strictly positive
almost surely. -/
theorem ae_pos_nakagamiMixtureMeasure (Q : ℕ) (α : StdSimplex NNReal (Fin Q))
    (m Ω : Fin Q → ℝ) :
    ∀ᵐ r ∂nakagamiMixtureMeasure Q α m Ω, 0 < r := by
  rw [ae_iff, nakagamiMixtureMeasure_def, TauCeti.Probability.finiteMixtureMeasure_def,
    _root_.sum_apply]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [_root_.smul_apply, smul_eq_mul,
    ae_iff.mp (TauCeti.Probability.ae_pos_nakagamiMeasure (m i) (Ω i)), mul_zero]

/-- Cumulative distribution function of a Nakagami-$m$ mixture on $x \ge 0$ in terms of the
regularized lower incomplete Gamma function. -/
theorem cdf_nakagamiMixtureMeasure (Q : ℕ) (α : StdSimplex NNReal (Fin Q))
    (m Ω : Fin Q → ℝ) (hmΩ : ∀ i, 0 < m i ∧ 0 < Ω i) {x : ℝ} (hx : 0 ≤ x) :
    cdf (nakagamiMixtureMeasure Q α m Ω) x =
      ∑ i : Fin Q, (α.weights i : ℝ) * TauCeti.regularizedGamma (m i) (m i / Ω i * x ^ 2) := by
  let _ := isProbabilityMeasure_nakagamiMixtureMeasure Q α m Ω hmΩ
  let _ : ∀ i : Fin Q,
      IsProbabilityMeasure (TauCeti.Probability.nakagamiMeasure (m i) (Ω i)) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure (hmΩ i).1 (hmΩ i).2
  rw [cdf_eq_real, measureReal_def, nakagamiMixtureMeasure_def,
    TauCeti.Probability.finiteMixtureMeasure_def, _root_.sum_apply]
  simp_rw [_root_.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def, ← cdf_eq_real,
    TauCeti.Probability.cdf_nakagamiMeasure_eq (hmΩ i).1 (hmΩ i).2 x, ite_eq_right (not_lt.mpr hx)]

/-- Cumulative distribution function of a Nakagami-$m$ mixture on $x \ge 0$ in complementary
upper incomplete Gamma form. -/
theorem cdf_nakagamiMixtureMeasure_eq_one_sub (Q : ℕ) (α : StdSimplex NNReal (Fin Q))
    (m Ω : Fin Q → ℝ) (hmΩ : ∀ i, 0 < m i ∧ 0 < Ω i) {x : ℝ} (hx : 0 ≤ x) :
    cdf (nakagamiMixtureMeasure Q α m Ω) x =
      1 - ∑ i : Fin Q, (α.weights i : ℝ) *
        (Real.upperIncompleteGamma (m i) (m i / Ω i * x ^ 2) / Real.Gamma (m i)) := by
  rw [cdf_nakagamiMixtureMeasure Q α m Ω hmΩ hx]
  have hsum : ∑ i : Fin Q, (α.weights i : ℝ) = 1 := by exact_mod_cast α.total_of_fintype
  have hcomp : ∀ i : Fin Q, TauCeti.regularizedGamma (m i) (m i / Ω i * x ^ 2) =
      1 - Real.upperIncompleteGamma (m i) (m i / Ω i * x ^ 2) / Real.Gamma (m i) := fun i ↦ by
    rw [← Real.regularizedUpperGamma_of_pos_left (hmΩ i).1,
      Real.regularizedUpperGamma_eq_one_sub (hmΩ i).1]; ring
  simp_rw [hcomp, mul_sub, mul_one, Finset.sum_sub_distrib, hsum]

/-- The cumulative distribution function of a Nakagami-$m$ mixture vanishes for $x < 0$. -/
theorem cdf_nakagamiMixtureMeasure_of_neg (Q : ℕ) (α : StdSimplex NNReal (Fin Q))
    (m Ω : Fin Q → ℝ) (hmΩ : ∀ i, 0 < m i ∧ 0 < Ω i) {x : ℝ} (hx : x < 0) :
    cdf (nakagamiMixtureMeasure Q α m Ω) x = 0 := by
  let _ := isProbabilityMeasure_nakagamiMixtureMeasure Q α m Ω hmΩ
  let _ : ∀ i : Fin Q,
      IsProbabilityMeasure (TauCeti.Probability.nakagamiMeasure (m i) (Ω i)) :=
    fun i ↦ TauCeti.Probability.isProbabilityMeasure_nakagamiMeasure (hmΩ i).1 (hmΩ i).2
  rw [cdf_eq_real, measureReal_def, nakagamiMixtureMeasure_def,
    TauCeti.Probability.finiteMixtureMeasure_def, _root_.sum_apply]
  simp_rw [_root_.smul_apply, smul_eq_mul]
  rw [ENNReal.toReal_sum fun i _ ↦ ENNReal.mul_ne_top ENNReal.coe_ne_top (measure_ne_top _ _)]
  refine Finset.sum_eq_zero fun i _ ↦ ?_
  rw [ENNReal.toReal_mul, ENNReal.coe_toReal, ← measureReal_def, ← cdf_eq_real,
    TauCeti.Probability.cdf_nakagamiMeasure_eq (hmΩ i).1 (hmΩ i).2 x, ite_eq_left hx, mul_zero]

/-- Natural-power moments of a Nakagami-$m$ mixture with positive parameters. -/
theorem integral_pow_nakagamiMixtureMeasure (Q : ℕ) (α : StdSimplex NNReal (Fin Q))
    (m Ω : Fin Q → ℝ) (hmΩ : ∀ i, 0 < m i ∧ 0 < Ω i) (n : ℕ) :
    ∫ x, x ^ n ∂nakagamiMixtureMeasure Q α m Ω =
      ∑ i : Fin Q, (α.weights i : ℝ) *
        ((Ω i / m i) ^ ((n : ℝ) / 2) * Real.Gamma (m i + (n : ℝ) / 2) / Real.Gamma (m i)) := by
  rw [nakagamiMixtureMeasure_def, TauCeti.Probability.integral_finiteMixtureMeasure]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_mul, TauCeti.Probability.integral_pow_nakagamiMeasure (hmΩ i).1 (hmΩ i).2 n]
  · rw [TauCeti.Probability.integrable_finiteMixtureMeasure_iff]
    exact fun i _ ↦ TauCeti.Probability.integrable_pow_nakagamiMeasure (m i) (Ω i) n

/-- The second moment of a Nakagami-$m$ mixture is the weight-averaged mean power
$\sum_i \alpha_i \Omega_i$. -/
theorem integral_sq_nakagamiMixtureMeasure (Q : ℕ) (α : StdSimplex NNReal (Fin Q))
    (m Ω : Fin Q → ℝ) (hmΩ : ∀ i, 0 < m i ∧ 0 < Ω i) :
    ∫ x, x ^ 2 ∂nakagamiMixtureMeasure Q α m Ω =
      ∑ i : Fin Q, (α.weights i : ℝ) * Ω i := by
  rw [nakagamiMixtureMeasure_def, TauCeti.Probability.integral_finiteMixtureMeasure]
  · refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [smul_eq_mul, TauCeti.Probability.integral_sq_nakagamiMeasure (hmΩ i).1 (hmΩ i).2]
  · rw [TauCeti.Probability.integrable_finiteMixtureMeasure_iff]
    exact fun i _ ↦ TauCeti.Probability.integrable_pow_nakagamiMeasure (m i) (Ω i) 2

/-! ### Outage Probability under Nakagami-m Mixture & Disproof of Unweighted Formula -/

/-- The unweighted sum expression
$1 - \sum_{i=1}^Q \Gamma(m_i, m_i(2^{R_{\mathrm{th}}}-1)/(\Omega_i \overline{\gamma}))/\Gamma(m_i)$
written in the source paper's outage probability formula. -/
def paperEq11Expr (Q : ℕ) (m Ω : Fin Q → ℝ) (R_th γBar : ℝ) : ℝ :=
  1 - ∑ i : Fin Q,
    Real.upperIncompleteGamma (m i) (m i * (2 ^ R_th - 1) / (Ω i * γBar)) / Real.Gamma (m i)

/-- Unfolding lemma for `paperEq11Expr`. -/
theorem paperEq11Expr_def (Q : ℕ) (m Ω : Fin Q → ℝ) (R_th γBar : ℝ) :
    paperEq11Expr Q m Ω R_th γBar =
      1 - ∑ i : Fin Q,
        Real.upperIncompleteGamma (m i) (m i * (2 ^ R_th - 1) / (Ω i * γBar)) /
          Real.Gamma (m i) := by rfl

/-- The repaired mixture-weighted outage probability expression
$1 - \sum_{i=1}^Q \alpha_i \Gamma(m_i, m_i(2^{R_{\mathrm{th}}}-1)/(\Omega_i \overline{\gamma})) /
\Gamma(m_i)$. -/
def repairedOutageProbExpr (Q : ℕ) (α m Ω : Fin Q → ℝ) (R_th γBar : ℝ) : ℝ :=
  1 - ∑ i : Fin Q,
    α i * (Real.upperIncompleteGamma (m i) (m i * (2 ^ R_th - 1) / (Ω i * γBar)) /
      Real.Gamma (m i))

/-- Unfolding lemma for `repairedOutageProbExpr`. -/
theorem repairedOutageProbExpr_def (Q : ℕ) (α m Ω : Fin Q → ℝ) (R_th γBar : ℝ) :
    repairedOutageProbExpr Q α m Ω R_th γBar =
      1 - ∑ i : Fin Q,
        α i * (Real.upperIncompleteGamma (m i) (m i * (2 ^ R_th - 1) / (Ω i * γBar)) /
          Real.Gamma (m i)) := by rfl

/-- Repaired outage probability formula: if $Z$ has a $Q$-component Nakagami-$m$ mixture law
with positive parameters $m_i > 0, \Omega_i > 0$, and $R_{\mathrm{th}} \ge 0$,
$\overline{\gamma} > 0$, then the outage probability equals `repairedOutageProbExpr`. -/
theorem proposition1_repaired {Ω_space : Type*} [MeasurableSpace Ω_space]
    {P : Measure Ω_space} {Z : Ω_space → ℝ} {Q : ℕ}
    {α : StdSimplex NNReal (Fin Q)} {m Ω : Fin Q → ℝ} {R_th γBar : ℝ}
    (hR : 0 ≤ R_th) (hγ : 0 < γBar) (hmΩ : ∀ i, 0 < m i ∧ 0 < Ω i)
    (hZ : HasLaw Z (nakagamiMixtureMeasure Q α m Ω) P) :
    outageProb P Z γBar R_th =
      repairedOutageProbExpr Q (fun i ↦ (α.weights i : ℝ)) m Ω R_th γBar := by
  let _ := isProbabilityMeasure_nakagamiMixtureMeasure Q α m Ω hmΩ
  let _ := hZ.isProbabilityMeasure
  have hZ_nonneg : ∀ᵐ ω ∂P, 0 ≤ Z ω := by
    have hpos : ∀ᵐ ω ∂P, 0 < Z ω := by
      rw [ae_iff]
      have hpre : {ω | ¬ 0 < Z ω} = Z ⁻¹' (Ioi (0 : ℝ))ᶜ := rfl
      rw [hpre, ← Measure.map_apply_of_aemeasurable hZ.aemeasurable measurableSet_Ioi.compl,
        hZ.map_eq]
      exact ae_iff.mp (ae_pos_nakagamiMixtureMeasure Q α m Ω)
    exact hpos.mono fun _ h ↦ h.le
  have hdens : P.map Z = volume.withDensity
      (fun r ↦ ENNReal.ofReal (nakagamiMixturePDF Q (fun i ↦ (α.weights i : ℝ)) m Ω r)) :=
    hZ.map_eq.trans (nakagamiMixtureMeasure_eq_withDensity Q α m Ω)
  rw [outageProb_eq_cdf_of_map_eq_withDensity P hZ.aemeasurable hZ_nonneg hγ hdens, hZ.map_eq,
    cdf_nakagamiMixtureMeasure_eq_one_sub Q α m Ω hmΩ (outageThreshold_nonneg R_th γBar),
    repairedOutageProbExpr_def]
  congr 1; refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [outageThreshold_sq hR hγ, div_mul_div_comm]

/-- For a single-component mixture ($Q = 1$, $\alpha = 1$), the unweighted expression
`paperEq11Expr` coincides with `repairedOutageProbExpr`. -/
theorem paperEq11Expr_eq_repaired_of_one (m Ω : Fin 1 → ℝ) (R_th γBar : ℝ) :
    paperEq11Expr 1 m Ω R_th γBar =
      repairedOutageProbExpr 1 (fun _ ↦ 1) m Ω R_th γBar := by
  simp [paperEq11Expr_def, repairedOutageProbExpr_def]

/-- For any simplex weight vector on `Fin 1`, `paperEq11Expr` coincides with
`repairedOutageProbExpr`. -/
theorem paperEq11Expr_eq_repaired_of_simplex_one (α : StdSimplex NNReal (Fin 1))
    (m Ω : Fin 1 → ℝ) (R_th γBar : ℝ) :
    paperEq11Expr 1 m Ω R_th γBar =
      repairedOutageProbExpr 1 (fun i ↦ (α.weights i : ℝ)) m Ω R_th γBar := by
  have h0 : (α.weights 0 : ℝ) = 1 := by simp [StdSimplex.weights_apply_eq_one α 0]
  rw [paperEq11Expr_def, repairedOutageProbExpr_def, Fin.sum_univ_one, Fin.sum_univ_one,
    h0, one_mul]

/-- Uniform two-component probability vector $(1/2, 1/2)$ on `Fin 2`. -/
def uniformSimplexTwo : StdSimplex NNReal (Fin 2) where
  weights := Finsupp.equivFunOnFinite.symm (fun _ ↦ (1 / 2 : NNReal))
  nonneg _ := bot_le
  total := by
    rw [Finsupp.sum_fintype _ _ (by simp)]
    simp only [Finsupp.coe_equivFunOnFinite_symm, Fin.sum_univ_two]; ext; norm_num

/-- Each coordinate of `uniformSimplexTwo` has real value $1 / 2$. -/
@[simp]
theorem uniformSimplexTwo_apply (i : Fin 2) :
    (uniformSimplexTwo.weights i : ℝ) = 1 / 2 := by
  unfold uniformSimplexTwo; simp

/-- Evaluation of the unweighted expression `paperEq11Expr` at $Q = 2$, $m = (1, 1)$,
$\Omega = (1, 1)$, $R_{\mathrm{th}} = 1$, $\overline{\gamma} = 10$. -/
theorem paperEq11Expr_counterexample_eval :
    paperEq11Expr 2 (fun _ ↦ 1) (fun _ ↦ 1) 1 10 = 1 - 2 * Real.exp (-(1 / 10)) := by
  rw [paperEq11Expr_def, Fin.sum_univ_two,
    show (1 : ℝ) * ((2 : ℝ) ^ (1 : ℝ) - 1) / (1 * 10) = 1 / 10 by rw [Real.rpow_one]; norm_num,
    Real.upperIncompleteGamma_one_left (by norm_num), Real.Gamma_one]
  ring

/-- The unweighted expression `paperEq11Expr` is strictly negative at $Q = 2$, $m = (1, 1)$,
$\Omega = (1, 1)$, $R_{\mathrm{th}} = 1$, $\overline{\gamma} = 10$. -/
theorem paperEq11Expr_counterexample_neg :
    paperEq11Expr 2 (fun _ ↦ 1) (fun _ ↦ 1) 1 10 < 0 := by
  rw [paperEq11Expr_counterexample_eval]
  linarith [Real.add_one_lt_exp (by norm_num : -(1 / 10 : ℝ) ≠ 0)]

/-- Evaluation of the repaired weighted expression `repairedOutageProbExpr` at $Q = 2$,
$\alpha = (1/2, 1/2)$, $m = (1, 1)$, $\Omega = (1, 1)$, $R_{\mathrm{th}} = 1$,
$\overline{\gamma} = 10$. -/
theorem repairedOutageProbExpr_counterexample_eval :
    repairedOutageProbExpr 2 (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 1) 1 10 =
      1 - Real.exp (-(1 / 10)) := by
  rw [repairedOutageProbExpr_def, Fin.sum_univ_two,
    show (1 : ℝ) * ((2 : ℝ) ^ (1 : ℝ) - 1) / (1 * 10) = 1 / 10 by rw [Real.rpow_one]; norm_num,
    Real.upperIncompleteGamma_one_left (by norm_num), Real.Gamma_one]
  ring

/-- The repaired weighted expression `repairedOutageProbExpr` is strictly positive at $Q = 2$,
$\alpha = (1/2, 1/2)$, $m = (1, 1)$, $\Omega = (1, 1)$, $R_{\mathrm{th}} = 1$,
$\overline{\gamma} = 10$. -/
theorem repairedOutageProbExpr_counterexample_pos :
    0 < repairedOutageProbExpr 2 (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 1) 1 10 := by
  rw [repairedOutageProbExpr_counterexample_eval]
  linarith [Real.exp_lt_one_iff.mpr (by norm_num : -(1 / 10 : ℝ) < 0)]

/-- Disproof of the unweighted outage probability expression for $Q \ge 2$: for a balanced
two-component Rayleigh ($m = (1, 1)$) mixture with unit mean powers $\Omega = (1, 1)$, rate
$R_{\mathrm{th}} = 1$, and average SNR $\overline{\gamma} = 10$, the unweighted sum is negative
while the true outage probability is strictly positive. -/
theorem paperEq11Expr_counterexample :
    paperEq11Expr 2 (fun _ ↦ 1) (fun _ ↦ 1) 1 10 ≠
      outageProb (nakagamiMixtureMeasure 2 uniformSimplexTwo (fun _ ↦ 1) (fun _ ↦ 1)) id 10 1 := by
  have hlaw : HasLaw id
      (nakagamiMixtureMeasure 2 uniformSimplexTwo (fun _ ↦ 1) (fun _ ↦ 1))
      (nakagamiMixtureMeasure 2 uniformSimplexTwo (fun _ ↦ 1) (fun _ ↦ 1)) :=
    ⟨aemeasurable_id, Measure.map_id⟩
  rw [proposition1_repaired zero_le_one (by norm_num) (fun _ ↦ ⟨zero_lt_one, zero_lt_one⟩) hlaw,
    show (fun i : Fin 2 ↦ (uniformSimplexTwo.weights i : ℝ)) = fun _ ↦ 1 / 2 from
      funext uniformSimplexTwo_apply]
  linarith [paperEq11Expr_counterexample_neg, repairedOutageProbExpr_counterexample_pos]

/-! ### EM-Based Unsupervised Clustering -/

/-- Expectation step (E-step) membership coefficient $\tau_{ij}$ for component
$i \in \mathrm{Fin}\; Q$ and training sample $j \in \mathrm{Fin}\; T_{\mathrm{sp}}$ under a
$Q$-component Nakagami-$m$ mixture model. -/
def emEStep (Q T_sp : ℕ) (α m Ω : Fin Q → ℝ) (samples : Fin T_sp → ℝ)
    (i : Fin Q) (j : Fin T_sp) : ℝ :=
  (α i * TauCeti.Probability.nakagamiPDFReal (m i) (Ω i) (samples j)) /
    ∑ l : Fin Q, α l * TauCeti.Probability.nakagamiPDFReal (m l) (Ω l) (samples j)

/-- Unfolding lemma for `emEStep`. -/
theorem emEStep_def (Q T_sp : ℕ) (α m Ω : Fin Q → ℝ) (samples : Fin T_sp → ℝ)
    (i : Fin Q) (j : Fin T_sp) :
    emEStep Q T_sp α m Ω samples i j =
      (α i * TauCeti.Probability.nakagamiPDFReal (m i) (Ω i) (samples j)) /
        ∑ l : Fin Q, α l * TauCeti.Probability.nakagamiPDFReal (m l) (Ω l) (samples j) := by rfl

private lemma emEStep_denom_pos {Q : ℕ} {α m Ω : Fin Q → ℝ} {x : ℝ}
    (hα_pos : ∀ l, 0 < α l) (hα_sum : ∑ l : Fin Q, α l = 1)
    (hmΩ : ∀ l, 0 < m l ∧ 0 < Ω l) (hx : 0 < x) :
    0 < ∑ l : Fin Q, α l * TauCeti.Probability.nakagamiPDFReal (m l) (Ω l) x := by
  have hne : (Finset.univ : Finset (Fin Q)).Nonempty :=
    Finset.univ_nonempty_iff.mpr <| not_isEmpty_iff.mp fun _ ↦ by simp at hα_sum
  exact Finset.sum_pos (fun l _ ↦ mul_pos (hα_pos l)
    ((TauCeti.Probability.nakagamiPDFReal_pos_iff (hmΩ l).1 (hmΩ l).2).mpr hx)) hne

/-- E-step memberships are strictly positive when all weights, shape/spread parameters, and
samples are positive and the weights sum to $1$. -/
theorem emEStep_pos {Q T_sp : ℕ} {α m Ω : Fin Q → ℝ} {samples : Fin T_sp → ℝ}
    (hα_pos : ∀ l, 0 < α l) (hα_sum : ∑ l : Fin Q, α l = 1)
    (hmΩ : ∀ l, 0 < m l ∧ 0 < Ω l) (hsamples : ∀ j, 0 < samples j)
    (i : Fin Q) (j : Fin T_sp) :
    0 < emEStep Q T_sp α m Ω samples i j :=
  div_pos (mul_pos (hα_pos i)
    ((TauCeti.Probability.nakagamiPDFReal_pos_iff (hmΩ i).1 (hmΩ i).2).mpr (hsamples j)))
    (emEStep_denom_pos hα_pos hα_sum hmΩ (hsamples j))

/-- For each sample $j$, the E-step memberships sum to $1$ across the $Q$ components. -/
theorem sum_emEStep_eq_one {Q T_sp : ℕ} {α m Ω : Fin Q → ℝ} {samples : Fin T_sp → ℝ}
    (hα_pos : ∀ l, 0 < α l) (hα_sum : ∑ l : Fin Q, α l = 1)
    (hmΩ : ∀ l, 0 < m l ∧ 0 < Ω l) (hsamples : ∀ j, 0 < samples j)
    (j : Fin T_sp) :
    ∑ i : Fin Q, emEStep Q T_sp α m Ω samples i j = 1 := by
  simp only [emEStep_def, ← Finset.sum_div]
  exact div_self (emEStep_denom_pos hα_pos hα_sum hmΩ (hsamples j)).ne'

/-- Maximization step (M-step) update for the mixture weight $\alpha_i$. -/
def emMStepAlpha (Q T_sp : ℕ) (τ : Fin Q → Fin T_sp → ℝ) (i : Fin Q) : ℝ :=
  (∑ j : Fin T_sp, τ i j) / (T_sp : ℝ)

/-- Unfolding lemma for `emMStepAlpha`. -/
theorem emMStepAlpha_def (Q T_sp : ℕ) (τ : Fin Q → Fin T_sp → ℝ) (i : Fin Q) :
    emMStepAlpha Q T_sp τ i = (∑ j : Fin T_sp, τ i j) / (T_sp : ℝ) := by rfl

/-- The updated mixture weight is strictly positive when $T_{\mathrm{sp}} > 0$ and the
component memberships are strictly positive. -/
theorem emMStepAlpha_pos {Q T_sp : ℕ} (hT : 0 < T_sp) {τ : Fin Q → Fin T_sp → ℝ}
    {i : Fin Q} (hτ_pos : ∀ j, 0 < τ i j) :
    0 < emMStepAlpha Q T_sp τ i :=
  div_pos (Finset.sum_pos (fun j _ ↦ hτ_pos j)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hT))) (Nat.cast_pos.mpr hT)

/-- When $T_{\mathrm{sp}} > 0$ and each sample's memberships sum to $1$, the updated mixture
weights sum to $1$. -/
theorem sum_emMStepAlpha_eq_one {Q T_sp : ℕ} (hT : 0 < T_sp)
    {τ : Fin Q → Fin T_sp → ℝ} (hτ_sum : ∀ j, ∑ i : Fin Q, τ i j = 1) :
    ∑ i : Fin Q, emMStepAlpha Q T_sp τ i = 1 := by
  simp only [emMStepAlpha_def, ← Finset.sum_div]
  rw [Finset.sum_comm]
  simp_rw [hτ_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  exact div_self (Nat.cast_ne_zero.mpr hT.ne')

private lemma emMStepAlpha_term_le {Q T_sp : ℕ} {i : Fin Q} (hT_pos : (0 : ℝ) < (T_sp : ℝ))
    {τ : Fin Q → Fin T_sp → ℝ} (hτ_nonneg : ∀ j, 0 ≤ τ i j)
    {q_i : ℝ} (hq_pos : 0 < q_i) :
    (∑ j : Fin T_sp, τ i j) * (Real.log q_i - Real.log (emMStepAlpha Q T_sp τ i)) ≤
      (T_sp : ℝ) * q_i - ∑ j : Fin T_sp, τ i j := by
  set N_i : ℝ := ∑ j : Fin T_sp, τ i j
  have hN_nonneg : 0 ≤ N_i := Finset.sum_nonneg fun j _ ↦ hτ_nonneg j
  rcases hN_nonneg.eq_or_lt with hN0 | hN_pos
  · rw [← hN0, zero_mul, sub_zero]; exact mul_nonneg hT_pos.le hq_pos.le
  · have hα_pos : 0 < emMStepAlpha Q T_sp τ i := div_pos hN_pos hT_pos
    have hlog := Real.log_le_sub_one_of_pos (div_pos hq_pos hα_pos)
    rw [Real.log_div hq_pos.ne' hα_pos.ne'] at hlog
    refine (mul_le_mul_of_nonneg_left hlog hN_pos.le).trans_eq ?_
    rw [emMStepAlpha_def]
    have hN_ne : N_i ≠ 0 := hN_pos.ne'; have hT_ne : (T_sp : ℝ) ≠ 0 := hT_pos.ne'
    change N_i * (q_i / (N_i / (T_sp : ℝ)) - 1) = (T_sp : ℝ) * q_i - N_i; field_simp

/-- Global M-step optimality for mixture weights: `emMStepAlpha` globally maximizes the expected
complete-data log-weight objective $\sum_i N_i \log q_i$ over all positive simplex vectors $q$,
where $N_i = \sum_j \tau_{ij}$. -/
theorem emMStepAlpha_global_max {Q T_sp : ℕ} (hT : 0 < T_sp)
    {τ : Fin Q → Fin T_sp → ℝ} (hτ_nonneg : ∀ i j, 0 ≤ τ i j)
    (hτ_sum : ∀ j, ∑ i : Fin Q, τ i j = 1) {q : Fin Q → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hq_sum : ∑ i : Fin Q, q i = 1) :
    ∑ i : Fin Q, (∑ j : Fin T_sp, τ i j) * Real.log (q i) ≤
      ∑ i : Fin Q, (∑ j : Fin T_sp, τ i j) * Real.log (emMStepAlpha Q T_sp τ i) := by
  have hN_sum : ∑ i : Fin Q, ∑ j : Fin T_sp, τ i j = (T_sp : ℝ) := by
    rw [Finset.sum_comm]
    simp_rw [hτ_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hle := Finset.sum_le_sum fun i (_ : i ∈ Finset.univ) ↦
    emMStepAlpha_term_le (Nat.cast_pos.mpr hT) (hτ_nonneg i) (hq_pos i)
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, hq_sum, hN_sum, mul_one,
    sub_self] at hle
  linarith

/-- Uniqueness of the M-step mixture-weight maximizer when all memberships are strictly positive:
equality holds in `emMStepAlpha_global_max` if and only if
$q = \mathrm{emMStepAlpha}\; Q\; T_{\mathrm{sp}}\; \tau$. -/
theorem emMStepAlpha_global_max_iff {Q T_sp : ℕ} (hT : 0 < T_sp)
    {τ : Fin Q → Fin T_sp → ℝ} (hτ_pos : ∀ i j, 0 < τ i j)
    (hτ_sum : ∀ j, ∑ i : Fin Q, τ i j = 1) {q : Fin Q → ℝ} (hq_pos : ∀ i, 0 < q i)
    (hq_sum : ∑ i : Fin Q, q i = 1) :
    (∑ i : Fin Q, (∑ j : Fin T_sp, τ i j) * Real.log (q i) =
      ∑ i : Fin Q, (∑ j : Fin T_sp, τ i j) * Real.log (emMStepAlpha Q T_sp τ i)) ↔
      q = emMStepAlpha Q T_sp τ := by
  refine ⟨fun heq ↦ ?_, fun hq ↦ by rw [hq]⟩
  by_contra hne
  obtain ⟨i₀, hi₀⟩ : ∃ i : Fin Q, q i ≠ emMStepAlpha Q T_sp τ i :=
    not_forall.mp fun hall ↦ hne (funext hall)
  have hT_pos : (0 : ℝ) < (T_sp : ℝ) := Nat.cast_pos.mpr hT
  have hN_sum : ∑ i : Fin Q, ∑ j : Fin T_sp, τ i j = (T_sp : ℝ) := by
    rw [Finset.sum_comm]
    simp_rw [hτ_sum, Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, mul_one]
  have hlt : ∑ i : Fin Q, (∑ j : Fin T_sp, τ i j) *
        (Real.log (q i) - Real.log (emMStepAlpha Q T_sp τ i)) <
        ∑ i : Fin Q, ((T_sp : ℝ) * q i - ∑ j : Fin T_sp, τ i j) := by
    refine Finset.sum_lt_sum
      (fun i _ ↦ emMStepAlpha_term_le hT_pos (fun j ↦ (hτ_pos i j).le) (hq_pos i))
      ⟨i₀, Finset.mem_univ i₀, ?_⟩
    have hN_pos : 0 < ∑ j : Fin T_sp, τ i₀ j := Finset.sum_pos (fun j _ ↦ hτ_pos i₀ j)
      (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hT))
    have hα_pos : 0 < emMStepAlpha Q T_sp τ i₀ := emMStepAlpha_pos hT (hτ_pos i₀)
    have hlog := Real.log_lt_sub_one_of_pos (div_pos (hq_pos i₀) hα_pos)
      (by rwa [ne_eq, div_eq_one_iff_eq hα_pos.ne'])
    rw [Real.log_div (hq_pos i₀).ne' hα_pos.ne'] at hlog
    refine (mul_lt_mul_of_pos_left hlog hN_pos).trans_eq ?_
    rw [emMStepAlpha_def]; set N₀ : ℝ := ∑ j : Fin T_sp, τ i₀ j
    have hN₀_ne : N₀ ≠ 0 := hN_pos.ne'; have hT_ne : (T_sp : ℝ) ≠ 0 := hT_pos.ne'; field_simp
  simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.mul_sum, hq_sum, hN_sum, mul_one, heq,
    sub_self] at hlt
  exact lt_irrefl 0 hlt

/-- Maximization step (M-step) update for the component mean power $\Omega_i$. -/
def emMStepOmega (Q T_sp : ℕ) (τ : Fin Q → Fin T_sp → ℝ)
    (samples : Fin T_sp → ℝ) (i : Fin Q) : ℝ :=
  (∑ j : Fin T_sp, τ i j * (samples j) ^ 2) / (∑ j : Fin T_sp, τ i j)

/-- Unfolding lemma for `emMStepOmega`. -/
theorem emMStepOmega_def (Q T_sp : ℕ) (τ : Fin Q → Fin T_sp → ℝ)
    (samples : Fin T_sp → ℝ) (i : Fin Q) :
    emMStepOmega Q T_sp τ samples i =
      (∑ j : Fin T_sp, τ i j * (samples j) ^ 2) / (∑ j : Fin T_sp, τ i j) := by rfl

/-- The updated mean power is strictly positive when $T_{\mathrm{sp}} > 0$ and all memberships
and sample magnitudes are positive. -/
theorem emMStepOmega_pos {Q T_sp : ℕ} (hT : 0 < T_sp) {τ : Fin Q → Fin T_sp → ℝ}
    {samples : Fin T_sp → ℝ} {i : Fin Q} (hτ_pos : ∀ j, 0 < τ i j)
    (hsamples : ∀ j, 0 < samples j) :
    0 < emMStepOmega Q T_sp τ samples i :=
  have hne : (Finset.univ : Finset (Fin T_sp)).Nonempty :=
    Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hT)
  div_pos (Finset.sum_pos (fun j _ ↦ mul_pos (hτ_pos j) (sq_pos_of_pos (hsamples j))) hne)
    (Finset.sum_pos (fun j _ ↦ hτ_pos j) hne)

private lemma emMStepOmega_obj_sub {Q T_sp : ℕ} {τ : Fin Q → Fin T_sp → ℝ}
    {samples : Fin T_sp → ℝ} {i : Fin Q} (hW : 0 < ∑ j : Fin T_sp, τ i j)
    (hΩ_new : 0 < emMStepOmega Q T_sp τ samples i) {m_i Ω_cand : ℝ} (hΩ : 0 < Ω_cand) :
    (∑ j : Fin T_sp, τ i j *
      (-m_i * Real.log (emMStepOmega Q T_sp τ samples i) -
        m_i * (samples j) ^ 2 / emMStepOmega Q T_sp τ samples i)) -
      (∑ j : Fin T_sp, τ i j * (-m_i * Real.log Ω_cand - m_i * (samples j) ^ 2 / Ω_cand)) =
      m_i * (∑ j : Fin T_sp, τ i j) *
        (emMStepOmega Q T_sp τ samples i / Ω_cand - 1 -
          Real.log (emMStepOmega Q T_sp τ samples i / Ω_cand)) := by
  set W : ℝ := ∑ j : Fin T_sp, τ i j
  set S : ℝ := ∑ j : Fin T_sp, τ i j * (samples j) ^ 2
  set Ω_new : ℝ := emMStepOmega Q T_sp τ samples i
  have hW_ne : W ≠ 0 := hW.ne'; have hΩ_new_ne : Ω_new ≠ 0 := hΩ_new.ne'
  have hΩ_ne : Ω_cand ≠ 0 := hΩ.ne'
  have hS : S = W * Ω_new := by
    dsimp only [Ω_new, S, W]; rw [emMStepOmega_def, mul_div_cancel₀ _ hW_ne]
  have heval : ∀ x : ℝ, (∑ j : Fin T_sp, τ i j * (-m_i * Real.log x - m_i * (samples j) ^ 2 / x)) =
      (-m_i * Real.log x) * W - (m_i / x) * S := fun x ↦ by
    simp_rw [show ∀ j, τ i j * (-m_i * Real.log x - m_i * (samples j) ^ 2 / x) =
      (-m_i * Real.log x) * τ i j - (m_i / x) * (τ i j * (samples j) ^ 2) from fun _ ↦ by ring,
      Finset.sum_sub_distrib, ← Finset.mul_sum]; rfl
  rw [heval Ω_new, heval Ω_cand, hS, Real.log_div hΩ_new_ne hΩ_ne]; field_simp; ring

/-- Global M-step optimality for component mean power: for any $m_i > 0$ and
$\Omega_{\mathrm{cand}} > 0$, `emMStepOmega` globally maximizes the component scale
log-likelihood $\sum_j \tau_{ij}(-m_i \log \Omega - m_i (h^\star_j)^2 / \Omega)$. -/
theorem emMStepOmega_global_max {Q T_sp : ℕ} (hT : 0 < T_sp)
    {τ : Fin Q → Fin T_sp → ℝ} {samples : Fin T_sp → ℝ} {i : Fin Q}
    (hτ_pos : ∀ j, 0 < τ i j) (hsamples : ∀ j, 0 < samples j)
    {m_i Ω_cand : ℝ} (hm : 0 < m_i) (hΩ : 0 < Ω_cand) :
    ∑ j : Fin T_sp, τ i j * (-m_i * Real.log Ω_cand - m_i * (samples j) ^ 2 / Ω_cand) ≤
      ∑ j : Fin T_sp, τ i j *
        (-m_i * Real.log (emMStepOmega Q T_sp τ samples i) -
          m_i * (samples j) ^ 2 / emMStepOmega Q T_sp τ samples i) := by
  have hW : 0 < ∑ j : Fin T_sp, τ i j := Finset.sum_pos (fun j _ ↦ hτ_pos j)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hT))
  have hΩ_new : 0 < emMStepOmega Q T_sp τ samples i := emMStepOmega_pos hT hτ_pos hsamples
  have hnn : 0 ≤ m_i * (∑ j : Fin T_sp, τ i j) *
      (emMStepOmega Q T_sp τ samples i / Ω_cand - 1 -
        Real.log (emMStepOmega Q T_sp τ samples i / Ω_cand)) :=
    mul_nonneg (mul_nonneg hm.le hW.le)
      (sub_nonneg.mpr (Real.log_le_sub_one_of_pos (div_pos hΩ_new hΩ)))
  rw [← emMStepOmega_obj_sub hW hΩ_new hΩ] at hnn; exact sub_nonneg.mp hnn

/-- Uniqueness of the M-step mean-power maximizer: equality holds in `emMStepOmega_global_max`
if and only if $\Omega_{\mathrm{cand}}$ equals the M-step update `emMStepOmega`. -/
theorem emMStepOmega_global_max_iff {Q T_sp : ℕ} (hT : 0 < T_sp)
    {τ : Fin Q → Fin T_sp → ℝ} {samples : Fin T_sp → ℝ} {i : Fin Q}
    (hτ_pos : ∀ j, 0 < τ i j) (hsamples : ∀ j, 0 < samples j)
    {m_i Ω_cand : ℝ} (hm : 0 < m_i) (hΩ : 0 < Ω_cand) :
    (∑ j : Fin T_sp, τ i j * (-m_i * Real.log Ω_cand - m_i * (samples j) ^ 2 / Ω_cand) =
      ∑ j : Fin T_sp, τ i j *
        (-m_i * Real.log (emMStepOmega Q T_sp τ samples i) -
          m_i * (samples j) ^ 2 / emMStepOmega Q T_sp τ samples i)) ↔
      Ω_cand = emMStepOmega Q T_sp τ samples i := by
  refine ⟨fun heq ↦ ?_, fun h ↦ by rw [h]⟩
  by_contra hne
  have hW : 0 < ∑ j : Fin T_sp, τ i j := Finset.sum_pos (fun j _ ↦ hτ_pos j)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hT))
  have hΩ_new : 0 < emMStepOmega Q T_sp τ samples i := emMStepOmega_pos hT hτ_pos hsamples
  have hlog := Real.log_lt_sub_one_of_pos (div_pos hΩ_new hΩ)
    (by rw [ne_eq, div_eq_one_iff_eq hΩ.ne']; exact Ne.symm hne)
  have hpos : 0 < m_i * (∑ j : Fin T_sp, τ i j) *
      (emMStepOmega Q T_sp τ samples i / Ω_cand - 1 -
        Real.log (emMStepOmega Q T_sp τ samples i / Ω_cand)) :=
    mul_pos (mul_pos hm hW) (sub_pos.mpr hlog)
  rw [← emMStepOmega_obj_sub hW hΩ_new hΩ, heq, sub_self] at hpos; exact lt_irrefl 0 hpos

/-- Auxiliary log-moment statistic $\Delta_i^{(k)}$ as written in the M-step of the source
algorithm, evaluated using the prior mean power $\Omega_i$. -/
def emMStepDelta (Q T_sp : ℕ) (τ : Fin Q → Fin T_sp → ℝ)
    (Ω : Fin Q → ℝ) (samples : Fin T_sp → ℝ) (i : Fin Q) : ℝ :=
  (∑ j : Fin T_sp, τ i j * (Real.log (Ω i) - Real.log ((samples j) ^ 2))) /
    (∑ j : Fin T_sp, τ i j)

/-- Unfolding lemma for `emMStepDelta`. -/
theorem emMStepDelta_def (Q T_sp : ℕ) (τ : Fin Q → Fin T_sp → ℝ)
    (Ω : Fin Q → ℝ) (samples : Fin T_sp → ℝ) (i : Fin Q) :
    emMStepDelta Q T_sp τ Ω samples i =
      (∑ j : Fin T_sp, τ i j * (Real.log (Ω i) - Real.log ((samples j) ^ 2))) /
        (∑ j : Fin T_sp, τ i j) := by rfl

/-- Updated auxiliary log-moment statistic $\Delta_i$ evaluated at the updated mean power
`emMStepOmega Q T_sp τ samples i`. -/
def emMStepDeltaUpdated (Q T_sp : ℕ) (τ : Fin Q → Fin T_sp → ℝ)
    (samples : Fin T_sp → ℝ) (i : Fin Q) : ℝ :=
  (∑ j : Fin T_sp,
    τ i j * (Real.log (emMStepOmega Q T_sp τ samples i) - Real.log ((samples j) ^ 2))) /
    (∑ j : Fin T_sp, τ i j)

/-- Unfolding lemma for `emMStepDeltaUpdated`. -/
theorem emMStepDeltaUpdated_def (Q T_sp : ℕ) (τ : Fin Q → Fin T_sp → ℝ)
    (samples : Fin T_sp → ℝ) (i : Fin Q) :
    emMStepDeltaUpdated Q T_sp τ samples i =
      (∑ j : Fin T_sp,
        τ i j * (Real.log (emMStepOmega Q T_sp τ samples i) - Real.log ((samples j) ^ 2))) /
        (∑ j : Fin T_sp, τ i j) := by rfl

/-- `emMStepDeltaUpdated` agrees with `emMStepDelta` evaluated at `emMStepOmega`. -/
theorem emMStepDeltaUpdated_eq_emMStepDelta (Q T_sp : ℕ) (τ : Fin Q → Fin T_sp → ℝ)
    (samples : Fin T_sp → ℝ) (i : Fin Q) :
    emMStepDeltaUpdated Q T_sp τ samples i =
      emMStepDelta Q T_sp τ (emMStepOmega Q T_sp τ samples) samples i := by rfl

private lemma emMStepDeltaUpdated_sum_zero {Q T_sp : ℕ} (hT : 0 < T_sp)
    {τ : Fin Q → Fin T_sp → ℝ} {samples : Fin T_sp → ℝ} {i : Fin Q}
    (hτ_pos : ∀ j, 0 < τ i j) (hsamples : ∀ j, 0 < samples j) :
    ∑ j : Fin T_sp, τ i j * (1 - (samples j) ^ 2 / emMStepOmega Q T_sp τ samples i) = 0 := by
  set W : ℝ := ∑ j : Fin T_sp, τ i j; set S : ℝ := ∑ j : Fin T_sp, τ i j * (samples j) ^ 2
  have hS : 0 < S := Finset.sum_pos (fun j _ ↦ mul_pos (hτ_pos j) (sq_pos_of_pos (hsamples j)))
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hT))
  simp_rw [show ∀ j, τ i j * (1 - (samples j) ^ 2 / emMStepOmega Q T_sp τ samples i) =
    τ i j - (τ i j * (samples j) ^ 2) / emMStepOmega Q T_sp τ samples i from fun _ ↦ by ring,
    Finset.sum_sub_distrib, ← Finset.sum_div]
  change W - S / emMStepOmega Q T_sp τ samples i = 0
  rw [emMStepOmega_def]; change W - S / (S / W) = 0; rw [div_div_cancel₀ hS.ne', sub_self]

/-- By concavity of the logarithm (applied via $\log u \le u - 1$), the updated log-moment
statistic `emMStepDeltaUpdated` is always nonnegative. -/
theorem emMStepDelta_updated_nonneg {Q T_sp : ℕ} (hT : 0 < T_sp)
    {τ : Fin Q → Fin T_sp → ℝ} {samples : Fin T_sp → ℝ} {i : Fin Q}
    (hτ_pos : ∀ j, 0 < τ i j) (hsamples : ∀ j, 0 < samples j) :
    0 ≤ emMStepDeltaUpdated Q T_sp τ samples i := by
  rw [emMStepDeltaUpdated_def]
  have hW : 0 < ∑ j : Fin T_sp, τ i j := Finset.sum_pos (fun j _ ↦ hτ_pos j)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hT))
  have hΩ_new : 0 < emMStepOmega Q T_sp τ samples i := emMStepOmega_pos hT hτ_pos hsamples
  refine div_nonneg ?_ hW.le
  rw [← emMStepDeltaUpdated_sum_zero hT hτ_pos hsamples]
  refine Finset.sum_le_sum fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hτ_pos j).le
  have hlog := Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos (hsamples j)) hΩ_new)
  rw [Real.log_div (sq_pos_of_pos (hsamples j)).ne' hΩ_new.ne'] at hlog; linarith

/-- Whenever two training samples have distinct squares, the updated log-moment statistic
`emMStepDeltaUpdated` is strictly positive. -/
theorem emMStepDeltaUpdated_pos_of_exists_ne {Q T_sp : ℕ} (hT : 0 < T_sp)
    {τ : Fin Q → Fin T_sp → ℝ} {samples : Fin T_sp → ℝ} {i : Fin Q}
    (hτ_pos : ∀ j, 0 < τ i j) (hsamples : ∀ j, 0 < samples j)
    (hne : ∃ j₁ j₂ : Fin T_sp, (samples j₁) ^ 2 ≠ (samples j₂) ^ 2) :
    0 < emMStepDeltaUpdated Q T_sp τ samples i := by
  rw [emMStepDeltaUpdated_def]
  have hW : 0 < ∑ j : Fin T_sp, τ i j := Finset.sum_pos (fun j _ ↦ hτ_pos j)
    (Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hT))
  have hΩ_new : 0 < emMStepOmega Q T_sp τ samples i := emMStepOmega_pos hT hτ_pos hsamples
  refine div_pos ?_ hW
  rw [← emMStepDeltaUpdated_sum_zero hT hτ_pos hsamples]
  obtain ⟨j₁, j₂, hj₁₂⟩ := hne
  obtain ⟨j₀, hj₀⟩ : ∃ j₀ : Fin T_sp, (samples j₀) ^ 2 ≠ emMStepOmega Q T_sp τ samples i := by
    by_cases h1 : (samples j₁) ^ 2 = emMStepOmega Q T_sp τ samples i
    · exact ⟨j₂, fun h2 ↦ hj₁₂ (h1.trans h2.symm)⟩
    · exact ⟨j₁, h1⟩
  refine Finset.sum_lt_sum (fun j _ ↦ mul_le_mul_of_nonneg_left ?_ (hτ_pos j).le)
    ⟨j₀, Finset.mem_univ j₀, mul_lt_mul_of_pos_left ?_ (hτ_pos j₀)⟩
  · have hlog := Real.log_le_sub_one_of_pos (div_pos (sq_pos_of_pos (hsamples j)) hΩ_new)
    rw [Real.log_div (sq_pos_of_pos (hsamples j)).ne' hΩ_new.ne'] at hlog; linarith
  · have hlog := Real.log_lt_sub_one_of_pos (div_pos (sq_pos_of_pos (hsamples j₀)) hΩ_new)
      (by rwa [ne_eq, div_eq_one_iff_eq hΩ_new.ne'])
    rw [Real.log_div (sq_pos_of_pos (hsamples j₀)).ne' hΩ_new.ne'] at hlog; linarith

/-- Greenwood–Durand closed-form M-step update for the Nakagami fading shape parameter $m_i$
from the log-moment gap $\Delta$. -/
def emMStepShape (Δ : ℝ) : ℝ :=
  (1 + Real.sqrt (1 + 4 * Δ / 3)) / (4 * Δ)

/-- Unfolding lemma for `emMStepShape`. -/
theorem emMStepShape_def (Δ : ℝ) :
    emMStepShape Δ = (1 + Real.sqrt (1 + 4 * Δ / 3)) / (4 * Δ) := by rfl

/-- The updated Nakagami shape parameter `emMStepShape Δ` is strictly positive for $\Delta > 0$. -/
theorem emMStepShape_pos {Δ : ℝ} (hΔ : 0 < Δ) : 0 < emMStepShape Δ := by
  rw [emMStepShape_def]
  exact div_pos (by linarith [Real.sqrt_nonneg (1 + 4 * Δ / 3)]) (by positivity)

/-- For $\Delta > 0$, `emMStepShape Δ` is a root of the Greenwood–Durand quadratic equation
$12 \Delta m^2 - 6 m - 1 = 0$. -/
theorem emMStepShape_quadratic {Δ : ℝ} (hΔ : 0 < Δ) :
    12 * Δ * (emMStepShape Δ) ^ 2 - 6 * (emMStepShape Δ) - 1 = 0 := by
  set s : ℝ := Real.sqrt (1 + 4 * Δ / 3)
  have hsq : s ^ 2 = 1 + 4 * Δ / 3 := Real.sq_sqrt (by positivity)
  have hne : Δ ≠ 0 := hΔ.ne'
  rw [emMStepShape_def]; change 12 * Δ * ((1 + s) / (4 * Δ)) ^ 2 - 6 * ((1 + s) / (4 * Δ)) - 1 = 0
  field_simp; ring_nf; rw [hsq]; ring

/-- Under positive memberships, positive samples, and two samples with distinct squares, the
Greenwood–Durand shape update evaluated at the repaired log-moment statistic
`emMStepDeltaUpdated` is strictly positive and solves $12 \Delta m^2 - 6 m - 1 = 0$. -/
theorem emMStepShape_updated_pos_and_quadratic {Q T_sp : ℕ} (hT : 0 < T_sp)
    {τ : Fin Q → Fin T_sp → ℝ} {samples : Fin T_sp → ℝ} {i : Fin Q}
    (hτ_pos : ∀ j, 0 < τ i j) (hsamples : ∀ j, 0 < samples j)
    (hne : ∃ j₁ j₂ : Fin T_sp, (samples j₁) ^ 2 ≠ (samples j₂) ^ 2) :
    0 < emMStepShape (emMStepDeltaUpdated Q T_sp τ samples i) ∧
      12 * emMStepDeltaUpdated Q T_sp τ samples i *
          (emMStepShape (emMStepDeltaUpdated Q T_sp τ samples i)) ^ 2 -
        6 * emMStepShape (emMStepDeltaUpdated Q T_sp τ samples i) - 1 = 0 :=
  have hΔ := emMStepDeltaUpdated_pos_of_exists_ne hT hτ_pos hsamples hne
  ⟨emMStepShape_pos hΔ, emMStepShape_quadratic hΔ⟩

private lemma emEStep_uniform_two {samples : Fin 2 → ℝ} (hsamples : ∀ j, 0 < samples j)
    (i j : Fin 2) :
    emEStep 2 2 (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 1) samples i j = 1 / 2 := by
  have hf : 0 < TauCeti.Probability.nakagamiPDFReal 1 1 (samples j) :=
    (TauCeti.Probability.nakagamiPDFReal_pos_iff zero_lt_one zero_lt_one).mpr (hsamples j)
  rw [emEStep_def, Fin.sum_univ_two]; field_simp [hf.ne']; ring

private lemma emMStepDelta_uniform_two {samples : Fin 2 → ℝ} (hsamples : ∀ j, 0 < samples j) :
    emMStepDelta 2 2 (emEStep 2 2 (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 1) samples)
      (fun _ ↦ 1) samples 0 =
      -(Real.log ((samples 0) ^ 2) + Real.log ((samples 1) ^ 2)) / 2 := by
  rw [emMStepDelta_def, Fin.sum_univ_two, Fin.sum_univ_two]
  simp_rw [emEStep_uniform_two hsamples, Real.log_one, zero_sub]
  ring

/-- Explicit counterexample (`T_sp = 2`, distinct sample squares `![2, 3]`, `τ = emEStep`)
showing that evaluating `emMStepDelta` at the prior mean power $\Omega_i^{(k)}$ can make
$\Delta_i^{(k)} < -3/4$, causing the Greenwood–Durand radicand $1 + 4\Delta_i^{(k)}/3$ to be
strictly negative (real square root undefined over $\mathbb{R}$), whereas `emMStepDeltaUpdated`
is simultaneously positive and produces a valid positive quadratic root via `emMStepShape`. -/
theorem emMStepDelta_neg_counterexample :
    let Ω : Fin 2 → ℝ := fun _ ↦ 1
    let samples : Fin 2 → ℝ := ![2, 3]
    let τ := emEStep 2 2 (fun _ ↦ 1 / 2) (fun _ ↦ 1) Ω samples
    ((∀ i j, 0 < τ i j) ∧ (∀ j, ∑ i : Fin 2, τ i j = 1) ∧ (∀ i, 0 < Ω i) ∧
        (∀ j, 0 < samples j)) ∧
      emMStepDelta 2 2 τ Ω samples 0 = -Real.log 6 ∧
      emMStepDelta 2 2 τ Ω samples 0 < -3 / 4 ∧
      1 + 4 * emMStepDelta 2 2 τ Ω samples 0 / 3 < 0 ∧
      0 < emMStepDeltaUpdated 2 2 τ samples 0 ∧
      0 < emMStepShape (emMStepDeltaUpdated 2 2 τ samples 0) ∧
      12 * emMStepDeltaUpdated 2 2 τ samples 0 *
          (emMStepShape (emMStepDeltaUpdated 2 2 τ samples 0)) ^ 2 -
        6 * emMStepShape (emMStepDeltaUpdated 2 2 τ samples 0) - 1 = 0 := by
  dsimp only
  let samples : Fin 2 → ℝ := ![2, 3]
  let τ := emEStep 2 2 (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 1) samples
  have hsamples : ∀ j, 0 < samples j := fun j ↦ by fin_cases j <;> norm_num [samples]
  have hne : ∃ j₁ j₂ : Fin 2, (samples j₁) ^ 2 ≠ (samples j₂) ^ 2 := ⟨0, 1, by norm_num [samples]⟩
  have hτ_eq : ∀ i j, τ i j = 1 / 2 := emEStep_uniform_two hsamples
  have hτ_pos : ∀ j, 0 < τ 0 j := fun j ↦ by rw [hτ_eq]; norm_num
  have hτ_all : ∀ i j, 0 < τ i j := fun i j ↦ by rw [hτ_eq]; norm_num
  have hτ_sum : ∀ j, ∑ i : Fin 2, τ i j = 1 :=
    fun j ↦ by rw [Fin.sum_univ_two, hτ_eq, hτ_eq]; norm_num
  have hΔ_eq : emMStepDelta 2 2 τ (fun _ ↦ 1) samples 0 = -Real.log 6 := by
    rw [emMStepDelta_uniform_two hsamples, show (samples 0) ^ 2 = 4 by norm_num [samples],
      show (samples 1) ^ 2 = 9 by norm_num [samples], ← Real.log_mul (by norm_num) (by norm_num),
      show (4 : ℝ) * 9 = 6 ^ 2 by norm_num, Real.log_pow]
    ring
  have hexp_neg : (1 / 4 : ℝ) < Real.exp (-(3 / 4 : ℝ)) := by
    linarith [Real.add_one_lt_exp (by norm_num : -(3 / 4 : ℝ) ≠ 0)]
  have hexp : Real.exp (3 / 4 : ℝ) < 6 := by
    rw [Real.exp_neg] at hexp_neg
    linarith [mul_lt_mul_of_pos_right hexp_neg (Real.exp_pos (3 / 4 : ℝ)),
      inv_mul_cancel₀ (Real.exp_pos (3 / 4 : ℝ)).ne']
  have hlog6 : (3 / 4 : ℝ) < Real.log 6 := by
    simpa [Real.log_exp] using Real.log_lt_log (Real.exp_pos _) hexp
  have hΔ_lt : emMStepDelta 2 2 τ (fun _ ↦ 1) samples 0 < -3 / 4 := by rw [hΔ_eq]; linarith
  obtain ⟨hsp, hq⟩ := emMStepShape_updated_pos_and_quadratic (by decide) hτ_pos hsamples hne
  exact ⟨⟨hτ_all, hτ_sum, fun _ ↦ by norm_num, hsamples⟩, hΔ_eq, hΔ_lt, by linarith,
    emMStepDeltaUpdated_pos_of_exists_ne (by decide) hτ_pos hsamples hne, hsp, hq⟩

/-- Complementary counterexample (`T_sp = 2`, distinct sample squares `![11 / 10, 6 / 5]`,
memberships `τ = emEStep`) in the regime `-3/4 < Δ_i^{(k)} < 0`: here the Greenwood–Durand
radicand `1 + 4Δ/3` is strictly positive (real square root well-defined) yet `emMStepShape Δ < 0`,
while `emMStepDeltaUpdated` and `emMStepShape (emMStepDeltaUpdated ...)` remain positive. -/
theorem emMStepDelta_neg_shape_counterexample :
    let Ω : Fin 2 → ℝ := fun _ ↦ 1
    let samples : Fin 2 → ℝ := ![11 / 10, 6 / 5]
    let τ := emEStep 2 2 (fun _ ↦ 1 / 2) (fun _ ↦ 1) Ω samples
    emMStepDelta 2 2 τ Ω samples 0 = -Real.log (33 / 25) ∧
      (-3 / 4 < emMStepDelta 2 2 τ Ω samples 0 ∧ emMStepDelta 2 2 τ Ω samples 0 < 0) ∧
      0 < 1 + 4 * emMStepDelta 2 2 τ Ω samples 0 / 3 ∧
      emMStepShape (emMStepDelta 2 2 τ Ω samples 0) < 0 ∧
      0 < emMStepDeltaUpdated 2 2 τ samples 0 ∧
      0 < emMStepShape (emMStepDeltaUpdated 2 2 τ samples 0) := by
  dsimp only
  let samples : Fin 2 → ℝ := ![11 / 10, 6 / 5]
  let τ := emEStep 2 2 (fun _ ↦ 1 / 2) (fun _ ↦ 1) (fun _ ↦ 1) samples
  have hsamples : ∀ j, 0 < samples j := fun j ↦ by fin_cases j <;> norm_num [samples]
  have hne : ∃ j₁ j₂ : Fin 2, (samples j₁) ^ 2 ≠ (samples j₂) ^ 2 := ⟨0, 1, by norm_num [samples]⟩
  have hτ_eq : ∀ i j, τ i j = 1 / 2 := emEStep_uniform_two hsamples
  have hτ_pos : ∀ j, 0 < τ 0 j := fun j ↦ by rw [hτ_eq]; norm_num
  have hΔ_eq : emMStepDelta 2 2 τ (fun _ ↦ 1) samples 0 = -Real.log (33 / 25) := by
    rw [emMStepDelta_uniform_two hsamples,
      show (samples 0) ^ 2 = 121 / 100 by norm_num [samples],
      show (samples 1) ^ 2 = 36 / 25 by norm_num [samples],
      ← Real.log_mul (by norm_num) (by norm_num),
      show (121 / 100 : ℝ) * (36 / 25) = (33 / 25) ^ 2 by norm_num, Real.log_pow]; ring
  have hlog_pos : 0 < Real.log (33 / 25) := Real.log_pos (by norm_num)
  have hlog_lt : Real.log (33 / 25) < 3 / 4 := by
    have hexp : (33 / 25 : ℝ) < Real.exp (3 / 4 : ℝ) := by
      linarith [Real.add_one_lt_exp (by norm_num : (3 / 4 : ℝ) ≠ 0)]
    simpa [Real.log_exp] using Real.log_lt_log (by norm_num) hexp
  have hΔ_bounds : -3 / 4 < emMStepDelta 2 2 τ (fun _ ↦ 1) samples 0 ∧
      emMStepDelta 2 2 τ (fun _ ↦ 1) samples 0 < 0 := by rw [hΔ_eq]; constructor <;> linarith
  have hshape : emMStepShape (emMStepDelta 2 2 τ (fun _ ↦ 1) samples 0) < 0 := by
    rw [emMStepShape_def]
    exact div_neg_of_pos_of_neg
      (by linarith [Real.sqrt_nonneg (1 + 4 * emMStepDelta 2 2 τ (fun _ ↦ 1) samples 0 / 3)])
      (by linarith)
  exact ⟨hΔ_eq, hΔ_bounds, by linarith, hshape,
    emMStepDeltaUpdated_pos_of_exists_ne (by decide) hτ_pos hsamples hne,
    (emMStepShape_updated_pos_and_quadratic (by decide) hτ_pos hsamples hne).1⟩

/-! ### Outer EM Iteration Loop, Stopping Criterion & Log-Likelihood Monotonicity -/

/-- Parameter state `(α, m, Ω)` of the $Q$-component Nakagami-$m$ mixture in Algorithm 3. -/
@[ext]
structure EmState (Q : ℕ) where
  /-- Component mixture weights $\alpha_i$. -/
  α : Fin Q → ℝ
  /-- Component Nakagami shape parameters $m_i$. -/
  m : Fin Q → ℝ
  /-- Component mean powers $\Omega_i$. -/
  Ω : Fin Q → ℝ

/-- Single E+M iteration of Algorithm 3 (with the repaired updated mean power
`emMStepOmega` inside `emMStepDeltaUpdated`). -/
def emStep (Q T_sp : ℕ) (samples : Fin T_sp → ℝ) (st : EmState Q) : EmState Q :=
  let τ := emEStep Q T_sp st.α st.m st.Ω samples
  { α := emMStepAlpha Q T_sp τ
    m := fun i ↦ emMStepShape (emMStepDeltaUpdated Q T_sp τ samples i)
    Ω := emMStepOmega Q T_sp τ samples }

/-- Definitional unfolding of `emStep`. -/
lemma emStep_def (Q T_sp : ℕ) (samples : Fin T_sp → ℝ) (st : EmState Q) :
    emStep Q T_sp samples st = let τ := emEStep Q T_sp st.α st.m st.Ω samples
      { α := emMStepAlpha Q T_sp τ,
        m := fun i ↦ emMStepShape (emMStepDeltaUpdated Q T_sp τ samples i),
        Ω := emMStepOmega Q T_sp τ samples } := by rfl

/-- Outer EM iteration trajectory `k ↦ EmState Q` of Algorithm 3 starting from `init`. -/
def emIter (Q T_sp : ℕ) (samples : Fin T_sp → ℝ) (init : EmState Q) : ℕ → EmState Q
  | 0 => init
  | k + 1 => emStep Q T_sp samples (emIter Q T_sp samples init k)

/-- Step `0` of `emIter`. -/
@[simp, grind =]
lemma emIter_zero (Q T_sp : ℕ) (samples : Fin T_sp → ℝ) (init : EmState Q) :
    emIter Q T_sp samples init 0 = init := by rfl

/-- Step `k + 1` of `emIter`. -/
@[simp, grind =]
lemma emIter_succ (Q T_sp : ℕ) (samples : Fin T_sp → ℝ) (init : EmState Q) (k : ℕ) :
    emIter Q T_sp samples init (k + 1) =
      emStep Q T_sp samples (emIter Q T_sp samples init k) := by rfl

/-- Relative parameter change `|x_new - x_old| / x_old`. -/
def emRelChange (x_new x_old : ℝ) : ℝ := |x_new - x_old| / x_old

/-- Unfolding lemma for `emRelChange`. -/
lemma emRelChange_def (x_new x_old : ℝ) :
    emRelChange x_new x_old = |x_new - x_old| / x_old := by rfl

/-- Stopping criterion of Algorithm 3 (`main.tex` line 381): `1 ≤ k` and the relative changes
of every `m_i` and `Ω_i` are at most tolerance `ε`. -/
def emIsConverged (Q T_sp : ℕ) (samples : Fin T_sp → ℝ) (init : EmState Q)
    (ε : ℝ) (k : ℕ) : Prop :=
  1 ≤ k ∧ ∀ i : Fin Q,
    emRelChange ((emIter Q T_sp samples init k).m i)
      ((emIter Q T_sp samples init (k - 1)).m i) ≤ ε ∧
    emRelChange ((emIter Q T_sp samples init k).Ω i)
      ((emIter Q T_sp samples init (k - 1)).Ω i) ≤ ε

/-- Unfolding lemma for `emIsConverged`. -/
lemma emIsConverged_iff (Q T_sp : ℕ) (samples : Fin T_sp → ℝ) (init : EmState Q)
    (ε : ℝ) (k : ℕ) :
    emIsConverged Q T_sp samples init ε k ↔
      1 ≤ k ∧ ∀ i : Fin Q,
        emRelChange ((emIter Q T_sp samples init k).m i)
          ((emIter Q T_sp samples init (k - 1)).m i) ≤ ε ∧
        emRelChange ((emIter Q T_sp samples init k).Ω i)
          ((emIter Q T_sp samples init (k - 1)).Ω i) ≤ ε := by rfl

/-- Fitted Nakagami-$m$ mixture PDF `f_z(r)` output at iteration `k` of Algorithm 3. -/
def emFittedPDF (Q T_sp : ℕ) (samples : Fin T_sp → ℝ) (init : EmState Q) (k : ℕ) : ℝ → ℝ :=
  nakagamiMixturePDF Q (emIter Q T_sp samples init k).α
    (emIter Q T_sp samples init k).m (emIter Q T_sp samples init k).Ω

/-- Definitional unfolding of `emFittedPDF`. -/
lemma emFittedPDF_def (Q T_sp : ℕ) (samples : Fin T_sp → ℝ) (init : EmState Q) (k : ℕ) :
    emFittedPDF Q T_sp samples init k = nakagamiMixturePDF Q (emIter Q T_sp samples init k).α
      (emIter Q T_sp samples init k).m (emIter Q T_sp samples init k).Ω := by rfl

/-- One-step invariant preservation under `emStep`. -/
theorem emStep_invariant {Q T_sp : ℕ} (hT : 0 < T_sp) {samples : Fin T_sp → ℝ}
    (hsamples : ∀ j, 0 < samples j)
    (hne : ∃ j₁ j₂ : Fin T_sp, (samples j₁) ^ 2 ≠ (samples j₂) ^ 2)
    {st : EmState Q} (hα_pos : ∀ i, 0 < st.α i) (hα_sum : ∑ i : Fin Q, st.α i = 1)
    (hmΩ : ∀ i, 0 < st.m i ∧ 0 < st.Ω i) :
    (∀ i, 0 < (emStep Q T_sp samples st).α i) ∧ (∑ i : Fin Q, (emStep Q T_sp samples st).α i = 1) ∧
      (∀ i, 0 < (emStep Q T_sp samples st).m i ∧ 0 < (emStep Q T_sp samples st).Ω i) := by
  have hτ_pos := fun i j ↦ emEStep_pos hα_pos hα_sum hmΩ hsamples i j
  have hτ_sum := fun j ↦ sum_emEStep_eq_one hα_pos hα_sum hmΩ hsamples j
  exact ⟨fun i ↦ emMStepAlpha_pos hT (hτ_pos i), sum_emMStepAlpha_eq_one hT hτ_sum,
    fun i ↦ ⟨(emMStepShape_updated_pos_and_quadratic hT (hτ_pos i) hsamples hne).1,
      emMStepOmega_pos hT (hτ_pos i) hsamples⟩⟩

/-- Loop invariants along the entire outer EM trajectory `emIter`: at every iteration `k`, all
weights are strictly positive and sum to `1`, and all shape parameters `m_i` and mean powers `Ω_i`
remain strictly positive. -/
theorem emIter_invariant {Q T_sp : ℕ} (hT : 0 < T_sp) {samples : Fin T_sp → ℝ}
    (hsamples : ∀ j, 0 < samples j)
    (hne : ∃ j₁ j₂ : Fin T_sp, (samples j₁) ^ 2 ≠ (samples j₂) ^ 2)
    {init : EmState Q} (hα_pos : ∀ i, 0 < init.α i) (hα_sum : ∑ i : Fin Q, init.α i = 1)
    (hmΩ : ∀ i, 0 < init.m i ∧ 0 < init.Ω i) (k : ℕ) :
    (∀ i, 0 < (emIter Q T_sp samples init k).α i) ∧
      (∑ i : Fin Q, (emIter Q T_sp samples init k).α i = 1) ∧
      (∀ i, 0 < (emIter Q T_sp samples init k).m i ∧ 0 < (emIter Q T_sp samples init k).Ω i) := by
  induction k with
  | zero => exact ⟨hα_pos, hα_sum, hmΩ⟩
  | succ k ih => exact emStep_invariant hT hsamples hne ih.1 ih.2.1 ih.2.2

/-- At every iteration `k` of Algorithm 3, the fitted Nakagami-$m$ mixture PDF `emFittedPDF` is
nonnegative everywhere and integrates to `1` on `ℝ`. -/
theorem emIter_fittedPDF_valid {Q T_sp : ℕ} (hT : 0 < T_sp) {samples : Fin T_sp → ℝ}
    (hsamples : ∀ j, 0 < samples j)
    (hne : ∃ j₁ j₂ : Fin T_sp, (samples j₁) ^ 2 ≠ (samples j₂) ^ 2)
    {init : EmState Q} (hα_pos : ∀ i, 0 < init.α i) (hα_sum : ∑ i : Fin Q, init.α i = 1)
    (hmΩ : ∀ i, 0 < init.m i ∧ 0 < init.Ω i) (k : ℕ) :
    (∀ r, 0 ≤ emFittedPDF Q T_sp samples init k r) ∧
      ∫ r, emFittedPDF Q T_sp samples init k r = 1 := by
  obtain ⟨hα, hsum, hmΩ_k⟩ := emIter_invariant hT hsamples hne hα_pos hα_sum hmΩ k
  exact ⟨fun r ↦ nakagamiMixturePDF_nonneg (fun i ↦ (hα i).le) _ _ r,
    integral_nakagamiMixturePDF hsum hmΩ_k⟩

/-- Every updated component mean power `emMStepOmega` is bounded between the minimum and maximum
training sample squares. -/
theorem emMStepOmega_mem_sampleSq_bounds {Q T_sp : ℕ} (hT : 0 < T_sp)
    {τ : Fin Q → Fin T_sp → ℝ} {samples : Fin T_sp → ℝ} {i : Fin Q} (hτ_pos : ∀ j, 0 < τ i j) :
    ∃ j_min j_max : Fin T_sp, (samples j_min) ^ 2 ≤ emMStepOmega Q T_sp τ samples i ∧
      emMStepOmega Q T_sp τ samples i ≤ (samples j_max) ^ 2 := by
  have hne := Finset.univ_nonempty_iff.mpr (Fin.pos_iff_nonempty.mp hT)
  obtain ⟨j_min, _, hj_min⟩ := Finset.exists_min_image Finset.univ (fun j ↦ (samples j) ^ 2) hne
  obtain ⟨j_max, _, hj_max⟩ := Finset.exists_max_image Finset.univ (fun j ↦ (samples j) ^ 2) hne
  have hW : 0 < ∑ j : Fin T_sp, τ i j := Finset.sum_pos (fun j _ ↦ hτ_pos j) hne
  refine ⟨j_min, j_max, ?_, ?_⟩
  · rw [emMStepOmega_def, le_div_iff₀ hW, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [mul_comm (τ i j)]
      exact mul_le_mul_of_nonneg_right (hj_min j (Finset.mem_univ j)) (hτ_pos j).le
  · rw [emMStepOmega_def, div_le_iff₀ hW, Finset.mul_sum]
    exact Finset.sum_le_sum fun j _ ↦ by
      rw [mul_comm (τ i j)]
      exact mul_le_mul_of_nonneg_right (hj_max j (Finset.mem_univ j)) (hτ_pos j).le

/-- Marginal Nakagami-$m$ mixture log-likelihood `∑ j, log (f_z(h⋆_j))`. -/
def emLogLikelihood (Q T_sp : ℕ) (α m Ω : Fin Q → ℝ) (samples : Fin T_sp → ℝ) : ℝ :=
  ∑ j : Fin T_sp, Real.log (nakagamiMixturePDF Q α m Ω (samples j))

/-- Definitional unfolding of `emLogLikelihood`. -/
lemma emLogLikelihood_def (Q T_sp : ℕ) (α m Ω : Fin Q → ℝ) (samples : Fin T_sp → ℝ) :
    emLogLikelihood Q T_sp α m Ω samples =
      ∑ j : Fin T_sp, Real.log (nakagamiMixturePDF Q α m Ω (samples j)) := by rfl

private lemma nakagamiPDFReal_eq_exp_scale_part {m Ω r : ℝ} (hm : 0 < m) (hΩ : 0 < Ω)
    (hr : 0 < r) :
    TauCeti.Probability.nakagamiPDFReal m Ω r =
      (2 * m ^ m * r ^ (2 * m - 1) / Real.Gamma m) *
        Real.exp (-m * Real.log Ω - m * r ^ 2 / Ω) := by
  rw [TauCeti.Probability.nakagamiPDFReal_of_pos hm hΩ hr, Real.div_rpow hm.le hΩ.le,
    Real.rpow_def_of_pos hΩ, mul_comm (Real.log Ω) m,
    show -m * Real.log Ω - m * r ^ 2 / Ω = -(m * r ^ 2 / Ω) - m * Real.log Ω by ring,
    Real.exp_sub, show -(m / Ω * r ^ 2) = -(m * r ^ 2 / Ω) by ring]
  ring

private lemma log_nakagamiPDFReal_sub {m Ω₁ Ω₂ r : ℝ} (hm : 0 < m) (hΩ₁ : 0 < Ω₁) (hΩ₂ : 0 < Ω₂)
    (hr : 0 < r) :
    Real.log (TauCeti.Probability.nakagamiPDFReal m Ω₂ r) -
        Real.log (TauCeti.Probability.nakagamiPDFReal m Ω₁ r) =
      (-m * Real.log Ω₂ - m * r ^ 2 / Ω₂) - (-m * Real.log Ω₁ - m * r ^ 2 / Ω₁) := by
  have h1 := (TauCeti.Probability.nakagamiPDFReal_pos_iff hm hΩ₁).mpr hr
  have h2 := (TauCeti.Probability.nakagamiPDFReal_pos_iff hm hΩ₂).mpr hr
  have hc : 0 < 2 * m ^ m * r ^ (2 * m - 1) / Real.Gamma m := by
    have := Real.Gamma_pos_of_pos hm; positivity
  rw [← Real.log_div h2.ne' h1.ne', nakagamiPDFReal_eq_exp_scale_part hm hΩ₂ hr,
    nakagamiPDFReal_eq_exp_scale_part hm hΩ₁ hr, mul_div_mul_left _ _ hc.ne', ← Real.exp_sub,
    Real.log_exp]

/-- EM marginal log-likelihood monotonicity for the `(α, Ω)` E+M update (holding shape `m` fixed):
updating `(α, Ω)` via `emEStep`, `emMStepAlpha`, and `emMStepOmega` never decreases
`emLogLikelihood`. -/
theorem emAlphaOmegaStep_logLikelihood_le {Q T_sp : ℕ} (hT : 0 < T_sp)
    {α m Ω : Fin Q → ℝ} {samples : Fin T_sp → ℝ}
    (hα_pos : ∀ i, 0 < α i) (hα_sum : ∑ i : Fin Q, α i = 1)
    (hmΩ : ∀ i, 0 < m i ∧ 0 < Ω i) (hsamples : ∀ j, 0 < samples j) :
    let τ := emEStep Q T_sp α m Ω samples
    let α' := emMStepAlpha Q T_sp τ
    let Ω' := emMStepOmega Q T_sp τ samples
    emLogLikelihood Q T_sp α m Ω samples ≤ emLogLikelihood Q T_sp α' m Ω' samples := by
  intro τ α' Ω'
  have hτ_pos : ∀ i j, 0 < τ i j := fun i j ↦ emEStep_pos hα_pos hα_sum hmΩ hsamples i j
  have hτ_sum : ∀ j, ∑ i : Fin Q, τ i j = 1 :=
    fun j ↦ sum_emEStep_eq_one hα_pos hα_sum hmΩ hsamples j
  have hα'_pos : ∀ i, 0 < α' i := fun i ↦ emMStepAlpha_pos hT (hτ_pos i)
  have hα'_sum : ∑ i : Fin Q, α' i = 1 := sum_emMStepAlpha_eq_one hT hτ_sum
  have hΩ'_pos : ∀ i, 0 < Ω' i := fun i ↦ emMStepOmega_pos hT (hτ_pos i) hsamples
  have hp_pos : ∀ j, 0 < nakagamiMixturePDF Q α m Ω (samples j) :=
    fun j ↦ by rw [nakagamiMixturePDF_def]; exact emEStep_denom_pos hα_pos hα_sum hmΩ (hsamples j)
  have hp'_pos : ∀ j, 0 < nakagamiMixturePDF Q α' m Ω' (samples j) := fun j ↦ by
    rw [nakagamiMixturePDF_def]
    exact emEStep_denom_pos hα'_pos hα'_sum (fun i ↦ ⟨(hmΩ i).1, hΩ'_pos i⟩) (hsamples j)
  have hpoint : ∀ j : Fin T_sp,
      ∑ i : Fin Q, τ i j *
        (Real.log (α' i * TauCeti.Probability.nakagamiPDFReal (m i) (Ω' i) (samples j)) -
          Real.log (α i * TauCeti.Probability.nakagamiPDFReal (m i) (Ω i) (samples j))) ≤
        Real.log (nakagamiMixturePDF Q α' m Ω' (samples j)) -
          Real.log (nakagamiMixturePDF Q α m Ω (samples j)) := fun j ↦ by
    have hlog_le : ∀ i : Fin Q,
        Real.log (α' i * TauCeti.Probability.nakagamiPDFReal (m i) (Ω' i) (samples j)) -
          Real.log (α i * TauCeti.Probability.nakagamiPDFReal (m i) (Ω i) (samples j)) -
          (Real.log (nakagamiMixturePDF Q α' m Ω' (samples j)) -
            Real.log (nakagamiMixturePDF Q α m Ω (samples j))) ≤
          (nakagamiMixturePDF Q α m Ω (samples j) / nakagamiMixturePDF Q α' m Ω' (samples j)) *
            ((α' i * TauCeti.Probability.nakagamiPDFReal (m i) (Ω' i) (samples j)) /
              (α i * TauCeti.Probability.nakagamiPDFReal (m i) (Ω i) (samples j))) - 1 := fun i ↦ by
      have ha : 0 < α i * TauCeti.Probability.nakagamiPDFReal (m i) (Ω i) (samples j) :=
        mul_pos (hα_pos i)
          ((TauCeti.Probability.nakagamiPDFReal_pos_iff (hmΩ i).1 (hmΩ i).2).mpr (hsamples j))
      have ha' : 0 < α' i * TauCeti.Probability.nakagamiPDFReal (m i) (Ω' i) (samples j) :=
        mul_pos (hα'_pos i)
          ((TauCeti.Probability.nakagamiPDFReal_pos_iff (hmΩ i).1 (hΩ'_pos i)).mpr (hsamples j))
      have hc := Real.log_le_sub_one_of_pos
        (mul_pos (div_pos (hp_pos j) (hp'_pos j)) (div_pos ha' ha))
      rw [Real.log_mul (div_pos (hp_pos j) (hp'_pos j)).ne' (div_pos ha' ha).ne',
        Real.log_div (hp_pos j).ne' (hp'_pos j).ne', Real.log_div ha'.ne' ha.ne'] at hc
      linarith
    have hsum_le := Finset.sum_le_sum (fun i (_ : i ∈ Finset.univ) ↦
      mul_le_mul_of_nonneg_left (hlog_le i) (hτ_pos i j).le)
    have htau_term : ∀ i : Fin Q,
        τ i j * ((nakagamiMixturePDF Q α m Ω (samples j) /
          nakagamiMixturePDF Q α' m Ω' (samples j)) *
          ((α' i * TauCeti.Probability.nakagamiPDFReal (m i) (Ω' i) (samples j)) /
            (α i * TauCeti.Probability.nakagamiPDFReal (m i) (Ω i) (samples j))) - 1) =
          (α' i * TauCeti.Probability.nakagamiPDFReal (m i) (Ω' i) (samples j)) /
            nakagamiMixturePDF Q α' m Ω' (samples j) - τ i j := fun i ↦ by
      have hf := ((TauCeti.Probability.nakagamiPDFReal_pos_iff (hmΩ i).1 (hmΩ i).2).mpr
        (hsamples j)).ne'
      dsimp only [τ]; rw [emEStep_def, ← nakagamiMixturePDF_def]
      field_simp [(hα_pos i).ne', hf, (hp_pos j).ne', (hp'_pos j).ne']
    have hrhs : ∑ i : Fin Q, τ i j * ((nakagamiMixturePDF Q α m Ω (samples j) /
          nakagamiMixturePDF Q α' m Ω' (samples j)) *
          ((α' i * TauCeti.Probability.nakagamiPDFReal (m i) (Ω' i) (samples j)) /
            (α i * TauCeti.Probability.nakagamiPDFReal (m i) (Ω i) (samples j))) - 1) = 0 := by
      simp_rw [htau_term, Finset.sum_sub_distrib, ← Finset.sum_div, ← nakagamiMixturePDF_def,
        div_self (hp'_pos j).ne', hτ_sum j, sub_self]
    rw [hrhs] at hsum_le
    simp_rw [mul_sub, Finset.sum_sub_distrib, ← Finset.sum_mul, hτ_sum j, one_mul] at hsum_le
    simp_rw [mul_sub, Finset.sum_sub_distrib]
    linarith
  have hQ_alpha :
      0 ≤ ∑ i : Fin Q, (∑ j : Fin T_sp, τ i j) * (Real.log (α' i) - Real.log (α i)) := by
    have hm := emMStepAlpha_global_max hT (fun i j ↦ (hτ_pos i j).le) hτ_sum hα_pos hα_sum
    simp_rw [mul_sub, Finset.sum_sub_distrib]; linarith
  have hQ_omega : ∀ i : Fin Q, 0 ≤ ∑ j : Fin T_sp, τ i j *
      (Real.log (TauCeti.Probability.nakagamiPDFReal (m i) (Ω' i) (samples j)) -
        Real.log (TauCeti.Probability.nakagamiPDFReal (m i) (Ω i) (samples j))) := fun i ↦ by
    have hm := emMStepOmega_global_max hT (hτ_pos i) hsamples (hmΩ i).1 (hmΩ i).2
    simp_rw [show ∀ j : Fin T_sp,
        τ i j * (Real.log (TauCeti.Probability.nakagamiPDFReal (m i) (Ω' i) (samples j)) -
          Real.log (TauCeti.Probability.nakagamiPDFReal (m i) (Ω i) (samples j))) =
        τ i j * (-(m i) * Real.log (Ω' i) - m i * (samples j) ^ 2 / Ω' i) -
          τ i j * (-(m i) * Real.log (Ω i) - m i * (samples j) ^ 2 / Ω i) from fun j ↦ by
      rw [log_nakagamiPDFReal_sub (hmΩ i).1 (hmΩ i).2 (hΩ'_pos i) (hsamples j)]; ring,
      Finset.sum_sub_distrib]; linarith
  have hsum_point : 0 ≤ ∑ j : Fin T_sp,
      (Real.log (nakagamiMixturePDF Q α' m Ω' (samples j)) -
        Real.log (nakagamiMixturePDF Q α m Ω (samples j))) := by
    refine le_trans ?_ (Finset.sum_le_sum fun j _ ↦ hpoint j)
    have hsp : ∀ j : Fin T_sp, ∀ i : Fin Q,
        τ i j * (Real.log (α' i * TauCeti.Probability.nakagamiPDFReal (m i) (Ω' i) (samples j)) -
          Real.log (α i * TauCeti.Probability.nakagamiPDFReal (m i) (Ω i) (samples j))) =
        τ i j * (Real.log (α' i) - Real.log (α i)) +
          τ i j * (Real.log (TauCeti.Probability.nakagamiPDFReal (m i) (Ω' i) (samples j)) -
            Real.log (TauCeti.Probability.nakagamiPDFReal (m i) (Ω i) (samples j))) := fun j i ↦ by
      have h1 := ((TauCeti.Probability.nakagamiPDFReal_pos_iff (hmΩ i).1 (hmΩ i).2).mpr
        (hsamples j)).ne'
      have h2 := ((TauCeti.Probability.nakagamiPDFReal_pos_iff (hmΩ i).1 (hΩ'_pos i)).mpr
        (hsamples j)).ne'
      rw [Real.log_mul (hα'_pos i).ne' h2, Real.log_mul (hα_pos i).ne' h1]; ring
    simp_rw [hsp, Finset.sum_add_distrib]
    rw [Finset.sum_comm (s := Finset.univ) (t := Finset.univ),
      Finset.sum_comm (f := fun j i ↦ τ i j *
        (Real.log (TauCeti.Probability.nakagamiPDFReal (m i) (Ω' i) (samples j)) -
          Real.log (TauCeti.Probability.nakagamiPDFReal (m i) (Ω i) (samples j))))]
    simp_rw [← Finset.sum_mul]
    exact add_nonneg hQ_alpha
      (Finset.sum_nonneg fun i _ ↦ by simpa [Finset.sum_mul] using hQ_omega i)
  rw [emLogLikelihood_def, emLogLikelihood_def, Finset.sum_sub_distrib] at *; linarith

/-- Single `(α, Ω)` EM step holding shape parameters `m` fixed. -/
def emAlphaOmegaStep (Q T_sp : ℕ) (samples : Fin T_sp → ℝ) (st : EmState Q) : EmState Q :=
  let τ := emEStep Q T_sp st.α st.m st.Ω samples
  { α := emMStepAlpha Q T_sp τ, m := st.m, Ω := emMStepOmega Q T_sp τ samples }

/-- Definitional unfolding of `emAlphaOmegaStep`. -/
lemma emAlphaOmegaStep_def (Q T_sp : ℕ) (samples : Fin T_sp → ℝ) (st : EmState Q) :
    emAlphaOmegaStep Q T_sp samples st =
      let τ := emEStep Q T_sp st.α st.m st.Ω samples
      { α := emMStepAlpha Q T_sp τ, m := st.m, Ω := emMStepOmega Q T_sp τ samples } := by rfl

/-- Fixed-`m` `(α, Ω)` EM iteration trajectory starting from `init`. -/
def emAlphaOmegaIter (Q T_sp : ℕ) (samples : Fin T_sp → ℝ) (init : EmState Q) : ℕ → EmState Q
  | 0 => init
  | k + 1 => emAlphaOmegaStep Q T_sp samples (emAlphaOmegaIter Q T_sp samples init k)

/-- Step `0` of `emAlphaOmegaIter`. -/
@[simp, grind =]
lemma emAlphaOmegaIter_zero (Q T_sp : ℕ) (samples : Fin T_sp → ℝ) (init : EmState Q) :
    emAlphaOmegaIter Q T_sp samples init 0 = init := by rfl

/-- Step `k + 1` of `emAlphaOmegaIter`. -/
@[simp, grind =]
lemma emAlphaOmegaIter_succ (Q T_sp : ℕ) (samples : Fin T_sp → ℝ) (init : EmState Q) (k : ℕ) :
    emAlphaOmegaIter Q T_sp samples init (k + 1) =
      emAlphaOmegaStep Q T_sp samples (emAlphaOmegaIter Q T_sp samples init k) := by rfl

/-- Invariant preservation along `emAlphaOmegaIter` (without requiring distinct sample squares). -/
theorem emAlphaOmegaIter_invariant {Q T_sp : ℕ} (hT : 0 < T_sp) {samples : Fin T_sp → ℝ}
    (hsamples : ∀ j, 0 < samples j) {init : EmState Q}
    (hα_pos : ∀ i, 0 < init.α i) (hα_sum : ∑ i : Fin Q, init.α i = 1)
    (hmΩ : ∀ i, 0 < init.m i ∧ 0 < init.Ω i) (k : ℕ) :
    (∀ i, 0 < (emAlphaOmegaIter Q T_sp samples init k).α i) ∧
      (∑ i : Fin Q, (emAlphaOmegaIter Q T_sp samples init k).α i = 1) ∧
      (emAlphaOmegaIter Q T_sp samples init k).m = init.m ∧
      (∀ i, 0 < (emAlphaOmegaIter Q T_sp samples init k).Ω i) := by
  induction k with
  | zero => exact ⟨hα_pos, hα_sum, rfl, fun i ↦ (hmΩ i).2⟩
  | succ k ih =>
    obtain ⟨hα, hsum, hm_eq, hΩ⟩ := ih
    have hmΩ_k : ∀ i, 0 < (emAlphaOmegaIter Q T_sp samples init k).m i ∧
        0 < (emAlphaOmegaIter Q T_sp samples init k).Ω i := fun i ↦ ⟨hm_eq ▸ (hmΩ i).1, hΩ i⟩
    have hτ_pos := fun i j ↦ emEStep_pos hα hsum hmΩ_k hsamples i j
    have hτ_sum := fun j ↦ sum_emEStep_eq_one hα hsum hmΩ_k hsamples j
    exact ⟨fun i ↦ emMStepAlpha_pos hT (hτ_pos i), sum_emMStepAlpha_eq_one hT hτ_sum,
      hm_eq, fun i ↦ emMStepOmega_pos hT (hτ_pos i) hsamples⟩

/-- Marginal log-likelihood is monotone non-decreasing along `emAlphaOmegaIter`. -/
theorem emAlphaOmegaIter_logLikelihood_mono {Q T_sp : ℕ} (hT : 0 < T_sp)
    {samples : Fin T_sp → ℝ} (hsamples : ∀ j, 0 < samples j) {init : EmState Q}
    (hα_pos : ∀ i, 0 < init.α i) (hα_sum : ∑ i : Fin Q, init.α i = 1)
    (hmΩ : ∀ i, 0 < init.m i ∧ 0 < init.Ω i) :
    Monotone fun k ↦
      let st := emAlphaOmegaIter Q T_sp samples init k
      emLogLikelihood Q T_sp st.α st.m st.Ω samples := by
  refine monotone_nat_of_le_succ fun k ↦ ?_
  obtain ⟨hα, hsum, hm_eq, hΩ⟩ := emAlphaOmegaIter_invariant hT hsamples hα_pos hα_sum hmΩ k
  exact emAlphaOmegaStep_logLikelihood_le hT hα hsum (fun i ↦ ⟨hm_eq ▸ (hmΩ i).1, hΩ i⟩) hsamples

private lemma nakagamiPDFReal_le_const_of_pos {m Ω r : ℝ} (hm : 0 < m) (hΩ : 0 < Ω) (hr : 0 < r) :
    TauCeti.Probability.nakagamiPDFReal m Ω r ≤
      (2 * r ^ (2 * m - 1) / Real.Gamma m * (r ^ 2) ^ (-m)) *
        Real.exp (m * Real.log m - m) := by
  rw [TauCeti.Probability.nakagamiPDFReal_of_pos hm hΩ hr]
  set u : ℝ := m * r ^ 2 / Ω; have hu : 0 < u := by positivity
  have hpow : (m / Ω) ^ m = (r ^ 2) ^ (-m) * u ^ m := by
    rw [show m / Ω = u / r ^ 2 by dsimp [u]; field_simp [hr.ne'],
      Real.div_rpow hu.le (sq_nonneg r), div_eq_mul_inv, ← Real.rpow_neg (sq_nonneg r), mul_comm]
  have hlog : m * Real.log u - u ≤ m * Real.log m - m := by
    have h := Real.log_le_sub_one_of_pos (div_pos hu hm)
    rw [Real.log_div hu.ne' hm.ne'] at h
    have hm_le : m * (Real.log u - Real.log m) ≤ m * (u / m - 1) :=
      mul_le_mul_of_nonneg_left h hm.le
    have hcancel : m * (u / m - 1) = u - m := by field_simp [hm.ne']
    linarith
  have hexp : u ^ m * Real.exp (-u) ≤ Real.exp (m * Real.log m - m) := by
    rw [Real.rpow_def_of_pos hu, mul_comm (Real.log u) m, ← Real.exp_add]
    exact Real.exp_le_exp.mpr hlog
  have hc : 0 ≤ 2 * r ^ (2 * m - 1) / Real.Gamma m * (r ^ 2) ^ (-m) := by
    have := Real.Gamma_pos_of_pos hm; positivity
  rw [show -(m / Ω * r ^ 2) = -u by dsimp [u]; ring, hpow]
  have hstep : 2 * ((r ^ 2) ^ (-m) * u ^ m) / Real.Gamma m * r ^ (2 * m - 1) * Real.exp (-u) =
      (2 * r ^ (2 * m - 1) / Real.Gamma m * (r ^ 2) ^ (-m)) * (u ^ m * Real.exp (-u)) := by ring
  rw [hstep]; exact mul_le_mul_of_nonneg_left hexp hc

/-- Uniform upper bound on `emLogLikelihood` over all positive simplex weights `α` and arbitrary
positive mean powers `Ω` for fixed shape vector `m > 0`. -/
theorem emLogLikelihood_bddAbove {Q T_sp : ℕ} {m : Fin Q → ℝ} {samples : Fin T_sp → ℝ}
    (hm : ∀ i, 0 < m i) (hsamples : ∀ j, 0 < samples j) :
    ∃ B : ℝ, ∀ α Ω : Fin Q → ℝ, (∀ i, 0 < α i) → (∑ i : Fin Q, α i = 1) →
      (∀ i, 0 < Ω i) → emLogLikelihood Q T_sp α m Ω samples ≤ B := by
  let C : Fin Q → Fin T_sp → ℝ := fun i j ↦
    (2 * (samples j) ^ (2 * m i - 1) / Real.Gamma (m i) * ((samples j) ^ 2) ^ (-m i)) *
      Real.exp (m i * Real.log (m i) - m i)
  refine ⟨∑ j : Fin T_sp, Real.log (∑ i : Fin Q, C i j), fun α Ω hα_pos hα_sum hΩ_pos ↦ ?_⟩
  rw [emLogLikelihood_def]; refine Finset.sum_le_sum fun j _ ↦ Real.log_le_log ?_ ?_
  · rw [nakagamiMixturePDF_def]
    exact emEStep_denom_pos hα_pos hα_sum (fun i ↦ ⟨hm i, hΩ_pos i⟩) (hsamples j)
  · rw [nakagamiMixturePDF_def]; refine Finset.sum_le_sum fun i _ ↦ ?_
    have hα_le : α i ≤ 1 := hα_sum ▸ Finset.single_le_sum (fun i' _ ↦ (hα_pos i').le)
      (Finset.mem_univ i)
    have hC_nn : 0 ≤ C i j := by
      have := Real.Gamma_pos_of_pos (hm i); have h1 := hsamples j; positivity
    exact (mul_le_mul_of_nonneg_left (nakagamiPDFReal_le_const_of_pos (hm i) (hΩ_pos i)
      (hsamples j)) (hα_pos i).le).trans ((mul_le_mul_of_nonneg_right hα_le hC_nn).trans_eq
        (one_mul _))

/-- Convergence of the marginal log-likelihood along the fixed-`m` `(α, Ω)` EM trajectory
`emAlphaOmegaIter`. -/
theorem emAlphaOmegaIter_logLikelihood_tendsto {Q T_sp : ℕ} (hT : 0 < T_sp)
    {samples : Fin T_sp → ℝ} (hsamples : ∀ j, 0 < samples j) {init : EmState Q}
    (hα_pos : ∀ i, 0 < init.α i) (hα_sum : ∑ i : Fin Q, init.α i = 1)
    (hmΩ : ∀ i, 0 < init.m i ∧ 0 < init.Ω i) :
    ∃ L_lim : ℝ, Filter.Tendsto (fun k ↦
      let st := emAlphaOmegaIter Q T_sp samples init k
      emLogLikelihood Q T_sp st.α st.m st.Ω samples) Filter.atTop (nhds L_lim) := by
  obtain ⟨B, hB⟩ := emLogLikelihood_bddAbove (fun i ↦ (hmΩ i).1) hsamples
  refine ⟨_, tendsto_atTop_ciSup (emAlphaOmegaIter_logLikelihood_mono hT hsamples hα_pos hα_sum hmΩ)
    ⟨B, fun _ ⟨k, hk⟩ ↦ ?_⟩⟩
  obtain ⟨hα, hsum, hm_eq, hΩ⟩ := emAlphaOmegaIter_invariant hT hsamples hα_pos hα_sum hmΩ k
  dsimp only at hk; rw [← hk, hm_eq]; exact hB _ _ hα hsum hΩ

/-- For every tolerance `ε > 0`, the one-step marginal log-likelihood increase along the fixed-`m`
`(α, Ω)` EM trajectory `emAlphaOmegaIter` eventually drops strictly below `ε`. -/
theorem emAlphaOmegaIter_logLikelihood_diff_eventually_lt {Q T_sp : ℕ} (hT : 0 < T_sp)
    {samples : Fin T_sp → ℝ} (hsamples : ∀ j, 0 < samples j) {init : EmState Q}
    (hα_pos : ∀ i, 0 < init.α i) (hα_sum : ∑ i : Fin Q, init.α i = 1)
    (hmΩ : ∀ i, 0 < init.m i ∧ 0 < init.Ω i) {ε : ℝ} (hε : 0 < ε) :
    ∃ k : ℕ,
      let st := emAlphaOmegaIter Q T_sp samples init k
      let st' := emAlphaOmegaIter Q T_sp samples init (k + 1)
      emLogLikelihood Q T_sp st'.α st'.m st'.Ω samples -
        emLogLikelihood Q T_sp st.α st.m st.Ω samples < ε := by
  obtain ⟨L_lim, hlim⟩ := emAlphaOmegaIter_logLikelihood_tendsto hT hsamples hα_pos hα_sum hmΩ
  have hdiff : Filter.Tendsto (fun k ↦
      emLogLikelihood Q T_sp (emAlphaOmegaIter Q T_sp samples init (k + 1)).α
        (emAlphaOmegaIter Q T_sp samples init (k + 1)).m
        (emAlphaOmegaIter Q T_sp samples init (k + 1)).Ω samples -
      emLogLikelihood Q T_sp (emAlphaOmegaIter Q T_sp samples init k).α
        (emAlphaOmegaIter Q T_sp samples init k).m
        (emAlphaOmegaIter Q T_sp samples init k).Ω samples) Filter.atTop (nhds 0) := by
    have hsub := (hlim.comp (Filter.tendsto_add_atTop_nat 1)).sub hlim; rwa [sub_self] at hsub
  obtain ⟨N, hN⟩ := Metric.tendsto_atTop.mp hdiff ε hε
  exact ⟨N, (le_abs_self _).trans_lt (by simpa [Real.dist_eq] using hN N le_rfl)⟩

end Papers.arxiv_2511_18663
