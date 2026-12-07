module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Millen Kanabar, Michael Gastpar, "Model
   Non-Collapse: Minimax Bounds for Recursive Discrete Distribution Estimation",
   arXiv:2501.19273v4, https://arxiv.org/abs/2501.19273v4, DOI:
   https://doi.org/10.1109/tit.2025.3649611. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Mathlib.Analysis.InnerProductSpace.PiL2
public import Mathlib.InformationTheory.KullbackLeibler.Basic
public import Mathlib.Probability.Distributions.Bernoulli
public import TauCeti.Probability.Distributions.Categorical.Basic

import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import TauCeti.InformationTheory.KullbackLeibler.Finite

/-!
# Moment, KL-Divergence, and Simplex-Projection Bounds for Self-Consuming Estimation

Analytical, probabilistic, Kullback–Leibler perturbation, Poisson–binomial inverse-moment, and
Euclidean simplex-projection bounds (proved under standard Lean axioms) underlying the minimax
lower, upper, and oracle-assisted risk analyses of
`self-consumption_final_arxiv.tex` (`arXiv:2501.19273v4`).

## Main declarations

All declarations reside in `namespace Papers.arxiv_2501_19273`:

* `integrable_inv_add_mul_of_ae_nonneg`, `integral_inv_add_mul_le`: integrability and threshold
  upper bound $\mathbb{E}_Q[(a + b Z)^{-1}] \le Q(Z < c) / a + (a + b c)^{-1}$ for an
  a.e.-nonnegative random variable $Z$ under a probability measure $Q$.
* `integral_linear_comb_sub_sq`, `fintype_integral_linear_comb_sub_sq`: exact mean-squared-error
  identity $\mathbb{E}[(a_0 Y_0 + a_1 Y_1 - \theta)^2] = a_0^2 \mathbb{E}[(Y_0 - \theta)^2] +
  a_1^2 \mathbb{E}[(Y_1 - \theta)^2] + ((a_0 + a_1) - 1)^2 \theta^2$ for uncorrelated unbiased
  $L^2$ estimators $Y_0, Y_1$ of $\theta$, plus its finite-domain specialization.
* `min_one_inv_nat_le_two_div_succ`, `integral_inv_one_add_card_filter_le`,
  `integral_inv_one_add_card_filter_le_inv_sum`: truncated reciprocal bound
  `(if z = 0 then 1 else 1 / z) ≤ 2 / (z + 1)` and Poisson–binomial inverse-moment bounds
  $\mathbb{E}[(Z + 1)^{-1}] \le (1 - e^{-\sum_r q_r}) / (\sum_r q_r) \le (\sum_r q_r)^{-1}$.
* `klDiv_categoricalMeasure_ne_top_of_pos`, `toReal_klDiv_categoricalMeasure_le_sum_sq_div`,
  `inv_mix_sub_add_inv_mix_add_le`, `inv_one_sub_add_inv_one_add_le`: finiteness and $\chi^2$ upper
  bound $D_{\mathrm{KL}}(p \| q) \le \sum_j (p_j - q_j)^2 / q_j$ for categorical laws with
  positive reference weights, alongside paired reciprocal perturbation bounds on
  $[0, 1] \times [0, 1/4]$.
* `isComplete_euclideanStdSimplex`, `convex_euclideanStdSimplex`, `nonempty_euclideanStdSimplex`,
  `projectToStdSimplex`, `projectToStdSimplex_def`, `inner_sub_projectToStdSimplex_le_zero`,
  `sum_sq_projectToStdSimplex_sub_le`, `projectToStdSimplex_weights_of_mem`,
  `projectToStdSimplex_coe_weights`, `sum_sq_projectToStdSimplex_sub_projectToStdSimplex_le`,
  `continuous_projectToStdSimplex`, `measurable_projectToStdSimplex`: Euclidean ($\ell_2$) metric
  projection onto `Convexity.StdSimplex ℝ≥0 (Fin k)`, obtuse-angle variational inequality, exact
  $\ell_2^2$ non-expansiveness, simplex fixed-point property, continuity, and measurability.

## Source correspondence

Anchored to `self-consumption_final_arxiv.tex` (`arXiv:2501.19273v4`):

* Lemma 8 (lines 458–463):
  `integrable_inv_add_mul_of_ae_nonneg`, `integral_inv_add_mul_le`.
* Lemma 10 (lines 525–530):
  `integral_linear_comb_sub_sq`, `fintype_integral_linear_comb_sub_sq`.
* Lemma 5 upper-bound inverse-moment step (lines 598–608):
  `min_one_inv_nat_le_two_div_succ`, `integral_inv_one_add_card_filter_le`,
  `integral_inv_one_add_card_filter_le_inv_sum`.
* Theorem 1 categorical $\chi^2$ KL and reciprocal steps (lines 472–492):
  `klDiv_categoricalMeasure_ne_top_of_pos`, `toReal_klDiv_categoricalMeasure_le_sum_sq_div`,
  `inv_mix_sub_add_inv_mix_add_le`, `inv_one_sub_add_inv_one_add_le`.
* Theorem 2 & Section IV-B simplex projection (lines 286–289): `isComplete_euclideanStdSimplex`,
  `convex_euclideanStdSimplex`, `nonempty_euclideanStdSimplex`, `projectToStdSimplex`,
  `projectToStdSimplex_def`, `inner_sub_projectToStdSimplex_le_zero`,
  `sum_sq_projectToStdSimplex_sub_le`, `projectToStdSimplex_weights_of_mem`,
  `projectToStdSimplex_coe_weights`, `sum_sq_projectToStdSimplex_sub_projectToStdSimplex_le`,
  `continuous_projectToStdSimplex`, `measurable_projectToStdSimplex`.
-/

public section

open scoped ENNReal NNReal

namespace Papers.arxiv_2501_19273

open ProbabilityTheory

/-! ### 1. Inverse Linear Expectation Bound -/

/-- If `Z : Ω → ℝ` is a.e.-measurable and a.e.-nonnegative under a probability measure `Q`, and
`0 < a`, `0 ≤ b`, then `ω ↦ 1 / (a + b * Z ω)` is `Q`-integrable. -/
theorem integrable_inv_add_mul_of_ae_nonneg {Ω : Type*} [MeasurableSpace Ω]
    {Q : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure Q] {Z : Ω → ℝ}
    (hZ_meas : AEMeasurable Z Q) (hZ_nonneg : ∀ᵐ ω ∂Q, 0 ≤ Z ω) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) :
    MeasureTheory.Integrable (fun ω ↦ 1 / (a + b * Z ω)) Q := by
  have hae_meas : MeasureTheory.AEStronglyMeasurable (fun ω ↦ 1 / (a + b * Z ω)) Q :=
    ((measurable_const.div (measurable_const.add
      (measurable_const.mul measurable_id))).comp_aemeasurable hZ_meas).aestronglyMeasurable
  refine MeasureTheory.Integrable.of_bound hae_meas (1 / a) ?_
  filter_upwards [hZ_nonneg] with ω hω
  have hden : a ≤ a + b * Z ω := le_add_of_nonneg_right (mul_nonneg hb hω)
  rw [Real.norm_of_nonneg (one_div_nonneg.mpr (lt_of_lt_of_le ha hden).le)]
  exact one_div_le_one_div_of_le ha hden

/-- For any probability measure `Q`, a.e.-measurable random variable `Z : Ω → ℝ` with
`∀ᵐ ω ∂Q, 0 ≤ Z ω`, and scalars `0 < a`, `0 ≤ b`, `0 ≤ c`, the expectation of `1 / (a + b * Z ω)`
is at most `Q.real {ω | Z ω < c} / a + 1 / (a + b * c)`. -/
theorem integral_inv_add_mul_le {Ω : Type*} [MeasurableSpace Ω]
    {Q : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure Q] {Z : Ω → ℝ}
    (hZ_meas : AEMeasurable Z Q) (hZ_nonneg : ∀ᵐ ω ∂Q, 0 ≤ Z ω) {a b c : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) (hc : 0 ≤ c) :
    ∫ ω, 1 / (a + b * Z ω) ∂Q ≤ Q.real {ω | Z ω < c} / a + 1 / (a + b * c) := by
  let Z' : Ω → ℝ := hZ_meas.mk Z
  let s' : Set Ω := {ω | Z' ω < c}
  have hs' : MeasurableSet s' := measurableSet_lt hZ_meas.measurable_mk measurable_const
  have hs_ae : (s' : Set Ω) =ᵐ[Q] {ω | Z ω < c} := by
    filter_upwards [hZ_meas.ae_eq_mk] with ω hω
    simp only [s', Z', Set.mem_ofPred_eq, hω]
  let g : Ω → ℝ := fun ω ↦ s'.indicator (fun _ ↦ 1 / a) ω + 1 / (a + b * c)
  have hg_int : MeasureTheory.Integrable g Q :=
    ((MeasureTheory.integrable_const (1 / a)).indicator hs').add
      (MeasureTheory.integrable_const (1 / (a + b * c)))
  have habc_pos : 0 < a + b * c := add_pos_of_pos_of_nonneg ha (mul_nonneg hb hc)
  have hae_le : ∀ᵐ ω ∂Q, 1 / (a + b * Z ω) ≤ g ω := by
    filter_upwards [hZ_nonneg, hZ_meas.ae_eq_mk] with ω hω₀ hω_eq
    by_cases hmem : ω ∈ s'
    · have h1 : 1 / (a + b * Z ω) ≤ 1 / a :=
        one_div_le_one_div_of_le ha (le_add_of_nonneg_right (mul_nonneg hb hω₀))
      have h2 : 0 ≤ 1 / (a + b * c) := one_div_nonneg.mpr habc_pos.le
      simp only [g, Set.indicator_of_mem hmem]
      linarith
    · have hc_le : c ≤ Z ω := hω_eq ▸ not_lt.mp hmem
      simp only [g, Set.indicator_of_notMem hmem, zero_add]
      exact one_div_le_one_div_of_le habc_pos
        (add_le_add_right (mul_le_mul_of_nonneg_left hc_le hb) a)
  calc
    ∫ ω, 1 / (a + b * Z ω) ∂Q ≤ ∫ ω, g ω ∂Q :=
      MeasureTheory.integral_mono_ae
        (integrable_inv_add_mul_of_ae_nonneg hZ_meas hZ_nonneg ha hb) hg_int hae_le
    _ = (∫ ω, s'.indicator (fun _ ↦ 1 / a) ω ∂Q) + ∫ _, 1 / (a + b * c) ∂Q :=
      MeasureTheory.integral_add ((MeasureTheory.integrable_const (1 / a)).indicator hs')
        (MeasureTheory.integrable_const (1 / (a + b * c)))
    _ = Q.real s' / a + 1 / (a + b * c) := by
      rw [MeasureTheory.integral_indicator_const _ hs', MeasureTheory.integral_const,
        MeasureTheory.probReal_univ, smul_eq_mul, smul_eq_mul]
      ring
    _ = Q.real {ω | Z ω < c} / a + 1 / (a + b * c) := by
      rw [MeasureTheory.measureReal_congr hs_ae]

/-! ### 2. Uncorrelated Unbiased Linear Combination MSE -/

/-- For `L²` random variables `Y₀, Y₁ : Ω → ℝ` on a probability space `(Ω, P)` with common mean
`θ` and product expectation `∫ ω, Y₀ ω * Y₁ ω ∂P = θ ^ 2`, the mean squared error of any linear
combination `a₀ * Y₀ + a₁ * Y₁` decomposes into
`a₀ ^ 2 * ∫ (Y₀ - θ) ^ 2 + a₁ ^ 2 * ∫ (Y₁ - θ) ^ 2 + ((a₀ + a₁) - 1) ^ 2 * θ ^ 2`. -/
theorem integral_linear_comb_sub_sq {Ω : Type*} [MeasurableSpace Ω]
    {P : MeasureTheory.Measure Ω} [MeasureTheory.IsProbabilityMeasure P] {Y₀ Y₁ : Ω → ℝ}
    (hY₀_lp : MeasureTheory.MemLp Y₀ 2 P) (hY₁_lp : MeasureTheory.MemLp Y₁ 2 P) {θ : ℝ}
    (hY₀_mean : ∫ ω, Y₀ ω ∂P = θ) (hY₁_mean : ∫ ω, Y₁ ω ∂P = θ)
    (h_prod : ∫ ω, Y₀ ω * Y₁ ω ∂P = θ ^ 2) (a₀ a₁ : ℝ) :
    ∫ ω, (a₀ * Y₀ ω + a₁ * Y₁ ω - θ) ^ 2 ∂P =
      a₀ ^ 2 * (∫ ω, (Y₀ ω - θ) ^ 2 ∂P) + a₁ ^ 2 * (∫ ω, (Y₁ ω - θ) ^ 2 ∂P) +
        ((a₀ + a₁) - 1) ^ 2 * θ ^ 2 := by
  have hY₀_int : MeasureTheory.Integrable Y₀ P := hY₀_lp.integrable one_le_two
  have hY₁_int : MeasureTheory.Integrable Y₁ P := hY₁_lp.integrable one_le_two
  have hU₀_lp : MeasureTheory.MemLp (fun ω ↦ Y₀ ω - θ) 2 P :=
    hY₀_lp.sub (MeasureTheory.memLp_const θ)
  have hU₁_lp : MeasureTheory.MemLp (fun ω ↦ Y₁ ω - θ) 2 P :=
    hY₁_lp.sub (MeasureTheory.memLp_const θ)
  have hU₀_int : MeasureTheory.Integrable (fun ω ↦ Y₀ ω - θ) P := hU₀_lp.integrable one_le_two
  have hU₁_int : MeasureTheory.Integrable (fun ω ↦ Y₁ ω - θ) P := hU₁_lp.integrable one_le_two
  have hU₀_sq : MeasureTheory.Integrable (fun ω ↦ (Y₀ ω - θ) ^ 2) P := hU₀_lp.integrable_sq
  have hU₁_sq : MeasureTheory.Integrable (fun ω ↦ (Y₁ ω - θ) ^ 2) P := hU₁_lp.integrable_sq
  have hU₀U₁_int : MeasureTheory.Integrable (fun ω ↦ (Y₀ ω - θ) * (Y₁ ω - θ)) P :=
    hU₀_lp.integrable_mul hU₁_lp
  have hY₀Y₁_int : MeasureTheory.Integrable (fun ω ↦ Y₀ ω * Y₁ ω) P :=
    hY₀_lp.integrable_mul hY₁_lp
  have hU₀_zero : ∫ ω, (Y₀ ω - θ) ∂P = 0 := by
    rw [MeasureTheory.integral_sub hY₀_int (MeasureTheory.integrable_const θ), hY₀_mean,
      MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul, sub_self]
  have hU₁_zero : ∫ ω, (Y₁ ω - θ) ∂P = 0 := by
    rw [MeasureTheory.integral_sub hY₁_int (MeasureTheory.integrable_const θ), hY₁_mean,
      MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul, sub_self]
  have hcov_zero : ∫ ω, (Y₀ ω - θ) * (Y₁ ω - θ) ∂P = 0 := by
    have hexp : (fun ω ↦ (Y₀ ω - θ) * (Y₁ ω - θ)) =
        fun ω ↦ (Y₀ ω * Y₁ ω - θ * Y₀ ω) + (θ ^ 2 - θ * Y₁ ω) := by ext ω; ring
    have hi1 : MeasureTheory.Integrable (fun ω ↦ Y₀ ω * Y₁ ω - θ * Y₀ ω) P :=
      hY₀Y₁_int.sub (hY₀_int.const_mul θ)
    have hi2 : MeasureTheory.Integrable (fun ω ↦ θ ^ 2 - θ * Y₁ ω) P :=
      (MeasureTheory.integrable_const (θ ^ 2)).sub (hY₁_int.const_mul θ)
    rw [hexp, MeasureTheory.integral_add hi1 hi2,
      MeasureTheory.integral_sub hY₀Y₁_int (hY₀_int.const_mul θ),
      MeasureTheory.integral_sub (MeasureTheory.integrable_const (θ ^ 2)) (hY₁_int.const_mul θ),
      MeasureTheory.integral_const_mul, MeasureTheory.integral_const_mul,
      MeasureTheory.integral_const, MeasureTheory.probReal_univ, one_smul,
      h_prod, hY₀_mean, hY₁_mean]
    ring
  let b := ((a₀ + a₁) - 1) * θ
  have hdecomp : (fun ω ↦ (a₀ * Y₀ ω + a₁ * Y₁ ω - θ) ^ 2) = fun ω ↦
      (a₀ ^ 2 * (Y₀ ω - θ) ^ 2 + a₁ ^ 2 * (Y₁ ω - θ) ^ 2 + b ^ 2) +
        (2 * a₀ * a₁ * ((Y₀ ω - θ) * (Y₁ ω - θ)) +
          2 * a₀ * b * (Y₀ ω - θ) + 2 * a₁ * b * (Y₁ ω - θ)) := by
    ext ω; dsimp only [b]; ring
  have hm12 : MeasureTheory.Integrable
      (fun ω ↦ a₀ ^ 2 * (Y₀ ω - θ) ^ 2 + a₁ ^ 2 * (Y₁ ω - θ) ^ 2) P :=
    (hU₀_sq.const_mul (a₀ ^ 2)).add (hU₁_sq.const_mul (a₁ ^ 2))
  have hint_main : MeasureTheory.Integrable
      (fun ω ↦ a₀ ^ 2 * (Y₀ ω - θ) ^ 2 + a₁ ^ 2 * (Y₁ ω - θ) ^ 2 + b ^ 2) P :=
    hm12.add (MeasureTheory.integrable_const (b ^ 2))
  have hc12 : MeasureTheory.Integrable
      (fun ω ↦ 2 * a₀ * a₁ * ((Y₀ ω - θ) * (Y₁ ω - θ)) + 2 * a₀ * b * (Y₀ ω - θ)) P :=
    (hU₀U₁_int.const_mul (2 * a₀ * a₁)).add (hU₀_int.const_mul (2 * a₀ * b))
  have hint_cross : MeasureTheory.Integrable
      (fun ω ↦ 2 * a₀ * a₁ * ((Y₀ ω - θ) * (Y₁ ω - θ)) +
        2 * a₀ * b * (Y₀ ω - θ) + 2 * a₁ * b * (Y₁ ω - θ)) P :=
    hc12.add (hU₁_int.const_mul (2 * a₁ * b))
  rw [hdecomp, MeasureTheory.integral_add hint_main hint_cross,
    MeasureTheory.integral_add hm12 (MeasureTheory.integrable_const (b ^ 2)),
    MeasureTheory.integral_add (hU₀_sq.const_mul (a₀ ^ 2)) (hU₁_sq.const_mul (a₁ ^ 2)),
    MeasureTheory.integral_add hc12 (hU₁_int.const_mul (2 * a₁ * b)),
    MeasureTheory.integral_add (hU₀U₁_int.const_mul (2 * a₀ * a₁))
      (hU₀_int.const_mul (2 * a₀ * b))]
  simp only [MeasureTheory.integral_const_mul, MeasureTheory.integral_const,
    MeasureTheory.probReal_univ, one_smul, hcov_zero, hU₀_zero, hU₁_zero]
  dsimp only [b]
  ring

/-- Finite-domain specialization of `integral_linear_comb_sub_sq`: on a finite measurable space with
measurable singletons, square-integrability holds automatically for any `Y₀, Y₁ : Ω → ℝ`. -/
theorem fintype_integral_linear_comb_sub_sq {Ω : Type*} [Finite Ω] [MeasurableSpace Ω]
    [MeasurableSingletonClass Ω] {P : MeasureTheory.Measure Ω}
    [MeasureTheory.IsProbabilityMeasure P] {Y₀ Y₁ : Ω → ℝ} {θ : ℝ}
    (hY₀_mean : ∫ ω, Y₀ ω ∂P = θ) (hY₁_mean : ∫ ω, Y₁ ω ∂P = θ)
    (h_prod : ∫ ω, Y₀ ω * Y₁ ω ∂P = θ ^ 2) (a₀ a₁ : ℝ) :
    ∫ ω, (a₀ * Y₀ ω + a₁ * Y₁ ω - θ) ^ 2 ∂P =
      a₀ ^ 2 * (∫ ω, (Y₀ ω - θ) ^ 2 ∂P) + a₁ ^ 2 * (∫ ω, (Y₁ ω - θ) ^ 2 ∂P) +
        ((a₀ + a₁) - 1) ^ 2 * θ ^ 2 :=
  integral_linear_comb_sub_sq MeasureTheory.MemLp.of_discrete MeasureTheory.MemLp.of_discrete
    hY₀_mean hY₁_mean h_prod a₀ a₁

/-! ### 3. Poisson–Binomial Inverse Moment Bound -/

/-- For every natural number `z`, the truncated reciprocal `if z = 0 then 1 else 1 / z` is bounded
above by `2 / (z + 1)`. -/
theorem min_one_inv_nat_le_two_div_succ (z : ℕ) :
    (if z = 0 then (1 : ℝ) else 1 / (z : ℝ)) ≤ 2 / ((z : ℝ) + 1) := by
  rcases z with _ | n
  · norm_num
  · simp only [Nat.succ_ne_zero, ↓reduceIte]
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    push_cast
    linarith

private lemma bernoulliMeasure_false_true_real_singleton {q : ℝ} (hq : q ∈ Set.Icc (0 : ℝ) 1)
    (b : Bool) :
    (bernoulliMeasure false true ⟨q, hq⟩).real {b} = if b = false then q else 1 - q := by
  cases b <;> simp

/-- Under an independent product of Bernoulli laws on `ι → Bool` where coordinate `r` takes value
`false` with probability `q r ∈ [0, 1]` and `0 < ∑ r, q r`, the expected inverse count
`∫ w, 1 / (#{r | w r = false} + 1)` is at most `(1 - exp (-∑ r, q r)) / (∑ r, q r)`. -/
theorem integral_inv_one_add_card_filter_le {ι : Type*} [Fintype ι] {q : ι → ℝ}
    (hq : ∀ r, q r ∈ Set.Icc (0 : ℝ) 1) (hsum : 0 < ∑ r : ι, q r) :
    ∫ w, 1 / (((Finset.univ.filter fun r ↦ w r = false).card : ℝ) + 1)
        ∂(MeasureTheory.Measure.pi fun r ↦ bernoulliMeasure false true ⟨q r, hq r⟩) ≤
      (1 - Real.exp (-∑ r : ι, q r)) / (∑ r : ι, q r) := by
  classical
  let μ : MeasureTheory.Measure (ι → Bool) :=
    MeasureTheory.Measure.pi fun r ↦ bernoulliMeasure false true ⟨q r, hq r⟩
  let z : (ι → Bool) → ℕ := fun w ↦ (Finset.univ.filter fun r ↦ w r = false).card
  let S : ℝ := ∑ r : ι, q r
  have hμ_real : ∀ w : ι → Bool,
      μ.real {w} = ∏ r : ι, (if w r = false then q r else 1 - q r) := by
    intro w
    have hset : ({w} : Set (ι → Bool)) = Set.univ.pi fun r ↦ {w r} := by ext; simp [funext_iff]
    rw [MeasureTheory.measureReal_def, hset, MeasureTheory.Measure.pi_pi, ENNReal.toReal_prod]
    exact Finset.prod_congr rfl fun r _ ↦ bernoulliMeasure_false_true_real_singleton (hq r) (w r)
  have hinv_int : ∀ n : ℕ, 1 / ((n : ℝ) + 1) = ∫ u in (0 : ℝ)..1, u ^ n := by
    intro n
    have hn_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hd : ∀ u ∈ Set.uIcc (0 : ℝ) 1,
        HasDerivAt (fun x : ℝ ↦ x ^ (n + 1) / ((n : ℝ) + 1)) (u ^ n) u := by
      intro u _
      have h1 := (hasDerivAt_pow (n + 1) u).div_const ((n : ℝ) + 1)
      push_cast at h1
      exact h1.congr_deriv (by field_simp [hn_pos.ne'])
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hd
      ((continuous_pow n).intervalIntegrable 0 1)]
    simp [zero_pow (Nat.succ_ne_zero n)]
  have hint_eq :
      ∫ w, 1 / (((Finset.univ.filter fun r ↦ w r = false).card : ℝ) + 1) ∂μ =
        ∫ u in (0 : ℝ)..1, ∏ r : ι, (1 - q r * (1 - u)) := by
    rw [MeasureTheory.integral_fintype (μ := μ) MeasureTheory.Integrable.of_finite]
    simp only [smul_eq_mul]
    calc
      ∑ w : ι → Bool, μ.real {w} * (1 / ((z w : ℝ) + 1))
        = ∑ w : ι → Bool, ∫ u in (0 : ℝ)..1, μ.real {w} * u ^ z w :=
          Finset.sum_congr rfl fun w _ ↦ by
            rw [hinv_int (z w), ← intervalIntegral.integral_const_mul]
      _ = ∫ u in (0 : ℝ)..1, ∑ w : ι → Bool, μ.real {w} * u ^ z w :=
          (intervalIntegral.integral_finsetSum fun w _ ↦
            (continuous_const.mul (continuous_pow (z w))).intervalIntegrable 0 1).symm
      _ = ∫ u in (0 : ℝ)..1, ∏ r : ι, (1 - q r * (1 - u)) := by
          refine intervalIntegral.integral_congr fun u _ ↦ ?_
          have hsum_prod : (∑ w : ι → Bool, μ.real {w} * u ^ z w) =
              ∑ w : ι → Bool, ∏ r : ι, (if w r = false then q r * u else 1 - q r) := by
            refine Finset.sum_congr rfl fun w _ ↦ ?_
            have hpow : u ^ z w = ∏ r : ι, (if w r = false then u else 1) := by
              simp [z, Finset.prod_ite]
            rw [hμ_real w, hpow, ← Finset.prod_mul_distrib]
            exact Finset.prod_congr rfl fun r _ ↦ by split_ifs <;> ring
          rw [hsum_prod,
            ← Fintype.prod_sum (fun (r : ι) (b : Bool) ↦ if b = false then q r * u else 1 - q r)]
          refine Finset.prod_congr rfl fun r _ ↦ ?_
          rw [Fintype.sum_bool]
          have ht : (if true = false then q r * u else 1 - q r) = 1 - q r := by simp
          have hf : (if false = false then q r * u else 1 - q r) = q r * u := by simp
          rw [ht, hf]
          ring
  have hprod_le : ∀ u ∈ Set.Icc (0 : ℝ) 1,
      ∏ r : ι, (1 - q r * (1 - u)) ≤ Real.exp (-S * (1 - u)) := by
    intro u hu
    calc
      ∏ r : ι, (1 - q r * (1 - u))
        ≤ ∏ r : ι, Real.exp (-(q r * (1 - u))) :=
          Finset.prod_le_prod₀
            (fun r _ ↦ by nlinarith [(hq r).1, (hq r).2, hu.1, hu.2])
            (fun r _ ↦ by linarith [Real.add_one_le_exp (-(q r * (1 - u)))])
      _ = Real.exp (∑ r : ι, -(q r * (1 - u))) := (Real.exp_sum Finset.univ _).symm
      _ = Real.exp (-S * (1 - u)) := by
          congr 1; simp only [S, Finset.sum_mul, ← Finset.sum_neg_distrib, neg_mul]
  have hexp_int :
      ∫ u in (0 : ℝ)..1, Real.exp (-S * (1 - u)) = (1 - Real.exp (-S)) / S := by
    let F : ℝ → ℝ := fun u ↦ Real.exp (-S * (1 - u)) / S
    have hderiv : ∀ u ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Real.exp (-S * (1 - u))) u := by
      intro u _
      have hlin : HasDerivAt (fun x : ℝ ↦ -S * (1 - x)) S u := by
        simpa using ((hasDerivAt_const u (1 : ℝ)).sub (hasDerivAt_id u)).const_mul (-S)
      exact (((Real.hasDerivAt_exp _).comp u hlin).div_const S).congr_deriv
        (mul_div_cancel_right₀ _ hsum.ne')
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      ((by fun_prop : Continuous fun x : ℝ ↦ Real.exp (-S * (1 - x))).intervalIntegrable 0 1)]
    simp only [F, sub_self, mul_zero, Real.exp_zero, sub_zero, mul_one, sub_div]
  rw [hint_eq, ← hexp_int]
  exact intervalIntegral.integral_mono_on zero_le_one
    ((by fun_prop : Continuous fun u : ℝ ↦ ∏ r : ι, (1 - q r * (1 - u))).intervalIntegrable 0 1)
    ((by fun_prop : Continuous fun u : ℝ ↦ Real.exp (-S * (1 - u))).intervalIntegrable 0 1)
    hprod_le

/-- Under an independent product of Bernoulli laws on `ι → Bool` where coordinate `r` takes value
`false` with probability `q r ∈ [0, 1]` and `0 < ∑ r, q r`, the expected inverse count
`∫ w, 1 / (#{r | w r = false} + 1)` is bounded above by `1 / (∑ r, q r)`. -/
theorem integral_inv_one_add_card_filter_le_inv_sum {ι : Type*} [Fintype ι] {q : ι → ℝ}
    (hq : ∀ r, q r ∈ Set.Icc (0 : ℝ) 1) (hsum : 0 < ∑ r : ι, q r) :
    ∫ w, 1 / (((Finset.univ.filter fun r ↦ w r = false).card : ℝ) + 1)
        ∂(MeasureTheory.Measure.pi fun r ↦ bernoulliMeasure false true ⟨q r, hq r⟩) ≤
      1 / (∑ r : ι, q r) :=
  (integral_inv_one_add_card_filter_le hq hsum).trans
    (div_le_div_of_nonneg_right (by linarith [Real.exp_pos (-∑ r : ι, q r)]) hsum.le)

/-! ### 4. Categorical Chi-Squared KL Upper Bound and Reciprocal Inequalities -/

private lemma klFun_le_sq_sub_one {x : ℝ} (hx : 0 ≤ x) :
    InformationTheory.klFun x ≤ (x - 1) ^ 2 := by
  rcases eq_or_lt_of_le hx with rfl | hx_pos
  · rw [InformationTheory.klFun_zero]; norm_num
  · rw [InformationTheory.klFun_apply]
    linarith [mul_le_mul_of_nonneg_left (Real.log_le_sub_one_of_pos hx_pos) hx_pos.le]

private lemma categoricalMeasure_singleton_ne_zero_of_pos {k : ℕ}
    {q : Convexity.StdSimplex ℝ≥0 (Fin k)} (hq_pos : ∀ j : Fin k, 0 < (q.weights j : ℝ))
    (j : Fin k) :
    TauCeti.Probability.categoricalMeasure q {j} ≠ 0 := by
  rw [TauCeti.Probability.categoricalMeasure_singleton]
  exact ENNReal.coe_ne_zero.mpr (by exact_mod_cast (hq_pos j).ne')

/-- If every coordinate weight of `q : Convexity.StdSimplex ℝ≥0 (Fin k)` is strictly positive, then
the Kullback–Leibler divergence from `categoricalMeasure p` to `categoricalMeasure q` is finite. -/
theorem klDiv_categoricalMeasure_ne_top_of_pos {k : ℕ}
    (p q : Convexity.StdSimplex ℝ≥0 (Fin k)) (hq_pos : ∀ j : Fin k, 0 < (q.weights j : ℝ)) :
    InformationTheory.klDiv (TauCeti.Probability.categoricalMeasure p)
      (TauCeti.Probability.categoricalMeasure q) ≠ ⊤ := by
  rw [TauCeti.klDiv_eq_ofReal_sum_log_singleton
    (categoricalMeasure_singleton_ne_zero_of_pos hq_pos)]
  exact ENNReal.ofReal_ne_top

/-- Chi-squared upper bound on finite categorical relative entropy: if every coordinate weight of
`q : Convexity.StdSimplex ℝ≥0 (Fin k)` is strictly positive, then `(klDiv p q).toReal` is at most
`∑ j, (p.weights j - q.weights j) ^ 2 / q.weights j`. -/
theorem toReal_klDiv_categoricalMeasure_le_sum_sq_div {k : ℕ}
    (p q : Convexity.StdSimplex ℝ≥0 (Fin k)) (hq_pos : ∀ j : Fin k, 0 < (q.weights j : ℝ)) :
    (InformationTheory.klDiv (TauCeti.Probability.categoricalMeasure p)
      (TauCeti.Probability.categoricalMeasure q)).toReal ≤
      ∑ j : Fin k, ((p.weights j : ℝ) - (q.weights j : ℝ)) ^ 2 / (q.weights j : ℝ) := by
  rw [TauCeti.klDiv_eq_sum_klFun_singleton (categoricalMeasure_singleton_ne_zero_of_pos hq_pos),
    ENNReal.toReal_sum]
  · refine Finset.sum_le_sum fun j _ ↦ ?_
    simp only [TauCeti.Probability.categoricalMeasure_singleton]
    rw [ENNReal.toReal_mul, ENNReal.toReal_div, ENNReal.coe_toReal, ENNReal.coe_toReal]
    have hqj_pos : 0 < (q.weights j : ℝ) := hq_pos j
    have hratio_nonneg : 0 ≤ (p.weights j : ℝ) / (q.weights j : ℝ) :=
      div_nonneg (NNReal.coe_nonneg _) hqj_pos.le
    rw [ENNReal.toReal_ofReal (InformationTheory.klFun_nonneg hratio_nonneg)]
    calc
      InformationTheory.klFun ((p.weights j : ℝ) / (q.weights j : ℝ)) * (q.weights j : ℝ)
        ≤ ((p.weights j : ℝ) / (q.weights j : ℝ) - 1) ^ 2 * (q.weights j : ℝ) :=
          mul_le_mul_of_nonneg_right (klFun_le_sq_sub_one hratio_nonneg) hqj_pos.le
      _ = ((p.weights j : ℝ) - (q.weights j : ℝ)) ^ 2 / (q.weights j : ℝ) := by
          field_simp [hqj_pos.ne']
  · intro j _
    simp only [TauCeti.Probability.categoricalMeasure_singleton]
    exact ENNReal.mul_ne_top ENNReal.ofReal_ne_top ENNReal.coe_ne_top

/-- Paired mixture reciprocal upper bound: for `α ∈ [0, 1]` and `δ ∈ [0, 1 / 4]`,
`1 / (α * (1 - δ) + (1 - α) * (3 / 4 + δ)) + 1 / (α * (1 + δ) + (1 - α) * (3 / 4 - δ))` is at most
`2 / (9 / 16 - δ ^ 2)`. -/
theorem inv_mix_sub_add_inv_mix_add_le {α δ : ℝ} (hα : α ∈ Set.Icc (0 : ℝ) 1)
    (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    1 / (α * (1 - δ) + (1 - α) * (3 / 4 + δ)) +
        1 / (α * (1 + δ) + (1 - α) * (3 / 4 - δ)) ≤
      2 / (9 / 16 - δ ^ 2) := by
  rcases hα with ⟨hα0, hα1⟩
  rcases hδ with ⟨hδ0, hδ1⟩
  have hd1 : 0 < α * (1 - δ) + (1 - α) * (3 / 4 + δ) := by nlinarith
  have hd2 : 0 < α * (1 + δ) + (1 - α) * (3 / 4 - δ) := by nlinarith
  have hd3 : 0 < 9 / 16 - δ ^ 2 := by nlinarith
  rw [div_add_div _ _ hd1.ne' hd2.ne', div_le_div_iff₀ (mul_pos hd1 hd2) hd3]
  let A : ℝ := 3 / 4 + α / 4
  let B : ℝ := 1 - 2 * α
  have hprod : (α * (1 - δ) + (1 - α) * (3 / 4 + δ)) *
      (α * (1 + δ) + (1 - α) * (3 / 4 - δ)) = A ^ 2 - B ^ 2 * δ ^ 2 := by dsimp [A, B]; ring
  have hsum_num : 1 * (α * (1 + δ) + (1 - α) * (3 / 4 - δ)) +
      (α * (1 - δ) + (1 - α) * (3 / 4 + δ)) * 1 = 2 * A := by dsimp [A]; ring
  rw [hsum_num, hprod]
  have hBδ : B ^ 2 * δ ^ 2 ≤ δ ^ 2 :=
    mul_le_of_le_one_left (sq_nonneg δ) (by dsimp [B]; nlinarith)
  have hAA : 9 / 64 ≤ A * (A - 9 / 16) := by dsimp [A]; nlinarith
  have hδA : δ ^ 2 * (1 - A) ≤ 1 / 64 := by dsimp [A]; nlinarith
  linarith

/-- Symmetric reciprocal upper bound: for `δ ∈ [0, 1 / 4]`,
`1 / (1 - δ) + 1 / (1 + δ) ≤ 2 / (9 / 16 - δ ^ 2)`. -/
theorem inv_one_sub_add_inv_one_add_le {δ : ℝ} (hδ : δ ∈ Set.Icc (0 : ℝ) (1 / 4)) :
    1 / (1 - δ) + 1 / (1 + δ) ≤ 2 / (9 / 16 - δ ^ 2) := by
  simpa using inv_mix_sub_add_inv_mix_add_le (α := 1) ⟨zero_le_one, le_rfl⟩ hδ

/-! ### 5. Euclidean Projection onto `Convexity.StdSimplex ℝ≥0 (Fin k)` -/

private lemma isClosed_euclideanStdSimplex (k : ℕ) :
    IsClosed {x : EuclideanSpace ℝ (Fin k) | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1} := by
  have h_eq : {x : EuclideanSpace ℝ (Fin k) | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1} =
      (⋂ j : Fin k, {x : EuclideanSpace ℝ (Fin k) | 0 ≤ x j}) ∩
        {x : EuclideanSpace ℝ (Fin k) | ∑ j, x j = 1} := by ext; simp
  rw [h_eq]
  exact (isClosed_iInter fun j ↦ isClosed_le continuous_const (PiLp.continuous_apply 2 _ j)).inter
    (isClosed_eq (by fun_prop) continuous_const)

/-- Completeness of the standard probability simplex in `EuclideanSpace ℝ (Fin k)`. -/
theorem isComplete_euclideanStdSimplex (k : ℕ) :
    IsComplete {x : EuclideanSpace ℝ (Fin k) | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1} :=
  (isClosed_euclideanStdSimplex k).isComplete

/-- Convexity of the standard probability simplex in `EuclideanSpace ℝ (Fin k)`. -/
theorem convex_euclideanStdSimplex (k : ℕ) :
    Convex ℝ {x : EuclideanSpace ℝ (Fin k) | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1} := by
  rintro x ⟨hx0, hx1⟩ y ⟨hy0, hy1⟩ a b ha hb hab
  refine ⟨fun j ↦ add_nonneg (mul_nonneg ha (hx0 j)) (mul_nonneg hb (hy0 j)), ?_⟩
  simp only [PiLp.add_apply, PiLp.smul_apply, smul_eq_mul, Finset.sum_add_distrib,
    ← Finset.mul_sum, hx1, hy1, mul_one, hab]

/-- Nonemptiness of the standard probability simplex in `EuclideanSpace ℝ (Fin k)` for `k ≠ 0`. -/
theorem nonempty_euclideanStdSimplex (k : ℕ) [NeZero k] :
    ({x : EuclideanSpace ℝ (Fin k) | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1}).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin k ↦ 1 / (k : ℝ)), fun _ ↦ by positivity, ?_⟩
  simp [Finset.sum_const, nsmul_eq_mul, Nat.cast_ne_zero.mpr (NeZero.ne k)]

/-- Closest-point Euclidean ($\ell_2$) metric projection of `v : Fin k → ℝ` onto
`Convexity.StdSimplex ℝ≥0 (Fin k)`. -/
@[expose] noncomputable def projectToStdSimplex {k : ℕ} [NeZero k] (v : Fin k → ℝ) :
    Convexity.StdSimplex ℝ≥0 (Fin k) :=
  let hproj := exists_norm_eq_iInf_of_complete_convex (nonempty_euclideanStdSimplex k)
    (isComplete_euclideanStdSimplex k) (convex_euclideanStdSimplex k) (WithLp.toLp 2 v)
  let w := Classical.choose hproj
  let hw := (Classical.choose_spec hproj).1
  { weights := Finsupp.equivFunOnFinite.symm fun j ↦ Real.toNNReal (w j)
    nonneg := fun _ ↦ bot_le
    total := by
      rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.coe_equivFunOnFinite_symm]
      refine NNReal.coe_injective ?_
      rw [NNReal.coe_sum, NNReal.coe_one, ← hw.2]
      exact Finset.sum_congr rfl fun j _ ↦ Real.coe_toNNReal (w j) (hw.1 j) }

/-- Explicit Hilbert-projection formula for `projectToStdSimplex`. -/
theorem projectToStdSimplex_def {k : ℕ} [NeZero k] (v : Fin k → ℝ) :
    projectToStdSimplex v =
      let hproj := exists_norm_eq_iInf_of_complete_convex (nonempty_euclideanStdSimplex k)
        (isComplete_euclideanStdSimplex k) (convex_euclideanStdSimplex k) (WithLp.toLp 2 v)
      let w := Classical.choose hproj
      let hw := (Classical.choose_spec hproj).1
      { weights := Finsupp.equivFunOnFinite.symm fun j ↦ Real.toNNReal (w j)
        nonneg := fun _ ↦ bot_le
        total := by
          rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.coe_equivFunOnFinite_symm]
          refine NNReal.coe_injective ?_
          rw [NNReal.coe_sum, NNReal.coe_one, ← hw.2]
          exact Finset.sum_congr rfl fun j _ ↦ Real.coe_toNNReal (w j) (hw.1 j) } :=
  rfl

/-- Obtuse-angle variational inequality for `projectToStdSimplex`: for any `v : Fin k → ℝ` and any
`z` in the real standard simplex, `∑ j, (v j - (projectToStdSimplex v)_j) *
(z j - (projectToStdSimplex v)_j) ≤ 0`. -/
theorem inner_sub_projectToStdSimplex_le_zero {k : ℕ} [NeZero k] (v : Fin k → ℝ)
    {z : Fin k → ℝ} (hz : z ∈ {x : Fin k → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1}) :
    ∑ j : Fin k, (v j - ((projectToStdSimplex v).weights j : ℝ)) *
        (z j - ((projectToStdSimplex v).weights j : ℝ)) ≤ 0 := by
  let hproj := exists_norm_eq_iInf_of_complete_convex (nonempty_euclideanStdSimplex k)
    (isComplete_euclideanStdSimplex k) (convex_euclideanStdSimplex k) (WithLp.toLp 2 v)
  let w : EuclideanSpace ℝ (Fin k) := Classical.choose hproj
  have hw_spec := Classical.choose_spec hproj
  have hw_weights : ∀ j : Fin k, ((projectToStdSimplex v).weights j : ℝ) = w j := fun j ↦ by
    rw [projectToStdSimplex_def]; exact Real.coe_toNNReal (w j) (hw_spec.1.1 j)
  have hvi : inner ℝ (WithLp.toLp 2 v - w) (WithLp.toLp 2 z - w) ≤ 0 :=
    (norm_eq_iInf_iff_real_inner_le_zero (convex_euclideanStdSimplex k) hw_spec.1).mp hw_spec.2
      (WithLp.toLp 2 z) hz
  rw [PiLp.inner_apply] at hvi
  refine (le_of_eq (Finset.sum_congr rfl fun j _ ↦ ?_)).trans hvi
  rw [hw_weights j]; simp [mul_comm]

/-- Exact $\ell_2^2$ non-expansiveness of `projectToStdSimplex` toward any simplex point `p`:
`∑ j, ((projectToStdSimplex v).weights j - p.weights j) ^ 2 ≤ ∑ j, (v j - p.weights j) ^ 2`. -/
theorem sum_sq_projectToStdSimplex_sub_le {k : ℕ} [NeZero k] (v : Fin k → ℝ)
    (p : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    ∑ j : Fin k, (((projectToStdSimplex v).weights j : ℝ) - (p.weights j : ℝ)) ^ 2 ≤
      ∑ j : Fin k, (v j - (p.weights j : ℝ)) ^ 2 := by
  let w : Fin k → ℝ := fun j ↦ ((projectToStdSimplex v).weights j : ℝ)
  let y : Fin k → ℝ := fun j ↦ (p.weights j : ℝ)
  have hvi : ∑ j : Fin k, (v j - w j) * (y j - w j) ≤ 0 :=
    inner_sub_projectToStdSimplex_le_zero v ⟨fun j ↦ NNReal.coe_nonneg _, p.sum_coe_weights⟩
  have hnonneg : 0 ≤ ∑ j : Fin k, (v j - w j) ^ 2 :=
    Finset.sum_nonneg fun j _ ↦ sq_nonneg (v j - w j)
  have hident : (∑ j : Fin k, (v j - y j) ^ 2) =
      (∑ j : Fin k, (v j - w j) ^ 2) - 2 * (∑ j : Fin k, (v j - w j) * (y j - w j)) +
        (∑ j : Fin k, (w j - y j) ^ 2) := by
    rw [Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- `projectToStdSimplex` fixes any vector `v : Fin k → ℝ` whose coordinates are nonnegative and
sum to `1`. -/
theorem projectToStdSimplex_weights_of_mem {k : ℕ} [NeZero k] {v : Fin k → ℝ}
    (hv : v ∈ {x : Fin k → ℝ | (∀ j, 0 ≤ x j) ∧ ∑ j, x j = 1}) (j : Fin k) :
    ((projectToStdSimplex v).weights j : ℝ) = v j := by
  let p : Convexity.StdSimplex ℝ≥0 (Fin k) :=
    { weights := Finsupp.equivFunOnFinite.symm fun i ↦ Real.toNNReal (v i)
      nonneg := fun _ ↦ bot_le
      total := by
        rw [Finsupp.sum_fintype _ _ (fun _ ↦ rfl), Finsupp.coe_equivFunOnFinite_symm]
        exact NNReal.coe_injective (by
          rw [NNReal.coe_sum, NNReal.coe_one, ← hv.2]
          exact Finset.sum_congr rfl fun i _ ↦ Real.coe_toNNReal (v i) (hv.1 i)) }
  have hp : ∀ i : Fin k, (p.weights i : ℝ) = v i := fun i ↦ Real.coe_toNNReal (v i) (hv.1 i)
  have hsq := sum_sq_projectToStdSimplex_sub_le v p
  simp only [hp, sub_self, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow,
    Finset.sum_const_zero] at hsq
  have hzero : ∑ i : Fin k, (((projectToStdSimplex v).weights i : ℝ) - v i) ^ 2 = 0 :=
    le_antisymm hsq (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
  exact sub_eq_zero.mp (sq_eq_zero_iff.mp
    ((Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).mp hzero j (Finset.mem_univ j)))

/-- Projecting the real weight vector of `p : Convexity.StdSimplex ℝ≥0 (Fin k)` recovers `p`. -/
@[simp]
theorem projectToStdSimplex_coe_weights {k : ℕ} [NeZero k]
    (p : Convexity.StdSimplex ℝ≥0 (Fin k)) :
    projectToStdSimplex (fun j ↦ (p.weights j : ℝ)) = p := by
  ext j : 2
  exact NNReal.coe_injective (projectToStdSimplex_weights_of_mem
    ⟨fun i ↦ NNReal.coe_nonneg (p.weights i), p.sum_coe_weights⟩ j)

/-- Two-point Euclidean ($\ell_2^2$) contraction of `projectToStdSimplex`:
`∑ j, ((projectToStdSimplex u)_j - (projectToStdSimplex v)_j) ^ 2 ≤ ∑ j, (u j - v j) ^ 2`. -/
theorem sum_sq_projectToStdSimplex_sub_projectToStdSimplex_le {k : ℕ} [NeZero k]
    (u v : Fin k → ℝ) :
    ∑ j : Fin k,
        (((projectToStdSimplex u).weights j : ℝ) -
          ((projectToStdSimplex v).weights j : ℝ)) ^ 2 ≤
      ∑ j : Fin k, (u j - v j) ^ 2 := by
  let wu : Fin k → ℝ := fun j ↦ ((projectToStdSimplex u).weights j : ℝ)
  let wv : Fin k → ℝ := fun j ↦ ((projectToStdSimplex v).weights j : ℝ)
  have hvi_u := inner_sub_projectToStdSimplex_le_zero u
    ⟨fun _ ↦ NNReal.coe_nonneg _, (projectToStdSimplex v).sum_coe_weights⟩
  have hvi_v := inner_sub_projectToStdSimplex_le_zero v
    ⟨fun _ ↦ NNReal.coe_nonneg _, (projectToStdSimplex u).sum_coe_weights⟩
  have hnonneg : 0 ≤ ∑ j : Fin k, ((u j - v j) - (wu j - wv j)) ^ 2 :=
    Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hident : (∑ j : Fin k, (u j - v j) ^ 2) - (∑ j : Fin k, (wu j - wv j) ^ 2) =
      (∑ j : Fin k, ((u j - v j) - (wu j - wv j)) ^ 2) -
        2 * (∑ j : Fin k, (u j - wu j) * (wv j - wu j)) -
        2 * (∑ j : Fin k, (v j - wv j) * (wu j - wv j)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib,
      ← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl fun _ _ ↦ by ring
  linarith

/-- Continuity of `projectToStdSimplex : (Fin k → ℝ) → Convexity.StdSimplex ℝ≥0 (Fin k)`. -/
@[fun_prop]
theorem continuous_projectToStdSimplex {k : ℕ} [NeZero k] :
    Continuous (projectToStdSimplex (k := k)) := by
  rw [Convexity.StdSimplex.continuous_iff_toFun_comp_weights_nnreal, continuous_pi_iff]
  intro j
  have h_eq : (fun a : Fin k → ℝ ↦ ((projectToStdSimplex a).weights : Fin k → ℝ≥0) j) =
      fun a ↦ Real.toNNReal ((projectToStdSimplex a).weights j : ℝ) :=
    funext fun _ ↦ Real.toNNReal_coe.symm
  rw [h_eq]
  refine continuous_real_toNNReal.comp (Metric.continuous_iff.mpr fun u ε hε ↦ ?_)
  have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (NeZero.pos k)
  refine ⟨ε / Real.sqrt k, div_pos hε (Real.sqrt_pos.mpr hk_pos), fun v hdist ↦ ?_⟩
  rw [Real.dist_eq]
  have hcoord := Finset.single_le_sum
    (f := fun i : Fin k ↦
      (((projectToStdSimplex v).weights i : ℝ) - ((projectToStdSimplex u).weights i : ℝ)) ^ 2)
    (fun _ _ ↦ sq_nonneg _) (Finset.mem_univ j)
  have hsum_uv : ∑ i : Fin k, (v i - u i) ^ 2 < ε ^ 2 := by
    calc
      ∑ i : Fin k, (v i - u i) ^ 2 < ∑ _ : Fin k, (ε ^ 2 / k) :=
        Finset.sum_lt_sum_of_nonempty Finset.univ_nonempty fun i _ ↦ by
          have hi : |v i - u i| < ε / Real.sqrt k :=
            ((Real.dist_eq _ _).symm ▸ dist_le_pi_dist v u i).trans_lt hdist
          have hsq : |v i - u i| ^ 2 < (ε / Real.sqrt k) ^ 2 := sq_lt_sq.mpr (by
            rw [abs_abs, abs_of_pos (div_pos hε (Real.sqrt_pos.mpr hk_pos))]; exact hi)
          rwa [sq_abs, div_pow, Real.sq_sqrt hk_pos.le] at hsq
      _ = ε ^ 2 := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        exact mul_div_cancel₀ _ hk_pos.ne'
  have habs_lt := sq_lt_sq.mp
    ((hcoord.trans (sum_sq_projectToStdSimplex_sub_projectToStdSimplex_le v u)).trans_lt hsum_uv)
  rwa [abs_of_pos hε] at habs_lt

/-- Measurability of `projectToStdSimplex : (Fin k → ℝ) → Convexity.StdSimplex ℝ≥0 (Fin k)`. -/
@[fun_prop]
theorem measurable_projectToStdSimplex {k : ℕ} [NeZero k] :
    Measurable (projectToStdSimplex (k := k)) :=
  continuous_projectToStdSimplex.measurable

end Papers.arxiv_2501_19273
