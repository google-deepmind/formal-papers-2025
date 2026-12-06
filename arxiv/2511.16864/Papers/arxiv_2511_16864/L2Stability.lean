module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Leighton Barnes, Alex Dytso, "Functional
   uniqueness and stability of Gaussian priors in optimal L1 estimation", arXiv:2511.16864 (v1),
   https://arxiv.org/abs/2511.16864. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_16864.CharacteristicFourier
public import PaperLib.Probability.Cdf.LevyDistance
public import PaperLib.Probability.CentralLimitTheorem.FejerEsseen.Smoothing
public import PaperLib.Probability.Moments.ConditionalCovariance
public import Mathlib.Probability.Distributions.Gaussian.Real

import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Real
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod

/-!
# Quantitative $L^2$ Stability of Gaussian Priors under Approximate Conditional-Mean Linearity

This module formalizes Section 3.1 (Theorem 1) of
`arxiv.tex` under standard Lean axioms, building on the
characteristic-function and Fourier-synthesis results in
`Papers.arxiv_2511_16864.CharacteristicFourier`.

In the additive standard Gaussian observation model $Y = X + Z$ with $X \perp Z$ and
$Z \sim \mathcal{N}(0, 1)$, if the posterior mean $\mathbb{E}[X \mid Y]$ is close in $L^2$ to the
linear estimator $a Y$ with $a = v / (1 + v)$, then the characteristic function $\phi_X$ is
quantitatively close to $\tau \mapsto e^{-v \tau^2 / 2}$, and Esseen's smoothing inequality
together with a Dawson-integral bound yields an explicit rate for the Lévy distance
$\mathsf{Levy}(P_X, \mathcal{N}(0, v))$ (as well as exact equality $P_X = \mathcal{N}(0, v)$ when
the $L^2$ approximation error vanishes).

## Main declarations

* `Papers.arxiv_2511_16864.levyDist_le_of_forall_abs_cdf_sub_le`:
  comparison inequality $\mathsf{Levy}(\mu, \nu) \le \sup_x |F_\mu(x) - F_\nu(x)|$.
* `Papers.arxiv_2511_16864.norm_charFun_sub_exp_le_of_l2_condExp_approx`:
  characteristic-function stability bound
  $|\phi_X(\tau) - e^{-v \tau^2 / 2}| \le \sqrt{\varepsilon} (1 + v) |\tau| e^{\tau^2 / 2}$
  from $\mathbb{E}[(a Y - \mathbb{E}[X \mid Y])^2] \le \varepsilon$.
* `Papers.arxiv_2511_16864.intervalIntegral_exp_half_sq_le`,
  `Papers.arxiv_2511_16864.setIntegral_Ioc_exp_half_sq_le`,
  `Papers.arxiv_2511_16864.setIntegral_Icc_exp_half_sq_le`:
  Dawson-type integral bounds $\int_0^T e^{\omega^2 / 2} \, d\omega \le e^{T^2 / 2}$ and
  $\int_{-T}^T e^{\omega^2 / 2} \, d\omega \le 2 e^{T^2 / 2}$.
* `Papers.arxiv_2511_16864.abs_cdf_sub_cdf_gaussianReal_le_of_l2_condExp_approx`,
  `Papers.arxiv_2511_16864.l2LevyRate`,
  `Papers.arxiv_2511_16864.abs_cdf_sub_gaussianReal_le_l2LevyRate`,
  `Papers.arxiv_2511_16864.levyDist_gaussianReal_le_l2LevyRate`,
  `Papers.arxiv_2511_16864.levyDist_gaussianReal_le_iInf_l2LevyRate`,
  `Papers.arxiv_2511_16864.levyDist_gaussianReal_variance_le_iInf_l2LevyRate`:
  quantitative Kolmogorov–Smirnov and Lévy stability bounds for near-linear $L^2$ conditional
  expectations.
* `Papers.arxiv_2511_16864.eq_gaussianReal_of_l2_condExp_eq_zero`,
  `Papers.arxiv_2511_16864.levyDist_gaussianReal_eq_zero_of_l2_condExp_eq_zero`:
  exact $\varepsilon = 0$ case of Theorem 1 yielding $P_X = \mathcal{N}(0, v)$ and
  $\mathsf{Levy}(P_X, \mathcal{N}(0, v)) = 0$.
* `Papers.arxiv_2511_16864.exists_l2Stability_witness`:
  concrete non-vacuity witness on $\Omega = \mathbb{R} \times \mathbb{R}$ equipped with
  $\mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$, including exact vanishing of the $L^2$
  conditional-expectation approximation error.
-/

public section

noncomputable section

open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal NNReal Topology

namespace Papers.arxiv_2511_16864

private lemma norm_cexp_ofReal_mul_ofReal_mul_I (t x : ℝ) :
    ‖Complex.exp ((t : ℂ) * (x : ℂ) * Complex.I)‖ = 1 := by
  rw [show (t : ℂ) * (x : ℂ) * Complex.I = ((t * x : ℝ) : ℂ) * Complex.I by push_cast; ring]
  exact Complex.norm_exp_ofReal_mul_I (t * x)

private lemma isProbabilityMeasure_map_of_aemeasurable {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X : Ω → ℝ} (hX : AEMeasurable X P) :
    IsProbabilityMeasure (Measure.map X P) :=
  ⟨by rw [Measure.map_apply_of_aemeasurable hX MeasurableSet.univ, Set.preimage_univ, measure_univ]⟩

private lemma memLp_condExpGiven {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} {W X : Ω → ℝ} (hX : MemLp X 2 P) : MemLp (condExpGiven W X P) 2 P := by
  rw [condExpGiven_def]; exact hX.condExp one_le_two

private lemma charFun_gaussianReal_zero (v : ℝ≥0) (t : ℝ) :
    charFun (gaussianReal 0 v) t = Complex.exp (-(((v : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2)) := by
  rw [charFun_gaussianReal]; congr 1; simp

private lemma memLp_two_of_map_eq_gaussianReal {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} {Z : Ω → ℝ} (hZm : Measurable Z) (hZ : Measure.map Z P = gaussianReal 0 1) :
    MemLp Z 2 P := by
  have hid : MemLp id 2 (gaussianReal 0 1) := memLp_id_gaussianReal' 2 (by norm_num)
  rw [← hZ] at hid; exact (memLp_map_measure_iff aestronglyMeasurable_id hZm.aemeasurable).mp hid

/-! ### 3. Quantitative $L^2$ Stability and Theorem 1 -/

/-- The Lévy distance between two Borel measures on `ℝ` is bounded above by any nonnegative
uniform bound on the difference of their cumulative distribution functions
(`levyDist μ ν ≤ sup_x |cdf μ x - cdf ν x|`). -/
theorem levyDist_le_of_forall_abs_cdf_sub_le (μ ν : Measure ℝ) {B : ℝ} (hB : 0 ≤ B)
    (h : ∀ x : ℝ, |cdf μ x - cdf ν x| ≤ B) : levyDist μ ν ≤ B := by
  refine levyDist_le_of_forall_cdf_nonneg hB fun x ↦ ?_
  have hx := abs_le.mp (h x)
  have hmono := monotone_cdf μ
  have h1 : cdf μ (x - B) ≤ cdf μ x := hmono (by linarith)
  have h2 : cdf μ x ≤ cdf μ (x + B) := hmono (by linarith)
  exact ⟨by linarith, by linarith⟩

private lemma sq_integral_abs_le_integral_sq {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) :
    (∫ ω, |f ω| ∂P) ^ 2 ≤ ∫ ω, f ω ^ 2 ∂P := by
  set c : ℝ := ∫ ω, |f ω| ∂P
  have hf_abs : Integrable (fun ω ↦ |f ω|) P := (hf.integrable one_le_two).norm
  have hf_sq : Integrable (fun ω ↦ f ω ^ 2) P := hf.integrable_sq
  have h_nonneg : 0 ≤ ∫ ω, (|f ω| - c) ^ 2 ∂P := integral_nonneg fun _ ↦ sq_nonneg _
  have h_expand : (∫ ω, (|f ω| - c) ^ 2 ∂P) = (∫ ω, f ω ^ 2 ∂P) - 2 * c * c + c ^ 2 := by
    have hpt : (fun ω ↦ (|f ω| - c) ^ 2) = fun ω ↦ (f ω ^ 2 - (2 * c) * |f ω|) + c ^ 2 := by
      ext ω; calc (|f ω| - c) ^ 2 = |f ω| ^ 2 - (2 * c) * |f ω| + c ^ 2 := by ring
        _ = (f ω ^ 2 - (2 * c) * |f ω|) + c ^ 2 := by rw [sq_abs]
    have h1 : (∫ ω, ((f ω ^ 2 - (2 * c) * |f ω|) + c ^ 2) ∂P) =
        (∫ ω, (f ω ^ 2 - (2 * c) * |f ω|) ∂P) + ∫ _ : Ω, c ^ 2 ∂P :=
      integral_add (hf_sq.sub (hf_abs.const_mul (2 * c))) (integrable_const (c ^ 2))
    have h2 : (∫ ω, (f ω ^ 2 - (2 * c) * |f ω|) ∂P) =
        (∫ ω, f ω ^ 2 ∂P) - ∫ ω, (2 * c) * |f ω| ∂P :=
      integral_sub hf_sq (hf_abs.const_mul (2 * c))
    rw [hpt, h1, h2, integral_const_mul, integral_const, probReal_univ, one_smul]
  linarith

private lemma integral_abs_le_sqrt_of_integral_sq_le {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {f : Ω → ℝ} (hf : MemLp f 2 P) {ε : ℝ}
    (hε : ∫ ω, f ω ^ 2 ∂P ≤ ε) : ∫ ω, |f ω| ∂P ≤ Real.sqrt ε := by
  have hnn : 0 ≤ ∫ ω, |f ω| ∂P := integral_nonneg fun _ ↦ abs_nonneg _
  rw [← Real.sqrt_sq hnn]
  exact Real.sqrt_le_sqrt ((sq_integral_abs_le_integral_sq hf).trans hε)

private lemma norm_charFun_sub_exp_le_of_l2_condExp_approx_nonneg {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hXm : Measurable X) (hZm : Measurable Z) (hX : MemLp X 2 P) (hXZ : IndepFun X Z P)
    (hZ : Measure.map Z P = gaussianReal 0 1) {σSq ε : ℝ} (hσ : 0 ≤ σSq)
    (happrox : ∫ ω, ((σSq / (1 + σSq)) * (X ω + Z ω) -
      condExpGiven (fun ω' ↦ X ω' + Z ω') X P ω) ^ 2 ∂P ≤ ε)
    {τ : ℝ} (hτ : 0 ≤ τ) :
    ‖charFun (Measure.map X P) τ - Complex.exp (-((σSq : ℂ) * (τ : ℂ) ^ 2 / 2))‖ ≤
      Real.sqrt ε * (1 + σSq) * |τ| * Real.exp (τ ^ 2 / 2) := by
  set a : ℝ := σSq / (1 + σSq)
  let Y : Ω → ℝ := fun ω ↦ X ω + Z ω
  have hYm : Measurable Y := hXm.add hZm
  have hσ1_pos : 0 < 1 + σSq := by linarith
  let K : ℝ → ℂ := fun t ↦
    Complex.exp (((σSq + 1 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2 - (σSq : ℂ) * (τ : ℂ) ^ 2 / 2)
  let gHat : ℝ → ℂ := Set.indicator (Set.Icc 0 τ) K
  let g : ℝ → ℂ := fun y ↦ ∫ t : ℝ, gHat t * Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)
  have hK_cont : Continuous K := by dsimp only [K]; fun_prop
  have hgHat_int : Integrable gHat volume :=
    (hK_cont.continuousOn.integrableOn_Icc).integrable_indicator measurableSet_Icc
  have hK_norm : ∀ t ∈ Set.Icc 0 τ, ‖K t‖ ≤ Real.exp (τ ^ 2 / 2) := fun t ht ↦ by
    have hK_eq : K t = ((Real.exp ((σSq + 1) * t ^ 2 / 2 - σSq * τ ^ 2 / 2) : ℝ) : ℂ) := by
      dsimp only [K]; rw [Complex.ofReal_exp]; congr 1; push_cast; ring
    rw [hK_eq, Complex.norm_real, Real.norm_of_nonneg (Real.exp_nonneg _), Real.exp_le_exp]
    have htsq : t ^ 2 ≤ τ ^ 2 :=
      sq_le_sq.mpr (by rw [abs_of_nonneg ht.1, abs_of_nonneg hτ]; exact ht.2)
    linarith [mul_le_mul_of_nonneg_left htsq (by linarith : 0 ≤ σSq + 1)]
  have hgHat_norm : ∀ t : ℝ, ‖gHat t‖ ≤ Set.indicator (Set.Icc 0 τ)
      (fun _ : ℝ ↦ Real.exp (τ ^ 2 / 2)) t := fun t ↦ by
    by_cases ht : t ∈ Set.Icc 0 τ <;> simp [gHat, ht, hK_norm]
  have hg_cont : Continuous g := by
    dsimp only [g]
    refine MeasureTheory.continuous_of_dominated (bound := fun t ↦ ‖gHat t‖)
      (fun y ↦ (hgHat_int.aestronglyMeasurable).mul (by fun_prop))
      (fun y ↦ ae_of_all _ fun t ↦ by rw [norm_mul, norm_cexp_ofReal_mul_ofReal_mul_I, mul_one])
      hgHat_int.norm (ae_of_all _ fun t ↦ by fun_prop)
  have hg_bound : ∀ y : ℝ, ‖g y‖ ≤ |τ| * Real.exp (τ ^ 2 / 2) := fun y ↦ by
    have h1 : ‖g y‖ ≤ ∫ t : ℝ, ‖gHat t * Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)‖ :=
      norm_integral_le_integral_norm _
    have h2 : (∫ t : ℝ, ‖gHat t * Complex.exp ((t : ℂ) * (y : ℂ) * Complex.I)‖) =
        ∫ t : ℝ, ‖gHat t‖ := integral_congr_ae (ae_of_all _ fun t ↦ by
      dsimp only; rw [norm_mul, norm_cexp_ofReal_mul_ofReal_mul_I, mul_one])
    have h_ind_int : Integrable (Set.indicator (Set.Icc 0 τ)
        (fun _ : ℝ ↦ Real.exp (τ ^ 2 / 2))) volume :=
      (integrableOn_const (hs := measure_Icc_lt_top.ne)).integrable_indicator measurableSet_Icc
    have h3 : (∫ t : ℝ, ‖gHat t‖) ≤
        ∫ t : ℝ, Set.indicator (Set.Icc 0 τ) (fun _ : ℝ ↦ Real.exp (τ ^ 2 / 2)) t :=
      integral_mono hgHat_int.norm h_ind_int hgHat_norm
    have h4 : (∫ t : ℝ, Set.indicator (Set.Icc 0 τ) (fun _ : ℝ ↦ Real.exp (τ ^ 2 / 2)) t) =
        |τ| * Real.exp (τ ^ 2 / 2) := by
      rw [integral_indicator measurableSet_Icc, setIntegral_const, Real.volume_real_Icc,
        sub_zero, max_eq_left hτ, smul_eq_mul, abs_of_nonneg hτ]
    exact h1.trans (h2.trans_le (h3.trans_eq h4))
  have hgY_lp : MemLp (g ∘ Y) 2 P := MemLp.of_bound
    (hg_cont.measurable.comp hYm).aestronglyMeasurable
    (|τ| * Real.exp (τ ^ 2 / 2)) (ae_of_all _ fun ω ↦ hg_bound (Y ω))
  have horth : ∫ ω, ((X ω - condExpGiven Y X P ω : ℝ) : ℂ) * g (Y ω) ∂P = 0 :=
    integral_sub_condExpGiven_mul_comp_eq_zero hYm hX hg_cont.measurable hgY_lp
  have hY_lp : MemLp Y 2 P := hX.add (memLp_two_of_map_eq_gaussianReal hZm hZ)
  have hD_lp : MemLp (fun ω ↦ a * Y ω - condExpGiven Y X P ω) 2 P :=
    (hY_lp.const_mul a).sub (memLp_condExpGiven hX)
  have hE_lp : MemLp (fun ω ↦ condExpGiven Y X P ω - a * Y ω) 2 P :=
    (memLp_condExpGiven hX).sub (hY_lp.const_mul a)
  have hres_lp : MemLp (fun ω ↦ X ω - condExpGiven Y X P ω) 2 P := hX.sub (memLp_condExpGiven hX)
  have hres_meas : AEStronglyMeasurable (fun ω ↦ ((X ω - condExpGiven Y X P ω : ℝ) : ℂ)) P :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hres_lp.aestronglyMeasurable
  have hE_meas : AEStronglyMeasurable (fun ω ↦ ((condExpGiven Y X P ω - a * Y ω : ℝ) : ℂ)) P :=
    Complex.continuous_ofReal.comp_aestronglyMeasurable hE_lp.aestronglyMeasurable
  have hint_orth :
      Integrable (fun ω ↦ ((X ω - condExpGiven Y X P ω : ℝ) : ℂ) * g (Y ω)) P :=
    (hres_lp.norm.integrable_mul hgY_lp.norm).mono' (hres_meas.mul hgY_lp.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, norm_mul, Complex.norm_real]; exact le_rfl)
  have hint_err :
      Integrable (fun ω ↦ ((condExpGiven Y X P ω - a * Y ω : ℝ) : ℂ) * g (Y ω)) P :=
    (hE_lp.norm.integrable_mul hgY_lp.norm).mono' (hE_meas.mul hgY_lp.aestronglyMeasurable)
      (ae_of_all _ fun ω ↦ by
        simp only [Pi.mul_apply, Function.comp_apply, norm_mul, Complex.norm_real]; exact le_rfl)
  have hsplit_orth : (∫ ω, ((X ω - a * Y ω : ℝ) : ℂ) * g (Y ω) ∂P) =
      ∫ ω, ((condExpGiven Y X P ω - a * Y ω : ℝ) : ℂ) * g (Y ω) ∂P := by
    have hfun : (fun ω ↦ ((X ω - a * Y ω : ℝ) : ℂ) * g (Y ω)) =
        fun ω ↦ ((X ω - condExpGiven Y X P ω : ℝ) : ℂ) * g (Y ω) +
          ((condExpGiven Y X P ω - a * Y ω : ℝ) : ℂ) * g (Y ω) := by ext ω; push_cast; ring
    rw [hfun, integral_add hint_orth hint_err, horth, zero_add]
  have h_upper : ‖∫ ω, ((X ω - a * Y ω : ℝ) : ℂ) * g (Y ω) ∂P‖ ≤
      Real.sqrt ε * (|τ| * Real.exp (τ ^ 2 / 2)) := by
    rw [hsplit_orth]; refine (norm_integral_le_integral_norm _).trans ?_
    have hmono : (∫ ω, ‖((condExpGiven Y X P ω - a * Y ω : ℝ) : ℂ) * g (Y ω)‖ ∂P) ≤
        ∫ ω, |a * Y ω - condExpGiven Y X P ω| * (|τ| * Real.exp (τ ^ 2 / 2)) ∂P := by
      refine integral_mono hint_err.norm
        (((hD_lp.integrable one_le_two).norm).mul_const (|τ| * Real.exp (τ ^ 2 / 2))) fun ω ↦ ?_
      dsimp only; rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_sub_comm]
      exact mul_le_mul_of_nonneg_left (hg_bound (Y ω)) (abs_nonneg _)
    rw [integral_mul_const] at hmono
    exact hmono.trans (mul_le_mul_of_nonneg_right
      (integral_abs_le_sqrt_of_integral_sq_le hD_lp happrox) (by positivity))
  have h_prop2 : (∫ ω, ((X ω - a * Y ω : ℝ) : ℂ) * g (Y ω) ∂P) =
      (-Complex.I) * ∫ t : ℝ,
        gHat t * tildeCharFun (Measure.map X P) σSq t * Complex.exp (-((t : ℂ) ^ 2 / 2)) :=
    integral_sub_mul_fourierSynthesis_eq hXm hZm (hX.integrable one_le_two) hXZ hZ hσ1_pos.ne'
      hgHat_int
  have h_fourier_eval :
      (∫ t : ℝ, gHat t * tildeCharFun (Measure.map X P) σSq t * Complex.exp (-((t : ℂ) ^ 2 / 2))) =
        ((1 + σSq : ℝ) : ℂ)⁻¹ * Complex.exp (-((σSq : ℂ) * (τ : ℂ) ^ 2 / 2)) *
          ∫ t in (0 : ℝ)..τ, Complex.exp ((σSq : ℂ) * (t : ℂ) ^ 2 / 2) *
            (charFunDeriv (Measure.map X P) t +
              (σSq : ℂ) * (t : ℂ) * charFun (Measure.map X P) t) := by
    have hind : (fun t : ℝ ↦
        gHat t * tildeCharFun (Measure.map X P) σSq t * Complex.exp (-((t : ℂ) ^ 2 / 2))) =
        Set.indicator (Set.Icc 0 τ) (fun t : ℝ ↦
          (((1 + σSq : ℝ) : ℂ)⁻¹ * Complex.exp (-((σSq : ℂ) * (τ : ℂ) ^ 2 / 2))) *
            (Complex.exp ((σSq : ℂ) * (t : ℂ) ^ 2 / 2) *
              (charFunDeriv (Measure.map X P) t +
                (σSq : ℂ) * (t : ℂ) * charFun (Measure.map X P) t))) := by
      ext t; by_cases ht : t ∈ Set.Icc 0 τ
      · simp only [gHat, K, ht, Set.indicator_of_mem, tildeCharFun_apply]
        have hexp :
            Complex.exp (((σSq + 1 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2 - (σSq : ℂ) * (τ : ℂ) ^ 2 / 2) *
                Complex.exp (-((t : ℂ) ^ 2 / 2)) =
              Complex.exp (-((σSq : ℂ) * (τ : ℂ) ^ 2 / 2)) *
                Complex.exp ((σSq : ℂ) * (t : ℂ) ^ 2 / 2) := by
          rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; push_cast; ring
        calc Complex.exp (((σSq + 1 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2 - (σSq : ℂ) * (τ : ℂ) ^ 2 / 2) *
              (((1 + σSq : ℝ) : ℂ)⁻¹ * (charFunDeriv (Measure.map X P) t +
                (σSq : ℂ) * (t : ℂ) * charFun (Measure.map X P) t)) *
              Complex.exp (-((t : ℂ) ^ 2 / 2)) =
            ((1 + σSq : ℝ) : ℂ)⁻¹ * (Complex.exp (((σSq + 1 : ℝ) : ℂ) * (t : ℂ) ^ 2 / 2 -
                (σSq : ℂ) * (τ : ℂ) ^ 2 / 2) * Complex.exp (-((t : ℂ) ^ 2 / 2))) *
              (charFunDeriv (Measure.map X P) t +
                (σSq : ℂ) * (t : ℂ) * charFun (Measure.map X P) t) := by ring
          _ = (((1 + σSq : ℝ) : ℂ)⁻¹ * Complex.exp (-((σSq : ℂ) * (τ : ℂ) ^ 2 / 2))) *
              (Complex.exp ((σSq : ℂ) * (t : ℂ) ^ 2 / 2) *
                (charFunDeriv (Measure.map X P) t +
                  (σSq : ℂ) * (t : ℂ) * charFun (Measure.map X P) t)) := by rw [hexp]; ring
      · simp [gHat, ht]
    rw [hind, integral_indicator measurableSet_Icc, integral_const_mul,
      integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le hτ]
  have h_lower : ‖∫ ω, ((X ω - a * Y ω : ℝ) : ℂ) * g (Y ω) ∂P‖ =
      (1 + σSq)⁻¹ *
        ‖charFun (Measure.map X P) τ - Complex.exp (-((σSq : ℂ) * (τ : ℂ) ^ 2 / 2))‖ := by
    rw [h_prop2, h_fourier_eval, norm_mul, norm_neg, Complex.norm_I, one_mul, norm_mul, norm_mul,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg hσ1_pos.le,
      show ‖Complex.exp (-((σSq : ℂ) * (τ : ℂ) ^ 2 / 2))‖ = Real.exp (-(σSq * τ ^ 2 / 2)) by
        rw [show -((σSq : ℂ) * (τ : ℂ) ^ 2 / 2) = ((-(σSq * τ ^ 2 / 2) : ℝ) : ℂ) by
          push_cast; ring, ← Complex.ofReal_exp, Complex.norm_real,
          Real.norm_of_nonneg (Real.exp_nonneg _)],
      mul_assoc, ← norm_charFun_map_sub_exp_eq (hX.integrable one_le_two) σSq τ]
  rw [h_lower, inv_mul_le_iff₀ hσ1_pos] at h_upper; linarith

/-- **Characteristic-function stability bound under $L^2$ approximate linearity of the conditional
mean**: in the additive standard Gaussian model $Y = X + Z$ with $X \perp Z$ and
$Z \sim \mathcal{N}(0, 1)$, if $a = \sigma^2 / (1 + \sigma^2)$ with $\sigma^2 \ge 0$ and
$\mathbb{E}[(a Y - \mathbb{E}[X \mid Y])^2] \le \varepsilon$, then for every $\tau \in \mathbb{R}$,
$\|\phi_X(\tau) - e^{-\sigma^2 \tau^2 / 2}\|
  \le \sqrt{\varepsilon} (1 + \sigma^2) |\tau| e^{\tau^2 / 2}$. -/
theorem norm_charFun_sub_exp_le_of_l2_condExp_approx {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ} (hXm : Measurable X)
    (hZm : Measurable Z) (hX : MemLp X 2 P) (hXZ : IndepFun X Z P)
    (hZ : Measure.map Z P = gaussianReal 0 1) {σSq ε : ℝ} (hσ : 0 ≤ σSq)
    (happrox : ∫ ω, ((σSq / (1 + σSq)) * (X ω + Z ω) -
      condExpGiven (fun ω' ↦ X ω' + Z ω') X P ω) ^ 2 ∂P ≤ ε)
    (τ : ℝ) :
    ‖charFun (Measure.map X P) τ - Complex.exp (-((σSq : ℂ) * (τ : ℂ) ^ 2 / 2))‖ ≤
      Real.sqrt ε * (1 + σSq) * |τ| * Real.exp (τ ^ 2 / 2) := by
  rcases le_or_gt 0 τ with hτ | hτ
  · exact norm_charFun_sub_exp_le_of_l2_condExp_approx_nonneg hXm hZm hX hXZ hZ hσ happrox hτ
  · have hneg := norm_charFun_sub_exp_le_of_l2_condExp_approx_nonneg hXm hZm hX hXZ hZ hσ happrox
      (neg_nonneg.mpr hτ.le)
    have hnorm_symm :
        ‖charFun (Measure.map X P) (-τ) -
            Complex.exp (-((σSq : ℂ) * ((-τ : ℝ) : ℂ) ^ 2 / 2))‖ =
          ‖charFun (Measure.map X P) τ - Complex.exp (-((σSq : ℂ) * (τ : ℂ) ^ 2 / 2))‖ := by
      have hexp_conj : Complex.exp (-((σSq : ℂ) * ((-τ : ℝ) : ℂ) ^ 2 / 2)) =
          (starRingEnd ℂ) (Complex.exp (-((σSq : ℂ) * (τ : ℂ) ^ 2 / 2))) := by
        have hreal : -((σSq : ℂ) * ((-τ : ℝ) : ℂ) ^ 2 / 2) =
            ((-(σSq * τ ^ 2 / 2) : ℝ) : ℂ) := by push_cast; ring
        have hreal' : -((σSq : ℂ) * (τ : ℂ) ^ 2 / 2) =
            ((-(σSq * τ ^ 2 / 2) : ℝ) : ℂ) := by push_cast; ring
        rw [hreal, hreal', ← Complex.exp_conj, Complex.conj_ofReal]
      rw [charFun_neg, hexp_conj, ← map_sub, RCLike.norm_conj]
    simpa only [hnorm_symm, abs_neg, neg_sq] using hneg

/-- **Dawson integral bound on `0..T`**: for every `0 ≤ T`,
`∫ ω in 0..T, Real.exp (ω ^ 2 / 2) ≤ Real.exp (T ^ 2 / 2)`. -/
theorem intervalIntegral_exp_half_sq_le {T : ℝ} (hT : 0 ≤ T) :
    ∫ ω in (0 : ℝ)..T, Real.exp (ω ^ 2 / 2) ≤ Real.exp (T ^ 2 / 2) := by
  have hcont_exp : Continuous (fun ω : ℝ ↦ Real.exp (ω ^ 2 / 2)) := by fun_prop
  have hcont_mexp : Continuous (fun ω : ℝ ↦ ω * Real.exp (ω ^ 2 / 2)) := by fun_prop
  have h_le_one : ∀ {u : ℝ}, 0 ≤ u → u ≤ 1 →
      ∫ ω in (0 : ℝ)..u, Real.exp (ω ^ 2 / 2) ≤ Real.exp (u ^ 2 / 2) := fun {u} hu0 hu1 ↦ by
    have hmono : (∫ ω in (0 : ℝ)..u, Real.exp (ω ^ 2 / 2)) ≤
        ∫ _ in (0 : ℝ)..u, Real.exp (u ^ 2 / 2) := by
      refine intervalIntegral.integral_mono_on hu0 (hcont_exp.intervalIntegrable 0 u)
        intervalIntegrable_const fun ω hω ↦ Real.exp_le_exp.mpr ?_
      have hsq : ω ^ 2 ≤ u ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_nonneg hω.1, abs_of_nonneg hu0]; exact hω.2)
      linarith
    rw [intervalIntegral.integral_const, sub_zero, smul_eq_mul] at hmono
    exact hmono.trans (mul_le_of_le_one_left (Real.exp_nonneg _) hu1)
  rcases le_or_gt T 1 with hT1 | hT1
  · exact h_le_one hT hT1
  · have hsplit : (∫ ω in (0 : ℝ)..T, Real.exp (ω ^ 2 / 2)) =
        (∫ ω in (0 : ℝ)..1, Real.exp (ω ^ 2 / 2)) + ∫ ω in (1 : ℝ)..T, Real.exp (ω ^ 2 / 2) :=
      (intervalIntegral.integral_add_adjacent_intervals
        (hcont_exp.intervalIntegrable 0 1) (hcont_exp.intervalIntegrable 1 T)).symm
    have h01 : (∫ ω in (0 : ℝ)..1, Real.exp (ω ^ 2 / 2)) ≤ Real.exp (1 ^ 2 / 2) :=
      h_le_one zero_le_one le_rfl
    have h1T_mono : (∫ ω in (1 : ℝ)..T, Real.exp (ω ^ 2 / 2)) ≤
        ∫ ω in (1 : ℝ)..T, ω * Real.exp (ω ^ 2 / 2) :=
      intervalIntegral.integral_mono_on hT1.le (hcont_exp.intervalIntegrable 1 T)
        (hcont_mexp.intervalIntegrable 1 T) fun ω hω ↦
          le_mul_of_one_le_left (Real.exp_nonneg _) hω.1
    have h1T_ftc : (∫ ω in (1 : ℝ)..T, ω * Real.exp (ω ^ 2 / 2)) =
        Real.exp (T ^ 2 / 2) - Real.exp (1 ^ 2 / 2) := by
      refine intervalIntegral.integral_eq_sub_of_hasDerivAt
        (f := fun ω : ℝ ↦ Real.exp (ω ^ 2 / 2)) (f' := fun ω : ℝ ↦ ω * Real.exp (ω ^ 2 / 2))
        (fun ω _ ↦ ?_) (hcont_mexp.intervalIntegrable 1 T)
      have hsq : HasDerivAt (fun u : ℝ ↦ u ^ 2 / 2) ω ω := by
        convert ((hasDerivAt_pow 2 ω).div_const (2 : ℝ)) using 1; ring
      simpa only [mul_comm (Real.exp _)] using hsq.exp
    linarith

/-- **Dawson integral bound on `Set.Ioc 0 T`**: for every `0 ≤ T`,
`∫ ω in Set.Ioc 0 T, Real.exp (ω ^ 2 / 2) ≤ Real.exp (T ^ 2 / 2)`. -/
theorem setIntegral_Ioc_exp_half_sq_le {T : ℝ} (hT : 0 ≤ T) :
    ∫ ω in Set.Ioc 0 T, Real.exp (ω ^ 2 / 2) ≤ Real.exp (T ^ 2 / 2) := by
  rw [← intervalIntegral.integral_of_le hT]; exact intervalIntegral_exp_half_sq_le hT

/-- **Dawson integral bound on `Set.Icc (-T) T`**: for every `0 ≤ T`,
`∫ ω in Set.Icc (-T) T, Real.exp (ω ^ 2 / 2) ≤ 2 * Real.exp (T ^ 2 / 2)`. -/
theorem setIntegral_Icc_exp_half_sq_le {T : ℝ} (hT : 0 ≤ T) :
    ∫ ω in Set.Icc (-T) T, Real.exp (ω ^ 2 / 2) ≤ 2 * Real.exp (T ^ 2 / 2) := by
  have hcont_exp : Continuous (fun ω : ℝ ↦ Real.exp (ω ^ 2 / 2)) := by fun_prop
  rw [integral_Icc_eq_integral_Ioc, ← intervalIntegral.integral_of_le (by linarith : -T ≤ T),
    ← intervalIntegral.integral_add_adjacent_intervals
      (a := -T) (b := 0) (c := T) (hcont_exp.intervalIntegrable (-T) 0)
      (hcont_exp.intervalIntegrable 0 T)]
  have hneg : (∫ ω in (-T)..(0 : ℝ), Real.exp (ω ^ 2 / 2)) =
      ∫ ω in (0 : ℝ)..T, Real.exp (ω ^ 2 / 2) := by
    have hc := (intervalIntegral.integral_comp_neg (fun ω : ℝ ↦ Real.exp (ω ^ 2 / 2))
      (a := 0) (b := T)).symm
    rw [neg_zero] at hc; exact hc.trans (intervalIntegral.integral_congr fun ω _ ↦ by simp)
  rw [hneg, ← two_mul]
  exact mul_le_mul_of_nonneg_left (intervalIntegral_exp_half_sq_le hT) zero_le_two

/-- **Bandwidth-$T$ Kolmogorov–Smirnov bound from Esseen's smoothing inequality and the Dawson
bound**: for `v ≠ 0`, `a = v / (1 + v)`, `0 < T`, and
`∫ ω, (a * (X ω + Z ω) - condExpGiven (X + Z) X P ω)^2 ∂P ≤ ε`,
for every `x : ℝ`: `|cdf (Measure.map X P) x - cdf (gaussianReal 0 v) x|` is bounded by
`(Real.sqrt ε * (1 + v) / π) * 2 * exp (T^2 / 2) + 24 / (π * T * Real.sqrt (2 * π * v))`. -/
theorem abs_cdf_sub_cdf_gaussianReal_le_of_l2_condExp_approx {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ} (hXm : Measurable X)
    (hZm : Measurable Z) (hX : MemLp X 2 P) (hXZ : IndepFun X Z P)
    (hZ : Measure.map Z P = gaussianReal 0 1) {v : ℝ≥0} (hv : v ≠ 0) {ε T : ℝ} (hT : 0 < T)
    (happrox : ∫ ω, (((v : ℝ) / (1 + (v : ℝ))) * (X ω + Z ω) -
      condExpGiven (fun ω' ↦ X ω' + Z ω') X P ω) ^ 2 ∂P ≤ ε)
    (x : ℝ) :
    |cdf (Measure.map X P) x - cdf (gaussianReal 0 v) x| ≤
      (Real.sqrt ε * (1 + (v : ℝ)) / Real.pi) * 2 * Real.exp (T ^ 2 / 2) +
        24 / (Real.pi * T * Real.sqrt (2 * Real.pi * (v : ℝ))) := by
  have : IsProbabilityMeasure (Measure.map X P) :=
    isProbabilityMeasure_map_of_aemeasurable hXm.aemeasurable
  let f : ℝ → ℝ := fun t ↦ ‖charFun (Measure.map X P) t - charFun (gaussianReal 0 v) t‖ / t
  let B : ℝ → ℝ := fun t ↦ (Real.sqrt ε * (1 + (v : ℝ))) * Real.exp (t ^ 2 / 2)
  have hB_int : IntegrableOn B (Set.Ioc 0 T) :=
    (by fun_prop : Continuous B).continuousOn.integrableOn_Icc.mono_set Set.Ioc_subset_Icc_self
  have hf_le_B : ∀ t ∈ Set.Ioc 0 T, f t ≤ B t := fun t ht ↦ by
    dsimp only [f, B]; rw [charFun_gaussianReal_zero v t, div_le_iff₀ ht.1]
    have hcf :=
      norm_charFun_sub_exp_le_of_l2_condExp_approx hXm hZm hX hXZ hZ v.coe_nonneg happrox t
    rw [abs_of_pos ht.1] at hcf; linarith
  have hf_int : IntegrableOn f (Set.Ioc 0 T) := by
    refine hB_int.mono'
      ((((measurable_charFun.sub measurable_charFun).norm).div measurable_id).aestronglyMeasurable)
      ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
    rw [Real.norm_eq_abs, abs_of_nonneg (div_nonneg (norm_nonneg _) ht.1.le)]
    exact hf_le_B t ht
  have hesseen := abs_cdf_sub_cdf_gaussianReal_le (Measure.map X P) 0 hv hT hf_int x
  have hint_le :
      (∫ t in Set.Ioc 0 T, f t) ≤ (Real.sqrt ε * (1 + (v : ℝ))) * Real.exp (T ^ 2 / 2) := by
    calc (∫ t in Set.Ioc 0 T, f t) ≤ ∫ t in Set.Ioc 0 T, B t :=
        setIntegral_mono_on hf_int hB_int measurableSet_Ioc hf_le_B
      _ = (Real.sqrt ε * (1 + (v : ℝ))) * ∫ t in Set.Ioc 0 T, Real.exp (t ^ 2 / 2) := by
        dsimp only [B]; exact integral_const_mul _ _
      _ ≤ (Real.sqrt ε * (1 + (v : ℝ))) * Real.exp (T ^ 2 / 2) :=
        mul_le_mul_of_nonneg_left (setIntegral_Ioc_exp_half_sq_le hT.le) (by positivity)
  have hpi : 0 ≤ 2 / Real.pi := by positivity
  have h1 := mul_le_mul_of_nonneg_left hint_le hpi
  have h2 : 2 / Real.pi * ((Real.sqrt ε * (1 + (v : ℝ))) * Real.exp (T ^ 2 / 2)) +
        24 * (Real.sqrt (2 * Real.pi * (v : ℝ)))⁻¹ / (Real.pi * T) =
      (Real.sqrt ε * (1 + (v : ℝ)) / Real.pi) * 2 * Real.exp (T ^ 2 / 2) +
        24 / (Real.pi * T * Real.sqrt (2 * Real.pi * (v : ℝ))) := by ring
  linarith

/-- Quantitative rate function from Section 3.1 Theorem 1 for the Lévy distance between `P_X` and
`N(0, σSq)` under $L^2$ conditional-mean error `ε` and tuning parameter `δ > 0`. -/
def l2LevyRate (σSq ε δ : ℝ) : ℝ :=
  (2 * (1 + σSq) / Real.pi) * ε ^ (δ / (2 * (1 + δ))) +
    24 / (Real.pi * Real.sqrt ((2 * Real.pi * σSq / (1 + δ)) * Real.log (1 / ε)))

/-- Definitional unfolding of `l2LevyRate`. -/
theorem l2LevyRate_def (σSq ε δ : ℝ) :
    l2LevyRate σSq ε δ =
      (2 * (1 + σSq) / Real.pi) * ε ^ (δ / (2 * (1 + δ))) +
        24 / (Real.pi * Real.sqrt ((2 * Real.pi * σSq / (1 + δ)) * Real.log (1 / ε))) := by
  rw [l2LevyRate]

/-- Evaluation of `l2LevyRate`. -/
@[simp, grind =]
theorem l2LevyRate_apply (σSq ε δ : ℝ) :
    l2LevyRate σSq ε δ =
      (2 * (1 + σSq) / Real.pi) * ε ^ (δ / (2 * (1 + δ))) +
        24 / (Real.pi * Real.sqrt ((2 * Real.pi * σSq / (1 + δ)) * Real.log (1 / ε))) := by
  rw [l2LevyRate]

/-- For `0 ≤ σSq`, `0 < ε`, and `δ`, `l2LevyRate σSq ε δ` is nonnegative. -/
theorem l2LevyRate_nonneg {σSq ε : ℝ} (hσ : 0 ≤ σSq) (hε : 0 < ε) (δ : ℝ) :
    0 ≤ l2LevyRate σSq ε δ := by
  rw [l2LevyRate_apply]
  have h1 : 0 ≤ (2 * (1 + σSq) / Real.pi) * ε ^ (δ / (2 * (1 + δ))) :=
    mul_nonneg (by positivity) (Real.rpow_nonneg hε.le _)
  have h2 : 0 ≤ 24 / (Real.pi * Real.sqrt ((2 * Real.pi * σSq / (1 + δ)) * Real.log (1 / ε))) :=
    div_nonneg (by positivity) (mul_nonneg Real.pi_pos.le (Real.sqrt_nonneg _))
  linarith

/-- **Pointwise-in-`δ` Kolmogorov–Smirnov bound of Theorem 1**: for `v ≠ 0`, `0 < ε < 1`, and
`0 < δ`, choosing bandwidth $T = \sqrt{\frac{1}{1+\delta} \log \frac{1}{\varepsilon}}$ yields
`|cdf (Measure.map X P) x - cdf (gaussianReal 0 v) x| ≤ l2LevyRate v ε δ`. -/
theorem abs_cdf_sub_gaussianReal_le_l2LevyRate {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ} (hXm : Measurable X)
    (hZm : Measurable Z) (hX : MemLp X 2 P) (hXZ : IndepFun X Z P)
    (hZ : Measure.map Z P = gaussianReal 0 1) {v : ℝ≥0} (hv : v ≠ 0) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    (happrox : ∫ ω, (((v : ℝ) / (1 + (v : ℝ))) * (X ω + Z ω) -
      condExpGiven (fun ω' ↦ X ω' + Z ω') X P ω) ^ 2 ∂P ≤ ε)
    (x : ℝ) :
    |cdf (Measure.map X P) x - cdf (gaussianReal 0 v) x| ≤ l2LevyRate (v : ℝ) ε δ := by
  have h1δ : 0 < 1 + δ := by linarith
  have hlog : 0 < Real.log (1 / ε) := Real.log_pos (one_lt_one_div hε0 hε1)
  let T : ℝ := Real.sqrt (Real.log (1 / ε) / (1 + δ))
  have hT_pos : 0 < T := Real.sqrt_pos.mpr (div_pos hlog h1δ)
  have hT_sq : T ^ 2 = Real.log (1 / ε) / (1 + δ) := Real.sq_sqrt (div_nonneg hlog.le h1δ.le)
  have hmain :=
    abs_cdf_sub_cdf_gaussianReal_le_of_l2_condExp_approx hXm hZm hX hXZ hZ hv hT_pos happrox x
  have hterm1 : Real.sqrt ε * Real.exp (T ^ 2 / 2) = ε ^ (δ / (2 * (1 + δ))) := by
    rw [hT_sq, one_div, Real.log_inv, Real.sqrt_eq_rpow, Real.rpow_def_of_pos hε0,
      Real.rpow_def_of_pos hε0, ← Real.exp_add]; congr 1; field_simp [h1δ.ne']; ring
  have hterm2 : T * Real.sqrt (2 * Real.pi * (v : ℝ)) =
      Real.sqrt ((2 * Real.pi * (v : ℝ) / (1 + δ)) * Real.log (1 / ε)) := by
    dsimp only [T]; rw [← Real.sqrt_mul (div_nonneg hlog.le h1δ.le)]; congr 1; ring
  refine hmain.trans_eq ?_; rw [l2LevyRate_apply, ← hterm2]
  calc (Real.sqrt ε * (1 + (v : ℝ)) / Real.pi) * 2 * Real.exp (T ^ 2 / 2) +
        24 / (Real.pi * T * Real.sqrt (2 * Real.pi * (v : ℝ))) =
      (2 * (1 + (v : ℝ)) / Real.pi) * (Real.sqrt ε * Real.exp (T ^ 2 / 2)) +
        24 / (Real.pi * (T * Real.sqrt (2 * Real.pi * (v : ℝ)))) := by ring
    _ = (2 * (1 + (v : ℝ)) / Real.pi) * ε ^ (δ / (2 * (1 + δ))) +
        24 / (Real.pi * (T * Real.sqrt (2 * Real.pi * (v : ℝ)))) := by rw [hterm1]

/-- **Pointwise-in-`δ` Lévy-distance bound of Theorem 1**: under the hypotheses of Theorem 1 with
`v ≠ 0`, `0 < ε < 1`, and `0 < δ`,
`levyDist (Measure.map X P) (gaussianReal 0 v) ≤ l2LevyRate v ε δ`. -/
theorem levyDist_gaussianReal_le_l2LevyRate {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ} (hXm : Measurable X)
    (hZm : Measurable Z) (hX : MemLp X 2 P) (hXZ : IndepFun X Z P)
    (hZ : Measure.map Z P = gaussianReal 0 1) {v : ℝ≥0} (hv : v ≠ 0) {ε δ : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1) (hδ : 0 < δ)
    (happrox : ∫ ω, (((v : ℝ) / (1 + (v : ℝ))) * (X ω + Z ω) -
      condExpGiven (fun ω' ↦ X ω' + Z ω') X P ω) ^ 2 ∂P ≤ ε) :
    levyDist (Measure.map X P) (gaussianReal 0 v) ≤ l2LevyRate (v : ℝ) ε δ :=
  levyDist_le_of_forall_abs_cdf_sub_le (Measure.map X P) (gaussianReal 0 v)
    (l2LevyRate_nonneg v.coe_nonneg hε0 δ)
    (abs_cdf_sub_gaussianReal_le_l2LevyRate hXm hZm hX hXZ hZ hv hε0 hε1 hδ happrox)

/-- **Theorem 1 ($L^2$ Gaussian stability in the Lévy metric)**: in the additive Gaussian
observation model $Y = X + Z$ with $X \perp Z$, $Z \sim \mathcal{N}(0, 1)$, non-degenerate
variance parameter $v > 0$, $a = v / (1 + v)$, and $0 < \varepsilon < 1$, if
$\mathbb{E}[(a Y - \mathbb{E}[X \mid Y])^2] \le \varepsilon$, then
$\mathsf{Levy}(P_X, \mathcal{N}(0, v))
  \le \inf_{\delta > 0} \mathrm{l2LevyRate}(v, \varepsilon, \delta)$. -/
theorem levyDist_gaussianReal_le_iInf_l2LevyRate {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ} (hXm : Measurable X)
    (hZm : Measurable Z) (hX : MemLp X 2 P) (hXZ : IndepFun X Z P)
    (hZ : Measure.map Z P = gaussianReal 0 1) {v : ℝ≥0} (hv : v ≠ 0) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (happrox : ∫ ω, (((v : ℝ) / (1 + (v : ℝ))) * (X ω + Z ω) -
      condExpGiven (fun ω' ↦ X ω' + Z ω') X P ω) ^ 2 ∂P ≤ ε) :
    levyDist (Measure.map X P) (gaussianReal 0 v) ≤
      sInf (l2LevyRate (v : ℝ) ε '' Set.Ioi (0 : ℝ)) := by
  refine le_csInf ⟨l2LevyRate (v : ℝ) ε 1, 1, zero_lt_one, rfl⟩ ?_
  rintro _ ⟨δ, hδ, rfl⟩
  exact levyDist_gaussianReal_le_l2LevyRate hXm hZm hX hXZ hZ hv hε0 hε1 hδ happrox

/-- **Theorem 1 specialized to $\sigma_X^2 = \mathrm{Var}(X)$**: when $0 < \mathrm{Var}(X)$ and
$a = \mathrm{Var}(X) / (1 + \mathrm{Var}(X))$, if
$\mathbb{E}[(a Y - \mathbb{E}[X \mid Y])^2] \le \varepsilon$ with $0 < \varepsilon < 1$, then
$\mathsf{Levy}(P_X, \mathcal{N}(0, \mathrm{Var}(X)))$ is bounded by
$\inf_{\delta > 0} \mathrm{l2LevyRate}(\mathrm{Var}(X), \varepsilon, \delta)$. -/
theorem levyDist_gaussianReal_variance_le_iInf_l2LevyRate {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ} (hXm : Measurable X)
    (hZm : Measurable Z) (hX : MemLp X 2 P) (hXZ : IndepFun X Z P)
    (hZ : Measure.map Z P = gaussianReal 0 1) (hvar : 0 < variance X P) {ε : ℝ}
    (hε0 : 0 < ε) (hε1 : ε < 1)
    (happrox : ∫ ω, ((variance X P / (1 + variance X P)) * (X ω + Z ω) -
      condExpGiven (fun ω' ↦ X ω' + Z ω') X P ω) ^ 2 ∂P ≤ ε) :
    levyDist (Measure.map X P) (gaussianReal 0 (Real.toNNReal (variance X P))) ≤
      sInf (l2LevyRate (variance X P) ε '' Set.Ioi (0 : ℝ)) := by
  set v : ℝ≥0 := Real.toNNReal (variance X P)
  have hv_coe : (v : ℝ) = variance X P := Real.coe_toNNReal _ hvar.le
  have hv_ne : v ≠ 0 := by intro h0; linarith [show (v : ℝ) = 0 by simp [h0]]
  rw [← hv_coe] at happrox ⊢
  exact levyDist_gaussianReal_le_iInf_l2LevyRate hXm hZm hX hXZ hZ hv_ne hε0 hε1 happrox

/-- **Exact $\varepsilon = 0$ case of Theorem 1**: if the $L^2$ distance between
$(v / (1 + v)) (X + Z)$ and $\mathbb{E}[X \mid X + Z]$ vanishes, then $P_X = \mathcal{N}(0, v)$. -/
theorem eq_gaussianReal_of_l2_condExp_eq_zero {Ω : Type*} {m₀ : MeasurableSpace Ω}
    {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ} (hXm : Measurable X)
    (hZm : Measurable Z) (hX : MemLp X 2 P) (hXZ : IndepFun X Z P)
    (hZ : Measure.map Z P = gaussianReal 0 1) (v : ℝ≥0)
    (happrox : ∫ ω, (((v : ℝ) / (1 + (v : ℝ))) * (X ω + Z ω) -
      condExpGiven (fun ω' ↦ X ω' + Z ω') X P ω) ^ 2 ∂P = 0) :
    Measure.map X P = gaussianReal 0 v := by
  refine Measure.ext_of_charFun (funext fun τ ↦ ?_)
  have h0 := norm_charFun_sub_exp_le_of_l2_condExp_approx hXm hZm hX hXZ hZ v.coe_nonneg
    happrox.le τ
  rw [Real.sqrt_zero, zero_mul, zero_mul, zero_mul, ← charFun_gaussianReal_zero v τ,
    norm_le_zero_iff, sub_eq_zero] at h0
  exact h0

/-- **Exact $\varepsilon = 0$ Lévy-distance corollary**: under exact linearity of the conditional
expectation, $\mathsf{Levy}(P_X, \mathcal{N}(0, v)) = 0$. -/
theorem levyDist_gaussianReal_eq_zero_of_l2_condExp_eq_zero {Ω : Type*}
    {m₀ : MeasurableSpace Ω} {P : Measure Ω} [IsProbabilityMeasure P] {X Z : Ω → ℝ}
    (hXm : Measurable X) (hZm : Measurable Z) (hX : MemLp X 2 P) (hXZ : IndepFun X Z P)
    (hZ : Measure.map Z P = gaussianReal 0 1) (v : ℝ≥0)
    (happrox : ∫ ω, (((v : ℝ) / (1 + (v : ℝ))) * (X ω + Z ω) -
      condExpGiven (fun ω' ↦ X ω' + Z ω') X P ω) ^ 2 ∂P = 0) :
    levyDist (Measure.map X P) (gaussianReal 0 v) = 0 := by
  rw [eq_gaussianReal_of_l2_condExp_eq_zero hXm hZm hX hXZ hZ v happrox, levyDist_self]

/-! ### 4. Concrete Non-Vacuity Witness for the Gaussian Observation Model -/

/-- Joint intended-domain non-vacuity witness for the $L^2$ Gaussian stability theorem: on the
product space $\Omega = \mathbb{R} \times \mathbb{R}$ equipped with
$P = \mathcal{N}(0, 1) \otimes \mathcal{N}(0, 1)$, the coordinate projections $X = \mathrm{fst}$
and $Z = \mathrm{snd}$ satisfy $X, Z \in L^2(P)$, $X \perp Z$, $P_X = P_Z = \mathcal{N}(0, 1)$,
$\mathrm{Var}(X) = 1 > 0$, and exact linear conditional expectation error $0$. -/
theorem exists_l2Stability_witness :
    ∃ (P : Measure (ℝ × ℝ)) (_ : IsProbabilityMeasure P) (X Z : ℝ × ℝ → ℝ),
      Measurable X ∧ Measurable Z ∧ MemLp X 2 P ∧
        IndepFun X Z P ∧
        Measure.map X P = gaussianReal 0 1 ∧
        Measure.map Z P = gaussianReal 0 1 ∧
        variance X P = 1 ∧
        ∫ ω, ((variance X P / (1 + variance X P)) * (X ω + Z ω) -
          condExpGiven (fun ω' ↦ X ω' + Z ω') X P ω) ^ 2 ∂P = 0 := by
  let μ : Measure ℝ := gaussianReal 0 1
  let P : Measure (ℝ × ℝ) := μ.prod μ
  have hXmap : Measure.map Prod.fst P = gaussianReal 0 1 := by
    dsimp only [P, μ]; rw [Measure.map_fst_prod, measure_univ, one_smul]
  have hZmap : Measure.map Prod.snd P = gaussianReal 0 1 := by
    dsimp only [P, μ]; rw [Measure.map_snd_prod, measure_univ, one_smul]
  have hXlp : MemLp (Prod.fst : ℝ × ℝ → ℝ) 2 P :=
    memLp_two_of_map_eq_gaussianReal measurable_fst hXmap
  have hZlp : MemLp (Prod.snd : ℝ × ℝ → ℝ) 2 P :=
    memLp_two_of_map_eq_gaussianReal measurable_snd hZmap
  have hvar : variance (Prod.fst : ℝ × ℝ → ℝ) P = 1 := by
    rw [← variance_id_map measurable_fst.aemeasurable, hXmap, variance_id_gaussianReal,
      NNReal.coe_one]
  let W : ℝ × ℝ → ℝ := fun ω ↦ ω.1 + ω.2
  have hcond_ae : condExpGiven W Prod.fst P =ᵐ[P] fun ω : ℝ × ℝ ↦ (1 / 2 : ℝ) * W ω := by
    rw [condExpGiven_def]
    have hm : MeasurableSpace.comap W inferInstance ≤ (inferInstance : MeasurableSpace (ℝ × ℝ)) :=
      (measurable_fst.add measurable_snd).comap_le
    refine (MeasureTheory.ae_eq_condExp_of_forall_setIntegral_eq hm (hXlp.integrable one_le_two)
      (g := fun ω : ℝ × ℝ ↦ (1 / 2 : ℝ) * W ω)
      (fun s _ _ ↦ (((hXlp.add hZlp).const_mul (1 / 2 : ℝ)).integrable one_le_two).integrableOn)
      (fun s hs _ ↦ ?_) ?_).symm
    · rcases hs with ⟨t, _, rfl⟩
      have hswap_pre : Prod.swap ⁻¹' (W ⁻¹' t) = W ⁻¹' t := by
        ext ⟨x, z⟩; simp [W, add_comm]
      have hfst_snd : ∫ ω in W ⁻¹' t, ω.2 ∂P = ∫ ω in W ⁻¹' t, ω.1 ∂P := by
        have hmp : MeasurePreserving Prod.swap P P := Measure.measurePreserving_swap
        have hset := hmp.setIntegral_preimage_emb MeasurableEquiv.prodComm.measurableEmbedding
          (Prod.fst : ℝ × ℝ → ℝ) (W ⁻¹' t)
        simpa only [hswap_pre, Function.comp_apply, Prod.fst_swap] using hset
      have hadd_int : ∫ ω in W ⁻¹' t, (1 / 2 : ℝ) * W ω ∂P =
          (1 / 2 : ℝ) * (∫ ω in W ⁻¹' t, ω.1 ∂P + ∫ ω in W ⁻¹' t, ω.2 ∂P) := by
        rw [MeasureTheory.integral_const_mul]; congr 1
        exact MeasureTheory.integral_add (hXlp.integrable one_le_two).integrableOn
          (hZlp.integrable one_le_two).integrableOn
      rw [hadd_int, hfst_snd]; ring
    · exact ((measurable_const.mul (Measurable.of_comap_le le_rfl :
        Measurable[MeasurableSpace.comap W inferInstance]
          W)).stronglyMeasurable).aestronglyMeasurable
  refine ⟨P, inferInstance, Prod.fst, Prod.snd, measurable_fst, measurable_snd, hXlp,
    indepFun_prod measurable_id measurable_id, hXmap, hZmap, hvar, ?_⟩
  have hzero_ae : (fun ω : ℝ × ℝ ↦ ((variance (Prod.fst : ℝ × ℝ → ℝ) P /
        (1 + variance (Prod.fst : ℝ × ℝ → ℝ) P)) * (ω.1 + ω.2) -
      condExpGiven (fun ω' ↦ ω'.1 + ω'.2) Prod.fst P ω) ^ 2) =ᵐ[P] fun _ ↦ (0 : ℝ) := by
    filter_upwards [hcond_ae] with ω hω
    dsimp only [W] at hω; rw [hvar, hω]; ring
  rw [integral_congr_ae hzero_ae, integral_zero]

end Papers.arxiv_2511_16864
