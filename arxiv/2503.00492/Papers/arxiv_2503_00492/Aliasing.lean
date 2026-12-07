module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Christopher J. Geoga, Paul G. Beckman,
   "Fast nonparametric spectral density estimation from irregularly sampled data",
   arXiv:2503.00492 (v3), https://arxiv.org/abs/2503.00492v3. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2503_00492.Defs
public import Mathlib.MeasureTheory.Constructions.Pi
public import Mathlib.MeasureTheory.Measure.WithDensity
public import Mathlib.Probability.HasLaw
public import Mathlib.Probability.Independence.Basic

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Fourier.RiemannLebesgueLemma
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Lebesgue.Integral
import Mathlib.Probability.Independence.Integration

/-!
# Aliasing Bias Analysis, Impossibility of Exact Window Recovery, and Refutation

This module formalizes the aliasing bias decomposition, exact expectation identities under
i.i.d. symmetric sampling densities, the analytic-continuation impossibility of literal
bandlimited window matching, the standing-hypothesis non-vacuity witness and refutation of the
claimed finite-sample exponential tail bound, and the counterexample and repaired convergence
rate for algebraically decaying spectral densities, all under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2503_00492.expectation_spectralEstimator_decomp`,
  `Papers.arxiv_2503_00492.expectation_spectralEstimator_controlled_split`,
  `Papers.arxiv_2503_00492.aliasingBias_eq_lower_add_upper`:
  bias decomposition of $\mathbb{E}[\hat{S}(\xi)]$ into controlled-band and aliasing terms.
- `Papers.arxiv_2503_00492.expectation_weightedFourierSum_norm_sq_of_iIndepFun`,
  `Papers.arxiv_2503_00492.expectation_weightedFourierSum_norm_sq`,
  `Papers.arxiv_2503_00492.expectation_aliasingBias_eq_of_iIndepFun`,
  `Papers.arxiv_2503_00492.expectation_aliasingBias_eq`,
  `Papers.arxiv_2503_00492.expectation_aliasingBias_le_norm_one_sq`:
  exact expectation formula and $\ell^1$-norm upper bound for the aliasing bias.
- `Papers.arxiv_2503_00492.exact_A3_impossible`,
  `Papers.arxiv_2503_00492.exact_A3_refuted`:
  impossibility and negation disproof of exact equality $H_\alpha = G$ on $(-\Omega, \Omega)$.
- `Papers.arxiv_2503_00492.standing_hypotheses_aliasing_nonempty`,
  `Papers.arxiv_2503_00492.thm_aliasing_refuted`,
  `Papers.arxiv_2503_00492.thm_aliasing_refuted_for_all_ge_four`:
  joint non-vacuity of the standing assumptions and refutations of the claimed finite-sample
  and asymptotic aliasing concentration inequality.
- `Papers.arxiv_2503_00492.uncontrolledBand_tail_integral_lower_bound`,
  `Papers.arxiv_2503_00492.cor_rate_literal_false_neg_xi`,
  `Papers.arxiv_2503_00492.cor_rate_repaired`,
  `Papers.arxiv_2503_00492.cor_rate_repaired_nonneg`:
  counterexample for negative target frequencies $\xi_n < 0$ and repaired algebraic tail rate
  proved directly from the $\ell^1$ expectation bound.

## Source correspondence

- `main.tex` (`arXiv:2503.00492v3`):
  - Section 2.2: `\label{eq:bias_decomp}`.
  - Section 2.5: assumptions `(A1)`–`(A5)`, `\label{cor:rate}`.
- See `README.md#formalization-notes` for details of the refuted theorem and repaired rate.
-/

public section

namespace Papers.arxiv_2503_00492

open scoped Topology FourierTransform NNReal ENNReal
open MeasureTheory Complex Filter ProbabilityTheory

/-! ### Bias Decomposition and Exact Expectation of Aliasing Bias -/

private lemma integrable_bounded_mul_spectral {S : ℝ → ℝ} (hS : IsSpectralDensity S)
    {f : ℝ → ℝ} (hf_cont : Continuous f) {C : ℝ} (hC : ∀ ω, 0 ≤ f ω ∧ f ω ≤ C) :
    Integrable (fun ω : ℝ ↦ f ω * S ω) := by
  obtain ⟨hS_int, hS_nn, _⟩ := (isSpectralDensity_iff S).mp hS
  refine (hS_int.const_mul C).mono' (hf_cont.aestronglyMeasurable.mul hS_int.aestronglyMeasurable)
    (.of_forall fun ω ↦ ?_)
  rw [Real.norm_of_nonneg (mul_nonneg (hC ω).1 (hS_nn ω))]
  exact mul_le_mul_of_nonneg_right (hC ω).2 (hS_nn ω)

private lemma integrable_norm_sq_weightedFourierSum_mul {S : ℝ → ℝ} (hS : IsSpectralDensity S)
    (n : ℕ) (x α : Fin n → ℝ) (ξ : ℝ) :
    Integrable (fun ω : ℝ ↦ ‖weightedFourierSum n x α (ξ - ω)‖ ^ 2 * S ω) :=
  integrable_bounded_mul_spectral hS (by simp_rw [weightedFourierSum_apply]; fun_prop) fun ω ↦
    ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (norm_weightedFourierSum_le n x α (ξ - ω)) 2⟩

private lemma integrable_norm_sq_windowFourier_mul {S : ℝ → ℝ} (hS : IsSpectralDensity S)
    {g : ℝ → ℂ} {a b : ℝ} (hg : IntegrableOn g (Set.Icc a b)) (ξ : ℝ) :
    Integrable (fun ω : ℝ ↦ ‖windowFourier g a b (ξ - ω)‖ ^ 2 * S ω) := by
  have hc_wf : Continuous (windowFourier g a b) := by
    rw [show windowFourier g a b = fun ω : ℝ ↦ windowFourierComplex g a b (ω : ℂ) from
      funext (windowFourier_def g a b)]
    exact (differentiable_windowFourierComplex hg).continuous.comp Complex.continuous_ofReal
  exact integrable_bounded_mul_spectral hS
    ((hc_wf.comp (continuous_const.sub continuous_id)).norm.pow 2)
    fun ω ↦ ⟨sq_nonneg _, pow_le_pow_left₀ (norm_nonneg _) (norm_windowFourier_le g a b _) 2⟩

/-- Decomposition of the expected spectral estimator into the controlled-band integral on
$[-\Omega + \xi, \Omega + \xi]$ and the aliasing bias on the complement. -/
theorem expectation_spectralEstimator_decomp {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {S : ℝ → ℝ} (hS : IsSpectralDensity S) (n : ℕ) (x α : Fin n → ℝ)
    (Y : ℝ → Ω₀ → ℝ) (hY_lp : ∀ j : Fin n, MemLp (Y (x j)) 2 P)
    (hcov : ∀ u v : ℝ, ∫ ω₀ : Ω₀, Y u ω₀ * Y v ω₀ ∂P = (spectralCovariance S (u - v)).re)
    (Ω ξ : ℝ) :
    ∫ ω₀ : Ω₀, spectralEstimator n x α (fun j ↦ Y (x j) ω₀) ξ ∂P =
      (∫ ω in Set.Icc (-Ω + ξ) (Ω + ξ), ‖weightedFourierSum n x α (ξ - ω)‖ ^ 2 * S ω) +
        aliasingBias n x α S Ω ξ := by
  rw [expectation_spectralEstimator_eq hS n x α Y hY_lp hcov ξ,
    ← MeasureTheory.integral_add_compl measurableSet_Icc
      (integrable_norm_sq_weightedFourierSum_mul hS n x α ξ)]
  congr 1; rw [aliasingBias_def, ← uncontrolledBand_def]
  exact MeasureTheory.setIntegral_congr_fun (measurableSet_uncontrolledBand Ω ξ) fun ω _ ↦ by
    rw [show ξ - ω = -(ω - ξ) by ring, norm_weightedFourierSum_neg]

/-- Split of the aliasing bias into lower and upper frequency tail integrals when $0 \le \Omega$. -/
theorem aliasingBias_eq_lower_add_upper {S : ℝ → ℝ} (hS : IsSpectralDensity S) (n : ℕ)
    (x α : Fin n → ℝ) {Ω : ℝ} (hΩ : 0 ≤ Ω) (ξ : ℝ) :
    aliasingBias n x α S Ω ξ =
      (∫ ω in Set.Iio (-Ω + ξ), ‖weightedFourierSum n x α (ω - ξ)‖ ^ 2 * S ω) +
        ∫ ω in Set.Ioi (Ω + ξ), ‖weightedFourierSum n x α (ω - ξ)‖ ^ 2 * S ω := by
  have hint : Integrable (fun ω : ℝ ↦ ‖weightedFourierSum n x α (ω - ξ)‖ ^ 2 * S ω) := by
    have heq : (fun ω : ℝ ↦ ‖weightedFourierSum n x α (ω - ξ)‖ ^ 2 * S ω) =
        fun ω : ℝ ↦ ‖weightedFourierSum n x α (ξ - ω)‖ ^ 2 * S ω :=
      funext fun ω ↦ by rw [show ω - ξ = -(ξ - ω) by ring, norm_weightedFourierSum_neg]
    rw [heq]; exact integrable_norm_sq_weightedFourierSum_mul hS n x α ξ
  have hband : uncontrolledBand Ω ξ = Set.Iio (-Ω + ξ) ∪ Set.Ioi (Ω + ξ) := by
    ext ω; simp [mem_uncontrolledBand_iff]
  have hdisj : Disjoint (Set.Iio (-Ω + ξ)) (Set.Ioi (Ω + ξ)) := Set.disjoint_left.mpr fun ω h1 h2 ↦
    by simp only [Set.mem_Iio, Set.mem_Ioi] at h1 h2; linarith
  rw [aliasingBias_def, hband]
  exact MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint.integrableOn hint.integrableOn

/-- Full controlled-band decomposition separating the central window integral on
$[-W + \xi, W + \xi]$, the lower and upper window sidelobes on $[-\Omega + \xi, -W + \xi)$ and
$(W + \xi, \Omega + \xi]$, the approximation error $|H_\alpha|^2 - |G|^2$, and the aliasing
bias. -/
theorem expectation_spectralEstimator_controlled_split {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} {S : ℝ → ℝ} (hS : IsSpectralDensity S) (n : ℕ) (x α : Fin n → ℝ)
    (Y : ℝ → Ω₀ → ℝ) (hY_lp : ∀ j : Fin n, MemLp (Y (x j)) 2 P)
    (hcov : ∀ u v : ℝ, ∫ ω₀ : Ω₀, Y u ω₀ * Y v ω₀ ∂P = (spectralCovariance S (u - v)).re)
    {g : ℝ → ℂ} {a b : ℝ} (hg : IntegrableOn g (Set.Icc a b))
    {W Ω : ℝ} (hW : 0 ≤ W) (hWΩ : W ≤ Ω) (ξ : ℝ) :
    ∫ ω₀ : Ω₀, spectralEstimator n x α (fun j ↦ Y (x j) ω₀) ξ ∂P =
      (∫ ω in Set.Icc (-W + ξ) (W + ξ), ‖windowFourier g a b (ξ - ω)‖ ^ 2 * S ω) +
        (∫ ω in Set.Ico (-Ω + ξ) (-W + ξ), ‖windowFourier g a b (ξ - ω)‖ ^ 2 * S ω) +
        (∫ ω in Set.Ioc (W + ξ) (Ω + ξ), ‖windowFourier g a b (ξ - ω)‖ ^ 2 * S ω) +
        (∫ ω in Set.Icc (-Ω + ξ) (Ω + ξ),
          (‖weightedFourierSum n x α (ξ - ω)‖ ^ 2 -
            ‖windowFourier g a b (ξ - ω)‖ ^ 2) * S ω) +
        aliasingBias n x α S Ω ξ := by
  rw [expectation_spectralEstimator_decomp hS n x α Y hY_lp hcov Ω ξ]
  have hintH := (integrable_norm_sq_weightedFourierSum_mul hS n x α ξ).integrableOn
    (s := Set.Icc (-Ω + ξ) (Ω + ξ))
  have hintG := integrable_norm_sq_windowFourier_mul hS hg ξ
  have hintDiff : IntegrableOn (fun ω : ℝ ↦ (‖weightedFourierSum n x α (ξ - ω)‖ ^ 2 -
      ‖windowFourier g a b (ξ - ω)‖ ^ 2) * S ω) (Set.Icc (-Ω + ξ) (Ω + ξ)) :=
    (hintH.sub hintG.integrableOn).congr_fun (fun ω _ ↦ by dsimp; ring) measurableSet_Icc
  have hsplit : (∫ ω in Set.Icc (-Ω + ξ) (Ω + ξ), ‖windowFourier g a b (ξ - ω)‖ ^ 2 * S ω) +
      (∫ ω in Set.Icc (-Ω + ξ) (Ω + ξ), (‖weightedFourierSum n x α (ξ - ω)‖ ^ 2 -
        ‖windowFourier g a b (ξ - ω)‖ ^ 2) * S ω) =
      ∫ ω in Set.Icc (-Ω + ξ) (Ω + ξ), ‖weightedFourierSum n x α (ξ - ω)‖ ^ 2 * S ω := by
    rw [← MeasureTheory.integral_add hintG.integrableOn hintDiff]
    exact MeasureTheory.setIntegral_congr_fun measurableSet_Icc fun ω _ ↦ by ring
  have hd1 : Disjoint (Set.Ico (-Ω + ξ) (-W + ξ)) (Set.Icc (-W + ξ) (Ω + ξ)) :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      simp only [Set.mem_Ico, Set.mem_Icc] at h1 h2; linarith
  have hd2 : Disjoint (Set.Icc (-W + ξ) (W + ξ)) (Set.Ioc (W + ξ) (Ω + ξ)) :=
    Set.disjoint_left.mpr fun ω h1 h2 ↦ by
      simp only [Set.mem_Icc, Set.mem_Ioc] at h1 h2; linarith
  have h12 : -Ω + ξ ≤ -W + ξ := by linarith
  have h23 : -W + ξ ≤ Ω + ξ := by linarith
  have h34 : -W + ξ ≤ W + ξ := by linarith
  have h45 : W + ξ ≤ Ω + ξ := by linarith
  rw [← hsplit, ← Set.Ico_union_Icc_eq_Icc h12 h23,
    MeasureTheory.setIntegral_union hd1 measurableSet_Icc hintG.integrableOn hintG.integrableOn,
    ← Set.Icc_union_Ioc_eq_Icc h34 h45,
    MeasureTheory.setIntegral_union hd2 measurableSet_Ioc hintG.integrableOn hintG.integrableOn]
  ring

private lemma isProbabilityMeasure_samplingMeasure {p : ℝ → ℝ} {a : ℝ}
    (hp : IsSymmetricSamplingPDF p a) :
    IsProbabilityMeasure (volume.withDensity (fun x ↦ ENNReal.ofReal (p x))) := by
  obtain ⟨_, hp_int, hp_nn, hp_one, _, _⟩ := (isSymmetricSamplingPDF_iff p a).mp hp
  refine ⟨?_⟩
  rw [MeasureTheory.withDensity_apply _ MeasurableSet.univ, MeasureTheory.setLIntegral_univ,
    ← MeasureTheory.ofReal_integral_eq_lintegral_ofReal hp_int (.of_forall hp_nn), hp_one,
    ENNReal.ofReal_one]

private lemma integral_samplingMeasure {p : ℝ → ℝ} {a : ℝ} (hp : IsSymmetricSamplingPDF p a)
    (f : ℝ → ℂ) :
    ∫ t : ℝ, f t ∂(volume.withDensity fun x ↦ ENNReal.ofReal (p x)) =
      ∫ t : ℝ, f t * (p t : ℂ) := by
  obtain ⟨_, hp_int, hp_nn, _, _, _⟩ := (isSymmetricSamplingPDF_iff p a).mp hp
  let pNN : ℝ → ℝ≥0 := fun t ↦ Real.toNNReal (p t)
  have hden : (fun x ↦ ENNReal.ofReal (p x)) = fun x ↦ (pNN x : ℝ≥0∞) := by
    ext x; rfl
  rw [hden, integral_withDensity_eq_integral_smul₀ hp_int.aemeasurable.real_toNNReal]
  exact integral_congr_ae (.of_forall fun t ↦ by
    dsimp [pNN]
    rw [NNReal.smul_def, Complex.real_smul, Real.coe_toNNReal (p t) (hp_nn t), mul_comm])

/-- Exact second moment of the weighted Fourier sum on any probability space carrying
independent sampling locations with symmetric density $p$. -/
theorem expectation_weightedFourierSum_norm_sq_of_iIndepFun {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {p : ℝ → ℝ} {a : ℝ}
    (hp : IsSymmetricSamplingPDF p a) {n : ℕ} {X : Fin n → Ω₀ → ℝ}
    (hX_indep : iIndepFun X P)
    (hX_law : ∀ j : Fin n,
      HasLaw (X j) (volume.withDensity (fun t ↦ ENNReal.ofReal (p t))) P)
    (α : Fin n → ℝ) (η : ℝ) :
    ∫ ω₀ : Ω₀, ‖weightedFourierSum n (fun j ↦ X j ω₀) α η‖ ^ 2 ∂P =
      ∑ j : Fin n, α j ^ 2 +
        ((∑ j : Fin n, α j) ^ 2 - ∑ j : Fin n, α j ^ 2) * samplingCharFun p η ^ 2 := by
  let e : ℝ → ℝ → ℂ := fun s t ↦ Complex.exp (2 * Real.pi * Complex.I * (s : ℂ) * (t : ℂ))
  have he_m : ∀ s : ℝ, Measurable (e s) := fun s ↦ Continuous.measurable (by fun_prop)
  have hpt : ∀ ω₀ : Ω₀, ((‖weightedFourierSum n (fun j ↦ X j ω₀) α η‖ ^ 2 : ℝ) : ℂ) =
      ∑ j : Fin n, ∑ k : Fin n, (α j * α k : ℂ) * (e (-η) (X j ω₀) * e η (X k ω₀)) := fun ω₀ ↦ by
    rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, weightedFourierSum_apply,
      map_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ Finset.sum_congr rfl fun k _ ↦ ?_
    rw [map_mul, Complex.conj_ofReal, ← Complex.exp_conj]
    have hconj : (starRingEnd ℂ) (-2 * (Real.pi : ℂ) * Complex.I * (η : ℂ) * (X k ω₀ : ℂ)) =
        2 * Real.pi * Complex.I * (η : ℂ) * (X k ω₀ : ℂ) := by
      simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring
    rw [hconj]; dsimp [e]
    have harg : -2 * (Real.pi : ℂ) * Complex.I * (η : ℂ) * (X j ω₀ : ℂ) =
        2 * Real.pi * Complex.I * ((-η : ℝ) : ℂ) * (X j ω₀ : ℂ) := by push_cast; ring
    rw [harg]; push_cast; ring
  have hint_jk : ∀ j k : Fin n,
      Integrable (fun ω₀ : Ω₀ ↦ (α j * α k : ℂ) * (e (-η) (X j ω₀) * e η (X k ω₀))) P :=
    fun j k ↦ Integrable.of_bound
      ((((he_m (-η)).comp_aemeasurable (hX_law j).aemeasurable).mul
        ((he_m η).comp_aemeasurable (hX_law k).aemeasurable)).const_mul _).aestronglyMeasurable
      ‖(α j * α k : ℂ)‖ (.of_forall fun ω₀ ↦ by
        have hnorm : ∀ s t, ‖e s t‖ = 1 := fun s t ↦ by
          dsimp [e]; rw [show 2 * (Real.pi : ℂ) * Complex.I * (s : ℂ) * (t : ℂ) =
            ((2 * Real.pi * s * t : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I]
        rw [norm_mul, norm_mul, norm_mul, hnorm, hnorm, mul_one, mul_one])
  have he_int : ∀ j : Fin n, ∀ s : ℝ,
      ∫ ω₀ : Ω₀, e s (X j ω₀) ∂P = (samplingCharFun p s : ℂ) := fun j s ↦ by
    rw [show (fun ω₀ : Ω₀ ↦ e s (X j ω₀)) = e s ∘ X j from rfl,
      (hX_law j).integral_comp (he_m s).aestronglyMeasurable, integral_samplingMeasure hp,
      samplingCharFun_eq_integral_exp hp s]
  have heval : ∀ j k : Fin n,
      (∫ ω₀ : Ω₀, (α j * α k : ℂ) * (e (-η) (X j ω₀) * e η (X k ω₀)) ∂P) =
        (if j = k then ((α j ^ 2 : ℝ) : ℂ) * (1 - (samplingCharFun p η : ℂ) ^ 2) else 0) +
          ((α j * α k : ℝ) : ℂ) * (samplingCharFun p η : ℂ) ^ 2 := fun j k ↦ by
    rw [integral_const_mul]
    by_cases hjk : j = k
    · subst hjk
      have hid : (fun ω₀ : Ω₀ ↦ e (-η) (X j ω₀) * e η (X j ω₀)) = fun _ ↦ 1 :=
        funext fun ω₀ ↦ by
          dsimp [e]; rw [← Complex.exp_add, show 2 * (Real.pi : ℂ) * Complex.I * ((-η : ℝ) : ℂ) *
            (X j ω₀ : ℂ) + 2 * Real.pi * Complex.I * (η : ℂ) * (X j ω₀ : ℂ) = 0 by
            push_cast; ring, Complex.exp_zero]
      simp [hid, sq]; ring
    · have hmul := (hX_indep.indepFun hjk).integral_fun_comp_mul_comp
        (hX_law j).aemeasurable (hX_law k).aemeasurable
        (he_m (-η)).aestronglyMeasurable (he_m η).aestronglyMeasurable
      rw [hmul, he_int j (-η), he_int k η, samplingCharFun_neg]
      simp [hjk, sq]
  have hre : ((∫ ω₀ : Ω₀, ‖weightedFourierSum n (fun j ↦ X j ω₀) α η‖ ^ 2 ∂P : ℝ) : ℂ) =
      ((∑ j : Fin n, α j ^ 2 +
        ((∑ j : Fin n, α j) ^ 2 - ∑ j : Fin n, α j ^ 2) * samplingCharFun p η ^ 2 : ℝ) : ℂ) := by
    rw [show ((∫ ω₀ : Ω₀, ‖weightedFourierSum n (fun j ↦ X j ω₀) α η‖ ^ 2 ∂P : ℝ) : ℂ) =
        ∫ ω₀ : Ω₀, ((‖weightedFourierSum n (fun j ↦ X j ω₀) α η‖ ^ 2 : ℝ) : ℂ) ∂P from
        (integral_ofReal (𝕜 := ℂ) (μ := P)).symm]
    simp_rw [hpt]
    rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦
        MeasureTheory.integrable_finsetSum Finset.univ fun k _ ↦ hint_jk j k]
    have hinner : ∀ j : Fin n,
        (∫ ω₀ : Ω₀, ∑ k : Fin n, (α j * α k : ℂ) * (e (-η) (X j ω₀) * e η (X k ω₀)) ∂P) =
          ∑ k : Fin n,
            ((if j = k then ((α j ^ 2 : ℝ) : ℂ) * (1 - (samplingCharFun p η : ℂ) ^ 2) else 0) +
              ((α j * α k : ℝ) : ℂ) * (samplingCharFun p η : ℂ) ^ 2) := fun j ↦ by
      rw [MeasureTheory.integral_finsetSum Finset.univ fun k _ ↦ hint_jk j k]
      exact Finset.sum_congr rfl fun k _ ↦ heval j k
    simp only [hinner, Finset.sum_add_distrib, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte]
    push_cast
    simp only [← Finset.sum_mul, ← Finset.mul_sum]
    ring
  exact Complex.ofReal_injective hre

/-- Exact second moment of `weightedFourierSum` on the product sampling measure
$\mu^{\otimes n}$ with density $p$. -/
theorem expectation_weightedFourierSum_norm_sq {p : ℝ → ℝ} {a : ℝ}
    (hp : IsSymmetricSamplingPDF p a) (n : ℕ) (α : Fin n → ℝ) (η : ℝ) :
    ∫ x : Fin n → ℝ, ‖weightedFourierSum n x α η‖ ^ 2
        ∂(Measure.pi fun _ : Fin n ↦ volume.withDensity fun t ↦ ENNReal.ofReal (p t)) =
      ∑ j : Fin n, α j ^ 2 +
        ((∑ j : Fin n, α j) ^ 2 - ∑ j : Fin n, α j ^ 2) * samplingCharFun p η ^ 2 := by
  have hμ : IsProbabilityMeasure (volume.withDensity fun t ↦ ENNReal.ofReal (p t)) :=
    isProbabilityMeasure_samplingMeasure hp
  exact expectation_weightedFourierSum_norm_sq_of_iIndepFun hp
    (iIndepFun_pi (X := fun _ (t : ℝ) ↦ t) fun _ ↦ aemeasurable_id)
    (fun j ↦ (measurePreserving_eval (fun _ : Fin n ↦ _) j).hasLaw) α η

private lemma integrable_aliasing_prod {Ω₀ : Type*} [MeasurableSpace Ω₀] {P : Measure Ω₀}
    [IsProbabilityMeasure P] {S : ℝ → ℝ} (hS : IsSpectralDensity S) {n : ℕ}
    {X : Fin n → Ω₀ → ℝ} (hX_ae : ∀ j : Fin n, AEMeasurable (X j) P)
    (α : Fin n → ℝ) (Ω ξ : ℝ) :
    Integrable (Function.uncurry fun (ω₀ : Ω₀) (ω : ℝ) ↦
        ‖weightedFourierSum n (fun j ↦ X j ω₀) α (ω - ξ)‖ ^ 2 * S ω)
      (P.prod (volume.restrict (uncontrolledBand Ω ξ))) := by
  obtain ⟨hS_int, hS_nn, _⟩ := (isSpectralDensity_iff S).mp hS
  let ν : Measure ℝ := volume.restrict (uncontrolledBand Ω ξ)
  have hterm_ae : ∀ j : Fin n, AEMeasurable (fun q : Ω₀ × ℝ ↦ (α j : ℂ) * Complex.exp
      (-2 * Real.pi * Complex.I * ((q.2 - ξ : ℝ) : ℂ) * ((X j q.1 : ℝ) : ℂ))) (P.prod ν) :=
    fun j ↦ (Continuous.measurable (by fun_prop) : Measurable fun u : ℝ × ℝ ↦ (α j : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * ((u.2 - ξ : ℝ) : ℂ) * (u.1 : ℂ))).comp_aemeasurable
      (((hX_ae j).comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_fst).prodMk
        measurable_snd.aemeasurable)
  have hsum_ae : AEMeasurable
      (fun q : Ω₀ × ℝ ↦ ‖weightedFourierSum n (fun j ↦ X j q.1) α (q.2 - ξ)‖ ^ 2) (P.prod ν) := by
    simp_rw [weightedFourierSum_apply]
    exact (((Finset.aemeasurable_fun_sum Finset.univ fun j _ ↦ hterm_ae j).norm).pow_const 2)
  have hF_ae : AEStronglyMeasurable
      (fun q : Ω₀ × ℝ ↦ ‖weightedFourierSum n (fun j ↦ X j q.1) α (q.2 - ξ)‖ ^ 2 * S q.2)
      (P.prod ν) := hsum_ae.aestronglyMeasurable.mul
    (hS_int.aestronglyMeasurable.restrict.comp_quasiMeasurePreserving
      Measure.quasiMeasurePreserving_snd)
  refine (MeasureTheory.integrable_prod_iff hF_ae).mpr ⟨.of_forall fun ω₀ ↦ ?_, ?_⟩
  · have heq : (fun ω : ℝ ↦ ‖weightedFourierSum n (fun j ↦ X j ω₀) α (ω - ξ)‖ ^ 2 * S ω) =
        fun ω : ℝ ↦ ‖weightedFourierSum n (fun j ↦ X j ω₀) α (ξ - ω)‖ ^ 2 * S ω :=
      funext fun ω ↦ by rw [show ω - ξ = -(ξ - ω) by ring, norm_weightedFourierSum_neg]
    rw [heq]; exact (integrable_norm_sq_weightedFourierSum_mul hS n _ α ξ).integrableOn
  · refine Integrable.of_bound hF_ae.norm.integral_prod_right'
      ((∑ j : Fin n, |α j|) ^ 2 * ∫ ω in uncontrolledBand Ω ξ, S ω) (.of_forall fun ω₀ ↦ ?_)
    rw [Real.norm_of_nonneg (MeasureTheory.setIntegral_nonneg
      (measurableSet_uncontrolledBand Ω ξ) fun _ _ ↦ norm_nonneg _)]
    change (∫ ω in uncontrolledBand Ω ξ,
        ‖‖weightedFourierSum n (fun j ↦ X j ω₀) α (ω - ξ)‖ ^ 2 * S ω‖) ≤ _
    rw [show (fun ω : ℝ ↦ ‖‖weightedFourierSum n (fun j ↦ X j ω₀) α (ω - ξ)‖ ^ 2 * S ω‖) =
        fun ω : ℝ ↦ ‖weightedFourierSum n (fun j ↦ X j ω₀) α (ω - ξ)‖ ^ 2 * S ω from
        funext fun ω ↦ Real.norm_of_nonneg (mul_nonneg (sq_nonneg _) (hS_nn ω)), ← aliasingBias_def]
    exact aliasingBias_le_norm_one_sq hS n (fun j ↦ X j ω₀) α Ω ξ

/-- Exact expectation of `aliasingBias` on any probability space carrying independent sampling
locations with symmetric density $p$. -/
theorem expectation_aliasingBias_eq_of_iIndepFun {Ω₀ : Type*} [MeasurableSpace Ω₀]
    {P : Measure Ω₀} [IsProbabilityMeasure P] {p : ℝ → ℝ} {a : ℝ}
    (hp : IsSymmetricSamplingPDF p a) {S : ℝ → ℝ} (hS : IsSpectralDensity S) {n : ℕ}
    {X : Fin n → Ω₀ → ℝ} (hX_indep : iIndepFun X P)
    (hX_law : ∀ j : Fin n,
      HasLaw (X j) (volume.withDensity (fun t ↦ ENNReal.ofReal (p t))) P)
    (α : Fin n → ℝ) (Ω ξ : ℝ) :
    ∫ ω₀ : Ω₀, aliasingBias n (fun j ↦ X j ω₀) α S Ω ξ ∂P =
      ∫ ω in uncontrolledBand Ω ξ,
        (∑ j : Fin n, α j ^ 2 +
          ((∑ j : Fin n, α j) ^ 2 - ∑ j : Fin n, α j ^ 2) *
            samplingCharFun p (ω - ξ) ^ 2) * S ω := by
  simp_rw [aliasingBias_def]
  rw [MeasureTheory.integral_integral_swap
    (integrable_aliasing_prod hS (fun j ↦ (hX_law j).aemeasurable) α Ω ξ)]
  refine MeasureTheory.setIntegral_congr_fun (measurableSet_uncontrolledBand Ω ξ) fun ω _ ↦ ?_
  rw [MeasureTheory.integral_mul_const,
    expectation_weightedFourierSum_norm_sq_of_iIndepFun hp hX_indep hX_law α (ω - ξ)]

/-- Exact expectation of `aliasingBias` under the i.i.d. product sampling measure. -/
theorem expectation_aliasingBias_eq {p : ℝ → ℝ} {a : ℝ} (hp : IsSymmetricSamplingPDF p a)
    {S : ℝ → ℝ} (hS : IsSpectralDensity S) (n : ℕ) (α : Fin n → ℝ) (Ω ξ : ℝ) :
    ∫ x : Fin n → ℝ, aliasingBias n x α S Ω ξ
        ∂(Measure.pi fun _ : Fin n ↦ volume.withDensity fun t ↦ ENNReal.ofReal (p t)) =
      ∫ ω in uncontrolledBand Ω ξ,
        (∑ j : Fin n, α j ^ 2 +
          ((∑ j : Fin n, α j) ^ 2 - ∑ j : Fin n, α j ^ 2) *
            samplingCharFun p (ω - ξ) ^ 2) * S ω := by
  have hμ : IsProbabilityMeasure (volume.withDensity fun t ↦ ENNReal.ofReal (p t)) :=
    isProbabilityMeasure_samplingMeasure hp
  exact expectation_aliasingBias_eq_of_iIndepFun hp hS
    (iIndepFun_pi (X := fun _ (t : ℝ) ↦ t) fun _ ↦ aemeasurable_id)
    (fun j ↦ (measurePreserving_eval (fun _ : Fin n ↦ _) j).hasLaw) α Ω ξ

/-- Expected aliasing bias upper bound by
$\|\alpha\|_1^2 \int_{E_{\Omega,\xi}} S(\omega)\,d\omega$. -/
theorem expectation_aliasingBias_le_norm_one_sq {p : ℝ → ℝ} {a : ℝ}
    (hp : IsSymmetricSamplingPDF p a) {S : ℝ → ℝ} (hS : IsSpectralDensity S) (n : ℕ)
    (α : Fin n → ℝ) (Ω ξ : ℝ) :
    ∫ x : Fin n → ℝ, aliasingBias n x α S Ω ξ
        ∂(Measure.pi fun _ : Fin n ↦ volume.withDensity fun t ↦ ENNReal.ofReal (p t)) ≤
      (∑ j : Fin n, |α j|) ^ 2 * ∫ ω in uncontrolledBand Ω ξ, S ω := by
  have hμ : IsProbabilityMeasure (volume.withDensity fun t ↦ ENNReal.ofReal (p t)) :=
    isProbabilityMeasure_samplingMeasure hp
  let P := Measure.pi fun _ : Fin n ↦ volume.withDensity fun t ↦ ENNReal.ofReal (p t)
  have hint : Integrable (fun x : Fin n → ℝ ↦ aliasingBias n x α S Ω ξ) P := by
    simp_rw [aliasingBias_def]
    exact (integrable_aliasing_prod hS (fun j ↦ (measurable_pi_apply j).aemeasurable) α Ω
      ξ).integral_prod_left
  calc ∫ x : Fin n → ℝ, aliasingBias n x α S Ω ξ ∂P
      ≤ ∫ _x : Fin n → ℝ, ((∑ j : Fin n, |α j|) ^ 2 * ∫ ω in uncontrolledBand Ω ξ, S ω) ∂P :=
        MeasureTheory.integral_mono hint (integrable_const _) fun x ↦
          aliasingBias_le_norm_one_sq hS n x α Ω ξ
    _ = (∑ j : Fin n, |α j|) ^ 2 * ∫ ω in uncontrolledBand Ω ξ, S ω := by
        rw [integral_const, smul_eq_mul, probReal_univ, one_mul]

/-! ### Impossibility of Literal Bandlimited Window Equality -/

private lemma weightedFourierSum_eq_distinct_sum (n : ℕ) (x α : Fin n → ℝ) :
    ∃ S : Finset ℝ, ∃ w : ℝ → ℂ, ∀ t : ℝ, weightedFourierSum n x α t =
      ∑ c ∈ S, w c * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (c : ℂ)) := by
  classical
  let S : Finset ℝ := Finset.univ.image x
  let w : ℝ → ℂ := fun c ↦ ∑ j ∈ Finset.univ.filter (fun j ↦ x j = c), (α j : ℂ)
  refine ⟨S, w, fun t ↦ ?_⟩
  rw [weightedFourierSum_apply]
  have hfib : ∑ c ∈ S, ∑ j ∈ Finset.univ.filter (fun j ↦ x j = c),
      (α j : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (x j : ℂ)) =
      ∑ j : Fin n, (α j : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (x j : ℂ)) := by
    simp_rw [Finset.sum_filter]; rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    simp_rw [@eq_comm _ (x j)]
    simp [S]
  rw [← hfib]; refine Finset.sum_congr rfl fun c _ ↦ ?_
  dsimp [w]; rw [Finset.sum_mul]
  exact Finset.sum_congr rfl fun j hj ↦ by rw [(Finset.mem_filter.mp hj).2]

private lemma tendsto_cesaro_cexp_zero {c d : ℝ} (hcd : c ≠ d) (a : ℂ) :
    Tendsto (fun T : ℝ ↦ (T⁻¹ : ℂ) * (a * ∫ t in (0 : ℝ)..T,
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((c - d : ℝ) : ℂ))))
      atTop (𝓝 0) := by
  let r : ℂ := -2 * Real.pi * Complex.I * ((c - d : ℝ) : ℂ)
  have hr0 : r ≠ 0 := mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num)
    (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
    (Complex.ofReal_ne_zero.mpr (sub_ne_zero.mpr hcd))
  have hint : ∀ T : ℝ, ∫ t in (0 : ℝ)..T,
      Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((c - d : ℝ) : ℂ)) =
      (Complex.exp (r * (T : ℂ)) - 1) / r := fun T ↦ by
    have hd : ∀ t ∈ Set.uIcc 0 T, HasDerivAt (fun s : ℝ ↦ Complex.exp (r * (s : ℂ)) / r)
        (Complex.exp (r * (t : ℂ))) t := fun t _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ r * (s : ℂ)) r t := by
        simpa using (Complex.ofRealCLM.hasDerivAt).const_mul r
      simpa [mul_div_cancel_right₀ _ hr0] using (hlin.cexp).div_const r
    rw [show (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((c - d : ℝ) : ℂ))) =
        fun t : ℝ ↦ Complex.exp (r * (t : ℂ)) from funext fun t ↦ by congr 1; dsimp [r]; ring,
      intervalIntegral.integral_eq_sub_of_hasDerivAt hd
        (Continuous.intervalIntegrable (by fun_prop) 0 T)]
    simp [sub_div]
  refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero' (.of_forall fun _ ↦ norm_nonneg _)
    ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
    (by simpa using (tendsto_inv_atTop_zero (𝕜 := ℝ)).const_mul (‖a‖ * (2 / ‖r‖))))
  rw [hint T, norm_mul, norm_mul, norm_inv, Complex.norm_real, Real.norm_of_nonneg hT.le, norm_div]
  have h1 : ‖Complex.exp (r * (T : ℂ))‖ = 1 := by
    rw [show r * (T : ℂ) = ((-2 * Real.pi * (c - d) * T : ℝ) : ℂ) * Complex.I by
      dsimp [r]; push_cast; ring, Complex.norm_exp_ofReal_mul_I]
  have hnum : ‖Complex.exp (r * (T : ℂ)) - 1‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [h1, norm_one]; norm_num)
  calc T⁻¹ * (‖a‖ * (‖Complex.exp (r * (T : ℂ)) - 1‖ / ‖r‖))
      ≤ T⁻¹ * (‖a‖ * (2 / ‖r‖)) := by gcongr
    _ = ‖a‖ * (2 / ‖r‖) * T⁻¹ := by ring

private lemma tendsto_cesaro_exp_sum_zero {S : Finset ℝ} (w : ℝ → ℂ)
    (hlim : Tendsto (fun t : ℝ ↦
      ‖∑ c ∈ S, w c * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (c : ℂ))‖ ^ 2)
      atTop (𝓝 0)) :
    ∀ c ∈ S, w c = 0 := by
  let f : ℝ → ℂ := fun t ↦ ∑ c ∈ S, w c * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * (c : ℂ))
  let B : ℝ := (∑ c ∈ S, ‖w c‖) ^ 2
  have hf_cont : Continuous f := by dsimp [f]; fun_prop
  have hf_bound : ∀ t : ℝ, ‖f t‖ ^ 2 ≤ B := fun t ↦
    pow_le_pow_left₀ (norm_nonneg _) ((norm_sum_le _ _).trans (Finset.sum_le_sum fun c _ ↦ by
      rw [norm_mul, show -2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (c : ℂ) =
          ((-2 * Real.pi * t * c : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, mul_one])) 2
  have hces_zero : Tendsto (fun T : ℝ ↦ T⁻¹ * ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨M₀, hM₀⟩ := Metric.tendsto_atTop.mp hlim (ε / 2) (by linarith)
    let M : ℝ := max M₀ 0
    refine ⟨max (M + 1) (2 * M * B / ε + 1), fun T hT ↦ ?_⟩
    have hT_pos : 0 < T := by linarith [le_trans (le_max_left _ _) hT, le_max_right M₀ 0]
    have hint1 : IntervalIntegrable (fun t : ℝ ↦ ‖f t‖ ^ 2) volume 0 M :=
      (hf_cont.norm.pow 2).intervalIntegrable 0 M
    have hint2 : IntervalIntegrable (fun t : ℝ ↦ ‖f t‖ ^ 2) volume M T :=
      (hf_cont.norm.pow 2).intervalIntegrable M T
    have hI1 : ∫ t in (0 : ℝ)..M, ‖f t‖ ^ 2 ≤ M * B := by
      simpa using intervalIntegral.integral_mono_on (le_max_right _ _) hint1
        intervalIntegrable_const fun t _ ↦ hf_bound t
    have hI2 : ∫ t in M..T, ‖f t‖ ^ 2 ≤ T * (ε / 2) := by
      have h1 : ∫ t in M..T, ‖f t‖ ^ 2 ≤ (T - M) * (ε / 2) := by
        simpa [smul_eq_mul, mul_div_assoc] using
          intervalIntegral.integral_mono_on (by linarith [le_trans (le_max_left _ _) hT]) hint2
            intervalIntegrable_const fun t ht ↦ by
              have hd := hM₀ t (le_trans (le_max_left _ _) ht.1)
              rw [Real.dist_eq, sub_zero, abs_of_nonneg (sq_nonneg _)] at hd; exact hd.le
      exact h1.trans (mul_le_mul_of_nonneg_right (by linarith [le_max_right M₀ 0]) (by positivity))
    have hMB_lt : M * B / T < ε / 2 := by
      rw [div_lt_iff₀ hT_pos]
      have h1 : 2 * M * B / ε < T := by linarith [le_trans (le_max_right _ _) hT]
      have h2 := mul_lt_mul_of_pos_left h1 (by positivity : (0 : ℝ) < ε / 2)
      calc M * B = (ε / 2) * (2 * M * B / ε) := by field_simp
        _ < (ε / 2) * T := h2
    rw [Real.dist_eq, sub_zero, abs_of_nonneg (mul_nonneg (inv_nonneg.mpr hT_pos.le)
      (intervalIntegral.integral_nonneg hT_pos.le fun _ _ ↦ sq_nonneg _))]
    calc T⁻¹ * ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2
        = T⁻¹ * ((∫ t in (0 : ℝ)..M, ‖f t‖ ^ 2) + ∫ t in M..T, ‖f t‖ ^ 2) := by
          rw [intervalIntegral.integral_add_adjacent_intervals hint1 hint2]
      _ ≤ T⁻¹ * (M * B + T * (ε / 2)) := by gcongr
      _ = M * B / T + ε / 2 := by field_simp
      _ < ε := by linarith
  have hces_alg : Tendsto (fun T : ℝ ↦ (T⁻¹ : ℂ) * ∫ t in (0 : ℝ)..T, ((‖f t‖ ^ 2 : ℝ) : ℂ))
      atTop (𝓝 (∑ c ∈ S, (‖w c‖ ^ 2 : ℂ))) := by
    have hpt : ∀ t : ℝ, ((‖f t‖ ^ 2 : ℝ) : ℂ) = ∑ c ∈ S, ∑ d ∈ S, w c * starRingEnd ℂ (w d) *
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((c - d : ℝ) : ℂ)) := fun t ↦ by
      rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self]
      dsimp [f]; rw [map_sum, Finset.sum_mul]; simp_rw [Finset.mul_sum]; rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun c _ ↦ Finset.sum_congr rfl fun d _ ↦ ?_
      rw [map_mul, ← Complex.exp_conj,
        show (starRingEnd ℂ) (-2 * (Real.pi : ℂ) * Complex.I * (t : ℂ) * (d : ℂ)) =
          2 * Real.pi * Complex.I * (t : ℂ) * (d : ℂ) by
          simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]; ring,
        mul_mul_mul_comm, ← Complex.exp_add]
      congr 1
      · ring
      · congr 1; push_cast; ring
    have hsum_lim : ∀ c ∈ S, ∀ d ∈ S, Tendsto (fun T : ℝ ↦ (T⁻¹ : ℂ) *
        (w c * starRingEnd ℂ (w d) * ∫ t in (0 : ℝ)..T,
          Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((c - d : ℝ) : ℂ))))
        atTop (𝓝 (if c = d then (‖w c‖ ^ 2 : ℂ) else 0)) := fun c _ d _ ↦ by
      by_cases hcd : c = d
      · subst hcd
        simp only [sub_self, Complex.ofReal_zero, mul_zero, Complex.exp_zero,
          intervalIntegral.integral_const, Complex.real_smul, mul_one, sub_zero, ↓reduceIte]
        refine tendsto_const_nhds.congr' ((eventually_gt_atTop (0 : ℝ)).mono fun T hT ↦ ?_)
        have hT0 : (T : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hT.ne'
        calc (‖w c‖ ^ 2 : ℂ) = (starRingEnd ℂ (w c) * w c) * ((T⁻¹ : ℂ) * (T : ℂ)) := by
              rw [inv_mul_cancel₀ hT0, mul_one, ← Complex.normSq_eq_conj_mul_self,
                Complex.normSq_eq_norm_sq, Complex.ofReal_pow]
          _ = (T⁻¹ : ℂ) * (w c * starRingEnd ℂ (w c) * (T : ℂ)) := by ring
      · simp only [hcd, ↓reduceIte]; exact tendsto_cesaro_cexp_zero hcd (w c * starRingEnd ℂ (w d))
    have hlim_sum := tendsto_finsetSum S fun c hc ↦
      tendsto_finsetSum S fun d hd ↦ hsum_lim c hc d hd
    rw [Finset.sum_congr rfl fun c hc ↦ by rw [Finset.sum_ite_eq, ite_eq_left_iff.mpr fun h ↦
        absurd hc h]] at hlim_sum
    refine hlim_sum.congr fun T ↦ ?_
    symm; simp_rw [hpt]
    rw [intervalIntegral.integral_finsetSum (s := S) (f := fun c t ↦ ∑ d ∈ S, w c *
        starRingEnd ℂ (w d) * Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((c - d : ℝ) : ℂ)))
        (fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 T), Finset.mul_sum]
    refine Finset.sum_congr rfl fun c _ ↦ ?_
    rw [intervalIntegral.integral_finsetSum (s := S) (f := fun d t ↦ w c * starRingEnd ℂ (w d) *
        Complex.exp (-2 * Real.pi * Complex.I * (t : ℂ) * ((c - d : ℝ) : ℂ)))
        (fun _ _ ↦ Continuous.intervalIntegrable (by fun_prop) 0 T), Finset.mul_sum]
    exact Finset.sum_congr rfl fun d _ ↦ by rw [intervalIntegral.integral_const_mul]
  have hces_zeroC : Tendsto (fun T : ℝ ↦ (T⁻¹ : ℂ) * ∫ t in (0 : ℝ)..T, ((‖f t‖ ^ 2 : ℝ) : ℂ))
      atTop (𝓝 0) := by
    rw [show (fun T : ℝ ↦ (T⁻¹ : ℂ) * ∫ t in (0 : ℝ)..T, ((‖f t‖ ^ 2 : ℝ) : ℂ)) =
        fun T : ℝ ↦ ((T⁻¹ * ∫ t in (0 : ℝ)..T, ‖f t‖ ^ 2 : ℝ) : ℂ) from
        funext fun T ↦ by rw [intervalIntegral.integral_ofReal]; push_cast; rfl]
    simpa [Function.comp_def] using (Complex.continuous_ofReal.tendsto 0).comp hces_zero
  have hzeroR : ∑ c ∈ S, ‖w c‖ ^ 2 = 0 := by
    have := congrArg Complex.re (tendsto_nhds_unique hces_alg hces_zeroC)
    simpa [Complex.re_sum, ← Complex.ofReal_pow] using this
  intro c hc
  exact norm_eq_zero.mp ((pow_eq_zero_iff (by norm_num : 2 ≠ 0)).mp (le_antisymm
    ((Finset.single_le_sum (fun d _ ↦ sq_nonneg (‖w d‖)) hc).trans hzeroR.le) (sq_nonneg _)))

/-- Impossibility of exact equality $H_\alpha(\omega) = G(\omega)$ on $(-\Omega, \Omega)$ for
any nontrivial integrable window $g$ on $[a, b]$. -/
theorem exact_A3_impossible {g : ℝ → ℂ} {a b Ω : ℝ} (hΩ : 0 < Ω)
    (hg : IntegrableOn g (Set.Icc a b)) (n : ℕ) (x α : Fin n → ℝ)
    (hA3 : ∀ ω ∈ Set.Ioo (-Ω) Ω, weightedFourierSum n x α ω = windowFourier g a b ω) :
    ∀ ω : ℝ, windowFourier g a b ω = 0 := by
  let H := weightedFourierSumComplex n x (fun j ↦ (α j : ℂ))
  let G := windowFourierComplex g a b
  have hH_eq : ∀ ω : ℝ, H (ω : ℂ) = weightedFourierSum n x α ω := fun ω ↦ by
    dsimp [H]; rw [weightedFourierSum_def, weightedFourierSumComplex_def]
  have hH_an : AnalyticOnNhd ℂ H Set.univ := fun z _ ↦
    (differentiable_weightedFourierSumComplex n x (fun j ↦ (α j : ℂ))).analyticAt z
  have hG_an : AnalyticOnNhd ℂ G Set.univ := fun z _ ↦
    (differentiable_windowFourierComplex hg).analyticAt z
  have hfreq : ∃ᶠ z in 𝓝[≠] (0 : ℂ), H z = G z := by
    rw [Filter.frequently_iff]; intro U hU
    obtain ⟨ε, hε, hball⟩ := Metric.mem_nhdsWithin_iff.mp hU
    let t : ℝ := min (ε / 2) (Ω / 2)
    have ht_pos : 0 < t := lt_min (half_pos hε) (half_pos hΩ)
    refine ⟨(t : ℂ), hball ⟨?_, Complex.ofReal_ne_zero.mpr ht_pos.ne'⟩, ?_⟩
    · rw [Metric.mem_ball, Complex.dist_eq, sub_zero, Complex.norm_real,
        Real.norm_of_nonneg ht_pos.le]
      exact (min_le_left _ _).trans_lt (half_lt_self hε)
    · rw [hH_eq t]; dsimp [G]; rw [← windowFourier_def]
      exact hA3 t ⟨by linarith [ht_pos], (min_le_right _ _).trans_lt (half_lt_self hΩ)⟩
  have hfull : ∀ ω : ℝ, weightedFourierSum n x α ω = windowFourier g a b ω := fun ω ↦ by
    rw [← hH_eq ω, windowFourier_def]
    exact hH_an.eqOn_of_preconnected_of_frequently_eq hG_an isPreconnected_univ (Set.mem_univ 0)
      hfreq (Set.mem_univ (ω : ℂ))
  have hG_rl : Tendsto (windowFourier g a b) atTop (𝓝 0) := by
    refine ((Real.zero_at_infty_fourier (Set.indicator (Set.Icc a b) g)).mono_left
      atTop_le_cocompact).congr fun ω ↦ ?_
    rw [Real.fourier_real_eq, windowFourier_eq_setIntegral,
      ← MeasureTheory.integral_indicator measurableSet_Icc]
    refine MeasureTheory.integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; rw [Circle.smul_def, smul_eq_mul, Real.fourierChar_apply,
      show ((2 * Real.pi * -(t * ω) : ℝ) : ℂ) * Complex.I =
        -2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ) by push_cast; ring]
    by_cases ht : t ∈ Set.Icc a b <;> simp [ht]
  have hH_rl : Tendsto (fun t : ℝ ↦ ‖weightedFourierSum n x α t‖ ^ 2) atTop (𝓝 0) := by
    simpa using ((continuous_norm.tendsto 0).comp (hG_rl.congr fun ω ↦ (hfull ω).symm)).pow 2
  obtain ⟨S, w, hw⟩ := weightedFourierSum_eq_distinct_sum n x α
  have hw0 := tendsto_cesaro_exp_sum_zero w (hH_rl.congr fun t ↦ by rw [hw t])
  intro ω; rw [← hfull ω, hw ω]
  exact Finset.sum_eq_zero fun c hc ↦ by rw [hw0 c hc, zero_mul]

/-- Literal `(A3)` exact window matching is false: no weights can match a nonzero integrable
window such as the unit box on `[0, 1]` identically on `(-Ω, Ω)`. -/
theorem exact_A3_refuted :
    ¬ ∀ (g : ℝ → ℂ) (a b Ω : ℝ), 0 < Ω → IntegrableOn g (Set.Icc a b) →
      ∃ (n : ℕ) (x α : Fin n → ℝ),
        ∀ ω ∈ Set.Ioo (-Ω) Ω, weightedFourierSum n x α ω = windowFourier g a b ω := by
  intro h
  obtain ⟨n, x, α, hA3⟩ := h (fun _ ↦ 1) 0 1 1 zero_lt_one continuousOn_const.integrableOn_Icc
  have h0 := exact_A3_impossible zero_lt_one continuousOn_const.integrableOn_Icc n x α hA3 0
  have hval : windowFourier (fun _ ↦ (1 : ℂ)) 0 1 0 = 1 := by
    rw [windowFourier_eq_setIntegral]
    simp [Real.volume_real_Icc_of_le (zero_le_one : (0 : ℝ) ≤ 1)]
  exact one_ne_zero (hval.symm.trans h0)

/-! ### Standing-Hypothesis Non-Vacuity and Refutation of the Aliasing Concentration Bound -/

private noncomputable def twoBoxSet : Set ℝ :=
  Set.Icc (-101 / 100 : ℝ) (-99 / 100) ∪ Set.Icc (99 / 100 : ℝ) (101 / 100)

private noncomputable def twoBoxPDF (x : ℝ) : ℝ :=
  Set.indicator twoBoxSet (fun _ ↦ 25) x

private noncomputable def twoBoxSpectralDensity (ω : ℝ) : ℝ :=
  Set.indicator (Set.Icc (-1 / 4 : ℝ) (1 / 4)) (fun _ ↦ 1 / 100) ω + twoBoxPDF ω

private lemma integrable_indicator_Icc_const (a b c : ℝ) :
    Integrable (Set.indicator (Set.Icc a b) (fun _ : ℝ ↦ c)) :=
  (integrableOn_const (hs := by rw [Real.volume_Icc]; exact ENNReal.ofReal_ne_top)
    ).integrable_indicator measurableSet_Icc

private lemma twoBoxSet_measurable : MeasurableSet twoBoxSet :=
  measurableSet_Icc.union measurableSet_Icc

private lemma twoBoxSet_disjoint :
    Disjoint (Set.Icc (-101 / 100 : ℝ) (-99 / 100)) (Set.Icc (99 / 100 : ℝ) (101 / 100)) :=
  Set.disjoint_left.mpr fun _ h1 h2 ↦ by linarith [h1.2, h2.1]

private lemma twoBoxPDF_eq_add (x : ℝ) :
    twoBoxPDF x = Set.indicator (Set.Icc (-101 / 100 : ℝ) (-99 / 100)) (fun _ ↦ 25) x +
      Set.indicator (Set.Icc (99 / 100 : ℝ) (101 / 100)) (fun _ ↦ 25) x :=
  congrFun (Set.indicator_union_of_disjoint twoBoxSet_disjoint _) x

private lemma twoBoxPDF_even (x : ℝ) : twoBoxPDF (-x) = twoBoxPDF x := by
  dsimp [twoBoxPDF, twoBoxSet]
  have heq : (-x ∈ Set.Icc (-101 / 100 : ℝ) (-99 / 100) ∪ Set.Icc (99 / 100 : ℝ) (101 / 100)) ↔
      (x ∈ Set.Icc (-101 / 100 : ℝ) (-99 / 100) ∪ Set.Icc (99 / 100 : ℝ) (101 / 100)) := by
    simp only [Set.mem_union, Set.mem_Icc]
    constructor <;> rintro (⟨h1, h2⟩ | ⟨h1, h2⟩) <;> [right; left; right; left] <;>
      exact ⟨by linarith, by linarith⟩
  simp_rw [Set.indicator_apply, heq]

private lemma twoBoxPDF_integrable : Integrable twoBoxPDF := by
  rw [show twoBoxPDF = _ from funext twoBoxPDF_eq_add]
  exact (integrable_indicator_Icc_const _ _ 25).add (integrable_indicator_Icc_const _ _ 25)

private lemma twoBoxPDF_integral : ∫ x : ℝ, twoBoxPDF x = 1 := by
  rw [show twoBoxPDF = _ from funext twoBoxPDF_eq_add]
  rw [integral_add (integrable_indicator_Icc_const _ _ _) (integrable_indicator_Icc_const _ _ _),
    integral_indicator measurableSet_Icc, integral_indicator measurableSet_Icc,
    setIntegral_const, setIntegral_const]
  simp [Measure.real, Real.volume_Icc]; norm_num

private lemma twoBoxPDF_isSymmetric : IsSymmetricSamplingPDF twoBoxPDF (101 / 100) := by
  refine (isSymmetricSamplingPDF_iff twoBoxPDF (101 / 100)).mpr ⟨by norm_num, twoBoxPDF_integrable,
    fun x ↦ Set.indicator_nonneg (fun _ _ ↦ by norm_num) x, twoBoxPDF_integral, twoBoxPDF_even,
    fun x hx ↦ Set.indicator_of_notMem (fun h ↦ hx ?_) _⟩
  rcases h with h | h <;> exact ⟨by linarith [h.1], by linarith [h.2]⟩

private lemma twoBoxPDF_charFun_quarter : samplingCharFun twoBoxPDF (1 / 4) = 0 := by
  rw [samplingCharFun_def]
  let f₁ : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * (1 / 4) * x) *
    Set.indicator (Set.Icc (-101 / 100 : ℝ) (-99 / 100)) (fun _ ↦ 25) x
  let f₂ : ℝ → ℝ := fun x ↦ Real.cos (2 * Real.pi * (1 / 4) * x) *
    Set.indicator (Set.Icc (99 / 100 : ℝ) (101 / 100)) (fun _ ↦ 25) x
  have hi : ∀ a b : ℝ, Integrable (fun x : ℝ ↦ Real.cos (2 * Real.pi * (1 / 4) * x) *
      Set.indicator (Set.Icc a b) (fun _ ↦ (25 : ℝ)) x) := fun a b ↦
    ((integrable_indicator_Icc_const a b 25).norm.mono'
      ((Continuous.aestronglyMeasurable (by fun_prop)).mul
        ((measurable_const.indicator measurableSet_Icc).aestronglyMeasurable))
      (.of_forall fun x ↦ by
        rw [Real.norm_eq_abs, abs_mul, Real.norm_eq_abs]
        exact mul_le_of_le_one_left (abs_nonneg _) (Real.abs_cos_le_one _)))
  have hI1 : ∫ x : ℝ, f₁ x = ∫ x : ℝ, f₂ x := by
    rw [← integral_neg_eq_self (μ := volume) f₁]
    refine integral_congr_ae (.of_forall fun x ↦ ?_)
    dsimp [f₁, f₂]; rw [show 2 * Real.pi * (1 / 4) * -x = -(2 * Real.pi * (1 / 4) * x) by ring,
      Real.cos_neg]
    have heq : (-x ∈ Set.Icc (-101 / 100 : ℝ) (-99 / 100)) ↔
        (x ∈ Set.Icc (99 / 100 : ℝ) (101 / 100)) :=
      ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
    simp_rw [Set.indicator_apply, heq]
  have hI2 : ∫ x : ℝ, f₂ x = 0 := by
    have heq : f₂ = Set.indicator (Set.Icc (99 / 100 : ℝ) (101 / 100))
        (fun x : ℝ ↦ 25 * Real.cos (Real.pi / 2 * x)) := funext fun x ↦ by
      dsimp [f₂]; by_cases hx : x ∈ Set.Icc (99 / 100 : ℝ) (101 / 100) <;> simp [hx]; ring
    rw [heq, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num), intervalIntegral.integral_const_mul]
    have hpi2 : Real.pi / 2 ≠ 0 := div_ne_zero Real.pi_ne_zero two_ne_zero
    have hderiv : ∀ x ∈ Set.uIcc (99 / 100 : ℝ) (101 / 100),
        HasDerivAt (fun t : ℝ ↦ Real.sin (Real.pi / 2 * t) / (Real.pi / 2))
          (Real.cos (Real.pi / 2 * x)) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ Real.pi / 2 * t) (Real.pi / 2) x := by
        simpa using (hasDerivAt_id x).const_mul (Real.pi / 2)
      simpa [mul_div_cancel_right₀ _ hpi2] using
        ((Real.hasDerivAt_sin (Real.pi / 2 * x)).comp x hlin).div_const (Real.pi / 2)
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      show Real.pi / 2 * (101 / 100 : ℝ) = Real.pi / 2 + Real.pi / 200 by ring,
      show Real.pi / 2 * (99 / 100 : ℝ) = Real.pi / 2 - Real.pi / 200 by ring,
      Real.sin_add, Real.sin_pi_div_two, Real.cos_pi_div_two, Real.sin_pi_div_two_sub]
    ring
  rw [show (fun x : ℝ ↦ Real.cos (2 * Real.pi * (1 / 4) * x) * twoBoxPDF x) =
      fun x : ℝ ↦ f₁ x + f₂ x from funext fun x ↦ by
        dsimp [f₁, f₂]; rw [twoBoxPDF_eq_add x]; ring,
    integral_add (hi _ _) (hi _ _), hI1, hI2, add_zero]

private lemma twoBoxSpectralDensity_isSpectral : IsSpectralDensity twoBoxSpectralDensity := by
  refine (isSpectralDensity_iff twoBoxSpectralDensity).mpr ⟨
    (integrable_indicator_Icc_const (-1 / 4) (1 / 4) (1 / 100)).add twoBoxPDF_integrable,
    fun ω ↦ add_nonneg (Set.indicator_nonneg (fun _ _ ↦ by norm_num) ω)
      (Set.indicator_nonneg (fun _ _ ↦ by norm_num) ω),
    fun ω ↦ ?_⟩
  dsimp [twoBoxSpectralDensity]; rw [twoBoxPDF_even]
  have heq : (-ω ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)) ↔ (ω ∈ Set.Icc (-1 / 4 : ℝ) (1 / 4)) :=
    ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
  simp_rw [Set.indicator_apply, heq]

private lemma twoBoxSpectralDensity_uncontrolled_integral :
    ∫ ω in uncontrolledBand (1 / 4) 0, twoBoxSpectralDensity ω = 1 := by
  have heq : Set.EqOn twoBoxSpectralDensity twoBoxPDF (uncontrolledBand (1 / 4) 0) :=
    fun ω hω ↦ by
      dsimp [twoBoxSpectralDensity]
      have hnot : ω ∉ Set.Icc (-1 / 4 : ℝ) (1 / 4) := fun h ↦ by
        rw [mem_uncontrolledBand_iff] at hω; rcases hω with hlt | hgt <;> linarith [h.1, h.2]
      rw [Set.indicator_of_notMem hnot, zero_add]
  rw [MeasureTheory.setIntegral_congr_fun (measurableSet_uncontrolledBand _ _) heq]
  have hzero : ∫ ω in (uncontrolledBand (1 / 4) 0)ᶜ, twoBoxPDF ω = 0 :=
    MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦ by
      rw [Set.mem_compl_iff, mem_uncontrolledBand_iff, not_or, not_lt, not_lt] at hω
      exact Set.indicator_of_notMem (fun h ↦ by rcases h with h | h <;> linarith [h.1, h.2]) _
  have hadd := MeasureTheory.integral_add_compl (measurableSet_uncontrolledBand (1 / 4) 0)
    twoBoxPDF_integrable
  rwa [hzero, add_zero, twoBoxPDF_integral] at hadd

private lemma expectation_weightedFourierSum_eq_windowFourier {p : ℝ → ℝ} {a : ℝ}
    (hp : IsSymmetricSamplingPDF p a) (n : ℕ) (α : Fin n → ℝ) (ω : ℝ) :
    ∫ x : Fin n → ℝ, weightedFourierSum n x α ω
        ∂(Measure.pi fun _ : Fin n ↦ volume.withDensity fun t ↦ ENNReal.ofReal (p t)) =
      (∑ j : Fin n, (α j : ℂ)) * windowFourier (fun t ↦ (p t : ℂ)) (-a) a ω := by
  obtain ⟨_, _, _, _, _, hp_supp⟩ := (isSymmetricSamplingPDF_iff p a).mp hp
  let μ := volume.withDensity fun t ↦ ENNReal.ofReal (p t)
  have hμ : IsProbabilityMeasure μ := isProbabilityMeasure_samplingMeasure hp
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ μ
  simp_rw [weightedFourierSum_apply]
  have hint_j : ∀ j : Fin n, Integrable (fun x : Fin n → ℝ ↦
      (α j : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (x j : ℂ))) P :=
    fun j ↦ Integrable.of_bound ((Continuous.measurable (by fun_prop) : Measurable fun t : ℝ ↦
      (α j : ℂ) * Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))).comp_aemeasurable
      (measurable_pi_apply j).aemeasurable).aestronglyMeasurable |α j| (.of_forall fun x ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
          show -2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (x j : ℂ) =
            ((-2 * Real.pi * ω * x j : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.norm_exp_ofReal_mul_I, mul_one])
  rw [MeasureTheory.integral_finsetSum Finset.univ fun j _ ↦ hint_j j]
  have hcoord : ∀ j : Fin n, ∫ x : Fin n → ℝ, (α j : ℂ) *
      Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (x j : ℂ)) ∂P =
      (α j : ℂ) * windowFourier (fun t ↦ (p t : ℂ)) (-a) a ω := fun j ↦ by
    rw [integral_const_mul, show (fun x : Fin n → ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (x j : ℂ))) =
        (fun t : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (t : ℂ))) ∘
          Function.eval j from rfl,
      (measurePreserving_eval (fun _ : Fin n ↦ μ) j).hasLaw.integral_comp
        (Continuous.aestronglyMeasurable (by fun_prop)), integral_samplingMeasure hp]
    have hsupp : Function.support (fun t : ℝ ↦ (p t : ℂ)) ⊆ Set.Icc (-a) a := fun t ht ↦ by
      by_contra hnot; exact ht (by simp [hp_supp t hnot])
    rw [← windowFourier_eq_integral_of_support_subset hsupp ω]
  simp_rw [hcoord, ← Finset.sum_mul]

/-- Joint non-vacuity of the standing sampling, spectral-density, exact `(A4)` characteristic
root, `(A5)` weight-bound, and unbiased-window expectations on a non-degenerate witness. -/
theorem standing_hypotheses_aliasing_nonempty :
    ∃ (n : ℕ) (a Ω ξ : ℝ) (p S : ℝ → ℝ) (α : Fin n → ℝ),
      0 < n ∧
      IsSymmetricSamplingPDF p a ∧
      IsSpectralDensity S ∧
      0 < Ω ∧
      0 < S ξ ∧
      0 < ∫ ω in uncontrolledBand Ω ξ, S ω ∧
      samplingCharFun p Ω = 0 ∧
      ∑ j : Fin n, |α j| = 1 ∧
      (∀ ω : ℝ,
        ∫ x : Fin n → ℝ, weightedFourierSum n x α ω
          ∂(Measure.pi fun _ : Fin n ↦ volume.withDensity fun t ↦ ENNReal.ofReal (p t)) =
          windowFourier (fun t ↦ (p t : ℂ)) (-a) a ω) := by
  let p := twoBoxPDF; let S := twoBoxSpectralDensity; let α : Fin 4 → ℝ := fun _ ↦ 1 / 4
  have hp := twoBoxPDF_isSymmetric; have hS := twoBoxSpectralDensity_isSpectral
  refine ⟨4, 101 / 100, 1 / 4, 0, p, S, α, by norm_num, hp, hS, by norm_num, ?_, ?_,
    twoBoxPDF_charFun_quarter, ?_, fun ω ↦ ?_⟩
  · dsimp [S, twoBoxSpectralDensity]; rw [Set.indicator_of_mem (by constructor <;> norm_num)]
    have hp_nn : 0 ≤ p 0 := Set.indicator_nonneg (fun _ _ ↦ by norm_num) 0
    linarith
  · rw [twoBoxSpectralDensity_uncontrolled_integral]; norm_num
  · simp [α]
  · rw [expectation_weightedFourierSum_eq_windowFourier hp 4 α ω]
    have hsum : (∑ j : Fin 4, (α j : ℂ)) = 1 := by simp [α]
    rw [hsum, one_mul]

private lemma cos_two_pi_mul_ge_nine_tenths {ω x : ℝ} (hω : ω ∈ twoBoxSet) (hx : x ∈ twoBoxSet) :
    (9 / 10 : ℝ) ≤ Real.cos (2 * Real.pi * ω * x) := by
  have habs : ∀ t ∈ twoBoxSet, 99 / 100 ≤ |t| ∧ |t| ≤ 101 / 100 := fun t ht ↦ by
    rcases ht with h | h
    · rw [abs_of_nonpos (by linarith [h.2])]; exact ⟨by linarith [h.2], by linarith [h.1]⟩
    · rw [abs_of_nonneg (by linarith [h.1])]; exact h
  have hω' := habs ω hω; have hx' := habs x hx
  have hprod : (99 / 100 : ℝ) * (99 / 100) ≤ |ω * x| ∧ |ω * x| ≤ (101 / 100) * (101 / 100) := by
    rw [abs_mul]; exact ⟨mul_le_mul hω'.1 hx'.1 (by norm_num) (by linarith [hω'.1]),
      mul_le_mul hω'.2 hx'.2 (abs_nonneg _) (by norm_num)⟩
  let u : ℝ := |ω * x| - 1
  have hu : |u| ≤ 201 / 10000 := abs_le.mpr ⟨by linarith [hprod.1], by linarith [hprod.2]⟩
  have hcos_eq : Real.cos (2 * Real.pi * ω * x) = Real.cos (2 * Real.pi * u) := by
    have h1 : Real.cos (2 * Real.pi * ω * x) = Real.cos (2 * Real.pi * |ω * x|) := by
      rcases abs_choice (ω * x) with h | h <;> simp [mul_assoc, h]
    rw [h1, show 2 * Real.pi * |ω * x| = 2 * Real.pi * u + 2 * Real.pi by dsimp [u]; ring,
      Real.cos_add_two_pi]
  rw [hcos_eq]
  have hba : |2 * Real.pi * u| ≤ 2 * 4 * (201 / 10000) := by
    rw [abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * Real.pi)]
    exact mul_le_mul (mul_le_mul_of_nonneg_left Real.pi_le_four (by norm_num)) hu
      (abs_nonneg _) (by norm_num)
  have hsq : (2 * Real.pi * u) ^ 2 ≤ (2 * 4 * (201 / 10000 : ℝ)) ^ 2 := by
    rw [← sq_abs (2 * Real.pi * u)]; exact pow_le_pow_left₀ (abs_nonneg _) hba 2
  linarith [Real.one_sub_sq_div_two_le_cos (x := 2 * Real.pi * u)]

private lemma twoBoxSpectralDensity_zero : twoBoxSpectralDensity 0 = 1 / 100 := by
  dsimp [twoBoxSpectralDensity, twoBoxPDF]
  rw [Set.indicator_of_mem (by constructor <;> norm_num),
    Set.indicator_of_notMem (by rintro (h | h) <;> linarith [h.1, h.2])]; norm_num

private lemma twoBox_aliasing_prob_one {n : ℕ} (hn : 1 ≤ n) :
    (Measure.pi fun _ : Fin n ↦
        volume.withDensity fun x ↦ ENNReal.ofReal (twoBoxPDF x)).real
      {x | 64 * twoBoxSpectralDensity 0 ≤
        aliasingBias n x (fun _ ↦ 1 / (n : ℝ)) twoBoxSpectralDensity (1 / 4) 0} = 1 := by
  let p := twoBoxPDF; let S := twoBoxSpectralDensity
  let α : Fin n → ℝ := fun _ ↦ 1 / (n : ℝ)
  have hp := twoBoxPDF_isSymmetric; have hS := twoBoxSpectralDensity_isSpectral
  obtain ⟨hS_int, hS_nn, _⟩ := (isSpectralDensity_iff S).mp hS
  have hμ : IsProbabilityMeasure (volume.withDensity fun t ↦ ENNReal.ofReal (p t)) :=
    isProbabilityMeasure_samplingMeasure hp
  let μ := volume.withDensity fun t ↦ ENNReal.ofReal (p t)
  let P := Measure.pi fun _ : Fin n ↦ μ
  have hμA : μ twoBoxSet = 1 := by
    have hcomp : μ twoBoxSetᶜ = 0 := by
      rw [MeasureTheory.withDensity_apply _ twoBoxSet_measurable.compl]
      refine MeasureTheory.setLIntegral_eq_zero twoBoxSet_measurable.compl fun x hx ↦ ?_
      dsimp [p, twoBoxPDF]; rw [Set.indicator_of_notMem hx, ENNReal.ofReal_zero]
    have htot := MeasureTheory.measure_add_measure_compl twoBoxSet_measurable (μ := μ)
    rwa [hcomp, add_zero, measure_univ] at htot
  let E_supp : Set (Fin n → ℝ) := Set.pi Set.univ fun _ ↦ twoBoxSet
  have hP_supp : P.real E_supp = 1 := by
    have hpi : P E_supp = 1 := by dsimp [P, E_supp]; rw [Measure.pi_pi]; simp [hμA]
    simp [Measure.real, hpi]
  have hsub : E_supp ⊆ {x | 64 * S 0 ≤ aliasingBias n x α S (1 / 4) 0} := by
    intro x hx; change 64 * S 0 ≤ aliasingBias n x α S (1 / 4) 0
    have hnorm_sq : ∀ ω ∈ twoBoxSet, (81 / 100 : ℝ) ≤ ‖weightedFourierSum n x α ω‖ ^ 2 :=
      fun ω hω ↦ by
        have hre : (9 / 10 : ℝ) ≤ (weightedFourierSum n x α ω).re := by
          rw [weightedFourierSum_apply, Complex.re_sum]
          have hsum_lb : (9 / 10 : ℝ) = ∑ _j : Fin n, (9 / 10 : ℝ) * (1 / (n : ℝ)) := by
            have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            simp [Finset.sum_const]; field_simp [hn0]
          rw [hsum_lb]
          refine Finset.sum_le_sum fun j _ ↦ ?_
          rw [show -2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (x j : ℂ) =
              ((-2 * Real.pi * ω * x j : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero,
            Complex.exp_ofReal_mul_I_re,
            show -2 * Real.pi * ω * x j = -(2 * Real.pi * ω * x j) by ring, Real.cos_neg]
          have hc := cos_two_pi_mul_ge_nine_tenths hω (hx j (Set.mem_univ j))
          have ha : α j = 1 / (n : ℝ) := rfl; rw [ha]
          nlinarith [show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
        have h1 : (9 / 10 : ℝ) ^ 2 ≤ (weightedFourierSum n x α ω).re ^ 2 :=
          pow_le_pow_left₀ (by norm_num) hre 2
        have h2 : (weightedFourierSum n x α ω).re ^ 2 ≤ ‖weightedFourierSum n x α ω‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, Complex.normSq_apply]; nlinarith
        linarith
    have hA_sub : twoBoxSet ⊆ uncontrolledBand (1 / 4) 0 := fun ω hω ↦ by
      rw [mem_uncontrolledBand_iff]
      rcases hω with h | h <;> [exact Or.inl (by linarith [h.2]); exact Or.inr (by linarith [h.1])]
    have hint_E : IntegrableOn (fun ω : ℝ ↦ ‖weightedFourierSum n x α (ω - 0)‖ ^ 2 * S ω)
        (uncontrolledBand (1 / 4) 0) := by
      have heq : (fun ω : ℝ ↦ ‖weightedFourierSum n x α (ω - 0)‖ ^ 2 * S ω) =
          fun ω : ℝ ↦ ‖weightedFourierSum n x α (0 - ω)‖ ^ 2 * S ω :=
        funext fun ω ↦ by rw [show ω - 0 = -(0 - ω) by ring, norm_weightedFourierSum_neg]
      rw [heq]; exact (integrable_norm_sq_weightedFourierSum_mul hS n x α 0).integrableOn
    have hS_A : ∫ ω in twoBoxSet, S ω = 1 := by
      have heq : Set.EqOn S p twoBoxSet := fun ω hω ↦ by
        dsimp [S, twoBoxSpectralDensity]
        have hnot : ω ∉ Set.Icc (-1 / 4 : ℝ) (1 / 4) := fun hc ↦ by
          rcases hω with h | h <;> linarith [h.1, h.2, hc.1, hc.2]
        rw [Set.indicator_of_notMem hnot, zero_add]
      rw [MeasureTheory.setIntegral_congr_fun twoBoxSet_measurable heq]
      have hzero : ∫ ω in twoBoxSetᶜ, p ω = 0 :=
        MeasureTheory.setIntegral_eq_zero_of_forall_eq_zero fun ω hω ↦
          Set.indicator_of_notMem hω _
      have hadd := MeasureTheory.integral_add_compl twoBoxSet_measurable twoBoxPDF_integrable
      rwa [hzero, add_zero, twoBoxPDF_integral] at hadd
    have hlow : (81 / 100 : ℝ) ≤ aliasingBias n x α S (1 / 4) 0 := by
      rw [aliasingBias_def]
      calc (81 / 100 : ℝ) = ∫ ω in twoBoxSet, (81 / 100 : ℝ) * S ω := by
            rw [MeasureTheory.integral_const_mul, hS_A, mul_one]
        _ ≤ ∫ ω in twoBoxSet, ‖weightedFourierSum n x α (ω - 0)‖ ^ 2 * S ω :=
            MeasureTheory.setIntegral_mono_on ((hS_int.const_mul (81 / 100)).integrableOn)
              (hint_E.mono_set hA_sub) twoBoxSet_measurable fun ω hω ↦ by
                rw [sub_zero]; exact mul_le_mul_of_nonneg_right (hnorm_sq ω hω) (hS_nn ω)
        _ ≤ ∫ ω in uncontrolledBand (1 / 4) 0,
              ‖weightedFourierSum n x α (ω - 0)‖ ^ 2 * S ω :=
            MeasureTheory.setIntegral_mono_set hint_E
              (.of_forall fun ω ↦ mul_nonneg (sq_nonneg _) (hS_nn ω))
              (Filter.Eventually.of_forall hA_sub)
    linarith [twoBoxSpectralDensity_zero]
  exact le_antisymm measureReal_le_one (hP_supp.symm.trans_le (MeasureTheory.measureReal_mono hsub))

/-- Refutation of the claimed finite-sample aliasing concentration inequality under all
standing and explicit hypotheses. -/
theorem thm_aliasing_refuted :
    ¬ ∀ (n : ℕ) (a Ω ξ β : ℝ) (p S : ℝ → ℝ) (α : Fin n → ℝ),
      IsSymmetricSamplingPDF p a → IsSpectralDensity S → 0 < n → 0 < Ω → 0 < S ξ →
      0 < ∫ ω in uncontrolledBand Ω ξ, S ω → samplingCharFun p Ω = 0 → ∑ j, |α j| = 1 →
      0 < β →
      (Measure.pi fun _ : Fin n ↦ volume.withDensity fun x ↦ ENNReal.ofReal (p x)).real
          {x | β * S ξ ≤ aliasingBias n x α S Ω ξ} ≤
        2 * Real.exp (-(β * S ξ) / (2 * (∑ j, α j ^ 2) * ∫ ω in uncontrolledBand Ω ξ, S ω)) := by
  intro hclaim
  let α : Fin 4 → ℝ := fun _ ↦ 1 / 4
  have hS0 := twoBoxSpectralDensity_zero
  have hI := twoBoxSpectralDensity_uncontrolled_integral
  have hbound := hclaim 4 (101 / 100) (1 / 4) 0 64 twoBoxPDF twoBoxSpectralDensity α
    twoBoxPDF_isSymmetric twoBoxSpectralDensity_isSpectral (by norm_num) (by norm_num)
    (by linarith [hS0]) (by linarith [hI]) twoBoxPDF_charFun_quarter (by simp [α]) (by norm_num)
  have hLHS : (Measure.pi fun _ : Fin 4 ↦
      volume.withDensity fun x ↦ ENNReal.ofReal (twoBoxPDF x)).real
      {x | 64 * twoBoxSpectralDensity 0 ≤ aliasingBias 4 x α twoBoxSpectralDensity (1 / 4) 0} =
      1 := by simpa [α] using twoBox_aliasing_prob_one (by norm_num : 1 ≤ 4)
  have hRHS : 2 * Real.exp (-(64 * twoBoxSpectralDensity 0) /
      (2 * (∑ j : Fin 4, α j ^ 2) *
        ∫ ω in uncontrolledBand (1 / 4) 0, twoBoxSpectralDensity ω)) < 1 := by
    have hsum_sq : ∑ j : Fin 4, α j ^ 2 = 1 / 4 := by simp [α]; norm_num
    rw [hS0, hI, hsum_sq, show -(64 * (1 / 100 : ℝ)) / (2 * (1 / 4) * 1) = -(32 / 25) by norm_num,
      Real.exp_neg]
    have hle : (57 / 25 : ℝ) ≤ Real.exp (32 / 25) := by linarith [Real.add_one_le_exp (32 / 25 : ℝ)]
    have hinv : (Real.exp (32 / 25))⁻¹ ≤ (25 / 57 : ℝ) := by
      rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]; nlinarith
    linarith
  linarith

/-- Asymptotic strengthening of `thm_aliasing_refuted`: for every `n ≥ 4`, the same `twoBoxPDF`,
`twoBoxSpectralDensity`, `Ω = 1 / 4`, `ξ = 0`, `β = 64`, and uniform weights `α n j = 1 / n`
satisfy all standing assumptions, `‖α n‖₂² = 1 / n → 0`, and expected window approximation error
`𝔼[‖H_{α_n} - G‖_{L²([-Ω, Ω])}²] ≤ 1 / (2 * n) → 0` for `g = twoBoxPDF`, yet the finite-sample
aliasing event `{x | β * S ξ ≤ aliasingBias n x (α n) S Ω ξ}` has probability `1`, strictly
exceeding `2 * exp (-(β * S ξ) / (2 * ‖α n‖₂² * ∫_{E_{Ω,ξ}} S)) = 2 * exp (-8 * n / 25) < 1`
for every `n ≥ 4` (which vanishes exponentially as `n → ∞`). -/
theorem thm_aliasing_refuted_for_all_ge_four :
    ∃ (a Ω ξ β : ℝ) (p S : ℝ → ℝ) (α : ∀ n : ℕ, Fin n → ℝ),
      IsSymmetricSamplingPDF p a ∧
      IsSpectralDensity S ∧
      0 < Ω ∧
      0 < S ξ ∧
      0 < ∫ ω in uncontrolledBand Ω ξ, S ω ∧
      samplingCharFun p Ω = 0 ∧
      0 < β ∧
      Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(β * S ξ) /
        (2 * (∑ j : Fin n, α n j ^ 2) * ∫ ω in uncontrolledBand Ω ξ, S ω))) atTop (𝓝 0) ∧
      ∀ n : ℕ, 4 ≤ n →
        (∑ j : Fin n, |α n j| = 1) ∧
        (∑ j : Fin n, α n j ^ 2 = 1 / (n : ℝ)) ∧
        (∫ x : Fin n → ℝ, (∫ ω in Set.Icc (-Ω) Ω,
            ‖weightedFourierSum n x (α n) ω -
              windowFourier (fun t ↦ (p t : ℂ)) (-a) a ω‖ ^ 2)
            ∂(Measure.pi fun _ : Fin n ↦ volume.withDensity fun t ↦ ENNReal.ofReal (p t)) ≤
          1 / (2 * (n : ℝ))) ∧
        ((Measure.pi fun _ : Fin n ↦ volume.withDensity fun t ↦ ENNReal.ofReal (p t)).real
            {x | β * S ξ ≤ aliasingBias n x (α n) S Ω ξ} = 1) ∧
        2 * Real.exp (-(β * S ξ) /
          (2 * (∑ j : Fin n, α n j ^ 2) * ∫ ω in uncontrolledBand Ω ξ, S ω)) < 1 := by
  let p := twoBoxPDF; let S := twoBoxSpectralDensity
  let α : ∀ n : ℕ, Fin n → ℝ := fun n _ ↦ 1 / (n : ℝ)
  have hp := twoBoxPDF_isSymmetric; have hS := twoBoxSpectralDensity_isSpectral
  obtain ⟨_, _, _, _, _, hp_supp⟩ := (isSymmetricSamplingPDF_iff p (101 / 100)).mp hp
  have hμ : IsProbabilityMeasure (volume.withDensity fun t ↦ ENNReal.ofReal (p t)) :=
    isProbabilityMeasure_samplingMeasure hp
  let μ := volume.withDensity fun t ↦ ENNReal.ofReal (p t)
  have hS0 := twoBoxSpectralDensity_zero
  have hI := twoBoxSpectralDensity_uncontrolled_integral
  have hsum_abs : ∀ n : ℕ, 1 ≤ n → ∑ j : Fin n, |α n j| = 1 := fun n hn ↦ by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [α, Finset.sum_const, Finset.card_fin, nsmul_eq_mul,
      abs_of_nonneg (by positivity : 0 ≤ (1 : ℝ) / (n : ℝ))]
    field_simp [hn0]
  have hsum_sq : ∀ n : ℕ, 1 ≤ n → ∑ j : Fin n, α n j ^ 2 = 1 / (n : ℝ) := fun n hn ↦ by
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    simp only [α, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]
    field_simp [hn0]
  have hRHS_eq : ∀ n : ℕ, 1 ≤ n →
      2 * Real.exp (-(64 * S 0) / (2 * (∑ j : Fin n, α n j ^ 2) *
        ∫ ω in uncontrolledBand (1 / 4) 0, S ω)) =
        2 * Real.exp (-(8 * (n : ℝ) / 25)) := fun n hn ↦ by
    dsimp [S]
    rw [hS0, hI, hsum_sq n hn]
    have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    congr 2; field_simp [hn0]; norm_num
  have htendsto : Tendsto (fun n : ℕ ↦ 2 * Real.exp (-(64 * S 0) /
      (2 * (∑ j : Fin n, α n j ^ 2) * ∫ ω in uncontrolledBand (1 / 4) 0, S ω))) atTop (𝓝 0) := by
    have hden : Tendsto (fun n : ℕ ↦ 1 + 8 * (n : ℝ) / 25) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun b ↦ ⟨Nat.ceil (25 * max b 0 / 8) + 1, fun n hn ↦ by
        have h1 : 25 * max b 0 / 8 ≤ (n : ℝ) :=
          (Nat.le_ceil _).trans (by exact_mod_cast (by omega : Nat.ceil (25 * max b 0 / 8) ≤ n))
        linarith [le_max_left b 0]⟩
    refine squeeze_zero' (.of_forall fun _ ↦ by positivity) ?_
      (by simpa using (tendsto_inv_atTop_zero.comp hden).const_mul 2)
    filter_upwards [eventually_ge_atTop 1] with n hn
    rw [hRHS_eq n hn, Real.exp_neg]
    refine mul_le_mul_of_nonneg_left ?_ (by norm_num)
    rw [inv_le_inv₀ (Real.exp_pos _) (by positivity)]
    linarith [Real.add_one_le_exp (8 * (n : ℝ) / 25)]
  refine ⟨101 / 100, 1 / 4, 0, 64, p, S, α, hp, hS, by norm_num, by linarith [hS0],
    by linarith [hI], twoBoxPDF_charFun_quarter, by norm_num, htendsto, fun n hn ↦ ?_⟩
  have hn1 : 1 ≤ n := by omega
  have hsum_1 : ∑ j : Fin n, |α n j| = 1 := hsum_abs n hn1
  have hsum_2 : ∑ j : Fin n, α n j ^ 2 = 1 / (n : ℝ) := hsum_sq n hn1
  let P : Measure (Fin n → ℝ) := Measure.pi fun _ ↦ μ
  let G : ℝ → ℂ := fun ω ↦ windowFourier (fun t ↦ (p t : ℂ)) (-(101 / 100)) (101 / 100) ω
  have hG_eq : ∀ ω : ℝ, G ω = (samplingCharFun p ω : ℂ) := fun ω ↦ by
    have hsupp : Function.support (fun t : ℝ ↦ (p t : ℂ)) ⊆
        Set.Icc (-(101 / 100 : ℝ)) (101 / 100) := fun t ht ↦ by
      by_contra hnot; exact ht (by simp [hp_supp t hnot])
    dsimp [G]
    rw [windowFourier_eq_integral_of_support_subset hsupp ω, ← samplingCharFun_neg p ω,
      ← samplingCharFun_eq_integral_exp hp (-ω)]
    dsimp [p]
    refine integral_congr_ae (.of_forall fun t ↦ ?_)
    dsimp only; congr 2; push_cast; ring
  have hG_cont : Continuous G := by
    have hG_eq' : G = fun ω : ℝ ↦
        windowFourierComplex (fun t ↦ (p t : ℂ)) (-(101 / 100)) (101 / 100) (ω : ℂ) :=
      funext fun ω ↦ windowFourier_def _ _ _ ω
    rw [hG_eq']
    exact (differentiable_windowFourierComplex
      twoBoxPDF_integrable.ofReal.integrableOn).continuous.comp Complex.continuous_ofReal
  have hpt_exp (ω : ℝ) : ∫ x : Fin n → ℝ, ‖weightedFourierSum n x (α n) ω - G ω‖ ^ 2 ∂P =
      (∫ x : Fin n → ℝ, ‖weightedFourierSum n x (α n) ω‖ ^ 2 ∂P) - ‖G ω‖ ^ 2 := by
    let Z : (Fin n → ℝ) → ℂ := fun x ↦ weightedFourierSum n x (α n) ω
    have hZ_cont : Continuous Z := by
      dsimp [Z]; simp_rw [weightedFourierSum_apply]; fun_prop
    have hZ_bd : ∀ x : Fin n → ℝ, ‖Z x‖ ≤ 1 := fun x ↦
      (norm_weightedFourierSum_le n x (α n) ω).trans hsum_1.le
    have hZ_int : Integrable Z P := Integrable.of_bound hZ_cont.aestronglyMeasurable 1
      (.of_forall hZ_bd)
    have hZ_mean : ∫ x : Fin n → ℝ, Z x ∂P = G ω := by
      rw [show ∫ x : Fin n → ℝ, Z x ∂P = (∑ j : Fin n, (α n j : ℂ)) * G ω from
        expectation_weightedFourierSum_eq_windowFourier hp n (α n) ω]
      have hsum_one : (∑ j : Fin n, (α n j : ℂ)) = 1 := by
        have hR : ∑ j : Fin n, α n j = 1 := by
          have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
          simp only [α, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hn0]
        exact_mod_cast hR
      rw [hsum_one, one_mul]
    have hZ_sq_int : Integrable (fun x : Fin n → ℝ ↦ ‖Z x‖ ^ 2) P :=
      Integrable.of_bound (hZ_cont.norm.pow 2).aestronglyMeasurable 1 (.of_forall fun x ↦ by
        rw [Real.norm_of_nonneg (sq_nonneg _)]; exact pow_le_one₀ (norm_nonneg _) (hZ_bd x))
    have hptC (x : Fin n → ℝ) : ((‖Z x - G ω‖ ^ 2 : ℝ) : ℂ) =
        ((‖Z x‖ ^ 2 : ℝ) : ℂ) - Z x * starRingEnd ℂ (G ω) -
          G ω * starRingEnd ℂ (Z x) + ((‖G ω‖ ^ 2 : ℝ) : ℂ) := by
      have hsq : ∀ w : ℂ, ((‖w‖ ^ 2 : ℝ) : ℂ) = w * starRingEnd ℂ w := fun w ↦ by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
      rw [hsq (Z x - G ω), hsq (Z x), hsq (G ω), map_sub]; ring
    have hC_eq : ((∫ x : Fin n → ℝ, ‖Z x - G ω‖ ^ 2 ∂P : ℝ) : ℂ) =
        ((∫ x : Fin n → ℝ, ‖Z x‖ ^ 2 ∂P - ‖G ω‖ ^ 2 : ℝ) : ℂ) := by
      have h1 : (∫ x : Fin n → ℝ, ((‖Z x - G ω‖ ^ 2 : ℝ) : ℂ) ∂P) =
          ((∫ x : Fin n → ℝ, ‖Z x - G ω‖ ^ 2 ∂P : ℝ) : ℂ) :=
        integral_ofReal (𝕜 := ℂ) (μ := P) (f := fun x ↦ ‖Z x - G ω‖ ^ 2)
      have h2 : (∫ x : Fin n → ℝ, ((‖Z x‖ ^ 2 : ℝ) : ℂ) ∂P) =
          ((∫ x : Fin n → ℝ, ‖Z x‖ ^ 2 ∂P : ℝ) : ℂ) :=
        integral_ofReal (𝕜 := ℂ) (μ := P) (f := fun x ↦ ‖Z x‖ ^ 2)
      have hconj_int : ∫ x : Fin n → ℝ, starRingEnd ℂ (Z x) ∂P = starRingEnd ℂ (G ω) := by
        rw [integral_conj, hZ_mean]
      have hZ_conj_int : Integrable (fun x : Fin n → ℝ ↦ starRingEnd ℂ (Z x)) P :=
        (Complex.conjCLE : ℂ →L[ℝ] ℂ).integrable_comp hZ_int
      have hZ_sqC_int : Integrable (fun x : Fin n → ℝ ↦ ((‖Z x‖ ^ 2 : ℝ) : ℂ)) P :=
        hZ_sq_int.ofReal
      have hZ1_int : Integrable (fun x : Fin n → ℝ ↦ Z x * starRingEnd ℂ (G ω)) P :=
        hZ_int.mul_const _
      have hZ2_int : Integrable (fun x : Fin n → ℝ ↦ G ω * starRingEnd ℂ (Z x)) P :=
        hZ_conj_int.const_mul _
      have hsub1_int : Integrable
          (fun x : Fin n → ℝ ↦ ((‖Z x‖ ^ 2 : ℝ) : ℂ) - Z x * starRingEnd ℂ (G ω)) P :=
        hZ_sqC_int.sub hZ1_int
      have hsub2_int : Integrable (fun x : Fin n → ℝ ↦
          ((‖Z x‖ ^ 2 : ℝ) : ℂ) - Z x * starRingEnd ℂ (G ω) - G ω * starRingEnd ℂ (Z x)) P :=
        hsub1_int.sub hZ2_int
      rw [← h1]
      simp_rw [hptC]
      rw [integral_add hsub2_int (integrable_const _), integral_sub hsub1_int hZ2_int,
        integral_sub hZ_sqC_int hZ1_int, h2, integral_mul_const, integral_const_mul,
        hZ_mean, hconj_int, integral_const, probReal_univ, Complex.real_smul,
        Complex.ofReal_one, one_mul]
      have hGsq : G ω * starRingEnd ℂ (G ω) = ((‖G ω‖ ^ 2 : ℝ) : ℂ) := by
        rw [← Complex.normSq_eq_norm_sq, Complex.normSq_eq_conj_mul_self, mul_comm]
      rw [hGsq, Complex.ofReal_sub]; ring
    exact Complex.ofReal_injective hC_eq
  have hpt_le (ω : ℝ) :
      ∫ x : Fin n → ℝ, ‖weightedFourierSum n x (α n) ω - G ω‖ ^ 2 ∂P ≤ 1 / (n : ℝ) := by
    rw [hpt_exp ω, expectation_weightedFourierSum_norm_sq hp n (α n) ω, hsum_2, hG_eq ω]
    have hsum_one : ∑ j : Fin n, α n j = 1 := by
      have hn0 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp only [α, Finset.sum_const, Finset.card_fin, nsmul_eq_mul]; field_simp [hn0]
    rw [hsum_one, one_pow, Complex.norm_real, Real.norm_eq_abs, sq_abs]
    nlinarith [sq_nonneg (samplingCharFun p ω), show (0 : ℝ) ≤ 1 / (n : ℝ) by positivity]
  have hl2_err : ∫ x : Fin n → ℝ, (∫ ω in Set.Icc (-(1 / 4 : ℝ)) (1 / 4),
      ‖weightedFourierSum n x (α n) ω - G ω‖ ^ 2) ∂P ≤ 1 / (2 * (n : ℝ)) := by
    let ν : Measure ℝ := volume.restrict (Set.Icc (-(1 / 4 : ℝ)) (1 / 4))
    have hν_fin : IsFiniteMeasure ν := isFiniteMeasure_restrict.mpr isCompact_Icc.measure_lt_top.ne
    have hcont_prod : Continuous (fun q : (Fin n → ℝ) × ℝ ↦
        ‖weightedFourierSum n q.1 (α n) q.2 - G q.2‖ ^ 2) := by
      have hH : Continuous (fun q : (Fin n → ℝ) × ℝ ↦ weightedFourierSum n q.1 (α n) q.2) := by
        simp_rw [weightedFourierSum_apply]; fun_prop
      exact ((hH.sub (hG_cont.comp continuous_snd)).norm).pow 2
    have hint_prod : Integrable (Function.uncurry fun (x : Fin n → ℝ) (ω : ℝ) ↦
        ‖weightedFourierSum n x (α n) ω - G ω‖ ^ 2) (P.prod ν) :=
      Integrable.of_bound hcont_prod.aestronglyMeasurable 4 (.of_forall fun q ↦ by
        rw [Function.uncurry_apply_pair, Real.norm_of_nonneg (sq_nonneg _)]
        have h1 := (norm_weightedFourierSum_le n q.1 (α n) q.2).trans hsum_1.le
        have h2 : ‖G q.2‖ ≤ 1 := by
          rw [hG_eq, Complex.norm_real, Real.norm_eq_abs]; exact abs_samplingCharFun_le_one hp q.2
        have htri : ‖weightedFourierSum n q.1 (α n) q.2 - G q.2‖ ≤ 2 :=
          (norm_sub_le _ _).trans (by linarith)
        nlinarith [norm_nonneg (weightedFourierSum n q.1 (α n) q.2 - G q.2)])
    rw [MeasureTheory.integral_integral_swap hint_prod]
    have hinner_int : IntegrableOn (fun ω : ℝ ↦
        ∫ x : Fin n → ℝ, ‖weightedFourierSum n x (α n) ω - G ω‖ ^ 2 ∂P)
        (Set.Icc (-(1 / 4 : ℝ)) (1 / 4)) := hint_prod.integral_prod_right
    calc ∫ ω in Set.Icc (-(1 / 4 : ℝ)) (1 / 4),
          (∫ x : Fin n → ℝ, ‖weightedFourierSum n x (α n) ω - G ω‖ ^ 2 ∂P)
        ≤ ∫ _ in Set.Icc (-(1 / 4 : ℝ)) (1 / 4), (1 / (n : ℝ)) :=
          setIntegral_mono_on hinner_int continuousOn_const.integrableOn_Icc measurableSet_Icc
            fun ω _ ↦ hpt_le ω
      _ = 1 / (2 * (n : ℝ)) := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]; ring
  have hRHS_lt : 2 * Real.exp (-(64 * S 0) / (2 * (∑ j : Fin n, α n j ^ 2) *
      ∫ ω in uncontrolledBand (1 / 4) 0, S ω)) < 1 := by
    rw [hRHS_eq n hn1, Real.exp_neg]
    have hn4 : (32 / 25 : ℝ) ≤ 8 * (n : ℝ) / 25 := by
      have : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
      linarith
    have hexp_ge : (57 / 25 : ℝ) ≤ Real.exp (8 * (n : ℝ) / 25) :=
      (by linarith [Real.add_one_le_exp (32 / 25 : ℝ)] : (57 / 25 : ℝ) ≤ Real.exp (32 / 25)).trans
        (Real.exp_le_exp.mpr hn4)
    have hinv : (Real.exp (8 * (n : ℝ) / 25))⁻¹ ≤ (25 / 57 : ℝ) := by
      rw [inv_eq_one_div, div_le_iff₀ (Real.exp_pos _)]; nlinarith
    linarith
  dsimp only [P, μ, G] at hl2_err
  exact ⟨hsum_1, hsum_2, hl2_err, twoBox_aliasing_prob_one hn1, hRHS_lt⟩

/-! ### Counterexample for Negative Frequencies and Repaired Convergence Rate -/

/-- When $\Omega + \xi \le 0$ (in particular when $\xi = -\Omega$ with $0 \le \Omega$), the
uncontrolled band $E_{\Omega,\xi}$ contains $(0, \infty)$, preventing decay as
$\Omega \to \infty$. -/
theorem uncontrolledBand_tail_integral_lower_bound {S : ℝ → ℝ} (hS : IsSpectralDensity S)
    {Ω ξ : ℝ} (hsum : Ω + ξ ≤ 0) :
    ∫ ω in Set.Ioi 0, S ω ≤ ∫ ω in uncontrolledBand Ω ξ, S ω := by
  obtain ⟨hS_int, hS_nn, _⟩ := (isSpectralDensity_iff S).mp hS
  exact MeasureTheory.setIntegral_mono_set hS_int.integrableOn (.of_forall hS_nn)
    (Filter.Eventually.of_forall fun ω hω ↦ by
      rw [mem_uncontrolledBand_iff]
      exact Or.inr (lt_of_le_of_lt hsum hω))

/-- Counterexample showing that allowing negative frequencies $\xi_n < 0$ (e.g. $\xi_n = -\Omega_n$)
refutes the asymptotic decay bound $C (\Omega_n - \xi_n)^{-2\nu} / \nu$ even for a valid
algebraic-tail spectral density and uniform symmetric sampling density satisfying the
characteristic-root condition $\varphi(\Omega_n) = 0$. -/
theorem cor_rate_literal_false_neg_xi :
    ∃ (p S : ℝ → ℝ) (a ν Ω₀ C₀ : ℝ) (k : ℕ → ℕ) (α : ∀ n, Fin (k n) → ℝ)
      (Ω ξ : ℕ → ℝ),
      IsSymmetricSamplingPDF p a ∧ IsSpectralDensity S ∧ 0 < ν ∧ 0 ≤ Ω₀ ∧ 0 < C₀ ∧
      (∀ ω : ℝ, Ω₀ < |ω| → S ω = C₀ * |ω| ^ (-2 * ν - 1)) ∧
      (∀ n : ℕ, 0 < k n ∧ ∑ j : Fin (k n), |α n j| = 1) ∧
      (∀ n : ℕ, 0 < Ω n ∧ ξ n < Ω n ∧ samplingCharFun p (Ω n) = 0) ∧
      Tendsto (fun n : ℕ ↦ Ω n - ξ n) atTop atTop ∧
      ∀ C : ℝ, ∀ N : ℕ, ∃ n ≥ N,
        C * (Ω n - ξ n) ^ (-2 * ν) / ν <
          ∫ x : Fin (k n) → ℝ, aliasingBias (k n) x (α n) S (Ω n) (ξ n)
            ∂(Measure.pi fun _ : Fin (k n) ↦
              volume.withDensity fun t ↦ ENNReal.ofReal (p t)) := by
  let p : ℝ → ℝ := Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2)) (fun _ ↦ 1)
  let S : ℝ → ℝ := fun ω ↦ if |ω| ≤ 1 then 1 else |ω| ^ (-3 : ℝ)
  let k : ℕ → ℕ := fun _ ↦ 1; let α : ∀ n, Fin (k n) → ℝ := fun _ _ ↦ 1
  let Ω : ℕ → ℝ := fun n ↦ (n : ℝ) + 1; let ξ : ℕ → ℝ := fun n ↦ -((n : ℝ) + 1)
  have hp : IsSymmetricSamplingPDF p (1 / 2) := by
    refine (isSymmetricSamplingPDF_iff p (1 / 2)).mpr ⟨by norm_num,
      integrable_indicator_Icc_const (-1 / 2) (1 / 2) 1,
      fun x ↦ Set.indicator_nonneg (fun _ _ ↦ zero_le_one) x, ?_, fun x ↦ ?_,
      fun x hx ↦ Set.indicator_of_notMem (fun h ↦ hx ⟨by linarith [h.1], by linarith [h.2]⟩) _⟩
    · rw [integral_indicator measurableSet_Icc, setIntegral_const]
      simp [Measure.real, Real.volume_Icc]; norm_num
    · have heq : (-x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) ↔ (x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)) :=
        ⟨fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ ↦ ⟨by linarith, by linarith⟩⟩
      dsimp [p]; simp_rw [Set.indicator_apply, heq]
  have hS_int : Integrable S := by
    have h2 : IntegrableOn (fun t : ℝ ↦ t ^ (-3 : ℝ)) (Set.Ioi 1) :=
      integrableOn_Ioi_rpow_of_lt (a := -3) (c := 1) (by norm_num) (by norm_num)
    have h3 : IntegrableOn (fun t : ℝ ↦ (-t) ^ (-3 : ℝ)) (Set.Iio (-1)) := by
      have hmp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
        (f := fun t : ℝ ↦ t ^ (-3 : ℝ)) (s := Set.Ioi 1) (Homeomorph.neg ℝ).measurableEmbedding
      rw [show (fun t : ℝ ↦ -t) ⁻¹' Set.Ioi (1 : ℝ) = Set.Iio (-1) from
        Set.ext fun _ ↦ by simp] at hmp
      exact hmp.mpr h2
    have hsum_int : Integrable (fun ω : ℝ ↦
        Set.indicator (Set.Icc (-1) 1) (fun _ ↦ (1 : ℝ)) ω +
        Set.indicator (Set.Ioi 1) (fun t ↦ t ^ (-3 : ℝ)) ω +
        Set.indicator (Set.Iio (-1)) (fun t ↦ (-t) ^ (-3 : ℝ)) ω) :=
      ((integrable_indicator_Icc_const (-1) 1 1).add
        (h2.integrable_indicator measurableSet_Ioi)).add
        (h3.integrable_indicator measurableSet_Iio)
    refine hsum_int.congr (.of_forall fun ω ↦ ?_)
    dsimp [S]
    by_cases h1 : ω < -1
    · rw [ite_eq_right (by rw [abs_of_neg (by linarith)]; linarith), abs_of_neg (by linarith),
        Set.indicator_of_notMem (by rintro ⟨hl, _⟩; linarith),
        Set.indicator_of_notMem (by intro hg; change 1 < ω at hg; linarith),
        Set.indicator_of_mem h1]; ring
    · by_cases h2' : ω ≤ 1
      · have habs : |ω| ≤ 1 := abs_le.mpr ⟨by linarith, h2'⟩
        rw [ite_eq_left habs,
          Set.indicator_of_mem (show ω ∈ Set.Icc (-1 : ℝ) 1 from ⟨by linarith, h2'⟩),
          Set.indicator_of_notMem (by intro hg; change 1 < ω at hg; linarith),
          Set.indicator_of_notMem h1]; ring
      · have hgt : 1 < ω := lt_of_not_ge h2'
        rw [ite_eq_right (by rw [abs_of_pos (by linarith)]; linarith), abs_of_pos (by linarith),
          Set.indicator_of_notMem (by rintro ⟨_, hr⟩; linarith),
          Set.indicator_of_mem hgt, Set.indicator_of_notMem h1]; ring
  have hS : IsSpectralDensity S := (isSpectralDensity_iff S).mpr
    ⟨hS_int, fun ω ↦ by dsimp [S]; split_ifs <;> positivity, fun ω ↦ by simp [S, abs_neg]⟩
  have hμ : IsProbabilityMeasure (volume.withDensity fun t ↦ ENNReal.ofReal (p t)) :=
    isProbabilityMeasure_samplingMeasure hp
  refine ⟨p, S, 1 / 2, 1, 1, 1, k, α, Ω, ξ, hp, hS, by norm_num, by norm_num, by norm_num,
    fun ω hω ↦ ?_, fun n ↦ ⟨by norm_num, by simp [α, k]⟩,
    fun n ↦ ⟨by positivity, by dsimp [ξ, Ω]; linarith, ?_⟩, ?_, fun C N ↦ ?_⟩
  · dsimp [S]; rw [ite_eq_right (not_le.mpr hω), one_mul, show (-2 * (1 : ℝ) - 1) = -3 by norm_num]
  · rw [samplingCharFun_def]
    have heq : (fun x : ℝ ↦ Real.cos (2 * Real.pi * Ω n * x) * p x) =
        Set.indicator (Set.Icc (-1 / 2 : ℝ) (1 / 2))
          (fun x : ℝ ↦ Real.cos (2 * Real.pi * ((n : ℝ) + 1) * x)) := funext fun x ↦ by
      dsimp [p, Ω]
      by_cases hx : x ∈ Set.Icc (-1 / 2 : ℝ) (1 / 2)
      · rw [Set.indicator_of_mem hx, Set.indicator_of_mem hx, mul_one]
      · rw [Set.indicator_of_notMem hx, Set.indicator_of_notMem hx, mul_zero]
    rw [heq, integral_indicator measurableSet_Icc, MeasureTheory.integral_Icc_eq_integral_Ioc,
      ← intervalIntegral.integral_of_le (by norm_num)]
    have hc0 : 2 * Real.pi * ((n : ℝ) + 1) ≠ 0 := by positivity
    have hderiv : ∀ x ∈ Set.uIcc (-1 / 2 : ℝ) (1 / 2), HasDerivAt (fun t : ℝ ↦
        Real.sin (2 * Real.pi * ((n : ℝ) + 1) * t) / (2 * Real.pi * ((n : ℝ) + 1)))
        (Real.cos (2 * Real.pi * ((n : ℝ) + 1) * x)) x := fun x _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ 2 * Real.pi * ((n : ℝ) + 1) * t)
          (2 * Real.pi * ((n : ℝ) + 1)) x := by
        simpa using (hasDerivAt_id x).const_mul (2 * Real.pi * ((n : ℝ) + 1))
      simpa [mul_div_cancel_right₀ _ hc0] using
        ((Real.hasDerivAt_sin _).comp x hlin).div_const (2 * Real.pi * ((n : ℝ) + 1))
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _),
      show 2 * Real.pi * ((n : ℝ) + 1) * (1 / 2 : ℝ) = ((n + 1 : ℕ) : ℝ) * Real.pi by
        push_cast; ring,
      show 2 * Real.pi * ((n : ℝ) + 1) * (-1 / 2 : ℝ) = -(((n + 1 : ℕ) : ℝ) * Real.pi) by
        push_cast; ring,
      Real.sin_neg, Real.sin_nat_mul_pi]
    ring
  · rw [show (fun n : ℕ ↦ Ω n - ξ n) = fun n : ℕ ↦ 2 * ((n : ℝ) + 1) from
      funext fun n ↦ by dsimp [Ω, ξ]; ring]
    exact (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
      (by norm_num : (0 : ℝ) < 2)
  · have hlim : Tendsto (fun n : ℕ ↦ C * (Ω n - ξ n) ^ (-2 * (1 : ℝ)) / 1) atTop (𝓝 0) := by
      have heq : (fun n : ℕ ↦ C * (Ω n - ξ n) ^ (-2 * (1 : ℝ)) / 1) =
          fun n : ℕ ↦ C * ((2 * ((n : ℝ) + 1)) ^ (2 : ℕ))⁻¹ := funext fun n ↦ by
        dsimp [Ω, ξ]
        have hpos : (0 : ℝ) < 2 * ((n : ℝ) + 1) := by positivity
        rw [show (n : ℝ) + 1 - -((n : ℝ) + 1) = 2 * ((n : ℝ) + 1) by ring,
          show -2 * (1 : ℝ) = -((2 : ℕ) : ℝ) by norm_num, Real.rpow_neg hpos.le,
          Real.rpow_natCast, div_one]
      rw [heq]
      have hpow : Tendsto (fun n : ℕ ↦ (2 * ((n : ℝ) + 1)) ^ (2 : ℕ)) atTop atTop :=
        (tendsto_pow_atTop (by norm_num : 2 ≠ 0)).comp
          ((tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds).const_mul_atTop
            (by norm_num : (0 : ℝ) < 2))
      simpa using (tendsto_inv_atTop_zero.comp hpow).const_mul C
    obtain ⟨M, hM⟩ := Metric.tendsto_atTop.mp hlim (1 / 2 : ℝ) (by norm_num)
    let n : ℕ := max N M
    refine ⟨n, le_max_left _ _, ?_⟩
    have hlt : C * (Ω n - ξ n) ^ (-2 * (1 : ℝ)) / 1 < 1 / 2 := by
      have hd := hM n (le_max_right _ _); rw [Real.dist_eq, sub_zero] at hd; exact (abs_lt.mp hd).2
    have hlow_bias : (1 : ℝ) ≤
        ∫ x : Fin (k n) → ℝ, aliasingBias (k n) x (α n) S (Ω n) (ξ n)
          ∂(Measure.pi fun _ : Fin (k n) ↦
            volume.withDensity fun t ↦ ENNReal.ofReal (p t)) := by
      have h1 : ∀ x : Fin (k n) → ℝ, 1 ≤ aliasingBias (k n) x (α n) S (Ω n) (ξ n) := fun x ↦ by
        rw [aliasingBias_def]
        have hnorm : ∀ η : ℝ, ‖weightedFourierSum (k n) x (α n) η‖ ^ 2 = 1 := fun η ↦ by
          dsimp [k, α]; rw [weightedFourierSum_apply, Finset.univ_unique]
          simp only [Fin.default_eq_zero, Finset.sum_singleton, Complex.ofReal_one, one_mul,
            show -2 * (Real.pi : ℂ) * Complex.I * (η : ℂ) * (x 0 : ℂ) =
              ((-2 * Real.pi * η * x 0 : ℝ) : ℂ) * Complex.I by push_cast; ring,
            Complex.norm_exp_ofReal_mul_I, one_pow]
        simp_rw [hnorm, one_mul]
        have hIoc_eq : ∫ ω in Set.Ioc (0 : ℝ) 1, S ω = 1 := by
          have heq : Set.EqOn S (fun _ ↦ 1) (Set.Ioc (0 : ℝ) 1) := fun ω hω ↦ by
            dsimp [S]; rw [ite_eq_left (abs_le.mpr ⟨by linarith [hω.1], hω.2⟩)]
          rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioc heq, setIntegral_const]
          simp [Measure.real, Real.volume_Ioc]
        have hIoi : (1 : ℝ) ≤ ∫ ω in Set.Ioi 0, S ω := by
          rw [← hIoc_eq]
          exact MeasureTheory.setIntegral_mono_set hS_int.integrableOn
            (.of_forall ((isSpectralDensity_iff S).mp hS).2.1)
            (Filter.Eventually.of_forall fun _ hω ↦ hω.1)
        exact hIoi.trans (uncontrolledBand_tail_integral_lower_bound hS (by dsimp [Ω, ξ]; linarith))
      let Pn := Measure.pi fun _ : Fin (k n) ↦ volume.withDensity fun t ↦ ENNReal.ofReal (p t)
      have hint_b : Integrable (fun x : Fin (k n) → ℝ ↦
          aliasingBias (k n) x (α n) S (Ω n) (ξ n)) Pn := by
        simp_rw [aliasingBias_def]
        exact (integrable_aliasing_prod hS (fun j ↦ (measurable_pi_apply j).aemeasurable)
          (α n) (Ω n) (ξ n)).integral_prod_left
      calc (1 : ℝ) = ∫ _x : Fin (k n) → ℝ, (1 : ℝ) ∂Pn := by
            rw [integral_const, smul_eq_mul, probReal_univ, mul_one]
        _ ≤ ∫ x : Fin (k n) → ℝ, aliasingBias (k n) x (α n) S (Ω n) (ξ n) ∂Pn :=
            MeasureTheory.integral_mono (integrable_const _) hint_b h1
    linarith

private lemma tail_integral_abs_rpow_le {S : ℝ → ℝ} (hS : IsSpectralDensity S)
    {ν Ω₀ C₀ R : ℝ} (hν : 0 < ν) (hC₀ : 0 < C₀) (hR : Ω₀ < R) (hR_pos : 0 < R)
    (htail : ∀ ω : ℝ, Ω₀ < |ω| → S ω ≤ C₀ * |ω| ^ (-2 * ν - 1))
    {Ω ξ : ℝ} (hgap : R ≤ Ω - |ξ|) :
    ∫ ω in uncontrolledBand Ω ξ, S ω ≤ C₀ * R ^ (-2 * ν) / ν := by
  obtain ⟨hS_int, hS_nn, _⟩ := (isSpectralDensity_iff S).mp hS
  let T : Set ℝ := Set.Iio (-R) ∪ Set.Ioi R
  have hsub : uncontrolledBand Ω ξ ⊆ T := fun ω hω ↦ by
    rw [mem_uncontrolledBand_iff] at hω
    rcases hω with h | h
    · left; change ω < -R; linarith [le_abs_self ξ, hgap]
    · right; change R < ω; linarith [neg_abs_le ξ, hgap]
  have hint_pos : IntegrableOn (fun ω : ℝ ↦ ω ^ (-2 * ν - 1)) (Set.Ioi R) :=
    integrableOn_Ioi_rpow_of_lt (by linarith) hR_pos
  have hint_abs_pos : IntegrableOn (fun ω : ℝ ↦ C₀ * |ω| ^ (-2 * ν - 1)) (Set.Ioi R) :=
    IntegrableOn.congr_fun (hint_pos.const_mul C₀)
      (fun ω hω ↦ by rw [abs_of_pos (lt_trans hR_pos (Set.mem_Ioi.mp hω))]) measurableSet_Ioi
  have hint_abs_neg : IntegrableOn (fun ω : ℝ ↦ C₀ * |ω| ^ (-2 * ν - 1)) (Set.Iio (-R)) := by
    have hcomp := (Measure.measurePreserving_neg (volume : Measure ℝ)).integrableOn_comp_preimage
      (f := fun ω : ℝ ↦ C₀ * |ω| ^ (-2 * ν - 1)) (s := Set.Ioi R)
      (Homeomorph.neg ℝ).measurableEmbedding
    rw [show (fun ω : ℝ ↦ -ω) ⁻¹' Set.Ioi R = Set.Iio (-R) from Set.ext fun _ ↦ by simp] at hcomp
    exact (hcomp.mpr hint_abs_pos).congr_fun (fun ω _ ↦ by simp [abs_neg]) measurableSet_Iio
  have hval_pos : ∫ ω in Set.Ioi R, C₀ * |ω| ^ (-2 * ν - 1) = C₀ * R ^ (-2 * ν) / (2 * ν) := by
    have heq : Set.EqOn (fun ω : ℝ ↦ C₀ * |ω| ^ (-2 * ν - 1))
        (fun ω : ℝ ↦ C₀ * ω ^ (-2 * ν - 1)) (Set.Ioi R) := fun ω hω ↦ by
      dsimp; rw [abs_of_pos (lt_trans hR_pos hω)]
    rw [MeasureTheory.setIntegral_congr_fun measurableSet_Ioi heq, MeasureTheory.integral_const_mul,
      integral_Ioi_rpow_of_lt (a := -2 * ν - 1) (by linarith) hR_pos,
      show -2 * ν - 1 + 1 = -(2 * ν) by ring]
    have hν0 : ν ≠ 0 := hν.ne'; field_simp
  have hval_neg : ∫ ω in Set.Iio (-R), C₀ * |ω| ^ (-2 * ν - 1) = C₀ * R ^ (-2 * ν) / (2 * ν) := by
    rw [← MeasureTheory.integral_Iic_eq_integral_Iio,
      ← integral_comp_neg_Ioi R (fun ω : ℝ ↦ C₀ * |ω| ^ (-2 * ν - 1))]
    simp only [abs_neg]; exact hval_pos
  have hdisj : Disjoint (Set.Iio (-R)) (Set.Ioi R) := Set.disjoint_left.mpr fun ω h1 h2 ↦ by
    simp only [Set.mem_Iio, Set.mem_Ioi] at h1 h2; linarith
  calc ∫ ω in uncontrolledBand Ω ξ, S ω
      ≤ ∫ ω in T, S ω :=
        MeasureTheory.setIntegral_mono_set hS_int.integrableOn (.of_forall hS_nn)
          (Filter.Eventually.of_forall hsub)
    _ ≤ ∫ ω in T, C₀ * |ω| ^ (-2 * ν - 1) :=
        MeasureTheory.setIntegral_mono_on hS_int.integrableOn (hint_abs_neg.union hint_abs_pos)
          (measurableSet_Iio.union measurableSet_Ioi) fun ω hω ↦ htail ω (by
            rcases hω with h | h
            · have hlt : ω < -R := h; rw [abs_of_neg (by linarith)]; linarith
            · have hgt : R < ω := h; rw [abs_of_pos (lt_trans hR_pos hgt)]; exact hR.trans hgt)
    _ = C₀ * R ^ (-2 * ν) / ν := by
        dsimp [T]
        rw [MeasureTheory.setIntegral_union hdisj measurableSet_Ioi hint_abs_neg hint_abs_pos,
          hval_neg, hval_pos]; ring

/-- Repaired algebraic-tail rate for the expected aliasing bias under symmetric frequency
margin $|\xi_n| < \Omega_n$ with $\Omega_0 < \Omega_n - |\xi_n|$, proved directly from the
$\ell^1$ expectation bound without invoking the refuted concentration inequality. -/
theorem cor_rate_repaired {p S : ℝ → ℝ} {a ν Ω₀ C₀ K : ℝ}
    (hp : IsSymmetricSamplingPDF p a) (hS : IsSpectralDensity S)
    (hν : 0 < ν) (hC₀ : 0 < C₀)
    (htail : ∀ ω : ℝ, Ω₀ < |ω| → S ω ≤ C₀ * |ω| ^ (-2 * ν - 1))
    {k : ℕ → ℕ} {α : ∀ n, Fin (k n) → ℝ} (hα : ∀ n, ∑ j : Fin (k n), |α n j| ≤ K)
    {Ω ξ : ℕ → ℝ} (n : ℕ) (hξ : |ξ n| < Ω n) (hΩ_gap : Ω₀ < Ω n - |ξ n|) :
    ∫ x : Fin (k n) → ℝ, aliasingBias (k n) x (α n) S (Ω n) (ξ n)
        ∂(Measure.pi fun _ : Fin (k n) ↦ volume.withDensity fun t ↦ ENNReal.ofReal (p t)) ≤
      K ^ 2 * C₀ * (Ω n - |ξ n|) ^ (-2 * ν) / ν := by
  have h1 := expectation_aliasingBias_le_norm_one_sq hp hS (k n) (α n) (Ω n) (ξ n)
  have h2 := tail_integral_abs_rpow_le hS hν hC₀ hΩ_gap (sub_pos.mpr hξ) htail (le_refl _)
  have hα_sq : (∑ j : Fin (k n), |α n j|) ^ 2 ≤ K ^ 2 :=
    pow_le_pow_left₀ (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _) (hα n) 2
  have hI_nn : 0 ≤ ∫ ω in uncontrolledBand (Ω n) (ξ n), S ω :=
    MeasureTheory.setIntegral_nonneg (measurableSet_uncontrolledBand _ _) fun ω _ ↦
      ((isSpectralDensity_iff S).mp hS).2.1 ω
  calc ∫ x : Fin (k n) → ℝ, aliasingBias (k n) x (α n) S (Ω n) (ξ n)
        ∂(Measure.pi fun _ : Fin (k n) ↦ volume.withDensity fun t ↦ ENNReal.ofReal (p t))
      ≤ (∑ j : Fin (k n), |α n j|) ^ 2 * ∫ ω in uncontrolledBand (Ω n) (ξ n), S ω := h1
    _ ≤ K ^ 2 * (C₀ * (Ω n - |ξ n|) ^ (-2 * ν) / ν) :=
        mul_le_mul hα_sq h2 hI_nn (sq_nonneg K)
    _ = K ^ 2 * C₀ * (Ω n - |ξ n|) ^ (-2 * ν) / ν := by ring

/-- Nonnegative-frequency specialization $0 \le \xi_n < \Omega_n$ of the repaired aliasing
convergence rate. -/
theorem cor_rate_repaired_nonneg {p S : ℝ → ℝ} {a ν Ω₀ C₀ K : ℝ}
    (hp : IsSymmetricSamplingPDF p a) (hS : IsSpectralDensity S)
    (hν : 0 < ν) (hC₀ : 0 < C₀)
    (htail : ∀ ω : ℝ, Ω₀ < |ω| → S ω ≤ C₀ * |ω| ^ (-2 * ν - 1))
    {k : ℕ → ℕ} {α : ∀ n, Fin (k n) → ℝ} (hα : ∀ n, ∑ j : Fin (k n), |α n j| ≤ K)
    {Ω ξ : ℕ → ℝ} (n : ℕ) (hξ_nn : 0 ≤ ξ n) (hξ_lt : ξ n < Ω n)
    (hΩ_gap : Ω₀ < Ω n - ξ n) :
    ∫ x : Fin (k n) → ℝ, aliasingBias (k n) x (α n) S (Ω n) (ξ n)
        ∂(Measure.pi fun _ : Fin (k n) ↦ volume.withDensity fun t ↦ ENNReal.ofReal (p t)) ≤
      K ^ 2 * C₀ * (Ω n - ξ n) ^ (-2 * ν) / ν := by
  have habs : |ξ n| = ξ n := abs_of_nonneg hξ_nn
  have h := cor_rate_repaired hp hS hν hC₀ htail hα n (by rwa [habs]) (by rwa [habs])
  rwa [habs] at h

end Papers.arxiv_2503_00492
