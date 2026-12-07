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
public import PaperLib.NumericalAnalysis.Approximation.VectorBernsteinEllipse
public import PaperLib.NumericalAnalysis.Approximation.BernsteinEllipse
public import PaperLib.NumericalAnalysis.Approximation.Joukowsky
public import Mathlib.LinearAlgebra.Matrix.Rank

import TauCeti.Analysis.Fourier.LpSpace
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Chebyshev.RootsExtrema
import Mathlib.LinearAlgebra.Vandermonde
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Topology.MetricSpace.Sequences

/-!
# Window Recovery, Spectral Concentration, and NUFT Conditioning

This module proves the window recovery results, spectral concentration bound, and sine kernel
rank bound of Christopher J. Geoga and Paul G. Beckman, *Fast nonparametric spectral density
estimation from irregularly sampled data* (`arXiv:2503.00492v3`):

- Exact unit-box window Fourier formula (`eq:Gn_int`) and discrete DFT coincidence at integers
  $|k| < n$.
- Spectral concentration strictly less than $1$ (`eq:conc`) via Plancherel's identity and analytic
  continuation.
- Rank-at-most-two bound for the oscillatory sine factor matrix $\sin(c (x_j - x_k))$.
- Complex Bernstein-ellipse interpolation bound at first-kind Chebyshev zero nodes.
- Counterexamples to the literal claims in Theorem 1 and its proof:
  singularity of the NUFT matrix on Chebyshev frequencies, failure of the $\rho^{-n}$ rate at
  $n = 1$, and failure for complex windows with real weights.
- Repaired window recovery theorems (both the sharp $\rho - \rho^{-1}$ invertible version and the
  unconditional $\rho + \rho^{-1}$ version via analytic perturbation, compactness, and rescaling)
  together with Corollary 1 via $\rho = 4$.

## Source correspondence

- `main.tex` (`arXiv:2503.00492v3`):
  - Section 2.1: `windowFourier_unit_eq_sinc`, `windowFourier_unit_int`,
    `discreteWindowSum_eq_windowFourier_unit`.
  - Section 2.2 (`\label{thm:recovery}`, Appendix A):
    `nuftMatrix_singular_example`, `thm_recovery_literal_false_n_one`,
    `thm_recovery_literal_false_complex_g`, `thm_recovery_of_invertible_complex`,
    `thm_recovery_of_invertible_real`, `thm_recovery_repaired`,
    `thm_recovery_repaired_complex`, `cor_recovery_real`, `cor_recovery_complex`.
  - Section 2.3: `spectralConcentration`, `spectralConcentration_lt_one`.
  - Section 2.4 (`main.tex:1317`): `rank_sin_sub_matrix_le_two`.

## Formalization Notes

See `README.md#formalization-notes` for discrepancies in `\label{thm:recovery}`
(`main.tex:837-844`, `main.tex:2562`) and `\label{cor:recovery}` (`main.tex:858-878`).
-/

public section

namespace Papers.arxiv_2503_00492

open scoped Topology FourierTransform BigOperators
open MeasureTheory Complex Filter

/-! ### Unit-Box Window Fourier Transform (`eq:Gn_int`) -/

/-- Exact Fourier transform of the unit box window $\mathbf{1}_{[0, 1]}$:
$G(\omega) = e^{-i\pi\omega} \mathrm{sinc}(\pi\omega)$. -/
theorem windowFourier_unit_eq_sinc (ω : ℝ) :
    windowFourier (fun _ ↦ (1 : ℂ)) 0 1 ω =
      Complex.exp (-Real.pi * Complex.I * (ω : ℂ)) * (Real.sinc (Real.pi * ω) : ℂ) := by
  rw [windowFourier_eq_intervalIntegral (zero_le_one : (0 : ℝ) ≤ 1)]
  by_cases hω : ω = 0
  · subst hω; simp
  · let c : ℂ := -2 * Real.pi * Complex.I * (ω : ℂ)
    have hc : c ≠ 0 := by simp [c, Real.pi_ne_zero, Complex.I_ne_zero, hω]
    let F : ℝ → ℂ := fun x ↦ Complex.exp (c * (x : ℂ)) / c
    have hderiv : ∀ x ∈ Set.uIcc (0 : ℝ) 1, HasDerivAt F (Complex.exp (c * (x : ℂ))) x :=
        fun x _ ↦ by
      have hlin : HasDerivAt (fun t : ℝ ↦ c * (t : ℂ)) c x := by
        simpa using (Complex.ofRealCLM.hasDerivAt).const_mul c
      simpa [F, mul_div_cancel_right₀ _ hc] using
        ((Complex.hasDerivAt_exp (c * (x : ℂ))).comp x hlin).div_const c
    have heq : (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ)) * 1) =
        fun x : ℝ ↦ Complex.exp (c * (x : ℂ)) := by ext x; simp [c]
    rw [heq, intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
      (Continuous.intervalIntegrable (by fun_prop) _ _)]
    dsimp [F, c]
    rw [Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero hω)]
    have hsin : (Real.sin (Real.pi * ω) : ℂ) =
        (Complex.exp (-(Real.pi * ω : ℝ) * Complex.I) -
          Complex.exp ((Real.pi * ω : ℝ) * Complex.I)) * Complex.I / 2 := by
      rw [Complex.ofReal_sin, Complex.sin]
    simp only [Complex.ofReal_div, Complex.ofReal_mul, hsin, mul_zero, Complex.exp_zero, mul_one,
      ← sub_div]
    have hpi : (Real.pi : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr Real.pi_ne_zero
    have hωc : (ω : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hω
    have hexp_mul : Complex.exp (-Real.pi * Complex.I * (ω : ℂ)) *
        (Complex.exp (-(Real.pi * (ω : ℂ)) * Complex.I) -
          Complex.exp ((Real.pi * (ω : ℂ)) * Complex.I)) =
        Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ)) - 1 := by
      rw [mul_sub, ← Complex.exp_add, ← Complex.exp_add]
      have h1 : -Real.pi * Complex.I * (ω : ℂ) + -(Real.pi * (ω : ℂ)) * Complex.I =
          -2 * Real.pi * Complex.I * (ω : ℂ) := by ring
      have h2 : -Real.pi * Complex.I * (ω : ℂ) + Real.pi * (ω : ℂ) * Complex.I = 0 := by ring
      rw [h1, h2, Complex.exp_zero]
    rw [← hexp_mul]
    field_simp [hpi, hωc, Complex.I_ne_zero]
    simp only [Complex.I_sq]
    ring

/-- Evaluation of the unit-box window Fourier transform at integers: $G(k) = \delta_{k, 0}$. -/
theorem windowFourier_unit_int (k : ℤ) :
    windowFourier (fun _ ↦ (1 : ℂ)) 0 1 (k : ℝ) = if k = 0 then 1 else 0 := by
  rw [windowFourier_unit_eq_sinc]
  by_cases hk : k = 0
  · subst hk; simp
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk),
      Real.sinc_of_ne_zero (mul_ne_zero Real.pi_ne_zero (Int.cast_ne_zero.mpr hk)),
      show Real.pi * (k : ℝ) = (k : ℝ) * Real.pi by ring, Real.sin_int_mul_pi, zero_div,
      Complex.ofReal_zero, mul_zero]

/-- Exact coincidence of the unit-weight DFT sum and $G(k)$ for $|k| < n$. -/
theorem discreteWindowSum_eq_windowFourier_unit {n : ℕ} (hn : 0 < n) {k : ℤ} (hk : |k| < n) :
    ((n : ℂ)⁻¹ * ∑ j : Fin n,
        Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) / (n : ℂ)) * (j : ℂ))) =
      windowFourier (fun _ ↦ (1 : ℂ)) 0 1 (k : ℝ) := by
  rw [windowFourier_unit_int]
  by_cases hk0 : k = 0
  · subst hk0; simp [Nat.cast_ne_zero.mpr hn.ne']
  · rw [ite_eq_right_iff.mpr (fun h ↦ absurd h hk0)]
    let ζ : ℂ := Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) / (n : ℂ)))
    have hpow : ∀ j : Fin n,
        Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) / (n : ℂ)) * (j : ℂ)) =
          ζ ^ (j : ℕ) := fun j ↦ by dsimp only [ζ]; rw [← Complex.exp_nat_mul]; congr 1; ring
    simp_rw [hpow]
    have hζ : ζ ≠ 1 := by
      intro h1
      rw [show ζ = Complex.exp (-2 * Real.pi * Complex.I * ((k : ℂ) / (n : ℂ))) from rfl,
        Complex.exp_eq_one_iff] at h1
      obtain ⟨m, hm⟩ := h1
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      have hratio : -((k : ℂ) / (n : ℂ)) = (m : ℂ) :=
        mul_left_cancel₀ h2piI (by linear_combination hm)
      have hZ : ((-k : ℤ) : ℂ) = ((m * (n : ℤ) : ℤ) : ℂ) := by
        push_cast
        calc -((k : ℂ)) = (n : ℂ) * -((k : ℂ) / (n : ℂ)) := by field_simp [hn0]
          _ = (n : ℂ) * (m : ℂ) := by rw [hratio]
          _ = (m : ℂ) * (n : ℂ) := mul_comm _ _
      have hdvd : (n : ℤ) ∣ k := ⟨-m, by linarith [Int.cast_injective hZ]⟩
      have hdiv_abs : (n : ℤ) ∣ |k| := by
        rcases abs_choice k with h | h <;> [rw [h]; rw [h, dvd_neg]] <;> exact hdvd
      have hle : (n : ℤ) ≤ |k| := Int.le_of_dvd (abs_pos.mpr hk0) hdiv_abs
      omega
    have hζn : ζ ^ n = 1 := by
      dsimp only [ζ]
      rw [← Complex.exp_nat_mul]
      have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr hn.ne'
      rw [show (n : ℂ) * (-2 * Real.pi * Complex.I * ((k : ℂ) / (n : ℂ))) =
          ((-k : ℤ) : ℂ) * (2 * Real.pi * Complex.I) by push_cast; field_simp [hn0],
        Complex.exp_int_mul_two_pi_mul_I]
    rw [Fin.sum_univ_eq_sum_range, geom_sum_eq hζ, hζn, sub_self, zero_div, mul_zero]

/-! ### Spectral Concentration (`eq:conc`) -/

/-- Spectral concentration $\lambda(g) = \int_{-W}^W |G(\omega)|^2\,d\omega$ of a window $g$
supported on $[-1/2, 1/2]$. -/
noncomputable def spectralConcentration (g : ℝ → ℂ) (W : ℝ) : ℝ :=
  ∫ ω in Set.Icc (-W) W, ‖windowFourier g (-1 / 2) (1 / 2) ω‖ ^ 2

/-- Definitional formula for `spectralConcentration`. -/
theorem spectralConcentration_def (g : ℝ → ℂ) (W : ℝ) :
    spectralConcentration g W =
      ∫ ω in Set.Icc (-W) W, ‖windowFourier g (-1 / 2) (1 / 2) ω‖ ^ 2 := by rfl

/-- For `0 ≤ W`, `spectralConcentration` equals the symmetric interval integral over `-W..W`. -/
theorem spectralConcentration_eq_intervalIntegral (g : ℝ → ℂ) {W : ℝ} (hW : 0 ≤ W) :
    spectralConcentration g W = ∫ ω in (-W)..W, ‖windowFourier g (-1 / 2) (1 / 2) ω‖ ^ 2 := by
  rw [spectralConcentration_def, intervalIntegral.integral_of_le (by linarith),
    MeasureTheory.integral_Icc_eq_integral_Ioc]

/-- Any $L^2([-1/2, 1/2])$ window of unit $L^2$-norm has strictly sub-unit spectral concentration
$\lambda(g) < 1$ on every finite band $[-W, W]$. -/
theorem spectralConcentration_lt_one {g : ℝ → ℂ}
    (hg : MemLp g 2 (volume.restrict (Set.Icc (-1 / 2 : ℝ) (1 / 2))))
    (hnorm : ∫ x in Set.Icc (-1 / 2 : ℝ) (1 / 2), ‖g x‖ ^ 2 = 1) (W : ℝ) :
    spectralConcentration g W < 1 := by
  let s : Set ℝ := Set.Icc (-1 / 2 : ℝ) (1 / 2)
  let g₀ : ℝ → ℂ := s.indicator g
  have : Fact (volume s < ⊤) := ⟨isCompact_Icc.measure_lt_top⟩
  have hg_int : IntegrableOn g s := hg.integrable one_le_two
  have hg₀_int : Integrable g₀ volume := (integrable_indicator_iff measurableSet_Icc).mpr hg_int
  have hg₀_mem : MemLp g₀ 2 volume :=
    (memLp_indicator_iff_restrict measurableSet_Icc.nullMeasurableSet).mpr hg
  have hF_eq : ∀ ω : ℝ, 𝓕 g₀ ω = windowFourier g (-1 / 2) (1 / 2) ω := fun ω ↦ by
    rw [Real.fourier_real_eq, windowFourier_eq_setIntegral]
    have hind : (fun x : ℝ ↦ Real.fourierChar (-(x * ω)) • g₀ x) =
        s.indicator (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * (ω : ℂ) * (x : ℂ)) *
          g x) := by
      ext x
      by_cases hx : x ∈ s
      · simp only [g₀, hx, Set.indicator_of_mem, Circle.smul_def, smul_eq_mul,
          Real.fourierChar_apply]
        congr 2; push_cast; ring
      · simp [g₀, hx]
    rw [hind, MeasureTheory.integral_indicator measurableSet_Icc]
  have hF_mem : MemLp (𝓕 g₀) 2 volume := hg₀_int.memLp_fourier_two hg₀_mem
  have hplan := MeasureTheory.Integrable.eLpNorm_fourier_two_eq hg₀_int hg₀_mem
  rw [hF_mem.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top,
    hg₀_mem.eLpNorm_eq_integral_rpow_norm (by norm_num) ENNReal.ofNat_ne_top] at hplan
  simp only [ENNReal.toReal_ofNat, Real.rpow_two] at hplan
  have hnorm_g₀ : ∫ x : ℝ, ‖g₀ x‖ ^ 2 = 1 := by
    have hind : (fun x : ℝ ↦ ‖g₀ x‖ ^ 2) = s.indicator (fun x : ℝ ↦ ‖g x‖ ^ 2) := by
      ext x; by_cases hx : x ∈ s <;> simp [g₀, hx]
    rw [hind, MeasureTheory.integral_indicator measurableSet_Icc, hnorm]
  have hnorm_F : ∫ ω : ℝ, ‖windowFourier g (-1 / 2) (1 / 2) ω‖ ^ 2 = 1 := by
    have hpow := (ENNReal.ofReal_eq_ofReal_iff (by positivity) (by positivity)).mp hplan
    have h1 := congr_arg (fun t : ℝ ↦ t ^ (2 : ℕ)) hpow
    rw [← Real.rpow_natCast _ 2, ← Real.rpow_natCast _ 2,
      ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _),
      ← Real.rpow_mul (integral_nonneg fun _ ↦ sq_nonneg _),
      Nat.cast_ofNat, inv_mul_cancel₀ two_ne_zero, Real.rpow_one, Real.rpow_one] at h1
    simpa [hF_eq, hnorm_g₀] using h1
  have hsq_int : Integrable (fun ω : ℝ ↦ ‖windowFourier g (-1 / 2) (1 / 2) ω‖ ^ 2) volume := by
    simpa [hF_eq] using (memLp_two_iff_integrable_sq_norm hF_mem.aestronglyMeasurable).mp hF_mem
  by_contra! hge
  have hadd := MeasureTheory.integral_add_compl measurableSet_Icc hsq_int (s := Set.Icc (-W) W)
  rw [hnorm_F, ← spectralConcentration_def] at hadd
  have hcompl_nn : 0 ≤ ∫ ω in (Set.Icc (-W) W)ᶜ, ‖windowFourier g (-1 / 2) (1 / 2) ω‖ ^ 2 :=
    MeasureTheory.setIntegral_nonneg measurableSet_Icc.compl fun _ _ ↦ sq_nonneg _
  have hcompl_zero : ∫ ω in (Set.Icc (-W) W)ᶜ, ‖windowFourier g (-1 / 2) (1 / 2) ω‖ ^ 2 = 0 := by
    linarith
  let M₀ : ℝ := max W 0
  have hsub : Set.Ioi M₀ ⊆ (Set.Icc (-W) W)ᶜ := fun ω hω ↦ by
    rw [Set.mem_compl_iff, Set.mem_Icc, not_and_or, not_le]
    exact Or.inr (not_le.mpr ((le_max_left W 0).trans_lt hω))
  have hIoi_zero : ∫ ω in Set.Ioi M₀, ‖windowFourier g (-1 / 2) (1 / 2) ω‖ ^ 2 = 0 :=
    le_antisymm ((MeasureTheory.setIntegral_mono_set hsq_int.integrableOn
      (.of_forall fun _ ↦ sq_nonneg _) hsub.eventuallySubset).trans_eq hcompl_zero)
      (MeasureTheory.setIntegral_nonneg measurableSet_Ioi fun _ _ ↦ sq_nonneg _)
  have hae_zero :
      (fun ω : ℝ ↦ ‖windowFourier g (-1 / 2) (1 / 2) ω‖ ^ 2) =ᵐ[volume.restrict (Set.Ioi M₀)] 0 :=
    (MeasureTheory.integral_eq_zero_iff_of_nonneg (fun _ ↦ sq_nonneg _)
      hsq_int.integrableOn).mp hIoi_zero
  have hG_diff : Differentiable ℂ (windowFourierComplex g (-1 / 2) (1 / 2)) :=
    differentiable_windowFourierComplex hg_int
  have hcont_norm : Continuous (fun ω : ℝ ↦ ‖windowFourier g (-1 / 2) (1 / 2) ω‖ ^ 2) := by
    have hcont_G : Continuous (fun ω : ℝ ↦ windowFourier g (-1 / 2) (1 / 2) ω) := by
      simp_rw [windowFourier_def]
      exact hG_diff.continuous.comp Complex.continuous_ofReal
    exact hcont_G.norm.pow 2
  have hvanish_Ioi : ∀ ω ∈ Set.Ioi M₀, windowFourierComplex g (-1 / 2) (1 / 2) (ω : ℂ) = 0 := by
    intro ω hω
    by_contra hne
    have hpos : 0 < ‖windowFourier g (-1 / 2) (1 / 2) ω‖ ^ 2 := by
      rw [windowFourier_def]; positivity
    have hopen : IsOpen ({t : ℝ | 0 < ‖windowFourier g (-1 / 2) (1 / 2) t‖ ^ 2} ∩ Set.Ioi M₀) :=
      (isOpen_lt continuous_const hcont_norm).inter isOpen_Ioi
    have hnull : volume {t : ℝ | ¬ (t ∈ Set.Ioi M₀ →
        ‖windowFourier g (-1 / 2) (1 / 2) t‖ ^ 2 = 0)} = 0 :=
      MeasureTheory.ae_iff.mp ((ae_restrict_iff' measurableSet_Ioi).mp hae_zero)
    have hsub_null : {t : ℝ | 0 < ‖windowFourier g (-1 / 2) (1 / 2) t‖ ^ 2} ∩ Set.Ioi M₀ ⊆
        {t : ℝ | ¬ (t ∈ Set.Ioi M₀ → ‖windowFourier g (-1 / 2) (1 / 2) t‖ ^ 2 = 0)} :=
      fun t ⟨hp, hi⟩ h ↦ (h hi).not_gt hp
    exact (hopen.measure_pos volume ⟨ω, hpos, hω⟩).ne' (measure_mono_null hsub_null hnull)
  have hana : AnalyticOnNhd ℂ (windowFourierComplex g (-1 / 2) (1 / 2)) Set.univ :=
    hG_diff.differentiableOn.analyticOnNhd isOpen_univ
  let z₀ : ℂ := ((M₀ + 1 : ℝ) : ℂ)
  have hfreq : ∃ᶠ z in 𝓝[≠] z₀, windowFourierComplex g (-1 / 2) (1 / 2) z = 0 := by
    rw [Filter.frequently_iff]
    intro U hU
    rw [Metric.mem_nhdsWithin_iff] at hU
    obtain ⟨r, hr, hball⟩ := hU
    let δ : ℝ := min (r / 2) 1
    have hδ : 0 < δ := lt_min (half_pos hr) zero_lt_one
    let z : ℂ := ((M₀ + 1 + δ : ℝ) : ℂ)
    have hzd : z ∈ Metric.ball z₀ r ∩ {z₀}ᶜ := by
      refine ⟨?_, fun hz ↦ by linarith [Complex.ofReal_injective hz]⟩
      rw [Metric.mem_ball, dist_eq_norm, show z - z₀ = (δ : ℂ) by dsimp [z, z₀]; push_cast; ring,
        Complex.norm_real, Real.norm_eq_abs, abs_of_pos hδ]
      exact (min_le_left _ _).trans_lt (half_lt_self hr)
    exact ⟨z, hball hzd, hvanish_Ioi (M₀ + 1 + δ) (show M₀ < M₀ + 1 + δ by linarith)⟩
  have hzero_all := hana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ
    (Set.mem_univ z₀) hfreq
  have hzero_int : ∫ ω : ℝ, ‖windowFourier g (-1 / 2) (1 / 2) ω‖ ^ 2 = 0 := by
    have hfun : (fun ω : ℝ ↦ ‖windowFourier g (-1 / 2) (1 / 2) ω‖ ^ 2) = 0 := by
      ext ω; rw [Pi.zero_apply, windowFourier_def, hzero_all (Set.mem_univ (ω : ℂ))]
      simp
    rw [hfun]; simp
  linarith [hnorm_F]

/-! ### Rank Bound for the Sine Oscillatory Factor (`main.tex:1317`) -/

/-- Any matrix $M_{jk} = \sin(c (x_j - x_k))$ has rank at most $2$. -/
theorem rank_sin_sub_matrix_le_two (n : ℕ) (c : ℝ) (x : Fin n → ℝ) :
    (Matrix.of fun j k : Fin n ↦ Real.sin (c * (x j - x k))).rank ≤ 2 := by
  let U : Matrix (Fin n) (Fin 2) ℝ :=
    Matrix.of fun j a ↦ if a = 0 then Real.sin (c * x j) else -Real.cos (c * x j)
  let V : Matrix (Fin 2) (Fin n) ℝ :=
    Matrix.of fun a k ↦ if a = 0 then Real.cos (c * x k) else Real.sin (c * x k)
  have hfact : (Matrix.of fun j k : Fin n ↦ Real.sin (c * (x j - x k))) = U * V := by
    ext j k
    simp only [Matrix.of_apply, Matrix.mul_apply, Fin.sum_univ_two, Fin.isValue, ↓reduceIte,
      (by decide : (1 : Fin 2) ≠ 0), U, V]
    rw [mul_sub, Real.sin_sub]
    ring
  rw [hfact]
  exact (Matrix.rank_mul_le_left U V).trans (Matrix.rank_le_width U)

/-! ### Complex Bernstein-Ellipse Zero-Node Interpolation Bound -/

/-- Complex Bernstein-ellipse interpolation bound for functions holomorphic on
`Complex.bernsteinEllipse ρ` vanishing at the $m + 1$ first-kind Chebyshev zero nodes:
$\|F(t)\| \le \frac{4M\rho^{-m}}{\rho - 1}$ for all $t \in [-1, 1]$. -/
theorem norm_sub_chebyshevZeroInterpolant_complex_le {ρ M : ℝ} (hρ : 1 < ρ) {F : ℂ → ℂ}
    (hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ))
    (hF_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖F z‖ ≤ M)
    {m : ℕ} (hzero : ∀ j : Fin (m + 1), F (Polynomial.Chebyshev.chebyshevZeroNode m j : ℂ) = 0)
    {t : ℝ} (ht : t ∈ Set.Icc (-1 : ℝ) 1) :
    ‖F (t : ℂ)‖ ≤ 4 * M * ρ ^ (-(m : ℤ)) / (ρ - 1) := by
  have hρ0 : 0 < ρ := zero_lt_one.trans hρ
  have hM_nn : 0 ≤ M := (norm_nonneg _).trans (hF_bound 0 (Complex.zero_mem_bernsteinEllipse hρ))
  let x := Polynomial.Chebyshev.chebyshevZeroNode m
  let w : Fin (m + 1) → ℝ := fun j ↦ (Lagrange.basis Finset.univ x j).eval t
  let c := Polynomial.Chebyshev.vectorChebyshevCoeff F
  have ht_mem : (t : ℂ) ∈ Complex.bernsteinEllipse ρ :=
    Complex.ofReal_Icc_subset_bernsteinEllipse hρ ⟨t, ht, rfl⟩
  have hsum_t : HasSum (fun k : ℕ ↦ (Polynomial.Chebyshev.T ℂ k).eval (t : ℂ) • c k)
      (F (t : ℂ)) := Polynomial.Chebyshev.hasSum_vectorChebyshevCoeff hρ hF_diff ht_mem
  have hsum_x : HasSum (fun k : ℕ ↦
      (∑ j : Fin (m + 1), (w j : ℂ) * (Polynomial.Chebyshev.T ℂ k).eval (x j : ℂ)) • c k) 0 := by
    have hsum0 : (∑ j : Fin (m + 1), (w j : ℂ) * F (x j : ℂ)) = 0 :=
      Finset.sum_eq_zero fun j _ ↦ by simp [x, hzero j]
    rw [← hsum0]
    refine (hasSum_sum (s := (Finset.univ : Finset (Fin (m + 1)))) fun j _ ↦ ?_).congr_fun
      fun k ↦ by rw [Finset.sum_smul]
    have hxj_mem : (x j : ℂ) ∈ Complex.bernsteinEllipse ρ :=
      Complex.ofReal_Icc_subset_bernsteinEllipse hρ
        ⟨x j, Polynomial.Chebyshev.chebyshevZeroNode_mem_Icc m j, rfl⟩
    dsimp only [c]
    simpa only [smul_eq_mul, mul_assoc] using
      (Polynomial.Chebyshev.hasSum_vectorChebyshevCoeff hρ hF_diff hxj_mem).const_smul (w j : ℂ)
  have hdiff : HasSum (fun k : ℕ ↦
      ((Polynomial.Chebyshev.T ℂ k).eval (t : ℂ) -
        ∑ j : Fin (m + 1), (w j : ℂ) * (Polynomial.Chebyshev.T ℂ k).eval (x j : ℂ)) • c k)
      (F (t : ℂ)) := by simpa only [sub_zero, sub_smul] using hsum_t.sub hsum_x
  have hvan : ∀ k ∈ Finset.range (m + 1),
      ((Polynomial.Chebyshev.T ℂ k).eval (t : ℂ) -
        ∑ j : Fin (m + 1), (w j : ℂ) * (Polynomial.Chebyshev.T ℂ k).eval (x j : ℂ)) • c k = 0 := by
    intro k hk
    have hdeg : Polynomial.Chebyshev.T ℝ k ∈ Polynomial.degreeLE ℝ m := by
      rw [Polynomial.mem_degreeLE, Polynomial.Chebyshev.degree_T, Int.natAbs_natCast]
      exact Nat.cast_le.mpr (Nat.lt_succ_iff.mp (Finset.mem_range.mp hk))
    have hrepro := congr_arg (fun f : C(Set.Icc (-1 : ℝ) 1, ℝ) ↦ f ⟨t, ht⟩)
      (Polynomial.Chebyshev.chebyshevZeroProjector_toContinuousMapOn m hdeg)
    rw [Polynomial.Chebyshev.chebyshevZeroProjector_def, Lagrange.nodalProjector_apply] at hrepro
    simp only [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply] at hrepro
    have hEqC : (Polynomial.Chebyshev.T ℂ k).eval (t : ℂ) =
        ∑ j : Fin (m + 1), (w j : ℂ) * (Polynomial.Chebyshev.T ℂ k).eval (x j : ℂ) := by
      rw [← Polynomial.Chebyshev.complex_ofReal_eval_T, ← hrepro]
      push_cast
      refine Finset.sum_congr rfl fun j _ ↦ ?_
      rw [← Polynomial.Chebyshev.complex_ofReal_eval_T]; dsimp only [w, x]; ring
    rw [hEqC, sub_self, zero_smul]
  have htail : HasSum (fun r : ℕ ↦
      ((Polynomial.Chebyshev.T ℂ (r + (m + 1) : ℕ)).eval (t : ℂ) -
        ∑ j : Fin (m + 1), (w j : ℂ) *
          (Polynomial.Chebyshev.T ℂ (r + (m + 1) : ℕ)).eval (x j : ℂ)) •
        c (r + (m + 1))) (F (t : ℂ)) := by
    have ht' := (hasSum_nat_add_iff' (m + 1)).mpr hdiff
    rwa [Finset.sum_eq_zero hvan, sub_zero] at ht'
  have hgeom : HasSum (fun r : ℕ ↦ 4 * M * ρ ^ (-((r + (m + 1) : ℕ) : ℤ)))
      (4 * M * ρ ^ (-(m : ℤ)) / (ρ - 1)) := by
    have hinv_lt : ρ⁻¹ < 1 := inv_lt_one_of_one_lt₀ hρ
    have hg := (hasSum_geometric_of_lt_one (inv_nonneg.mpr hρ0.le) hinv_lt).mul_left
      (4 * M * (ρ⁻¹) ^ (m + 1))
    rw [show 4 * M * (ρ⁻¹) ^ (m + 1) * (1 - ρ⁻¹)⁻¹ = 4 * M * ρ ^ (-(m : ℤ)) / (ρ - 1) by
      have hρ1 : ρ - 1 ≠ 0 := sub_ne_zero.mpr hρ.ne'
      have h1inv : 1 - ρ⁻¹ ≠ 0 := sub_ne_zero.mpr hinv_lt.ne'
      rw [zpow_neg, zpow_natCast, inv_pow, pow_succ]; field_simp [hρ0.ne', hρ1, h1inv]] at hg
    exact hg.congr_fun fun r ↦ by rw [zpow_neg, zpow_natCast, inv_pow, pow_add]; ring
  refine htail.norm_le_of_bounded hgeom fun r ↦ ?_
  set k := r + (m + 1)
  have hT_eq : ((Polynomial.Chebyshev.T ℂ k).eval (t : ℂ) -
      ∑ j : Fin (m + 1), (w j : ℂ) * (Polynomial.Chebyshev.T ℂ k).eval (x j : ℂ)) =
      (((Polynomial.Chebyshev.T ℝ k).eval t -
        Polynomial.Chebyshev.chebyshevZeroProjector m
          ((Polynomial.Chebyshev.T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨t, ht⟩ : ℝ) :
        ℂ) := by
    rw [Polynomial.Chebyshev.chebyshevZeroProjector_def, Lagrange.nodalProjector_apply]
    simp only [Polynomial.toContinuousMapOn_apply, Polynomial.toContinuousMap_apply,
      Complex.ofReal_sub, Complex.ofReal_sum, Complex.ofReal_mul]
    rw [← Polynomial.Chebyshev.complex_ofReal_eval_T]
    congr 1
    refine Finset.sum_congr rfl fun j _ ↦ ?_
    rw [← Polynomial.Chebyshev.complex_ofReal_eval_T]; dsimp only [w, x]; ring
  have hnorm_diff : ‖(Polynomial.Chebyshev.T ℂ k).eval (t : ℂ) -
      ∑ j : Fin (m + 1), (w j : ℂ) * (Polynomial.Chebyshev.T ℂ k).eval (x j : ℂ)‖ ≤ 2 := by
    rw [hT_eq, Complex.norm_real, Real.norm_eq_abs]
    have h1 : |(Polynomial.Chebyshev.T ℝ k).eval t| ≤ 1 :=
      Polynomial.Chebyshev.abs_eval_T_real_le_one k (abs_le.mpr ht)
    have h2 : |Polynomial.Chebyshev.chebyshevZeroProjector m
        ((Polynomial.Chebyshev.T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1)) ⟨t, ht⟩| ≤ 1 := by
      have hle := ContinuousMap.norm_coe_le_norm (Polynomial.Chebyshev.chebyshevZeroProjector m
        ((Polynomial.Chebyshev.T ℝ k).toContinuousMapOn (Set.Icc (-1 : ℝ) 1))) ⟨t, ht⟩
      rw [Real.norm_eq_abs] at hle
      exact hle.trans (Polynomial.Chebyshev.norm_chebyshevZeroProjector_T_le_one m k)
    exact (abs_sub _ _).trans (by linarith)
  rw [norm_smul]
  exact (mul_le_mul hnorm_diff (Polynomial.Chebyshev.norm_vectorChebyshevCoeff_le hρ hF_diff
    hF_bound (by omega : 1 ≤ k)) (norm_nonneg _) zero_le_two).trans_eq (by ring)

/-! ### Disproofs for Literally Stated Window Recovery Bounds (`thm:recovery`) -/

/-- Counterexample showing that even with `StrictMono x` and `0 < Ω`, the NUFT matrix on
Chebyshev nodes can be singular (`det = 0`). -/
theorem nuftMatrix_singular_example :
    StrictMono (![(0 : ℝ), 1]) ∧ (0 : ℝ) < 1 / Real.sqrt 2 ∧
      (nuftMatrix 2 ![(0 : ℝ), 1] (chebFreqNodes 2 (1 / Real.sqrt 2))).det = 0 := by
  have hmono : StrictMono (![(0 : ℝ), 1]) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  refine ⟨hmono, by positivity, ?_⟩
  let Ω : ℝ := 1 / Real.sqrt 2
  have hω0 : chebFreqNodes 2 Ω 0 = 1 / 2 := by
    rw [chebFreqNodes_eq (by omega)]
    have harg : ((2 * ((0 : Fin 2) : ℕ) + 1 : ℝ) * Real.pi) / (2 * ((2 : ℕ) : ℝ)) =
        Real.pi / 4 := by norm_num
    rw [harg, Real.cos_pi_div_four]
    dsimp [Ω]; field_simp
  have hω1 : chebFreqNodes 2 Ω 1 = -1 / 2 := by
    rw [chebFreqNodes_eq (by omega)]
    have harg : ((2 * ((1 : Fin 2) : ℕ) + 1 : ℝ) * Real.pi) / (2 * ((2 : ℕ) : ℝ)) =
        Real.pi - Real.pi / 4 := by norm_num; ring
    rw [harg, Real.cos_pi_sub, Real.cos_pi_div_four]
    dsimp [Ω]; field_simp
  change (nuftMatrix 2 ![(0 : ℝ), 1] (chebFreqNodes 2 Ω)).det = 0
  have h00 : nuftMatrix 2 ![(0 : ℝ), 1] (chebFreqNodes 2 Ω) 0 0 = 1 := by simp [nuftMatrix_apply]
  have h10 : nuftMatrix 2 ![(0 : ℝ), 1] (chebFreqNodes 2 Ω) 1 0 = 1 := by simp [nuftMatrix_apply]
  have h01 : nuftMatrix 2 ![(0 : ℝ), 1] (chebFreqNodes 2 Ω) 0 1 = -1 := by
    rw [nuftMatrix_apply, hω0]
    rw [show -2 * (Real.pi : ℂ) * Complex.I * ((1 / 2 : ℝ) : ℂ) *
        ((![(0 : ℝ), 1] 1 : ℝ) : ℂ) = -(Real.pi * Complex.I) by simp; ring,
      Complex.exp_neg, Complex.exp_pi_mul_I, inv_neg, inv_one]
  have h11 : nuftMatrix 2 ![(0 : ℝ), 1] (chebFreqNodes 2 Ω) 1 1 = -1 := by
    rw [nuftMatrix_apply, hω1]
    rw [show -2 * (Real.pi : ℂ) * Complex.I * ((-1 / 2 : ℝ) : ℂ) *
        ((![(0 : ℝ), 1] 1 : ℝ) : ℂ) = Real.pi * Complex.I by simp; ring,
      Complex.exp_pi_mul_I]
  rw [Matrix.det_fin_two, h00, h01, h10, h11]
  ring

/-- Counterexample showing the literal `ρ ^ (-n)` window-recovery error bound fails strictly at
`n = 1` for `a = 0, b = 1, x = ![0], Ω = 1/20, ρ = 10`. -/
theorem thm_recovery_literal_false_n_one :
    (0 : ℝ) < 1 / 20 ∧ (0 : ℝ) ≤ 1 ∧ StrictMono (![(0 : ℝ)]) ∧
      (∀ j : Fin 1, ![(0 : ℝ)] j ∈ Set.Icc (0 : ℝ) 1) ∧
      IntegrableOn (fun t : ℝ ↦ if t ∈ Set.Icc (9 / 10 : ℝ) 1 then (10 : ℝ) else 0)
        (Set.Icc (0 : ℝ) 1) ∧
      (1 : ℝ) < 10 ∧
      ¬ ∃ α : Fin 1 → ℝ, ∀ ω ∈ Set.Icc (-(1 / 20 : ℝ)) (1 / 20),
        ‖weightedFourierSum 1 ![(0 : ℝ)] α ω -
            windowFourier (fun t ↦
              ((if t ∈ Set.Icc (9 / 10 : ℝ) 1 then (10 : ℝ) else 0 : ℝ) : ℂ)) 0 1 ω‖ ≤
          (4 / (10 - 1)) *
            Real.exp (Real.pi / 2 * (1 / 20) * (1 - 0) * (10 + (10 : ℝ)⁻¹) -
              (1 : ℝ) * Real.log 10) *
            ((∫ t in Set.Icc (0 : ℝ) 1, |if t ∈ Set.Icc (9 / 10 : ℝ) 1 then (10 : ℝ) else 0|) +
              ∑ j : Fin 1, |α j|) := by
  let g : ℝ → ℝ := fun t ↦ if t ∈ Set.Icc (9 / 10 : ℝ) 1 then 10 else 0
  have hg_ind : g = (Set.Icc (9 / 10 : ℝ) 1).indicator (fun _ ↦ (10 : ℝ)) := by
    ext t; dsimp only [g]; split_ifs with ht <;> simp [ht]
  have hsub_int : IntegrableOn (fun _ : ℝ ↦ (10 : ℝ)) (Set.Icc (9 / 10 : ℝ) 1) :=
    continuousOn_const.integrableOn_Icc
  have hg_int : IntegrableOn g (Set.Icc (0 : ℝ) 1) := by
    rw [hg_ind]
    exact ((integrable_indicator_iff measurableSet_Icc).mpr hsub_int).integrableOn
  refine ⟨by norm_num, by norm_num, fun i j hij ↦ by omega, fun j ↦ by fin_cases j; simp,
    hg_int, by norm_num, ?_⟩
  have hL1 : ∫ t in Set.Icc (0 : ℝ) 1, |g t| = 1 := by
    have habs : (fun t : ℝ ↦ |g t|) =
        (Set.Icc (9 / 10 : ℝ) 1).indicator (fun _ ↦ (10 : ℝ)) := by
      ext t; dsimp only [g]; split_ifs with ht <;> simp [ht]
    rw [habs, setIntegral_indicator measurableSet_Icc, Set.Icc_inter_Icc,
      max_eq_right (by norm_num : (0 : ℝ) ≤ 9 / 10), min_eq_left (by norm_num : (1 : ℝ) ≤ 1),
      setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]
    norm_num
  have hG0 : windowFourier (fun t ↦ (g t : ℂ)) 0 1 0 = 1 := by
    rw [windowFourier_eq_setIntegral]
    have hind : (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ) * (x : ℂ)) *
        (g x : ℂ)) = (Set.Icc (9 / 10 : ℝ) 1).indicator (fun _ ↦ (10 : ℂ)) := by
      ext x; dsimp only [g]; split_ifs with hx <;> simp [hx]
    rw [hind, setIntegral_indicator measurableSet_Icc, Set.Icc_inter_Icc,
      max_eq_right (by norm_num : (0 : ℝ) ≤ 9 / 10), min_eq_left (by norm_num : (1 : ℝ) ≤ 1),
      setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), Complex.real_smul]
    norm_num
  have hG_im : (windowFourier (fun t ↦ (g t : ℂ)) 0 1 (1 / 20)).im ≤ -(27 / 100 : ℝ) := by
    rw [windowFourier_eq_setIntegral]
    have hint_C : IntegrableOn (fun x : ℝ ↦
        Complex.exp (-2 * Real.pi * Complex.I * ((1 / 20 : ℝ) : ℂ) * (x : ℂ)) * (g x : ℂ))
        (Set.Icc (0 : ℝ) 1) := by
      refine (hg_int.norm.const_mul 1).mono'
        ((Continuous.aestronglyMeasurable (by fun_prop)).mul hg_int.ofReal.aestronglyMeasurable) ?_
      filter_upwards with x
      rw [one_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
        show -2 * (Real.pi : ℂ) * Complex.I * ((1 / 20 : ℝ) : ℂ) * (x : ℂ) =
          ((-2 * Real.pi * (1 / 20) * x : ℝ) : ℂ) * Complex.I by push_cast; ring,
        Complex.norm_exp_ofReal_mul_I, one_mul]
    have hcomp := (Complex.imCLM.integral_comp_comm hint_C).symm
    simp only [Complex.imCLM_apply] at hcomp
    have hind : (fun x : ℝ ↦ (Complex.exp (-2 * Real.pi * Complex.I * ((1 / 20 : ℝ) : ℂ) *
        (x : ℂ)) * (g x : ℂ)).im) =
        (Set.Icc (9 / 10 : ℝ) 1).indicator (fun x ↦ -10 * Real.sin (Real.pi * x / 10)) := by
      ext x; dsimp only [g]; split_ifs with hx
      · rw [Set.indicator_of_mem hx,
          show -2 * (Real.pi : ℂ) * Complex.I * ((1 / 20 : ℝ) : ℂ) * (x : ℂ) =
            ((-(Real.pi * x / 10) : ℝ) : ℂ) * Complex.I by push_cast; ring,
          Complex.mul_im, Complex.ofReal_im, Complex.ofReal_re, mul_zero, zero_add,
          Complex.exp_ofReal_mul_I_im, Real.sin_neg]
        ring
      · simp [hx]
    rw [hcomp, hind, setIntegral_indicator measurableSet_Icc, Set.Icc_inter_Icc,
      max_eq_right (by norm_num : (0 : ℝ) ≤ 9 / 10), min_eq_left (by norm_num : (1 : ℝ) ≤ 1)]
    have hpt : ∀ x ∈ Set.Icc (9 / 10 : ℝ) 1,
        -10 * Real.sin (Real.pi * x / 10) ≤ -(27 / 10 : ℝ) := by
      intro x hx
      have hx_pi : Real.pi * x / 10 ≤ Real.pi / 2 := by nlinarith [Real.pi_pos, hx.2]
      have hsin_mono := Real.sin_le_sin_of_le_of_le_pi_div_two
        (by linarith [Real.pi_pos] : -(Real.pi / 2) ≤ 9 * Real.pi / 100) hx_pi
        (show 9 * Real.pi / 100 ≤ Real.pi * x / 10 by nlinarith [Real.pi_pos, hx.1])
      have hcube := Real.sin_gt_sub_cube (x := 9 * Real.pi / 100) (by positivity)
      have hpi3 := Real.pi_gt_d4
      have hpi4 := Real.pi_lt_d4
      nlinarith [pow_nonneg (show 0 ≤ 9 * Real.pi / 100 by positivity) 2]
    have hint_sin : IntegrableOn (fun x : ℝ ↦ -10 * Real.sin (Real.pi * x / 10))
        (Set.Icc (9 / 10 : ℝ) 1) := (Continuous.continuousOn (by fun_prop)).integrableOn_Icc
    calc ∫ x in Set.Icc (9 / 10 : ℝ) 1, -10 * Real.sin (Real.pi * x / 10)
        ≤ ∫ _ in Set.Icc (9 / 10 : ℝ) 1, -(27 / 10 : ℝ) :=
          setIntegral_mono_on hint_sin continuousOn_const.integrableOn_Icc measurableSet_Icc hpt
      _ = -(27 / 100 : ℝ) := by
          rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]; norm_num
  have hC_le : (4 / (10 - 1 : ℝ)) *
      Real.exp (Real.pi / 2 * (1 / 20) * (1 - 0) * (10 + (10 : ℝ)⁻¹) - (1 : ℝ) * Real.log 10) ≤
      1 / 10 := by
    have hexp_sub : Real.exp (Real.pi / 2 * (1 / 20) * (1 - 0) * (10 + (10 : ℝ)⁻¹) -
        (1 : ℝ) * Real.log 10) =
        Real.exp (Real.pi / 2 * (1 / 20) * (10 + (10 : ℝ)⁻¹)) / 10 := by
      rw [Real.exp_sub, sub_zero, mul_one, one_mul, Real.exp_log (by norm_num)]
    have harg_le : Real.pi / 2 * (1 / 20) * (10 + (10 : ℝ)⁻¹) ≤ 4 / 5 := by
      linarith [Real.pi_lt_d4]
    have hexp_le : Real.exp (4 / 5 : ℝ) ≤ 9 / 4 := by
      have hb := (abs_le.mp (Real.exp_bound (x := (4 / 5 : ℝ)) (by norm_num) (n := 4)
        (by decide))).2
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero,
        Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
        Nat.factorial_two, Nat.cast_ofNat] at hb
      norm_num at hb; linarith
    rw [hexp_sub]
    calc (4 / (10 - 1 : ℝ)) * (Real.exp (Real.pi / 2 * (1 / 20) * (10 + (10 : ℝ)⁻¹)) / 10)
        ≤ (4 / 9) * (Real.exp (4 / 5) / 10) := by gcongr; norm_num
      _ ≤ (4 / 9) * ((9 / 4) / 10) := by gcongr
      _ = 1 / 10 := by norm_num
  rintro ⟨α, hα⟩
  let c : ℝ := α 0
  have hsum_α : ∑ j : Fin 1, |α j| = |c| := by simp [c]
  have hH : ∀ ω : ℝ, weightedFourierSum 1 ![(0 : ℝ)] α ω = (c : ℂ) := fun ω ↦ by
    simp [weightedFourierSum_apply, c]
  rw [hL1, hsum_α] at hα
  by_cases hc : |c - 1| ≤ 6 / 25
  · have hc_abs : |c| ≤ 31 / 25 := abs_le.mpr ⟨by linarith [(abs_le.mp hc).1],
      by linarith [(abs_le.mp hc).2]⟩
    have h120 := hα (1 / 20) ⟨by norm_num, by norm_num⟩
    rw [hH] at h120
    have h1 := Complex.abs_im_le_norm ((c : ℂ) - windowFourier (fun t ↦ (g t : ℂ)) 0 1 (1 / 20))
    rw [Complex.sub_im, Complex.ofReal_im, zero_sub, abs_neg,
      abs_of_nonpos (show (windowFourier (fun t ↦ (g t : ℂ)) 0 1 (1 / 20)).im ≤ 0 by linarith)]
      at h1
    have hrhs := mul_le_mul hC_le (by linarith : 1 + |c| ≤ 1 + 31 / 25) (by positivity)
      (by positivity)
    linarith
  · push Not at hc
    have h0 := hα 0 ⟨by norm_num, by norm_num⟩
    rw [hH, hG0, ← Complex.ofReal_one, ← Complex.ofReal_sub, Complex.norm_real,
      Real.norm_eq_abs] at h0
    have hrhs := mul_le_mul_of_nonneg_right hC_le (show 0 ≤ 1 + |c| by positivity)
    have hlow : 1 / 10 * (1 + |c|) < |c - 1| := by
      rcases le_or_gt c 0 with hc0 | hc0
      · rw [abs_of_nonpos hc0, abs_of_nonpos (by linarith)]; linarith
      · rcases lt_or_ge c 1 with hc1 | hc1
        · rw [abs_of_pos hc0]; rw [abs_of_neg (by linarith)] at hc ⊢; linarith
        · rw [abs_of_nonneg (sub_nonneg.mpr hc1)] at hc ⊢; rw [abs_of_pos hc0]; linarith
    linarith

/-- Counterexample showing real-weight window recovery fails for complex windows
$g : \mathbb{R} \to \mathbb{C}$, even with the repaired exponent $-(n - 1) \log \rho$. -/
theorem thm_recovery_literal_false_complex_g :
    (0 : ℝ) < 1 / 100 ∧ (0 : ℝ) ≤ 1 ∧ StrictMono (![(0 : ℝ), 1]) ∧
      (∀ j : Fin 2, ![(0 : ℝ), 1] j ∈ Set.Icc (0 : ℝ) 1) ∧
      IntegrableOn (fun _ : ℝ ↦ Complex.I) (Set.Icc (0 : ℝ) 1) ∧
      (1 : ℝ) < 100 ∧
      ¬ ∃ α : Fin 2 → ℝ, ∀ ω ∈ Set.Icc (-(1 / 100 : ℝ)) (1 / 100),
        ‖weightedFourierSum 2 ![(0 : ℝ), 1] α ω - windowFourier (fun _ ↦ Complex.I) 0 1 ω‖ ≤
          (4 / (100 - 1)) *
            Real.exp (Real.pi / 2 * (1 / 100) * (1 - 0) * (100 + (100 : ℝ)⁻¹) -
              (((2 - 1 : ℕ) : ℝ) * Real.log 100)) *
            ((∫ _t in Set.Icc (0 : ℝ) 1, ‖(Complex.I : ℂ)‖) + ∑ j : Fin 2, |α j|) := by
  have hmono : StrictMono (![(0 : ℝ), 1]) := fun i j hij ↦ by
    fin_cases i <;> fin_cases j <;> simp_all
  have hg_int : IntegrableOn (fun _ : ℝ ↦ Complex.I) (Set.Icc (0 : ℝ) 1) :=
    continuousOn_const.integrableOn_Icc
  refine ⟨by norm_num, by norm_num, hmono, fun j ↦ by fin_cases j <;> simp, hg_int, by norm_num,
    ?_⟩
  have hL1 : ∫ _t in Set.Icc (0 : ℝ) 1, ‖(Complex.I : ℂ)‖ = 1 := by
    rw [setIntegral_const, Real.volume_real_Icc_of_le (by norm_num), smul_eq_mul]; simp
  have hG0 : windowFourier (fun _ ↦ Complex.I) 0 1 0 = Complex.I := by
    rw [windowFourier_eq_setIntegral,
      show (fun x : ℝ ↦ Complex.exp (-2 * Real.pi * Complex.I * ((0 : ℝ) : ℂ) * (x : ℂ)) *
        Complex.I) = fun _ ↦ Complex.I by ext; simp,
      setIntegral_const, Real.volume_real_Icc_of_le (by norm_num)]
    simp
  have hC_le : (4 / (100 - 1 : ℝ)) *
      Real.exp (Real.pi / 2 * (1 / 100) * (1 - 0) * (100 + (100 : ℝ)⁻¹) -
        (((2 - 1 : ℕ) : ℝ) * Real.log 100)) ≤ 1 / 200 := by
    have hexp_sub : Real.exp (Real.pi / 2 * (1 / 100) * (1 - 0) * (100 + (100 : ℝ)⁻¹) -
        (((2 - 1 : ℕ) : ℝ) * Real.log 100)) =
        Real.exp (Real.pi / 2 * (1 / 100) * (100 + (100 : ℝ)⁻¹)) / 100 := by
      norm_num [Real.exp_sub, Real.exp_log]
    have harg_le : Real.pi / 2 * (1 / 100) * (100 + (100 : ℝ)⁻¹) ≤ 2 := by
      linarith [Real.pi_lt_d4]
    have hexp_le : Real.exp 2 ≤ 9 := by
      have h1 : Real.exp 1 ≤ 3 := Real.exp_one_lt_d9.le.trans (by norm_num)
      calc Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
        _ ≤ 3 * 3 := mul_le_mul h1 h1 (by positivity) (by positivity)
        _ = 9 := by norm_num
    rw [hexp_sub]
    calc (4 / (100 - 1 : ℝ)) * (Real.exp (Real.pi / 2 * (1 / 100) * (100 + (100 : ℝ)⁻¹)) / 100)
        ≤ (4 / 99) * (Real.exp 2 / 100) := by gcongr; norm_num
      _ ≤ (4 / 99) * (9 / 100) := by gcongr
      _ ≤ 1 / 200 := by norm_num
  rintro ⟨α, hα⟩
  rw [hL1] at hα
  have h0 := hα 0 ⟨by norm_num, by norm_num⟩
  have h1 := hα (1 / 100) ⟨by norm_num, by norm_num⟩
  let E : ℝ := max
    ‖weightedFourierSum 2 ![(0 : ℝ), 1] α 0 - windowFourier (fun _ ↦ Complex.I) 0 1 0‖
    ‖weightedFourierSum 2 ![(0 : ℝ), 1] α (1 / 100) -
      windowFourier (fun _ ↦ Complex.I) 0 1 (1 / 100)‖
  have hE_0 : ‖weightedFourierSum 2 ![(0 : ℝ), 1] α 0 -
      windowFourier (fun _ ↦ Complex.I) 0 1 0‖ ≤ E := le_max_left _ _
  have hE_1 : ‖weightedFourierSum 2 ![(0 : ℝ), 1] α (1 / 100) -
      windowFourier (fun _ ↦ Complex.I) 0 1 (1 / 100)‖ ≤ E := le_max_right _ _
  have hH0 : weightedFourierSum 2 ![(0 : ℝ), 1] α 0 = ((α 0 + α 1 : ℝ) : ℂ) := by
    simp [weightedFourierSum_apply, Fin.sum_univ_two]
  have hE_0' : ‖((α 0 + α 1 : ℝ) : ℂ) - Complex.I‖ ≤ E := by rwa [← hH0, ← hG0]
  have h1_ge : 1 ≤ E := by
    have him := Complex.abs_im_le_norm (((α 0 + α 1 : ℝ) : ℂ) - Complex.I)
    rw [Complex.sub_im, Complex.ofReal_im, Complex.I_im, zero_sub, abs_neg, abs_one] at him
    exact him.trans hE_0'
  have hsum_le : |α 0 + α 1| ≤ E := by
    have hre := Complex.abs_re_le_norm (((α 0 + α 1 : ℝ) : ℂ) - Complex.I)
    rw [Complex.sub_re, Complex.ofReal_re, Complex.I_re, sub_zero] at hre
    exact hre.trans hE_0'
  have hH1_im : (weightedFourierSum 2 ![(0 : ℝ), 1] α (1 / 100)).im =
      -α 1 * Real.sin (Real.pi / 50) := by
    rw [weightedFourierSum_apply, Fin.sum_univ_two]
    simp only [Matrix.cons_val_zero, Complex.ofReal_zero, mul_zero, Complex.exp_zero, mul_one,
      Matrix.cons_val_one, Complex.ofReal_one, Complex.add_im, Complex.ofReal_im, zero_add]
    rw [show -2 * (Real.pi : ℂ) * Complex.I * ((1 / 100 : ℝ) : ℂ) =
        ((-(Real.pi / 50) : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero,
      Complex.exp_ofReal_mul_I_im, Real.sin_neg]
    ring
  have hG1_le : |(windowFourier (fun _ ↦ Complex.I) 0 1 (1 / 100)).im| ≤ 1 :=
    (Complex.abs_im_le_norm _).trans ((norm_windowFourier_le _ 0 1 _).trans hL1.le)
  have hsin_ge : (1 / 25 : ℝ) ≤ Real.sin (Real.pi / 50) := by
    have hJ := Real.mul_le_sin (by positivity)
      (by linarith [Real.pi_pos] : Real.pi / 50 ≤ Real.pi / 2)
    have : 2 / Real.pi * (Real.pi / 50) = 1 / 25 := by field_simp [Real.pi_ne_zero]; ring
    linarith
  have hα1_le : |α 1| ≤ 25 * (E + 1) := by
    have him := Complex.abs_im_le_norm (weightedFourierSum 2 ![(0 : ℝ), 1] α (1 / 100) -
      windowFourier (fun _ ↦ Complex.I) 0 1 (1 / 100))
    rw [Complex.sub_im, hH1_im] at him
    have hsub := abs_sub_abs_le_abs_sub (-α 1 * Real.sin (Real.pi / 50))
      (windowFourier (fun _ ↦ Complex.I) 0 1 (1 / 100)).im
    rw [abs_mul, abs_neg, abs_of_pos (by linarith : 0 < Real.sin (Real.pi / 50))] at hsub
    have htri : |α 1| * Real.sin (Real.pi / 50) ≤ E + 1 := by linarith [him.trans hE_1]
    have : |α 1| * (1 / 25) ≤ |α 1| * Real.sin (Real.pi / 50) :=
      mul_le_mul_of_nonneg_left hsin_ge (abs_nonneg _)
    linarith
  have hnorm_le : 1 + ∑ j : Fin 2, |α j| ≤ 102 * E := by
    rw [Fin.sum_univ_two]
    have hα0 : |α 0| ≤ |α 0 + α 1| + |α 1| := by
      calc |α 0| = |(α 0 + α 1) - α 1| := by ring_nf
        _ ≤ |α 0 + α 1| + |α 1| := abs_sub _ _
    linarith
  have hE_rhs : E ≤ (1 / 200) * (102 * E) := by
    rcases le_max_iff.mp (le_rfl : E ≤ E) with h | h
    · exact h.trans (h0.trans (mul_le_mul hC_le hnorm_le (by positivity) (by positivity)))
    · exact h.trans (h1.trans (mul_le_mul hC_le hnorm_le (by positivity) (by positivity)))
  linarith

/-! ### Repaired `thm:recovery`: Invertible Sharp Form and Unconditional Form -/

private lemma recovery_bound_of_eq_chebNodes {n : ℕ} (hn : 1 ≤ n) {Ω a b : ℝ} (hΩ : 0 < Ω)
    (hab : a ≤ b) {x : Fin n → ℝ} (hx : ∀ j, x j ∈ Set.Icc a b) (α : Fin n → ℂ)
    {g : ℝ → ℂ} (hg : IntegrableOn g (Set.Icc a b))
    (heq : ∀ k : Fin n, weightedFourierSumComplex n x α (chebFreqNodes n Ω k : ℂ) =
      windowFourier g a b (chebFreqNodes n Ω k))
    {ρ : ℝ} (hρ : 1 < ρ) :
    ∀ ω ∈ Set.Icc (-Ω) Ω,
      ‖weightedFourierSumComplex n x α (ω : ℂ) - windowFourier g a b ω‖ ≤
        (4 / (ρ - 1)) *
          Real.exp (Real.pi / 2 * Ω * (b - a) * (ρ - ρ⁻¹) - ((n - 1 : ℕ) : ℝ) * Real.log ρ) *
          ((∫ t in Set.Icc a b, ‖g t‖) + ∑ j, ‖α j‖) := by
  let m₀ : ℝ := (a + b) / 2
  let F : ℂ → ℂ := fun z ↦
    Complex.exp (2 * Real.pi * Complex.I * ((Ω : ℂ) * z) * (m₀ : ℂ)) *
      (weightedFourierSumComplex n x α ((Ω : ℂ) * z) - windowFourierComplex g a b ((Ω : ℂ) * z))
  let M : ℝ := Real.exp (Real.pi / 2 * Ω * (b - a) * (ρ - ρ⁻¹)) *
    ((∫ t in Set.Icc a b, ‖g t‖) + ∑ j, ‖α j‖)
  have hF_diff : DifferentiableOn ℂ F (Complex.bernsteinEllipse ρ) := by
    refine Differentiable.differentiableOn ?_
    have hH := (differentiable_weightedFourierSumComplex n x α).comp
      (differentiable_id.const_mul (Ω : ℂ))
    have hG := (differentiable_windowFourierComplex hg).comp
      (differentiable_id.const_mul (Ω : ℂ))
    have hexp : Differentiable ℂ
        (fun z : ℂ ↦ Complex.exp (2 * Real.pi * Complex.I * ((Ω : ℂ) * z) * (m₀ : ℂ))) := by
      fun_prop
    exact hexp.mul (hH.sub hG)
  have hF_bound : ∀ z ∈ Complex.bernsteinEllipse ρ, ‖F z‖ ≤ M := by
    intro z hz
    have hmem := (Complex.mem_bernsteinEllipse_iff hρ).mp hz
    have hb_pos : 0 < Complex.bernsteinSemiMinor ρ := Complex.bernsteinSemiMinor_pos hρ
    have him_sq : z.im ^ 2 ≤ Complex.bernsteinSemiMinor ρ ^ 2 := by
      have h1 : (z.im / Complex.bernsteinSemiMinor ρ) ^ 2 ≤ 1 := by
        linarith [sq_nonneg (z.re / Complex.bernsteinSemiMajor ρ)]
      rw [div_pow, div_le_one (sq_pos_of_pos hb_pos)] at h1; exact h1
    have him_le : |z.im| ≤ (ρ - ρ⁻¹) / 2 := by
      rw [← Complex.bernsteinSemiMinor_def]
      exact abs_le.mpr (abs_le_of_sq_le_sq' him_sq hb_pos.le)
    have hΩz_im : |((Ω : ℂ) * z).im| ≤ Ω * ((ρ - ρ⁻¹) / 2) := by
      rw [Complex.mul_im, Complex.ofReal_re, Complex.ofReal_im, zero_mul, add_zero, abs_mul,
        abs_of_pos hΩ]
      exact mul_le_mul_of_nonneg_left him_le hΩ.le
    have harg_le : Real.pi * |((Ω : ℂ) * z).im| * (b - a) ≤
        Real.pi / 2 * Ω * (b - a) * (ρ - ρ⁻¹) := by
      have hba : 0 ≤ b - a := sub_nonneg.mpr hab
      calc Real.pi * |((Ω : ℂ) * z).im| * (b - a)
          ≤ Real.pi * (Ω * ((ρ - ρ⁻¹) / 2)) * (b - a) := by gcongr
        _ = Real.pi / 2 * Ω * (b - a) * (ρ - ρ⁻¹) := by ring
    have htri : ‖F z‖ ≤ ‖Complex.exp (2 * Real.pi * Complex.I * ((Ω : ℂ) * z) * (m₀ : ℂ)) *
        weightedFourierSumComplex n x α ((Ω : ℂ) * z)‖ +
        ‖Complex.exp (2 * Real.pi * Complex.I * ((Ω : ℂ) * z) * (m₀ : ℂ)) *
          windowFourierComplex g a b ((Ω : ℂ) * z)‖ := by
      dsimp only [F]; rw [mul_sub]; exact norm_sub_le _ _
    have hsum_nn : 0 ≤ (∫ t in Set.Icc a b, ‖g t‖) + ∑ j, ‖α j‖ :=
      add_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    calc ‖F z‖
        ≤ Real.exp (Real.pi * |((Ω : ℂ) * z).im| * (b - a)) * (∑ j, ‖α j‖) +
            Real.exp (Real.pi * |((Ω : ℂ) * z).im| * (b - a)) * (∫ t in Set.Icc a b, ‖g t‖) :=
          htri.trans (add_le_add
            (norm_exp_center_mul_weightedFourierSumComplex_le hx α ((Ω : ℂ) * z))
            (norm_exp_center_mul_windowFourierComplex_le hg ((Ω : ℂ) * z)))
      _ = Real.exp (Real.pi * |((Ω : ℂ) * z).im| * (b - a)) *
            ((∫ t in Set.Icc a b, ‖g t‖) + ∑ j, ‖α j‖) := by ring
      _ ≤ M := by dsimp only [M]; gcongr
  have hzero : ∀ j : Fin ((n - 1) + 1),
      F (Polynomial.Chebyshev.chebyshevZeroNode (n - 1) j : ℂ) = 0 := fun j ↦ by
    let k : Fin n := ⟨j.1, by omega⟩
    have hnode : Ω * Polynomial.Chebyshev.chebyshevZeroNode (n - 1) j = chebFreqNodes n Ω k := by
      rw [chebFreqNodes_def, dite_eq_left (by omega : 0 < n)]
    dsimp only [F]; rw [← Complex.ofReal_mul, hnode, ← windowFourier_def, heq k, sub_self, mul_zero]
  intro ω hω
  let t : ℝ := ω / Ω
  have ht : t ∈ Set.Icc (-1 : ℝ) 1 :=
    ⟨(le_div_iff₀ hΩ).mpr (by linarith [hω.1]), (div_le_iff₀ hΩ).mpr (by linarith [hω.2])⟩
  have hbound := norm_sub_chebyshevZeroInterpolant_complex_le hρ hF_diff hF_bound hzero ht
  have hF_norm :
      ‖F (t : ℂ)‖ = ‖weightedFourierSumComplex n x α (ω : ℂ) - windowFourier g a b ω‖ := by
    dsimp only [F]
    rw [show (Ω : ℂ) * (t : ℂ) = (ω : ℂ) by rw [← Complex.ofReal_mul, mul_div_cancel₀ _ hΩ.ne'],
      ← windowFourier_def, norm_mul,
      show 2 * (Real.pi : ℂ) * Complex.I * (ω : ℂ) * (m₀ : ℂ) =
        ((2 * Real.pi * ω * m₀ : ℝ) : ℂ) * Complex.I by push_cast; ring,
      Complex.norm_exp_ofReal_mul_I, one_mul]
  rw [hF_norm] at hbound
  refine hbound.trans_eq ?_
  have hpow_exp : ρ ^ (-((n - 1 : ℕ) : ℤ)) = Real.exp (-((n - 1 : ℕ) : ℝ) * Real.log ρ) := by
    rw [zpow_neg, zpow_natCast, ← Real.rpow_natCast, ← Real.rpow_neg (zero_lt_one.trans hρ).le,
      Real.rpow_def_of_pos (zero_lt_one.trans hρ)]
    ring_nf
  rw [hpow_exp]
  calc 4 * M * Real.exp (-((n - 1 : ℕ) : ℝ) * Real.log ρ) / (ρ - 1)
      = (4 / (ρ - 1)) * (Real.exp (Real.pi / 2 * Ω * (b - a) * (ρ - ρ⁻¹)) *
          Real.exp (-((n - 1 : ℕ) : ℝ) * Real.log ρ)) *
          ((∫ t in Set.Icc a b, ‖g t‖) + ∑ j, ‖α j‖) := by dsimp only [M]; ring
    _ = _ := by rw [← Real.exp_add, neg_mul, ← sub_eq_add_neg]

/-- Sharp repaired window recovery bound for complex windows when the NUFT matrix is invertible. -/
theorem thm_recovery_of_invertible_complex {n : ℕ} (hn : 1 ≤ n) {Ω a b : ℝ} (hΩ : 0 < Ω)
    (hab : a ≤ b) {x : Fin n → ℝ} (hx : ∀ j, x j ∈ Set.Icc a b)
    (hdet : (nuftMatrix n x (chebFreqNodes n Ω)).det ≠ 0) {g : ℝ → ℂ}
    (hg : IntegrableOn g (Set.Icc a b)) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ α : Fin n → ℂ, ∀ ω ∈ Set.Icc (-Ω) Ω,
      ‖weightedFourierSumComplex n x α (ω : ℂ) - windowFourier g a b ω‖ ≤
        (4 / (ρ - 1)) *
          Real.exp (Real.pi / 2 * Ω * (b - a) * (ρ - ρ⁻¹) - ((n - 1 : ℕ) : ℝ) * Real.log ρ) *
          ((∫ t in Set.Icc a b, ‖g t‖) + ∑ j, ‖α j‖) := by
  let Fmat := nuftMatrix n x (chebFreqNodes n Ω)
  have hunit : IsUnit Fmat.det := isUnit_iff_ne_zero.mpr hdet
  let bvec : Fin n → ℂ := fun k ↦ windowFourier g a b (chebFreqNodes n Ω k)
  let α : Fin n → ℂ := Fmat⁻¹.mulVec bvec
  refine ⟨α, recovery_bound_of_eq_chebNodes hn hΩ hab hx α hg (fun k ↦ ?_) hρ⟩
  have hmul : Fmat.mulVec α = bvec := by
    rw [show α = Fmat⁻¹.mulVec bvec from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Fmat hunit, Matrix.one_mulVec]
  simpa [Fmat, bvec, Matrix.mulVec, dotProduct, nuftMatrix_apply,
    weightedFourierSumComplex_def, mul_comm] using congr_fun hmul k

/-- Sharp repaired window recovery bound for real windows when the NUFT matrix is invertible,
yielding real weights $\alpha \in \mathbb{R}^n$ by conjugate symmetry. -/
theorem thm_recovery_of_invertible_real {n : ℕ} (hn : 1 ≤ n) {Ω a b : ℝ} (hΩ : 0 < Ω)
    (hab : a ≤ b) {x : Fin n → ℝ} (hx : ∀ j, x j ∈ Set.Icc a b)
    (hdet : (nuftMatrix n x (chebFreqNodes n Ω)).det ≠ 0) {g : ℝ → ℝ}
    (hg : IntegrableOn g (Set.Icc a b)) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ α : Fin n → ℝ, ∀ ω ∈ Set.Icc (-Ω) Ω,
      ‖weightedFourierSum n x α ω - windowFourier (fun t ↦ (g t : ℂ)) a b ω‖ ≤
        (4 / (ρ - 1)) *
          Real.exp (Real.pi / 2 * Ω * (b - a) * (ρ - ρ⁻¹) - ((n - 1 : ℕ) : ℝ) * Real.log ρ) *
          ((∫ t in Set.Icc a b, |g t|) + ∑ j, |α j|) := by
  let Fmat := nuftMatrix n x (chebFreqNodes n Ω)
  have hunit : IsUnit Fmat.det := isUnit_iff_ne_zero.mpr hdet
  let bvec : Fin n → ℂ := fun k ↦ windowFourier (fun t ↦ (g t : ℂ)) a b (chebFreqNodes n Ω k)
  let αC : Fin n → ℂ := Fmat⁻¹.mulVec bvec
  have hmul : Fmat.mulVec αC = bvec := by
    rw [show αC = Fmat⁻¹.mulVec bvec from rfl, Matrix.mulVec_mulVec,
      Matrix.mul_nonsing_inv Fmat hunit, Matrix.one_mulVec]
  let αConj : Fin n → ℂ := fun j ↦ starRingEnd ℂ (αC j)
  have hconj_mul : Fmat.mulVec αConj = bvec := by
    ext k
    have hk_rev := congr_arg (starRingEnd ℂ) (congr_fun hmul (Fin.rev k))
    have hb_conj : starRingEnd ℂ (bvec (Fin.rev k)) = bvec k := by
      dsimp only [bvec]; rw [chebFreqNodes_rev]
      simpa using windowFourier_conj_neg_of_real g a b (-chebFreqNodes n Ω k)
    have hF_conj : ∀ j : Fin n, starRingEnd ℂ (Fmat (Fin.rev k) j) = Fmat k j := fun j ↦ by
      dsimp only [Fmat]
      rw [nuftMatrix_apply, nuftMatrix_apply, chebFreqNodes_rev, ← Complex.exp_conj]
      congr 1; simp only [map_mul, map_neg, map_ofNat, Complex.conj_ofReal, Complex.conj_I]
      push_cast; ring
    have hrow : (Fmat.mulVec αConj) k = starRingEnd ℂ ((Fmat.mulVec αC) (Fin.rev k)) := by
      simp only [Matrix.mulVec, dotProduct, map_sum, map_mul, αConj]
      exact Finset.sum_congr rfl fun j _ ↦ by rw [hF_conj j]
    rw [hrow, hk_rev, hb_conj]
  have hα_real : ∀ j : Fin n, (αC j).im = 0 := fun j ↦ by
    have heq : αConj = αC := by
      calc αConj = (Fmat⁻¹ * Fmat).mulVec αConj := by
            rw [Matrix.nonsing_inv_mul Fmat hunit, Matrix.one_mulVec]
        _ = Fmat⁻¹.mulVec (Fmat.mulVec αConj) := (Matrix.mulVec_mulVec _ _ _).symm
        _ = αC := by rw [hconj_mul]
    exact Complex.conj_eq_iff_im.mp (congr_fun heq j)
  let α : Fin n → ℝ := fun j ↦ (αC j).re
  have hαC_eq : ∀ j, (α j : ℂ) = αC j := fun j ↦ Complex.ext rfl (hα_real j).symm
  have heq : ∀ k : Fin n,
      weightedFourierSumComplex n x (fun j ↦ (α j : ℂ)) (chebFreqNodes n Ω k : ℂ) =
        windowFourier (fun t ↦ (g t : ℂ)) a b (chebFreqNodes n Ω k) := fun k ↦ by
    simp only [hαC_eq]
    simpa [Fmat, bvec, Matrix.mulVec, dotProduct, nuftMatrix_apply,
      weightedFourierSumComplex_def, mul_comm] using congr_fun hmul k
  have hgC : IntegrableOn (fun t ↦ (g t : ℂ)) (Set.Icc a b) := hg.ofReal
  have hbound := recovery_bound_of_eq_chebNodes hn hΩ hab hx (fun j ↦ (α j : ℂ)) hgC heq hρ
  refine ⟨α, fun ω hω ↦ ?_⟩
  have hω' := hbound ω hω
  simp only [Complex.norm_real, Real.norm_eq_abs] at hω'
  rwa [weightedFourierSum_def, ← weightedFourierSumComplex_def]

private lemma det_nuftMatrix_perturbed_ne_zero {n : ℕ} (hn : 2 ≤ n) {Ω a b : ℝ} (hΩ : 0 < Ω)
    (hab : a < b) :
    let δ : ℝ := min ((b - a) / 2) (1 / (4 * Ω))
    let y : Fin n → ℝ := fun j ↦ a + ((j : ℝ) / ((n - 1 : ℕ) : ℝ)) * δ
    (∀ j, y j ∈ Set.Icc a b) ∧ (nuftMatrix n y (chebFreqNodes n Ω)).det ≠ 0 := by
  intro δ y
  have hδ_pos : 0 < δ := lt_min (half_pos (sub_pos.mpr hab)) (by positivity)
  have hδ_le : δ ≤ b - a := (min_le_left _ _).trans (half_le_self (sub_pos.mpr hab).le)
  have hδ_freq : δ ≤ 1 / (4 * Ω) := min_le_right _ _
  have hn1_pos : (0 : ℝ) < ((n - 1 : ℕ) : ℝ) := Nat.cast_pos.mpr (by omega)
  refine ⟨fun j ↦ ?_, ?_⟩
  · have hj1 : (j : ℝ) / ((n - 1 : ℕ) : ℝ) ≤ 1 :=
      (div_le_one hn1_pos).mpr (by exact_mod_cast Nat.le_sub_one_of_lt j.isLt)
    dsimp only [y]
    exact ⟨by nlinarith [show 0 ≤ (j : ℝ) / ((n - 1 : ℕ) : ℝ) by positivity], by nlinarith⟩
  let ω := chebFreqNodes n Ω
  let d : Fin n → ℂ := fun k ↦ Complex.exp (-2 * Real.pi * Complex.I * (ω k : ℂ) * (a : ℂ))
  let v : Fin n → ℂ := fun k ↦
    Complex.exp (-2 * Real.pi * Complex.I * (ω k : ℂ) * ((δ / ((n - 1 : ℕ) : ℝ) : ℝ) : ℂ))
  have hmat : nuftMatrix n y ω = Matrix.diagonal d * Matrix.vandermonde v := by
    ext k j
    simp only [nuftMatrix_apply, Matrix.mul_apply, Matrix.diagonal_apply, Matrix.vandermonde_apply,
      ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ, ↓reduceIte, d, v]
    rw [← Complex.exp_nat_mul, ← Complex.exp_add]
    congr 1; dsimp only [y]; push_cast; ring
  have hω_inj : Function.Injective ω := by
    intro k₁ k₂ heq
    have hcos : Real.cos (((2 * (k₁ : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n : ℝ))) =
        Real.cos (((2 * (k₂ : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n : ℝ))) :=
      mul_left_cancel₀ hΩ.ne' ((chebFreqNodes_eq (by omega) Ω k₁).symm.trans
        (heq.trans (chebFreqNodes_eq (by omega) Ω k₂)))
    have hin : ∀ k : Fin n,
        (((2 * (k : ℕ) + 1 : ℝ) * Real.pi) / (2 * (n : ℝ))) ∈ Set.Icc (0 : ℝ) Real.pi := fun k ↦ by
      refine ⟨by positivity, (div_le_iff₀ (by positivity)).mpr ?_⟩
      have hk_le : (k : ℝ) ≤ (n : ℝ) - 1 := by
        have h1 : (k : ℕ) ≤ n - 1 := Nat.le_sub_one_of_lt k.isLt
        have h2 : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
          rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
        exact ((Nat.cast_le (α := ℝ)).mpr h1).trans_eq h2
      nlinarith [Real.pi_pos]
    have harg := Real.injOn_cos (hin k₁) (hin k₂) hcos
    have hn0 : (2 * (n : ℝ)) ≠ 0 := by positivity
    field_simp [hn0] at harg
    exact Fin.ext (Nat.cast_injective (by linarith : (k₁ : ℝ) = (k₂ : ℝ)))
  have hv_inj : Function.Injective v := by
    intro k₁ k₂ hv
    dsimp only [v] at hv
    rw [Complex.exp_eq_exp_iff_exists_int] at hv
    obtain ⟨m, hm⟩ := hv
    have hm_zero : m = 0 := by
      by_contra hm0
      have h2piI : (2 * Real.pi * Complex.I : ℂ) ≠ 0 :=
        mul_ne_zero (mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero))
          Complex.I_ne_zero
      have hdiff_C : ((-((ω k₁ - ω k₂) * (δ / ((n - 1 : ℕ) : ℝ))) : ℝ) : ℂ) = (m : ℂ) := by
        apply mul_left_cancel₀ h2piI
        simp only [Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_sub, Complex.ofReal_div,
          Complex.ofReal_natCast] at hm ⊢
        linear_combination hm
      have hdiff_R := Complex.ofReal_injective hdiff_C
      have h1 : |ω k₁ - ω k₂| ≤ 2 * Ω := abs_le.mpr
        ⟨by linarith [(chebFreqNodes_mem_Icc hΩ.le k₁).1, (chebFreqNodes_mem_Icc hΩ.le k₂).2],
         by linarith [(chebFreqNodes_mem_Icc hΩ.le k₁).2, (chebFreqNodes_mem_Icc hΩ.le k₂).1]⟩
      have hn1_ge : (1 : ℝ) ≤ ((n - 1 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1 ≤ n - 1)
      have h2 : |(m : ℝ)| ≤ 1 / 2 := by
        rw [← hdiff_R, abs_neg, abs_mul, abs_div, abs_of_pos hδ_pos, abs_of_pos hn1_pos]
        calc |ω k₁ - ω k₂| * (δ / ((n - 1 : ℕ) : ℝ))
            ≤ (2 * Ω) * ((1 / (4 * Ω)) / 1) := by gcongr
          _ = 1 / 2 := by field_simp [hΩ.ne']; norm_num
      have hm_ge : (1 : ℝ) ≤ |(m : ℝ)| := by exact_mod_cast Int.one_le_abs hm0
      linarith
    have hzero_arg : -2 * Real.pi * Complex.I * (ω k₁ : ℂ) * ((δ / ((n - 1 : ℕ) : ℝ) : ℝ) : ℂ) =
        -2 * Real.pi * Complex.I * (ω k₂ : ℂ) * ((δ / ((n - 1 : ℕ) : ℝ) : ℝ) : ℂ) := by
      rw [hm, hm_zero, Int.cast_zero, zero_mul, add_zero]
    have hcoeff_ne : (-2 * Real.pi * Complex.I * ((δ / ((n - 1 : ℕ) : ℝ) : ℝ) : ℂ)) ≠ 0 :=
      mul_ne_zero (mul_ne_zero (mul_ne_zero (neg_ne_zero.mpr two_ne_zero)
        (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)) Complex.I_ne_zero)
        (Complex.ofReal_ne_zero.mpr (div_pos hδ_pos hn1_pos).ne')
    exact hω_inj (Complex.ofReal_injective (mul_right_cancel₀ hcoeff_ne
      (by linear_combination hzero_arg)))
  rw [hmat, Matrix.det_mul, Matrix.det_diagonal]
  exact mul_ne_zero (Finset.prod_ne_zero_iff.mpr fun k _ ↦ Complex.exp_ne_zero _)
    (Matrix.det_vandermonde_ne_zero_iff.mpr hv_inj)

private lemma exists_seq_tendsto_zero_det_ne_zero {n : ℕ} (hn : 2 ≤ n) {Ω a b : ℝ} (hΩ : 0 < Ω)
    (hab : a < b) (x : Fin n → ℝ) :
    let δ : ℝ := min ((b - a) / 2) (1 / (4 * Ω))
    let y : Fin n → ℝ := fun j ↦ a + ((j : ℝ) / ((n - 1 : ℕ) : ℝ)) * δ
    ∃ t : ℕ → ℝ, (∀ m, t m ∈ Set.Ioo (0 : ℝ) 1) ∧ Tendsto t atTop (𝓝 0) ∧
      ∀ m, (nuftMatrix n (fun j ↦ (1 - t m) * x j + t m * y j) (chebFreqNodes n Ω)).det ≠ 0 := by
  intro δ y
  obtain ⟨_, hdet_y⟩ := det_nuftMatrix_perturbed_ne_zero hn hΩ hab
  let D : ℂ → ℂ := fun z ↦ (Matrix.of fun k j : Fin n ↦ Complex.exp (-2 * Real.pi * Complex.I *
    (chebFreqNodes n Ω k : ℂ) * ((1 - z) * (x j : ℂ) + z * (y j : ℂ)))).det
  have hD_diff : Differentiable ℂ D := by
    dsimp only [D]
    simp_rw [Matrix.det_apply, Matrix.of_apply]
    refine Differentiable.fun_sum fun σ _ ↦ ?_
    suffices ∀ s : Finset (Fin n), Differentiable ℂ (fun z : ℂ ↦ ∏ k ∈ s,
        Complex.exp (-2 * Real.pi * Complex.I * (chebFreqNodes n Ω (σ k) : ℂ) *
          ((1 - z) * (x k : ℂ) + z * (y k : ℂ)))) from
      (this Finset.univ).const_smul _
    intro s
    induction s using Finset.induction_on with
    | empty => simp [differentiable_const]
    | insert a s ha ih =>
      simp_rw [Finset.prod_insert ha]
      have hterm : Differentiable ℂ (fun z : ℂ ↦
          Complex.exp (-2 * Real.pi * Complex.I * (chebFreqNodes n Ω (σ a) : ℂ) *
            ((1 - z) * (x a : ℂ) + z * (y a : ℂ)))) := by fun_prop
      exact hterm.mul ih
  have hD_ana : AnalyticOnNhd ℂ D Set.univ := hD_diff.differentiableOn.analyticOnNhd isOpen_univ
  have hD1 : D 1 ≠ 0 := by
    have hy_det : (nuftMatrix n y (chebFreqNodes n Ω)).det ≠ 0 := hdet_y
    convert hy_det using 2
    ext k j; simp [nuftMatrix_apply]
  have hnot_ev : ¬ ∀ᶠ z in 𝓝 (0 : ℂ), D z = 0 := fun h0 ↦ hD1 <|
    hD_ana.eqOn_zero_of_preconnected_of_frequently_eq_zero isPreconnected_univ (Set.mem_univ 0)
      (h0.filter_mono nhdsWithin_le_nhds).frequently (Set.mem_univ 1)
  have hev_ne : ∀ᶠ z in 𝓝[≠] (0 : ℂ), D z ≠ 0 :=
    (hD_ana 0 (Set.mem_univ 0)).eventually_eq_zero_or_eventually_ne_zero.resolve_left hnot_ev
  change {z : ℂ | D z ≠ 0} ∈ 𝓝[{0}ᶜ] (0 : ℂ) at hev_ne
  rw [Metric.mem_nhdsWithin_iff] at hev_ne
  obtain ⟨r, hr, hr_ball⟩ := hev_ne
  let δ₀ : ℝ := min (r / 2) (1 / 2)
  have hδ₀ : 0 < δ₀ := lt_min (half_pos hr) (by norm_num)
  refine ⟨fun m ↦ δ₀ / ((m : ℝ) + 1), ?_, ?_, ?_⟩
  · intro m
    have hm1 : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) m]
    exact ⟨div_pos hδ₀ (by positivity),
      (div_le_self hδ₀.le hm1).trans_lt ((min_le_right _ _).trans_lt (by norm_num))⟩
  · simpa using tendsto_const_nhds.div_atTop
      (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  · intro m
    let tm : ℝ := δ₀ / ((m : ℝ) + 1)
    have htm_pos : 0 < tm := div_pos hδ₀ (by positivity)
    have hmem : (tm : ℂ) ∈ Metric.ball (0 : ℂ) r := by
      rw [Metric.mem_ball, dist_zero_right, Complex.norm_real, Real.norm_eq_abs, abs_of_pos htm_pos]
      exact (div_le_self hδ₀.le (by linarith [Nat.cast_nonneg (α := ℝ) m])).trans_lt
        ((min_le_left _ _).trans_lt (half_lt_self hr))
    have hD_eq : D (tm : ℂ) =
        (nuftMatrix n (fun j ↦ (1 - tm) * x j + tm * y j) (chebFreqNodes n Ω)).det := by
      dsimp only [D]; congr 1; ext k j; simp [nuftMatrix_apply]
    rw [← hD_eq]
    exact hr_ball ⟨hmem, Complex.ofReal_ne_zero.mpr htm_pos.ne'⟩

private lemma recovery_limit_of_perturbed {n : ℕ} {Ω a b ρ : ℝ} (hΩ : 0 < Ω) (hab : a < b)
    (hρ : 1 < ρ) {x : Fin n → ℝ} {g : ℝ → ℂ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (toC : E →ₗ[ℝ] (Fin n → ℂ))
    (hnorm_dom : ∀ v : E, ‖v‖ ≤ ∑ j : Fin n, ‖toC v j‖)
    {t : ℕ → ℝ} (ht_lim : Tendsto t atTop (𝓝 0)) {y : Fin n → ℝ} (αm : ℕ → E)
    (hbound : ∀ m : ℕ, ∀ ω ∈ Set.Icc (-Ω) Ω,
      ‖weightedFourierSumComplex n (fun j ↦ (1 - t m) * x j + t m * y j) (toC (αm m)) (ω : ℂ) -
        windowFourier g a b ω‖ ≤
        (4 / (ρ - 1)) *
          Real.exp (Real.pi / 2 * Ω * (b - a) * (ρ - ρ⁻¹) - ((n - 1 : ℕ) : ℝ) * Real.log ρ) *
          ((∫ s in Set.Icc a b, ‖g s‖) + ∑ j : Fin n, ‖toC (αm m) j‖)) :
    ∃ α : E, ∀ ω ∈ Set.Icc (-Ω) Ω,
      ‖weightedFourierSumComplex n x (toC α) (ω : ℂ) - windowFourier g a b ω‖ ≤
        (4 / (ρ - 1)) *
          Real.exp (Real.pi / 2 * Ω * (b - a) * (ρ + ρ⁻¹) - ((n - 1 : ℕ) : ℝ) * Real.log ρ) *
          ((∫ s in Set.Icc a b, ‖g s‖) + ∑ j : Fin n, ‖toC α j‖) := by
  let L1g : ℝ := ∫ s in Set.Icc a b, ‖g s‖
  let C_sharp : ℝ := (4 / (ρ - 1)) *
    Real.exp (Real.pi / 2 * Ω * (b - a) * (ρ - ρ⁻¹) - ((n - 1 : ℕ) : ℝ) * Real.log ρ)
  let C_paper : ℝ := (4 / (ρ - 1)) *
    Real.exp (Real.pi / 2 * Ω * (b - a) * (ρ + ρ⁻¹) - ((n - 1 : ℕ) : ℝ) * Real.log ρ)
  have hC_lt : C_sharp < C_paper := by
    have hinv_pos : 0 < ρ⁻¹ := inv_pos.mpr (zero_lt_one.trans hρ)
    have hcoeff_pos : 0 < Real.pi / 2 * Ω * (b - a) := by
      have := sub_pos.mpr hab; positivity [Real.pi_pos]
    dsimp only [C_sharp, C_paper]; gcongr; linarith
  let norm1 : E → ℝ := fun v ↦ ∑ j : Fin n, ‖toC v j‖
  have htoC_cont : Continuous toC := toC.continuous_of_finiteDimensional
  have hnorm1_cont : Continuous norm1 := by dsimp only [norm1]; fun_prop
  have hH_cont : ∀ ω : ℝ, Continuous (fun p : ℝ × E ↦
      weightedFourierSumComplex n (fun j ↦ (1 - p.1) * x j + p.1 * y j) (toC p.2) (ω : ℂ)) :=
      fun ω ↦ by
    simp_rw [weightedFourierSumComplex_def]; fun_prop
  by_cases hbdd : ∃ B : ℝ, ∀ M : ℕ, ∃ m ≥ M, norm1 (αm m) ≤ B
  · obtain ⟨B, hB⟩ := hbdd
    have hfreq : ∃ᶠ m in atTop, αm m ∈ Metric.closedBall (0 : E) B := by
      rw [Filter.frequently_atTop]
      intro M; obtain ⟨m, hm, hmB⟩ := hB M
      exact ⟨m, hm, Metric.mem_closedBall.mpr
        (by rw [dist_zero_right]; exact (hnorm_dom _).trans hmB)⟩
    obtain ⟨α, -, φ, hφ_mono, hφ_lim⟩ :=
      tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall hfreq
    refine ⟨α, fun ω hω ↦ ?_⟩
    have h_lhs : Tendsto (fun k ↦ ‖weightedFourierSumComplex n
        (fun j ↦ (1 - t (φ k)) * x j + t (φ k) * y j) (toC (αm (φ k))) (ω : ℂ) -
        windowFourier g a b ω‖) atTop
        (𝓝 ‖weightedFourierSumComplex n x (toC α) (ω : ℂ) - windowFourier g a b ω‖) := by
      have hsub := ((hH_cont ω).tendsto (0, α)).comp
        ((ht_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds hφ_lim)
      rw [show weightedFourierSumComplex n (fun j ↦ (1 - 0) * x j + 0 * y j) (toC α) (ω : ℂ) =
        weightedFourierSumComplex n x (toC α) (ω : ℂ) by simp] at hsub
      exact (hsub.sub_const _).norm
    have h_rhs : Tendsto (fun k ↦ C_sharp * (L1g + norm1 (αm (φ k)))) atTop
        (𝓝 (C_sharp * (L1g + norm1 α))) :=
      tendsto_const_nhds.mul (tendsto_const_nhds.add ((hnorm1_cont.tendsto α).comp hφ_lim))
    exact (le_of_tendsto_of_tendsto h_lhs h_rhs (.of_forall fun k ↦ hbound (φ k) ω hω)).trans
      (mul_le_mul_of_nonneg_right hC_lt.le (add_nonneg (setIntegral_nonneg measurableSet_Icc
        fun _ _ ↦ norm_nonneg _) (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)))
  · push Not at hbdd
    have hnorm_atTop : Tendsto (fun m ↦ norm1 (αm m)) atTop atTop :=
      Filter.tendsto_atTop_atTop.mpr fun B ↦ by
        obtain ⟨M, hM⟩ := hbdd B; exact ⟨M, fun m hm ↦ (hM m hm).le⟩
    have hev_pos : ∀ᶠ m in atTop, 0 < norm1 (αm m) := hnorm_atTop (Ioi_mem_atTop 0)
    let βm : ℕ → E := fun m ↦ (norm1 (αm m))⁻¹ • αm m
    have hβ_norm : ∀ᶠ m in atTop, norm1 (βm m) = 1 := by
      filter_upwards [hev_pos] with m hm
      have hterm : ∀ j : Fin n, ‖toC (βm m) j‖ = (norm1 (αm m))⁻¹ * ‖toC (αm m) j‖ := fun j ↦ by
        dsimp only [βm]
        rw [map_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos (inv_pos.mpr hm)]
      dsimp only [norm1]
      simp_rw [hterm, ← Finset.mul_sum]
      exact inv_mul_cancel₀ hm.ne'
    have hfreq : ∃ᶠ m in atTop, βm m ∈ Metric.closedBall (0 : E) 1 :=
      hβ_norm.frequently.mono fun m hm ↦ by
        rw [Metric.mem_closedBall, dist_zero_right]; exact (hnorm_dom (βm m)).trans hm.le
    obtain ⟨β, -, φ, hφ_mono, hφ_lim⟩ :=
      tendsto_subseq_of_frequently_bounded Metric.isBounded_closedBall hfreq
    have hβ_one : norm1 β = 1 := tendsto_nhds_unique
      ((hnorm1_cont.tendsto β).comp hφ_lim)
      (tendsto_const_nhds.congr'
        ((hφ_mono.tendsto_atTop.eventually hβ_norm).mono fun _ h ↦ h.symm))
    have hβ_bound : ∀ ω ∈ Set.Icc (-Ω) Ω,
        ‖weightedFourierSumComplex n x (toC β) (ω : ℂ)‖ ≤ C_sharp := fun ω hω ↦ by
      have hinv_zero : Tendsto (fun k ↦ (norm1 (αm (φ k)))⁻¹) atTop (𝓝 0) :=
        tendsto_inv_atTop_zero.comp (hnorm_atTop.comp hφ_mono.tendsto_atTop)
      have h_lhs : Tendsto (fun k ↦
          ‖weightedFourierSumComplex n (fun j ↦ (1 - t (φ k)) * x j + t (φ k) * y j)
              (toC (βm (φ k))) (ω : ℂ) -
            ((norm1 (αm (φ k)))⁻¹ : ℂ) * windowFourier g a b ω‖) atTop
          (𝓝 ‖weightedFourierSumComplex n x (toC β) (ω : ℂ)‖) := by
        have hH := ((hH_cont ω).tendsto (0, β)).comp
          ((ht_lim.comp hφ_mono.tendsto_atTop).prodMk_nhds hφ_lim)
        rw [show weightedFourierSumComplex n (fun j ↦ (1 - 0) * x j + 0 * y j) (toC β)
            (ω : ℂ) = weightedFourierSumComplex n x (toC β) (ω : ℂ) by simp] at hH
        have hG : Tendsto (fun k ↦ ((norm1 (αm (φ k)))⁻¹ : ℂ) * windowFourier g a b ω) atTop
            (𝓝 0) := by
          simpa using ((Complex.continuous_ofReal.tendsto 0).comp hinv_zero).mul_const
            (windowFourier g a b ω)
        simpa using (hH.sub hG).norm
      have h_rhs : Tendsto (fun k ↦ C_sharp * ((norm1 (αm (φ k)))⁻¹ * L1g + 1)) atTop
          (𝓝 C_sharp) := by
        simpa using (tendsto_const_nhds (x := C_sharp)).mul
          ((hinv_zero.mul_const L1g).add (tendsto_const_nhds (x := (1 : ℝ))))
      refine le_of_tendsto_of_tendsto h_lhs h_rhs ?_
      filter_upwards [hφ_mono.tendsto_atTop.eventually hev_pos] with k hk_pos
      have hdiv : weightedFourierSumComplex n (fun j ↦ (1 - t (φ k)) * x j + t (φ k) * y j)
            (toC (βm (φ k))) (ω : ℂ) -
            ((norm1 (αm (φ k)))⁻¹ : ℂ) * windowFourier g a b ω =
          ((norm1 (αm (φ k)))⁻¹ : ℂ) * (weightedFourierSumComplex n
            (fun j ↦ (1 - t (φ k)) * x j + t (φ k) * y j) (toC (αm (φ k))) (ω : ℂ) -
            windowFourier g a b ω) := by
        simp only [βm, map_smul, weightedFourierSumComplex_def, Pi.smul_apply, Complex.real_smul,
          Finset.mul_sum, mul_sub, Complex.ofReal_inv]
        congr 1; exact Finset.sum_congr rfl fun j _ ↦ by ring
      rw [hdiv, norm_mul, norm_inv, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hk_pos]
      calc (norm1 (αm (φ k)))⁻¹ * ‖weightedFourierSumComplex n
              (fun j ↦ (1 - t (φ k)) * x j + t (φ k) * y j) (toC (αm (φ k))) (ω : ℂ) -
              windowFourier g a b ω‖
          ≤ (norm1 (αm (φ k)))⁻¹ * (C_sharp * (L1g + norm1 (αm (φ k)))) :=
            mul_le_mul_of_nonneg_left (hbound (φ k) ω hω) (inv_pos.mpr hk_pos).le
        _ = C_sharp * ((norm1 (αm (φ k)))⁻¹ * L1g + 1) := by field_simp [hk_pos.ne']
    have hL1g_nn : 0 ≤ L1g := setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _
    let s : ℝ := (|1 - C_paper| * L1g + 1) / (C_paper - C_sharp)
    have hs_pos : 0 < s := div_pos (by positivity) (sub_pos.mpr hC_lt)
    refine ⟨s • β, fun ω hω ↦ ?_⟩
    have hsmul_H : weightedFourierSumComplex n x (toC (s • β)) (ω : ℂ) =
        (s : ℂ) * weightedFourierSumComplex n x (toC β) (ω : ℂ) := by
      simp only [map_smul, weightedFourierSumComplex_def, Pi.smul_apply, Complex.real_smul,
        Finset.mul_sum]
      exact Finset.sum_congr rfl fun j _ ↦ by ring
    have hsmul_norm : ∑ j : Fin n, ‖toC (s • β) j‖ = s := by
      have : norm1 (s • β) = s := by
        dsimp only [norm1]
        simp_rw [map_smul, Pi.smul_apply, norm_smul, Real.norm_eq_abs, abs_of_pos hs_pos,
          ← Finset.mul_sum]
        rw [show ∑ j : Fin n, ‖toC β j‖ = norm1 β from rfl, hβ_one, mul_one]
      exact this
    have hs_ineq : s * C_sharp + L1g ≤ C_paper * (L1g + s) := by
      have hmul : s * (C_paper - C_sharp) = |1 - C_paper| * L1g + 1 :=
        div_mul_cancel₀ _ (sub_ne_zero.mpr hC_lt.ne')
      have h1 : (1 - C_paper) * L1g ≤ |1 - C_paper| * L1g + 1 := by
        nlinarith [le_abs_self (1 - C_paper)]
      linarith
    calc ‖weightedFourierSumComplex n x (toC (s • β)) (ω : ℂ) - windowFourier g a b ω‖
        ≤ ‖(s : ℂ) * weightedFourierSumComplex n x (toC β) (ω : ℂ)‖ +
            ‖windowFourier g a b ω‖ := by rw [hsmul_H]; exact norm_sub_le _ _
      _ ≤ s * C_sharp + L1g := by
          rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, abs_of_pos hs_pos]
          exact add_le_add (mul_le_mul_of_nonneg_left (hβ_bound ω hω) hs_pos.le)
            (norm_windowFourier_le g a b ω)
      _ ≤ C_paper * (L1g + ∑ j : Fin n, ‖toC (s • β) j‖) := by rw [hsmul_norm]; exact hs_ineq

private lemma thm_recovery_repaired_aux {n : ℕ} (hn : 1 ≤ n) {Ω a b ρ : ℝ} (hΩ : 0 < Ω)
    (hab : a ≤ b) (hρ : 1 < ρ) {x : Fin n → ℝ} (hx_mono : StrictMono x)
    (hx : ∀ j, x j ∈ Set.Icc a b) {g : ℝ → ℂ}
    {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    (toC : E →ₗ[ℝ] (Fin n → ℂ))
    (hnorm_dom : ∀ v : E, ‖v‖ ≤ ∑ j : Fin n, ‖toC v j‖)
    (solve : ∀ {y : Fin n → ℝ}, (∀ j, y j ∈ Set.Icc a b) →
      (nuftMatrix n y (chebFreqNodes n Ω)).det ≠ 0 → ∃ α : E, ∀ ω ∈ Set.Icc (-Ω) Ω,
        ‖weightedFourierSumComplex n y (toC α) (ω : ℂ) - windowFourier g a b ω‖ ≤
          (4 / (ρ - 1)) *
            Real.exp (Real.pi / 2 * Ω * (b - a) * (ρ - ρ⁻¹) - ((n - 1 : ℕ) : ℝ) * Real.log ρ) *
            ((∫ s in Set.Icc a b, ‖g s‖) + ∑ j : Fin n, ‖toC α j‖)) :
    ∃ α : E, ∀ ω ∈ Set.Icc (-Ω) Ω,
      ‖weightedFourierSumComplex n x (toC α) (ω : ℂ) - windowFourier g a b ω‖ ≤
        (4 / (ρ - 1)) *
          Real.exp (Real.pi / 2 * Ω * (b - a) * (ρ + ρ⁻¹) - ((n - 1 : ℕ) : ℝ) * Real.log ρ) *
          ((∫ s in Set.Icc a b, ‖g s‖) + ∑ j : Fin n, ‖toC α j‖) := by
  rcases eq_or_lt_of_le hn with rfl | hn2
  · have hdet : (nuftMatrix 1 x (chebFreqNodes 1 Ω)).det ≠ 0 := by
      rw [Matrix.det_unique, nuftMatrix_apply]; exact Complex.exp_ne_zero _
    obtain ⟨α, hα⟩ := solve hx hdet
    refine ⟨α, fun ω hω ↦ (hα ω hω).trans ?_⟩
    have hinv_pos : 0 < ρ⁻¹ := inv_pos.mpr (zero_lt_one.trans hρ)
    have hcoeff : 0 ≤ Real.pi / 2 * Ω * (b - a) := by
      have := sub_nonneg.mpr hab; positivity [Real.pi_pos]
    have hrhs_nn : 0 ≤ (∫ s in Set.Icc a b, ‖g s‖) + ∑ j : Fin 1, ‖toC α j‖ :=
      add_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _)
        (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)
    have h4_pos : 0 ≤ 4 / (ρ - 1) := div_nonneg (by norm_num) (sub_nonneg.mpr hρ.le)
    gcongr; linarith
  · have hab_lt : a < b :=
      (hx ⟨0, by omega⟩).1.trans_lt ((hx_mono (Fin.mk_lt_mk.mpr (by omega : 0 < 1))).trans_le
        (hx ⟨1, by omega⟩).2)
    let δ : ℝ := min ((b - a) / 2) (1 / (4 * Ω))
    let y : Fin n → ℝ := fun j ↦ a + ((j : ℝ) / ((n - 1 : ℕ) : ℝ)) * δ
    obtain ⟨hy_mem, _⟩ := det_nuftMatrix_perturbed_ne_zero hn2 hΩ hab_lt
    obtain ⟨t, ht_Ioo, ht_lim, hdet_t⟩ := exists_seq_tendsto_zero_det_ne_zero hn2 hΩ hab_lt x
    have hxm_mem : ∀ m j, (1 - t m) * x j + t m * y j ∈ Set.Icc a b := fun m j ↦ by
      have ht0 : 0 ≤ t m := (ht_Ioo m).1.le
      have ht1 : 0 ≤ 1 - t m := sub_nonneg.mpr (ht_Ioo m).2.le
      exact ⟨by nlinarith [(hx j).1, (hy_mem j).1], by nlinarith [(hx j).2, (hy_mem j).2]⟩
    choose αm hαm_bound using fun m ↦ solve (hxm_mem m) (hdet_t m)
    exact recovery_limit_of_perturbed hΩ hab_lt hρ toC hnorm_dom ht_lim αm hαm_bound

/-- Unconditional repaired window recovery bound for real windows (requiring only `StrictMono x`
and $x_j \in [a, b]$, without assuming NUFT matrix invertibility). -/
theorem thm_recovery_repaired {n : ℕ} (hn : 1 ≤ n) {Ω a b : ℝ} (hΩ : 0 < Ω) (hab : a ≤ b)
    {x : Fin n → ℝ} (hx_mono : StrictMono x) (hx : ∀ j, x j ∈ Set.Icc a b)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Icc a b)) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ α : Fin n → ℝ, ∀ ω ∈ Set.Icc (-Ω) Ω,
      ‖weightedFourierSum n x α ω - windowFourier (fun t ↦ (g t : ℂ)) a b ω‖ ≤
        (4 / (ρ - 1)) *
          Real.exp (Real.pi / 2 * Ω * (b - a) * (ρ + ρ⁻¹) - ((n - 1 : ℕ) : ℝ) * Real.log ρ) *
          ((∫ t in Set.Icc a b, |g t|) + ∑ j, |α j|) := by
  let toC : (Fin n → ℝ) →ₗ[ℝ] (Fin n → ℂ) :=
    { toFun := fun α j ↦ (α j : ℂ)
      map_add' := fun u v ↦ by ext j; simp
      map_smul' := fun r u ↦ by ext j; simp }
  have hnorm_dom : ∀ v : Fin n → ℝ, ‖v‖ ≤ ∑ j : Fin n, ‖toC v j‖ := fun v ↦
    (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr fun j ↦ by
      simpa [toC, Real.norm_eq_abs] using
        Finset.single_le_sum (f := fun i : Fin n ↦ |v i|) (fun _ _ ↦ abs_nonneg _)
          (Finset.mem_univ j)
  obtain ⟨α, hα⟩ := thm_recovery_repaired_aux (g := fun t ↦ (g t : ℂ))
    hn hΩ hab hρ hx_mono hx toC hnorm_dom
    fun {y} hy hdet ↦ by
      obtain ⟨α, hα⟩ := thm_recovery_of_invertible_real hn hΩ hab hy hdet hg hρ
      refine ⟨α, fun ω hω ↦ ?_⟩
      have hm := hα ω hω
      rw [weightedFourierSum_def] at hm
      simpa [toC, weightedFourierSumComplex_def, Complex.norm_real, Real.norm_eq_abs] using hm
  refine ⟨α, fun ω hω ↦ ?_⟩
  have hω' := hα ω hω
  rw [weightedFourierSum_def, ← weightedFourierSumComplex_def]
  simpa [toC, Complex.norm_real, Real.norm_eq_abs] using hω'

/-- Unconditional repaired window recovery bound for complex windows with complex weights
$\alpha \in \mathbb{C}^n$. -/
theorem thm_recovery_repaired_complex {n : ℕ} (hn : 1 ≤ n) {Ω a b : ℝ} (hΩ : 0 < Ω) (hab : a ≤ b)
    {x : Fin n → ℝ} (hx_mono : StrictMono x) (hx : ∀ j, x j ∈ Set.Icc a b)
    {g : ℝ → ℂ} (hg : IntegrableOn g (Set.Icc a b)) {ρ : ℝ} (hρ : 1 < ρ) :
    ∃ α : Fin n → ℂ, ∀ ω ∈ Set.Icc (-Ω) Ω,
      ‖weightedFourierSumComplex n x α (ω : ℂ) - windowFourier g a b ω‖ ≤
        (4 / (ρ - 1)) *
          Real.exp (Real.pi / 2 * Ω * (b - a) * (ρ + ρ⁻¹) - ((n - 1 : ℕ) : ℝ) * Real.log ρ) *
          ((∫ t in Set.Icc a b, ‖g t‖) + ∑ j, ‖α j‖) :=
  thm_recovery_repaired_aux hn hΩ hab hρ hx_mono hx LinearMap.id
    (fun v ↦ (pi_norm_le_iff_of_nonneg (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)).mpr fun j ↦
      Finset.single_le_sum (f := fun i : Fin n ↦ ‖v i‖) (fun _ _ ↦ norm_nonneg _)
        (Finset.mem_univ j))
    (fun {_y} hy hdet ↦ thm_recovery_of_invertible_complex hn hΩ hab hy hdet hg hρ)

/-! ### Repaired `cor:recovery` (`main.tex:858-878`) via $\rho = 4$ -/

private lemma cor_recovery_coeff_le {n : ℕ} (hn : 0 < n) {Ω a b ε : ℝ} (hΩ : 0 < Ω) (hab : a < b)
    (hε : (10 : ℝ) ^ (-16 : ℤ) < ε) (hΩ_le : Ω ≤ ((n : ℝ) - 35) / (5 * (b - a))) :
    1 ≤ n ∧
      (4 / (4 - 1 : ℝ)) *
        Real.exp (Real.pi / 2 * Ω * (b - a) * (4 + (4 : ℝ)⁻¹) -
          ((n - 1 : ℕ) : ℝ) * Real.log 4) ≤ ε := by
  have hba : 0 < b - a := sub_pos.mpr hab
  have hn35 : (0 : ℝ) < (n : ℝ) - 35 :=
    (div_pos_iff_of_pos_right (by positivity)).mp (hΩ.trans_le hΩ_le)
  have hΩba : Ω * (b - a) ≤ ((n : ℝ) - 35) / 5 := by
    calc Ω * (b - a) ≤ (((n : ℝ) - 35) / (5 * (b - a))) * (b - a) :=
          mul_le_mul_of_nonneg_right hΩ_le hba.le
      _ = ((n : ℝ) - 35) / 5 := by field_simp [hba.ne']
  have hlog4 : Real.log 4 = 2 * Real.log 2 := by
    rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, Real.log_pow]; norm_num
  have hpi_lt : 17 * Real.pi / 40 < Real.log 4 := by
    have h1 := Real.pi_lt_d4; have h2 := Real.log_two_gt_d9; linarith
  have hexp_arg : Real.pi / 2 * Ω * (b - a) * (4 + (4 : ℝ)⁻¹) - ((n - 1 : ℕ) : ℝ) * Real.log 4 ≤
      -34 * Real.log 4 := by
    rw [Nat.cast_sub hn, Nat.cast_one]
    have h1 : Real.pi / 2 * Ω * (b - a) * (4 + (4 : ℝ)⁻¹) ≤
        ((n : ℝ) - 35) * (17 * Real.pi / 40) := by
      have : Real.pi / 2 * (Ω * (b - a)) * (4 + (4 : ℝ)⁻¹) ≤
          Real.pi / 2 * (((n : ℝ) - 35) / 5) * (4 + (4 : ℝ)⁻¹) := by gcongr
      linarith
    have h2 : ((n : ℝ) - 35) * (17 * Real.pi / 40 - Real.log 4) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos hn35.le (sub_nonpos.mpr hpi_lt.le)
    linarith
  have hexp_val : Real.exp (-34 * Real.log 4) = (4 : ℝ) ^ (-34 : ℤ) := by
    rw [show (-34 : ℝ) * Real.log 4 = Real.log 4 * ((-34 : ℤ) : ℝ) by ring,
      ← Real.rpow_def_of_pos (by norm_num : (0 : ℝ) < 4), Real.rpow_intCast]
  have hnum : (4 / (4 - 1 : ℝ)) * (4 : ℝ) ^ (-34 : ℤ) < (10 : ℝ) ^ (-16 : ℤ) := by norm_num
  refine ⟨hn, ?_⟩
  calc (4 / (4 - 1 : ℝ)) *
        Real.exp (Real.pi / 2 * Ω * (b - a) * (4 + (4 : ℝ)⁻¹) -
          ((n - 1 : ℕ) : ℝ) * Real.log 4)
      ≤ (4 / (4 - 1 : ℝ)) * Real.exp (-34 * Real.log 4) := by gcongr
    _ = (4 / (4 - 1 : ℝ)) * (4 : ℝ) ^ (-34 : ℤ) := by rw [hexp_val]
    _ ≤ ε := hnum.le.trans hε.le

/-- Pseudo-Nyquist window recovery bound for real windows, proved via $\rho = 4$ in
`thm_recovery_repaired`. -/
theorem cor_recovery_real {n : ℕ} (hn : 0 < n) {Ω a b ε : ℝ} (hΩ : 0 < Ω) (hab : a < b)
    {x : Fin n → ℝ} (hx_mono : StrictMono x) (hx : ∀ j, x j ∈ Set.Icc a b)
    {g : ℝ → ℝ} (hg : IntegrableOn g (Set.Icc a b)) (hε : (10 : ℝ) ^ (-16 : ℤ) < ε)
    (hΩ_le : Ω ≤ ((n : ℝ) - 35) / (5 * (b - a))) :
    ∃ α : Fin n → ℝ, ∀ ω ∈ Set.Icc (-Ω) Ω,
      ‖weightedFourierSum n x α ω - windowFourier (fun t ↦ (g t : ℂ)) a b ω‖ ≤
        ε * ((∫ t in Set.Icc a b, |g t|) + ∑ j, |α j|) := by
  obtain ⟨hn1, hC_le⟩ := cor_recovery_coeff_le hn hΩ hab hε hΩ_le
  obtain ⟨α, hα⟩ := thm_recovery_repaired hn1 hΩ hab.le hx_mono hx hg (by norm_num : (1 : ℝ) < 4)
  refine ⟨α, fun ω hω ↦ (hα ω hω).trans (mul_le_mul_of_nonneg_right hC_le ?_)⟩
  exact add_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ abs_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ abs_nonneg _)

/-- Pseudo-Nyquist window recovery bound for complex windows with complex weights, proved via
$\rho = 4$ in `thm_recovery_repaired_complex`. -/
theorem cor_recovery_complex {n : ℕ} (hn : 0 < n) {Ω a b ε : ℝ} (hΩ : 0 < Ω) (hab : a < b)
    {x : Fin n → ℝ} (hx_mono : StrictMono x) (hx : ∀ j, x j ∈ Set.Icc a b)
    {g : ℝ → ℂ} (hg : IntegrableOn g (Set.Icc a b)) (hε : (10 : ℝ) ^ (-16 : ℤ) < ε)
    (hΩ_le : Ω ≤ ((n : ℝ) - 35) / (5 * (b - a))) :
    ∃ α : Fin n → ℂ, ∀ ω ∈ Set.Icc (-Ω) Ω,
      ‖weightedFourierSumComplex n x α (ω : ℂ) - windowFourier g a b ω‖ ≤
        ε * ((∫ t in Set.Icc a b, ‖g t‖) + ∑ j, ‖α j‖) := by
  obtain ⟨hn1, hC_le⟩ := cor_recovery_coeff_le hn hΩ hab hε hΩ_le
  obtain ⟨α, hα⟩ :=
    thm_recovery_repaired_complex hn1 hΩ hab.le hx_mono hx hg (by norm_num : (1 : ℝ) < 4)
  refine ⟨α, fun ω hω ↦ (hα ω hω).trans (mul_le_mul_of_nonneg_right hC_le ?_)⟩
  exact add_nonneg (setIntegral_nonneg measurableSet_Icc fun _ _ ↦ norm_nonneg _)
    (Finset.sum_nonneg fun _ _ ↦ norm_nonneg _)

end Papers.arxiv_2503_00492

end
