module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mouhamad Al Sayed Ali, Stéphane Balac,
   Germain Bourcier, Gabriel Caloz, Monique Dauge, Arnaud Fernandez, Olivier Llopis, Fabrice
   Mahé, "Numerical simulation of Lugiato-Lefever equation for Kerr combs generation in
   Fabry-Perot resonators", arXiv:2502.02136 (v2), https://arxiv.org/abs/2502.02136v2. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_02136.Defs
public import Papers.arxiv_2502_02136.TimeDynamics
public import Papers.arxiv_2502_02136.SteadyStateFlat

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Steady-State A Priori Energy and $L^\infty$ Bounds for the FP-LLE

This module formalizes Proposition `prop:2218` and the detuning-dependent $L^\infty$ estimate
for steady-state solutions of the Fabry-Perot Lugiato-Lefever equation (while the unconditional
Proposition `prop:2219`, `steady_state_linfty_bound`, is proved in `LinftyBound.lean`):

1. **Steady-state energy identity and $L^2$ bound (`prop:2218`)**: for any steady-state solution
   $\psi = u_1 + i u_2$ with $F > 0$, $\|\psi\|^2 = F \int_{-\pi}^{\pi} u_1(\theta)\,d\theta > 0$
   and $\|\psi\| \le \sqrt{2\pi} F$.
2. **Detuning-dependent $L^\infty$ estimate**: an unconditional detuning-dependent $L^\infty$ bound
   `steady_state_linfty_bound_of_detuning` in the normal-dispersion regime ($\beta > 0$); the
   unconditional uniform bound of Proposition `prop:2219` (`steady_state_linfty_bound`) is proved in
   `LinftyBound.lean`.

## Main declarations

- `periodic_shift_Icc`: reduction of any $\theta \in \mathbb{R}$ modulo $2\pi$ to $[-\pi, \pi]$ for
  $2\pi$-periodic functions.
- `steady_state_energy_identity`:
  $\|\psi\|^2 = F \int_{-\pi}^{\pi} \mathrm{Re}\,\psi(\theta)\,d\theta$.
- `steady_state_nonzero_energy`, `steady_state_pos_mean_re`: strict positivity of $\|\psi\|^2$ and
  $\int_{-\pi}^{\pi} \mathrm{Re}\,\psi(\theta)\,d\theta$ for $F > 0$.
- `steady_state_l2_bound_sq`, `steady_state_l2_bound`: $L^2$ energy estimates
  $\|\psi\|^2 \le 2\pi F^2$ and $\|\psi\| \le \sqrt{2\pi} F$.
- `steady_state_linfty_bound_of_detuning`: unconditional detuning-dependent $L^\infty$ bound for
  steady-state FP-LLE solutions in the normal-dispersion regime (with the unconditional
  Proposition `prop:2219`, `steady_state_linfty_bound`, proved in `LinftyBound.lean`).

## Source correspondence

- `article_1.tex` (`arXiv:2502.02136v2`), Section 2.4,
  Proposition `prop:2218` (with Proposition `prop:2219` completed in `LinftyBound.lean`).
-/

public section

namespace Papers.arxiv_2502_02136

open Complex Real intervalIntegral MeasureTheory Set

/-! ### 1. Periodic Reduction and Steady-State Energy Identity (`prop:2218`) -/

/-- For any $2\pi$-periodic function $u : \mathbb{R} \to \mathbb{C}$ and any
$\theta \in \mathbb{R}$, there exists $\theta_0 \in [-\pi, \pi]$ such that
$u(\theta) = u(\theta_0)$. -/
lemma periodic_shift_Icc {u : ℝ → ℂ} (hper : Function.Periodic u (2 * Real.pi))
    (θ : ℝ) : ∃ θ₀ ∈ Set.Icc (-Real.pi) Real.pi, u θ = u θ₀ := by
  have h2pi : 0 < 2 * Real.pi := by positivity
  set k : ℤ := ⌊(θ + Real.pi) / (2 * Real.pi)⌋
  have hk1 : (k : ℝ) * (2 * Real.pi) ≤ θ + Real.pi := (le_div_iff₀ h2pi).mp (Int.floor_le _)
  have hk2 : θ + Real.pi < ((k : ℝ) + 1) * (2 * Real.pi) :=
    (div_lt_iff₀ h2pi).mp (Int.lt_floor_add_one _)
  refine ⟨θ - (k : ℝ) * (2 * Real.pi), ⟨by linarith, by linarith⟩, ?_⟩
  have hshift := hper.int_mul k (θ - (k : ℝ) * (2 * Real.pi))
  simpa only [sub_add_cancel] using hshift

/-- For any classical steady-state solution $\psi$ to the Fabry-Perot LLE, the squared $L^2$
energy norm satisfies $\|\psi\|^2 = F \int_{-\pi}^{\pi} \mathrm{Re}\,\psi(\theta)\,d\theta$. -/
theorem steady_state_energy_identity {β α σ F : ℝ} {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α σ F ψ) :
    energyNormSq ψ = F * ∫ θ in (-Real.pi)..Real.pi, (ψ θ).re := by
  have hre := re_integral_lleSpatialOperator_mul_conj β α σ F hψ.1 hψ.2.1
  have hzero :
      (∫ θ in (-Real.pi)..Real.pi, lleSpatialOperator β α σ F ψ θ * star (ψ θ)) = 0 := by
    simp only [hψ.2.2, zero_mul, intervalIntegral.integral_zero]
  rw [hzero, Complex.zero_re] at hre
  linarith

/-- If a continuous function $\psi : \mathbb{R} \to \mathbb{C}$ satisfies
$\int_{-\pi}^{\pi} \|\psi(\theta)\|^2\,d\theta = 0$, then $\psi(x_0) = 0$ for every
$x_0 \in [-\pi, \pi]$. -/
lemma eq_zero_on_Icc_of_energyNormSq_eq_zero {ψ : ℝ → ℂ} (hcont : Continuous ψ)
    (h0 : energyNormSq ψ = 0) {x₀ : ℝ} (hx₀ : x₀ ∈ Set.Icc (-Real.pi) Real.pi) :
    ψ x₀ = 0 := by
  by_contra hne
  have hpos0 : 0 < ‖ψ x₀‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hne)
  have hf_cont : Continuous (fun θ : ℝ ↦ ‖ψ θ‖ ^ 2) := hcont.norm.pow 2
  obtain ⟨δ, hδpos, hδ⟩ := Metric.continuousAt_iff.mp hf_cont.continuousAt
    (‖ψ x₀‖ ^ 2 / 2) (half_pos hpos0)
  set a' : ℝ := max (-Real.pi) (x₀ - δ / 2)
  set b' : ℝ := min Real.pi (x₀ + δ / 2)
  have hab' : a' < b' :=
    lt_min (max_lt (by linarith [Real.pi_pos]) (by linarith [hx₀.2]))
      (max_lt (by linarith [hx₀.1]) (by linarith))
  have hpos_on : ∀ x ∈ Set.Ioo a' b', 0 < ‖ψ x‖ ^ 2 := by
    intro x hx
    have hx_gt : x₀ - δ / 2 < x := (le_max_right _ _).trans_lt hx.1
    have hx_lt : x < x₀ + δ / 2 := hx.2.trans_le (min_le_right _ _)
    have hd := hδ (by rw [Real.dist_eq, abs_lt]; constructor <;> linarith)
    rw [Real.dist_eq, abs_lt] at hd
    linarith
  have hint_sub : 0 < ∫ x in a'..b', ‖ψ x‖ ^ 2 :=
    intervalIntegral_pos_of_pos_on (hf_cont.intervalIntegrable a' b') hpos_on hab'
  have hint_le : ∫ x in a'..b', ‖ψ x‖ ^ 2 ≤ energyNormSq ψ := by
    rw [energyNormSq_def]
    exact intervalIntegral.integral_mono_interval (le_max_left _ _) hab'.le (min_le_left _ _)
      (Filter.Eventually.of_forall fun _ ↦ sq_nonneg _)
      (hf_cont.intervalIntegrable (-Real.pi) Real.pi)
  linarith

/-- Every steady-state solution $\psi$ with driving amplitude $F > 0$ has strictly positive
squared $L^2$ energy norm $\|\psi\|^2 > 0$. -/
theorem steady_state_nonzero_energy {β α σ F : ℝ} (hF : 0 < F) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α σ F ψ) :
    0 < energyNormSq ψ := by
  refine lt_of_le_of_ne (energyNormSq_nonneg ψ) fun h0 ↦ ?_
  have hzero_Icc : ∀ x ∈ Set.Icc (-Real.pi) Real.pi, ψ x = 0 :=
    fun x hx ↦ eq_zero_on_Icc_of_energyNormSq_eq_zero hψ.2.1.continuous h0.symm hx
  have hev : ψ =ᶠ[nhds (0 : ℝ)] 0 := by
    filter_upwards [Icc_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos] with x hx
    exact hzero_Icc x hx
  have hd1 : deriv ψ =ᶠ[nhds (0 : ℝ)] 0 := by
    simpa using hev.deriv
  have hd2 : deriv (deriv ψ) 0 = 0 := by
    have h0' := hd1.deriv_eq
    simpa using h0'
  have hψ0 : ψ 0 = 0 := hzero_Icc 0 ⟨by linarith [Real.pi_pos], Real.pi_pos.le⟩
  have hode := hψ.2.2 0
  rw [lleSpatialOperator_def, hψ0, hd2] at hode
  simp only [mul_zero, norm_zero, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true,
    zero_pow, Complex.ofReal_zero, zero_add, zero_mul, sub_zero] at hode
  exact hF.ne' (Complex.ofReal_eq_zero.mp hode)

/-- Proposition `prop:2218` (positivity of mean real part): for $F > 0$, any steady-state
solution $\psi = u_1 + i u_2$ to the FP-LLE satisfies $\int_{-\pi}^{\pi} u_1(\theta)\,d\theta > 0$.
-/
theorem steady_state_pos_mean_re {β α σ F : ℝ} (hF : 0 < F) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α σ F ψ) :
    0 < ∫ θ in (-Real.pi)..Real.pi, (ψ θ).re := by
  have hid := steady_state_energy_identity hψ
  have he := steady_state_nonzero_energy hF hψ
  rw [hid] at he
  exact pos_of_mul_pos_right he hF.le

private lemma sq_integral_le_two_pi_mul_integral_sq {g : ℝ → ℝ} (hg : Continuous g) :
    (∫ θ in (-Real.pi)..Real.pi, g θ) ^ 2 ≤
      2 * Real.pi * ∫ θ in (-Real.pi)..Real.pi, g θ ^ 2 := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  set S : ℝ := ∫ θ in (-Real.pi)..Real.pi, g θ
  set m : ℝ := S / (2 * Real.pi)
  have hnonneg : 0 ≤ ∫ θ in (-Real.pi)..Real.pi, (g θ - m) ^ 2 :=
    intervalIntegral.integral_nonneg hpi_le fun _ _ ↦ sq_nonneg _
  have hcont_sub : Continuous (fun θ : ℝ ↦ g θ ^ 2 - 2 * m * g θ) :=
    (hg.pow 2).sub (continuous_const.mul hg)
  have hexpand :
      (∫ θ in (-Real.pi)..Real.pi, (g θ - m) ^ 2) =
        (∫ θ in (-Real.pi)..Real.pi, g θ ^ 2) - 2 * m * S + 2 * Real.pi * m ^ 2 := by
    have hfun : (fun θ : ℝ ↦ (g θ - m) ^ 2) =
        fun θ ↦ (g θ ^ 2 - 2 * m * g θ) + m ^ 2 := by
      ext θ; ring
    have hsq_int : IntervalIntegrable (fun θ : ℝ ↦ g θ ^ 2) volume (-Real.pi) Real.pi :=
      (hg.pow 2).intervalIntegrable _ _
    rw [hfun,
      intervalIntegral.integral_add (hcont_sub.intervalIntegrable _ _)
        (continuous_const.intervalIntegrable _ _),
      intervalIntegral.integral_sub (f := fun θ ↦ g θ ^ 2) (g := fun θ ↦ 2 * m * g θ)
        hsq_int ((continuous_const.mul hg).intervalIntegrable _ _),
      intervalIntegral.integral_const_mul,
      intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, smul_eq_mul]
  rw [hexpand] at hnonneg
  have hm_eq : 2 * m * S - 2 * Real.pi * m ^ 2 = S ^ 2 / (2 * Real.pi) := by
    dsimp only [m]; field_simp [h2pi_pos.ne']; ring
  have hdiv : S ^ 2 / (2 * Real.pi) ≤ ∫ θ in (-Real.pi)..Real.pi, g θ ^ 2 := by linarith
  rw [mul_comm (2 * Real.pi)]
  exact (div_le_iff₀ h2pi_pos).mp hdiv

private lemma sq_integral_re_le_two_pi_mul_energyNormSq {ψ : ℝ → ℂ} (hcont : Continuous ψ) :
    (∫ θ in (-Real.pi)..Real.pi, (ψ θ).re) ^ 2 ≤ 2 * Real.pi * energyNormSq ψ := by
  have hcs := sq_integral_le_two_pi_mul_integral_sq (g := fun θ ↦ (ψ θ).re)
    (Complex.continuous_re.comp hcont)
  have hre_le : (∫ θ in (-Real.pi)..Real.pi, (ψ θ).re ^ 2) ≤ energyNormSq ψ := by
    rw [energyNormSq_def]
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (((Complex.continuous_re.comp hcont).pow 2).intervalIntegrable _ _)
      (((continuous_norm.comp hcont).pow 2).intervalIntegrable _ _) fun θ _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (ψ θ).im]
  nlinarith [Real.pi_pos]

private lemma sq_integral_im_le_two_pi_mul_energyNormSq {ψ : ℝ → ℂ} (hcont : Continuous ψ) :
    (∫ θ in (-Real.pi)..Real.pi, (ψ θ).im) ^ 2 ≤ 2 * Real.pi * energyNormSq ψ := by
  have hcs := sq_integral_le_two_pi_mul_integral_sq (g := fun θ ↦ (ψ θ).im)
    (Complex.continuous_im.comp hcont)
  have him_le : (∫ θ in (-Real.pi)..Real.pi, (ψ θ).im ^ 2) ≤ energyNormSq ψ := by
    rw [energyNormSq_def]
    refine intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
      (((Complex.continuous_im.comp hcont).pow 2).intervalIntegrable _ _)
      (((continuous_norm.comp hcont).pow 2).intervalIntegrable _ _) fun θ _ ↦ ?_
    rw [Complex.sq_norm, Complex.normSq_apply]
    nlinarith [sq_nonneg (ψ θ).re]
  nlinarith [Real.pi_pos]

/-- Proposition `prop:2218` (squared $L^2$ energy bound): for $F > 0$, any steady-state solution
$\psi$ to the FP-LLE satisfies $\|\psi\|^2 \le 2\pi F^2$. -/
theorem steady_state_l2_bound_sq {β α σ F : ℝ} (hF : 0 < F) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α σ F ψ) :
    energyNormSq ψ ≤ 2 * Real.pi * F ^ 2 := by
  have hid := steady_state_energy_identity hψ
  have hpos := steady_state_nonzero_energy hF hψ
  have hcs := sq_integral_re_le_two_pi_mul_energyNormSq hψ.2.1.continuous
  have hsq : (energyNormSq ψ) ^ 2 ≤ (2 * Real.pi * F ^ 2) * energyNormSq ψ := by
    calc
      (energyNormSq ψ) ^ 2 = F ^ 2 * (∫ θ in (-Real.pi)..Real.pi, (ψ θ).re) ^ 2 := by
        rw [hid]; ring
      _ ≤ F ^ 2 * (2 * Real.pi * energyNormSq ψ) := by gcongr
      _ = (2 * Real.pi * F ^ 2) * energyNormSq ψ := by ring
  nlinarith

/-- Proposition `prop:2218` ($L^2$ energy bound): for $F > 0$, any steady-state solution $\psi$
to the FP-LLE satisfies $\|\psi\| \le \sqrt{2\pi} F$. -/
theorem steady_state_l2_bound {β α σ F : ℝ} (hF : 0 < F) {ψ : ℝ → ℂ}
    (hψ : IsSteadyStateLLE β α σ F ψ) :
    energyNorm ψ ≤ Real.sqrt (2 * Real.pi) * F := by
  rw [energyNorm_def]
  calc
    Real.sqrt (energyNormSq ψ) ≤ Real.sqrt (2 * Real.pi * F ^ 2) :=
      Real.sqrt_le_sqrt (steady_state_l2_bound_sq hF hψ)
    _ = Real.sqrt (2 * Real.pi) * Real.sqrt (F ^ 2) :=
      Real.sqrt_mul (by positivity) (F ^ 2)
    _ = Real.sqrt (2 * Real.pi) * F := by
      rw [Real.sqrt_sq hF.le]

/-! ### 2. Detuning-Dependent Steady-State $L^\infty$ Bound -/

private lemma sq_integral_norm_le_two_pi_mul_energyNormSq {u : ℝ → ℂ} (hcont : Continuous u) :
    (∫ θ in (-Real.pi)..Real.pi, ‖u θ‖) ^ 2 ≤ 2 * Real.pi * energyNormSq u := by
  have hcs := sq_integral_le_two_pi_mul_integral_sq (g := fun θ ↦ ‖u θ‖)
    (continuous_norm.comp hcont)
  rwa [← energyNormSq_def] at hcs

private lemma periodic_oscillation_bound {ψ : ℝ → ℂ} (hper : Function.Periodic ψ (2 * Real.pi))
    (hreg : ContDiff ℝ 1 ψ) (θ : ℝ) :
    ‖ψ θ - ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ ζ in (-Real.pi)..Real.pi, ψ ζ‖ ≤
      Real.sqrt (2 * Real.pi * energyNormSq (deriv ψ)) := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  have hd_cont : Continuous (deriv ψ) :=
    ((contDiff_succ_iff_deriv (n := (0 : ℕ))).mp hreg).2.2.continuous
  have hd_int : IntervalIntegrable (deriv ψ) volume (-Real.pi) Real.pi :=
    hd_cont.intervalIntegrable _ _
  have hnd_int : IntervalIntegrable (fun s : ℝ ↦ ‖deriv ψ s‖) volume (-Real.pi) Real.pi :=
    (continuous_norm.comp hd_cont).intervalIntegrable _ _
  obtain ⟨θ₀, hθ₀, hshift⟩ := periodic_shift_Icc hper θ
  have hdiff_le : ∀ ζ ∈ Set.Icc (-Real.pi) Real.pi,
      ‖ψ θ₀ - ψ ζ‖ ≤ ∫ s in (-Real.pi)..Real.pi, ‖deriv ψ s‖ := by
    intro ζ hζ
    rcases le_total ζ θ₀ with hle | hle
    · have hftc := intervalIntegral.integral_deriv_eq_sub
        (fun x _ ↦ hreg.differentiable one_ne_zero x)
        (hd_int.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc hζ) (Set.Icc_subset_uIcc hθ₀)))
      rw [← hftc]
      calc
        ‖∫ s in ζ..θ₀, deriv ψ s‖ ≤ ∫ s in ζ..θ₀, ‖deriv ψ s‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle
        _ ≤ ∫ s in (-Real.pi)..Real.pi, ‖deriv ψ s‖ :=
          intervalIntegral.integral_mono_interval hζ.1 hle hθ₀.2
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hnd_int
    · have hftc := intervalIntegral.integral_deriv_eq_sub
        (fun x _ ↦ hreg.differentiable one_ne_zero x)
        (hd_int.mono_set (Set.uIcc_subset_uIcc (Set.Icc_subset_uIcc hθ₀) (Set.Icc_subset_uIcc hζ)))
      rw [norm_sub_rev, ← hftc]
      calc
        ‖∫ s in θ₀..ζ, deriv ψ s‖ ≤ ∫ s in θ₀..ζ, ‖deriv ψ s‖ :=
          intervalIntegral.norm_integral_le_integral_norm hle
        _ ≤ ∫ s in (-Real.pi)..Real.pi, ‖deriv ψ s‖ :=
          intervalIntegral.integral_mono_interval hθ₀.1 hle hζ.2
            (Filter.Eventually.of_forall fun _ ↦ norm_nonneg _) hnd_int
  have havg_norm :
      ‖((2 * Real.pi : ℝ) : ℂ) * ψ θ₀ - ∫ ζ in (-Real.pi)..Real.pi, ψ ζ‖ ≤
        (2 * Real.pi) * ∫ s in (-Real.pi)..Real.pi, ‖deriv ψ s‖ := by
    have hsub_eq :
        ((2 * Real.pi : ℝ) : ℂ) * ψ θ₀ - ∫ ζ in (-Real.pi)..Real.pi, ψ ζ =
          ∫ ζ in (-Real.pi)..Real.pi, (ψ θ₀ - ψ ζ) := by
      rw [intervalIntegral.integral_sub (continuous_const.intervalIntegrable _ _)
        (hreg.continuous.intervalIntegrable _ _),
        intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, Complex.real_smul]
    rw [hsub_eq]
    calc
      ‖∫ ζ in (-Real.pi)..Real.pi, (ψ θ₀ - ψ ζ)‖
        ≤ ∫ ζ in (-Real.pi)..Real.pi, ‖ψ θ₀ - ψ ζ‖ :=
          intervalIntegral.norm_integral_le_integral_norm hpi_le
      _ ≤ ∫ _ in (-Real.pi)..Real.pi, (∫ s in (-Real.pi)..Real.pi, ‖deriv ψ s‖) :=
          intervalIntegral.integral_mono_on hpi_le
            ((continuous_norm.comp
              (continuous_const.sub hreg.continuous)).intervalIntegrable _ _)
            (continuous_const.intervalIntegrable _ _) fun ζ hζ ↦ hdiff_le ζ hζ
      _ = (2 * Real.pi) * ∫ s in (-Real.pi)..Real.pi, ‖deriv ψ s‖ := by
          rw [intervalIntegral.integral_const, sub_neg_eq_add, ← two_mul, smul_eq_mul]
  have hosc :
      ‖ψ θ - ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ ζ in (-Real.pi)..Real.pi, ψ ζ‖ ≤
        ∫ s in (-Real.pi)..Real.pi, ‖deriv ψ s‖ := by
    rw [hshift]
    have hfac : ψ θ₀ - ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ ζ in (-Real.pi)..Real.pi, ψ ζ =
        ((1 / (2 * Real.pi) : ℝ) : ℂ) *
          (((2 * Real.pi : ℝ) : ℂ) * ψ θ₀ - ∫ ζ in (-Real.pi)..Real.pi, ψ ζ) := by
      have h2pi_c : ((2 * Real.pi : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr h2pi_pos.ne'
      push_cast
      field_simp [h2pi_c]
    rw [hfac, norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hmul := mul_le_mul_of_nonneg_left havg_norm (by positivity : 0 ≤ 1 / (2 * Real.pi))
    have hcancel : 1 / (2 * Real.pi) * ((2 * Real.pi) * ∫ s in (-Real.pi)..Real.pi, ‖deriv ψ s‖) =
        ∫ s in (-Real.pi)..Real.pi, ‖deriv ψ s‖ := by
      field_simp [h2pi_pos.ne']
    linarith
  have hcs : ∫ s in (-Real.pi)..Real.pi, ‖deriv ψ s‖ ≤
      Real.sqrt (2 * Real.pi * energyNormSq (deriv ψ)) :=
    Real.le_sqrt_of_sq_le (sq_integral_norm_le_two_pi_mul_energyNormSq hd_cont)
  exact hosc.trans hcs

/-- Unconditional detuning-dependent $L^\infty$ estimate for steady-state FP-LLE solutions in the
normal-dispersion regime ($\beta > 0$, $F > 0$). -/
theorem steady_state_linfty_bound_of_detuning {β α σ F : ℝ} (hβ : 0 < β) (hF : 0 < F)
    {ψ : ℝ → ℂ} (hψ : IsSteadyStateLLE β α σ F ψ) (θ : ℝ) :
    ‖ψ θ‖ ≤ F + 2 * Real.pi * F *
      Real.sqrt (2 * (|α - σ / Real.pi * energyNormSq ψ| + 1) / |β|) := by
  have hpi_le : -Real.pi ≤ Real.pi := by linarith [Real.pi_pos]
  have h2pi_pos : 0 < 2 * Real.pi := by positivity
  set α_RS : ℝ := α - σ / Real.pi * energyNormSq ψ
  have hrs := hψ.to_rs_lle
  have him := congrArg Complex.im (integral_lleSpatialOperator_mul_conj β α_RS 0 F hrs.1 hrs.2.1)
  have hzero :
      (∫ ζ in (-Real.pi)..Real.pi, lleSpatialOperator β α_RS 0 F ψ ζ * star (ψ ζ)) = 0 := by
    simp only [α_RS, hrs.2.2, zero_mul, intervalIntegral.integral_zero]
  rw [hzero, Complex.zero_im] at him
  have h1 :
      (∫ ζ in (-Real.pi)..Real.pi, ((‖deriv ψ ζ‖ ^ 2 : ℝ) : ℂ)) =
        ((energyNormSq (deriv ψ) : ℝ) : ℂ) := by
    rw [intervalIntegral.integral_ofReal, energyNormSq_def]
  have h2 :
      (∫ ζ in (-Real.pi)..Real.pi, ((‖ψ ζ‖ ^ 4 : ℝ) : ℂ)) =
        ((∫ ζ in (-Real.pi)..Real.pi, ‖ψ ζ‖ ^ 4 : ℝ) : ℂ) :=
    intervalIntegral.integral_ofReal
  have h3 :
      (∫ ζ in (-Real.pi)..Real.pi, star (ψ ζ)).im =
        -∫ ζ in (-Real.pi)..Real.pi, (ψ ζ).im := by
    have hcomm := Complex.imCLM.intervalIntegral_comp_comm (μ := volume)
      ((continuous_star.comp hrs.2.1.continuous).intervalIntegrable (-Real.pi) Real.pi)
    simpa only [Function.comp_apply, Complex.imCLM_apply, Complex.star_def,
      Complex.conj_im, intervalIntegral.integral_neg] using hcomm.symm
  rw [h1, h2] at him
  simp only [Complex.add_im, Complex.sub_im, Complex.mul_im, Complex.I_re, Complex.I_im,
    Complex.div_ofNat_re, Complex.div_ofNat_im, Complex.ofReal_re, Complex.ofReal_im,
    Complex.one_im, zero_mul, one_mul, zero_div, h3] at him
  have hl4_nonneg : 0 ≤ ∫ ζ in (-Real.pi)..Real.pi, ‖ψ ζ‖ ^ 4 :=
    intervalIntegral.integral_nonneg hpi_le fun _ _ ↦ by positivity
  have hl2_le : energyNormSq ψ ≤ 2 * Real.pi * F ^ 2 := steady_state_l2_bound_sq hF hψ
  have him_abs : |∫ ζ in (-Real.pi)..Real.pi, (ψ ζ).im| ≤ 2 * Real.pi * F := by
    have hcs : (∫ ζ in (-Real.pi)..Real.pi, (ψ ζ).im) ^ 2 ≤ 2 * Real.pi * energyNormSq ψ :=
      sq_integral_im_le_two_pi_mul_energyNormSq hrs.2.1.continuous
    have hsq : |∫ ζ in (-Real.pi)..Real.pi, (ψ ζ).im| ^ 2 ≤ (2 * Real.pi * F) ^ 2 := by
      rw [sq_abs]
      nlinarith [Real.pi_pos]
    nlinarith [abs_nonneg (∫ ζ in (-Real.pi)..Real.pi, (ψ ζ).im),
      show (0 : ℝ) ≤ 2 * Real.pi * F by positivity]
  have hd_energy :
      energyNormSq (deriv ψ) ≤ 2 * (|α_RS| + 1) / |β| * (2 * Real.pi * F ^ 2) := by
    have hα_le : α_RS * energyNormSq ψ ≤ |α_RS| * (2 * Real.pi * F ^ 2) := by
      calc
        α_RS * energyNormSq ψ ≤ |α_RS| * energyNormSq ψ :=
          mul_le_mul_of_nonneg_right (le_abs_self _) (energyNormSq_nonneg ψ)
        _ ≤ |α_RS| * (2 * Real.pi * F ^ 2) :=
          mul_le_mul_of_nonneg_left hl2_le (abs_nonneg _)
    have hF_le : F * ∫ ζ in (-Real.pi)..Real.pi, (ψ ζ).im ≤ 2 * Real.pi * F ^ 2 := by
      calc
        F * ∫ ζ in (-Real.pi)..Real.pi, (ψ ζ).im
          ≤ F * |∫ ζ in (-Real.pi)..Real.pi, (ψ ζ).im| :=
            mul_le_mul_of_nonneg_left (le_abs_self _) hF.le
        _ ≤ F * (2 * Real.pi * F) := mul_le_mul_of_nonneg_left him_abs hF.le
        _ = 2 * Real.pi * F ^ 2 := by ring
    have hbeta : (|β| / 2) * energyNormSq (deriv ψ) ≤ (|α_RS| + 1) * (2 * Real.pi * F ^ 2) := by
      rw [abs_of_pos hβ]
      linarith
    rw [div_mul_eq_mul_div, le_div_iff₀ (abs_pos.mpr hβ.ne')]
    linarith
  have hmean_le : ‖((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ ζ in (-Real.pi)..Real.pi, ψ ζ‖ ≤ F := by
    rw [norm_mul, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
    have hnorm_int : ‖∫ ζ in (-Real.pi)..Real.pi, ψ ζ‖ ≤ 2 * Real.pi * F := by
      calc
        ‖∫ ζ in (-Real.pi)..Real.pi, ψ ζ‖ ≤ ∫ ζ in (-Real.pi)..Real.pi, ‖ψ ζ‖ :=
          intervalIntegral.norm_integral_le_integral_norm hpi_le
        _ ≤ 2 * Real.pi * F := by
          have hcs : (∫ ζ in (-Real.pi)..Real.pi, ‖ψ ζ‖) ^ 2 ≤ 2 * Real.pi * energyNormSq ψ :=
            sq_integral_norm_le_two_pi_mul_energyNormSq hrs.2.1.continuous
          have hint_nn : 0 ≤ ∫ ζ in (-Real.pi)..Real.pi, ‖ψ ζ‖ :=
            intervalIntegral.integral_nonneg hpi_le fun _ _ ↦ norm_nonneg _
          nlinarith [Real.pi_pos, show (0 : ℝ) ≤ 2 * Real.pi * F by positivity]
    calc
      1 / (2 * Real.pi) * ‖∫ ζ in (-Real.pi)..Real.pi, ψ ζ‖
        ≤ 1 / (2 * Real.pi) * (2 * Real.pi * F) :=
          mul_le_mul_of_nonneg_left hnorm_int (by positivity)
      _ = F := by field_simp [h2pi_pos.ne']
  have hosc := periodic_oscillation_bound hrs.1 (hrs.2.1.of_le one_le_two) θ
  have hosc_bound :
      Real.sqrt (2 * Real.pi * energyNormSq (deriv ψ)) ≤
        2 * Real.pi * F * Real.sqrt (2 * (|α_RS| + 1) / |β|) := by
    calc
      Real.sqrt (2 * Real.pi * energyNormSq (deriv ψ))
        ≤ Real.sqrt ((2 * Real.pi * F) ^ 2 * (2 * (|α_RS| + 1) / |β|)) := by
          apply Real.sqrt_le_sqrt
          calc
            2 * Real.pi * energyNormSq (deriv ψ)
              ≤ 2 * Real.pi * (2 * (|α_RS| + 1) / |β| * (2 * Real.pi * F ^ 2)) :=
                mul_le_mul_of_nonneg_left hd_energy (by positivity)
            _ = (2 * Real.pi * F) ^ 2 * (2 * (|α_RS| + 1) / |β|) := by ring
      _ = Real.sqrt ((2 * Real.pi * F) ^ 2) * Real.sqrt (2 * (|α_RS| + 1) / |β|) :=
          Real.sqrt_mul (sq_nonneg _) _
      _ = 2 * Real.pi * F * Real.sqrt (2 * (|α_RS| + 1) / |β|) := by
          rw [Real.sqrt_sq (by positivity)]
  calc
    ‖ψ θ‖ = ‖(ψ θ - ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ ζ in (-Real.pi)..Real.pi, ψ ζ) +
        ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ ζ in (-Real.pi)..Real.pi, ψ ζ‖ := by
      congr 1; ring
    _ ≤ ‖ψ θ - ((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ ζ in (-Real.pi)..Real.pi, ψ ζ‖ +
          ‖((1 / (2 * Real.pi) : ℝ) : ℂ) * ∫ ζ in (-Real.pi)..Real.pi, ψ ζ‖ :=
      norm_add_le _ _
    _ ≤ 2 * Real.pi * F * Real.sqrt (2 * (|α_RS| + 1) / |β|) + F := by linarith
    _ = F + 2 * Real.pi * F * Real.sqrt (2 * (|α_RS| + 1) / |β|) := by ring

end Papers.arxiv_2502_02136
