module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Young-Pil Choi, Dong-ha Kim, Dowan Koo,
   Eitan Tadmor, "Large-time behavior of pressureless Euler--Poisson equations with background
   states", arXiv:2506.07812, https://arxiv.org/abs/2506.07812, DOI:
   https://doi.org/10.1016/j.physd.2025.134979. Original paper copyright (c) 2025 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2506_07812.EnergyEstimate
public import Papers.arxiv_2506_07812.GeneralBackground

import PaperLib.Analysis.Sobolev.VerticalAverageOscillation
import TauCeti.MeasureTheory.Measure.Haar.UnitAddTorus

/-!
# Exponential Convergence for the Cold-Ion Euler–Poisson System (Theorem `thm:ion`)

This module bridges the cold-ion free energy dissipation and uniform potential bounds from
`EnergyEstimate` with the general-background convergence theorem from `GeneralBackground` to prove
Theorem `\label{thm:ion}` of `arXiv:2506.07812v1`: global classical solutions to the 1D damped
pressureless cold-ion Maxwell–Boltzmann Euler–Poisson system (`k = 1`, `c = exp φ`) satisfying
uniform positive density bounds and uniform velocity-gradient bounds converge exponentially to the
equilibrium `(1, 0, 0, 0, 0, 0)` in `coldIonQuantNorm6`, with constants and rates depending only
on `ν`, `ρMin`, `ρMax`, `M`, and the initial free energy `E₀ = ℰ(0)`.

## Main declarations

* `Papers.arxiv_2506_07812.hasBackgroundBounds_exp_phi`: uniform Maxwell–Boltzmann background
  bounds `exp (-√(2 ℰ(0))) ≤ exp (φ(t, x)) ≤ exp (√(2 ℰ(0)))`.
* `Papers.arxiv_2506_07812.abs_exp_sub_one_le`: mean-value bound
  `|exp z - 1| ≤ exp A * |z|` for `|z| ≤ A`.
* `Papers.arxiv_2506_07812.torusLInfNorm_exp_phi_sub_one_le_sqrt_energy`,
  `Papers.arxiv_2506_07812.torusLInfNorm_exp_phi_sub_one_exp_decay`: `L^∞(𝕋)` control and
  exponential decay of the background perturbation `exp (φ(t, ·)) - 1`.
* `Papers.arxiv_2506_07812.integral_abs_u0_le_sqrt_energy`: initial velocity `L^1(𝕋)` control
  by `ℰ(0)`.
* `Papers.arxiv_2506_07812.coldIonDecayRate`,
  `Papers.arxiv_2506_07812.coldIonDecayRate_pos`,
  `Papers.arxiv_2506_07812.coldIonDecayConst`,
  `Papers.arxiv_2506_07812.coldIonDecayConst_pos`: explicit decay rate and prefactor depending
  only on `(ν, ρMin, ρMax, M, E₀)`.
* `Papers.arxiv_2506_07812.coldIon_exponential_convergence_explicit`,
  `Papers.arxiv_2506_07812.coldIon_exponential_convergence`,
  `Papers.arxiv_2506_07812.IsClassicalColdIonEulerPoisson.exists_exponential_convergence`:
  explicit, uniform-in-`E₀`, and per-solution exponential convergence theorems in
  `coldIonQuantNorm6`.
* `Papers.arxiv_2506_07812.coldIon_dampedConst_convergence_witness`: active non-vacuity witness
  instantiating both `coldIon_exponential_convergence_explicit` and
  `coldIon_exponential_convergence` on the out-of-equilibrium damped profile `(1, exp (-t), 0)`
  with `E₀ = 1 / 2 > 0` and initial `coldIonQuantNorm6` equal to `1 > 0`.

## Source correspondence

* Formalizes Section 1.2 and Section 3.2 (`Proof of Theorem \ref{thm:ion}`) of
  `CKKT_EP_Large-Time_v2.tex` (`arXiv:2506.07812v1`).
-/

public section

noncomputable section

open Filter MeasureTheory Set Topology
open UnitAddCircle (spaceDeriv spaceTimeLift torusLInfNorm)

namespace Papers.arxiv_2506_07812

/-! ### Private integration and continuity helpers -/

private lemma integrable_circle {g : UnitAddCircle → ℝ} (hg : Continuous g) : Integrable g :=
  hg.integrable_of_hasCompactSupport (.of_compactSpace _)

private lemma continuous_slice {F : ℝ → UnitAddCircle → ℝ} {s : Set ℝ} {t : ℝ}
    (hF : ContinuousOn (spaceTimeLift F) (s ×ˢ univ)) (ht : t ∈ s) : Continuous (F t) :=
  (UnitAddCircle.continuousOn_of_continuousOn_spaceTimeLift hF).comp_continuous
    (continuous_const.prodMk continuous_id) fun x ↦ ⟨ht, mem_univ x⟩

private lemma circleDeriv_const (c : ℝ) (x : UnitAddCircle) :
    VerticalOscillation.circleDeriv 1 (fun _ : UnitAddCircle ↦ c) x = 0 := by
  rw [VerticalOscillation.circleDeriv_apply]
  exact deriv_const 0 c

private lemma sq_integral_abs_le_integral_sq {g : UnitAddCircle → ℝ} (hg : Continuous g) :
    (∫ x : UnitAddCircle, |g x|) ^ 2 ≤ ∫ x : UnitAddCircle, g x ^ 2 := by
  set m : ℝ := ∫ x : UnitAddCircle, |g x|
  have hnn : 0 ≤ ∫ x : UnitAddCircle, (|g x| - m) ^ 2 := integral_nonneg fun _ ↦ sq_nonneg _
  have hexp : (fun x : UnitAddCircle ↦ (|g x| - m) ^ 2) =
      fun x ↦ (g x ^ 2 - (2 * m) * |g x|) + m ^ 2 := funext fun x ↦ by
    rw [sub_sq, sq_abs]; ring
  have hsq_c : Continuous fun x : UnitAddCircle ↦ g x ^ 2 := hg.pow 2
  have hlin_c : Continuous fun x : UnitAddCircle ↦ (2 * m) * |g x| :=
    continuous_const.mul hg.abs
  rw [hexp, integral_add (f := fun x ↦ g x ^ 2 - (2 * m) * |g x|) (g := fun _ ↦ m ^ 2)
      (integrable_circle (hsq_c.sub hlin_c)) (integrable_circle continuous_const),
    integral_sub (f := fun x ↦ g x ^ 2) (g := fun x ↦ (2 * m) * |g x|)
      (integrable_circle hsq_c) (integrable_circle hlin_c),
    integral_const_mul, integral_const] at hnn
  simp only [Measure.real, measure_univ, ENNReal.toReal_one, one_smul] at hnn
  nlinarith

/-! ### Bridge bounds from free energy to background and velocity -/

section BridgeBounds

/-- Uniform Maxwell–Boltzmann background bounds
`exp (-√(2 ℰ(0))) ≤ exp (φ(t, x)) ≤ exp (√(2 ℰ(0)))` for all `t ≥ 0`. -/
theorem hasBackgroundBounds_exp_phi {ν ρMin ρMax M : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) :
    HasBackgroundBounds (fun t x ↦ Real.exp (φ t x))
      (Real.exp (-√(2 * coldIonFreeEnergy ρ u φ 0)))
      (Real.exp √(2 * coldIonFreeEnergy ρ u φ 0)) := by
  refine hasBackgroundBounds_iff.2 ⟨Real.exp_pos _, Real.exp_le_exp.2 ?_, fun t ht x ↦ ?_⟩
  · linarith [Real.sqrt_nonneg (2 * coldIonFreeEnergy ρ u φ 0)]
  · have hphi := abs_phi_le_coldIonAmp h hb ht x
    rw [coldIonAmp_def] at hphi
    rcases abs_le.1 hphi with ⟨hlo, hhi⟩
    exact ⟨Real.exp_le_exp.2 hlo, Real.exp_le_exp.2 hhi⟩

/-- Mean-value exponential perturbation bound `|exp z - 1| ≤ exp A * |z|` for `|z| ≤ A`. -/
theorem abs_exp_sub_one_le {z A : ℝ} (hz : |z| ≤ A) :
    |Real.exp z - 1| ≤ Real.exp A * |z| := by
  have h0_mem : (0 : ℝ) ∈ Icc (-A) A := ⟨by linarith [abs_nonneg z], (abs_nonneg z).trans hz⟩
  have hz_mem : z ∈ Icc (-A) A := abs_le.1 hz
  have hdiff : ∀ w ∈ Icc (-A) A, DifferentiableAt ℝ Real.exp w := fun _ _ ↦
    Real.differentiableAt_exp
  have hbound : ∀ w ∈ Icc (-A) A, ‖deriv Real.exp w‖ ≤ Real.exp A := fun w hw ↦ by
    rw [Real.deriv_exp, Real.norm_eq_abs, abs_of_pos (Real.exp_pos w)]
    exact Real.exp_le_exp.2 hw.2
  simpa only [Real.exp_zero, sub_zero, Real.norm_eq_abs] using
    (convex_Icc (-A) A).norm_image_sub_le_of_norm_deriv_le hdiff hbound h0_mem hz_mem

/-- `L^∞(𝕋)` background perturbation bound
`‖exp (φ t) - 1‖_{L^∞} ≤ exp (√(2 ℰ(0))) * √(2 ℰ(t))` for `t ≥ 0`. -/
theorem torusLInfNorm_exp_phi_sub_one_le_sqrt_energy {ν ρMin ρMax M : ℝ}
    {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) {t : ℝ} (ht : 0 ≤ t) :
    torusLInfNorm (fun x ↦ Real.exp (φ t x) - 1) ≤
      Real.exp √(2 * coldIonFreeEnergy ρ u φ 0) * √(2 * coldIonFreeEnergy ρ u φ t) := by
  refine UnitAddCircle.torusLInfNorm_le fun x ↦ ?_
  have hamp := abs_phi_le_coldIonAmp h hb ht x
  rw [coldIonAmp_def] at hamp
  have hsqrt := abs_phi_le_sqrt_two_energy h (fun y ↦ (hb.rho_pos ht y).le) ht x
  exact (abs_exp_sub_one_le hamp).trans
    (mul_le_mul_of_nonneg_left hsqrt (Real.exp_pos _).le)

/-- Exponential decay of the Maxwell–Boltzmann background perturbation: for `t ≥ 0`,
`‖exp (φ t) - 1‖_{L^∞} ≤ exp (√(2 ℰ(0))) * √(6 ℰ(0)) * exp (-(r / 2) * t)` where
`r = coldIonEnergyRate ν ρMin ρMax M (ℰ(0))`. -/
theorem torusLInfNorm_exp_phi_sub_one_exp_decay {ν ρMin ρMax M : ℝ}
    {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) {t : ℝ} (ht : 0 ≤ t) :
    torusLInfNorm (fun x ↦ Real.exp (φ t x) - 1) ≤
      Real.exp √(2 * coldIonFreeEnergy ρ u φ 0) * √(6 * coldIonFreeEnergy ρ u φ 0) *
        Real.exp (-(coldIonEnergyRate ν ρMin ρMax M (coldIonFreeEnergy ρ u φ 0) / 2) * t) := by
  set E₀ := coldIonFreeEnergy ρ u φ 0
  set r := coldIonEnergyRate ν ρMin ρMax M E₀
  have hE₀ : 0 ≤ E₀ := coldIonFreeEnergy_nonneg fun x ↦ (hb.rho_pos le_rfl x).le
  have hdec := coldIon_energy_exponential_decay_explicit h hb ht
  have h2E : 2 * coldIonFreeEnergy ρ u φ t ≤ 6 * E₀ * Real.exp (-r * t) := by linarith
  have hsqrt_le : √(2 * coldIonFreeEnergy ρ u φ t) ≤ √(6 * E₀) * Real.exp (-(r / 2) * t) := by
    have hsq_exp : Real.exp (-(r / 2) * t) ^ 2 = Real.exp (-r * t) := by
      rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
    calc √(2 * coldIonFreeEnergy ρ u φ t)
        ≤ √(6 * E₀ * Real.exp (-r * t)) := Real.sqrt_le_sqrt h2E
      _ = √(6 * E₀) * √(Real.exp (-r * t)) := Real.sqrt_mul (by linarith) _
      _ = √(6 * E₀) * Real.exp (-(r / 2) * t) := by
          rw [← hsq_exp, Real.sqrt_sq (Real.exp_pos _).le]
  calc torusLInfNorm (fun x ↦ Real.exp (φ t x) - 1)
      ≤ Real.exp √(2 * E₀) * √(2 * coldIonFreeEnergy ρ u φ t) :=
          torusLInfNorm_exp_phi_sub_one_le_sqrt_energy h hb ht
    _ ≤ Real.exp √(2 * E₀) * (√(6 * E₀) * Real.exp (-(r / 2) * t)) :=
          mul_le_mul_of_nonneg_left hsqrt_le (Real.exp_pos _).le
    _ = Real.exp √(2 * E₀) * √(6 * E₀) * Real.exp (-(r / 2) * t) := by ring

/-- Initial velocity `L^1(𝕋)` energy bound: `∫ |u(0, x)| dx ≤ √(2 ℰ(0) / ρMin)`. -/
theorem integral_abs_u0_le_sqrt_energy {ν ρMin ρMax M : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) :
    ∫ x : UnitAddCircle, |u 0 x| ≤ √(2 * coldIonFreeEnergy ρ u φ 0 / ρMin) := by
  have hρ_c : Continuous (ρ 0) :=
    continuous_slice h.isClassicalEulerPoisson.continuousOn_rho (mem_Ici.2 le_rfl)
  have hu_c : Continuous (u 0) :=
    continuous_slice h.isClassicalEulerPoisson.continuousOn_u (mem_Ici.2 le_rfl)
  have hφ_c : Continuous (φ 0) :=
    continuous_slice h.continuousOn_phi (mem_Ici.2 le_rfl)
  have hφx_c : Continuous (spaceDeriv φ 0) :=
    continuous_slice h.isClassicalEulerPoisson.continuousOn_spaceDeriv_phi (mem_Ici.2 le_rfl)
  have h_ent_c := TauCeti.PDE.continuous_maxwellBoltzmannU.comp hφ_c
  have h_int_le : ∫ x : UnitAddCircle, u 0 x ^ 2 ≤
      (2 / ρMin) * coldIonFreeEnergy ρ u φ 0 := by
    rw [coldIonFreeEnergy_def, ← integral_const_mul]
    refine integral_mono (integrable_circle (by fun_prop)) (integrable_circle (by fun_prop))
      fun x ↦ ?_
    have h_div : u 0 x ^ 2 ≤ (ρ 0 x / ρMin) * u 0 x ^ 2 :=
      le_mul_of_one_le_left (sq_nonneg _) ((one_le_div hb.rhoMin_pos).2 (hb.le_rho le_rfl x))
    have h_eq : (2 / ρMin) * ((1 / 2 : ℝ) * ρ 0 x * u 0 x ^ 2) =
        (ρ 0 x / ρMin) * u 0 x ^ 2 := by ring
    have h_nn : 0 ≤ (2 / ρMin) * ((1 / 2 : ℝ) * spaceDeriv φ 0 x ^ 2 +
        TauCeti.PDE.maxwellBoltzmannU (φ 0 x)) :=
      mul_nonneg (div_nonneg (by norm_num) hb.rhoMin_pos.le)
        (add_nonneg (mul_nonneg (by norm_num) (sq_nonneg _))
          (TauCeti.PDE.maxwellBoltzmannU_nonneg (φ 0 x)))
    nlinarith
  have hsq : (∫ x : UnitAddCircle, |u 0 x|) ^ 2 ≤ 2 * coldIonFreeEnergy ρ u φ 0 / ρMin := by
    calc (∫ x : UnitAddCircle, |u 0 x|) ^ 2
        ≤ ∫ x : UnitAddCircle, u 0 x ^ 2 := sq_integral_abs_le_integral_sq hu_c
      _ ≤ (2 / ρMin) * coldIonFreeEnergy ρ u φ 0 := h_int_le
      _ = 2 * coldIonFreeEnergy ρ u φ 0 / ρMin := by ring
  exact Real.le_sqrt_of_sq_le hsq

end BridgeBounds

/-! ### Cold-ion exponential convergence (Theorem `thm:ion`) -/

section ColdIonTheorem

/-- Exponential decay rate `r = generalDecayRate2 (coldIonEnergyRate ν ρMin ρMax M E₀ / 2) ν 1`
for Theorem `thm:ion`, depending only on `ν`, `ρMin`, `ρMax`, `M`, and `E₀`. -/
def coldIonDecayRate (ν ρMin ρMax M E₀ : ℝ) : ℝ :=
  generalDecayRate2 (coldIonEnergyRate ν ρMin ρMax M E₀ / 2) ν 1

theorem coldIonDecayRate_def (ν ρMin ρMax M E₀ : ℝ) :
    coldIonDecayRate ν ρMin ρMax M E₀ =
      generalDecayRate2 (coldIonEnergyRate ν ρMin ρMax M E₀ / 2) ν 1 := by
  unfold coldIonDecayRate; rfl

/-- Strict positivity `0 < coldIonDecayRate ν ρMin ρMax M E₀` when `0 < ν`, `0 < ρMin`, and
`0 < ρMax`. -/
theorem coldIonDecayRate_pos {ν ρMin ρMax M E₀ : ℝ}
    (hν : 0 < ν) (hρMin : 0 < ρMin) (hρMax : 0 < ρMax) :
    0 < coldIonDecayRate ν ρMin ρMax M E₀ :=
  generalDecayRate2_pos (half_pos (coldIonEnergyRate_pos hν hρMin hρMax)) hν one_pos

/-- Exponential decay prefactor for Theorem `thm:ion`, depending only on `ν`, `ρMin`, `ρMax`, `M`,
and `E₀`. -/
def coldIonDecayConst (ν ρMin ρMax M E₀ : ℝ) : ℝ :=
  max (Real.exp √(2 * E₀) * √(6 * E₀))
    (generalDecayConst2 ν (Real.exp √(2 * E₀) * √(6 * E₀)) ρMin ρMax M
      (Real.exp (-√(2 * E₀))) (Real.exp √(2 * E₀)) √(2 * E₀ / ρMin))

theorem coldIonDecayConst_def (ν ρMin ρMax M E₀ : ℝ) :
    coldIonDecayConst ν ρMin ρMax M E₀ =
      max (Real.exp √(2 * E₀) * √(6 * E₀))
        (generalDecayConst2 ν (Real.exp √(2 * E₀) * √(6 * E₀)) ρMin ρMax M
          (Real.exp (-√(2 * E₀))) (Real.exp √(2 * E₀)) √(2 * E₀ / ρMin)) := by
  unfold coldIonDecayConst; rfl

/-- Strict positivity `0 < coldIonDecayConst ν ρMin ρMax M E₀` when `0 < ν`, `0 < ρMin`,
`ρMin ≤ ρMax`, and `0 < M`. -/
theorem coldIonDecayConst_pos {ν ρMin ρMax M E₀ : ℝ}
    (hν : 0 < ν) (hρMin : 0 < ρMin) (hρ : ρMin ≤ ρMax) (hM : 0 < M) :
    0 < coldIonDecayConst ν ρMin ρMax M E₀ := by
  rw [coldIonDecayConst_def]
  refine lt_of_lt_of_le (generalDecayConst2_pos hν hρMin hρ hM (Real.exp_pos _) ?_ ?_ ?_)
    (le_max_right _ _)
  · exact Real.exp_le_exp.2 (by linarith [Real.sqrt_nonneg (2 * E₀)])
  · exact mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  · exact Real.sqrt_nonneg _

/-- Explicit global exponential convergence in `coldIonQuantNorm6` for any classical cold-ion
Euler–Poisson solution with uniform density and velocity-gradient bounds. -/
theorem coldIon_exponential_convergence_explicit {ν ρMin ρMax M : ℝ}
    {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) :
    ∀ t ≥ 0,
      coldIonQuantNorm6 (fun x ↦ ρ t x - 1) (u t) (spaceDeriv u t)
        (spaceDeriv φ t) (spaceDeriv (spaceDeriv φ) t) (fun x ↦ Real.exp (φ t x) - 1) ≤
        coldIonDecayConst ν ρMin ρMax M (coldIonFreeEnergy ρ u φ 0) *
          Real.exp (-coldIonDecayRate ν ρMin ρMax M (coldIonFreeEnergy ρ u φ 0) * t) := by
  set E₀ := coldIonFreeEnergy ρ u φ 0
  set C₁ := Real.exp √(2 * E₀) * √(6 * E₀)
  set r₁ := coldIonEnergyRate ν ρMin ρMax M E₀ / 2
  set cMin := Real.exp (-√(2 * E₀))
  set cMax := Real.exp √(2 * E₀)
  set r₂ := coldIonDecayRate ν ρMin ρMax M E₀
  set C₂ := coldIonDecayConst ν ρMin ρMax M E₀
  have hr₁ : 0 < r₁ :=
    half_pos (coldIonEnergyRate_pos h.isClassicalEulerPoisson.nu_pos hb.rhoMin_pos hb.rhoMax_pos)
  have hc : HasBackgroundBounds (fun t x ↦ Real.exp (φ t x)) cMin cMax :=
    hasBackgroundBounds_exp_phi h hb
  have hexp : ∀ τ ≥ 0, torusLInfNorm (fun x ↦ Real.exp (φ τ x) - 1) ≤ C₁ * Real.exp (-r₁ * τ) :=
    fun τ hτ ↦ torusLInfNorm_exp_phi_sub_one_exp_decay h hb hτ
  have hr₂_le_r₁ : r₂ ≤ r₁ := by
    have h1 : r₂ ≤ phaseDecayRate2 r₁ ν 1 := by
      rw [show r₂ = generalDecayRate2 r₁ ν 1 from coldIonDecayRate_def _ _ _ _ _,
        generalDecayRate2_def]
      exact min_le_left _ _
    exact h1.trans (by rw [phaseDecayRate2_def]; linarith [min_le_right (phaseLambda ν 1 / 4) r₁])
  intro t ht
  have hgen_raw := general_exponential_convergence_uniform h.isClassicalEulerPoisson hb hc one_pos
    hr₁ hexp t ht
  have hgen_le : generalDecayConst2 ν C₁ ρMin ρMax M cMin cMax (∫ y : UnitAddCircle, |u 0 y|) ≤
      C₂ := by
    refine (generalDecayConst2_mono_u0L1 (integral_abs_u0_le_sqrt_energy h hb)).trans ?_
    rw [show C₂ = coldIonDecayConst ν ρMin ρMax M E₀ from rfl, coldIonDecayConst_def]
    exact le_max_right _ _
  have hgen : generalQuantNorm5 (fun x ↦ ρ t x - 1) (u t) (spaceDeriv u t)
      (spaceDeriv φ t) (spaceDeriv (spaceDeriv φ) t) ≤ C₂ * Real.exp (-r₂ * t) := by
    rw [show generalDecayRate2 r₁ ν 1 = r₂ from (coldIonDecayRate_def _ _ _ _ _).symm] at hgen_raw
    exact hgen_raw.trans (mul_le_mul_of_nonneg_right hgen_le (Real.exp_pos _).le)
  obtain ⟨h₁, h₂, h₃, h₄, h₅⟩ := generalQuantNorm5_le_iff.1 hgen
  have hC₁_le_C₂ : C₁ ≤ C₂ := by
    rw [show C₂ = coldIonDecayConst ν ρMin ρMax M E₀ from rfl, coldIonDecayConst_def]
    exact le_max_left _ _
  have hexp_le : Real.exp (-r₁ * t) ≤ Real.exp (-r₂ * t) :=
    Real.exp_le_exp.2 (by nlinarith)
  have hC₁_nn : 0 ≤ C₁ := mul_nonneg (Real.exp_pos _).le (Real.sqrt_nonneg _)
  have h₆ : torusLInfNorm (fun x ↦ Real.exp (φ t x) - 1) ≤ C₂ * Real.exp (-r₂ * t) :=
    (hexp t ht).trans (mul_le_mul hC₁_le_C₂ hexp_le (Real.exp_pos _).le (hC₁_nn.trans hC₁_le_C₂))
  exact coldIonQuantNorm6_le h₁ h₂ h₃ h₄ h₅ h₆

/-- Theorem `thm:ion`: for fixed `ν > 0`, `0 < ρMin ≤ ρMax`, `M > 0`, and initial free energy
`E₀`, there exist `C > 0` and `r > 0` depending only on `(ν, ρMin, ρMax, M, E₀)` such that every
global classical cold-ion Euler–Poisson solution satisfying `HasDensityVelBounds ρ u ρMin ρMax M`
and `coldIonFreeEnergy ρ u φ 0 = E₀` converges exponentially to `(1, 0, 0, 0, 0, 0)` in
`coldIonQuantNorm6` at rate `r` with constant `C`. -/
theorem coldIon_exponential_convergence (ν ρMin ρMax M E₀ : ℝ)
    (hν : 0 < ν) (hρMin : 0 < ρMin) (hρ : ρMin ≤ ρMax) (hM : 0 < M) :
    ∃ C > 0, ∃ r > 0,
      ∀ ρ u φ : ℝ → UnitAddCircle → ℝ,
        IsClassicalColdIonEulerPoisson ν ρ u φ →
        HasDensityVelBounds ρ u ρMin ρMax M →
        coldIonFreeEnergy ρ u φ 0 = E₀ →
        ∀ t ≥ 0,
          coldIonQuantNorm6 (fun x ↦ ρ t x - 1) (u t) (spaceDeriv u t)
            (spaceDeriv φ t) (spaceDeriv (spaceDeriv φ) t) (fun x ↦ Real.exp (φ t x) - 1) ≤
            C * Real.exp (-r * t) :=
  ⟨coldIonDecayConst ν ρMin ρMax M E₀, coldIonDecayConst_pos hν hρMin hρ hM,
    coldIonDecayRate ν ρMin ρMax M E₀, coldIonDecayRate_pos hν hρMin (hρMin.trans_le hρ),
    fun _ _ _ h hb hE₀ t ht ↦ by
      simpa only [hE₀] using coldIon_exponential_convergence_explicit h hb t ht⟩

/-- Per-solution existential form of Theorem `thm:ion`: any classical cold-ion Euler–Poisson
solution with uniform density and velocity-gradient bounds converges exponentially to equilibrium
in `coldIonQuantNorm6`. -/
theorem IsClassicalColdIonEulerPoisson.exists_exponential_convergence
    {ν ρMin ρMax M : ℝ} {ρ u φ : ℝ → UnitAddCircle → ℝ}
    (h : IsClassicalColdIonEulerPoisson ν ρ u φ)
    (hb : HasDensityVelBounds ρ u ρMin ρMax M) :
    ∃ C > 0, ∃ r > 0, ∀ t ≥ 0,
      coldIonQuantNorm6 (fun x ↦ ρ t x - 1) (u t) (spaceDeriv u t)
        (spaceDeriv φ t) (spaceDeriv (spaceDeriv φ) t) (fun x ↦ Real.exp (φ t x) - 1) ≤
        C * Real.exp (-r * t) :=
  ⟨coldIonDecayConst ν ρMin ρMax M (coldIonFreeEnergy ρ u φ 0),
    coldIonDecayConst_pos h.isClassicalEulerPoisson.nu_pos hb.rhoMin_pos hb.rhoMin_le_rhoMax
      hb.M_pos,
    coldIonDecayRate ν ρMin ρMax M (coldIonFreeEnergy ρ u φ 0),
    coldIonDecayRate_pos h.isClassicalEulerPoisson.nu_pos hb.rhoMin_pos hb.rhoMax_pos,
    fun t ht ↦ coldIon_exponential_convergence_explicit h hb t ht⟩

end ColdIonTheorem

/-! ### Active non-vacuity witness -/

section Witness

/-- Active non-vacuity witness: the out-of-equilibrium damped constant-density cold-ion profile
`(1, exp (-t), 0)` with `ν = 1`, `ρMin = 1`, `ρMax = 1`, `M = 1`, and `E₀ = 1 / 2 > 0`
has initial `coldIonQuantNorm6` equal to `1 > 0` and instantiates both
`coldIon_exponential_convergence_explicit` and `coldIon_exponential_convergence`. -/
theorem coldIon_dampedConst_convergence_witness :
    let ρ : ℝ → UnitAddCircle → ℝ := fun _ _ ↦ 1
    let u : ℝ → UnitAddCircle → ℝ := fun t _ ↦ Real.exp (-t)
    let φ : ℝ → UnitAddCircle → ℝ := fun _ _ ↦ 0
    IsClassicalColdIonEulerPoisson 1 ρ u φ ∧
      HasDensityVelBounds ρ u 1 1 1 ∧
      coldIonFreeEnergy ρ u φ 0 = 1 / 2 ∧
      0 < coldIonFreeEnergy ρ u φ 0 ∧
      coldIonQuantNorm6 (fun x ↦ ρ 0 x - 1) (u 0) (spaceDeriv u 0)
        (spaceDeriv φ 0) (spaceDeriv (spaceDeriv φ) 0) (fun x ↦ Real.exp (φ 0 x) - 1) = 1 ∧
      0 < coldIonQuantNorm6 (fun x ↦ ρ 0 x - 1) (u 0) (spaceDeriv u 0)
        (spaceDeriv φ 0) (spaceDeriv (spaceDeriv φ) 0) (fun x ↦ Real.exp (φ 0 x) - 1) ∧
      (∀ t ≥ 0,
        coldIonQuantNorm6 (fun x ↦ ρ t x - 1) (u t) (spaceDeriv u t)
          (spaceDeriv φ t) (spaceDeriv (spaceDeriv φ) t) (fun x ↦ Real.exp (φ t x) - 1) ≤
          coldIonDecayConst 1 1 1 1 (1 / 2) *
            Real.exp (-coldIonDecayRate 1 1 1 1 (1 / 2) * t)) ∧
      (∃ C > 0, ∃ r > 0, ∀ t ≥ 0,
        coldIonQuantNorm6 (fun x ↦ ρ t x - 1) (u t) (spaceDeriv u t)
          (spaceDeriv φ t) (spaceDeriv (spaceDeriv φ) t) (fun x ↦ Real.exp (φ t x) - 1) ≤
          C * Real.exp (-r * t)) := by
  dsimp only
  have hsol_raw := isClassicalColdIonEulerPoisson_dampedConst one_pos
  have hsol : IsClassicalColdIonEulerPoisson 1 (fun _ _ ↦ 1) (fun t _ ↦ Real.exp (-t))
      (fun _ _ ↦ 0) := by
    simpa only [neg_one_mul] using hsol_raw
  have hb : HasDensityVelBounds (fun _ _ ↦ (1 : ℝ)) (fun t _ ↦ Real.exp (-t)) 1 1 1 :=
    hasDensityVelBounds_iff.2 ⟨one_pos, le_rfl, one_pos, fun _ _ _ ↦ ⟨le_rfl, le_rfl⟩,
      fun _ _ x ↦ by rw [UnitAddCircle.spaceDeriv_apply, circleDeriv_const, abs_zero]; norm_num⟩
  have hE0 : coldIonFreeEnergy (fun _ _ ↦ 1) (fun t _ ↦ Real.exp (-t)) (fun _ _ ↦ 0) 0 = 1 / 2 :=
    coldIonFreeEnergy_dampedConst_zero
  have hφx0 : spaceDeriv (fun _ _ ↦ (0 : ℝ)) 0 = fun _ ↦ 0 := funext fun x ↦ by
    rw [UnitAddCircle.spaceDeriv_apply, circleDeriv_const]
  have hnorm0 : coldIonQuantNorm6 (fun x ↦ (1 : ℝ) - 1) (fun _ ↦ Real.exp (-(0 : ℝ)))
      (spaceDeriv (fun t _ ↦ Real.exp (-t)) 0) (spaceDeriv (fun _ _ ↦ (0 : ℝ)) 0)
      (spaceDeriv (spaceDeriv (fun _ _ ↦ (0 : ℝ))) 0)
      (fun x ↦ Real.exp ((0 : ℝ)) - 1) = 1 := by
    rw [coldIonQuantNorm6_def, generalQuantNorm5_def,
      show spaceDeriv (fun t _ ↦ Real.exp (-t)) 0 = fun _ ↦ 0 from funext fun x ↦ by
        rw [UnitAddCircle.spaceDeriv_apply, circleDeriv_const],
      hφx0,
      show spaceDeriv (spaceDeriv (fun _ _ ↦ (0 : ℝ))) 0 = fun _ ↦ 0 from funext fun x ↦ by
        rw [UnitAddCircle.spaceDeriv_apply, hφx0, circleDeriv_const]]
    simp
  have h_ex := coldIon_exponential_convergence 1 1 1 1 (1 / 2) one_pos one_pos le_rfl one_pos
  obtain ⟨C, hC, r, hr, hbound⟩ := h_ex
  refine ⟨hsol, hb, hE0, by linarith, hnorm0, by linarith, fun t ht ↦ ?_,
    ⟨C, hC, r, hr, fun t ht ↦ hbound _ _ _ hsol hb hE0 t ht⟩⟩
  simpa only [hE0] using coldIon_exponential_convergence_explicit hsol hb t ht

end Witness

end Papers.arxiv_2506_07812
