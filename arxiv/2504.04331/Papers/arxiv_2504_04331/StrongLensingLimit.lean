module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Övgün, Mohsen Fathi, "Shedding Light on
   Gravity: Black Hole Shadows and Lensing Signatures in Lorentz Gauge Theory", arXiv:2504.04331
   (v2), https://arxiv.org/abs/2504.04331, DOI: https://doi.org/10.1016/j.nuclphysb.2025.117063.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Asymptotics.Defs
public import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
public import Papers.arxiv_2504_04331.Defs
public import Papers.arxiv_2504_04331.StrongLensing

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Section 6 (Asymptotic Limit): Strong Deflection Limit, `I_R`, `k_bar`, and Erratum 4c

Formalization of the remaining Section 6 strong-lensing asymptotics (`Eqs. (75)–(82)`,
`main.tex:730–799`) of Övgün and Fathi (`arXiv:2504.04331v2`) using standard Lean axioms:

- `lgtStrongImpact_asymptotic`: quadratic turning-point impact expansion
  `b(r₀) - b_c = (1/4) √(C(r_ph)/A(r_ph)) 𝔏'(r_ph) (r₀ - r_ph)² + O((r₀ - r_ph)³)` (`Eq. (75)`).
- `lgt_tendsto_x1_div_sqrt_b_sub`: ratio limit `x₁(r₀) / √(b(r₀)/b_c - 1)` as `r₀ → r_ph⁺`
  (`Eq. (77)`).
- `lgt_tendsto_ID_asymptotic`: divergent-integral limit `I_D(r₀) + A₀ ln(b(r₀)/b_c - 1) → A₀ ln 6`
  (`Eq. (78)`).
- `lgtRegularIntegrand`, `lgtRegularIntegral_eq`, `lgtStrongKbar`, `lgtStrongDeflection_asymptotic`:
  exact analytic regular integral `I_R(A₀) = 4 |A₀| ln(3 - √3)`, strong-deflection offset
  `k_bar(A₀)`, and full logarithmic deflection limit `α(r₀) + A₀ ln(b(r₀)/b_c - 1) → k_bar(A₀)`
  via dominated convergence.
- `lgtRegularIntegral_one_bounds`, `lgtStrongKbar_one_bounds`: rigorous Schwarzschild (`A₀ = ±1`)
  bounds `0.9496 < I_R(1) < 0.94961` and `-0.40024 < k_bar(1) < -0.40022`.
- `paperIRIntegrand`, `erratum4c_IR_integrand_counterexample`: Erratum 4c counterexamples for
  `Eq. (81)`.
-/

public section

open Asymptotics Filter MeasureTheory Set TopologicalSpace
open scoped Topology

noncomputable section

namespace Papers.arxiv_2504_04331

section StrongImpactAndDivAsymptotics

private lemma lgt_rph_pos {A₀ mS mP : ℝ} (hA : A₀ ≠ 0) (hmS : 0 < mS) (hmP : mP ≠ 0) :
    0 < lgtPhotonRadius A₀ mS mP :=
  lgtPhotonRadius_pos hA hmS hmP

private lemma lgt_horizon_eq_two_thirds_rph (A₀ mS mP : ℝ) :
    lgtHorizon A₀ mS mP = 2 / 3 * lgtPhotonRadius A₀ mS mP := by
  rw [lgtHorizon_eq_mass, lgtPhotonRadius_eq_mass]
  ring

private lemma lgt_strongImpact_pos {A₀ mS mP r₀ : ℝ} (hA : A₀ ≠ 0) (hmS : 0 < mS)
    (hmP : mP ≠ 0) (hr₀ : lgtPhotonRadius A₀ mS mP < r₀) :
    0 < strongImpactAt (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2) r₀ := by
  have hr_pos : 0 < r₀ := (lgt_rph_pos hA hmS hmP).trans hr₀
  have hrh : lgtHorizon A₀ mS mP < r₀ :=
    (lgtHorizon_lt_lgtPhotonRadius hA hmS hmP).trans hr₀
  have hf_pos : 0 < lgtLapse A₀ mS mP r₀ := (lgtLapse_pos_iff hA hmP hr_pos).mpr hrh
  rw [strongImpactAt_def]
  exact Real.sqrt_pos.mpr (div_pos (sq_pos_of_ne_zero hr_pos.ne') hf_pos)

private lemma lgt_strongImpact_div_bc_gt_one {A₀ mS mP r₀ : ℝ} (hA : 0 < A₀) (hmS : 0 < mS)
    (hmP : mP ≠ 0) (hr₀ : lgtPhotonRadius A₀ mS mP < r₀) :
    1 < strongImpactAt (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2) r₀ / lgtCriticalImpact A₀ mS mP := by
  have hr_pos : 0 < r₀ := (lgt_rph_pos hA.ne' hmS hmP).trans hr₀
  have hrh : lgtHorizon A₀ mS mP < r₀ :=
    (lgtHorizon_lt_lgtPhotonRadius hA.ne' hmS hmP).trans hr₀
  have hbc : 0 < lgtCriticalImpact A₀ mS mP := lgtCriticalImpact_pos hA hmS hmP
  have hb : 0 < strongImpactAt (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2) r₀ :=
    lgt_strongImpact_pos hA.ne' hmS hmP hr₀
  have hsq := lgt_impactSq_div_bcSq_sub_one hA.ne' hmS.ne' hmP hr_pos hrh
  have hnum : 0 < (r₀ - lgtPhotonRadius A₀ mS mP) ^ 2 * (r₀ + 2 * lgtPhotonRadius A₀ mS mP) :=
    mul_pos (sq_pos_of_ne_zero (sub_ne_zero.mpr hr₀.ne'))
      (add_pos hr_pos (mul_pos two_pos (lgt_rph_pos hA.ne' hmS hmP)))
  have hden : 0 < 3 * (lgtPhotonRadius A₀ mS mP) ^ 2 * (r₀ - lgtHorizon A₀ mS mP) :=
    mul_pos (mul_pos (by norm_num) (sq_pos_of_ne_zero (lgt_rph_pos hA.ne' hmS hmP).ne'))
      (sub_pos.mpr hrh)
  have hq_sq : 1 < (strongImpactAt (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2) r₀ /
      lgtCriticalImpact A₀ mS mP) ^ 2 := by
    rw [div_pow]
    linarith [div_pos hnum hden]
  nlinarith [div_pos hb hbc]

private lemma lgt_strongImpact_div_bc_sub_one {A₀ mS mP r₀ : ℝ} (hA : 0 < A₀) (hmS : 0 < mS)
    (hmP : mP ≠ 0) (hr₀ : lgtPhotonRadius A₀ mS mP < r₀) :
    let b := strongImpactAt (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2) r₀
    let b_c := lgtCriticalImpact A₀ mS mP
    let r_ph := lgtPhotonRadius A₀ mS mP
    b / b_c - 1 =
      (r₀ - r_ph) ^ 2 * (r₀ + 2 * r_ph) /
        (3 * r_ph ^ 2 * (r₀ - lgtHorizon A₀ mS mP) * (b / b_c + 1)) := by
  dsimp only
  set b := strongImpactAt (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2) r₀
  set b_c := lgtCriticalImpact A₀ mS mP
  set r_ph := lgtPhotonRadius A₀ mS mP
  have hr_pos : 0 < r₀ := (lgt_rph_pos hA.ne' hmS hmP).trans hr₀
  have hrh : lgtHorizon A₀ mS mP < r₀ :=
    (lgtHorizon_lt_lgtPhotonRadius hA.ne' hmS hmP).trans hr₀
  have hbc : 0 < b_c := lgtCriticalImpact_pos hA hmS hmP
  have hb : 0 < b := lgt_strongImpact_pos hA.ne' hmS hmP hr₀
  have hadd : b / b_c + 1 ≠ 0 := (add_pos (div_pos hb hbc) one_pos).ne'
  have hsq := lgt_impactSq_div_bcSq_sub_one hA.ne' hmS.ne' hmP hr_pos hrh
  rw [← div_pow] at hsq
  have hmul : (b / b_c - 1) * (b / b_c + 1) =
      (r₀ - r_ph) ^ 2 * (r₀ + 2 * r_ph) / (3 * r_ph ^ 2 * (r₀ - lgtHorizon A₀ mS mP)) := by
    linear_combination hsq
  calc b / b_c - 1
      = ((b / b_c - 1) * (b / b_c + 1)) / (b / b_c + 1) := by field_simp [hadd]
    _ = ((r₀ - r_ph) ^ 2 * (r₀ + 2 * r_ph) /
          (3 * r_ph ^ 2 * (r₀ - lgtHorizon A₀ mS mP))) / (b / b_c + 1) := by rw [hmul]
    _ = (r₀ - r_ph) ^ 2 * (r₀ + 2 * r_ph) /
          (3 * r_ph ^ 2 * (r₀ - lgtHorizon A₀ mS mP) * (b / b_c + 1)) := by
        rw [div_div]

private lemma lgt_strongImpact_continuousAt_rph {A₀ mS mP : ℝ} (hA : 0 < A₀) (hmS : 0 < mS)
    (hmP : mP ≠ 0) :
    ContinuousAt (strongImpactAt (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2))
      (lgtPhotonRadius A₀ mS mP) := by
  have h := lgt_strongImpactAt_rph hA hmS hmP
  rw [ContinuousAt, h.1]
  exact h.2

/-- Asymptotic expansion of `b(r₀)` near the photon sphere (`Eq. (75)`):
`b(r₀) - b_c = (1 / 4) √(C(r_ph) / A(r_ph)) 𝔏'(r_ph) (r₀ - r_ph)² + O((r₀ - r_ph)³)`. -/
theorem lgtStrongImpact_asymptotic {A₀ mS mP : ℝ} (hA : 0 < A₀) (hmS : 0 < mS) (hmP : mP ≠ 0) :
    let r_ph := lgtPhotonRadius A₀ mS mP
    let b_c := lgtCriticalImpact A₀ mS mP
    let coeff := (1 / 4 : ℝ) *
      Real.sqrt (r_ph ^ 2 / lgtLapse A₀ mS mP r_ph) *
        deriv (strongMetricLogDeriv (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2)) r_ph
    (fun r₀ : ℝ ↦
        strongImpactAt (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2) r₀ - b_c - coeff * (r₀ - r_ph) ^ 2)
      =O[𝓝 r_ph] fun r₀ : ℝ ↦ (r₀ - r_ph) ^ 3 := by
  dsimp only
  set r_ph := lgtPhotonRadius A₀ mS mP
  set b_c := lgtCriticalImpact A₀ mS mP
  set r_h := lgtHorizon A₀ mS mP
  set b : ℝ → ℝ := strongImpactAt (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2)
  have hrph : 0 < r_ph := lgt_rph_pos hA.ne' hmS hmP
  have hbc : 0 < b_c := lgtCriticalImpact_pos hA hmS hmP
  have hL6 : deriv (strongMetricLogDeriv (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2)) r_ph =
      6 / r_ph ^ 2 :=
    (lgt_rph_sq_deriv_logDeriv hA.ne' hmS.ne' hmP).1
  have hsqrt_bc : Real.sqrt (r_ph ^ 2 / lgtLapse A₀ mS mP r_ph) = b_c := by
    rw [← lgtShadowH2_apply, lgtShadowH2_lgtPhotonRadius hA.ne' hmS.ne' hmP, Real.sqrt_sq hbc.le]
  have hcoeff : (1 / 4 : ℝ) * Real.sqrt (r_ph ^ 2 / lgtLapse A₀ mS mP r_ph) *
      deriv (strongMetricLogDeriv (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2)) r_ph =
      3 * b_c / (2 * r_ph ^ 2) := by
    rw [hsqrt_bc, hL6]
    field_simp [hrph.ne']
    norm_num
  rw [hcoeff]
  let K : ℝ := b_c * (32 / r_ph ^ 3 + 39 / (2 * r_ph ^ 3))
  refine Asymptotics.IsBigO.of_bound K ?_
  have hIoo : Ioo ((3 / 4 : ℝ) * r_ph) ((5 / 4 : ℝ) * r_ph) ∈ 𝓝 r_ph :=
    isOpen_Ioo.mem_nhds ⟨by linarith, by linarith⟩
  filter_upwards [hIoo] with r₀ hr₀
  have hr_pos : 0 < r₀ := lt_trans (by positivity) hr₀.1
  have hrh : r_h < r₀ := by
    have hrhe : r_h = 2 / 3 * r_ph := lgt_horizon_eq_two_thirds_rph A₀ mS mP
    linarith [hr₀.1]
  have hrh_sub : r_ph / 12 ≤ r₀ - r_h := by
    have hrhe : r_h = 2 / 3 * r_ph := lgt_horizon_eq_two_thirds_rph A₀ mS mP
    linarith [hr₀.1]
  have hb_nonneg : 0 ≤ b r₀ := by
    dsimp only [b]
    rw [strongImpactAt_def]
    exact Real.sqrt_nonneg _
  have hQ1 : 1 ≤ b r₀ / b_c + 1 := by
    linarith [div_nonneg hb_nonneg hbc.le]
  have hQ_ne : b r₀ / b_c + 1 ≠ 0 := (by linarith : 0 < b r₀ / b_c + 1).ne'
  have hsq := lgt_impactSq_div_bcSq_sub_one hA.ne' hmS.ne' hmP hr_pos hrh
  change (b r₀) ^ 2 / b_c ^ 2 - 1 =
    (r₀ - r_ph) ^ 2 * (r₀ + 2 * r_ph) / (3 * r_ph ^ 2 * (r₀ - r_h)) at hsq
  have hdiff_alg : b r₀ - b_c - 3 * b_c / (2 * r_ph ^ 2) * (r₀ - r_ph) ^ 2 =
      (r₀ - r_ph) ^ 3 * b_c *
        (-(8 / (3 * r_ph ^ 2 * (r₀ - r_h) * (b r₀ / b_c + 1))) -
          3 / (2 * r_ph ^ 2) *
            ((r₀ + 2 * r_ph) / (3 * r_ph ^ 2 * (r₀ - r_h) * (b r₀ / b_c + 1) ^ 2)) *
            (r₀ - r_ph)) := by
    set Q := b r₀ / b_c + 1
    set D := 3 * r_ph ^ 2 * (r₀ - r_h)
    have hD_ne : D ≠ 0 := by positivity [sub_pos.mpr hrh]
    have hrhe : r_h = 2 / 3 * r_ph := lgt_horizon_eq_two_thirds_rph A₀ mS mP
    have h1 : (b r₀ / b_c) ^ 2 - 1 = (r₀ - r_ph) ^ 2 * (r₀ + 2 * r_ph) / D := by
      rw [div_pow]; exact hsq
    have hQsub : b r₀ / b_c - 1 = (r₀ - r_ph) ^ 2 * (r₀ + 2 * r_ph) / (D * Q) := by
      have hprod : (b r₀ / b_c - 1) * Q = (b r₀ / b_c) ^ 2 - 1 := by dsimp only [Q]; ring
      rw [h1] at hprod
      rw [eq_div_of_mul_eq hQ_ne hprod, div_div]
    have hQ_m2 : Q - 2 = (r₀ - r_ph) ^ 2 * (r₀ + 2 * r_ph) / (D * Q) := by
      dsimp only [Q]
      simpa [show b r₀ / b_c + 1 - 2 = b r₀ / b_c - 1 by ring] using hQsub
    have hfrac : b r₀ - b_c = b_c * (b r₀ / b_c - 1) := by field_simp [hbc.ne']
    have hnum_id : 2 * r_ph ^ 2 * (r₀ + 2 * r_ph) - 6 * D =
        -16 * r_ph ^ 2 * (r₀ - r_ph) := by
      dsimp only [D]
      rw [hrhe]
      ring
    calc b r₀ - b_c - 3 * b_c / (2 * r_ph ^ 2) * (r₀ - r_ph) ^ 2
        = b_c * (r₀ - r_ph) ^ 2 * ((r₀ + 2 * r_ph) / (D * Q) - 3 / (2 * r_ph ^ 2)) := by
            rw [hfrac, hQsub]; ring
      _ = b_c * (r₀ - r_ph) ^ 2 *
            ((2 * r_ph ^ 2 * (r₀ + 2 * r_ph) - 3 * D * Q) / (2 * r_ph ^ 2 * D * Q)) := by
            congr 1; field_simp [hrph.ne', hD_ne, hQ_ne]
      _ = b_c * (r₀ - r_ph) ^ 2 *
            (((2 * r_ph ^ 2 * (r₀ + 2 * r_ph) - 6 * D) - 3 * D * (Q - 2)) /
              (2 * r_ph ^ 2 * D * Q)) := by
            congr 2; ring
      _ = b_c * (r₀ - r_ph) ^ 2 *
            ((-16 * r_ph ^ 2 * (r₀ - r_ph) -
              3 * D * ((r₀ - r_ph) ^ 2 * (r₀ + 2 * r_ph) / (D * Q))) /
                (2 * r_ph ^ 2 * D * Q)) := by
            rw [hnum_id, hQ_m2]
      _ = (r₀ - r_ph) ^ 3 * b_c *
            (-(8 / (D * Q)) - 3 / (2 * r_ph ^ 2) * ((r₀ + 2 * r_ph) / (D * Q ^ 2)) *
              (r₀ - r_ph)) := by
            field_simp [hrph.ne', hD_ne, hQ_ne]; ring
  have hΔ_abs : |r₀ - r_ph| ≤ r_ph / 4 := abs_le.mpr ⟨by linarith [hr₀.1], by linarith [hr₀.2]⟩
  have hr2_pos : 0 < r₀ + 2 * r_ph := by linarith
  have hr2_le : r₀ + 2 * r_ph ≤ 13 / 4 * r_ph := by linarith [hr₀.2]
  have hden1 : r_ph ^ 3 / 4 ≤ 3 * r_ph ^ 2 * (r₀ - r_h) * (b r₀ / b_c + 1) := by
    have h1 : r_ph ^ 3 / 4 ≤ 3 * r_ph ^ 2 * (r₀ - r_h) := by
      nlinarith [sq_pos_of_ne_zero hrph.ne']
    nlinarith [mul_nonneg (by positivity : 0 ≤ 3 * r_ph ^ 2 * (r₀ - r_h))
      (by linarith : 0 ≤ b r₀ / b_c)]
  have hden2 : r_ph ^ 3 / 4 ≤ 3 * r_ph ^ 2 * (r₀ - r_h) * (b r₀ / b_c + 1) ^ 2 := by
    have hsq1 : 1 ≤ (b r₀ / b_c + 1) ^ 2 := by nlinarith
    have h1 : r_ph ^ 3 / 4 ≤ 3 * r_ph ^ 2 * (r₀ - r_h) := by
      nlinarith [sq_pos_of_ne_zero hrph.ne']
    nlinarith [show 0 ≤ 3 * r_ph ^ 2 * (r₀ - r_h) by positivity]
  have hb1 : |8 / (3 * r_ph ^ 2 * (r₀ - r_h) * (b r₀ / b_c + 1))| ≤ 32 / r_ph ^ 3 := by
    rw [abs_of_pos (by positivity)]
    calc 8 / (3 * r_ph ^ 2 * (r₀ - r_h) * (b r₀ / b_c + 1))
        ≤ 8 / (r_ph ^ 3 / 4) := div_le_div_of_nonneg_left (by norm_num) (by positivity) hden1
      _ = 32 / r_ph ^ 3 := by ring
  have hb2 : |3 / (2 * r_ph ^ 2) *
        ((r₀ + 2 * r_ph) / (3 * r_ph ^ 2 * (r₀ - r_h) * (b r₀ / b_c + 1) ^ 2)) *
        (r₀ - r_ph)| ≤ 39 / (2 * r_ph ^ 3) := by
    rw [abs_mul, abs_mul, abs_of_pos (by positivity), abs_of_pos (by positivity)]
    calc 3 / (2 * r_ph ^ 2) *
          ((r₀ + 2 * r_ph) / (3 * r_ph ^ 2 * (r₀ - r_h) * (b r₀ / b_c + 1) ^ 2)) * |r₀ - r_ph|
        ≤ 3 / (2 * r_ph ^ 2) * ((13 / 4 * r_ph) / (r_ph ^ 3 / 4)) * (r_ph / 4) := by
          gcongr
      _ = 39 / (8 * r_ph ^ 3) := by field_simp [hrph.ne']; ring
      _ ≤ 39 / (2 * r_ph ^ 3) := by
          gcongr
          linarith [pow_pos hrph 3]
  have htri : |-(8 / (3 * r_ph ^ 2 * (r₀ - r_h) * (b r₀ / b_c + 1))) -
      3 / (2 * r_ph ^ 2) *
        ((r₀ + 2 * r_ph) / (3 * r_ph ^ 2 * (r₀ - r_h) * (b r₀ / b_c + 1) ^ 2)) *
        (r₀ - r_ph)| ≤ 32 / r_ph ^ 3 + 39 / (2 * r_ph ^ 3) := by
    refine (abs_sub _ _).trans ?_
    rw [abs_neg]
    exact add_le_add hb1 hb2
  rw [hdiff_alg, Real.norm_eq_abs, Real.norm_eq_abs, abs_mul, abs_mul, abs_pow,
    abs_of_pos hbc]
  calc |r₀ - r_ph| ^ 3 * b_c *
        |-(8 / (3 * r_ph ^ 2 * (r₀ - r_h) * (b r₀ / b_c + 1))) -
          3 / (2 * r_ph ^ 2) *
            ((r₀ + 2 * r_ph) / (3 * r_ph ^ 2 * (r₀ - r_h) * (b r₀ / b_c + 1) ^ 2)) *
            (r₀ - r_ph)|
      ≤ |r₀ - r_ph| ^ 3 * b_c * (32 / r_ph ^ 3 + 39 / (2 * r_ph ^ 3)) := by gcongr
    _ = K * |r₀ - r_ph| ^ 3 := by dsimp only [K]; ring

/-- Asymptotic ratio limit for `x₁(r₀) / √(b(r₀) / b_c - 1)` as `r₀ → r_ph⁺` (`Eq. (77)`). -/
theorem lgt_tendsto_x1_div_sqrt_b_sub {A₀ mS mP : ℝ} (hA : 0 < A₀) (hmS : 0 < mS) (hmP : mP ≠ 0) :
    let r_ph := lgtPhotonRadius A₀ mS mP
    let b_c := lgtCriticalImpact A₀ mS mP
    let rhsCoeff := 2 * r_ph ^ 2 * r_ph *
      Real.sqrt (deriv (strongMetricLogDeriv (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2)) r_ph) /
        (lgtLapse A₀ mS mP r_ph)⁻¹
    Tendsto
      (fun r₀ : ℝ ↦
        lgtTsukX1 A₀ mS mP r₀ /
          Real.sqrt (strongImpactAt (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2) r₀ / b_c - 1))
      (𝓝[>] r_ph) (𝓝 rhsCoeff) := by
  dsimp only
  set r_ph := lgtPhotonRadius A₀ mS mP
  set b_c := lgtCriticalImpact A₀ mS mP
  set r_h := lgtHorizon A₀ mS mP
  set b : ℝ → ℝ := strongImpactAt (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2)
  have hrph : 0 < r_ph := lgt_rph_pos hA.ne' hmS hmP
  have hL6 : deriv (strongMetricLogDeriv (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2)) r_ph =
      6 / r_ph ^ 2 :=
    (lgt_rph_sq_deriv_logDeriv hA.ne' hmS.ne' hmP).1
  have hf_ph : lgtLapse A₀ mS mP r_ph = 1 / (3 * A₀ ^ 2) :=
    lgtLapse_lgtPhotonRadius hA.ne' hmS.ne' hmP
  have hrhs_eq : 2 * r_ph ^ 2 * r_ph *
      Real.sqrt (deriv (strongMetricLogDeriv (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2)) r_ph) /
        (lgtLapse A₀ mS mP r_ph)⁻¹ =
      (2 * r_ph / A₀ ^ 2) / Real.sqrt (3 / (2 * r_ph ^ 2)) := by
    rw [hL6, hf_ph, Real.sqrt_div (by norm_num), Real.sqrt_sq hrph.le,
      Real.sqrt_div (by norm_num), Real.sqrt_mul (by norm_num), Real.sqrt_sq hrph.le]
    have h2 : Real.sqrt 2 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    have h6 : Real.sqrt 6 = Real.sqrt 2 * Real.sqrt 3 := by
      rw [← Real.sqrt_mul (by norm_num)]; norm_num
    rw [h6]
    field_simp [hA.ne', hrph.ne', h2, h3]
    rw [Real.sq_sqrt (by norm_num)]
  rw [hrhs_eq]
  let g : ℝ → ℝ := fun r₀ ↦
    (2 * r₀ / A₀ ^ 2) /
      Real.sqrt ((r₀ + 2 * r_ph) / (3 * r_ph ^ 2 * (r₀ - r_h) * (b r₀ / b_c + 1)))
  have hev : (fun r₀ ↦ lgtTsukX1 A₀ mS mP r₀ / Real.sqrt (b r₀ / b_c - 1)) =ᶠ[𝓝[>] r_ph] g := by
    filter_upwards [self_mem_nhdsWithin] with r₀ hr₀
    have hr₀_gt : r_ph < r₀ := hr₀
    have hr_pos : 0 < r₀ := hrph.trans hr₀_gt
    have hsub_pos : 0 < r₀ - r_ph := sub_pos.mpr hr₀_gt
    have hfrac_pos : 0 < (r₀ + 2 * r_ph) / (3 * r_ph ^ 2 * (r₀ - r_h) * (b r₀ / b_c + 1)) := by
      have hrh : r_h < r₀ := (lgtHorizon_lt_lgtPhotonRadius hA.ne' hmS hmP).trans hr₀_gt
      have hb_pos : 0 < b r₀ := lgt_strongImpact_pos hA.ne' hmS hmP hr₀_gt
      have hbc : 0 < b_c := lgtCriticalImpact_pos hA hmS hmP
      positivity
    rw [lgtTsukX1_eq_factor hA.ne' hr_pos.ne', lgt_strongImpact_div_bc_sub_one hA hmS hmP hr₀_gt,
      show lgtPhotonRadius A₀ mS mP = r_ph from rfl,
      show lgtHorizon A₀ mS mP = r_h from rfl,
      show lgtCriticalImpact A₀ mS mP = b_c from rfl,
      show strongImpactAt (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2) r₀ = b r₀ from rfl,
      mul_div_assoc ((r₀ - r_ph) ^ 2), Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hsub_pos.le]
    dsimp only [g]
    field_simp [hsub_pos.ne', (Real.sqrt_pos.mpr hfrac_pos).ne']
  have hb_cont : ContinuousAt b r_ph := lgt_strongImpact_continuousAt_rph hA hmS hmP
  have hr_h_ne : r_ph - r_h ≠ 0 := (sub_pos.mpr (lgtHorizon_lt_lgtPhotonRadius hA.ne' hmS hmP)).ne'
  have hbc_ne : b_c ≠ 0 := (lgtCriticalImpact_pos hA hmS hmP).ne'
  have hb_at : b r_ph = b_c := (lgt_strongImpactAt_rph hA hmS hmP).1
  have hQ_at : b r_ph / b_c + 1 = 2 := by rw [hb_at, div_self hbc_ne]; norm_num
  have hQ_ne : b r_ph / b_c + 1 ≠ 0 := by rw [hQ_at]; norm_num
  have hden_ne : 3 * r_ph ^ 2 * (r_ph - r_h) * (b r_ph / b_c + 1) ≠ 0 :=
    mul_ne_zero (mul_ne_zero (mul_ne_zero (by norm_num) (pow_ne_zero 2 hrph.ne')) hr_h_ne) hQ_ne
  have hrad_cont : ContinuousAt
      (fun r₀ ↦ (r₀ + 2 * r_ph) / (3 * r_ph ^ 2 * (r₀ - r_h) * (b r₀ / b_c + 1))) r_ph :=
    (continuousAt_id.add continuousAt_const).div
      ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).mul
        ((hb_cont.div_const b_c).add continuousAt_const)) hden_ne
  have hrhe : r_ph - r_h = r_ph / 3 := by
    rw [show r_h = 2 / 3 * r_ph from lgt_horizon_eq_two_thirds_rph A₀ mS mP]
    ring
  have hrad_at : (r_ph + 2 * r_ph) / (3 * r_ph ^ 2 * (r_ph - r_h) * (b r_ph / b_c + 1)) =
      3 / (2 * r_ph ^ 2) := by
    rw [hrhe, hQ_at]
    field_simp [hrph.ne']
    ring
  have hsqrt_cont : ContinuousAt
      (fun r₀ ↦ Real.sqrt ((r₀ + 2 * r_ph) / (3 * r_ph ^ 2 * (r₀ - r_h) * (b r₀ / b_c + 1))))
      r_ph :=
    Real.continuous_sqrt.continuousAt.comp hrad_cont
  have hs_ne : Real.sqrt
      ((r_ph + 2 * r_ph) / (3 * r_ph ^ 2 * (r_ph - r_h) * (b r_ph / b_c + 1))) ≠ 0 := by
    rw [hrad_at]
    exact (Real.sqrt_pos.mpr (by positivity)).ne'
  have hg_cont : ContinuousAt g r_ph :=
    ((continuousAt_id.const_mul 2).div_const (A₀ ^ 2)).div hsqrt_cont hs_ne
  have hg_at : g r_ph = (2 * r_ph / A₀ ^ 2) / Real.sqrt (3 / (2 * r_ph ^ 2)) := by
    dsimp only [g]
    rw [hrad_at]
  rw [← hg_at]
  exact (hg_cont.tendsto.mono_left nhdsWithin_le_nhds).congr' hev.symm

/-- Divergent strong-lensing integral asymptotic (`Eq. (78)`):
`I_D(r₀) + A₀ ln(b(r₀) / b_c - 1) → A₀ ln 6` as `r₀ → r_ph⁺` (`0 < A₀`). -/
theorem lgt_tendsto_ID_asymptotic {A₀ mS mP : ℝ} (hA : 0 < A₀) (hmS : 0 < mS) (hmP : mP ≠ 0) :
    let r_ph := lgtPhotonRadius A₀ mS mP
    let b_c := lgtCriticalImpact A₀ mS mP
    Tendsto
      (fun r₀ : ℝ ↦
        strongDivIntegral (lgtTsukX1 A₀ mS mP r₀) (lgtTsukX2 A₀ mS mP r₀) r₀ +
          A₀ * Real.log (strongImpactAt (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2) r₀ / b_c - 1))
      (𝓝[>] r_ph) (𝓝 (A₀ * Real.log 6)) := by
  dsimp only
  set r_ph := lgtPhotonRadius A₀ mS mP
  set b_c := lgtCriticalImpact A₀ mS mP
  set r_h := lgtHorizon A₀ mS mP
  set b : ℝ → ℝ := strongImpactAt (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2)
  set x₁ : ℝ → ℝ := fun r₀ ↦ lgtTsukX1 A₀ mS mP r₀
  set x₂ : ℝ → ℝ := fun r₀ ↦ lgtTsukX2 A₀ mS mP r₀
  have hrph : 0 < r_ph := lgt_rph_pos hA.ne' hmS hmP
  have hbc : 0 < b_c := lgtCriticalImpact_pos hA hmS hmP
  have hmem_Ioo : Ioo r_ph ((3 / 2 : ℝ) * r_ph) ∈ 𝓝[>] r_ph :=
    Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by linarith : r_ph < (3 / 2 : ℝ) * r_ph)))
  have hx₁_cont : ContinuousAt x₁ r_ph := by
    have heq : x₁ =ᶠ[𝓝 r_ph] fun r₀ ↦ 2 * r₀ * (r₀ - r_ph) / A₀ ^ 2 := by
      filter_upwards [isOpen_ne.mem_nhds hrph.ne'] with r₀ hr₀
      exact lgtTsukX1_eq_factor hA.ne' hr₀
    have h : ContinuousAt (fun r₀ ↦ 2 * r₀ * (r₀ - r_ph) / A₀ ^ 2) r_ph := by fun_prop
    exact h.congr_of_eventuallyEq heq
  have hx₂_cont : ContinuousAt x₂ r_ph := by
    have heq : x₂ =ᶠ[𝓝 r_ph] fun r₀ ↦ r₀ * (2 * r_ph - r₀) / A₀ ^ 2 := by
      filter_upwards [isOpen_ne.mem_nhds hrph.ne'] with r₀ hr₀
      exact lgtTsukX2_eq_factor hA.ne' hr₀
    have h : ContinuousAt (fun r₀ ↦ r₀ * (2 * r_ph - r₀) / A₀ ^ 2) r_ph := by fun_prop
    exact h.congr_of_eventuallyEq heq
  let p1 : ℝ → ℝ := fun r₀ ↦
    (4 * r₀ / Real.sqrt (x₂ r₀) - 4 * A₀) *
      Real.log ((Real.sqrt (x₂ r₀) + Real.sqrt (x₁ r₀ + x₂ r₀)) / Real.sqrt (x₁ r₀))
  have hp1_tend : Tendsto p1 (𝓝[>] r_ph) (𝓝 0) := by
    have hlog_mul : Tendsto (fun r₀ : ℝ ↦ (r₀ - r_ph) * Real.log (r₀ - r_ph)) (𝓝[>] r_ph)
        (𝓝 0) := by
      have hsub : Tendsto (fun r₀ : ℝ ↦ r₀ - r_ph) (𝓝[>] r_ph) (𝓝[>] (0 : ℝ)) := by
        refine tendsto_nhdsWithin_iff.mpr ⟨?_, ?_⟩
        · have hsub0 : ContinuousAt (fun r₀ : ℝ ↦ r₀ - r_ph) r_ph := by fun_prop
          simpa [sub_self] using hsub0.tendsto.mono_left nhdsWithin_le_nhds
        · filter_upwards [self_mem_nhdsWithin] with r₀ hr₀
          exact sub_pos.mpr hr₀
      have ht := (tendsto_log_mul_rpow_nhdsGT_zero one_pos).comp hsub
      refine ht.congr' ?_
      filter_upwards [self_mem_nhdsWithin] with r₀ _
      simp [Real.rpow_one, mul_comm]
    let c₂ : ℝ → ℝ := fun r₀ ↦
      Real.log (Real.sqrt (x₂ r₀) + Real.sqrt (x₁ r₀ + x₂ r₀)) -
        (1 / 2 : ℝ) * Real.log (2 * r₀ / A₀ ^ 2)
    have hx₁_at : x₁ r_ph = 0 := by
      rw [show x₁ r_ph = lgtTsukX1 A₀ mS mP r_ph from rfl, lgtTsukX1_eq_factor hA.ne' hrph.ne',
        sub_self, mul_zero, zero_div]
    have hx₂_at : x₂ r_ph = r_ph ^ 2 / A₀ ^ 2 := by
      rw [show x₂ r_ph = lgtTsukX2 A₀ mS mP r_ph from rfl, lgtTsukX2_eq_factor hA.ne' hrph.ne']
      ring
    have hx₂_pos_at : 0 < x₂ r_ph := by rw [hx₂_at]; positivity
    have hc₂_cont : ContinuousAt c₂ r_ph := by
      have hs2 : ContinuousAt (fun r₀ ↦ Real.sqrt (x₂ r₀)) r_ph :=
        Real.continuous_sqrt.continuousAt.comp hx₂_cont
      have hs12 : ContinuousAt (fun r₀ ↦ Real.sqrt (x₁ r₀ + x₂ r₀)) r_ph :=
        Real.continuous_sqrt.continuousAt.comp (hx₁_cont.fun_add hx₂_cont)
      have hsum_ne : Real.sqrt (x₂ r_ph) + Real.sqrt (x₁ r_ph + x₂ r_ph) ≠ 0 := by
        rw [hx₁_at, zero_add]
        positivity [Real.sqrt_pos.mpr hx₂_pos_at]
      have hlog1 : ContinuousAt
          (fun r₀ ↦ Real.log (Real.sqrt (x₂ r₀) + Real.sqrt (x₁ r₀ + x₂ r₀))) r_ph :=
        (hs2.fun_add hs12).log hsum_ne
      have hlin : ContinuousAt (fun r₀ ↦ 2 * r₀ / A₀ ^ 2) r_ph := by fun_prop
      have hlog2 : ContinuousAt (fun r₀ ↦ Real.log (2 * r₀ / A₀ ^ 2)) r_ph :=
        hlin.log (by positivity)
      exact hlog1.fun_sub (continuousAt_const.fun_mul hlog2)
    have hΔc₂ : Tendsto (fun r₀ ↦ (r₀ - r_ph) * c₂ r₀) (𝓝[>] r_ph) (𝓝 0) := by
      have hsub0 : Tendsto (fun r₀ ↦ r₀ - r_ph) (𝓝[>] r_ph) (𝓝 0) := by
        have hc0 : ContinuousAt (fun r₀ : ℝ ↦ r₀ - r_ph) r_ph := by fun_prop
        simpa [sub_self] using hc0.tendsto.mono_left nhdsWithin_le_nhds
      simpa using hsub0.mul (hc₂_cont.tendsto.mono_left nhdsWithin_le_nhds)
    have hΔL : Tendsto
        (fun r₀ ↦ (r₀ - r_ph) *
          Real.log ((Real.sqrt (x₂ r₀) + Real.sqrt (x₁ r₀ + x₂ r₀)) / Real.sqrt (x₁ r₀)))
        (𝓝[>] r_ph) (𝓝 0) := by
      have hcomb := hΔc₂.sub (hlog_mul.const_mul (1 / 2 : ℝ))
      norm_num at hcomb
      refine hcomb.congr' ?_
      filter_upwards [hmem_Ioo] with r₀ hr₀
      have hr₀_pos : 0 < r₀ := hrph.trans hr₀.1
      have h2r_pos : 0 < 2 * r_ph - r₀ := by linarith [hr₀.2]
      have hx₂_pos : 0 < x₂ r₀ := by
        rw [show x₂ r₀ = lgtTsukX2 A₀ mS mP r₀ from rfl,
          lgtTsukX2_eq_factor hA.ne' hr₀_pos.ne']
        exact div_pos (mul_pos hr₀_pos h2r_pos) (pow_pos hA 2)
      have hsub_pos : 0 < r₀ - r_ph := sub_pos.mpr hr₀.1
      have hx₁_eq : x₁ r₀ = (2 * r₀ / A₀ ^ 2) * (r₀ - r_ph) := by
        rw [show x₁ r₀ = lgtTsukX1 A₀ mS mP r₀ from rfl, lgtTsukX1_eq_factor hA.ne' hr₀_pos.ne']
        ring
      have hx₁_pos : 0 < x₁ r₀ := by rw [hx₁_eq]; positivity
      have hnum_pos : 0 < Real.sqrt (x₂ r₀) + Real.sqrt (x₁ r₀ + x₂ r₀) :=
        add_pos (Real.sqrt_pos.mpr hx₂_pos) (Real.sqrt_pos.mpr (add_pos hx₁_pos hx₂_pos))
      have hlog_x1 : Real.log (Real.sqrt (x₁ r₀)) =
          (1 / 2 : ℝ) * Real.log (2 * r₀ / A₀ ^ 2) + (1 / 2 : ℝ) * Real.log (r₀ - r_ph) := by
        rw [Real.sqrt_eq_rpow, Real.log_rpow hx₁_pos, hx₁_eq,
          Real.log_mul (by positivity) hsub_pos.ne']
        ring
      rw [Real.log_div hnum_pos.ne' (Real.sqrt_pos.mpr hx₁_pos).ne', hlog_x1]
      dsimp only [c₂]
      ring
    have hq₁_eq : ∀ r₀ ∈ Ioo r_ph ((3 / 2 : ℝ) * r_ph),
        4 * r₀ / Real.sqrt (x₂ r₀) - 4 * A₀ =
          (r₀ - r_ph) *
            (8 * A₀ / ((2 * r_ph - r₀) * (Real.sqrt (r₀ / (2 * r_ph - r₀)) + 1))) := by
      intro r₀ hr₀
      have hr₀_pos : 0 < r₀ := hrph.trans hr₀.1
      have h2r_pos : 0 < 2 * r_ph - r₀ := by linarith [hr₀.2]
      have hx₂_eq : x₂ r₀ = r₀ * (2 * r_ph - r₀) / A₀ ^ 2 :=
        lgtTsukX2_eq_factor hA.ne' hr₀_pos.ne'
      set S : ℝ := Real.sqrt (r₀ * (2 * r_ph - r₀))
      have hS_pos : 0 < S := Real.sqrt_pos.mpr (mul_pos hr₀_pos h2r_pos)
      have hx₂_s : Real.sqrt (x₂ r₀) = S / A₀ := by
        rw [hx₂_eq, Real.sqrt_div (by positivity), Real.sqrt_sq hA.le]
      have hr_div_s : Real.sqrt (r₀ / (2 * r_ph - r₀)) = S / (2 * r_ph - r₀) := by
        rw [Real.sqrt_div hr₀_pos.le, show S = Real.sqrt r₀ * Real.sqrt (2 * r_ph - r₀) from
            Real.sqrt_mul hr₀_pos.le _]
        have hs2 : Real.sqrt (2 * r_ph - r₀) ≠ 0 := (Real.sqrt_pos.mpr h2r_pos).ne'
        field_simp [hs2]
        rw [Real.sq_sqrt h2r_pos.le]
      have hden_id : (2 * r_ph - r₀) * (Real.sqrt (r₀ / (2 * r_ph - r₀)) + 1) =
          S + (2 * r_ph - r₀) := by
        rw [hr_div_s]
        field_simp [h2r_pos.ne']
      have hden_ne : S + (2 * r_ph - r₀) ≠ 0 := (add_pos hS_pos h2r_pos).ne'
      have hlhs : 4 * r₀ / (S / A₀) - 4 * A₀ = 4 * A₀ * (r₀ - S) / S := by
        field_simp [hA.ne', hS_pos.ne']
      have hsq : S ^ 2 = r₀ * (2 * r_ph - r₀) :=
        Real.sq_sqrt (mul_pos hr₀_pos h2r_pos).le
      have hmul : 4 * A₀ * (r₀ - S) * (S + (2 * r_ph - r₀)) = 8 * A₀ * (r₀ - r_ph) * S := by
        calc 4 * A₀ * (r₀ - S) * (S + (2 * r_ph - r₀))
            = 8 * A₀ * (r₀ - r_ph) * S + 4 * A₀ * (r₀ * (2 * r_ph - r₀) - S ^ 2) := by ring
          _ = 8 * A₀ * (r₀ - r_ph) * S := by rw [hsq, sub_self, mul_zero, add_zero]
      rw [hx₂_s, hden_id, hlhs, mul_div_assoc', div_eq_div_iff hS_pos.ne' hden_ne]
      linarith [hmul]
    let f_pre : ℝ → ℝ := fun r₀ ↦
      8 * A₀ / ((2 * r_ph - r₀) * (Real.sqrt (r₀ / (2 * r_ph - r₀)) + 1))
    have hf_pre_cont : ContinuousAt f_pre r_ph := by
      have h2r_ne : 2 * r_ph - r_ph ≠ 0 := by linarith
      have hdiv_cont : ContinuousAt (fun r₀ ↦ r₀ / (2 * r_ph - r₀)) r_ph :=
        continuousAt_id.div (continuousAt_const.sub continuousAt_id) h2r_ne
      have hs_cont : ContinuousAt (fun r₀ ↦ Real.sqrt (r₀ / (2 * r_ph - r₀))) r_ph :=
        Real.continuous_sqrt.continuousAt.comp hdiv_cont
      have hden_ne : (2 * r_ph - r_ph) * (Real.sqrt (r_ph / (2 * r_ph - r_ph)) + 1) ≠ 0 :=
        mul_ne_zero h2r_ne (add_pos_of_nonneg_of_pos (Real.sqrt_nonneg _) one_pos).ne'
      exact continuousAt_const.div ((continuousAt_const.sub continuousAt_id).mul
        (hs_cont.add continuousAt_const)) hden_ne
    have hprod := (hf_pre_cont.tendsto.mono_left nhdsWithin_le_nhds).mul hΔL
    rw [mul_zero] at hprod
    refine hprod.congr' ?_
    filter_upwards [hmem_Ioo] with r₀ hr₀
    dsimp only [p1, f_pre]
    rw [hq₁_eq r₀ hr₀]
    ring
  let p2 : ℝ → ℝ := fun r₀ ↦
    4 * A₀ * Real.log ((Real.sqrt (x₂ r₀) + Real.sqrt (x₁ r₀ + x₂ r₀)) / Real.sqrt (x₁ r₀)) +
      A₀ * Real.log (b r₀ / b_c - 1)
  have hp2_tend : Tendsto p2 (𝓝[>] r_ph) (𝓝 (A₀ * Real.log 6)) := by
    let Q : ℝ → ℝ := fun r₀ ↦
      (Real.sqrt (x₂ r₀) + Real.sqrt (x₁ r₀ + x₂ r₀)) ^ 4 * (r₀ + 2 * r_ph) /
        ((2 * r₀ / A₀ ^ 2) ^ 2 * (3 * r_ph ^ 2 * (r₀ - r_h) * (b r₀ / b_c + 1)))
    have hb_cont : ContinuousAt b r_ph := lgt_strongImpact_continuousAt_rph hA hmS hmP
    have hrhe : r_ph - r_h = r_ph / 3 := by
      rw [show r_h = 2 / 3 * r_ph from lgt_horizon_eq_two_thirds_rph A₀ mS mP]
      ring
    have hb_at : b r_ph = b_c := (lgt_strongImpactAt_rph hA hmS hmP).1
    have hQ_at_term : b r_ph / b_c + 1 = 2 := by rw [hb_at, div_self hbc.ne']; norm_num
    have hden_ne : (2 * r_ph / A₀ ^ 2) ^ 2 *
        (3 * r_ph ^ 2 * (r_ph - r_h) * (b r_ph / b_c + 1)) ≠ 0 := by
      rw [hrhe, hQ_at_term]
      positivity
    have hQ_cont : ContinuousAt Q r_ph := by
      have hs2 := Real.continuous_sqrt.continuousAt.comp hx₂_cont
      have hs12 := Real.continuous_sqrt.continuousAt.comp (hx₁_cont.add hx₂_cont)
      exact (((hs2.add hs12).pow 4).mul (continuousAt_id.add continuousAt_const)).div
        ((((continuousAt_id.const_mul 2).div_const _).pow 2).mul
          ((continuousAt_const.mul (continuousAt_id.sub continuousAt_const)).mul
            ((hb_cont.div_const _).add continuousAt_const))) hden_ne
    have hQ_at : Q r_ph = 6 := by
      have hx₁0 : x₁ r_ph = 0 := by
        rw [show x₁ r_ph = lgtTsukX1 A₀ mS mP r_ph from rfl, lgtTsukX1_eq_factor hA.ne' hrph.ne',
          sub_self, mul_zero, zero_div]
      have hx₂0 : Real.sqrt (x₂ r_ph) = r_ph / A₀ := by
        rw [show x₂ r_ph = lgtTsukX2 A₀ mS mP r_ph from rfl, lgtTsukX2_eq_factor hA.ne' hrph.ne',
          show r_ph * (2 * r_ph - r_ph) / A₀ ^ 2 = (r_ph / A₀) ^ 2 by ring,
          Real.sqrt_sq (div_pos hrph hA).le]
      dsimp only [Q]
      rw [hx₁0, zero_add, hx₂0, hrhe, hQ_at_term]
      field_simp [hA.ne', hrph.ne']
      norm_num
    have hlog_tend : Tendsto (fun r₀ ↦ A₀ * Real.log (Q r₀)) (𝓝[>] r_ph)
        (𝓝 (A₀ * Real.log 6)) := by
      have hlog := (Real.continuousAt_log (by rw [hQ_at]; norm_num)).comp hQ_cont
      rw [← hQ_at]
      exact (continuousAt_const.fun_mul hlog).tendsto.mono_left nhdsWithin_le_nhds
    refine hlog_tend.congr' ?_
    filter_upwards [hmem_Ioo] with r₀ hr₀
    have hr₀_pos : 0 < r₀ := hrph.trans hr₀.1
    have hrh : r_h < r₀ := (lgtHorizon_lt_lgtPhotonRadius hA.ne' hmS hmP).trans hr₀.1
    have h2r_pos : 0 < 2 * r_ph - r₀ := by linarith [hr₀.2]
    have hx₂_pos : 0 < x₂ r₀ := by
      rw [show x₂ r₀ = lgtTsukX2 A₀ mS mP r₀ from rfl,
        lgtTsukX2_eq_factor hA.ne' hr₀_pos.ne']
      exact div_pos (mul_pos hr₀_pos h2r_pos) (pow_pos hA 2)
    have hsub_pos : 0 < r₀ - r_ph := sub_pos.mpr hr₀.1
    have hx₁_eq : x₁ r₀ = (2 * r₀ / A₀ ^ 2) * (r₀ - r_ph) := by
      rw [show x₁ r₀ = lgtTsukX1 A₀ mS mP r₀ from rfl, lgtTsukX1_eq_factor hA.ne' hr₀_pos.ne']
      ring
    have hx₁_pos : 0 < x₁ r₀ := by rw [hx₁_eq]; positivity
    have hsum_pos : 0 < Real.sqrt (x₂ r₀) + Real.sqrt (x₁ r₀ + x₂ r₀) :=
      add_pos (Real.sqrt_pos.mpr hx₂_pos) (Real.sqrt_pos.mpr (add_pos hx₁_pos hx₂_pos))
    have hbc_sub_pos : 0 < b r₀ / b_c - 1 :=
      sub_pos.mpr (lgt_strongImpact_div_bc_gt_one hA hmS hmP hr₀.1)
    have hbc_sub_eq := lgt_strongImpact_div_bc_sub_one hA hmS hmP hr₀.1
    change b r₀ / b_c - 1 = (r₀ - r_ph) ^ 2 * (r₀ + 2 * r_ph) /
        (3 * r_ph ^ 2 * (r₀ - r_h) * (b r₀ / b_c + 1)) at hbc_sub_eq
    have harg_eq :
        ((Real.sqrt (x₂ r₀) + Real.sqrt (x₁ r₀ + x₂ r₀)) / Real.sqrt (x₁ r₀)) ^ 4 *
            (b r₀ / b_c - 1) =
          Q r₀ := by
      dsimp only [Q]
      rw [hbc_sub_eq, div_pow, show (Real.sqrt (x₁ r₀)) ^ 4 = (x₁ r₀) ^ 2 by
        rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, Real.sq_sqrt hx₁_pos.le], hx₁_eq]
      have hden_ne' : 3 * r_ph ^ 2 * (r₀ - r_h) * (b r₀ / b_c + 1) ≠ 0 := by
        have hb_pos := lgt_strongImpact_pos hA.ne' hmS hmP hr₀.1
        positivity
      field_simp [hA.ne', hr₀_pos.ne', hsub_pos.ne', hden_ne']
    dsimp only [p2]
    rw [← harg_eq, Real.log_mul (by positivity) hbc_sub_pos.ne', Real.log_pow]
    push_cast
    ring
  have hsum := hp1_tend.add hp2_tend
  rw [zero_add] at hsum
  refine hsum.congr' ?_
  filter_upwards [hmem_Ioo] with r₀ hr₀
  have hr₀_pos : 0 < r₀ := hrph.trans hr₀.1
  have h2r_pos : 0 < 2 * r_ph - r₀ := by linarith [hr₀.2]
  have hx₂_pos : 0 < x₂ r₀ := by
    rw [show x₂ r₀ = lgtTsukX2 A₀ mS mP r₀ from rfl,
      lgtTsukX2_eq_factor hA.ne' hr₀_pos.ne']
    exact div_pos (mul_pos hr₀_pos h2r_pos) (pow_pos hA 2)
  have hx₁_pos : 0 < x₁ r₀ := by
    rw [show x₁ r₀ = lgtTsukX1 A₀ mS mP r₀ from rfl,
      lgtTsukX1_eq_factor hA.ne' hr₀_pos.ne']
    exact div_pos (mul_pos (mul_pos two_pos hr₀_pos) (sub_pos.mpr hr₀.1)) (pow_pos hA 2)
  rw [strongDivIntegral_eq hx₁_pos hx₂_pos hr₀_pos.le]
  dsimp only [p1, p2]
  ring

end StrongImpactAndDivAsymptotics

section RegularIntegralAndFullLimit

/-- Regular strong-lensing integrand at the photon sphere (`0 < z < 1`):
`f(z, r_ph) - f₀(z, r_ph) = 2 √3 |A₀| / (z √(3 - 2 z)) - 2 |A₀| / z`. -/
def lgtRegularIntegrand (A₀ z : ℝ) : ℝ :=
  2 * Real.sqrt 3 * |A₀| / (z * Real.sqrt (3 - 2 * z)) - 2 * |A₀| / z

theorem lgtRegularIntegrand_def (A₀ z : ℝ) :
    lgtRegularIntegrand A₀ z =
      2 * Real.sqrt 3 * |A₀| / (z * Real.sqrt (3 - 2 * z)) - 2 * |A₀| / z := by rfl

/-- Exact cancellation of the `1/z` singularity on `z ∈ Ioc 0 1`:
`lgtRegularIntegrand A₀ z = 4 |A₀| / (√(3 - 2z) (√3 + √(3 - 2z)))`. -/
theorem lgtRegularIntegrand_eq_smooth {A₀ z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) :
    lgtRegularIntegrand A₀ z =
      4 * |A₀| / (Real.sqrt (3 - 2 * z) * (Real.sqrt 3 + Real.sqrt (3 - 2 * z))) := by
  have hz_pos : 0 < z := hz.1
  have h32 : 0 < 3 - 2 * z := by linarith [hz.2]
  have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
  have hs32 : 0 < Real.sqrt (3 - 2 * z) := Real.sqrt_pos.mpr h32
  have hsum : 0 < Real.sqrt 3 + Real.sqrt (3 - 2 * z) := add_pos hs3 hs32
  have hdiff_sq : (Real.sqrt 3 - Real.sqrt (3 - 2 * z)) * (Real.sqrt 3 + Real.sqrt (3 - 2 * z)) =
      2 * z := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sq_sqrt h32.le]
  rw [lgtRegularIntegrand_def]
  field_simp [hz_pos.ne', hs32.ne', hsum.ne']
  linear_combination 2 * |A₀| * hdiff_sq

/-- `lgtRegularIntegrand A₀ z` matches `f(z, r_ph) - f₀(z, r_ph)` on `(0, 1)`. -/
theorem lgtRegularIntegrand_eq_tsukamoto_sub {A₀ mS mP z : ℝ} (hA : A₀ ≠ 0) (hmS : 0 < mS)
    (hmP : mP ≠ 0) (hz : z ∈ Ioo (0 : ℝ) 1) :
    let r_ph := lgtPhotonRadius A₀ mS mP
    tsukamotoIntegrand (lgtLapse A₀ mS mP) (fun r ↦ (lgtLapse A₀ mS mP r)⁻¹) (fun r ↦ r ^ 2)
        r_ph z -
      strongDivIntegrand (lgtTsukX1 A₀ mS mP r_ph) (lgtTsukX2 A₀ mS mP r_ph) r_ph z =
        lgtRegularIntegrand A₀ z := by
  dsimp only
  set r_ph := lgtPhotonRadius A₀ mS mP
  have hrph : 0 < r_ph := lgt_rph_pos hA hmS hmP
  have hz_pos : 0 < z := hz.1
  have hz_ne1 : z ≠ 1 := hz.2.ne
  have h1z : 0 < 1 - z := sub_pos.mpr hz.2
  have hrh : lgtHorizon A₀ mS mP < r_ph / (1 - z) := by
    have hlt := lgtHorizon_lt_lgtPhotonRadius hA hmS hmP
    have hle : r_ph < r_ph / (1 - z) := (lt_div_iff₀ h1z).mpr (by nlinarith)
    exact hlt.trans hle
  have hfz : lgtLapse A₀ mS mP (r_ph / (1 - z)) ≠ 0 :=
    ((lgtLapse_pos_iff hA hmP (div_pos hrph h1z)).mpr hrh).ne'
  have hG : tsukamotoG (lgtLapse A₀ mS mP) (fun r ↦ (lgtLapse A₀ mS mP r)⁻¹)
      (fun r ↦ r ^ 2) r_ph z =
      (r_ph * z / (Real.sqrt 3 * |A₀|)) ^ 2 * (3 - 2 * z) := by
    rw [tsukamotoG_lgt_eq hA hrph.ne' hz_ne1 hfz, lgtTsukPoly_eq_factor hA hrph.ne',
      show lgtPhotonRadius A₀ mS mP = r_ph from rfl, sub_self, zero_mul, zero_add]
    rw [div_pow, mul_pow, mul_pow,
      show (Real.sqrt 3) ^ 2 = 3 from Real.sq_sqrt (by norm_num), sq_abs]
    ring
  have hx1 : lgtTsukX1 A₀ mS mP r_ph = 0 := by
    rw [lgtTsukX1_eq_factor hA hrph.ne', sub_self, mul_zero, zero_div]
  have hx2 : lgtTsukX2 A₀ mS mP r_ph = r_ph ^ 2 / A₀ ^ 2 := by
    rw [lgtTsukX2_eq_factor hA hrph.ne']
    ring
  have hnum_nn : 0 ≤ r_ph * z / (Real.sqrt 3 * |A₀|) := by positivity
  have hnum2_nn : 0 ≤ r_ph * z / |A₀| := by positivity
  rw [tsukamotoIntegrand_def, strongDivIntegrand_def, lgtRegularIntegrand_def, hG, hx1, hx2,
    zero_mul, zero_add, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hnum_nn,
    show r_ph ^ 2 / A₀ ^ 2 * z ^ 2 = (r_ph * z / |A₀|) ^ 2 by rw [← sq_abs A₀]; ring,
    Real.sqrt_sq hnum2_nn]
  have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hs32 : Real.sqrt (3 - 2 * z) ≠ 0 := (Real.sqrt_pos.mpr (by linarith [hz.2])).ne'
  have hAabs : |A₀| ≠ 0 := abs_ne_zero.mpr hA
  field_simp [hrph.ne', hz_pos.ne', hAabs, hs3, hs32]

/-- Regular part of the strong-lensing integral `I_R(A₀) = ∫_0^1 lgtRegularIntegrand A₀ z dz`. -/
def lgtRegularIntegral (A₀ : ℝ) : ℝ :=
  ∫ z in (0 : ℝ)..1, lgtRegularIntegrand A₀ z

theorem lgtRegularIntegral_def (A₀ : ℝ) :
    lgtRegularIntegral A₀ = ∫ z in (0 : ℝ)..1, lgtRegularIntegrand A₀ z := by rfl

private lemma lgtRegularIntegrand_bound {A₀ z : ℝ} (hz : z ∈ Ioc (0 : ℝ) 1) :
    ‖lgtRegularIntegrand A₀ z‖ ≤ 4 * |A₀| := by
  rw [lgtRegularIntegrand_eq_smooth hz, Real.norm_eq_abs]
  have h32_ge : 1 ≤ 3 - 2 * z := by linarith [hz.2]
  have hs32_ge : 1 ≤ Real.sqrt (3 - 2 * z) := by
    simpa using Real.sqrt_le_sqrt h32_ge
  have hden_ge : 1 ≤ Real.sqrt (3 - 2 * z) * (Real.sqrt 3 + Real.sqrt (3 - 2 * z)) := by
    have hsum_ge : 1 ≤ Real.sqrt 3 + Real.sqrt (3 - 2 * z) := by
      linarith [Real.sqrt_nonneg 3]
    nlinarith
  have hnonneg :
      0 ≤ 4 * |A₀| / (Real.sqrt (3 - 2 * z) * (Real.sqrt 3 + Real.sqrt (3 - 2 * z))) :=
    div_nonneg (by positivity) (by linarith)
  rw [abs_of_nonneg hnonneg]
  exact div_le_self (by positivity) hden_ge

private lemma lgtRegularIntegrand_intervalIntegrable (A₀ : ℝ) :
    IntervalIntegrable (lgtRegularIntegrand A₀) volume 0 1 := by
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
  have hmeas : Measurable (lgtRegularIntegrand A₀) := by
    change Measurable fun z : ℝ ↦
      2 * Real.sqrt 3 * |A₀| / (z * Real.sqrt (3 - 2 * z)) - 2 * |A₀| / z
    fun_prop
  refine ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ 4 * |A₀|)
      (Icc 0 1)).integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono' hmeas.aestronglyMeasurable
    ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  exact lgtRegularIntegrand_bound hz

/-- Exact analytic evaluation of `I_R(A₀)` (`main.tex:755, 785`):
`I_R(A₀) = 4 |A₀| ln(3 - √3)`. -/
theorem lgtRegularIntegral_eq (A₀ : ℝ) :
    lgtRegularIntegral A₀ = 4 * |A₀| * Real.log (3 - Real.sqrt 3) := by
  let u : ℝ → ℝ := fun z ↦ Real.sqrt 3 + Real.sqrt (3 - 2 * z)
  let F : ℝ → ℝ := fun z ↦ -(4 * |A₀|) * Real.log (u z)
  have hu_pos : ∀ z : ℝ, 0 < u z := fun z ↦
    add_pos_of_pos_of_nonneg (Real.sqrt_pos.mpr (by norm_num)) (Real.sqrt_nonneg _)
  have hu_cont : Continuous u :=
    continuous_const.add ((continuous_const.sub (continuous_const.mul continuous_id)).sqrt)
  have hF_cont : Continuous F :=
    continuous_const.mul (hu_cont.log fun z ↦ (hu_pos z).ne')
  have hderiv : ∀ z ∈ Ioo (0 : ℝ) 1, HasDerivAt F (lgtRegularIntegrand A₀ z) z := by
    intro z hz
    have h32 : 0 < 3 - 2 * z := by linarith [hz.2]
    have harg : HasDerivAt (fun t : ℝ ↦ 3 - 2 * t) (-2) z := by
      have h2 := (hasDerivAt_id z).const_mul 2
      simpa using ((hasDerivAt_const z (3 : ℝ)).fun_sub h2).congr_deriv (by norm_num)
    have hsqrt_d : HasDerivAt (fun t : ℝ ↦ Real.sqrt (3 - 2 * t))
        (-(1 / Real.sqrt (3 - 2 * z))) z := by
      refine ((Real.hasDerivAt_sqrt h32.ne').comp z harg).congr_deriv ?_
      ring
    have hud : HasDerivAt u (-(1 / Real.sqrt (3 - 2 * z))) z :=
      ((hasDerivAt_const z (Real.sqrt 3)).fun_add hsqrt_d).congr_deriv (zero_add _)
    have hlog := (hud.log (hu_pos z).ne').const_mul (-(4 * |A₀|))
    refine hlog.congr_deriv ?_
    rw [lgtRegularIntegrand_eq_smooth ⟨hz.1, hz.2.le⟩]
    have hs32 : Real.sqrt (3 - 2 * z) ≠ 0 := (Real.sqrt_pos.mpr h32).ne'
    have hu_ne : u z ≠ 0 := (hu_pos z).ne'
    dsimp only [u] at hu_ne ⊢
    field_simp [hs32, hu_ne]
  have ha : Tendsto F (𝓝[>] (0 : ℝ)) (𝓝 (F 0)) :=
    hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hb : Tendsto F (𝓝[<] (1 : ℝ)) (𝓝 (F 1)) :=
    hF_cont.continuousAt.tendsto.mono_left nhdsWithin_le_nhds
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_tendsto zero_lt_one
    hderiv (lgtRegularIntegrand_intervalIntegrable A₀) ha hb
  rw [lgtRegularIntegral_def, hint]
  have hu0 : u 0 = 2 * Real.sqrt 3 := by dsimp only [u]; norm_num; ring
  have hu1 : u 1 = Real.sqrt 3 + 1 := by dsimp only [u]; norm_num
  have h2s3_pos : 0 < 2 * Real.sqrt 3 := by positivity
  have hs3_1_pos : 0 < Real.sqrt 3 + 1 := add_pos (Real.sqrt_pos.mpr (by norm_num)) one_pos
  have hfrac : 2 * Real.sqrt 3 / (Real.sqrt 3 + 1) = 3 - Real.sqrt 3 := by
    field_simp [hs3_1_pos.ne']
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3)]
  dsimp only [F]
  rw [hu0, hu1, show -(4 * |A₀|) * Real.log (Real.sqrt 3 + 1) -
      -(4 * |A₀|) * Real.log (2 * Real.sqrt 3) =
      4 * |A₀| * (Real.log (2 * Real.sqrt 3) - Real.log (Real.sqrt 3 + 1)) by ring,
    ← Real.log_div h2s3_pos.ne' hs3_1_pos.ne', hfrac]

/-- Strong-lensing offset `k_bar(A₀) = |A₀| ln 6 + I_R(A₀) - π` (`Eq. (79b)` / `(80b)`). -/
def lgtStrongKbar (A₀ : ℝ) : ℝ :=
  |A₀| * Real.log 6 + lgtRegularIntegral A₀ - Real.pi

theorem lgtStrongKbar_def (A₀ : ℝ) :
    lgtStrongKbar A₀ = |A₀| * Real.log 6 + lgtRegularIntegral A₀ - Real.pi := by rfl

theorem lgtStrongKbar_eq (A₀ : ℝ) :
    lgtStrongKbar A₀ =
      |A₀| * Real.log 6 + 4 * |A₀| * Real.log (3 - Real.sqrt 3) - Real.pi := by
  rw [lgtStrongKbar_def, lgtRegularIntegral_eq]

/-- Reflection symmetry `α(-A₀, r₀) = α(A₀, r₀)` since `lgtLapse` depends only on `A₀²`. -/
theorem strongDeflectionAngle_neg_A0 (A₀ mS mP r₀ : ℝ) :
    strongDeflectionAngle (lgtLapse (-A₀) mS mP) (fun r ↦ (lgtLapse (-A₀) mS mP r)⁻¹)
        (fun r ↦ r ^ 2) r₀ =
      strongDeflectionAngle (lgtLapse A₀ mS mP) (fun r ↦ (lgtLapse A₀ mS mP r)⁻¹)
        (fun r ↦ r ^ 2) r₀ := by
  have hl : lgtLapse (-A₀) mS mP = lgtLapse A₀ mS mP := by
    funext r
    rw [lgtLapse_def, lgtLapse_def, neg_sq]
  rw [hl]

private lemma strongDivIntegrand_intervalIntegrable {x₁ x₂ r₀ : ℝ}
    (hx₁ : 0 < x₁) (hx₂ : 0 ≤ x₂) (hr₀ : 0 ≤ r₀) :
    IntervalIntegrable (strongDivIntegrand x₁ x₂ r₀) volume 0 1 := by
  have hdom : IntervalIntegrable (fun z : ℝ ↦ (2 * r₀ / Real.sqrt x₁) * z ^ (-(1 / 2 : ℝ)))
      volume 0 1 :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -(1 / 2 : ℝ))).const_mul
      (2 * r₀ / Real.sqrt x₁)
  rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one] at hdom ⊢
  have hmeas : Measurable (strongDivIntegrand x₁ x₂ r₀) := by
    rw [show strongDivIntegrand x₁ x₂ r₀ =
        fun z : ℝ ↦ 2 * r₀ / Real.sqrt (x₁ * z + x₂ * z ^ 2) from
      funext (strongDivIntegrand_def x₁ x₂ r₀)]
    fun_prop
  refine hdom.mono' hmeas.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with z hz
  have hz_pos : 0 < z := hz.1
  have hrad_ge : x₁ * z ≤ x₁ * z + x₂ * z ^ 2 :=
    le_add_of_nonneg_right (mul_nonneg hx₂ (sq_nonneg z))
  have hden_pos : 0 < Real.sqrt (x₁ * z) := Real.sqrt_pos.mpr (mul_pos hx₁ hz_pos)
  have hdiv_le : 2 * r₀ / Real.sqrt (x₁ * z + x₂ * z ^ 2) ≤ 2 * r₀ / Real.sqrt (x₁ * z) :=
    div_le_div_of_nonneg_left (mul_nonneg two_pos.le hr₀) hden_pos (Real.sqrt_le_sqrt hrad_ge)
  have hrpow : z ^ (-(1 / 2 : ℝ)) = (Real.sqrt z)⁻¹ := by
    rw [Real.rpow_neg hz_pos.le, Real.sqrt_eq_rpow]
  have hrhs_eq : (2 * r₀ / Real.sqrt x₁) * z ^ (-(1 / 2 : ℝ)) =
      2 * r₀ / Real.sqrt (x₁ * z) := by
    rw [hrpow, Real.sqrt_mul hx₁.le, div_eq_mul_inv, mul_assoc, ← mul_inv]
    ring
  rw [strongDivIntegrand_def, Real.norm_eq_abs,
    abs_of_nonneg (div_nonneg (mul_nonneg two_pos.le hr₀) (Real.sqrt_nonneg _))]
  exact hdiv_le.trans_eq hrhs_eq.symm

/-- Full logarithmic strong-deflection limit (`Eq. (79)`):
`α_LGT(r₀) + A₀ ln(b(r₀) / b_c - 1) → k_bar(A₀)` as `r₀ → r_ph⁺` (`0 < A₀`). -/
theorem lgtStrongDeflection_asymptotic {A₀ mS mP : ℝ} (hA : 0 < A₀) (hmS : 0 < mS)
    (hmP : mP ≠ 0) :
    let r_ph := lgtPhotonRadius A₀ mS mP
    let b_c := lgtCriticalImpact A₀ mS mP
    Tendsto
      (fun r₀ : ℝ ↦
        strongDeflectionAngle (lgtLapse A₀ mS mP) (fun r ↦ (lgtLapse A₀ mS mP r)⁻¹)
            (fun r ↦ r ^ 2) r₀ +
          A₀ * Real.log (strongImpactAt (lgtLapse A₀ mS mP) (fun r ↦ r ^ 2) r₀ / b_c - 1))
      (𝓝[>] r_ph) (𝓝 (lgtStrongKbar A₀)) := by
  dsimp only
  set r_ph := lgtPhotonRadius A₀ mS mP
  set b_c := lgtCriticalImpact A₀ mS mP
  set A := lgtLapse A₀ mS mP
  set B : ℝ → ℝ := fun r ↦ (lgtLapse A₀ mS mP r)⁻¹
  set C : ℝ → ℝ := fun r ↦ r ^ 2
  have hrph : 0 < r_ph := lgt_rph_pos hA.ne' hmS hmP
  let F : ℝ → ℝ → ℝ := fun r₀ z ↦
    tsukamotoIntegrand A B C r₀ z -
      strongDivIntegrand (lgtTsukX1 A₀ mS mP r₀) (lgtTsukX2 A₀ mS mP r₀) r₀ z
  have hlapse_meas : Measurable A := by
    have heq : A = fun r : ℝ ↦ 1 / A₀ ^ 2 - mS / (4 * Real.pi * mP ^ 2 * r) :=
      funext (lgtLapse_def A₀ mS mP)
    change Measurable fun r : ℝ ↦ lgtLapse A₀ mS mP r
    rw [show lgtLapse A₀ mS mP = A from rfl, heq]
    fun_prop
  have hF_meas : ∀ r₀ : ℝ, Measurable (F r₀) := fun r₀ ↦ by
    dsimp only [F]
    simp_rw [tsukamotoIntegrand_def, tsukamotoG_def, strongR_def, strongDivIntegrand_def]
    change Measurable fun z : ℝ ↦
      2 * r₀ / Real.sqrt ((1 - z) ^ 4 * ((r₀ / (1 - z)) ^ 2 / (A (r₀ / (1 - z)))⁻¹) *
        (A r₀ * (r₀ / (1 - z)) ^ 2 / (A (r₀ / (1 - z)) * r₀ ^ 2) - 1)) -
      2 * r₀ / Real.sqrt (lgtTsukX1 A₀ mS mP r₀ * z + lgtTsukX2 A₀ mS mP r₀ * z ^ 2)
    have hr_meas : Measurable fun z : ℝ ↦ r₀ / (1 - z) :=
      measurable_const.div (measurable_const.sub measurable_id)
    have hA_comp : Measurable fun z : ℝ ↦ A (r₀ / (1 - z)) := hlapse_meas.comp hr_meas
    fun_prop
  have hG_eq : ∀ r₀ z : ℝ, r_ph < r₀ → z ∈ Ioo (0 : ℝ) 1 →
      tsukamotoG A B C r₀ z =
        (r₀ / A₀ ^ 2) * z * ((r₀ - r_ph) * (2 - z) + r_ph * z * (1 - 2 / 3 * z)) := by
    intro r₀ z hr₀ hz
    have hr₀_pos : 0 < r₀ := hrph.trans hr₀
    have h1z : 0 < 1 - z := sub_pos.mpr hz.2
    have hrh : lgtHorizon A₀ mS mP < r₀ / (1 - z) := by
      have hlt := lgtHorizon_lt_lgtPhotonRadius hA.ne' hmS hmP
      have hle : r₀ < r₀ / (1 - z) := (lt_div_iff₀ h1z).mpr (by nlinarith [hz.1])
      exact (hlt.trans hr₀).trans hle
    have hfz : A (r₀ / (1 - z)) ≠ 0 :=
      ((lgtLapse_pos_iff hA.ne' hmP (div_pos hr₀_pos h1z)).mpr hrh).ne'
    rw [tsukamotoG_lgt_eq hA.ne' hr₀_pos.ne' hz.2.ne hfz,
      lgtTsukPoly_eq_factor hA.ne' hr₀_pos.ne']
  have hG0_eq : ∀ r₀ z : ℝ, 0 < r₀ →
      lgtTsukX1 A₀ mS mP r₀ * z + lgtTsukX2 A₀ mS mP r₀ * z ^ 2 =
        (r₀ / A₀ ^ 2) * z * ((r₀ - r_ph) * (2 - z) + r_ph * z) := by
    intro r₀ z hr₀_pos
    rw [lgtTsukX1_eq_factor hA.ne' hr₀_pos.ne', lgtTsukX2_eq_factor hA.ne' hr₀_pos.ne']
    field_simp [hA.ne']
    ring
  have hF_bound : ∀ r₀ ∈ Ioo r_ph ((3 / 2 : ℝ) * r_ph), ∀ z ∈ Ioo (0 : ℝ) 1,
      ‖F r₀ z‖ ≤ 2 * Real.sqrt 6 * A₀ := by
    intro r₀ hr₀ z hz
    have hr₀_pos : 0 < r₀ := hrph.trans hr₀.1
    have hG := hG_eq r₀ z hr₀.1 hz
    have hG0 := hG0_eq r₀ z hr₀_pos
    have h1_z : 0 < 1 - 2 / 3 * z := by linarith [hz.2]
    have h2_z : 0 < 2 - z := by linarith [hz.2]
    have h13 : (1 / 3 : ℝ) ≤ 1 - 2 / 3 * z := by linarith [hz.2]
    have hG_lb : (r₀ * r_ph / (3 * A₀ ^ 2)) * z ^ 2 ≤ tsukamotoG A B C r₀ z := by
      rw [hG]
      have hbracket : (1 / 3 : ℝ) * r_ph * z ≤
          (r₀ - r_ph) * (2 - z) + r_ph * z * (1 - 2 / 3 * z) := by
        have hΔ : 0 ≤ (r₀ - r_ph) * (2 - z) := mul_nonneg (sub_pos.mpr hr₀.1).le h2_z.le
        nlinarith [mul_le_mul_of_nonneg_left h13 (mul_pos hrph hz.1).le]
      have hfac : 0 ≤ (r₀ / A₀ ^ 2) * z := by positivity [hz.1]
      calc (r₀ * r_ph / (3 * A₀ ^ 2)) * z ^ 2
          = ((r₀ / A₀ ^ 2) * z) * ((1 / 3 : ℝ) * r_ph * z) := by ring
        _ ≤ ((r₀ / A₀ ^ 2) * z) * ((r₀ - r_ph) * (2 - z) + r_ph * z * (1 - 2 / 3 * z)) :=
            mul_le_mul_of_nonneg_left hbracket hfac
    have hG_pos : 0 < tsukamotoG A B C r₀ z :=
      lt_of_lt_of_le (by positivity [hz.1]) hG_lb
    have hG0_sub : lgtTsukX1 A₀ mS mP r₀ * z + lgtTsukX2 A₀ mS mP r₀ * z ^ 2 -
        tsukamotoG A B C r₀ z = (2 / 3 : ℝ) * (r₀ * r_ph / A₀ ^ 2) * z ^ 3 := by
      rw [hG, hG0]
      ring
    have hG0_ge : tsukamotoG A B C r₀ z ≤
        lgtTsukX1 A₀ mS mP r₀ * z + lgtTsukX2 A₀ mS mP r₀ * z ^ 2 := by
      linarith [show 0 ≤ (2 / 3 : ℝ) * (r₀ * r_ph / A₀ ^ 2) * z ^ 3 by positivity [hz.1]]
    have hG0_pos : 0 < lgtTsukX1 A₀ mS mP r₀ * z + lgtTsukX2 A₀ mS mP r₀ * z ^ 2 :=
      lt_of_lt_of_le hG_pos hG0_ge
    let sG := Real.sqrt (tsukamotoG A B C r₀ z)
    let sG0 := Real.sqrt (lgtTsukX1 A₀ mS mP r₀ * z + lgtTsukX2 A₀ mS mP r₀ * z ^ 2)
    have hsG_pos : 0 < sG := Real.sqrt_pos.mpr hG_pos
    have hsG0_pos : 0 < sG0 := Real.sqrt_pos.mpr hG0_pos
    have hsG_ge : (Real.sqrt (r₀ * r_ph) / (Real.sqrt 3 * A₀)) * z ≤ sG := by
      have hid : (Real.sqrt (r₀ * r_ph) / (Real.sqrt 3 * A₀)) * z =
          Real.sqrt ((r₀ * r_ph / (3 * A₀ ^ 2)) * z ^ 2) := by
        rw [Real.sqrt_mul (by positivity : 0 ≤ r₀ * r_ph / (3 * A₀ ^ 2)), Real.sqrt_sq hz.1.le,
          Real.sqrt_div (by positivity : 0 ≤ r₀ * r_ph),
          Real.sqrt_mul (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_sq hA.le]
      rw [hid]
      exact Real.sqrt_le_sqrt hG_lb
    have hsG0_ge : (Real.sqrt (r₀ * r_ph) / (Real.sqrt 3 * A₀)) * z ≤ sG0 :=
      hsG_ge.trans (Real.sqrt_le_sqrt hG0_ge)
    have hF_diff : F r₀ z =
        2 * r₀ * ((2 / 3 : ℝ) * (r₀ * r_ph / A₀ ^ 2) * z ^ 3) /
          (sG * sG0 * (sG + sG0)) := by
      have hF_eq : F r₀ z = 2 * r₀ / sG - 2 * r₀ / sG0 := by
        dsimp only [F, sG, sG0]
        rw [tsukamotoIntegrand_def, strongDivIntegrand_def]
      have hdiff_sq : sG0 ^ 2 - sG ^ 2 = (2 / 3 : ℝ) * (r₀ * r_ph / A₀ ^ 2) * z ^ 3 := by
        dsimp only [sG, sG0]
        rw [Real.sq_sqrt hG0_pos.le, Real.sq_sqrt hG_pos.le]
        exact hG0_sub
      rw [hF_eq, ← hdiff_sq]
      field_simp [hsG_pos.ne', hsG0_pos.ne', (add_pos hsG_pos hsG0_pos).ne']
      ring
    have hF_nn : 0 ≤ F r₀ z := by
      rw [hF_diff]
      positivity [hz.1]
    have hden_lb : 2 * ((Real.sqrt (r₀ * r_ph) / (Real.sqrt 3 * A₀)) * z) ^ 3 ≤
        sG * sG0 * (sG + sG0) := by
      have hprod : ((Real.sqrt (r₀ * r_ph) / (Real.sqrt 3 * A₀)) * z) ^ 2 ≤ sG * sG0 := by
        rw [sq]
        exact mul_le_mul hsG_ge hsG0_ge (by positivity [hz.1]) hsG_pos.le
      have hsum : 2 * ((Real.sqrt (r₀ * r_ph) / (Real.sqrt 3 * A₀)) * z) ≤ sG + sG0 := by
        linarith
      calc 2 * ((Real.sqrt (r₀ * r_ph) / (Real.sqrt 3 * A₀)) * z) ^ 3
          = ((Real.sqrt (r₀ * r_ph) / (Real.sqrt 3 * A₀)) * z) ^ 2 *
              (2 * ((Real.sqrt (r₀ * r_ph) / (Real.sqrt 3 * A₀)) * z)) := by ring
        _ ≤ (sG * sG0) * (sG + sG0) :=
            mul_le_mul hprod hsum (by positivity [hz.1]) (mul_pos hsG_pos hsG0_pos).le
    have hF_le : F r₀ z ≤ 2 * Real.sqrt 3 * A₀ * (r₀ / Real.sqrt (r₀ * r_ph)) := by
      rw [hF_diff]
      have hnum_pos : 0 < 2 * r₀ * ((2 / 3 : ℝ) * (r₀ * r_ph / A₀ ^ 2) * z ^ 3) := by
        positivity [hz.1]
      have hden0 : 0 < 2 * ((Real.sqrt (r₀ * r_ph) / (Real.sqrt 3 * A₀)) * z) ^ 3 := by
        positivity [hz.1]
      calc 2 * r₀ * ((2 / 3 : ℝ) * (r₀ * r_ph / A₀ ^ 2) * z ^ 3) / (sG * sG0 * (sG + sG0))
          ≤ 2 * r₀ * ((2 / 3 : ℝ) * (r₀ * r_ph / A₀ ^ 2) * z ^ 3) /
              (2 * ((Real.sqrt (r₀ * r_ph) / (Real.sqrt 3 * A₀)) * z) ^ 3) :=
            div_le_div_of_nonneg_left hnum_pos.le hden0 hden_lb
        _ = 2 * Real.sqrt 3 * A₀ * (r₀ / Real.sqrt (r₀ * r_ph)) := by
            have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
            have hsrr : Real.sqrt (r₀ * r_ph) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hr₀_pos hrph)).ne'
            field_simp [hA.ne', hz.1.ne', hs3, hsrr]
            rw [Real.sq_sqrt (by norm_num), Real.sq_sqrt (mul_pos hr₀_pos hrph).le]
            ring
    have hr_ratio : r₀ / Real.sqrt (r₀ * r_ph) ≤ Real.sqrt 2 := by
      rw [Real.sqrt_mul hr₀_pos.le, show r₀ / (Real.sqrt r₀ * Real.sqrt r_ph) =
          Real.sqrt (r₀ / r_ph) by
        rw [Real.sqrt_div hr₀_pos.le]
        have hsr0 : Real.sqrt r₀ ≠ 0 := (Real.sqrt_pos.mpr hr₀_pos).ne'
        have hsrph : Real.sqrt r_ph ≠ 0 := (Real.sqrt_pos.mpr hrph).ne'
        field_simp [hsr0, hsrph]
        rw [Real.sq_sqrt hr₀_pos.le]]
      exact Real.sqrt_le_sqrt (by rw [div_le_iff₀ hrph]; linarith [hr₀.2])
    rw [Real.norm_eq_abs, abs_of_nonneg hF_nn]
    calc F r₀ z
        ≤ 2 * Real.sqrt 3 * A₀ * (r₀ / Real.sqrt (r₀ * r_ph)) := hF_le
      _ ≤ 2 * Real.sqrt 3 * A₀ * Real.sqrt 2 := by gcongr
      _ = 2 * Real.sqrt 6 * A₀ := by
          rw [show (6 : ℝ) = 3 * 2 by norm_num, Real.sqrt_mul (by norm_num)]; ring
  -- Dominated convergence on Ioc 0 1
  have hdom_conv : Tendsto (fun r₀ : ℝ ↦ ∫ z in (0 : ℝ)..1, F r₀ z)
      (𝓝[>] r_ph) (𝓝 (lgtRegularIntegral A₀)) := by
    simp_rw [intervalIntegral.integral_of_le zero_le_one]
    rw [lgtRegularIntegral_def, intervalIntegral.integral_of_le zero_le_one]
    have hIoo_in : Ioo r_ph ((3 / 2 : ℝ) * r_ph) ∈ 𝓝[>] r_ph :=
      Filter.inter_mem self_mem_nhdsWithin
        (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by linarith : r_ph < (3 / 2 : ℝ) * r_ph)))
    have hae_Ioo : ∀ᵐ z : ℝ ∂volume.restrict (Ioc (0 : ℝ) 1), z ∈ Ioo (0 : ℝ) 1 := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    refine MeasureTheory.tendsto_integral_filter_of_dominated_convergence
      (fun _ : ℝ ↦ 2 * Real.sqrt 6 * A₀) ?_ ?_ ?_ ?_
    · exact Eventually.of_forall fun r₀ ↦ (hF_meas r₀).aestronglyMeasurable
    · filter_upwards [hIoo_in] with r₀ hr₀
      filter_upwards [hae_Ioo] with z hz
      exact hF_bound r₀ hr₀ z hz
    · exact (continuousOn_const : ContinuousOn (fun _ : ℝ ↦ 2 * Real.sqrt 6 * A₀)
        (Icc 0 1)).integrableOn_Icc.mono_set Ioc_subset_Icc_self
    · filter_upwards [hae_Ioo] with z hz
      have hpt : ContinuousAt (fun r₀ ↦
          2 * r₀ / Real.sqrt ((r₀ / A₀ ^ 2) * z *
              ((r₀ - r_ph) * (2 - z) + r_ph * z * (1 - 2 / 3 * z))) -
            2 * r₀ / Real.sqrt ((r₀ / A₀ ^ 2) * z * ((r₀ - r_ph) * (2 - z) + r_ph * z)))
          r_ph := by
        have hden1 : 0 < (r_ph / A₀ ^ 2) * z *
            ((r_ph - r_ph) * (2 - z) + r_ph * z * (1 - 2 / 3 * z)) := by
          rw [sub_self, zero_mul, zero_add]
          have h1 : 0 < 1 - 2 / 3 * z := by linarith [hz.2]
          positivity [hz.1]
        have hden2 : 0 < (r_ph / A₀ ^ 2) * z * ((r_ph - r_ph) * (2 - z) + r_ph * z) := by
          rw [sub_self, zero_mul, zero_add]
          positivity [hz.1]
        have hc1 : ContinuousAt (fun r₀ : ℝ ↦
            (r₀ / A₀ ^ 2) * z * ((r₀ - r_ph) * (2 - z) + r_ph * z * (1 - 2 / 3 * z))) r_ph := by
          fun_prop
        have hc2 : ContinuousAt (fun r₀ : ℝ ↦
            (r₀ / A₀ ^ 2) * z * ((r₀ - r_ph) * (2 - z) + r_ph * z)) r_ph := by
          fun_prop
        exact ((continuousAt_id.const_mul 2).div (Real.continuous_sqrt.continuousAt.comp hc1)
            (Real.sqrt_pos.mpr hden1).ne').sub
          ((continuousAt_id.const_mul 2).div (Real.continuous_sqrt.continuousAt.comp hc2)
            (Real.sqrt_pos.mpr hden2).ne')
      have hval_rph :
          2 * r_ph / Real.sqrt ((r_ph / A₀ ^ 2) * z *
              ((r_ph - r_ph) * (2 - z) + r_ph * z * (1 - 2 / 3 * z))) -
            2 * r_ph / Real.sqrt ((r_ph / A₀ ^ 2) * z * ((r_ph - r_ph) * (2 - z) + r_ph * z)) =
          lgtRegularIntegrand A₀ z := by
        rw [sub_self, zero_mul, zero_add, zero_add]
        have hs_eq1 : Real.sqrt ((r_ph / A₀ ^ 2) * z * (r_ph * z * (1 - 2 / 3 * z))) =
            (r_ph * z / (Real.sqrt 3 * A₀)) * Real.sqrt (3 - 2 * z) := by
          rw [show (r_ph / A₀ ^ 2) * z * (r_ph * z * (1 - 2 / 3 * z)) =
              (r_ph * z / (Real.sqrt 3 * A₀)) ^ 2 * (3 - 2 * z) by
            rw [div_pow, mul_pow, mul_pow,
              show (Real.sqrt 3) ^ 2 = 3 from Real.sq_sqrt (by norm_num)]
            ring,
            Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq (by positivity [hz.1])]
        have hs_eq2 : Real.sqrt ((r_ph / A₀ ^ 2) * z * (r_ph * z)) = r_ph * z / A₀ := by
          rw [show (r_ph / A₀ ^ 2) * z * (r_ph * z) = (r_ph * z / A₀) ^ 2 by ring,
            Real.sqrt_sq (by positivity [hz.1])]
        rw [hs_eq1, hs_eq2, lgtRegularIntegrand_def, abs_of_pos hA]
        have hs3 : Real.sqrt 3 ≠ 0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
        have hs32 : Real.sqrt (3 - 2 * z) ≠ 0 := (Real.sqrt_pos.mpr (by linarith [hz.2])).ne'
        field_simp [hA.ne', hrph.ne', hz.1.ne', hs3, hs32]
      rw [← hval_rph]
      refine (hpt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
      filter_upwards [hIoo_in] with r₀ hr₀
      dsimp only [F]
      rw [tsukamotoIntegrand_def, strongDivIntegrand_def, hG_eq r₀ z hr₀.1 hz,
        hG0_eq r₀ z (hrph.trans hr₀.1)]
  -- Combine dominated convergence for I_R(r₀) with I_D(r₀) limit and -π
  have hsum_lim := (hdom_conv.add (lgt_tendsto_ID_asymptotic hA hmS hmP)).sub_const Real.pi
  rw [lgtStrongKbar_def, abs_of_pos hA]
  rw [show lgtRegularIntegral A₀ + A₀ * Real.log 6 - Real.pi =
      A₀ * Real.log 6 + lgtRegularIntegral A₀ - Real.pi by ring] at hsum_lim
  refine hsum_lim.congr' ?_
  have hIoo_in : Ioo r_ph ((3 / 2 : ℝ) * r_ph) ∈ 𝓝[>] r_ph :=
    Filter.inter_mem self_mem_nhdsWithin
      (nhdsWithin_le_nhds (isOpen_Iio.mem_nhds (by linarith : r_ph < (3 / 2 : ℝ) * r_ph)))
  filter_upwards [hIoo_in] with r₀ hr₀
  have hr₀_pos : 0 < r₀ := hrph.trans hr₀.1
  have hcond : ∀ r, r₀ < r → 0 < B r ∧ 0 ≤ C r * strongR A C r₀ r := by
    intro r hr
    have hr_pos : 0 < r := hr₀_pos.trans hr
    have hrh : lgtHorizon A₀ mS mP < r :=
      (lgtHorizon_lt_lgtPhotonRadius hA.ne' hmS hmP).trans (hr₀.1.trans hr)
    have hf_pos : 0 < A r := (lgtLapse_pos_iff hA.ne' hmP hr_pos).mpr hrh
    have hB_pos : 0 < B r := inv_pos.mpr hf_pos
    let z := 1 - r₀ / r
    have hz : z ∈ Ioo (0 : ℝ) 1 :=
      ⟨sub_pos.mpr ((div_lt_one hr_pos).mpr hr), sub_lt_self 1 (div_pos hr₀_pos hr_pos)⟩
    have hr_eq : r₀ / (1 - z) = r := by
      dsimp only [z]
      rw [sub_sub_cancel, div_div_cancel₀ hr₀_pos.ne']
    have hG_pos : 0 < tsukamotoG A B C r₀ z := by
      rw [hG_eq r₀ z hr₀.1 hz]
      have h1 : 0 < 1 - 2 / 3 * z := by linarith [hz.2]
      have h2 : 0 < 2 - z := by linarith [hz.2]
      positivity [hz.1, sub_pos.mpr hr₀.1]
    have hG_def := tsukamotoG_def A B C r₀ z
    rw [hr_eq] at hG_def
    have hR_pos : 0 < strongR A C r₀ r := by
      have hfac : 0 < (1 - z) ^ 4 * (C r / B r) := by
        have hC_pos : 0 < C r := pow_pos hr_pos 2
        have h1z : 0 < 1 - z := sub_pos.mpr hz.2
        positivity
      nlinarith
    exact ⟨hB_pos, mul_nonneg (sq_nonneg r) hR_pos.le⟩
  have hx1_pos : 0 < lgtTsukX1 A₀ mS mP r₀ := by
    rw [lgtTsukX1_eq_factor hA.ne' hr₀_pos.ne']
    exact div_pos (mul_pos (mul_pos two_pos hr₀_pos) (sub_pos.mpr hr₀.1)) (pow_pos hA 2)
  have hx2_pos : 0 < lgtTsukX2 A₀ mS mP r₀ := by
    rw [lgtTsukX2_eq_factor hA.ne' hr₀_pos.ne']
    have h2r : 0 < 2 * r_ph - r₀ := by linarith [hr₀.2]
    exact div_pos (mul_pos hr₀_pos h2r) (pow_pos hA 2)
  have hdiv_ii := strongDivIntegrand_intervalIntegrable hx1_pos hx2_pos.le hr₀_pos.le
  have hF_ii : IntervalIntegrable (F r₀) volume 0 1 := by
    rw [intervalIntegrable_iff_integrableOn_Ioc_of_le zero_le_one]
    have hae_Ioo : ∀ᵐ z : ℝ ∂volume.restrict (Ioc (0 : ℝ) 1), z ∈ Ioo (0 : ℝ) 1 := by
      rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
      exact ae_restrict_mem measurableSet_Ioo
    refine ((continuousOn_const : ContinuousOn (fun _ : ℝ ↦ 2 * Real.sqrt 6 * A₀)
        (Icc 0 1)).integrableOn_Icc.mono_set Ioc_subset_Icc_self).mono'
      (hF_meas r₀).aestronglyMeasurable ?_
    filter_upwards [hae_Ioo] with z hz
    exact hF_bound r₀ hr₀ z hz
  have hadd_ii := intervalIntegral.integral_add hF_ii hdiv_ii
  have hsum_fn : (fun z ↦ F r₀ z + strongDivIntegrand (lgtTsukX1 A₀ mS mP r₀)
      (lgtTsukX2 A₀ mS mP r₀) r₀ z) = tsukamotoIntegrand A B C r₀ := by
    funext z
    dsimp only [F]
    ring
  rw [hsum_fn, ← strongDivIntegral_def] at hadd_ii
  rw [strongDeflectionAngle_def, integral_Ioi_eq_tsukamoto hr₀_pos hcond, hadd_ii]
  dsimp only [A, C]
  ring

end RegularIntegralAndFullLimit

section SchwarzschildBoundsAndErratum4c

private lemma log_div_bounds_helper {u_lo u u_hi : ℝ} (hu_lo : 1 < u_lo) (h1 : u_lo ≤ u)
    (h2 : u ≤ u_hi) (n : ℕ) :
    let x_lo := (u_lo - 1) / (u_lo + 1)
    let x_hi := (u_hi - 1) / (u_hi + 1)
    2 * ∑ i ∈ Finset.range n, x_lo ^ (2 * i + 1) / (2 * (i : ℝ) + 1) ≤ Real.log u ∧
      Real.log u ≤
        2 * (∑ i ∈ Finset.range n, x_hi ^ (2 * i + 1) / (2 * (i : ℝ) + 1) +
          x_hi ^ (2 * n + 1) / (1 - x_hi ^ 2)) := by
  intro x_lo x_hi
  have hu_hi : 1 < u_hi := hu_lo.trans_le (h1.trans h2)
  have hu_pos : 0 < u := lt_trans zero_lt_one (hu_lo.trans_le h1)
  have hx_lo_nn : 0 ≤ x_lo := div_nonneg (by linarith) (by linarith)
  have hx_lo_lt : x_lo < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hx_hi_nn : 0 ≤ x_hi := div_nonneg (by linarith) (by linarith)
  have hx_hi_lt : x_hi < 1 := (div_lt_one (by linarith)).mpr (by linarith)
  have hdiv_lo : (1 + x_lo) / (1 - x_lo) = u_lo := by
    dsimp only [x_lo]
    field_simp [(by linarith : u_lo + 1 ≠ 0)]
    ring
  have hdiv_hi : (1 + x_hi) / (1 - x_hi) = u_hi := by
    dsimp only [x_hi]
    field_simp [(by linarith : u_hi + 1 ≠ 0)]
    ring
  have hlo := Real.sum_range_le_log_div hx_lo_nn hx_lo_lt n
  have hhi := Real.log_div_le_sum_range_add hx_hi_nn hx_hi_lt n
  rw [hdiv_lo] at hlo
  rw [hdiv_hi] at hhi
  exact ⟨(by linarith : _ ≤ Real.log u_lo).trans (Real.log_le_log (by linarith) h1),
    (Real.log_le_log hu_pos h2).trans (by linarith)⟩

/-- Rigorous numerical Schwarzschild bounds on `I_R(±1)` (`main.tex:785`):
`0.9496 < I_R(1) < 0.94961` and `I_R(-1) = I_R(1)`. -/
theorem lgtRegularIntegral_one_bounds :
    (0.9496 : ℝ) < lgtRegularIntegral 1 ∧ lgtRegularIntegral 1 < 0.94961 ∧
      (0.9495 : ℝ) < lgtRegularIntegral 1 ∧ lgtRegularIntegral 1 < 0.9497 ∧
      lgtRegularIntegral (-1) = lgtRegularIntegral 1 := by
  have hs3_lo : (1.7320508 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]
    norm_num
  have hs3_hi : Real.sqrt 3 < 1.7320509 := by
    rw [Real.sqrt_lt' (by norm_num)]
    norm_num
  have hb := log_div_bounds_helper (u := 3 - Real.sqrt 3)
    (u_lo := 3 - 1.7320509) (u_hi := 3 - 1.7320508) (by norm_num)
    (by linarith) (by linarith) 3
  have hlo : (0.949602 : ℝ) < 4 * Real.log (3 - Real.sqrt 3) := by
    have h1 := hb.1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h1
    norm_num at h1
    linarith
  have hhi : 4 * Real.log (3 - Real.sqrt 3) < 0.949606 := by
    have h2 := hb.2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h2
    norm_num at h2
    linarith
  rw [lgtRegularIntegral_eq (-1), lgtRegularIntegral_eq 1, abs_neg, abs_one]
  refine ⟨by linarith, by linarith, by linarith, by linarith, rfl⟩

/-- Rigorous numerical Schwarzschild bounds on `k_bar(±1)` (`main.tex:792`, matching `-0.40023`):
`-0.40024 < k_bar(1) < -0.40022` and `k_bar(-1) = k_bar(1)`. -/
theorem lgtStrongKbar_one_bounds :
    (-0.40024 : ℝ) < lgtStrongKbar 1 ∧ lgtStrongKbar 1 < -0.40022 ∧
      lgtStrongKbar (-1) = lgtStrongKbar 1 := by
  have hb32 := log_div_bounds_helper (u := (3 / 2 : ℝ))
    (u_lo := 3 / 2) (u_hi := 3 / 2) (by norm_num) le_rfl le_rfl 4
  have hl32_lo : (0.405464 : ℝ) < Real.log (3 / 2) := by
    have h1 := hb32.1
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h1
    norm_num at h1
    linarith
  have hl32_hi : Real.log (3 / 2) < 0.405467 := by
    have h2 := hb32.2
    simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add] at h2
    norm_num at h2
    linarith
  have hl6 : Real.log 6 = 2 * Real.log 2 + Real.log (3 / 2) := by
    rw [show (6 : ℝ) = 2 ^ 2 * (3 / 2) by norm_num, Real.log_mul (by norm_num) (by norm_num),
      Real.log_pow]
    ring
  have hl2_lo := Real.log_two_gt_d9
  have hl2_hi := Real.log_two_lt_d9
  have hpi_lo := Real.pi_gt_d6
  have hpi_hi := Real.pi_lt_d6
  have hir := lgtRegularIntegral_one_bounds
  rw [lgtStrongKbar_def (-1), lgtStrongKbar_def 1, abs_neg, abs_one, hir.2.2.2.2, hl6]
  refine ⟨by linarith, by linarith, rfl⟩

/-- Paper's Eq. `(81)` expression (`main.tex:782`) for the regular integrand `I_R` before
integration. -/
def paperIRIntegrand (A₀ z : ℝ) : ℝ :=
  2 * (3 * A₀ ^ 2 - 1) *
      (Real.sqrt (-18 + 3 / A₀ ^ 2 + 9 * A₀ ^ 2) -
        Real.sqrt (-((3 * A₀ ^ 2 - 1) ^ 2 * (3 * A₀ ^ 2 * z - 3 - z)) / A₀ ^ 2)) /
    Real.sqrt ((3 * A₀ ^ 2 - 1) ^ 4 * (3 - (3 * A₀ ^ 2 - 1) * z) / A₀ ^ 4)

/-- **Erratum 4c counterexample (`main.tex:782`)**:
1. At `A₀ = 1`, `-18 + 3/A₀² + 9 A₀² = -6 < 0`, so
   `paperIRIntegrand 1 (1/2) ≤ 0 < lgtRegularIntegrand 1 (1/2)`.
2. At `A₀ = 2, z = 1/2`, `3 - (3 A₀² - 1) z = -5/2 < 0`, so
   `paperIRIntegrand 2 (1/2) = 0 ≠ lgtRegularIntegrand 2 (1/2)`.
3. At `A₀ = 1 / √3`,
   `paperIRIntegrand (1/√3) (1/2) = 0 ≠ lgtRegularIntegrand (1/√3) (1/2) > 0`. -/
theorem erratum4c_IR_integrand_counterexample :
    (-18 + 3 / (1 : ℝ) ^ 2 + 9 * (1 : ℝ) ^ 2 < 0) ∧
      paperIRIntegrand 1 (1 / 2) ≠ lgtRegularIntegrand 1 (1 / 2) ∧
      (3 - (3 * (2 : ℝ) ^ 2 - 1) * (1 / 2) < 0) ∧
      paperIRIntegrand 2 (1 / 2) = 0 ∧
      paperIRIntegrand 2 (1 / 2) ≠ lgtRegularIntegrand 2 (1 / 2) ∧
      paperIRIntegrand (1 / Real.sqrt 3) (1 / 2) = 0 ∧
      paperIRIntegrand (1 / Real.sqrt 3) (1 / 2) ≠
        lgtRegularIntegrand (1 / Real.sqrt 3) (1 / 2) := by
  have hz_mem : (1 / 2 : ℝ) ∈ Ioc (0 : ℝ) 1 := ⟨by norm_num, by norm_num⟩
  have hpos_reg : ∀ {A₀ : ℝ}, A₀ ≠ 0 → 0 < lgtRegularIntegrand A₀ (1 / 2) := fun {A₀} hA ↦ by
    rw [lgtRegularIntegrand_eq_smooth hz_mem]
    have h1 : 0 < 3 - 2 * (1 / 2 : ℝ) := by norm_num
    have hs3 : 0 < Real.sqrt 3 := Real.sqrt_pos.mpr (by norm_num)
    have hs2 : 0 < Real.sqrt (3 - 2 * (1 / 2 : ℝ)) := Real.sqrt_pos.mpr h1
    positivity [abs_pos.mpr hA]
  have hrad1 : (-18 + 3 / (1 : ℝ) ^ 2 + 9 * (1 : ℝ) ^ 2 : ℝ) < 0 := by norm_num
  have hp1_le : paperIRIntegrand 1 (1 / 2) ≤ 0 := by
    dsimp only [paperIRIntegrand]
    have hs0 : Real.sqrt (-18 + 3 / (1 : ℝ) ^ 2 + 9 * (1 : ℝ) ^ 2) = 0 :=
      Real.sqrt_eq_zero_of_nonpos hrad1.le
    rw [hs0, zero_sub]
    have hnum_le : 2 * (3 * (1 : ℝ) ^ 2 - 1) *
        (-Real.sqrt (-((3 * (1 : ℝ) ^ 2 - 1) ^ 2 *
          (3 * (1 : ℝ) ^ 2 * (1 / 2 : ℝ) - 3 - 1 / 2)) / (1 : ℝ) ^ 2)) ≤ 0 := by
      have hsq : 0 ≤ Real.sqrt (-((3 * (1 : ℝ) ^ 2 - 1) ^ 2 *
          (3 * (1 : ℝ) ^ 2 * (1 / 2 : ℝ) - 3 - 1 / 2)) / (1 : ℝ) ^ 2) := Real.sqrt_nonneg _
      nlinarith
    exact div_nonpos_of_nonpos_of_nonneg hnum_le (Real.sqrt_nonneg _)
  have hreg1 : 0 < lgtRegularIntegrand 1 (1 / 2) := hpos_reg one_ne_zero
  have hrad2 : 3 - (3 * (2 : ℝ) ^ 2 - 1) * (1 / 2 : ℝ) < 0 := by norm_num
  have hp2 : paperIRIntegrand 2 (1 / 2) = 0 := by
    dsimp only [paperIRIntegrand]
    have hden_le : (3 * (2 : ℝ) ^ 2 - 1) ^ 4 * (3 - (3 * (2 : ℝ) ^ 2 - 1) * (1 / 2)) /
        (2 : ℝ) ^ 4 ≤ 0 := by norm_num
    rw [Real.sqrt_eq_zero_of_nonpos hden_le, div_zero]
  have hreg2 : 0 < lgtRegularIntegrand 2 (1 / 2) := hpos_reg (by norm_num)
  have hs3_ne : 1 / Real.sqrt 3 ≠ 0 :=
    one_div_ne_zero (Real.sqrt_pos.mpr (by norm_num)).ne'
  have hp3 : paperIRIntegrand (1 / Real.sqrt 3) (1 / 2) = 0 := by
    dsimp only [paperIRIntegrand]
    have hzero : 3 * (1 / Real.sqrt 3) ^ 2 - 1 = 0 := by
      rw [one_div, inv_pow, Real.sq_sqrt (by norm_num)]; norm_num
    rw [hzero, mul_zero, zero_mul, zero_div]
  have hreg3 : 0 < lgtRegularIntegrand (1 / Real.sqrt 3) (1 / 2) := hpos_reg hs3_ne
  exact ⟨hrad1, ne_of_lt (lt_of_le_of_lt hp1_le hreg1), hrad2, hp2, hp2 ▸ hreg2.ne,
    hp3, hp3 ▸ hreg3.ne⟩

end SchwarzschildBoundsAndErratum4c

section StrongDeflectionProfileFig5

/-- Strong-deflection `b`-profile `α(b) = -|A₀| ln(b / b_c - 1) + k_bar(A₀)` (`Fig. 5`,
`main.tex:792–799`, `M_alpha_strong.pdf`). -/
def lgtStrongDeflectionProfile (A₀ mS mP b : ℝ) : ℝ :=
  -|A₀| * Real.log (b / lgtCriticalImpact A₀ mS mP - 1) + lgtStrongKbar A₀

theorem lgtStrongDeflectionProfile_def (A₀ mS mP b : ℝ) :
    lgtStrongDeflectionProfile A₀ mS mP b =
      -|A₀| * Real.log (b / lgtCriticalImpact A₀ mS mP - 1) + lgtStrongKbar A₀ := by rfl

@[simp]
theorem lgtStrongDeflectionProfile_apply (A₀ mS mP b : ℝ) :
    lgtStrongDeflectionProfile A₀ mS mP b =
      -|A₀| * Real.log (b / lgtCriticalImpact A₀ mS mP - 1) + lgtStrongKbar A₀ := by rfl

/-- The positive `A₀` coefficient `ln 6 + 4 ln(3 - √3)` inside `lgtStrongKbar` is positive. -/
theorem lgtStrongKbar_const_pos :
    0 < Real.log 6 + 4 * Real.log (3 - Real.sqrt 3) := by
  have hk := lgtStrongKbar_one_bounds.1
  rw [lgtStrongKbar_eq 1, abs_one, one_mul] at hk
  linarith [Real.pi_gt_d6]

/-- `lgtStrongKbar` is strictly increasing on `(0, ∞)` and negative for all `0 < A₀ ≤ 1`. -/
theorem lgtStrongKbar_strictMonoOn_and_neg :
    StrictMonoOn lgtStrongKbar (Set.Ioi 0) ∧
      ∀ A₀ : ℝ, 0 < A₀ → A₀ ≤ 1 → lgtStrongKbar A₀ < 0 := by
  have hc : 0 < Real.log 6 + 4 * Real.log (3 - Real.sqrt 3) := lgtStrongKbar_const_pos
  have hm : StrictMonoOn lgtStrongKbar (Set.Ioi 0) := by
    intro A₁ hA₁ A₂ hA₂ hlt
    rw [lgtStrongKbar_eq A₁, lgtStrongKbar_eq A₂, abs_of_pos hA₁, abs_of_pos hA₂]
    nlinarith
  refine ⟨hm, fun A₀ hA0 hA1 ↦ ?_⟩
  have hle : lgtStrongKbar A₀ ≤ lgtStrongKbar 1 := hm.monotoneOn hA0 zero_lt_one hA1
  linarith [lgtStrongKbar_one_bounds.2.1]

/-- For `0 < A₀`, the strong deflection `b`-profile is strictly decreasing on `(b_c, ∞)`
(`Fig. 5`, `main.tex:792–799`). -/
theorem lgtStrongDeflectionProfile_strictAntiOn {A₀ mS mP : ℝ} (hA : 0 < A₀) (hmS : 0 < mS)
    (hmP : mP ≠ 0) :
    StrictAntiOn (fun b : ℝ ↦ lgtStrongDeflectionProfile A₀ mS mP b)
      (Set.Ioi (lgtCriticalImpact A₀ mS mP)) := by
  set b_c := lgtCriticalImpact A₀ mS mP
  have hbc : 0 < b_c := lgtCriticalImpact_pos hA hmS hmP
  intro b₁ hb₁ b₂ hb₂ hlt
  have harg1 : 0 < b₁ / b_c - 1 := sub_pos.mpr ((one_lt_div hbc).mpr hb₁)
  have hdiv : b₁ / b_c - 1 < b₂ / b_c - 1 := sub_lt_sub_right (div_lt_div_of_pos_right hlt hbc) 1
  have hlog : Real.log (b₁ / b_c - 1) < Real.log (b₂ / b_c - 1) := Real.log_lt_log harg1 hdiv
  simp only [lgtStrongDeflectionProfile_apply]
  have hApos : 0 < |A₀| := abs_pos.mpr hA.ne'
  nlinarith

/-- As `b → b_c⁺`, the strong deflection `b`-profile diverges to `+∞` (`Fig. 5`). -/
theorem lgtStrongDeflectionProfile_tendsto_atTop {A₀ mS mP : ℝ} (hA : 0 < A₀) (hmS : 0 < mS)
    (hmP : mP ≠ 0) :
    Tendsto (fun b : ℝ ↦ lgtStrongDeflectionProfile A₀ mS mP b)
      (𝓝[>] (lgtCriticalImpact A₀ mS mP)) atTop := by
  set b_c := lgtCriticalImpact A₀ mS mP
  have hbc : 0 < b_c := lgtCriticalImpact_pos hA hmS hmP
  have hlin : Tendsto (fun b : ℝ ↦ b / b_c - 1) (𝓝[>] b_c) (𝓝[>] 0) := by
    rw [tendsto_nhdsWithin_iff]
    refine ⟨?_, ?_⟩
    · have hc : ContinuousAt (fun b : ℝ ↦ b / b_c - 1) b_c :=
        ((continuousAt_id.div_const b_c).sub continuousAt_const)
      have h0 : Tendsto (fun b : ℝ ↦ b / b_c - 1) (𝓝[>] b_c) (𝓝 (b_c / b_c - 1)) :=
        hc.tendsto.mono_left nhdsWithin_le_nhds
      simpa [div_self hbc.ne', sub_self] using h0
    · filter_upwards [self_mem_nhdsWithin] with b hb
      exact sub_pos.mpr ((one_lt_div hbc).mpr hb)
  have hlog : Tendsto (fun b : ℝ ↦ Real.log (b / b_c - 1)) (𝓝[>] b_c) atBot :=
    Real.tendsto_log_nhdsGT_zero.comp hlin
  have hmul : Tendsto (fun b : ℝ ↦ -|A₀| * Real.log (b / b_c - 1)) (𝓝[>] b_c) atTop := by
    have hneg : 0 < |A₀| := abs_pos.mpr hA.ne'
    simpa [neg_mul] using
      (Filter.Tendsto.const_mul_atTop hneg (Filter.tendsto_neg_atBot_atTop.comp hlog) : Tendsto
        (fun b : ℝ ↦ |A₀| * -Real.log (b / b_c - 1)) (𝓝[>] b_c) atTop)
  simpa [lgtStrongDeflectionProfile_apply] using hmul.atTop_add tendsto_const_nhds

/-- Exact zero-crossing threshold `b_zero = b_c (1 + exp(k_bar(A₀) / A₀))` on `(b_c, ∞)` and
sign characterization (`Fig. 5`, showing why the asymptotic profile crosses into negative `α` at
`b > b_zero`, with `b_zero < 2 b_c` for `0 < A₀ ≤ 1`). -/
theorem lgtStrongDeflectionProfile_sign_iff {A₀ mS mP b : ℝ} (hA : 0 < A₀) (hmS : 0 < mS)
    (hmP : mP ≠ 0) (hb : lgtCriticalImpact A₀ mS mP < b) :
    let b_c := lgtCriticalImpact A₀ mS mP
    let b_zero := b_c * (1 + Real.exp (lgtStrongKbar A₀ / A₀))
    b_c < b_zero ∧
      lgtStrongDeflectionProfile A₀ mS mP b_zero = 0 ∧
      (0 < lgtStrongDeflectionProfile A₀ mS mP b ↔ b < b_zero) ∧
      (lgtStrongDeflectionProfile A₀ mS mP b < 0 ↔ b_zero < b) ∧
      (A₀ ≤ 1 → b_zero < 2 * b_c) := by
  intro b_c b_zero
  have hbc : 0 < b_c := lgtCriticalImpact_pos hA hmS hmP
  have hexp_pos : 0 < Real.exp (lgtStrongKbar A₀ / A₀) := Real.exp_pos _
  have hbc_lt_bz : b_c < b_zero := by dsimp only [b_zero]; nlinarith
  have hval_zero : lgtStrongDeflectionProfile A₀ mS mP b_zero = 0 := by
    rw [lgtStrongDeflectionProfile_apply, abs_of_pos hA]
    have harg : b_zero / b_c - 1 = Real.exp (lgtStrongKbar A₀ / A₀) := by
      dsimp only [b_zero]
      field_simp [hbc.ne']
      ring
    rw [harg, Real.log_exp]
    field_simp [hA.ne']
    ring
  have hanti := lgtStrongDeflectionProfile_strictAntiOn hA hmS hmP
  refine ⟨hbc_lt_bz, hval_zero, ?_, ?_, fun hA1 ↦ ?_⟩
  · rw [← hval_zero]
    exact hanti.lt_iff_gt hbc_lt_bz hb
  · rw [← hval_zero]
    exact hanti.lt_iff_gt hb hbc_lt_bz
  · have hk_neg : lgtStrongKbar A₀ < 0 := lgtStrongKbar_strictMonoOn_and_neg.2 A₀ hA hA1
    have hexp_lt : Real.exp (lgtStrongKbar A₀ / A₀) < 1 :=
      Real.exp_lt_one_iff.mpr (div_neg_of_neg_of_pos hk_neg hA)
    dsimp only [b_zero]
    nlinarith

/-- Concrete Schwarzschild (`A₀ = 1, M = 1`) witness for `Fig. 5` (`M_alpha_strong.pdf`):
at `b = 6 > b_c = 3 √3`, `α(6) > 0`; at `b = 10`, `α(10) < 0`. -/
theorem lgtStrongDeflectionProfile_fig5_witness :
    lgtCriticalImpact 1 (8 * Real.pi) 1 < 6 ∧
      0 < lgtStrongDeflectionProfile 1 (8 * Real.pi) 1 6 ∧
      lgtStrongDeflectionProfile 1 (8 * Real.pi) 1 10 < 0 := by
  have hmS : (8 * Real.pi : ℝ) ≠ 0 := (mul_pos (by norm_num) Real.pi_pos).ne'
  have hM : lgtMass (8 * Real.pi) 1 = 1 := by
    rw [lgtMass_def]; field_simp [Real.pi_ne_zero]
  have hbc : lgtCriticalImpact 1 (8 * Real.pi) 1 = 3 * Real.sqrt 3 := by
    rw [lgtCriticalImpact_eq_mass, hM]; ring
  have hs3_lo : (1.7320508 : ℝ) < Real.sqrt 3 := by
    rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hs3_hi : Real.sqrt 3 < 1.7320509 := by
    rw [Real.sqrt_lt' (by norm_num)]; norm_num
  have hbc_lt6 : lgtCriticalImpact 1 (8 * Real.pi) 1 < 6 := by rw [hbc]; nlinarith
  have hk_lo : (-0.40024 : ℝ) < lgtStrongKbar 1 := lgtStrongKbar_one_bounds.1
  have hk_hi : lgtStrongKbar 1 < -0.40022 := lgtStrongKbar_one_bounds.2.1
  have hexp_k_gt : (0.59976 : ℝ) < Real.exp (lgtStrongKbar 1 / 1) := by
    rw [div_one]
    linarith [Real.add_one_le_exp (lgtStrongKbar 1)]
  have hexp_k_lt : Real.exp (lgtStrongKbar 1 / 1) < 0.72 := by
    rw [div_one]
    have hneg := Real.add_one_le_exp (-lgtStrongKbar 1)
    have hpos : 0 < Real.exp (lgtStrongKbar 1) := Real.exp_pos _
    rw [Real.exp_neg] at hneg
    have h1 : (1.40022 : ℝ) < (Real.exp (lgtStrongKbar 1))⁻¹ := by linarith
    have h2 := mul_lt_mul_of_pos_right h1 hpos
    rw [inv_mul_cancel₀ hpos.ne'] at h2
    linarith
  have hbc_pos : 0 < lgtCriticalImpact 1 (8 * Real.pi) 1 := by linarith
  have hbc_lt10 : lgtCriticalImpact 1 (8 * Real.pi) 1 < 10 := by linarith
  have h6_lt_bz : 6 < lgtCriticalImpact 1 (8 * Real.pi) 1 *
      (1 + Real.exp (lgtStrongKbar 1 / 1)) := by
    rw [hbc]
    nlinarith
  have hbz_lt_10 : lgtCriticalImpact 1 (8 * Real.pi) 1 *
      (1 + Real.exp (lgtStrongKbar 1 / 1)) < 10 := by
    rw [hbc]
    nlinarith
  have hsign6 := (lgtStrongDeflectionProfile_sign_iff one_pos
    (mul_pos (by norm_num) Real.pi_pos) one_ne_zero hbc_lt6).2.2.1.mpr h6_lt_bz
  have hsign10 := (lgtStrongDeflectionProfile_sign_iff one_pos
    (mul_pos (by norm_num) Real.pi_pos) one_ne_zero hbc_lt10).2.2.2.1.mpr hbz_lt_10
  exact ⟨hbc_lt6, hsign6, hsign10⟩

end StrongDeflectionProfileFig5

end Papers.arxiv_2504_04331

end
