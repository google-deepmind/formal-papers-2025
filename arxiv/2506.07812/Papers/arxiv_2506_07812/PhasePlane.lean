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

public import Papers.arxiv_2506_07812.Defs

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Phase Plane Analysis and Hypocoercivity Estimates for 1D Euler–Poisson

Formalizes the Lagrangian phase-plane ODE system and hypocoercivity decay
lemma from Section 2 of Young-Pil Choi,
Dong-ha Kim, Dowan Koo, and Eitan Tadmor, *Large-time behavior of pressureless Euler--Poisson
equations with background states* (`arXiv:2506.07812v1`).

All declarations live in `namespace Papers.arxiv_2506_07812` on top of `IsPhasePlaneSol`,
`phaseEnergy`, `phaseCross`, `phaseLambda`, and `phaseLyapunov` from
`Papers.arxiv_2506_07812.Defs`: ODE projections, energy/Lyapunov equivalence bounds,
`phaseForceConst`, `phaseLyapunovDeriv`, `exp_gronwall_of_hasDerivAt`, `phaseLyapunov_le_gronwall`,
`tendsto_phase_asymptotic_bound`, `phaseDecayRate0`, `phaseDecayConst0`,
`phase_asymptotic_decay_explicit`, `phase_asymptotic_decay_param_indep`, `phase_asymptotic_decay`,
`phaseDecayRate2`, `phaseDecayConst2`, `phase_exponential_decay_uniform`,
`phase_exponential_decay_param_indep`, `phase_exponential_decay`, and active non-vacuity witnesses.
-/

public section

noncomputable section

open Filter MeasureTheory Set
open scoped Topology intervalIntegral

namespace Papers.arxiv_2506_07812

/-! ### 1. Phase-plane ODE projections -/

/-- Continuity of `w` on `[0, ∞)` for a phase-plane solution. -/
theorem IsPhasePlaneSol.continuousOn_w {ν : ℝ} {w s c : ℝ → ℝ}
    (h : IsPhasePlaneSol ν w s c) : ContinuousOn w (Ici 0) := (isPhasePlaneSol_iff.mp h).1

/-- Continuity of `s` on `[0, ∞)` for a phase-plane solution. -/
theorem IsPhasePlaneSol.continuousOn_s {ν : ℝ} {w s c : ℝ → ℝ}
    (h : IsPhasePlaneSol ν w s c) : ContinuousOn s (Ici 0) := (isPhasePlaneSol_iff.mp h).2.1

/-- Pointwise derivative of `w` on `(0, ∞)` for a phase-plane solution. -/
theorem IsPhasePlaneSol.hasDerivAt_w {ν : ℝ} {w s c : ℝ → ℝ}
    (h : IsPhasePlaneSol ν w s c) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    HasDerivAt w (-ν * w t + 1 - c t * s t) t := ((isPhasePlaneSol_iff.mp h).2.2 t ht).1

/-- Pointwise derivative of `s` on `(0, ∞)` for a phase-plane solution. -/
theorem IsPhasePlaneSol.hasDerivAt_s {ν : ℝ} {w s c : ℝ → ℝ}
    (h : IsPhasePlaneSol ν w s c) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    HasDerivAt s (w t) t := ((isPhasePlaneSol_iff.mp h).2.2 t ht).2

/-! ### 2. Energy, cross term, coupling, and Lyapunov equivalence bounds -/

/-- Nonnegativity of `phaseEnergy` when `0 ≤ cBar`. -/
theorem phaseEnergy_nonneg {cBar : ℝ} (hcBar : 0 ≤ cBar) (s w : ℝ) :
    0 ≤ phaseEnergy cBar s w := by rw [phaseEnergy_def]; positivity

/-- Lower bound of `phaseEnergy` in terms of `(s - 1 / cBar)^2 + w^2`. -/
theorem sq_add_sq_le_phaseEnergy {cMin cBar : ℝ} (hcMin : 0 < cMin) (hc : cMin ≤ cBar)
    (s w : ℝ) : (s - 1 / cBar) ^ 2 + w ^ 2 ≤ (2 / min cMin 1) * phaseEnergy cBar s w := by
  rw [phaseEnergy_def]; have hm : 0 < min cMin 1 := lt_min hcMin one_pos
  have hlow : (min cMin 1 / 2) * ((s - 1 / cBar) ^ 2 + w ^ 2) ≤
      (cBar / 2) * (s - 1 / cBar) ^ 2 + (1 / 2) * w ^ 2 := by
    nlinarith [sq_nonneg (s - 1 / cBar), sq_nonneg w, (min_le_left cMin 1).trans hc,
      min_le_right cMin 1]
  calc (s - 1 / cBar) ^ 2 + w ^ 2
      = (2 / min cMin 1) * ((min cMin 1 / 2) * ((s - 1 / cBar) ^ 2 + w ^ 2)) := by
        field_simp [hm.ne']
    _ ≤ (2 / min cMin 1) * ((cBar / 2) * (s - 1 / cBar) ^ 2 + (1 / 2) * w ^ 2) := by gcongr

/-- Upper bound on `phaseEnergy` from uniform `L^∞` bounds on `s, w` and `cMin ≤ cBar ≤ cMax`. -/
theorem phaseEnergy_le_of_abs_le {cMin cBar cMax B s w : ℝ}
    (hcMin : 0 < cMin) (hc1 : cMin ≤ cBar) (hc2 : cBar ≤ cMax) (hs : |s| ≤ B) (hw : |w| ≤ B) :
    phaseEnergy cBar s w ≤ (cMax / 2) * (B + 1 / cMin) ^ 2 + (1 / 2) * B ^ 2 := by
  rw [phaseEnergy_def]; have hcBar : 0 < cBar := hcMin.trans_le hc1
  have habs : |s - 1 / cBar| ≤ B + 1 / cMin := (abs_sub _ _).trans <| by
    rw [abs_of_pos (one_div_pos.mpr hcBar)]
    exact add_le_add hs (one_div_le_one_div_of_le hcMin hc1)
  have hsq1 : (s - 1 / cBar) ^ 2 ≤ (B + 1 / cMin) ^ 2 :=
    sq_abs (s - 1 / cBar) ▸ pow_le_pow_left₀ (abs_nonneg _) habs 2
  have hsq2 : w ^ 2 ≤ B ^ 2 := sq_abs w ▸ pow_le_pow_left₀ (abs_nonneg _) hw 2
  have hcMax : 0 ≤ cMax := (hcMin.le.trans hc1).trans hc2
  nlinarith

/-- Cauchy--Schwarz bound `|phaseCross cBar s w| ≤ (1 / √cBar) * phaseEnergy cBar s w`. -/
theorem abs_phaseCross_le {cBar : ℝ} (hcBar : 0 < cBar) (s w : ℝ) :
    |phaseCross cBar s w| ≤ (1 / Real.sqrt cBar) * phaseEnergy cBar s w := by
  rw [phaseCross_def, phaseEnergy_def]; have hsqrt : 0 < Real.sqrt cBar := Real.sqrt_pos.mpr hcBar
  have hsq : Real.sqrt cBar ^ 2 = cBar := Real.sq_sqrt hcBar.le
  have hle : |(2 * Real.sqrt cBar) * ((s - 1 / cBar) * w)| ≤
      cBar * (s - 1 / cBar) ^ 2 + w ^ 2 := abs_le.mpr
    ⟨by nlinarith [sq_nonneg (Real.sqrt cBar * (s - 1 / cBar) + w), hsq],
      by nlinarith [sq_nonneg (Real.sqrt cBar * (s - 1 / cBar) - w), hsq]⟩
  rw [abs_mul, abs_of_pos (mul_pos two_pos hsqrt)] at hle
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity)]; linarith

/-- Strict positivity of `phaseLambda` for `0 < ν` and `0 < cBar`. -/
theorem phaseLambda_pos {ν cBar : ℝ} (hν : 0 < ν) (hcBar : 0 < cBar) :
    0 < phaseLambda ν cBar := by
  rw [phaseLambda_def]
  exact lt_min (div_pos hν (by positivity)) (div_pos (Real.sqrt_pos.mpr hcBar) two_pos)

/-- Nonnegativity of `phaseLambda` for `0 ≤ ν` and `0 ≤ cBar`. -/
theorem phaseLambda_nonneg {ν cBar : ℝ} (hν : 0 ≤ ν) (hcBar : 0 ≤ cBar) :
    0 ≤ phaseLambda ν cBar := by
  rw [phaseLambda_def]
  refine le_min (div_nonneg hν ?_) (div_nonneg (Real.sqrt_nonneg _) two_pos.le)
  rcases eq_or_lt_of_le hcBar with rfl | hpos <;> [norm_num; positivity]

/-- Upper bound `phaseLambda ν cBar ≤ √cBar / 2`. -/
theorem phaseLambda_le_sqrt_div_two (ν cBar : ℝ) :
    phaseLambda ν cBar ≤ Real.sqrt cBar / 2 := by rw [phaseLambda_def]; exact min_le_right _ _

/-- Upper bound `phaseLambda ν cBar ≤ ν / (ν^2 / (2 cBar) + 3 / 2)`. -/
theorem phaseLambda_le_damping_ratio (ν cBar : ℝ) :
    phaseLambda ν cBar ≤ ν / (ν ^ 2 / (2 * cBar) + 3 / 2) := by
  rw [phaseLambda_def]; exact min_le_left _ _

/-- Monotonicity of `phaseLambda ν cBar` in `cBar > 0` for `0 ≤ ν`. -/
theorem phaseLambda_mono_right {ν c₁ c₂ : ℝ} (hν : 0 ≤ ν) (hc₁ : 0 < c₁) (hc : c₁ ≤ c₂) :
    phaseLambda ν c₁ ≤ phaseLambda ν c₂ := by
  rw [phaseLambda_def, phaseLambda_def]; have hc₂ : 0 < c₂ := hc₁.trans_le hc
  refine min_le_min (div_le_div_of_nonneg_left hν (by positivity) (by gcongr))
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hc) two_pos.le)

private lemma phaseLambda_mul_abs_cross_le {ν cBar : ℝ} (hcBar : 0 < cBar) (s w : ℝ) :
    phaseLambda ν cBar * |phaseCross cBar s w| ≤ (1 / 2) * phaseEnergy cBar s w := by
  have hsqrt : Real.sqrt cBar ≠ 0 := (Real.sqrt_pos.mpr hcBar).ne'
  calc phaseLambda ν cBar * |phaseCross cBar s w|
      ≤ (Real.sqrt cBar / 2) * ((1 / Real.sqrt cBar) * phaseEnergy cBar s w) :=
        mul_le_mul (phaseLambda_le_sqrt_div_two ν cBar) (abs_phaseCross_le hcBar s w)
          (abs_nonneg _) (by positivity)
    _ = (1 / 2) * phaseEnergy cBar s w := by field_simp [hsqrt]

/-- Lower equivalence `(1 / 2) * phaseEnergy ≤ phaseLyapunov`. -/
theorem half_phaseEnergy_le_phaseLyapunov {ν cBar : ℝ} (hν : 0 ≤ ν) (hcBar : 0 < cBar)
    (s w : ℝ) : (1 / 2) * phaseEnergy cBar s w ≤ phaseLyapunov ν cBar s w := by
  rw [phaseLyapunov_def]; have hprod := phaseLambda_mul_abs_cross_le (ν := ν) hcBar s w
  have hneg := mul_le_mul_of_nonneg_left (neg_abs_le (phaseCross cBar s w))
    (phaseLambda_nonneg hν hcBar.le); linarith

/-- Upper equivalence `phaseLyapunov ≤ 2 * phaseEnergy`. -/
theorem phaseLyapunov_le_two_phaseEnergy {ν cBar : ℝ} (hν : 0 ≤ ν) (hcBar : 0 < cBar)
    (s w : ℝ) : phaseLyapunov ν cBar s w ≤ 2 * phaseEnergy cBar s w := by
  rw [phaseLyapunov_def]; have hE := phaseEnergy_nonneg hcBar.le s w
  have hprod := (mul_le_mul_of_nonneg_left (le_abs_self (phaseCross cBar s w))
    (phaseLambda_nonneg hν hcBar.le)).trans (phaseLambda_mul_abs_cross_le (ν := ν) hcBar s w)
  linarith

/-- Nonnegativity of `phaseLyapunov` for `0 ≤ ν` and `0 < cBar`. -/
theorem phaseLyapunov_nonneg {ν cBar : ℝ} (hν : 0 ≤ ν) (hcBar : 0 < cBar) (s w : ℝ) :
    0 ≤ phaseLyapunov ν cBar s w :=
  (mul_nonneg (by norm_num) (phaseEnergy_nonneg hcBar.le s w)).trans
    (half_phaseEnergy_le_phaseLyapunov hν hcBar s w)

/-- Lower bound of `phaseLyapunov` in terms of `(s - 1 / cBar)^2 + w^2`. -/
theorem sq_add_sq_le_phaseLyapunov {ν cMin cBar : ℝ} (hν : 0 ≤ ν) (hcMin : 0 < cMin)
    (hc : cMin ≤ cBar) (s w : ℝ) :
    (s - 1 / cBar) ^ 2 + w ^ 2 ≤ (4 / min cMin 1) * phaseLyapunov ν cBar s w := by
  have hm : 0 < min cMin 1 := lt_min hcMin one_pos
  calc (s - 1 / cBar) ^ 2 + w ^ 2
      ≤ (2 / min cMin 1) * phaseEnergy cBar s w := sq_add_sq_le_phaseEnergy hcMin hc s w
    _ = (4 / min cMin 1) * ((1 / 2) * phaseEnergy cBar s w) := by field_simp [hm.ne']; ring
    _ ≤ (4 / min cMin 1) * phaseLyapunov ν cBar s w := by
        gcongr; exact half_phaseEnergy_le_phaseLyapunov hν (hcMin.trans_le hc) s w

/-! ### 3. Differential inequality for the phase-plane Lyapunov functional -/

/-- Forcing coefficient `N = B * (B + λ * (B + 1 / cBar))` in the differential inequality. -/
def phaseForceConst (ν cBar B : ℝ) : ℝ := B * (B + phaseLambda ν cBar * (B + 1 / cBar))

theorem phaseForceConst_def (ν cBar B : ℝ) :
    phaseForceConst ν cBar B = B * (B + phaseLambda ν cBar * (B + 1 / cBar)) := by
  unfold phaseForceConst; rfl

/-- Uniform upper bound on `phaseForceConst ν cBar B` independent of `cBar ∈ [cMin, cMax]`. -/
theorem phaseForceConst_le_of_le {ν cMin cBar cMax B : ℝ} (hB : 0 ≤ B)
    (hcMin : 0 < cMin) (hc1 : cMin ≤ cBar) (hc2 : cBar ≤ cMax) :
    phaseForceConst ν cBar B ≤ B * (B + (Real.sqrt cMax / 2) * (B + 1 / cMin)) := by
  rw [phaseForceConst_def]
  have hlam : phaseLambda ν cBar ≤ Real.sqrt cMax / 2 := (phaseLambda_le_sqrt_div_two ν cBar).trans
    (div_le_div_of_nonneg_right (Real.sqrt_le_sqrt hc2) two_pos.le)
  have hinv := add_le_add (le_refl B) (one_div_le_one_div_of_le hcMin hc1)
  have hBinv : 0 ≤ B + 1 / cBar := add_nonneg hB (one_div_nonneg.mpr (hcMin.le.trans hc1))
  gcongr

/-- Explicit time derivative of `phaseLyapunov ν cBar (s t) (w t)` along a solution. -/
def phaseLyapunovDeriv (ν cBar : ℝ) (w s c : ℝ → ℝ) (t : ℝ) : ℝ :=
  (-ν * w t ^ 2 - (c t - cBar) * s t * w t) +
    phaseLambda ν cBar *
      (-cBar * (s t - 1 / cBar) ^ 2 + w t ^ 2 - ν * (s t - 1 / cBar) * w t -
        (c t - cBar) * s t * (s t - 1 / cBar))

theorem phaseLyapunovDeriv_def (ν cBar : ℝ) (w s c : ℝ → ℝ) (t : ℝ) :
    phaseLyapunovDeriv ν cBar w s c t =
      (-ν * w t ^ 2 - (c t - cBar) * s t * w t) +
        phaseLambda ν cBar *
          (-cBar * (s t - 1 / cBar) ^ 2 + w t ^ 2 - ν * (s t - 1 / cBar) * w t -
            (c t - cBar) * s t * (s t - 1 / cBar)) := by
  unfold phaseLyapunovDeriv; rfl

/-- Continuity of `t ↦ phaseLyapunov ν cBar (s t) (w t)` on `[0, ∞)` for a solution. -/
theorem continuousOn_phaseLyapunov {ν cBar : ℝ} {w s c : ℝ → ℝ}
    (hsol : IsPhasePlaneSol ν w s c) :
    ContinuousOn (fun t ↦ phaseLyapunov ν cBar (s t) (w t)) (Ici 0) := by
  simp only [phaseLyapunov_def, phaseEnergy_def, phaseCross_def]
  exact ((continuousOn_const.mul ((hsol.continuousOn_s.sub continuousOn_const).pow 2)).add
    (continuousOn_const.mul (hsol.continuousOn_w.pow 2))).add
    (continuousOn_const.mul ((hsol.continuousOn_s.sub continuousOn_const).mul hsol.continuousOn_w))

/-- Derivative of `t ↦ phaseEnergy cBar (s t) (w t)` on `(0, ∞)`. -/
theorem hasDerivAt_phaseEnergy {ν cBar : ℝ} {w s c : ℝ → ℝ}
    (hsol : IsPhasePlaneSol ν w s c) (hcBar : cBar ≠ 0) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    HasDerivAt (fun τ ↦ phaseEnergy cBar (s τ) (w τ))
      (-ν * w t ^ 2 - (c t - cBar) * s t * w t) t := by
  have h1 := (((hsol.hasDerivAt_s ht).sub_const (1 / cBar)).pow 2).const_mul (cBar / 2)
  have h2 := ((hsol.hasDerivAt_w ht).pow 2).const_mul (1 / 2)
  have hcs : cBar * (s t - 1 / cBar) = cBar * s t - 1 := by rw [mul_sub, mul_one_div_cancel hcBar]
  simp only [phaseEnergy_def]; convert h1.add h2 using 1
  simp only [Nat.add_one_sub_one, pow_one]; push_cast
  rw [show (cBar / 2) * (2 * (s t - 1 / cBar) * w t) = (cBar * (s t - 1 / cBar)) * w t by ring,
    hcs]; ring

/-- Derivative of `t ↦ phaseCross cBar (s t) (w t)` on `(0, ∞)`. -/
theorem hasDerivAt_phaseCross {ν cBar : ℝ} {w s c : ℝ → ℝ}
    (hsol : IsPhasePlaneSol ν w s c) (hcBar : cBar ≠ 0) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    HasDerivAt (fun τ ↦ phaseCross cBar (s τ) (w τ))
      (-cBar * (s t - 1 / cBar) ^ 2 + w t ^ 2 - ν * (s t - 1 / cBar) * w t -
        (c t - cBar) * s t * (s t - 1 / cBar)) t := by
  have hcs : cBar * (s t - 1 / cBar) = cBar * s t - 1 := by rw [mul_sub, mul_one_div_cancel hcBar]
  simp only [phaseCross_def]
  convert ((hsol.hasDerivAt_s ht).sub_const (1 / cBar)).mul (hsol.hasDerivAt_w ht) using 1
  linear_combination -(s t - 1 / cBar) * hcs

/-- Derivative of `t ↦ phaseLyapunov ν cBar (s t) (w t)` on `(0, ∞)`. -/
theorem hasDerivAt_phaseLyapunov {ν cBar : ℝ} {w s c : ℝ → ℝ}
    (hsol : IsPhasePlaneSol ν w s c) (hcBar : cBar ≠ 0) {t : ℝ} (ht : t ∈ Ioi (0 : ℝ)) :
    HasDerivAt (fun τ ↦ phaseLyapunov ν cBar (s τ) (w τ))
      (phaseLyapunovDeriv ν cBar w s c t) t := by
  simp only [phaseLyapunov_def, phaseLyapunovDeriv_def]
  exact (hasDerivAt_phaseEnergy hsol hcBar ht).add
    ((hasDerivAt_phaseCross hsol hcBar ht).const_mul (phaseLambda ν cBar))

/-- Closed hypocoercive differential inequality
`phaseLyapunovDeriv ν cBar w s c t ≤ -(λ / 2) * phaseLyapunov + N * |c t - cBar|`. -/
theorem phaseLyapunovDeriv_le {ν cBar B : ℝ} (hν : 0 < ν) (hcBar : 0 < cBar)
    {w s c : ℝ → ℝ} {t : ℝ} (hs : |s t| ≤ B) (hw : |w t| ≤ B) :
    phaseLyapunovDeriv ν cBar w s c t ≤
      -(phaseLambda ν cBar / 2) * phaseLyapunov ν cBar (s t) (w t) +
        phaseForceConst ν cBar B * |c t - cBar| := by
  rw [phaseLyapunovDeriv_def, phaseForceConst_def]; set lam := phaseLambda ν cBar
  have hlam_pos : 0 < lam := phaseLambda_pos hν hcBar
  have hB : 0 ≤ B := (abs_nonneg (s t)).trans hs
  have hyoung : -ν * (s t - 1 / cBar) * w t ≤
      (cBar / 2) * (s t - 1 / cBar) ^ 2 + (ν ^ 2 / (2 * cBar)) * w t ^ 2 := by
    have hsq : 0 ≤ (cBar * (s t - 1 / cBar) + ν * w t) ^ 2 / (2 * cBar) := by positivity
    have hid : (cBar / 2) * (s t - 1 / cBar) ^ 2 + (ν ^ 2 / (2 * cBar)) * w t ^ 2 +
        ν * (s t - 1 / cBar) * w t =
        (cBar * (s t - 1 / cBar) + ν * w t) ^ 2 / (2 * cBar) := by field_simp [hcBar.ne']; ring
    linarith
  have hlam_bound : lam * (ν ^ 2 / (2 * cBar) + 3 / 2) ≤ ν :=
    (le_div_iff₀ (by positivity)).mp (phaseLambda_le_damping_ratio ν cBar)
  have hdiss : -ν * w t ^ 2 + lam * (-cBar * (s t - 1 / cBar) ^ 2 + w t ^ 2 -
      ν * (s t - 1 / cBar) * w t) ≤ -lam * phaseEnergy cBar (s t) (w t) := by
    have h1 := mul_le_mul_of_nonneg_left (by linarith :
      -cBar * (s t - 1 / cBar) ^ 2 + w t ^ 2 - ν * (s t - 1 / cBar) * w t ≤
        -(cBar / 2) * (s t - 1 / cBar) ^ 2 + (1 + ν ^ 2 / (2 * cBar)) * w t ^ 2) hlam_pos.le
    have h2 : (-ν + lam * (1 + ν ^ 2 / (2 * cBar))) * w t ^ 2 ≤ -(lam / 2) * w t ^ 2 :=
      mul_le_mul_of_nonneg_right (by linarith) (sq_nonneg _)
    rw [phaseEnergy_def]; linarith
  have hlyap : -lam * phaseEnergy cBar (s t) (w t) ≤
      -(lam / 2) * phaseLyapunov ν cBar (s t) (w t) := by
    nlinarith [phaseLyapunov_le_two_phaseEnergy hν.le hcBar (s t) (w t)]
  have habs_s : |s t - 1 / cBar| ≤ B + 1 / cBar :=
    (abs_sub _ _).trans (by rw [abs_of_pos (one_div_pos.mpr hcBar)]; exact add_le_add hs le_rfl)
  have hforce : ∀ u M : ℝ, |u| ≤ M → -(c t - cBar) * s t * u ≤ B * M * |c t - cBar| :=
    fun u M hu ↦ (le_abs_self _).trans <| by
      rw [abs_mul, abs_mul, abs_neg, mul_assoc]
      exact (mul_le_mul_of_nonneg_left (mul_le_mul hs hu (abs_nonneg _) hB)
        (abs_nonneg _)).trans_eq (by ring)
  have hf1 : -(c t - cBar) * s t * w t ≤ B ^ 2 * |c t - cBar| := by simpa [sq] using hforce _ B hw
  have hf2 := hforce (s t - 1 / cBar) (B + 1 / cBar) habs_s
  linarith [hdiss, hlyap, hf1, mul_le_mul_of_nonneg_left hf2 hlam_pos.le]

/-! ### 4. Exponential Grönwall inequality on `[0, ∞)` -/

private lemma intervalIntegrable_exp_mul_of_continuousOn_Ioi {α : ℝ} {f : ℝ → ℝ}
    (hf_cont : ContinuousOn f (Ioi 0)) {t : ℝ} (ht : 0 ≤ t)
    (hf_bdd : ∃ M, ∀ τ ∈ Ioc 0 t, |f τ| ≤ M) :
    IntervalIntegrable (fun τ ↦ Real.exp (α * τ) * f τ) volume 0 t := by
  obtain ⟨M, hM⟩ := hf_bdd; rw [intervalIntegrable_iff_integrableOn_Ioc_of_le ht]
  have haesm :
      AEStronglyMeasurable (fun τ ↦ Real.exp (α * τ) * f τ) (volume.restrict (Ioc 0 t)) := by
    rw [← Measure.restrict_congr_set Ioo_ae_eq_Ioc]
    exact ((Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul
      (hf_cont.mono Ioo_subset_Ioi_self)).aestronglyMeasurable measurableSet_Ioo
  refine IntegrableOn.of_bound measure_Ioc_lt_top haesm (Real.exp (max (α * t) 0) * M) ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with τ hτ
  have hατ : α * τ ≤ max (α * t) 0 := by
    rcases le_or_gt 0 α with hα | hα
    · exact (mul_le_mul_of_nonneg_left hτ.2 hα).trans (le_max_left _ _)
    · exact (mul_nonpos_of_nonpos_of_nonneg hα.le hτ.1.le).trans (le_max_right _ _)
  rw [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _)]
  exact mul_le_mul (Real.exp_le_exp.mpr hατ) (hM τ hτ) (abs_nonneg _) (Real.exp_pos _).le

/-- Exponential Grönwall inequality on `[0, ∞)` for a function `y` continuous on `[0, ∞)` and
differentiable on `(0, ∞)` satisfying `y' τ ≤ -α * y τ + f τ`, with `f` continuous on `(0, ∞)`
and bounded on `(0, t]`. -/
theorem exp_gronwall_of_hasDerivAt {α : ℝ} {y y' f : ℝ → ℝ}
    (hy_cont : ContinuousOn y (Ici 0)) (hy_deriv : ∀ τ ∈ Ioi (0 : ℝ), HasDerivAt y (y' τ) τ)
    (hy_ineq : ∀ τ ∈ Ioi (0 : ℝ), y' τ ≤ -α * y τ + f τ) (hf_cont : ContinuousOn f (Ioi 0))
    {t : ℝ} (ht : 0 ≤ t) (hf_bdd : ∃ M, ∀ τ ∈ Ioc 0 t, |f τ| ≤ M) :
    y t ≤ y 0 * Real.exp (-α * t) + ∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * f τ := by
  rcases eq_or_lt_of_le ht with rfl | _
  · simp
  have hInt := intervalIntegrable_exp_mul_of_continuousOn_Ioi (α := α) hf_cont ht hf_bdd
  let F : ℝ → ℝ := fun τ ↦ ∫ s in (0 : ℝ)..τ, Real.exp (α * s) * f s
  have hF_cont : ContinuousOn F (Icc 0 t) := by
    simpa only [F, uIcc_of_le ht] using
      intervalIntegral.continuousOn_primitive_interval' hInt left_mem_uIcc
  have hF_deriv : ∀ τ ∈ Ioo 0 t, HasDerivAt F (Real.exp (α * τ) * f τ) τ := fun τ hτ ↦ by
    have hcont_ef : ContinuousOn (fun s ↦ Real.exp (α * s) * f s) (Ioi 0) :=
      (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn.mul hf_cont
    exact intervalIntegral.integral_hasDerivAt_right
      (hInt.mono_set (uIcc_subset_uIcc_left (by
        simpa only [uIcc_of_le ht] using Ioo_subset_Icc_self hτ)))
      (hcont_ef.stronglyMeasurableAtFilter isOpen_Ioi τ hτ.1)
      (hcont_ef.continuousAt (isOpen_Ioi.mem_nhds hτ.1))
  let z : ℝ → ℝ := fun τ ↦ y τ * Real.exp (α * τ) - F τ
  have hz_cont : ContinuousOn z (Icc 0 t) := ((hy_cont.mono Icc_subset_Ici_self).mul
    (Real.continuous_exp.comp (continuous_const.mul continuous_id)).continuousOn).sub hF_cont
  have hz_deriv : ∀ τ ∈ interior (Icc 0 t),
      HasDerivWithinAt z ((y' τ + α * y τ - f τ) * Real.exp (α * τ)) (interior (Icc 0 t)) τ :=
    fun τ hτ ↦ by
      rw [interior_Icc] at hτ
      have hexp : HasDerivAt (fun s ↦ Real.exp (α * s)) (Real.exp (α * τ) * α) τ := by
        simpa [mul_comm] using ((hasDerivAt_id τ).const_mul α).exp
      exact (by convert ((hy_deriv τ hτ.1).mul hexp).sub (hF_deriv τ hτ) using 1; ring :
        HasDerivAt z ((y' τ + α * y τ - f τ) * Real.exp (α * τ)) τ).hasDerivWithinAt
  have hz_nonpos : ∀ τ ∈ interior (Icc 0 t), (y' τ + α * y τ - f τ) * Real.exp (α * τ) ≤ 0 :=
    fun τ hτ ↦ by
      rw [interior_Icc] at hτ
      exact mul_nonpos_of_nonpos_of_nonneg (by linarith [hy_ineq τ hτ.1]) (Real.exp_pos _).le
  have hzt0 : z t ≤ z 0 :=
    (antitoneOn_of_hasDerivWithinAt_nonpos (convex_Icc 0 t) hz_cont hz_deriv hz_nonpos)
      (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  have hy_exp_le : y t * Real.exp (α * t) ≤ y 0 + ∫ τ in (0 : ℝ)..t, Real.exp (α * τ) * f τ := by
    have h0 : z 0 = y 0 := by simp [z, F]
    linarith [hzt0.trans_eq h0]
  have hmul_le := mul_le_mul_of_nonneg_right hy_exp_le (Real.exp_pos (-α * t)).le
  have hlhs : (y t * Real.exp (α * t)) * Real.exp (-α * t) = y t := by
    rw [mul_assoc, ← Real.exp_add]; simp
  have hrhs : (y 0 + ∫ τ in (0 : ℝ)..t, Real.exp (α * τ) * f τ) * Real.exp (-α * t) =
      y 0 * Real.exp (-α * t) + ∫ τ in (0 : ℝ)..t, Real.exp (-α * (t - τ)) * f τ := by
    rw [add_mul, mul_comm (∫ τ in (0 : ℝ)..t, Real.exp (α * τ) * f τ),
      ← intervalIntegral.integral_const_mul]
    congr 1; refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [← mul_assoc, ← Real.exp_add]; congr 2; ring
  linarith

private lemma phaseLyapunov_le_gronwall_majorant {ν cBar B : ℝ} (hν : 0 < ν) (hcBar : 0 < cBar)
    {w s c m : ℝ → ℝ} (hsol : IsPhasePlaneSol ν w s c)
    (hsw : ∀ t ≥ 0, |s t| ≤ B ∧ |w t| ≤ B)
    (hm_cont : ContinuousOn m (Ioi 0)) (hc_m : ∀ τ > 0, |c τ - cBar| ≤ m τ)
    {t : ℝ} (ht : 0 ≤ t) (hm_bdd : ∃ M, ∀ τ ∈ Ioc 0 t, |m τ| ≤ M) :
    phaseLyapunov ν cBar (s t) (w t) ≤
      phaseLyapunov ν cBar (s 0) (w 0) * Real.exp (-(phaseLambda ν cBar / 2) * t) +
        phaseForceConst ν cBar B *
          ∫ τ in (0 : ℝ)..t, Real.exp (-(phaseLambda ν cBar / 2) * (t - τ)) * m τ := by
  let N := phaseForceConst ν cBar B
  have hN : 0 ≤ N := by
    have hB : 0 ≤ B := (abs_nonneg (s 0)).trans (hsw 0 le_rfl).1
    have hlam : 0 ≤ phaseLambda ν cBar := phaseLambda_nonneg hν.le hcBar.le
    dsimp only [N]; rw [phaseForceConst_def]; positivity
  obtain ⟨M, hM⟩ := hm_bdd
  have hNM : ∃ K, ∀ τ ∈ Ioc 0 t, |N * m τ| ≤ K := ⟨N * M, fun τ hτ ↦ by
    rw [abs_mul, abs_of_nonneg hN]; exact mul_le_mul_of_nonneg_left (hM τ hτ) hN⟩
  have hgron := exp_gronwall_of_hasDerivAt (f := fun τ ↦ N * m τ) (continuousOn_phaseLyapunov hsol)
    (fun τ hτ ↦ hasDerivAt_phaseLyapunov hsol hcBar.ne' hτ)
    (fun τ hτ ↦ (phaseLyapunovDeriv_le hν hcBar (hsw τ hτ.le).1 (hsw τ hτ.le).2).trans
      (add_le_add (le_refl _) (mul_le_mul_of_nonneg_left (hc_m τ hτ) hN)))
    (continuousOn_const.mul hm_cont) ht hNM
  have heq : (∫ τ in (0 : ℝ)..t, Real.exp (-(phaseLambda ν cBar / 2) * (t - τ)) * (N * m τ)) =
      N * ∫ τ in (0 : ℝ)..t, Real.exp (-(phaseLambda ν cBar / 2) * (t - τ)) * m τ := by
    rw [← intervalIntegral.integral_const_mul]
    exact intervalIntegral.integral_congr fun τ _ ↦ by ring
  dsimp only [N] at heq; rwa [heq] at hgron

/-- Grönwall bound applied directly to `phaseLyapunov` along a phase-plane solution. -/
theorem phaseLyapunov_le_gronwall {ν cBar B : ℝ} (hν : 0 < ν) (hcBar : 0 < cBar)
    {w s c : ℝ → ℝ} (hsol : IsPhasePlaneSol ν w s c) (hc_cont : ContinuousOn c (Ioi 0))
    (hsw : ∀ t ≥ 0, |s t| ≤ B ∧ |w t| ≤ B)
    {cMin cMax : ℝ} (hc_bnd : ∀ t ≥ 0, cMin ≤ c t ∧ c t ≤ cMax) {t : ℝ} (ht : 0 ≤ t) :
    phaseLyapunov ν cBar (s t) (w t) ≤
      phaseLyapunov ν cBar (s 0) (w 0) * Real.exp (-(phaseLambda ν cBar / 2) * t) +
        phaseForceConst ν cBar B *
          ∫ τ in (0 : ℝ)..t, Real.exp (-(phaseLambda ν cBar / 2) * (t - τ)) * |c τ - cBar| := by
  refine phaseLyapunov_le_gronwall_majorant hν hcBar hsol hsw
    ((hc_cont.sub continuousOn_const).abs) (fun _ _ ↦ le_rfl) ht
    ⟨max cMax cBar - min cMin cBar, fun τ hτ ↦ ?_⟩
  have hcτ := hc_bnd τ hτ.1.le
  dsimp only [Pi.sub_apply]; rw [abs_abs]
  exact abs_le.mpr
    ⟨by linarith [hcτ.1, min_le_left cMin cBar, min_le_right cMin cBar,
        le_max_left cMax cBar, le_max_right cMax cBar],
      by linarith [hcτ.2, min_le_left cMin cBar, min_le_right cMin cBar,
        le_max_left cMax cBar, le_max_right cMax cBar]⟩

/-! ### 5. Helper bounds for integrals and asymptotic suprema -/

private lemma tendsto_exp_neg_mul_zero {r : ℝ} (hr : 0 < r) :
    Tendsto (fun t ↦ Real.exp (-r * t)) atTop (𝓝 0) :=
  Real.tendsto_exp_atBot.comp (tendsto_atBot.mpr fun b ↦
    Filter.eventually_atTop.mpr ⟨max ((-b) / r) 0, fun t ht ↦
      by nlinarith [(div_le_iff₀ hr).mp ((le_max_left _ _).trans ht)]⟩)

private lemma cBar_mem_Icc_of_tendsto {cMin cMax cBar : ℝ} {c g : ℝ → ℝ}
    (hc_bnd : ∀ t ≥ 0, cMin ≤ c t ∧ c t ≤ cMax) (hc_g : ∀ t ≥ 0, |c t - cBar| ≤ g t)
    (hg_tendsto : Tendsto g atTop (𝓝 0)) : cMin ≤ cBar ∧ cBar ≤ cMax := by
  have hbound : ∀ ε > 0, cMin - ε ≤ cBar ∧ cBar ≤ cMax + ε := fun ε hε ↦ by
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hg_tendsto ε hε
    let t := max T 0; have ht0 : 0 ≤ t := le_max_right _ _
    have hg_lt : g t < ε := (le_abs_self _).trans_lt <| by
      simpa [Real.dist_eq, sub_zero] using hT t (le_max_left _ _)
    have hct := hc_bnd t ht0; have hdiff := abs_le.mp (hc_g t ht0)
    exact ⟨by linarith, by linarith⟩
  exact ⟨le_of_forall_pos_le_add fun ε hε ↦ by linarith [(hbound ε hε).1],
    le_of_forall_pos_le_add fun ε hε ↦ (hbound ε hε).2⟩

private lemma integral_exp_mul_eq {k a b : ℝ} (hk : k ≠ 0) :
    ∫ τ in a..b, Real.exp (k * τ) = (Real.exp (k * b) - Real.exp (k * a)) / k := by
  have hderiv : ∀ x : ℝ, HasDerivAt (fun y ↦ Real.exp (k * y) / k) (Real.exp (k * x)) x :=
    fun x ↦ by
      have h1 : HasDerivAt (fun y ↦ Real.exp (k * y)) (Real.exp (k * x) * k) x := by
        simpa [mul_comm] using ((hasDerivAt_id x).const_mul k).exp
      convert h1.div_const k using 1; field_simp [hk]
  have hcont : Continuous (fun x ↦ Real.exp (k * x)) :=
    Real.continuous_exp.comp (continuous_const.mul continuous_id)
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun x _ ↦ hderiv x)
    (hcont.intervalIntegrable a b), sub_div]

private lemma integral_exp_decay_mul_le {lam t a b M : ℝ} (hlam : 0 < lam) (hab : a ≤ b)
    (hM : 0 ≤ M) {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable (fun τ ↦ Real.exp (-(lam / 2) * (t - τ)) * f τ) volume a b)
    (hf_le : ∀ τ ∈ Icc a b, f τ ≤ M) :
    (∫ τ in a..b, Real.exp (-(lam / 2) * (t - τ)) * f τ) ≤
      (2 * M / lam) * Real.exp (-(lam / 2) * (t - b)) := by
  have hInt_rhs : IntervalIntegrable (fun τ ↦ Real.exp (-(lam / 2) * (t - τ)) * M) volume a b :=
    ((Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).mul continuous_const).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on hab hf_int hInt_rhs fun τ hτ ↦
    mul_le_mul_of_nonneg_left (hf_le τ hτ) (Real.exp_pos _).le
  have heval : (∫ τ in a..b, Real.exp (-(lam / 2) * (t - τ)) * M) =
      M * Real.exp (-(lam / 2) * t) * ∫ τ in a..b, Real.exp ((lam / 2) * τ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [show -(lam / 2) * (t - τ) = -(lam / 2) * t + (lam / 2) * τ by ring, Real.exp_add]; ring
  have hint_val := integral_exp_mul_eq (a := a) (b := b) (by positivity : lam / 2 ≠ 0)
  have hnum : Real.exp ((lam / 2) * b) - Real.exp ((lam / 2) * a) ≤
      Real.exp ((lam / 2) * b) := by linarith [Real.exp_pos ((lam / 2) * a)]
  calc (∫ τ in a..b, Real.exp (-(lam / 2) * (t - τ)) * f τ)
      ≤ M * Real.exp (-(lam / 2) * t) * (Real.exp ((lam / 2) * b) / (lam / 2)) :=
        (hmono.trans (heval.trans (by rw [hint_val])).le).trans (by gcongr)
    _ = (2 * M / lam) * Real.exp (-(lam / 2) * (t - b)) := by
        rw [show -(lam / 2) * (t - b) = -(lam / 2) * t + (lam / 2) * b by ring, Real.exp_add]
        field_simp [hlam.ne']

private lemma integral_exp_decay_mul_exp_le {lam r₁ C₁ t : ℝ} (hlam : 0 < lam)
    (ht : 0 ≤ t) {f : ℝ → ℝ}
    (hf_int : IntervalIntegrable (fun τ ↦ Real.exp (-(lam / 2) * (t - τ)) * f τ) volume 0 t)
    (hf_exp : ∀ τ ≥ 0, f τ ≤ C₁ * Real.exp (-r₁ * τ)) :
    (∫ τ in (0 : ℝ)..t, Real.exp (-(lam / 2) * (t - τ)) * f τ) ≤
      (4 * max C₁ 0 / lam) * Real.exp (-min (lam / 4) r₁ * t) := by
  set α := min (lam / 4) r₁
  have hα_le_lam : α ≤ lam / 4 := min_le_left _ _
  have hα_le_r₁ : α ≤ r₁ := min_le_right _ _
  have hInt_rhs : IntervalIntegrable
      (fun τ ↦ Real.exp (-(lam / 2) * (t - τ)) * (max C₁ 0 * Real.exp (-α * τ))) volume 0 t :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
      (continuous_const.mul
        (Real.continuous_exp.comp (continuous_const.mul continuous_id)))).intervalIntegrable _ _
  have hmono := intervalIntegral.integral_mono_on ht hf_int hInt_rhs fun τ hτ ↦
    mul_le_mul_of_nonneg_left ((hf_exp τ hτ.1).trans (mul_le_mul (le_max_left _ _)
      (Real.exp_le_exp.mpr (by nlinarith [hτ.1])) (Real.exp_pos _).le (le_max_right _ _)))
      (Real.exp_pos _).le
  have hk_ge : lam / 4 ≤ lam / 2 - α := by linarith
  have hk_pos : 0 < lam / 2 - α := lt_of_lt_of_le (by positivity) hk_ge
  have heval :
      (∫ τ in (0 : ℝ)..t, Real.exp (-(lam / 2) * (t - τ)) * (max C₁ 0 * Real.exp (-α * τ))) =
      max C₁ 0 * Real.exp (-(lam / 2) * t) * ∫ τ in (0 : ℝ)..t, Real.exp ((lam / 2 - α) * τ) := by
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun τ _ ↦ ?_
    rw [show -(lam / 2) * (t - τ) = -(lam / 2) * t + (lam / 2) * τ by ring, Real.exp_add,
      show Real.exp (-(lam / 2) * t) * Real.exp ((lam / 2) * τ) *
        (max C₁ 0 * Real.exp (-α * τ)) = max C₁ 0 * Real.exp (-(lam / 2) * t) *
        (Real.exp ((lam / 2) * τ) * Real.exp (-α * τ)) by ring, ← Real.exp_add]
    congr 3; ring
  have hint_val := integral_exp_mul_eq (a := 0) (b := t) hk_pos.ne'
  simp only [mul_zero, Real.exp_zero] at hint_val
  have hdiv : (Real.exp ((lam / 2 - α) * t) - 1) / (lam / 2 - α) ≤
      Real.exp ((lam / 2 - α) * t) / (lam / 4) :=
    div_le_div₀ (Real.exp_pos _).le (by linarith) (by positivity) hk_ge
  calc (∫ τ in (0 : ℝ)..t, Real.exp (-(lam / 2) * (t - τ)) * f τ)
      ≤ max C₁ 0 * Real.exp (-(lam / 2) * t) * (Real.exp ((lam / 2 - α) * t) / (lam / 4)) :=
        (hmono.trans (heval.trans (by rw [hint_val])).le).trans
          (mul_le_mul_of_nonneg_left hdiv (mul_nonneg (le_max_right _ _) (Real.exp_pos _).le))
    _ = (4 * max C₁ 0 / lam) * Real.exp (-α * t) := by
        rw [show Real.exp (-α * t) = Real.exp (-(lam / 2) * t) * Real.exp ((lam / 2 - α) * t) by
          rw [← Real.exp_add]; congr 1; ring]
        field_simp [hlam.ne']

private lemma phaseLyapunov_le_gronwall_uniform {ν B cMin cMax cBar : ℝ}
    (hν : 0 < ν) (hB : 0 < B) (hcMin : 0 < cMin) (hcBar : 0 < cBar)
    (hcBar_min : cMin ≤ cBar) (hcBar_max : cBar ≤ cMax)
    {w s c m : ℝ → ℝ} (hsol : IsPhasePlaneSol ν w s c)
    (hsw : ∀ t ≥ 0, |s t| ≤ B ∧ |w t| ≤ B)
    (hm_cont : ContinuousOn m (Ici 0)) (hm_nn : ∀ t ≥ 0, 0 ≤ m t)
    (hc_m : ∀ t ≥ 0, |c t - cBar| ≤ m t)
    (hm_bdd : ∀ t ≥ 0, ∃ M, ∀ τ ∈ Ioc 0 t, |m τ| ≤ M) :
    phaseLambda ν cMin ≤ phaseLambda ν cBar ∧
      ∀ t ≥ 0,
        phaseLyapunov ν cBar (s t) (w t) ≤
          2 * ((cMax / 2) * (B + 1 / cMin) ^ 2 + (1 / 2) * B ^ 2) *
            Real.exp (-(phaseLambda ν cBar / 2) * t) +
          B * (B + (Real.sqrt cMax / 2) * (B + 1 / cMin)) *
            ∫ τ in (0 : ℝ)..t, Real.exp (-(phaseLambda ν cBar / 2) * (t - τ)) * m τ := by
  refine ⟨phaseLambda_mono_right hν.le hcMin hcBar_min, fun t ht ↦ ?_⟩
  have hgron := phaseLyapunov_le_gronwall_majorant hν hcBar hsol hsw
    (hm_cont.mono Ioi_subset_Ici_self) (fun τ hτ ↦ hc_m τ hτ.le) ht (hm_bdd t ht)
  have hy0 : phaseLyapunov ν cBar (s 0) (w 0) ≤
      2 * ((cMax / 2) * (B + 1 / cMin) ^ 2 + (1 / 2) * B ^ 2) :=
    (phaseLyapunov_le_two_phaseEnergy hν.le hcBar (s 0) (w 0)).trans (mul_le_mul_of_nonneg_left
      (phaseEnergy_le_of_abs_le hcMin hcBar_min hcBar_max (hsw 0 le_rfl).1 (hsw 0 le_rfl).2)
      two_pos.le)
  have hN := phaseForceConst_le_of_le (ν := ν) hB.le hcMin hcBar_min hcBar_max
  have hint_nn : 0 ≤ ∫ τ in (0 : ℝ)..t, Real.exp (-(phaseLambda ν cBar / 2) * (t - τ)) * m τ :=
    intervalIntegral.integral_nonneg ht fun τ hτ ↦ mul_nonneg (Real.exp_pos _).le (hm_nn τ hτ.1)
  exact hgron.trans (add_le_add (mul_le_mul_of_nonneg_right hy0 (Real.exp_pos _).le)
    (mul_le_mul_of_nonneg_right hN hint_nn))

/-- Convergence to `0` of the asymptotic phase-plane upper bound
`C₀ * (exp (-r₀ * t) + sup_{[t/2, t]} g)`. -/
theorem tendsto_phase_asymptotic_bound {C₀ r₀ : ℝ} (hr₀ : 0 < r₀) {g : ℝ → ℝ}
    (hg_nonneg : ∀ t ≥ 0, 0 ≤ g t) (hg_tendsto : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun t ↦ C₀ * (Real.exp (-r₀ * t) + sSup (g '' Icc (t / 2) t))) atTop (𝓝 0) := by
  have hsup : Tendsto (fun t ↦ sSup (g '' Icc (t / 2) t)) atTop (𝓝 0) := by
    rw [Metric.tendsto_atTop]; intro ε hε
    obtain ⟨T, hT⟩ := Metric.tendsto_atTop.mp hg_tendsto (ε / 2) (half_pos hε)
    refine ⟨max (2 * T) 0, fun t ht ↦ ?_⟩
    have ht0 : 0 ≤ t := (le_max_right _ _).trans ht
    have h2T : 2 * T ≤ t := (le_max_left _ _).trans ht
    have ht_half : t / 2 ≤ t := by linarith
    have hupp : ∀ y ∈ g '' Icc (t / 2) t, y ≤ ε / 2 := by
      rintro y ⟨τ, hτ, rfl⟩
      have := hT τ (by linarith [hτ.1]); rw [Real.dist_eq, sub_zero] at this
      exact ((le_abs_self _).trans_lt this).le
    have hlow : 0 ≤ sSup (g '' Icc (t / 2) t) :=
      le_csSup_of_le ⟨ε / 2, hupp⟩ ⟨t, ⟨ht_half, le_rfl⟩, rfl⟩ (hg_nonneg t ht0)
    have hle : sSup (g '' Icc (t / 2) t) ≤ ε / 2 :=
      csSup_le ⟨g t, t, ⟨ht_half, le_rfl⟩, rfl⟩ hupp
    rw [Real.dist_eq, sub_zero, abs_of_nonneg hlow]; linarith
  simpa using tendsto_const_nhds.mul ((tendsto_exp_neg_mul_zero hr₀).add hsup)

/-! ### 6. Lemma `lem:phase`: Asymptotic and exponential decay -/

/-- Decay rate `r₀(ν, cBar) = phaseLambda ν cBar / 4` for the asymptotic estimate. -/
def phaseDecayRate0 (ν cBar : ℝ) : ℝ := phaseLambda ν cBar / 4

theorem phaseDecayRate0_def (ν cBar : ℝ) : phaseDecayRate0 ν cBar = phaseLambda ν cBar / 4 := by
  unfold phaseDecayRate0; rfl

/-- Strict positivity of `phaseDecayRate0`. -/
theorem phaseDecayRate0_pos {ν cBar : ℝ} (hν : 0 < ν) (hcBar : 0 < cBar) :
    0 < phaseDecayRate0 ν cBar := by
  rw [phaseDecayRate0_def]; exact div_pos (phaseLambda_pos hν hcBar) (by norm_num)

/-- Uniform constant `C₀(ν, B, cMin, cMax)` for the asymptotic estimate, independent of `cBar`. -/
def phaseDecayConst0 (ν B cMin cMax : ℝ) : ℝ :=
  (4 / min cMin 1) * (2 * ((cMax / 2) * (B + 1 / cMin) ^ 2 + (1 / 2) * B ^ 2) +
    2 * (B * (B + (Real.sqrt cMax / 2) * (B + 1 / cMin))) * (cMax - cMin + 1) /
      phaseLambda ν cMin)

theorem phaseDecayConst0_def (ν B cMin cMax : ℝ) :
    phaseDecayConst0 ν B cMin cMax = (4 / min cMin 1) *
      (2 * ((cMax / 2) * (B + 1 / cMin) ^ 2 + (1 / 2) * B ^ 2) +
        2 * (B * (B + (Real.sqrt cMax / 2) * (B + 1 / cMin))) * (cMax - cMin + 1) /
          phaseLambda ν cMin) := by
  unfold phaseDecayConst0; rfl

/-- Strict positivity of `phaseDecayConst0`. -/
theorem phaseDecayConst0_pos {ν B cMin cMax : ℝ} (hν : 0 < ν) (hB : 0 < B)
    (hcMin : 0 < cMin) (hcMinMax : cMin ≤ cMax) :
    0 < phaseDecayConst0 ν B cMin cMax := by
  rw [phaseDecayConst0_def]
  have hm : 0 < min cMin 1 := lt_min hcMin one_pos
  have hlam : 0 < phaseLambda ν cMin := phaseLambda_pos hν hcMin
  have hcMax : 0 < cMax := hcMin.trans_le hcMinMax
  have hdiff : 0 ≤ cMax - cMin + 1 := by linarith
  positivity

/-- Explicit uniform version of the first part of Lemma `lem:phase` using `phaseDecayConst0` and
`phaseDecayRate0`. -/
theorem phase_asymptotic_decay_explicit {ν B cMin cMax cBar : ℝ}
    (hν : 0 < ν) (hB : 0 < B) (hcMin : 0 < cMin) (hcMinMax : cMin ≤ cMax) (hcBar : 0 < cBar)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ici 0)) (hg_nonneg : ∀ t ≥ 0, 0 ≤ g t)
    (hg_tendsto : Tendsto g atTop (𝓝 0))
    {w s c : ℝ → ℝ} (hsol : IsPhasePlaneSol ν w s c)
    (hsw : ∀ t ≥ 0, |s t| ≤ B ∧ |w t| ≤ B) (hc_bnd : ∀ t ≥ 0, cMin ≤ c t ∧ c t ≤ cMax)
    (hc_g : ∀ t ≥ 0, |c t - cBar| ≤ g t) :
    (∀ t ≥ 0,
      (s t - 1 / cBar) ^ 2 + w t ^ 2 ≤
        phaseDecayConst0 ν B cMin cMax *
          (Real.exp (-phaseDecayRate0 ν cBar * t) + sSup (g '' Icc (t / 2) t))) ∧
    Tendsto
      (fun t ↦ phaseDecayConst0 ν B cMin cMax *
        (Real.exp (-phaseDecayRate0 ν cBar * t) + sSup (g '' Icc (t / 2) t)))
      atTop (𝓝 0) := by
  obtain ⟨hcBar_min, hcBar_max⟩ := cBar_mem_Icc_of_tendsto hc_bnd hc_g hg_tendsto
  let m : ℝ → ℝ := fun τ ↦ min (cMax - cMin) (g τ)
  have hm_cont : ContinuousOn m (Ici 0) := continuousOn_const.inf hg_cont
  have hm_nn : ∀ τ ≥ 0, 0 ≤ m τ := fun τ hτ ↦ le_min (by linarith) (hg_nonneg τ hτ)
  obtain ⟨hlamM_le, hy_unif⟩ := phaseLyapunov_le_gronwall_uniform hν hB hcMin hcBar hcBar_min
    hcBar_max hsol hsw hm_cont hm_nn
    (fun τ hτ ↦ le_min (abs_le.mpr
      ⟨by linarith [(hc_bnd τ hτ).1, hcBar_max], by linarith [(hc_bnd τ hτ).2, hcBar_min]⟩)
      (hc_g τ hτ))
    (fun t _ ↦ ⟨cMax - cMin, fun τ hτ ↦ by
      rw [abs_of_nonneg (hm_nn τ hτ.1.le)]; exact min_le_left _ _⟩)
  refine ⟨fun t ht ↦ ?_, tendsto_phase_asymptotic_bound (phaseDecayRate0_pos hν hcBar)
    hg_nonneg hg_tendsto⟩
  set lam := phaseLambda ν cBar; set lamM := phaseLambda ν cMin
  set y0U := 2 * ((cMax / 2) * (B + 1 / cMin) ^ 2 + (1 / 2) * B ^ 2)
  set nU := B * (B + (Real.sqrt cMax / 2) * (B + 1 / cMin))
  have hlam_pos : 0 < lam := phaseLambda_pos hν hcBar
  have hlamM_pos : 0 < lamM := phaseLambda_pos hν hcMin
  have hInt : IntervalIntegrable (fun τ ↦ Real.exp (-(lam / 2) * (t - τ)) * m τ) volume 0 t :=
    (((Real.continuous_exp.comp (continuous_const.mul
      (continuous_const.sub continuous_id))).continuousOn).mul
      (hm_cont.mono (by rw [uIcc_of_le ht]; exact Icc_subset_Ici_self))).intervalIntegrable
  have ht_half : 0 ≤ t / 2 := by linarith
  have ht_half_le : t / 2 ≤ t := by linarith
  have hsub : t / 2 ∈ uIcc 0 t := by rw [uIcc_of_le ht]; exact ⟨ht_half, ht_half_le⟩
  have hInt1 := hInt.mono_set (uIcc_subset_uIcc_left hsub)
  have hInt2 := hInt.mono_set (uIcc_subset_uIcc_right hsub)
  have hpart1 : (∫ τ in (0 : ℝ)..(t / 2), Real.exp (-(lam / 2) * (t - τ)) * m τ) ≤
      (2 * (cMax - cMin) / lamM) * Real.exp (-(lam / 4) * t) := by
    have h1 := integral_exp_decay_mul_le hlam_pos ht_half (M := cMax - cMin) (by linarith) hInt1
      fun _ _ ↦ min_le_left _ _
    rw [show -(lam / 2) * (t - t / 2) = -(lam / 4) * t by ring] at h1
    exact h1.trans (mul_le_mul_of_nonneg_right (by gcongr) (Real.exp_pos _).le)
  set S := sSup (g '' Icc (t / 2) t)
  have hcomp : IsCompact (g '' Icc (t / 2) t) :=
    isCompact_Icc.image_of_continuousOn (hg_cont.mono fun τ hτ ↦ ht_half.trans hτ.1)
  have hS_nonneg : 0 ≤ S :=
    le_csSup_of_le hcomp.bddAbove ⟨t, ⟨ht_half_le, le_rfl⟩, rfl⟩ (hg_nonneg t ht)
  have hpart2 : (∫ τ in (t / 2)..t, Real.exp (-(lam / 2) * (t - τ)) * m τ) ≤ (2 / lamM) * S := by
    have h2 := integral_exp_decay_mul_le hlam_pos ht_half_le hS_nonneg hInt2 fun τ hτ ↦
      (min_le_right _ _).trans (le_csSup hcomp.bddAbove ⟨τ, hτ, rfl⟩)
    simp only [sub_self, mul_zero, Real.exp_zero, mul_one] at h2
    exact h2.trans (by rw [show 2 * S / lam = (2 / lam) * S by ring]; gcongr)
  have hcMax : 0 < cMax := hcMin.trans_le hcMinMax
  have hy0U_nn : 0 ≤ y0U := by dsimp only [y0U]; positivity
  have hnU_nn : 0 ≤ nU := by dsimp only [nU]; positivity
  have hy0_term := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith : -(lam / 2) * t ≤ -(lam / 4) * t)) hy0U_nn
  have hsum_int : nU * ∫ τ in (0 : ℝ)..t, Real.exp (-(lam / 2) * (t - τ)) * m τ ≤
      nU * ((2 * (cMax - cMin) / lamM) * Real.exp (-(lam / 4) * t) + (2 / lamM) * S) := by
    rw [(intervalIntegral.integral_add_adjacent_intervals hInt1 hInt2).symm]
    exact mul_le_mul_of_nonneg_left (add_le_add hpart1 hpart2) hnU_nn
  have hcoeff1 : y0U + nU * (2 * (cMax - cMin) / lamM) ≤
      y0U + 2 * nU * (cMax - cMin + 1) / lamM := by
    rw [show nU * (2 * (cMax - cMin) / lamM) = 2 * nU * (cMax - cMin) / lamM by ring]
    gcongr; linarith
  have hcoeff2 : nU * (2 / lamM) ≤ y0U + 2 * nU * (cMax - cMin + 1) / lamM :=
    (show nU * (2 / lamM) ≤ 2 * nU * (cMax - cMin + 1) / lamM by
      rw [show nU * (2 / lamM) = 2 * nU * 1 / lamM by ring]; gcongr; linarith).trans
      (le_add_of_nonneg_left hy0U_nn)
  have hy_bound : phaseLyapunov ν cBar (s t) (w t) ≤
      (y0U + 2 * nU * (cMax - cMin + 1) / lamM) * (Real.exp (-(lam / 4) * t) + S) :=
    ((hy_unif t ht).trans (add_le_add hy0_term hsum_int)).trans <| by
      rw [show y0U * Real.exp (-(lam / 4) * t) + nU * ((2 * (cMax - cMin) / lamM) *
          Real.exp (-(lam / 4) * t) + (2 / lamM) * S) = (y0U + nU * (2 * (cMax - cMin) / lamM)) *
          Real.exp (-(lam / 4) * t) + (nU * (2 / lamM)) * S by ring, mul_add]
      gcongr
  rw [phaseDecayConst0_def, phaseDecayRate0_def]
  exact ((sq_add_sq_le_phaseLyapunov hν.le hcMin hcBar_min (s t) (w t)).trans
    (mul_le_mul_of_nonneg_left hy_bound (by positivity))).trans_eq (by ring)

/-- Parameter-independence formulation of the first part of Lemma `lem:phase`: `C₀` depends only
on `(ν, B, cMin, cMax)` (independent of `cBar`, `g`, and the solution) and `r₀` depends only on
`(ν, cBar)`. -/
theorem phase_asymptotic_decay_param_indep :
    ∃ C₀ : ℝ → ℝ → ℝ → ℝ → ℝ, ∃ r₀ : ℝ → ℝ → ℝ,
      (∀ {ν B cMin cMax : ℝ}, 0 < ν → 0 < B → 0 < cMin → cMin ≤ cMax →
        0 < C₀ ν B cMin cMax) ∧
      (∀ {ν cBar : ℝ}, 0 < ν → 0 < cBar → 0 < r₀ ν cBar) ∧
      ∀ {ν B cMin cMax cBar : ℝ},
        0 < ν → 0 < B → 0 < cMin → cMin ≤ cMax → 0 < cBar →
        ∀ {g : ℝ → ℝ}, ContinuousOn g (Ici 0) → (∀ t ≥ 0, 0 ≤ g t) →
          Tendsto g atTop (𝓝 0) →
          ∀ (w s c : ℝ → ℝ),
            IsPhasePlaneSol ν w s c →
            (∀ t ≥ 0, |s t| ≤ B ∧ |w t| ≤ B) → (∀ t ≥ 0, cMin ≤ c t ∧ c t ≤ cMax) →
            (∀ t ≥ 0, |c t - cBar| ≤ g t) →
            (∀ t ≥ 0,
              (s t - 1 / cBar) ^ 2 + w t ^ 2 ≤
                C₀ ν B cMin cMax * (Real.exp (-r₀ ν cBar * t) + sSup (g '' Icc (t / 2) t))) ∧
            Tendsto
              (fun t ↦
                C₀ ν B cMin cMax * (Real.exp (-r₀ ν cBar * t) + sSup (g '' Icc (t / 2) t)))
              atTop (𝓝 0) :=
  ⟨phaseDecayConst0, phaseDecayRate0,
    fun hν hB hcMin hcMinMax ↦ phaseDecayConst0_pos hν hB hcMin hcMinMax,
    fun hν hcBar ↦ phaseDecayRate0_pos hν hcBar,
    fun {_ _ _ _ _} hν hB hcMin hcMinMax hcBar {_} hg_cont hg_nonneg hg_tendsto _ _ _ hsol hsw
        hc_bnd hc_g ↦
      phase_asymptotic_decay_explicit hν hB hcMin hcMinMax hcBar hg_cont hg_nonneg hg_tendsto
        hsol hsw hc_bnd hc_g⟩

/-- First part of Lemma `lem:phase`: asymptotic convergence to `(1 / cBar, 0)` when `|c - cBar| ≤ g`
with `g → 0`. -/
theorem phase_asymptotic_decay {ν B cMin cMax cBar : ℝ}
    (hν : 0 < ν) (hB : 0 < B) (hcMin : 0 < cMin) (hcMinMax : cMin ≤ cMax) (hcBar : 0 < cBar)
    {g : ℝ → ℝ} (hg_cont : ContinuousOn g (Ici 0)) (hg_nonneg : ∀ t ≥ 0, 0 ≤ g t)
    (hg_tendsto : Tendsto g atTop (𝓝 0)) :
    ∃ C₀ > 0, ∃ r₀ > 0,
      ∀ (w s c : ℝ → ℝ),
        IsPhasePlaneSol ν w s c →
        (∀ t ≥ 0, |s t| ≤ B ∧ |w t| ≤ B) → (∀ t ≥ 0, cMin ≤ c t ∧ c t ≤ cMax) →
        (∀ t ≥ 0, |c t - cBar| ≤ g t) →
        (∀ t ≥ 0,
          (s t - 1 / cBar) ^ 2 + w t ^ 2 ≤
            C₀ * (Real.exp (-r₀ * t) + sSup (g '' Icc (t / 2) t))) ∧
        Tendsto (fun t ↦ C₀ * (Real.exp (-r₀ * t) + sSup (g '' Icc (t / 2) t))) atTop (𝓝 0) := by
  obtain ⟨C₀, r₀, hC₀, hr₀, hmain⟩ := phase_asymptotic_decay_param_indep
  exact ⟨C₀ ν B cMin cMax, hC₀ hν hB hcMin hcMinMax, r₀ ν cBar, hr₀ hν hcBar,
    hmain hν hB hcMin hcMinMax hcBar hg_cont hg_nonneg hg_tendsto⟩

/-- Exponential decay rate `r₂(r₁, ν, cBar) = min (phaseLambda ν cBar / 4) r₁ / 2`. -/
def phaseDecayRate2 (r₁ ν cBar : ℝ) : ℝ := min (phaseLambda ν cBar / 4) r₁ / 2

theorem phaseDecayRate2_def (r₁ ν cBar : ℝ) :
    phaseDecayRate2 r₁ ν cBar = min (phaseLambda ν cBar / 4) r₁ / 2 := by
  unfold phaseDecayRate2; rfl

/-- Strict positivity of `phaseDecayRate2`. -/
theorem phaseDecayRate2_pos {r₁ ν cBar : ℝ} (hr₁ : 0 < r₁) (hν : 0 < ν) (hcBar : 0 < cBar) :
    0 < phaseDecayRate2 r₁ ν cBar := by
  rw [phaseDecayRate2_def]
  exact div_pos (lt_min (div_pos (phaseLambda_pos hν hcBar) (by norm_num)) hr₁) two_pos

/-- Uniform exponential decay constant `C₂(ν, C₁, B, cMin, cMax)` independent of `r₁` and `cBar`. -/
def phaseDecayConst2 (ν C₁ B cMin cMax : ℝ) : ℝ :=
  Real.sqrt (2 * (4 / min cMin 1) * (2 * ((cMax / 2) * (B + 1 / cMin) ^ 2 + (1 / 2) * B ^ 2) +
    4 * (B * (B + (Real.sqrt cMax / 2) * (B + 1 / cMin))) * max C₁ 0 / phaseLambda ν cMin))

theorem phaseDecayConst2_def (ν C₁ B cMin cMax : ℝ) :
    phaseDecayConst2 ν C₁ B cMin cMax = Real.sqrt (2 * (4 / min cMin 1) *
      (2 * ((cMax / 2) * (B + 1 / cMin) ^ 2 + (1 / 2) * B ^ 2) +
        4 * (B * (B + (Real.sqrt cMax / 2) * (B + 1 / cMin))) * max C₁ 0 /
          phaseLambda ν cMin)) := by
  unfold phaseDecayConst2; rfl

/-- Strict positivity of `phaseDecayConst2`. -/
theorem phaseDecayConst2_pos {ν C₁ B cMin cMax : ℝ} (hν : 0 < ν) (hB : 0 < B)
    (hcMin : 0 < cMin) (hcMinMax : cMin ≤ cMax) :
    0 < phaseDecayConst2 ν C₁ B cMin cMax := by
  rw [phaseDecayConst2_def, Real.sqrt_pos]
  have hm : 0 < min cMin 1 := lt_min hcMin one_pos
  have hlam : 0 < phaseLambda ν cMin := phaseLambda_pos hν hcMin
  have hcMax : 0 < cMax := hcMin.trans_le hcMinMax
  have hc1 : 0 ≤ max C₁ 0 := le_max_right _ _
  have h2 : 0 ≤ 4 * (B * (B + (Real.sqrt cMax / 2) * (B + 1 / cMin))) * max C₁ 0 /
      phaseLambda ν cMin := by positivity
  positivity

/-- Uniform explicit version of the second part of Lemma `lem:phase` using `phaseDecayConst2` and
`phaseDecayRate2`. -/
theorem phase_exponential_decay_uniform {ν C₁ r₁ B cMin cMax cBar : ℝ}
    (hν : 0 < ν) (hr₁ : 0 < r₁) (hB : 0 < B) (hcMin : 0 < cMin) (hcMinMax : cMin ≤ cMax)
    (hcBar : 0 < cBar) {w s c : ℝ → ℝ} (hsol : IsPhasePlaneSol ν w s c)
    (hsw : ∀ t ≥ 0, |s t| ≤ B ∧ |w t| ≤ B) (hc_bnd : ∀ t ≥ 0, cMin ≤ c t ∧ c t ≤ cMax)
    (hc_exp : ∀ t ≥ 0, |c t - cBar| ≤ C₁ * Real.exp (-r₁ * t)) :
    ∀ t ≥ 0,
      |s t - 1 / cBar| + |w t| ≤
        phaseDecayConst2 ν C₁ B cMin cMax * Real.exp (-phaseDecayRate2 r₁ ν cBar * t) := by
  have hC₁ : 0 ≤ C₁ := by
    have h0 := hc_exp 0 le_rfl
    simp only [mul_zero, Real.exp_zero, mul_one] at h0
    exact (abs_nonneg _).trans h0
  let m : ℝ → ℝ := fun τ ↦ C₁ * Real.exp (-r₁ * τ)
  have hm_cont : Continuous m :=
    continuous_const.mul (Real.continuous_exp.comp (continuous_const.mul continuous_id))
  have hm_nn : ∀ τ ≥ 0, 0 ≤ m τ := fun τ _ ↦ mul_nonneg hC₁ (Real.exp_pos _).le
  have hm_tendsto : Tendsto m atTop (𝓝 0) := by
    simpa [m] using tendsto_const_nhds.mul (tendsto_exp_neg_mul_zero hr₁)
  obtain ⟨hcBar_min, hcBar_max⟩ := cBar_mem_Icc_of_tendsto hc_bnd hc_exp hm_tendsto
  obtain ⟨hlamM_le, hy_unif⟩ := phaseLyapunov_le_gronwall_uniform hν hB hcMin hcBar hcBar_min
    hcBar_max hsol hsw hm_cont.continuousOn hm_nn hc_exp
    (fun t _ ↦ ⟨C₁, fun τ hτ ↦ by
      rw [abs_of_nonneg (hm_nn τ hτ.1.le)]
      exact mul_le_of_le_one_right hC₁ (Real.exp_le_one_iff.mpr (by nlinarith [hτ.1]))⟩)
  intro t ht
  set lam := phaseLambda ν cBar; set lamM := phaseLambda ν cMin; set α := min (lam / 4) r₁
  set y0U := 2 * ((cMax / 2) * (B + 1 / cMin) ^ 2 + (1 / 2) * B ^ 2)
  set nU := B * (B + (Real.sqrt cMax / 2) * (B + 1 / cMin))
  have hlam_pos : 0 < lam := phaseLambda_pos hν hcBar
  have hlamM_pos : 0 < lamM := phaseLambda_pos hν hcMin
  have hα_le_lam : α ≤ lam / 4 := min_le_left _ _
  have hcMax : 0 < cMax := hcMin.trans_le hcMinMax
  have hy0U_nn : 0 ≤ y0U := by dsimp only [y0U]; positivity
  have hnU_nn : 0 ≤ nU := by dsimp only [nU]; positivity
  have hInt : IntervalIntegrable (fun τ ↦ Real.exp (-(lam / 2) * (t - τ)) * m τ) volume 0 t :=
    ((Real.continuous_exp.comp (continuous_const.mul (continuous_const.sub continuous_id))).mul
      hm_cont).intervalIntegrable _ _
  have hint_ub : (∫ τ in (0 : ℝ)..t, Real.exp (-(lam / 2) * (t - τ)) * m τ) ≤
      (4 * max C₁ 0 / lamM) * Real.exp (-α * t) :=
    (integral_exp_decay_mul_exp_le hlam_pos ht hInt (fun _ _ ↦ le_rfl)).trans
      (by have : 0 ≤ max C₁ 0 := le_max_right _ _; gcongr)
  have h1 := mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (by nlinarith : -(lam / 2) * t ≤ -α * t)) hy0U_nn
  have h2 : nU * ∫ τ in (0 : ℝ)..t, Real.exp (-(lam / 2) * (t - τ)) * m τ ≤
      (4 * nU * max C₁ 0 / lamM) * Real.exp (-α * t) :=
    (mul_le_mul_of_nonneg_left hint_ub hnU_nn).trans_eq (by ring)
  have hy_ub : phaseLyapunov ν cBar (s t) (w t) ≤
      (y0U + 4 * nU * max C₁ 0 / lamM) * Real.exp (-α * t) :=
    ((hy_unif t ht).trans (add_le_add h1 h2)).trans_eq (by ring)
  set K := 2 * (4 / min cMin 1) * (y0U + 4 * nU * max C₁ 0 / lamM)
  have hm_pos : 0 < min cMin 1 := lt_min hcMin one_pos
  have hK_nonneg : 0 ≤ K := by dsimp only [K]; positivity
  have hsum_sq : (|s t - 1 / cBar| + |w t|) ^ 2 ≤ K * Real.exp (-α * t) := by
    have h2sq : (|s t - 1 / cBar| + |w t|) ^ 2 ≤ 2 * ((s t - 1 / cBar) ^ 2 + w t ^ 2) := by
      nlinarith [sq_nonneg (|s t - 1 / cBar| - |w t|), sq_abs (s t - 1 / cBar), sq_abs (w t)]
    calc (|s t - 1 / cBar| + |w t|) ^ 2 ≤ 2 * ((s t - 1 / cBar) ^ 2 + w t ^ 2) := h2sq
      _ ≤ 2 * ((4 / min cMin 1) * ((y0U + 4 * nU * max C₁ 0 / lamM) * Real.exp (-α * t))) := by
          gcongr; exact (sq_add_sq_le_phaseLyapunov hν.le hcMin hcBar_min (s t) (w t)).trans
            (by gcongr)
      _ = K * Real.exp (-α * t) := by ring
  have hsq_rhs : (Real.sqrt K * Real.exp (-(α / 2) * t)) ^ 2 = K * Real.exp (-α * t) := by
    rw [mul_pow, Real.sq_sqrt hK_nonneg, ← Real.exp_nat_mul]; congr 2; push_cast; ring
  rw [phaseDecayConst2_def, phaseDecayRate2_def]
  change |s t - 1 / cBar| + |w t| ≤ Real.sqrt K * Real.exp (-(α / 2) * t)
  exact le_of_sq_le_sq (by nlinarith [hsum_sq, hsq_rhs])
    (mul_nonneg (Real.sqrt_nonneg _) (Real.exp_pos _).le)

/-- Parameter-independence formulation of the second part of Lemma `lem:phase`: `C₂` depends only
on `(ν, C₁, B, cMin, cMax)` (independent of `r₁`, `cBar`, and the solution) and `r₂` depends only
on `(r₁, ν, cBar)`. -/
theorem phase_exponential_decay_param_indep :
    ∃ C₂ : ℝ → ℝ → ℝ → ℝ → ℝ → ℝ, ∃ r₂ : ℝ → ℝ → ℝ → ℝ,
      (∀ {ν C₁ B cMin cMax : ℝ}, 0 < ν → 0 < B → 0 < cMin → cMin ≤ cMax →
        0 < C₂ ν C₁ B cMin cMax) ∧
      (∀ {r₁ ν cBar : ℝ}, 0 < r₁ → 0 < ν → 0 < cBar → 0 < r₂ r₁ ν cBar) ∧
      ∀ {ν C₁ r₁ B cMin cMax cBar : ℝ},
        0 < ν → 0 < r₁ → 0 < B → 0 < cMin → cMin ≤ cMax → 0 < cBar →
        ∀ (w s c : ℝ → ℝ),
          IsPhasePlaneSol ν w s c →
          (∀ t ≥ 0, |s t| ≤ B ∧ |w t| ≤ B) → (∀ t ≥ 0, cMin ≤ c t ∧ c t ≤ cMax) →
          (∀ t ≥ 0, |c t - cBar| ≤ C₁ * Real.exp (-r₁ * t)) →
          ∀ t ≥ 0,
            |s t - 1 / cBar| + |w t| ≤ C₂ ν C₁ B cMin cMax * Real.exp (-r₂ r₁ ν cBar * t) :=
  ⟨phaseDecayConst2, phaseDecayRate2,
    fun hν hB hcMin hcMinMax ↦ phaseDecayConst2_pos hν hB hcMin hcMinMax,
    fun hr₁ hν hcBar ↦ phaseDecayRate2_pos hr₁ hν hcBar,
    fun hν hr₁ hB hcMin hcMinMax hcBar _ _ _ hsol hsw hc_bnd hc_exp ↦
      phase_exponential_decay_uniform hν hr₁ hB hcMin hcMinMax hcBar hsol hsw hc_bnd hc_exp⟩

/-- Second part of Lemma `lem:phase`: exponential convergence when `|c t - cBar| ≤ C₁ e^{-r₁ t}`. -/
theorem phase_exponential_decay {ν C₁ r₁ B cMin cMax cBar : ℝ}
    (hν : 0 < ν) (hr₁ : 0 < r₁) (hB : 0 < B) (hcMin : 0 < cMin) (hcMinMax : cMin ≤ cMax)
    (hcBar : 0 < cBar) :
    ∃ C₂ > 0, ∃ r₂ > 0,
      ∀ (w s c : ℝ → ℝ),
        IsPhasePlaneSol ν w s c →
        (∀ t ≥ 0, |s t| ≤ B ∧ |w t| ≤ B) → (∀ t ≥ 0, cMin ≤ c t ∧ c t ≤ cMax) →
        (∀ t ≥ 0, |c t - cBar| ≤ C₁ * Real.exp (-r₁ * t)) →
        ∀ t ≥ 0, |s t - 1 / cBar| + |w t| ≤ C₂ * Real.exp (-r₂ * t) := by
  obtain ⟨C₂, r₂, hC₂, hr₂, hmain⟩ := phase_exponential_decay_param_indep
  exact ⟨C₂ ν C₁ B cMin cMax, hC₂ hν hB hcMin hcMinMax, r₂ r₁ ν cBar, hr₂ hr₁ hν hcBar,
    hmain hν hr₁ hB hcMin hcMinMax hcBar⟩

/-! ### 7. Active non-vacuity witnesses -/

private lemma witness_base_bounds :
    ContinuousOn (fun t : ℝ ↦ -Real.exp (-t)) (Ici 0) ∧
      ContinuousOn (fun t : ℝ ↦ 1 + Real.exp (-t)) (Ici 0) ∧
      (∀ t : ℝ, HasDerivAt (fun τ ↦ -Real.exp (-τ)) (Real.exp (-t)) t ∧
        HasDerivAt (fun τ ↦ 1 + Real.exp (-τ)) (-Real.exp (-t)) t) ∧
      (∀ t ≥ 0, |1 + Real.exp (-t)| ≤ 2 ∧ |-Real.exp (-t)| ≤ 2) ∧
      ContinuousOn (fun t : ℝ ↦ Real.exp (-t)) (Ici 0) ∧
      (∀ t ≥ 0, 0 ≤ Real.exp (-t)) ∧ Tendsto (fun t : ℝ ↦ Real.exp (-t)) atTop (𝓝 0) := by
  refine ⟨(Real.continuous_exp.comp continuous_neg).neg.continuousOn,
    continuousOn_const.add (Real.continuous_exp.comp continuous_neg).continuousOn,
    fun t ↦ ⟨by simpa using ((hasDerivAt_id t).neg.exp).fun_neg,
      by simpa using (hasDerivAt_const t (1 : ℝ)).fun_add ((hasDerivAt_id t).neg.exp)⟩,
    fun t ht ↦ ?_, (Real.continuous_exp.comp continuous_neg).continuousOn,
    fun t _ ↦ (Real.exp_pos _).le, (tendsto_exp_neg_mul_zero one_pos).congr (fun t ↦ by simp)⟩
  have hexp_pos : 0 < Real.exp (-t) := Real.exp_pos (-t)
  have hexp_le : Real.exp (-t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  rw [abs_of_pos (by linarith : 0 < 1 + Real.exp (-t)), abs_neg, abs_of_pos hexp_pos]
  exact ⟨by linarith, by linarith⟩

/-- Exact phase-plane solution witness with constant background `c ≡ 1`, `ν = 2`,
`s t = 1 + exp (-t)`, `w t = -exp (-t)`, satisfying all hypotheses of both decay theorems. -/
theorem phasePlane_const_witness :
    let ν : ℝ := 2; let w : ℝ → ℝ := fun t ↦ -Real.exp (-t)
    let s : ℝ → ℝ := fun t ↦ 1 + Real.exp (-t); let c : ℝ → ℝ := fun _ ↦ 1
    let g : ℝ → ℝ := fun t ↦ Real.exp (-t)
    IsPhasePlaneSol ν w s c ∧ (∀ t ≥ 0, |s t| ≤ 2 ∧ |w t| ≤ 2) ∧
      (∀ t ≥ 0, (1 : ℝ) ≤ c t ∧ c t ≤ 1) ∧ ContinuousOn g (Ici 0) ∧ (∀ t ≥ 0, 0 ≤ g t) ∧
      Tendsto g atTop (𝓝 0) ∧ (∀ t ≥ 0, |c t - 1| ≤ g t) ∧
      (∀ t ≥ 0, |c t - 1| ≤ 1 * Real.exp (-1 * t)) := by
  dsimp only; obtain ⟨hwc, hsc, hd, hsw, hgc, hgnn, hgt⟩ := witness_base_bounds
  rw [isPhasePlaneSol_iff]
  refine ⟨⟨hwc, hsc, fun t _ ↦ ⟨?_, (hd t).2⟩⟩, hsw, fun _ _ ↦ ⟨le_rfl, le_rfl⟩, hgc, hgnn, hgt,
    fun t _ ↦ ?_, fun t _ ↦ ?_⟩
  · convert (hd t).1 using 1; ring
  · simp [(Real.exp_pos _).le]
  · simp [(Real.exp_pos _).le]

/-- Exact phase-plane solution witness with strictly time-varying background
`c t = (1 + 2 exp (-t)) / (1 + exp (-t))`, `ν = 3`, `s t = 1 + exp (-t)`, `w t = -exp (-t)`,
satisfying all hypotheses of both decay theorems with `cMin = 1`, `cMax = 2`, `cBar = 1`, `B = 2`.
-/
theorem phasePlane_nonconst_witness :
    let ν : ℝ := 3; let w : ℝ → ℝ := fun t ↦ -Real.exp (-t)
    let s : ℝ → ℝ := fun t ↦ 1 + Real.exp (-t)
    let c : ℝ → ℝ := fun t ↦ (1 + 2 * Real.exp (-t)) / (1 + Real.exp (-t))
    let g : ℝ → ℝ := fun t ↦ Real.exp (-t)
    IsPhasePlaneSol ν w s c ∧ ContinuousOn c (Ioi 0) ∧
      (∀ t ≥ 0, |s t| ≤ 2 ∧ |w t| ≤ 2) ∧ (∀ t ≥ 0, (1 : ℝ) ≤ c t ∧ c t ≤ 2) ∧
      ContinuousOn g (Ici 0) ∧ (∀ t ≥ 0, 0 ≤ g t) ∧ Tendsto g atTop (𝓝 0) ∧
      (∀ t ≥ 0, |c t - 1| ≤ g t) ∧ (∀ t ≥ 0, |c t - 1| ≤ 1 * Real.exp (-1 * t)) := by
  dsimp only; obtain ⟨hwc, hsc, hd, hsw, hgc, hgnn, hgt⟩ := witness_base_bounds
  have hden_pos : ∀ t : ℝ, 0 < 1 + Real.exp (-t) := fun t ↦ by positivity
  have hc_cont : ContinuousOn (fun t : ℝ ↦ (1 + 2 * Real.exp (-t)) / (1 + Real.exp (-t)))
      (Ioi 0) := ((continuousOn_const.add (continuousOn_const.mul
    (Real.continuous_exp.comp continuous_neg).continuousOn)).div
    (continuousOn_const.add (Real.continuous_exp.comp continuous_neg).continuousOn))
    fun t _ ↦ (hden_pos t).ne'
  have hc_sub : ∀ t : ℝ,
      |(1 + 2 * Real.exp (-t)) / (1 + Real.exp (-t)) - 1| ≤ Real.exp (-t) := fun t ↦ by
    have hpos := hden_pos t
    rw [show (1 + 2 * Real.exp (-t)) / (1 + Real.exp (-t)) - 1 =
        Real.exp (-t) / (1 + Real.exp (-t)) by field_simp [hpos.ne']; ring,
      abs_of_nonneg (div_nonneg (Real.exp_pos _).le hpos.le)]
    exact div_le_self (Real.exp_pos _).le (by linarith [Real.exp_pos (-t)])
  rw [isPhasePlaneSol_iff]
  refine ⟨⟨hwc, hsc, fun t _ ↦ ⟨?_, (hd t).2⟩⟩, hc_cont, hsw, fun t _ ↦ ?_, hgc, hgnn, hgt,
    fun t _ ↦ hc_sub t, fun t _ ↦ by simpa using hc_sub t⟩
  · convert (hd t).1 using 1; have hd0 : 1 + Real.exp (-t) ≠ 0 := (hden_pos t).ne'
    field_simp [hd0]; ring
  · have hpos := hden_pos t; have hexp := (Real.exp_pos (-t)).le
    exact ⟨(le_div_iff₀ hpos).mpr (by linarith), (div_le_iff₀ hpos).mpr (by linarith)⟩

/-- End-to-end decay conclusion verified on the non-constant phase-plane witness. -/
theorem phasePlane_nonconst_witness_decay :
    let w : ℝ → ℝ := fun t ↦ -Real.exp (-t); let s : ℝ → ℝ := fun t ↦ 1 + Real.exp (-t)
    let g : ℝ → ℝ := fun t ↦ Real.exp (-t)
    (∀ t ≥ 0, (s t - 1 / 1) ^ 2 + w t ^ 2 ≤ phaseDecayConst0 3 2 1 2 *
      (Real.exp (-phaseDecayRate0 3 1 * t) + sSup (g '' Icc (t / 2) t))) ∧
    (∀ t ≥ 0, |s t - 1 / 1| + |w t| ≤
      phaseDecayConst2 3 1 2 1 2 * Real.exp (-phaseDecayRate2 1 3 1 * t)) := by
  obtain ⟨hsol, _, hsw, hcb, hgc, hgnn, hgt, hcg, hce⟩ := phasePlane_nonconst_witness
  exact ⟨(phase_asymptotic_decay_explicit (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hgc hgnn hgt hsol hsw hcb hcg).1,
    phase_exponential_decay_uniform (by norm_num) (by norm_num) (by norm_num) (by norm_num)
      (by norm_num) (by norm_num) hsol hsw hcb hce⟩

end Papers.arxiv_2506_07812
