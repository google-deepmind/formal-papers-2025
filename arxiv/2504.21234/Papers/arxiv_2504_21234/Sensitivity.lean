module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Mingyao Cui, Qunsong Zeng, Zhanwei Wang,
   Kaibin Huang, "Realizing Quantum Wireless Sensing Without Extra Reference Sources:
   Architecture, Algorithm, and Sensitivity Maximization", arXiv:2504.21234 (v2),
   https://arxiv.org/abs/2504.21234. Public domain dedication under CC0 1.0
   (https://creativecommons.org/publicdomain/zero/1.0/), provided without warranties (see
   https://creativecommons.org/publicdomain/zero/1.0/legalcode). Modifications: formalized in
   Lean 4; no endorsement by the original authors is implied. See
   README.md.
-/

public import Papers.arxiv_2504_21234.Defs
public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.Convex.Basic
public import Mathlib.Topology.Order.Basic
public import Mathlib.Topology.UniformSpace.UniformConvergence
public import Mathlib.Topology.Algebra.Module.ContinuousLinearMap.PiProd

import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Topology.Compactness.Compact
import Mathlib.Topology.Order.Compact

/-!
# Self-Heterodyne Quantum Wireless Sensing: Sensitivity Maximization

Formalizes Section V and Appendices B, C, and D of Cui, Zeng, Wang, and Huang
(`arXiv:2504.21234v2`), under standard Lean axioms: `kappaSensitivity`, `kappaSensitivity_eq`
(`eq:appendix1`), surrogate kernels `xiKernel` and `zetaKernel` with derivatives (`(1760)`) and
strict unimodality (`xOptOffResonant`, `xOptResonant`), Theorems 1 and 2 (`theorem1`, `theorem2`),
ITN-limited trajectory `itnOptPower` (`eq:heuristic`), `practicalPowerFeasible`, existence of a
maximizer for `avgSquaredGain` (`eq:apc`), and PDS augmented Lagrangian updates `pdsUpdateStep`
(`(1815)–(1852)`).
-/

public section

namespace Papers.arxiv_2504_21234

open Real Filter Topology Set

/-! ### Section V-B & Appendices B, C: Sensitivity $\kappa(\Omega, \Delta)$ and Surrogates -/

/-- Sensitivity objective $\kappa(\Omega, \Delta) = |\Upsilon(\Omega, \Delta)\Omega| /
\sqrt{\Pi(\Omega, \Delta)}$ from Section V-B. -/
noncomputable def kappaSensitivity (r : RydbergReceiver) (Ω Δ : ℝ) : ℝ :=
  |upsilonGain r Ω Δ * Ω| / Real.sqrt (piReadout r Ω Δ)

theorem kappaSensitivity_def (r : RydbergReceiver) (Ω Δ : ℝ) :
    kappaSensitivity r Ω Δ = |upsilonGain r Ω Δ * Ω| / Real.sqrt (piReadout r Ω Δ) := by
  rfl

theorem kappaSensitivity_nonneg (r : RydbergReceiver) (Ω Δ : ℝ) :
    0 ≤ kappaSensitivity r Ω Δ := by rw [kappaSensitivity_def]; positivity

/-- Connection between `itnSNR` (`eq:SNR_int`) and `kappaSensitivity^2` from eq. `(1385)`. -/
theorem itnSNR_eq_const_mul_kappaSensitivity_sq (r : RydbergReceiver) (s : LfmLink)
    (Ptx h Δr : ℝ) (hP : 0 ≤ Ptx) (hv : 0 < r.vIn) (hhb : r.hbar ≠ 0)
    (hq : r.chargeQ ≠ 0) (hR : r.loadImpedance ≠ 0) (hZ : 0 ≤ s.vacuumImpedance)
    (hGt : 0 ≤ s.txGainTarget) (hGr : 0 < s.txGainRef) (hh : refChannelFading s ≠ 0) :
    itnSNR r s Ptx h (refRabiFreq r s Ptx) Δr =
      (s.txGainTarget * h ^ 2 * s.durationT /
        (r.chargeQ * r.loadImpedance * s.txGainRef * refChannelFading s ^ 2)) *
        kappaSensitivity r (refRabiFreq r s Ptx) Δr ^ 2 := by
  have hpi : 0 < piReadout r (refRabiFreq r s Ptx) Δr := piReadout_pos r hv _ Δr
  have hEs : sensingFieldAmp s Ptx h ^ 2 =
      2 * s.vacuumImpedance * Ptx * s.txGainTarget * h ^ 2 := by
    rw [sensingFieldAmp_def, Real.sq_sqrt (by positivity)]
  have hOm : refRabiFreq r s Ptx ^ 2 = (r.mu34 / r.hbar) ^ 2 *
      (2 * s.vacuumImpedance * Ptx * s.txGainRef * refChannelFading s ^ 2) := by
    simp only [refRabiFreq_def, refFieldAmp_def, mul_pow]; rw [Real.sq_sqrt (by positivity)]
  have hkap : kappaSensitivity r (refRabiFreq r s Ptx) Δr ^ 2 =
      upsilonGain r (refRabiFreq r s Ptx) Δr ^ 2 * refRabiFreq r s Ptx ^ 2 /
        piReadout r (refRabiFreq r s Ptx) Δr := by
    rw [kappaSensitivity_def, div_pow, sq_abs, Real.sq_sqrt hpi.le, mul_pow]
  rw [itnSNR_def, itnSpectralDensity_def, hEs, hkap, hOm]
  field_simp [hq, hR, hGr.ne', hh, hpi.ne', hhb]

/-- Exact closed form for $\kappa(\Omega, \Delta)$ matching eq. `(eq:appendix1)`. -/
theorem kappaSensitivity_eq (r : RydbergReceiver) (Ω Δ : ℝ)
    (hc0 : 0 ≤ r.constC0) (hb1 : 0 ≤ coeffB1 r.atomic) :
    kappaSensitivity r Ω Δ =
      2 * Real.sqrt r.vIn * r.constC0 * coeffB1 r.atomic *
        (Ω ^ 4 * (coeffC2 r.atomic * Ω ^ 2 + 2 * coeffC3 r.atomic * Δ ^ 2) /
          (coeffC1 r.atomic * Ω ^ 4 + coeffC2 r.atomic * Ω ^ 2 +
            coeffC3 r.atomic * Δ ^ 2) ^ 2 *
          Real.exp (-((1 / 2 : ℝ) * r.constC0 * coeffB1 r.atomic * Ω ^ 4) /
            (coeffC1 r.atomic * Ω ^ 4 + coeffC2 r.atomic * Ω ^ 2 +
              coeffC3 r.atomic * Δ ^ 2))) := by
  let D := coeffC1 r.atomic * Ω ^ 4 + coeffC2 r.atomic * Ω ^ 2 + coeffC3 r.atomic * Δ ^ 2
  have hC2 : 0 ≤ coeffC2 r.atomic := by rw [coeffC2_def]; positivity
  have hC3 : 0 ≤ coeffC3 r.atomic := by rw [coeffC3_def]; positivity
  by_cases hv0 : r.vIn ≤ 0
  · have hpi0 : Real.sqrt (piReadout r Ω Δ) = 0 := by
      rw [piReadout_def]
      exact Real.sqrt_eq_zero_of_nonpos (mul_nonpos_of_nonpos_of_nonneg hv0 (Real.exp_nonneg _))
    rw [kappaSensitivity_def, hpi0, div_zero, Real.sqrt_eq_zero_of_nonpos hv0]; ring
  have hv : 0 < r.vIn := lt_of_not_ge hv0
  have hnn : 0 ≤ 2 * r.vIn * coeffB1 r.atomic * r.constC0 * Real.exp (-readoutExponent r Ω Δ) *
      (Ω ^ 4 * (coeffC2 r.atomic * Ω ^ 2 + 2 * coeffC3 r.atomic * Δ ^ 2)) / D ^ 2 := by
    have : 0 ≤ coeffC2 r.atomic * Ω ^ 2 + 2 * coeffC3 r.atomic * Δ ^ 2 := by positivity
    positivity
  have habs : |upsilonGain r Ω Δ * Ω| = 2 * r.vIn * coeffB1 r.atomic * r.constC0 *
      Real.exp (-readoutExponent r Ω Δ) *
        (Ω ^ 4 * (coeffC2 r.atomic * Ω ^ 2 + 2 * coeffC3 r.atomic * Δ ^ 2)) / D ^ 2 := by
    rw [show upsilonGain r Ω Δ * Ω = -(2 * r.vIn * coeffB1 r.atomic * r.constC0 *
        Real.exp (-readoutExponent r Ω Δ) *
        (Ω ^ 4 * (coeffC2 r.atomic * Ω ^ 2 + 2 * coeffC3 r.atomic * Δ ^ 2)) / D ^ 2) by
      rw [upsilonGain_def]; dsimp [D]; ring, abs_neg, abs_of_nonneg hnn]
  have hsqpi : Real.sqrt (piReadout r Ω Δ) =
      Real.sqrt r.vIn * Real.exp (-readoutExponent r Ω Δ / 2) := by
    rw [piReadout_def, Real.sqrt_mul hv.le]; congr 1
    rw [show Real.exp (-readoutExponent r Ω Δ) = (Real.exp (-readoutExponent r Ω Δ / 2)) ^ 2 by
      rw [sq, ← Real.exp_add]; congr 1; ring, Real.sqrt_sq (Real.exp_nonneg _)]
  have hexp : Real.exp (-readoutExponent r Ω Δ) / Real.exp (-readoutExponent r Ω Δ / 2) =
      Real.exp (-((1 / 2 : ℝ) * r.constC0 * coeffB1 r.atomic * Ω ^ 4) / D) := by
    rw [← Real.exp_sub]; congr 1; rw [readoutExponent_def]; dsimp [D]; ring
  rw [kappaSensitivity_def, habs, hsqpi, show 2 * r.vIn * coeffB1 r.atomic * r.constC0 *
      Real.exp (-readoutExponent r Ω Δ) *
      (Ω ^ 4 * (coeffC2 r.atomic * Ω ^ 2 + 2 * coeffC3 r.atomic * Δ ^ 2)) / D ^ 2 /
      (Real.sqrt r.vIn * Real.exp (-readoutExponent r Ω Δ / 2)) =
    2 * (r.vIn / Real.sqrt r.vIn) * r.constC0 * coeffB1 r.atomic *
      (Ω ^ 4 * (coeffC2 r.atomic * Ω ^ 2 + 2 * coeffC3 r.atomic * Δ ^ 2) / D ^ 2 *
        (Real.exp (-readoutExponent r Ω Δ) / Real.exp (-readoutExponent r Ω Δ / 2))) by ring,
    Real.div_sqrt, hexp]

/-- Off-resonant surrogate kernel $\xi(x)$ from eq. `(eq:xi)`. -/
noncomputable def xiKernel (C0 B1 C1 C3 x : ℝ) : ℝ :=
  Real.exp (-((1 / 2 : ℝ) * C0 * B1 * x) / (C1 * x + C3)) * (2 * C3 * x) / (C1 * x + C3) ^ 2

theorem xiKernel_def (C0 B1 C1 C3 x : ℝ) : xiKernel C0 B1 C1 C3 x =
    Real.exp (-((1 / 2 : ℝ) * C0 * B1 * x) / (C1 * x + C3)) * (2 * C3 * x) /
      (C1 * x + C3) ^ 2 := by rfl

/-- Resonant surrogate kernel $\zeta(x)$ from eq. `(eq:zeta)`. -/
noncomputable def zetaKernel (C0 B1 C1 C2 x : ℝ) : ℝ :=
  Real.exp (-((1 / 2 : ℝ) * C0 * B1 * x) / (C1 * x + C2)) * (C2 * x) / (C1 * x + C2) ^ 2

theorem zetaKernel_def (C0 B1 C1 C2 x : ℝ) : zetaKernel C0 B1 C1 C2 x =
    Real.exp (-((1 / 2 : ℝ) * C0 * B1 * x) / (C1 * x + C2)) * (C2 * x) /
      (C1 * x + C2) ^ 2 := by rfl

theorem zetaKernel_eq_half_xiKernel (C0 B1 C1 C2 x : ℝ) :
    zetaKernel C0 B1 C1 C2 x = (1 / 2 : ℝ) * xiKernel C0 B1 C1 C2 x := by
  rw [zetaKernel_def, xiKernel_def]; ring

theorem xiKernel_nonneg (C0 B1 C1 C3 x : ℝ) (hC3 : 0 ≤ C3) (hx : 0 ≤ x) :
    0 ≤ xiKernel C0 B1 C1 C3 x := by rw [xiKernel_def]; positivity

theorem zetaKernel_nonneg (C0 B1 C1 C2 x : ℝ) (hC2 : 0 ≤ C2) (hx : 0 ≤ x) :
    0 ≤ zetaKernel C0 B1 C1 C2 x := by
  rw [zetaKernel_eq_half_xiKernel]
  exact mul_nonneg (by positivity) (xiKernel_nonneg _ _ _ _ _ hC2 hx)

/-- Off-resonant surrogate maximizer $x_1^\star$ from Appendix B. -/
noncomputable def xOptOffResonant (C0 B1 C1 C3 : ℝ) : ℝ :=
  C3 / (4 * C1 ^ 2) * (Real.sqrt (C0 ^ 2 * B1 ^ 2 + 16 * C1 ^ 2) - C0 * B1)

theorem xOptOffResonant_def (C0 B1 C1 C3 : ℝ) : xOptOffResonant C0 B1 C1 C3 =
    C3 / (4 * C1 ^ 2) * (Real.sqrt (C0 ^ 2 * B1 ^ 2 + 16 * C1 ^ 2) - C0 * B1) := by rfl

/-- Constant $k_1$ from Theorem 1 (`theorem1`). -/
noncomputable def k1Param (r : RydbergReceiver) : ℝ :=
  Real.sqrt (xOptOffResonant r.constC0 (coeffB1 r.atomic) (coeffC1 r.atomic) (coeffC3 r.atomic))

theorem k1Param_def (r : RydbergReceiver) : k1Param r = Real.sqrt
    (xOptOffResonant r.constC0 (coeffB1 r.atomic) (coeffC1 r.atomic) (coeffC3 r.atomic)) := by rfl

/-- Resonant surrogate maximizer $x_2^\star$ from Appendix C. -/
noncomputable def xOptResonant (C0 B1 C1 C2 : ℝ) : ℝ :=
  C2 / (4 * C1 ^ 2) * (Real.sqrt (C0 ^ 2 * B1 ^ 2 + 16 * C1 ^ 2) - C0 * B1)

theorem xOptResonant_def (C0 B1 C1 C2 : ℝ) : xOptResonant C0 B1 C1 C2 =
    C2 / (4 * C1 ^ 2) * (Real.sqrt (C0 ^ 2 * B1 ^ 2 + 16 * C1 ^ 2) - C0 * B1) := by rfl

/-- Constant $k_2$ from Theorem 2 (`theorem2`). -/
noncomputable def k2Param (r : RydbergReceiver) : ℝ :=
  Real.sqrt (xOptResonant r.constC0 (coeffB1 r.atomic) (coeffC1 r.atomic) (coeffC2 r.atomic))

theorem k2Param_def (r : RydbergReceiver) : k2Param r = Real.sqrt
    (xOptResonant r.constC0 (coeffB1 r.atomic) (coeffC1 r.atomic) (coeffC2 r.atomic)) := by rfl

theorem xOptOffResonant_pos {C0 B1 C1 C3 : ℝ} (hC1 : C1 ≠ 0) (hC3 : 0 < C3) :
    0 < xOptOffResonant C0 B1 C1 C3 := by
  rw [xOptOffResonant_def]
  have hsq : (C0 * B1) ^ 2 < C0 ^ 2 * B1 ^ 2 + 16 * C1 ^ 2 := by
    have : 0 < 16 * C1 ^ 2 := by positivity
    linarith [show (C0 * B1) ^ 2 = C0 ^ 2 * B1 ^ 2 by ring]
  have := sub_pos.mpr (Real.lt_sqrt_of_sq_lt hsq); positivity

theorem xOptResonant_pos {C0 B1 C1 C2 : ℝ} (hC1 : C1 ≠ 0) (hC2 : 0 < C2) :
    0 < xOptResonant C0 B1 C1 C2 := xOptOffResonant_pos hC1 hC2

theorem k1Param_nonneg (r : RydbergReceiver) : 0 ≤ k1Param r := Real.sqrt_nonneg _
theorem k2Param_nonneg (r : RydbergReceiver) : 0 ≤ k2Param r := Real.sqrt_nonneg _

theorem k1Param_pos (r : RydbergReceiver)
    (hC1 : coeffC1 r.atomic ≠ 0) (hC3 : 0 < coeffC3 r.atomic) : 0 < k1Param r :=
  Real.sqrt_pos.mpr (xOptOffResonant_pos hC1 hC3)

theorem k2Param_pos (r : RydbergReceiver)
    (hC1 : coeffC1 r.atomic ≠ 0) (hC2 : 0 < coeffC2 r.atomic) : 0 < k2Param r :=
  Real.sqrt_pos.mpr (xOptResonant_pos hC1 hC2)

theorem k1Param_sq (r : RydbergReceiver)
    (hC1 : coeffC1 r.atomic ≠ 0) (hC3 : 0 < coeffC3 r.atomic) : k1Param r ^ 2 =
    xOptOffResonant r.constC0 (coeffB1 r.atomic) (coeffC1 r.atomic) (coeffC3 r.atomic) :=
  Real.sq_sqrt (xOptOffResonant_pos hC1 hC3).le

theorem k2Param_sq (r : RydbergReceiver)
    (hC1 : coeffC1 r.atomic ≠ 0) (hC2 : 0 < coeffC2 r.atomic) : k2Param r ^ 2 =
    xOptResonant r.constC0 (coeffB1 r.atomic) (coeffC1 r.atomic) (coeffC2 r.atomic) :=
  Real.sq_sqrt (xOptResonant_pos hC1 hC2).le

/-- Exact derivative of $\xi(x)$ matching eq. `(1760)` in Appendix B. -/
theorem hasDerivAt_xiKernel (C0 B1 C1 C3 x : ℝ) (hden : C1 * x + C3 ≠ 0) :
    HasDerivAt (xiKernel C0 B1 C1 C3)
      (2 * C3 * Real.exp (-((1 / 2 : ℝ) * C0 * B1 * x) / (C1 * x + C3)) *
        (C3 ^ 2 - (1 / 2 : ℝ) * C0 * C3 * B1 * x - C1 ^ 2 * x ^ 2) /
        (C1 * x + C3) ^ 4) x := by
  let D : ℝ → ℝ := fun y ↦ C1 * y + C3
  have hD : HasDerivAt D C1 x := by
    simpa [D] using ((hasDerivAt_id x).const_mul C1).add_const C3
  have hnum : HasDerivAt (fun y ↦ -((1 / 2 : ℝ) * C0 * B1 * y)) (-((1 / 2 : ℝ) * C0 * B1)) x := by
    have h1 := (hasDerivAt_id x).const_mul (-((1 / 2 : ℝ) * C0 * B1))
    rw [mul_one] at h1
    exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun y ↦ by dsimp; ring)
  have hdiv := (((hnum.div hD hden).exp).mul
      (by simpa using (hasDerivAt_id x).const_mul (2 * C3))).div
      (hD.pow 2) (pow_ne_zero 2 hden)
  rw [show xiKernel C0 B1 C1 C3 = fun y ↦ Real.exp (-((1 / 2 : ℝ) * C0 * B1 * y) / D y) *
      (2 * C3 * y) / (D y) ^ 2 by ext y; rw [xiKernel_def]]
  convert hdiv using 1
  simp only [Pi.div_apply, Pi.mul_apply, Pi.pow_apply, Nat.cast_ofNat, Nat.reduceSub, pow_one]
  have hDx : D x ≠ 0 := hden
  change 2 * C3 * Real.exp (-((1 / 2 : ℝ) * C0 * B1 * x) / D x) *
      (C3 ^ 2 - (1 / 2 : ℝ) * C0 * C3 * B1 * x - C1 ^ 2 * x ^ 2) / (D x) ^ 4 = _
  field_simp [hDx]; dsimp [D]; ring

/-- Exact derivative of $\zeta(x)$ matching Appendix C. -/
theorem hasDerivAt_zetaKernel (C0 B1 C1 C2 x : ℝ) (hden : C1 * x + C2 ≠ 0) :
    HasDerivAt (zetaKernel C0 B1 C1 C2)
      (C2 * Real.exp (-((1 / 2 : ℝ) * C0 * B1 * x) / (C1 * x + C2)) *
        (C2 ^ 2 - (1 / 2 : ℝ) * C0 * C2 * B1 * x - C1 ^ 2 * x ^ 2) /
        (C1 * x + C2) ^ 4) x := by
  rw [show zetaKernel C0 B1 C1 C2 = fun y ↦ (1 / 2 : ℝ) * xiKernel C0 B1 C1 C2 y by
    ext y; exact zetaKernel_eq_half_xiKernel C0 B1 C1 C2 y]
  convert (hasDerivAt_xiKernel C0 B1 C1 C2 x hden).const_mul (1 / 2 : ℝ) using 1; ring

private lemma xiKernel_quad_factor (C0 B1 C1 C3 x : ℝ) (hC1 : C1 ≠ 0) :
    C3 ^ 2 - (1 / 2 : ℝ) * C0 * C3 * B1 * x - C1 ^ 2 * x ^ 2 =
      C1 ^ 2 * (xOptOffResonant C0 B1 C1 C3 - x) *
        (x + C3 / (4 * C1 ^ 2) * (Real.sqrt (C0 ^ 2 * B1 ^ 2 + 16 * C1 ^ 2) + C0 * B1)) := by
  let r := Real.sqrt (C0 ^ 2 * B1 ^ 2 + 16 * C1 ^ 2)
  have hr2 : r ^ 2 = C0 ^ 2 * B1 ^ 2 + 16 * C1 ^ 2 := Real.sq_sqrt (by positivity)
  rw [xOptOffResonant_def]
  change C3 ^ 2 - (1 / 2 : ℝ) * C0 * C3 * B1 * x - C1 ^ 2 * x ^ 2 =
    C1 ^ 2 * (C3 / (4 * C1 ^ 2) * (r - C0 * B1) - x) * (x + C3 / (4 * C1 ^ 2) * (r + C0 * B1))
  field_simp [hC1]; linear_combination -2 * C3 ^ 2 * hr2

private lemma xiKernel_quad_pos_factor {C0 B1 C1 C3 x : ℝ} (hC1 : 0 < C1) (hC3 : 0 < C3)
    (hx : 0 ≤ x) :
    0 < x + C3 / (4 * C1 ^ 2) * (Real.sqrt (C0 ^ 2 * B1 ^ 2 + 16 * C1 ^ 2) + C0 * B1) := by
  have hsq : (-C0 * B1) ^ 2 < C0 ^ 2 * B1 ^ 2 + 16 * C1 ^ 2 := by
    have : 0 < 16 * C1 ^ 2 := by positivity
    linarith [show (-C0 * B1) ^ 2 = C0 ^ 2 * B1 ^ 2 by ring]
  have hpos : 0 < Real.sqrt (C0 ^ 2 * B1 ^ 2 + 16 * C1 ^ 2) + C0 * B1 := by
    linarith [Real.lt_sqrt_of_sq_lt hsq]
  positivity

/-- $\xi$ is strictly increasing on $[0, x_1^\star]$. -/
theorem xiKernel_strictMonoOn (C0 B1 : ℝ) {C1 C3 : ℝ} (hC1 : 0 < C1) (hC3 : 0 < C3) :
    StrictMonoOn (xiKernel C0 B1 C1 C3) (Icc 0 (xOptOffResonant C0 B1 C1 C3)) :=
  strictMonoOn_of_hasDerivWithinAt_pos (convex_Icc _ _)
    (fun x hx ↦ (hasDerivAt_xiKernel C0 B1 C1 C3 x
      (by linarith [mul_nonneg hC1.le hx.1])).continuousAt.continuousWithinAt)
    (fun x hx ↦ by rw [interior_Icc] at hx; exact (hasDerivAt_xiKernel C0 B1 C1 C3 x
      (by linarith [mul_nonneg hC1.le hx.1.le])).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [interior_Icc] at hx
      have hden : 0 < C1 * x + C3 := by linarith [mul_nonneg hC1.le hx.1.le]
      have hq : 0 < C3 ^ 2 - (1 / 2 : ℝ) * C0 * C3 * B1 * x - C1 ^ 2 * x ^ 2 := by
        rw [xiKernel_quad_factor C0 B1 C1 C3 x hC1.ne']
        have h1 : 0 < xOptOffResonant C0 B1 C1 C3 - x := sub_pos.mpr hx.2
        have h2 := xiKernel_quad_pos_factor (C0 := C0) (B1 := B1) hC1 hC3 hx.1.le
        positivity
      positivity)

/-- $\xi$ is strictly decreasing on $[x_1^\star, \infty)$. -/
theorem xiKernel_strictAntiOn (C0 B1 : ℝ) {C1 C3 : ℝ} (hC1 : 0 < C1) (hC3 : 0 < C3) :
    StrictAntiOn (xiKernel C0 B1 C1 C3) (Ici (xOptOffResonant C0 B1 C1 C3)) := by
  have hxopt := xOptOffResonant_pos (C0 := C0) (B1 := B1) hC1.ne' hC3
  refine strictAntiOn_of_hasDerivWithinAt_neg (convex_Ici _)
    (fun x hx ↦ (hasDerivAt_xiKernel C0 B1 C1 C3 x
      (by linarith [mul_nonneg hC1.le (hxopt.le.trans hx)])).continuousAt.continuousWithinAt)
    (fun x hx ↦ by rw [interior_Ici] at hx; exact (hasDerivAt_xiKernel C0 B1 C1 C3 x
      (by linarith [mul_nonneg hC1.le (hxopt.le.trans hx.le)])).hasDerivWithinAt)
    (fun x hx ↦ by
      rw [interior_Ici] at hx
      have hx0 : 0 ≤ x := hxopt.le.trans hx.le
      have hden : 0 < C1 * x + C3 := by linarith [mul_nonneg hC1.le hx0]
      have hq : C3 ^ 2 - (1 / 2 : ℝ) * C0 * C3 * B1 * x - C1 ^ 2 * x ^ 2 < 0 := by
        rw [xiKernel_quad_factor C0 B1 C1 C3 x hC1.ne']
        have h1 : xOptOffResonant C0 B1 C1 C3 - x < 0 := sub_neg.mpr hx
        have h2 := xiKernel_quad_pos_factor (C0 := C0) (B1 := B1) hC1 hC3 hx0
        exact mul_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (sq_pos_of_pos hC1) h1) h2
      exact div_neg_of_neg_of_pos (mul_neg_of_pos_of_neg (by positivity) hq) (pow_pos hden 4))

/-- Global optimality of $x_1^\star$ for $\xi$ on $[0, \infty)$. -/
theorem xiKernel_le_xiKernel_opt (C0 B1 : ℝ) {C1 C3 x : ℝ}
    (hC1 : 0 < C1) (hC3 : 0 < C3) (hx : 0 ≤ x) :
    xiKernel C0 B1 C1 C3 x ≤ xiKernel C0 B1 C1 C3 (xOptOffResonant C0 B1 C1 C3) := by
  have hxopt := (xOptOffResonant_pos (C0 := C0) (B1 := B1) hC1.ne' hC3).le
  rcases le_or_gt x (xOptOffResonant C0 B1 C1 C3) with hle | hgt
  · exact (xiKernel_strictMonoOn C0 B1 hC1 hC3).monotoneOn ⟨hx, hle⟩ ⟨hxopt, le_rfl⟩ hle
  · exact (xiKernel_strictAntiOn C0 B1 hC1 hC3).antitoneOn le_rfl hgt.le hgt.le

/-- Strict uniqueness of the global maximizer $x_1^\star$ of $\xi$ on $[0, \infty)$. -/
theorem xiKernel_lt_xiKernel_opt (C0 B1 : ℝ) {C1 C3 x : ℝ}
    (hC1 : 0 < C1) (hC3 : 0 < C3) (hx : 0 ≤ x) (hne : x ≠ xOptOffResonant C0 B1 C1 C3) :
    xiKernel C0 B1 C1 C3 x < xiKernel C0 B1 C1 C3 (xOptOffResonant C0 B1 C1 C3) := by
  have hxopt := (xOptOffResonant_pos (C0 := C0) (B1 := B1) hC1.ne' hC3).le
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · exact xiKernel_strictMonoOn C0 B1 hC1 hC3 ⟨hx, hlt.le⟩ ⟨hxopt, le_rfl⟩ hlt
  · exact xiKernel_strictAntiOn C0 B1 hC1 hC3 le_rfl hgt.le hgt

/-- $\zeta$ is strictly increasing on $[0, x_2^\star]$. -/
theorem zetaKernel_strictMonoOn (C0 B1 : ℝ) {C1 C2 : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2) :
    StrictMonoOn (zetaKernel C0 B1 C1 C2) (Icc 0 (xOptResonant C0 B1 C1 C2)) := fun _ hx _ hy h ↦
  by simp only [zetaKernel_eq_half_xiKernel]
     exact mul_lt_mul_of_pos_left (xiKernel_strictMonoOn _ _ hC1 hC2 hx hy h) (by positivity)

/-- $\zeta$ is strictly decreasing on $[x_2^\star, \infty)$. -/
theorem zetaKernel_strictAntiOn (C0 B1 : ℝ) {C1 C2 : ℝ} (hC1 : 0 < C1) (hC2 : 0 < C2) :
    StrictAntiOn (zetaKernel C0 B1 C1 C2) (Ici (xOptResonant C0 B1 C1 C2)) := fun _ hx _ hy h ↦
  by simp only [zetaKernel_eq_half_xiKernel]
     exact mul_lt_mul_of_pos_left (xiKernel_strictAntiOn _ _ hC1 hC2 hx hy h) (by positivity)

/-- Global optimality of $x_2^\star$ for $\zeta$ on $[0, \infty)$. -/
theorem zetaKernel_le_zetaKernel_opt (C0 B1 : ℝ) {C1 C2 x : ℝ}
    (hC1 : 0 < C1) (hC2 : 0 < C2) (hx : 0 ≤ x) :
    zetaKernel C0 B1 C1 C2 x ≤ zetaKernel C0 B1 C1 C2 (xOptResonant C0 B1 C1 C2) := by
  simp only [zetaKernel_eq_half_xiKernel]
  exact mul_le_mul_of_nonneg_left (xiKernel_le_xiKernel_opt _ _ hC1 hC2 hx) (by positivity)

/-- Strict uniqueness of the global maximizer $x_2^\star$ of $\zeta$ on $[0, \infty)$. -/
theorem zetaKernel_lt_zetaKernel_opt (C0 B1 : ℝ) {C1 C2 x : ℝ}
    (hC1 : 0 < C1) (hC2 : 0 < C2) (hx : 0 ≤ x) (hne : x ≠ xOptResonant C0 B1 C1 C2) :
    zetaKernel C0 B1 C1 C2 x < zetaKernel C0 B1 C1 C2 (xOptResonant C0 B1 C1 C2) := by
  simp only [zetaKernel_eq_half_xiKernel]
  exact mul_lt_mul_of_pos_left (xiKernel_lt_xiKernel_opt _ _ hC1 hC2 hx hne) (by positivity)

/-! ### Shared Perturbation & Localization Helpers -/

private lemma abs_kernel_perturb_le {x A B c M α κ : ℝ}
    (hx : 0 ≤ x) (hA : 0 < A) (hB : 0 ≤ B) (hc : 0 ≤ c) (hM : 0 ≤ M)
    (hα : 0 ≤ α) (hMA : M ≤ κ * A) (hκ : 0 ≤ κ) :
    |x * (M + α * B) / (A + B) ^ 2 * Real.exp (-(c * x) / (A + B)) -
      M * x / A ^ 2 * Real.exp (-(c * x) / A)| ≤
      max α (2 * κ) * (x * B / A ^ 2) + (M * x / A ^ 2) * (c * x * B / A ^ 2) := by
  have hAB : 0 < A + B := by linarith
  have hterm1 : |x * (M + α * B) / (A + B) ^ 2 - M * x / A ^ 2| ≤
      max α (2 * κ) * (x * B / A ^ 2) := by
    rw [show x * (M + α * B) / (A + B) ^ 2 - M * x / A ^ 2 =
        (x * B) * (α * A ^ 2 - M * (2 * A + B)) / (A ^ 2 * (A + B) ^ 2) by
      field_simp [hA.ne', hAB.ne']; ring,
      abs_div, abs_mul, abs_of_nonneg (mul_nonneg hx hB),
      abs_of_pos (mul_pos (sq_pos_of_pos hA) (sq_pos_of_pos hAB))]
    have h1 : α * A ^ 2 ≤ max α (2 * κ) * (A + B) ^ 2 :=
      (by gcongr; linarith : α * A ^ 2 ≤ α * (A + B) ^ 2).trans
        (mul_le_mul_of_nonneg_right (le_max_left _ _) (sq_nonneg _))
    have h2 : M * (2 * A + B) ≤ max α (2 * κ) * (A + B) ^ 2 := by
      calc M * (2 * A + B) ≤ (κ * A) * (2 * (A + B)) := by gcongr; linarith
        _ ≤ (κ * (A + B)) * (2 * (A + B)) := by gcongr; linarith
        _ = (2 * κ) * (A + B) ^ 2 := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right (le_max_right _ _) (sq_nonneg _)
    have hnum : |α * A ^ 2 - M * (2 * A + B)| ≤ max α (2 * κ) * (A + B) ^ 2 := abs_le.mpr
      ⟨by linarith [mul_nonneg hα (sq_nonneg A)],
        by linarith [mul_nonneg hM (by linarith : 0 ≤ 2 * A + B)]⟩
    calc (x * B) * |α * A ^ 2 - M * (2 * A + B)| / (A ^ 2 * (A + B) ^ 2)
        ≤ (x * B) * (max α (2 * κ) * (A + B) ^ 2) / (A ^ 2 * (A + B) ^ 2) := by gcongr
      _ = max α (2 * κ) * (x * B / A ^ 2) := by field_simp [hA.ne', hAB.ne']
  have hexp1 : Real.exp (-(c * x) / (A + B)) ≤ 1 := Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) hAB.le)
  have hexp_diff :
      |Real.exp (-(c * x) / (A + B)) - Real.exp (-(c * x) / A)| ≤ c * x * B / A ^ 2 := by
    let w := c * x / A - c * x / (A + B)
    have hw0 : 0 ≤ w := sub_nonneg.mpr (by gcongr; linarith)
    have hfac : Real.exp (-(c * x) / (A + B)) - Real.exp (-(c * x) / A) =
        Real.exp (-(c * x) / (A + B)) * (1 - Real.exp (-w)) := by
      rw [show -(c * x) / A = -(c * x) / (A + B) + (-w) by dsimp [w]; ring, Real.exp_add]; ring
    have hnn : 0 ≤ 1 - Real.exp (-w) := sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith))
    rw [hfac, abs_mul, abs_of_pos (Real.exp_pos _), abs_of_nonneg hnn]
    calc Real.exp (-(c * x) / (A + B)) * (1 - Real.exp (-w))
        ≤ 1 * (1 - Real.exp (-w)) := mul_le_mul_of_nonneg_right hexp1 hnn
      _ ≤ w := by linarith [Real.add_one_le_exp (-w)]
      _ = c * x * B / (A * (A + B)) := by dsimp [w]; field_simp [hA.ne', hAB.ne']; ring
      _ ≤ c * x * B / A ^ 2 := by gcongr; nlinarith
  rw [show x * (M + α * B) / (A + B) ^ 2 * Real.exp (-(c * x) / (A + B)) -
        M * x / A ^ 2 * Real.exp (-(c * x) / A) =
      (x * (M + α * B) / (A + B) ^ 2 - M * x / A ^ 2) * Real.exp (-(c * x) / (A + B)) +
        (M * x / A ^ 2) * (Real.exp (-(c * x) / (A + B)) - Real.exp (-(c * x) / A)) by ring]
  refine (abs_add_le _ _).trans ?_
  have h1 : |x * (M + α * B) / (A + B) ^ 2 - M * x / A ^ 2| * Real.exp (-(c * x) / (A + B)) ≤
      max α (2 * κ) * (x * B / A ^ 2) := by
    calc _ ≤ |x * (M + α * B) / (A + B) ^ 2 - M * x / A ^ 2| * 1 :=
          mul_le_mul_of_nonneg_left hexp1 (abs_nonneg _)
      _ ≤ _ := by rw [mul_one]; exact hterm1
  rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_nonneg (by positivity : 0 ≤ M * x / A ^ 2)]
  exact add_le_add h1 (mul_le_mul_of_nonneg_left hexp_diff (by positivity))

private lemma unimodal_pow_opt_loc {g : ℝ → ℝ → ℝ} {ψ : ℝ → ℝ} {F : Filter ℝ} {A u0 : ℝ}
    {k : ℕ} (hk : k ≠ 0) (hA : 0 < A) (hu0 : 0 < u0)
    (hmono0 : StrictMonoOn ψ (Icc 0 (u0 ^ k))) (hanti0 : StrictAntiOn ψ (Ici (u0 ^ k)))
    (hunif : TendstoUniformlyOn g (fun u ↦ A * ψ (u ^ k)) F (Ici 0))
    {η : ℝ} (hη0 : 0 < η) (hηu : η < u0) :
    ∀ᶠ Δ in F, ∀ u : ℝ, 0 ≤ u → g Δ u0 ≤ g Δ u → |u - u0| < η := by
  have hpow : StrictMonoOn (fun u : ℝ ↦ u ^ k) (Ici 0) :=
    fun _ ha _ _ hab ↦ pow_lt_pow_left₀ hab ha hk
  have hmono : StrictMonoOn (fun u ↦ ψ (u ^ k)) (Icc 0 u0) := fun a ha b hb hab ↦
    hmono0 ⟨pow_nonneg ha.1 k, hpow.monotoneOn ha.1 hu0.le ha.2⟩
      ⟨pow_nonneg hb.1 k, hpow.monotoneOn hb.1 hu0.le hb.2⟩ (hpow ha.1 hb.1 hab)
  have hanti : StrictAntiOn (fun u ↦ ψ (u ^ k)) (Ici u0) := fun a ha b hb hab ↦
    hanti0 (hpow.monotoneOn hu0.le (hu0.le.trans ha) ha)
      (hpow.monotoneOn hu0.le (hu0.le.trans hb) hb) (hpow (hu0.le.trans ha) (hu0.le.trans hb) hab)
  let m := max (ψ ((u0 - η) ^ k)) (ψ ((u0 + η) ^ k))
  have hm : m < ψ (u0 ^ k) := max_lt
    (hmono ⟨by linarith, by linarith⟩ ⟨hu0.le, le_rfl⟩ (by linarith))
    (hanti (show u0 ∈ Ici u0 from le_rfl)
      (show u0 + η ∈ Ici u0 by rw [mem_Ici]; linarith) (by linarith))
  filter_upwards [(Metric.tendstoUniformlyOn_iff.mp hunif) (A * (ψ (u0 ^ k) - m) / 2)
    (div_pos (mul_pos hA (sub_pos.mpr hm)) two_pos)] with Δ hΔ u hu hcmp
  have h1 := hΔ u0 hu0.le; rw [Real.dist_eq, abs_lt] at h1
  have h2 := hΔ u hu; rw [Real.dist_eq, abs_lt] at h2
  have hgt : m < ψ (u ^ k) := by nlinarith
  rw [abs_lt]; constructor <;> by_contra hle <;> push Not at hle
  · linarith [hmono.monotoneOn ⟨hu, by linarith⟩ ⟨by linarith, by linarith⟩
        (show u ≤ u0 - η by linarith),
      le_max_left (ψ ((u0 - η) ^ k)) (ψ ((u0 + η) ^ k))]
  · linarith [hanti.antitoneOn (show u0 + η ∈ Ici u0 by rw [mem_Ici]; linarith)
        (show u ∈ Ici u0 by rw [mem_Ici]; linarith) (show u0 + η ≤ u by linarith),
      le_max_right (ψ ((u0 - η) ^ k)) (ψ ((u0 + η) ^ k))]

/-! ### Theorem 1 (Section V-B & Appendix B): Off-Resonant Asymptotic Optimality -/

/-- Exact surrogate optimality for $\xi(\Omega^4/\Delta^2)$ when $\Delta \ne 0$:
$\Omega^\star = \sqrt{k_1 |\Delta|}$ is the unique global maximizer on $[0, \infty)$. -/
theorem theorem1_surrogate_opt (r : RydbergReceiver) {Δ : ℝ} (hΔ : Δ ≠ 0)
    (hC1 : 0 < coeffC1 r.atomic) (hC3 : 0 < coeffC3 r.atomic) :
    (∀ Ω : ℝ,
      xiKernel r.constC0 (coeffB1 r.atomic) (coeffC1 r.atomic) (coeffC3 r.atomic)
        (Ω ^ 4 / Δ ^ 2) ≤
      xiKernel r.constC0 (coeffB1 r.atomic) (coeffC1 r.atomic) (coeffC3 r.atomic)
        (k1Param r ^ 2)) ∧
    ((Real.sqrt (k1Param r * |Δ|)) ^ 4 / Δ ^ 2 = k1Param r ^ 2) ∧
    (∀ Ω : ℝ, 0 ≤ Ω → Ω ≠ Real.sqrt (k1Param r * |Δ|) →
      xiKernel r.constC0 (coeffB1 r.atomic) (coeffC1 r.atomic) (coeffC3 r.atomic)
        (Ω ^ 4 / Δ ^ 2) <
      xiKernel r.constC0 (coeffB1 r.atomic) (coeffC1 r.atomic) (coeffC3 r.atomic)
        ((Real.sqrt (k1Param r * |Δ|)) ^ 4 / Δ ^ 2)) := by
  have hk1sq := k1Param_sq r hC1.ne' hC3
  have hres : (Real.sqrt (k1Param r * |Δ|)) ^ 4 / Δ ^ 2 = k1Param r ^ 2 := by
    rw [show (Real.sqrt (k1Param r * |Δ|)) ^ 4 = ((Real.sqrt (k1Param r * |Δ|)) ^ 2) ^ 2 by ring,
      Real.sq_sqrt (mul_nonneg (k1Param_nonneg r) (abs_nonneg Δ)), mul_pow, sq_abs]
    field_simp [hΔ]
  refine ⟨fun Ω ↦ ?_, hres, fun Ω hΩ hne ↦ ?_⟩
  · rw [hk1sq]; exact xiKernel_le_xiKernel_opt _ _ hC1 hC3 (by positivity)
  · rw [hres, hk1sq]
    refine xiKernel_lt_xiKernel_opt _ _ hC1 hC3 (by positivity) fun heq ↦ hne ?_
    rw [← hk1sq, div_eq_iff (sq_pos_of_ne_zero hΔ).ne', ← show (Ω ^ 2) ^ 2 = Ω ^ 4 by ring] at heq
    have heq2 : (Ω ^ 2) ^ 2 = (k1Param r * |Δ|) ^ 2 := by rw [heq, mul_pow, sq_abs]
    have hsq : Ω ^ 2 = k1Param r * |Δ| := by
      nlinarith [sq_nonneg Ω, mul_nonneg (k1Param_nonneg r) (abs_nonneg Δ)]
    rw [← hsq, Real.sqrt_sq hΩ]

/-- Explicit uniform error bound for $\kappa(t\sqrt{|\Delta|}, \Delta)$ relative to
$2\sqrt{V_{\rm in}} C_0 B_1 \xi(t^4)$, valid for all $t \in \mathbb{R}$ and $\Delta \ne 0$. -/
theorem theorem1_uniform_bound (r : RydbergReceiver)
    (hc0 : 0 ≤ r.constC0) (hb1 : 0 ≤ coeffB1 r.atomic)
    (hC1 : 0 < coeffC1 r.atomic) (hC3 : 0 < coeffC3 r.atomic) :
    ∀ {Δ : ℝ}, Δ ≠ 0 → ∀ t : ℝ,
      |kappaSensitivity r (t * Real.sqrt |Δ|) Δ -
        2 * Real.sqrt r.vIn * r.constC0 * coeffB1 r.atomic *
          xiKernel r.constC0 (coeffB1 r.atomic) (coeffC1 r.atomic) (coeffC3 r.atomic) (t ^ 4)| ≤
        2 * Real.sqrt r.vIn * r.constC0 * coeffB1 r.atomic *
          (coeffC2 r.atomic * (4 + r.constC0 * coeffB1 r.atomic / coeffC1 r.atomic) *
            (1 / coeffC3 r.atomic ^ 2 + 1 / coeffC1 r.atomic ^ 2)) / |Δ| := by
  intro Δ hΔ t
  let C0 := r.constC0; let B1 := coeffB1 r.atomic
  let C1 := coeffC1 r.atomic; let C2 := coeffC2 r.atomic; let C3 := coeffC3 r.atomic
  have hC2 : 0 ≤ C2 := by dsimp [C2]; rw [coeffC2_def]; positivity
  let x := t ^ 4; let A := C1 * x + C3; let B := C2 / |Δ| * t ^ 2; let c := (1 / 2 : ℝ) * C0 * B1
  have hA : 0 < A := by dsimp [A]; positivity
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hΔabs : 0 < |Δ| := abs_pos.mpr hΔ
  have hF_eq : (t * Real.sqrt |Δ|) ^ 4 * (C2 * (t * Real.sqrt |Δ|) ^ 2 + 2 * C3 * Δ ^ 2) /
        (C1 * (t * Real.sqrt |Δ|) ^ 4 + C2 * (t * Real.sqrt |Δ|) ^ 2 + C3 * Δ ^ 2) ^ 2 *
        Real.exp (-((1 / 2 : ℝ) * C0 * B1 * (t * Real.sqrt |Δ|) ^ 4) /
          (C1 * (t * Real.sqrt |Δ|) ^ 4 + C2 * (t * Real.sqrt |Δ|) ^ 2 + C3 * Δ ^ 2)) =
      x * (2 * C3 + 1 * B) / (A + B) ^ 2 * Real.exp (-(c * x) / (A + B)) := by
    have hOm2 : (t * Real.sqrt |Δ|) ^ 2 = t ^ 2 * |Δ| := by rw [mul_pow, Real.sq_sqrt hΔabs.le]
    have hOm4 : (t * Real.sqrt |Δ|) ^ 4 = x * Δ ^ 2 := by
      rw [show (t * Real.sqrt |Δ|) ^ 4 = ((t * Real.sqrt |Δ|) ^ 2) ^ 2 by ring, hOm2, mul_pow,
        sq_abs]; dsimp [x]; ring
    have hD1 : C1 * (x * Δ ^ 2) + C2 * (t ^ 2 * |Δ|) + C3 * Δ ^ 2 = (A + B) * Δ ^ 2 := by
      dsimp [A, B]; field_simp [hΔabs.ne']; rw [← sq_abs Δ]; ring
    have hN1 : x * Δ ^ 2 * (C2 * (t ^ 2 * |Δ|) + 2 * C3 * Δ ^ 2) =
        x * (2 * C3 + 1 * B) * Δ ^ 4 := by
      dsimp [B]; field_simp [hΔabs.ne']; rw [← sq_abs Δ]; ring
    have hABne : A + B ≠ 0 := by linarith
    rw [hOm4, hOm2, hD1, hN1]; congr 1
    · rw [mul_pow]; field_simp [hΔ, hABne]
    · congr 1; dsimp [c]; field_simp [hΔ, hABne]
  have hxB : x * B / A ^ 2 ≤ C2 / |Δ| * (1 / C3 ^ 2 + 1 / C1 ^ 2) := by
    have ht6 : t ^ 6 / (C1 * t ^ 4 + C3) ^ 2 ≤ 1 / C3 ^ 2 + 1 / C1 ^ 2 := by
      rcases le_or_gt (t ^ 2) 1 with ht1 | ht1
      · have hle : t ^ 6 ≤ 1 := by
          rw [show t ^ 6 = (t ^ 2) ^ 3 by ring]; exact pow_le_one₀ (sq_nonneg t) ht1
        have hden : C3 ^ 2 ≤ (C1 * t ^ 4 + C3) ^ 2 := by
          nlinarith [mul_nonneg hC1.le (by positivity : 0 ≤ t ^ 4)]
        linarith [div_le_div₀ zero_le_one hle (sq_pos_of_pos hC3) hden,
          show (0 : ℝ) ≤ 1 / C1 ^ 2 by positivity]
      · have hle : t ^ 6 ≤ t ^ 8 := by nlinarith [show (0 : ℝ) ≤ t ^ 6 by positivity]
        have ht2 : 0 < t ^ 2 := by linarith
        have ht8 : 0 < t ^ 8 := by rw [show t ^ 8 = (t ^ 2) ^ 4 by ring]; exact pow_pos ht2 4
        have hden : C1 ^ 2 * t ^ 8 ≤ (C1 * t ^ 4 + C3) ^ 2 := by
          have : C1 * t ^ 4 ≤ C1 * t ^ 4 + C3 := by linarith
          calc C1 ^ 2 * t ^ 8 = (C1 * t ^ 4) ^ 2 := by ring
            _ ≤ _ := by nlinarith [mul_nonneg hC1.le (by positivity : 0 ≤ t ^ 4)]
        have hdiv := div_le_div₀ (by positivity) hle (by positivity) hden
        rw [show t ^ 8 / (C1 ^ 2 * t ^ 8) = 1 / C1 ^ 2 by
          rw [mul_comm, div_mul_eq_div_div, div_self ht8.ne']] at hdiv
        linarith [show (0 : ℝ) ≤ 1 / C3 ^ 2 by positivity]
    calc x * B / A ^ 2 = C2 / |Δ| * (t ^ 6 / (C1 * t ^ 4 + C3) ^ 2) := by dsimp [x, B, A]; ring
      _ ≤ _ := by gcongr
  have hcore := abs_kernel_perturb_le (x := x) (A := A) (B := B) (c := c) (M := 2 * C3)
    (α := 1) (κ := 2) (by positivity) hA hB (by dsimp [c]; positivity) (by positivity)
    zero_le_one (by dsimp [A]; linarith [mul_nonneg hC1.le (by positivity : 0 ≤ x)]) (by positivity)
  have hpre : 2 * C3 * x / A ^ 2 ≤ 2 / C1 := by
    have h1 : C3 ≤ A := by dsimp [A]; linarith [mul_nonneg hC1.le (by positivity : 0 ≤ x)]
    have h2 : C1 * x ≤ A := by dsimp [A]; linarith
    rw [div_le_div_iff₀ (sq_pos_of_pos hA) hC1]; nlinarith
  have hbound : |x * (2 * C3 + 1 * B) / (A + B) ^ 2 * Real.exp (-(c * x) / (A + B)) -
      2 * C3 * x / A ^ 2 * Real.exp (-(c * x) / A)| ≤
      C2 * (4 + C0 * B1 / C1) * (1 / C3 ^ 2 + 1 / C1 ^ 2) / |Δ| := by
    rw [show max (1 : ℝ) (2 * 2) = 4 by norm_num] at hcore
    calc _ ≤ 4 * (x * B / A ^ 2) + (2 * C3 * x / A ^ 2) * (c * (x * B / A ^ 2)) := by
          simpa only [show c * x * B / A ^ 2 = c * (x * B / A ^ 2) by ring] using hcore
      _ ≤ 4 * (x * B / A ^ 2) + (2 / C1) * (c * (x * B / A ^ 2)) := by gcongr
      _ = (4 + C0 * B1 / C1) * (x * B / A ^ 2) := by dsimp [c]; ring
      _ ≤ (4 + C0 * B1 / C1) * (C2 / |Δ| * (1 / C3 ^ 2 + 1 / C1 ^ 2)) := by gcongr
      _ = _ := by ring
  rw [kappaSensitivity_eq r (t * Real.sqrt |Δ|) Δ hc0 hb1, hF_eq,
    show xiKernel C0 B1 C1 C3 x = 2 * C3 * x / A ^ 2 * Real.exp (-(c * x) / A) by
      rw [xiKernel_def]; dsimp [A, c]; ring]
  have hpre0 : 0 ≤ 2 * Real.sqrt r.vIn * C0 * B1 := by positivity
  rw [← mul_sub, abs_mul, abs_of_nonneg hpre0]
  exact (mul_le_mul_of_nonneg_left hbound hpre0).trans_eq (by dsimp [C0, B1, C1, C2, C3]; ring)

private lemma eventually_abs_gt_cocompact (M : ℝ) :
    ∀ᶠ Δ : ℝ in Filter.cocompact ℝ, M < |Δ| := by
  filter_upwards [(isCompact_Icc (a := -M) (b := M)).compl_mem_cocompact] with Δ hΔ
  by_contra hle; push Not at hle; exact hΔ (abs_le.mp hle)

/-- Uniform convergence on $[0, \infty)$ of $\kappa(t\sqrt{|\Delta|}, \Delta)$ to the asymptotic
surrogate $2\sqrt{V_{\rm in}} C_0 B_1 \xi(t^4)$ as $|\Delta| \to \infty$. -/
theorem theorem1_uniform_tendsto (r : RydbergReceiver)
    (hc0 : 0 ≤ r.constC0) (hb1 : 0 ≤ coeffB1 r.atomic)
    (hC1 : 0 < coeffC1 r.atomic) (hC3 : 0 < coeffC3 r.atomic) :
    TendstoUniformlyOn (fun Δ t ↦ kappaSensitivity r (t * Real.sqrt |Δ|) Δ)
      (fun t ↦ 2 * Real.sqrt r.vIn * r.constC0 * coeffB1 r.atomic *
        xiKernel r.constC0 (coeffB1 r.atomic) (coeffC1 r.atomic) (coeffC3 r.atomic) (t ^ 4))
      (Filter.cocompact ℝ) (Ici 0) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let K := 2 * Real.sqrt r.vIn * r.constC0 * coeffB1 r.atomic *
    (coeffC2 r.atomic * (4 + r.constC0 * coeffB1 r.atomic / coeffC1 r.atomic) *
      (1 / coeffC3 r.atomic ^ 2 + 1 / coeffC1 r.atomic ^ 2))
  filter_upwards [eventually_abs_gt_cocompact (max 1 (K / ε))] with Δ hΔ t _
  have hΔne : Δ ≠ 0 := fun h0 ↦ by
    simp only [h0, abs_zero] at hΔ; linarith [le_max_left 1 (K / ε)]
  have hbound : K / |Δ| < ε := (div_lt_iff₀ (abs_pos.mpr hΔne)).mpr
    (by linarith [(div_lt_iff₀ hε).mp (lt_of_le_of_lt (le_max_right 1 (K / ε)) hΔ)])
  rw [Real.dist_eq, abs_sub_comm]
  exact (theorem1_uniform_bound r hc0 hb1 hC1 hC3 hΔne t).trans_lt hbound

/-- Asymptotic convergence of $\kappa(\sqrt{k_1 |\Delta|}, \Delta)$ to the asymptotic global
maximum as $|\Delta| \to \infty$. -/
theorem theorem1_val_tendsto (r : RydbergReceiver)
    (hc0 : 0 ≤ r.constC0) (hb1 : 0 ≤ coeffB1 r.atomic)
    (hC1 : 0 < coeffC1 r.atomic) (hC3 : 0 < coeffC3 r.atomic) :
    Tendsto (fun Δ ↦ kappaSensitivity r (Real.sqrt (k1Param r * |Δ|)) Δ)
      (Filter.cocompact ℝ)
      (𝓝 (2 * Real.sqrt r.vIn * r.constC0 * coeffB1 r.atomic *
        xiKernel r.constC0 (coeffB1 r.atomic) (coeffC1 r.atomic) (coeffC3 r.atomic)
          (k1Param r ^ 2))) := by
  have hunif := Metric.tendstoUniformlyOn_iff.mp (theorem1_uniform_tendsto r hc0 hb1 hC1 hC3)
  rw [Metric.tendsto_nhds]; intro ε hε
  let sStar := Real.sqrt (k1Param r)
  have hs4 : sStar ^ 4 = k1Param r ^ 2 := by
    rw [show sStar ^ 4 = (sStar ^ 2) ^ 2 by ring, Real.sq_sqrt (k1Param_nonneg r)]
  filter_upwards [hunif ε hε] with Δ hΔ
  have h1 := hΔ sStar (Real.sqrt_nonneg _)
  rwa [show sStar * Real.sqrt |Δ| = Real.sqrt (k1Param r * |Δ|) by
    rw [← Real.sqrt_mul (k1Param_nonneg r)], hs4, dist_comm] at h1

/-- Asymptotic optimizer localization for Theorem 1: for any $\varepsilon > 0$, eventually as
$|\Delta| \to \infty$, every $\Omega \ge 0$ achieving at least the value at $\sqrt{k_1 |\Delta|}$
satisfies $|\Omega / \sqrt{k_1 |\Delta|} - 1| < \varepsilon$. -/
theorem theorem1_opt_localization (r : RydbergReceiver)
    (hv : 0 < r.vIn) (hc0 : 0 < r.constC0) (hb1 : 0 < coeffB1 r.atomic)
    (hC1 : 0 < coeffC1 r.atomic) (hC3 : 0 < coeffC3 r.atomic) :
    ∀ ε > 0, ∀ᶠ Δ in Filter.cocompact ℝ, ∀ Ω : ℝ, 0 ≤ Ω →
      kappaSensitivity r (Real.sqrt (k1Param r * |Δ|)) Δ ≤ kappaSensitivity r Ω Δ →
      |Ω / Real.sqrt (k1Param r * |Δ|) - 1| < ε := by
  intro ε hε
  have hk1 : 0 < k1Param r := k1Param_pos r hC1.ne' hC3
  let sStar := Real.sqrt (k1Param r)
  have hsStar : 0 < sStar := Real.sqrt_pos.mpr hk1
  have hs4 : sStar ^ 4 = k1Param r ^ 2 := by
    rw [show sStar ^ 4 = (sStar ^ 2) ^ 2 by ring, Real.sq_sqrt hk1.le]
  have hk1sq := k1Param_sq r hC1.ne' hC3
  let η := min (ε * sStar) (sStar / 2)
  have hloc := unimodal_pow_opt_loc (k := 4) (by norm_num)
    (by positivity : 0 < 2 * Real.sqrt r.vIn * r.constC0 * coeffB1 r.atomic) hsStar
    (by rw [hs4, hk1sq]; exact xiKernel_strictMonoOn _ _ hC1 hC3)
    (by rw [hs4, hk1sq]; exact xiKernel_strictAntiOn _ _ hC1 hC3)
    (theorem1_uniform_tendsto r hc0.le hb1.le hC1 hC3) (η := η)
    (lt_min (mul_pos hε hsStar) (half_pos hsStar))
    (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hsStar))
  filter_upwards [hloc, eventually_abs_gt_cocompact 1] with Δ hΔ hΔgt Ω hΩ hcmp
  have hΔpos : 0 < |Δ| := by linarith
  have hsmul : sStar * Real.sqrt |Δ| = Real.sqrt (k1Param r * |Δ|) := by
    dsimp [sStar]; rw [← Real.sqrt_mul hk1.le]
  let t := Ω / Real.sqrt |Δ|
  have htdiff := hΔ t (div_nonneg hΩ (Real.sqrt_nonneg _))
    (by rwa [hsmul, div_mul_cancel₀ Ω (Real.sqrt_pos.mpr hΔpos).ne'])
  rw [show Ω / Real.sqrt (k1Param r * |Δ|) - 1 = (t - sStar) / sStar by
    rw [← hsmul]; dsimp [t]; field_simp [hsStar.ne', (Real.sqrt_pos.mpr hΔpos).ne'],
    abs_div, abs_of_pos hsStar, div_lt_iff₀ hsStar]
  exact htdiff.trans_le (min_le_left _ _)

/-- **Theorem 1** (Section V-B & Appendix B): Off-resonant surrogate optimality, uniform
convergence on $[0, \infty)$ as $|\Delta| \to \infty$, value convergence, and asymptotic
optimizer localization. -/
theorem theorem1 (r : RydbergReceiver)
    (hv : 0 < r.vIn) (hc0 : 0 < r.constC0) (hb1 : 0 < coeffB1 r.atomic)
    (hC1 : 0 < coeffC1 r.atomic) (hC3 : 0 < coeffC3 r.atomic) :
    (∀ Δ ≠ 0, ∀ Ω ≥ 0, Ω ≠ Real.sqrt (k1Param r * |Δ|) →
      xiKernel r.constC0 (coeffB1 r.atomic) (coeffC1 r.atomic) (coeffC3 r.atomic)
        (Ω ^ 4 / Δ ^ 2) <
      xiKernel r.constC0 (coeffB1 r.atomic) (coeffC1 r.atomic) (coeffC3 r.atomic)
        (k1Param r ^ 2)) ∧
    TendstoUniformlyOn (fun Δ t ↦ kappaSensitivity r (t * Real.sqrt |Δ|) Δ)
      (fun t ↦ 2 * Real.sqrt r.vIn * r.constC0 * coeffB1 r.atomic *
        xiKernel r.constC0 (coeffB1 r.atomic) (coeffC1 r.atomic) (coeffC3 r.atomic) (t ^ 4))
      (Filter.cocompact ℝ) (Ici 0) ∧
    Tendsto (fun Δ ↦ kappaSensitivity r (Real.sqrt (k1Param r * |Δ|)) Δ)
      (Filter.cocompact ℝ)
      (𝓝 (2 * Real.sqrt r.vIn * r.constC0 * coeffB1 r.atomic *
        xiKernel r.constC0 (coeffB1 r.atomic) (coeffC1 r.atomic) (coeffC3 r.atomic)
          (k1Param r ^ 2))) ∧
    (∀ ε > 0, ∀ᶠ Δ in Filter.cocompact ℝ, ∀ Ω ≥ 0,
      kappaSensitivity r (Real.sqrt (k1Param r * |Δ|)) Δ ≤ kappaSensitivity r Ω Δ →
      |Ω / Real.sqrt (k1Param r * |Δ|) - 1| < ε) := by
  refine ⟨fun Δ hΔ Ω hΩ hne ↦ ?_, theorem1_uniform_tendsto r hc0.le hb1.le hC1 hC3,
    theorem1_val_tendsto r hc0.le hb1.le hC1 hC3,
    theorem1_opt_localization r hv hc0 hb1 hC1 hC3⟩
  have hsur := theorem1_surrogate_opt r hΔ hC1 hC3
  simpa only [hsur.2.1] using hsur.2.2 Ω hΩ hne

/-! ### Theorem 2 (Section V-B & Appendix C): Resonant Asymptotic Optimality -/

/-- Exact resonant reduction at $\Delta = 0$:
$\kappa(\Omega, 0) = 2\sqrt{V_{\rm in}} C_0 B_1 \zeta(\Omega^2)$. -/
theorem kappaSensitivity_zero_eq (r : RydbergReceiver) (Ω : ℝ)
    (hc0 : 0 ≤ r.constC0) (hb1 : 0 ≤ coeffB1 r.atomic) (hC2 : 0 < coeffC2 r.atomic) :
    kappaSensitivity r Ω 0 = 2 * Real.sqrt r.vIn * r.constC0 * coeffB1 r.atomic *
      zetaKernel r.constC0 (coeffB1 r.atomic) (coeffC1 r.atomic) (coeffC2 r.atomic) (Ω ^ 2) := by
  have hC1 : 0 ≤ coeffC1 r.atomic := by rw [coeffC1_def]; positivity
  rw [kappaSensitivity_eq r Ω 0 hc0 hb1, zetaKernel_def]; congr 1
  by_cases hΩ : Ω = 0
  · subst hΩ; simp
  · have hΩ2 : Ω ^ 2 ≠ 0 := pow_ne_zero 2 hΩ
    have hden : coeffC1 r.atomic * Ω ^ 2 + coeffC2 r.atomic ≠ 0 := by
      linarith [mul_nonneg hC1 (sq_nonneg Ω)]
    have h4 : Ω ^ 4 = (Ω ^ 2) ^ 2 := by ring
    simp only [h4, ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
    rw [mul_div_assoc (Real.exp _), mul_comm (Real.exp _)]
    congr 1
    · field_simp [hΩ2, hden]
    · congr 1; field_simp [hΩ2, hden]

/-- Exact resonant optimality at $\Delta = 0$: $\Omega \mapsto \kappa(\Omega, 0)$ on $[0, \infty)$
achieves its unique global maximum at $\Omega = k_2$. -/
theorem theorem2_exact_resonant (r : RydbergReceiver)
    (hv : 0 < r.vIn) (hc0 : 0 < r.constC0) (hb1 : 0 < coeffB1 r.atomic)
    (hC1 : 0 < coeffC1 r.atomic) (hC2 : 0 < coeffC2 r.atomic) :
    (∀ Ω : ℝ, kappaSensitivity r Ω 0 ≤ kappaSensitivity r (k2Param r) 0) ∧
    (∀ Ω : ℝ, 0 ≤ Ω → Ω ≠ k2Param r →
      kappaSensitivity r Ω 0 < kappaSensitivity r (k2Param r) 0) := by
  have hk2sq := k2Param_sq r hC1.ne' hC2
  have hA : 0 < 2 * Real.sqrt r.vIn * r.constC0 * coeffB1 r.atomic := by positivity
  refine ⟨fun Ω ↦ ?_, fun Ω hΩ hne ↦ ?_⟩
  · rw [kappaSensitivity_zero_eq r Ω hc0.le hb1.le hC2,
      kappaSensitivity_zero_eq r (k2Param r) hc0.le hb1.le hC2, hk2sq]
    exact mul_le_mul_of_nonneg_left (zetaKernel_le_zetaKernel_opt _ _ hC1 hC2 (sq_nonneg Ω)) hA.le
  · rw [kappaSensitivity_zero_eq r Ω hc0.le hb1.le hC2,
      kappaSensitivity_zero_eq r (k2Param r) hc0.le hb1.le hC2, hk2sq]
    refine mul_lt_mul_of_pos_left
      (zetaKernel_lt_zetaKernel_opt _ _ hC1 hC2 (sq_nonneg Ω) fun heq ↦ hne ?_) hA
    rw [← hk2sq] at heq
    have h1 : Ω = Real.sqrt (k2Param r ^ 2) := by rw [← heq, Real.sqrt_sq hΩ]
    rwa [Real.sqrt_sq (k2Param_nonneg r)] at h1

/-- Explicit uniform Lipschitz-in-$|\Delta|$ error bound between $\kappa(\Omega, \Delta)$ and
$\kappa(\Omega, 0)$, valid for all $\Omega, \Delta \in \mathbb{R}$. -/
theorem theorem2_uniform_bound (r : RydbergReceiver)
    (hc0 : 0 ≤ r.constC0) (hb1 : 0 ≤ coeffB1 r.atomic)
    (hC1 : 0 < coeffC1 r.atomic) (hC2 : 0 < coeffC2 r.atomic) :
    ∀ Ω Δ : ℝ,
      |kappaSensitivity r Ω Δ - kappaSensitivity r Ω 0| ≤
        2 * Real.sqrt r.vIn * r.constC0 * coeffB1 r.atomic *
          max (2 / coeffC2 r.atomic)
            (coeffC3 r.atomic / (2 * coeffC1 r.atomic * coeffC2 r.atomic) +
              r.constC0 * coeffB1 r.atomic * coeffC3 r.atomic /
                (8 * coeffC1 r.atomic ^ 2 * coeffC2 r.atomic)) * |Δ| := by
  intro Ω Δ
  by_cases hΔ : Δ = 0
  · subst hΔ; simp
  let C0 := r.constC0; let B1 := coeffB1 r.atomic
  let C1 := coeffC1 r.atomic; let C2 := coeffC2 r.atomic; let C3 := coeffC3 r.atomic
  have hC3 : 0 ≤ C3 := by dsimp [C3]; rw [coeffC3_def]; positivity
  let M2 := max (2 / C2) (C3 / (2 * C1 * C2) + C0 * B1 * C3 / (8 * C1 ^ 2 * C2))
  have hΔpos : 0 < |Δ| := abs_pos.mpr hΔ
  let y := Ω ^ 2
  let FΔ := Ω ^ 4 * (C2 * Ω ^ 2 + 2 * C3 * Δ ^ 2) /
    (C1 * Ω ^ 4 + C2 * Ω ^ 2 + C3 * Δ ^ 2) ^ 2 *
    Real.exp (-((1 / 2 : ℝ) * C0 * B1 * Ω ^ 4) / (C1 * Ω ^ 4 + C2 * Ω ^ 2 + C3 * Δ ^ 2))
  let F0 := zetaKernel C0 B1 C1 C2 y
  have hcore : |FΔ - F0| ≤ M2 * |Δ| := by
    rcases le_or_gt y |Δ| with hy_le | hy_gt
    · have hF0 : F0 ≤ |Δ| / C2 := by
        dsimp [F0]; rw [zetaKernel_def]
        have hexp : Real.exp (-((1 / 2 : ℝ) * C0 * B1 * y) / (C1 * y + C2)) ≤ 1 :=
          Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
            (neg_nonpos.mpr (by positivity)) (by positivity))
        have hden : C2 ^ 2 ≤ (C1 * y + C2) ^ 2 := by nlinarith [mul_nonneg hC1.le (sq_nonneg Ω)]
        calc _ ≤ 1 * (C2 * y) / C2 ^ 2 := by gcongr
          _ = y / C2 := by field_simp [hC2.ne']
          _ ≤ |Δ| / C2 := by gcongr
      have hFΔ : FΔ ≤ 2 * |Δ| / C2 := by
        by_cases hΩ0 : Ω = 0
        · subst hΩ0; rw [show FΔ = 0 by dsimp [FΔ]; simp]; positivity
        have hypos : 0 < y := sq_pos_of_ne_zero hΩ0
        have hD : 0 < C2 * y + C3 * Δ ^ 2 := by positivity
        have hexp : Real.exp (-((1 / 2 : ℝ) * C0 * B1 * Ω ^ 4) /
            (C1 * Ω ^ 4 + C2 * Ω ^ 2 + C3 * Δ ^ 2)) ≤ 1 := Real.exp_le_one_iff.mpr
          (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity))
            (by dsimp [y] at hD; linarith [mul_nonneg hC1.le (by positivity : 0 ≤ Ω ^ 4)]))
        calc FΔ ≤ y ^ 2 * (2 * (C2 * y + C3 * Δ ^ 2)) / (C2 * y + C3 * Δ ^ 2) ^ 2 := by
              dsimp [FΔ]
              refine (mul_le_of_le_one_right (by positivity) hexp).trans ?_
              rw [show Ω ^ 4 = y ^ 2 by dsimp [y]; ring]
              gcongr
              · dsimp [y]; linarith [mul_pos hC2 hypos]
              · nlinarith [show C2 * y + C3 * Δ ^ 2 ≤ C1 * y ^ 2 + C2 * y + C3 * Δ ^ 2 by
                  dsimp [y]; linarith [mul_nonneg hC1.le (by positivity : 0 ≤ Ω ^ 4)]]
          _ = 2 * y ^ 2 / (C2 * y + C3 * Δ ^ 2) := by field_simp [hD.ne']
          _ ≤ 2 * y ^ 2 / (C2 * y) := by gcongr; linarith [mul_nonneg hC3 (sq_nonneg Δ)]
          _ ≤ 2 * |Δ| / C2 := by
              rw [show 2 * y ^ 2 / (C2 * y) = 2 * y / C2 by field_simp [hC2.ne', hypos.ne']]
              gcongr
      have h0 : 0 ≤ F0 := zetaKernel_nonneg C0 B1 C1 C2 y hC2.le (sq_nonneg Ω)
      have h1 : 0 ≤ FΔ := by dsimp [FΔ]; positivity
      have habs : |FΔ - F0| ≤ 2 / C2 * |Δ| := abs_le.mpr
        ⟨by linarith [show |Δ| / C2 ≤ 2 / C2 * |Δ| by
              rw [show 2 / C2 * |Δ| = 2 * |Δ| / C2 by ring]; gcongr; linarith],
          by linarith [show 2 * |Δ| / C2 = 2 / C2 * |Δ| by ring]⟩
      exact habs.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) hΔpos.le)
    · have hypos : 0 < y := hΔpos.trans hy_gt
      have hΩne : Ω ≠ 0 := fun h0 ↦ by simp [y, h0] at hypos
      let η := C3 * Δ ^ 2 / y; let A := C1 * y + C2; let c := (1 / 2 : ℝ) * C0 * B1
      have hη_le : η ≤ C3 * |Δ| := (div_le_iff₀ hypos).mpr <| by
        calc C3 * Δ ^ 2 = C3 * |Δ| * |Δ| := by rw [← sq_abs Δ]; ring
          _ ≤ C3 * |Δ| * y := by gcongr
      have hA : 0 < A := by dsimp [A]; positivity
      have hη0 : 0 ≤ η := by dsimp [η]; positivity
      have hAη : 0 < A + η := by linarith
      have hD_eq : C1 * Ω ^ 4 + C2 * Ω ^ 2 + C3 * Δ ^ 2 = (A + η) * y := by
        dsimp [A, η, y]; field_simp [hΩne]
      have hN_eq : Ω ^ 4 * (C2 * Ω ^ 2 + 2 * C3 * Δ ^ 2) = y * (C2 + 2 * η) * y ^ 2 := by
        dsimp [η, y]; field_simp [hΩne]
      have hFΔ_eq : FΔ = y * (C2 + 2 * η) / (A + η) ^ 2 * Real.exp (-(c * y) / (A + η)) := by
        dsimp [FΔ]; rw [hD_eq, hN_eq, show Ω ^ 4 = y ^ 2 by dsimp [y]; ring]; congr 1
        · rw [mul_pow]; field_simp [hypos.ne', hAη.ne']
        · congr 1; dsimp [c]; field_simp [hypos.ne', hAη.ne']
      have hy_A2 : y / A ^ 2 ≤ 1 / (4 * C1 * C2) := by
        have : 4 * C1 * C2 * y ≤ A ^ 2 := by dsimp [A]; nlinarith [sq_nonneg (C1 * y - C2)]
        rw [div_le_div_iff₀ (sq_pos_of_pos hA) (by positivity)]; linarith
      have hpert := abs_kernel_perturb_le (x := y) (A := A) (B := η) (c := c) (M := C2)
        (α := 2) (κ := 1) hypos.le hA hη0 (by dsimp [c]; positivity)
        hC2.le (by positivity) (by dsimp [A]; linarith [mul_nonneg hC1.le hypos.le]) zero_le_one
      rw [show max (2 : ℝ) (2 * 1) = 2 by norm_num] at hpert
      rw [hFΔ_eq, show F0 = C2 * y / A ^ 2 * Real.exp (-(c * y) / A) by
        dsimp [F0]; rw [zetaKernel_def]; dsimp [A, c]; ring]
      have hC2y : C2 * y / A ^ 2 ≤ 1 / (4 * C1) :=
        (by rw [show C2 * y / A ^ 2 = C2 * (y / A ^ 2) by ring]; gcongr :
          C2 * y / A ^ 2 ≤ C2 * (1 / (4 * C1 * C2))).trans_eq
          (by rw [mul_one_div, mul_comm (4 * C1), div_mul_eq_div_div, div_self hC2.ne'])
      calc _ ≤ 2 * (y * η / A ^ 2) + (C2 * y / A ^ 2) * (c * y * η / A ^ 2) := hpert
        _ ≤ 2 * ((1 / (4 * C1 * C2)) * η) + (1 / (4 * C1)) * (c * ((1 / (4 * C1 * C2)) * η)) := by
            gcongr
            · rw [show y * η / A ^ 2 = (y / A ^ 2) * η by ring]
              exact mul_le_mul_of_nonneg_right hy_A2 hη0
            · rw [show c * y * η / A ^ 2 = c * ((y / A ^ 2) * η) by ring]
              exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hy_A2 hη0)
                (by dsimp [c]; positivity)
        _ = (1 / (2 * C1 * C2) + C0 * B1 / (32 * C1 ^ 2 * C2)) * η := by dsimp [c]; ring
        _ ≤ (1 / (2 * C1 * C2) + C0 * B1 / (8 * C1 ^ 2 * C2)) * (C3 * |Δ|) := by
            have h32 : C0 * B1 / (32 * C1 ^ 2 * C2) ≤ C0 * B1 / (8 * C1 ^ 2 * C2) :=
              div_le_div_of_nonneg_left (by positivity) (by positivity)
                (by nlinarith [sq_pos_of_pos hC1])
            gcongr
        _ = (C3 / (2 * C1 * C2) + C0 * B1 * C3 / (8 * C1 ^ 2 * C2)) * |Δ| := by ring
        _ ≤ M2 * |Δ| := mul_le_mul_of_nonneg_right (le_max_right _ _) hΔpos.le
  rw [kappaSensitivity_eq r Ω Δ hc0 hb1, kappaSensitivity_zero_eq r Ω hc0 hb1 hC2]
  have hpre0 : 0 ≤ 2 * Real.sqrt r.vIn * C0 * B1 := by positivity
  rw [← mul_sub, abs_mul, abs_of_nonneg hpre0]
  exact (mul_le_mul_of_nonneg_left hcore hpre0).trans_eq (by dsimp [C0, B1, C1, C2, C3, M2]; ring)

/-- Uniform convergence on $[0, \infty)$ of $\kappa(\Omega, \Delta)$ to $\kappa(\Omega, 0)$ as
$\Delta \to 0$. -/
theorem theorem2_uniform_tendsto (r : RydbergReceiver)
    (hc0 : 0 ≤ r.constC0) (hb1 : 0 ≤ coeffB1 r.atomic)
    (hC1 : 0 < coeffC1 r.atomic) (hC2 : 0 < coeffC2 r.atomic) :
    TendstoUniformlyOn (fun Δ Ω ↦ kappaSensitivity r Ω Δ)
      (fun Ω ↦ kappaSensitivity r Ω 0) (𝓝 0) (Ici 0) := by
  rw [Metric.tendstoUniformlyOn_iff]; intro ε hε
  let L := 2 * Real.sqrt r.vIn * r.constC0 * coeffB1 r.atomic *
    max (2 / coeffC2 r.atomic)
      (coeffC3 r.atomic / (2 * coeffC1 r.atomic * coeffC2 r.atomic) +
        r.constC0 * coeffB1 r.atomic * coeffC3 r.atomic /
          (8 * coeffC1 r.atomic ^ 2 * coeffC2 r.atomic))
  have hL : 0 ≤ L := by
    have hC3 : 0 ≤ coeffC3 r.atomic := by rw [coeffC3_def]; positivity
    dsimp [L]; positivity
  filter_upwards [Metric.ball_mem_nhds (0 : ℝ)
    (div_pos hε (by linarith : 0 < L + 1))] with Δ hΔ Ω _
  rw [Metric.mem_ball, Real.dist_eq, sub_zero] at hΔ
  have hlt : L * |Δ| < ε := by
    calc L * |Δ| ≤ (L + 1) * |Δ| := by gcongr; linarith
      _ < (L + 1) * (ε / (L + 1)) := by gcongr
      _ = ε := mul_div_cancel₀ ε (by linarith)
  rw [Real.dist_eq, abs_sub_comm]
  exact (theorem2_uniform_bound r hc0 hb1 hC1 hC2 Ω Δ).trans_lt hlt

/-- Convergence of $\kappa(k_2, \Delta)$ to $\kappa(k_2, 0)$ as $\Delta \to 0$. -/
theorem theorem2_val_tendsto (r : RydbergReceiver)
    (hc0 : 0 ≤ r.constC0) (hb1 : 0 ≤ coeffB1 r.atomic)
    (hC1 : 0 < coeffC1 r.atomic) (hC2 : 0 < coeffC2 r.atomic) :
    Tendsto (fun Δ ↦ kappaSensitivity r (k2Param r) Δ) (𝓝 0)
      (𝓝 (kappaSensitivity r (k2Param r) 0)) := by
  have hunif := Metric.tendstoUniformlyOn_iff.mp (theorem2_uniform_tendsto r hc0 hb1 hC1 hC2)
  rw [Metric.tendsto_nhds]; intro ε hε
  filter_upwards [hunif ε hε] with Δ hΔ
  simpa only [dist_comm] using hΔ (k2Param r) (k2Param_nonneg r)

/-- Asymptotic optimizer localization for Theorem 2: for every $\varepsilon > 0$, eventually as
$\Delta \to 0$, every $\Omega \ge 0$ achieving at least $\kappa(k_2, \Delta)$ satisfies
$|\Omega - k_2| < \varepsilon$. -/
theorem theorem2_opt_localization (r : RydbergReceiver)
    (hv : 0 < r.vIn) (hc0 : 0 < r.constC0) (hb1 : 0 < coeffB1 r.atomic)
    (hC1 : 0 < coeffC1 r.atomic) (hC2 : 0 < coeffC2 r.atomic) :
    ∀ ε > 0, ∀ᶠ Δ in 𝓝 (0 : ℝ), ∀ Ω : ℝ, 0 ≤ Ω →
      kappaSensitivity r (k2Param r) Δ ≤ kappaSensitivity r Ω Δ →
      |Ω - k2Param r| < ε := by
  intro ε hε
  have hk2 : 0 < k2Param r := k2Param_pos r hC1.ne' hC2
  have hk2sq := k2Param_sq r hC1.ne' hC2
  let η := min ε (k2Param r / 2)
  have hloc := unimodal_pow_opt_loc (k := 2) two_ne_zero
    (by positivity : 0 < 2 * Real.sqrt r.vIn * r.constC0 * coeffB1 r.atomic) hk2
    (by rw [hk2sq]; exact zetaKernel_strictMonoOn _ _ hC1 hC2)
    (by rw [hk2sq]; exact zetaKernel_strictAntiOn _ _ hC1 hC2)
    ((theorem2_uniform_tendsto r hc0.le hb1.le hC1 hC2).congr_right fun Ω _ ↦
      kappaSensitivity_zero_eq r Ω hc0.le hb1.le hC2) (η := η)
    (lt_min hε (half_pos hk2)) (lt_of_le_of_lt (min_le_right _ _) (half_lt_self hk2))
  filter_upwards [hloc] with Δ hΔ Ω hΩ hcmp
  exact (hΔ Ω hΩ hcmp).trans_le (min_le_left _ _)

/-- **Theorem 2** (Section V-B & Appendix C): Exact resonant optimality at $\Delta = 0$, uniform
convergence on $[0, \infty)$ as $\Delta \to 0$, value convergence, and asymptotic optimizer
localization. -/
theorem theorem2 (r : RydbergReceiver)
    (hv : 0 < r.vIn) (hc0 : 0 < r.constC0) (hb1 : 0 < coeffB1 r.atomic)
    (hC1 : 0 < coeffC1 r.atomic) (hC2 : 0 < coeffC2 r.atomic) :
    (∀ Ω ≥ 0, Ω ≠ k2Param r → kappaSensitivity r Ω 0 < kappaSensitivity r (k2Param r) 0) ∧
    TendstoUniformlyOn (fun Δ Ω ↦ kappaSensitivity r Ω Δ)
      (fun Ω ↦ kappaSensitivity r Ω 0) (𝓝 0) (Ici 0) ∧
    Tendsto (fun Δ ↦ kappaSensitivity r (k2Param r) Δ) (𝓝 0)
      (𝓝 (kappaSensitivity r (k2Param r) 0)) ∧
    (∀ ε > 0, ∀ᶠ Δ in 𝓝 (0 : ℝ), ∀ Ω ≥ 0,
      kappaSensitivity r (k2Param r) Δ ≤ kappaSensitivity r Ω Δ →
      |Ω - k2Param r| < ε) :=
  ⟨(theorem2_exact_resonant r hv hc0 hb1 hC1 hC2).2,
    theorem2_uniform_tendsto r hc0.le hb1.le hC1 hC2,
    theorem2_val_tendsto r hc0.le hb1.le hC1 hC2,
    theorem2_opt_localization r hv hc0 hb1 hC1 hC2⟩

/-! ### Section V-B, V-C & Appendix D: ITN-Limited and Practical $P$-Trajectory Design -/

/-- Designed ITN-limited $P$-trajectory from eq. `(eq:heuristic)`. -/
noncomputable def itnOptPower (r : RydbergReceiver) (s : LfmLink) (Δ : ℝ) : ℝ :=
  if |Δ| ≤ k2Param r ^ 2 / k1Param r then powerFromRefRabi r s (k2Param r)
  else powerFromRefRabi r s (Real.sqrt (k1Param r * |Δ|))

theorem itnOptPower_def (r : RydbergReceiver) (s : LfmLink) (Δ : ℝ) :
    itnOptPower r s Δ = if |Δ| ≤ k2Param r ^ 2 / k1Param r then powerFromRefRabi r s (k2Param r)
      else powerFromRefRabi r s (Real.sqrt (k1Param r * |Δ|)) := by rfl

/-- Boundary matching at $|\Delta| = k_2^2 / k_1$ from Section V-B. -/
theorem itnOptPower_eq_at_threshold (r : RydbergReceiver) (s : LfmLink) (Δ : ℝ)
    (hk1 : k1Param r ≠ 0) (hΔ : |Δ| = k2Param r ^ 2 / k1Param r) :
    powerFromRefRabi r s (k2Param r) = powerFromRefRabi r s (Real.sqrt (k1Param r * |Δ|)) := by
  rw [show k1Param r * |Δ| = k2Param r ^ 2 by rw [hΔ]; field_simp [hk1],
    Real.sqrt_sq (k2Param_nonneg r)]

theorem itnOptPower_eq_max (r : RydbergReceiver) (s : LfmLink) (Δ : ℝ)
    (hk1 : 0 < k1Param r) : itnOptPower r s Δ =
    powerFromRefRabi r s (max (k2Param r) (Real.sqrt (k1Param r * |Δ|))) := by
  rw [itnOptPower_def]
  have hiff : |Δ| ≤ k2Param r ^ 2 / k1Param r ↔ Real.sqrt (k1Param r * |Δ|) ≤ k2Param r := by
    rw [le_div_iff₀ hk1, mul_comm, Real.sqrt_le_left (k2Param_nonneg r)]
  split_ifs with h
  · rw [max_eq_left (hiff.mp h)]
  · rw [max_eq_right (not_le.mp (hiff.not.mp h)).le]

/-- Continuity of the piecewise ITN-limited trajectory $\Delta \mapsto P_{\rm tx}(\Delta)$. -/
theorem itnOptPower_continuous (r : RydbergReceiver) (s : LfmLink)
    (hC1 : coeffC1 r.atomic ≠ 0) (hC3 : 0 < coeffC3 r.atomic) : Continuous (itnOptPower r s) := by
  rw [show itnOptPower r s = fun Δ ↦
      powerFromRefRabi r s (max (k2Param r) (Real.sqrt (k1Param r * |Δ|))) by
    ext Δ; exact itnOptPower_eq_max r s Δ (k1Param_pos r hC1 hC3)]
  have hpow : Continuous (powerFromRefRabi r s) := by
    rw [show powerFromRefRabi r s = fun Ω ↦ r.hbar ^ 2 * Ω ^ 2 /
        (2 * r.mu34 ^ 2 * s.vacuumImpedance * s.txGainRef * refChannelFading s ^ 2) by
      ext Ω; rw [powerFromRefRabi_def]]
    exact (continuous_const.mul (continuous_pow 2)).div_const _
  exact hpow.comp (continuous_const.max ((continuous_const.mul continuous_abs).sqrt))

/-- Nonnegativity of `itnOptPower`. -/
theorem itnOptPower_nonneg (r : RydbergReceiver) (s : LfmLink) (Δ : ℝ)
    (hZ : 0 ≤ s.vacuumImpedance) (hG : 0 ≤ s.txGainRef) : 0 ≤ itnOptPower r s Δ := by
  rw [itnOptPower_def]; split_ifs <;> · rw [powerFromRefRabi_def]; positivity

/-- Recovering the reference Rabi frequency $\Omega_r$ along `itnOptPower`. -/
theorem refRabiFreq_itnOptPower (r : RydbergReceiver) (s : LfmLink) (Δ : ℝ)
    (hmu : 0 < r.mu34) (hhb : 0 < r.hbar) (hZ : 0 < s.vacuumImpedance)
    (hG : 0 < s.txGainRef) (hh : refChannelFading s ≠ 0)
    (hC1 : coeffC1 r.atomic ≠ 0) (hC3 : 0 < coeffC3 r.atomic) :
    refRabiFreq r s (itnOptPower r s Δ) = max (k2Param r) (Real.sqrt (k1Param r * |Δ|)) := by
  rw [itnOptPower_eq_max r s Δ (k1Param_pos r hC1 hC3)]
  exact refRabiFreq_powerFromRefRabi r s _ (le_max_of_le_left (k2Param_nonneg r))
    hmu hhb hZ hG hh

/-- Discrete sample time $t_s = \frac{s}{S} T$ for $s \in \mathrm{Fin}\,S$ from Section V-C. -/
noncomputable def discreteSampleTime (s : LfmLink) (S : ℕ) (i : Fin S) : ℝ :=
  (i : ℝ) / (S : ℝ) * s.durationT

theorem discreteSampleTime_def (s : LfmLink) (S : ℕ) (i : Fin S) :
    discreteSampleTime s S i = (i : ℝ) / (S : ℝ) * s.durationT := by rfl

/-- Feasible set defined by constraints `(C1)` and `(C2)` in Section V-C. -/
def practicalPowerFeasible (S : ℕ) (Pavg : ℝ) : Set (Fin S → ℝ) :=
  { p | (1 / (S : ℝ)) * (∑ i : Fin S, p i) ≤ Pavg ∧ ∀ i : Fin S, 0 ≤ p i }

theorem practicalPowerFeasible_def (S : ℕ) (Pavg : ℝ) : practicalPowerFeasible S Pavg =
    { p | (1 / (S : ℝ)) * (∑ i : Fin S, p i) ≤ Pavg ∧ ∀ i : Fin S, 0 ≤ p i } := by rfl

/-- Convexity of the feasible set `(C1)` & `(C2)`. -/
theorem practicalPowerFeasible_convex (S : ℕ) (Pavg : ℝ) :
    Convex ℝ (practicalPowerFeasible S Pavg) := by
  intro p hp q hq a b ha hb hab
  rw [practicalPowerFeasible_def] at hp hq ⊢
  refine ⟨?_, fun i ↦ add_nonneg (mul_nonneg ha (hp.2 i)) (mul_nonneg hb (hq.2 i))⟩
  have hsum : (∑ i : Fin S, (a • p + b • q) i) =
      a * (∑ i : Fin S, p i) + b * (∑ i : Fin S, q i) := by
    simp only [Pi.add_apply, Pi.smul_apply, smul_eq_mul, Finset.sum_add_distrib, ← Finset.mul_sum]
  calc (1 / (S : ℝ)) * (∑ i : Fin S, (a • p + b • q) i)
      = a * ((1 / (S : ℝ)) * ∑ i : Fin S, p i) + b * ((1 / (S : ℝ)) * ∑ i : Fin S, q i) := by
        rw [hsum]; ring
    _ ≤ a * Pavg + b * Pavg :=
        add_le_add (mul_le_mul_of_nonneg_left hp.1 ha) (mul_le_mul_of_nonneg_left hq.1 hb)
    _ = Pavg := by rw [← add_mul, hab, one_mul]

/-- Nonemptiness of the feasible set whenever $0 \le P_{\rm avg}$. -/
theorem practicalPowerFeasible_nonempty (S : ℕ) {Pavg : ℝ} (hP : 0 ≤ Pavg) :
    (practicalPowerFeasible S Pavg).Nonempty :=
  ⟨0, by rw [practicalPowerFeasible_def]; exact ⟨by simp [hP], fun _ ↦ le_rfl⟩⟩

/-- Closedness of the feasible set `(C1)` & `(C2)`. -/
theorem practicalPowerFeasible_isClosed (S : ℕ) (Pavg : ℝ) :
    IsClosed (practicalPowerFeasible S Pavg) := by
  rw [show practicalPowerFeasible S Pavg =
      (fun p : Fin S → ℝ ↦ (1 / (S : ℝ)) * ∑ i : Fin S, p i) ⁻¹' Iic Pavg ∩
        ⋂ i : Fin S, (fun p : Fin S → ℝ ↦ p i) ⁻¹' Ici 0 by
    ext p; simp [practicalPowerFeasible_def]]
  exact (isClosed_Iic.preimage (continuous_const.mul
    (continuous_finsetSum _ fun i _ ↦ continuous_apply i))).inter
    (isClosed_iInter fun i ↦ isClosed_Ici.preimage (continuous_apply i))

/-- Compactness of the feasible set `(C1)` & `(C2)`. -/
theorem practicalPowerFeasible_isCompact (S : ℕ) (Pavg : ℝ) :
    IsCompact (practicalPowerFeasible S Pavg) := by
  refine (isCompact_univ_pi fun _ ↦
      isCompact_Icc (a := (0 : ℝ)) (b := (S : ℝ) * Pavg)).of_isClosed_subset
    (practicalPowerFeasible_isClosed S Pavg) fun p hp i _ ↦ ?_
  rw [practicalPowerFeasible_def] at hp
  have h1 := hp.1
  rw [one_div, inv_mul_le_iff₀ (Nat.cast_pos.mpr (Fin.pos i))] at h1
  exact ⟨hp.2 i, (Finset.single_le_sum (fun j _ ↦ hp.2 j) (Finset.mem_univ i)).trans (by linarith)⟩

/-- Average squared normalized gain objective $\frac{1}{S}\sum_{s=1}^S \varrho^2(t_s)$ from
eq. `(eq:apc)`. -/
noncomputable def avgSquaredGain (r : RydbergReceiver) (s : LfmLink)
    (τ' : ℝ) (S : ℕ) (p : Fin S → ℝ) : ℝ :=
  (1 / (S : ℝ)) * ∑ i : Fin S, normalizedGain r s (p i) (refRabiFreq r s (p i))
    (selfHetInstDetuning s τ' (discreteSampleTime s S i)) ^ 2

theorem avgSquaredGain_def (r : RydbergReceiver) (s : LfmLink)
    (τ' : ℝ) (S : ℕ) (p : Fin S → ℝ) : avgSquaredGain r s τ' S p =
    (1 / (S : ℝ)) * ∑ i : Fin S, normalizedGain r s (p i) (refRabiFreq r s (p i))
      (selfHetInstDetuning s τ' (discreteSampleTime s S i)) ^ 2 := by rfl

private lemma continuous_readoutExponent_fix (r : RydbergReceiver) (Δ : ℝ)
    (hC2 : 0 < coeffC2 r.atomic) (hC3 : 0 < coeffC3 r.atomic) :
    Continuous (fun Ω ↦ readoutExponent r Ω Δ) := by
  have hC1 : 0 ≤ coeffC1 r.atomic := by rw [coeffC1_def]; positivity
  by_cases hΔ : Δ = 0
  · subst hΔ
    have h0 : (fun Ω ↦ readoutExponent r Ω 0) = fun Ω ↦ coeffB1 r.atomic * r.constC0 * Ω ^ 2 /
        (coeffC1 r.atomic * Ω ^ 2 + coeffC2 r.atomic) := by
      ext Ω; rw [readoutExponent_def]
      by_cases hΩ : Ω = 0
      · subst hΩ; simp
      · have hΩ2 : Ω ^ 2 ≠ 0 := pow_ne_zero 2 hΩ
        have hden : coeffC1 r.atomic * Ω ^ 2 + coeffC2 r.atomic ≠ 0 := by
          linarith [mul_nonneg hC1 (sq_nonneg Ω)]
        rw [show Ω ^ 4 = (Ω ^ 2) ^ 2 by ring]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
        field_simp [hΩ2, hden]
    rw [h0]; exact Continuous.div (continuous_const.mul (continuous_pow 2))
      ((continuous_const.mul (continuous_pow 2)).add continuous_const)
      fun Ω ↦ by linarith [mul_nonneg hC1 (sq_nonneg Ω)]
  · rw [show (fun Ω ↦ readoutExponent r Ω Δ) = fun Ω ↦ coeffB1 r.atomic * r.constC0 * Ω ^ 4 /
        (coeffC1 r.atomic * Ω ^ 4 + coeffC2 r.atomic * Ω ^ 2 + coeffC3 r.atomic * Δ ^ 2) by
      ext Ω; rw [readoutExponent_def]]
    refine Continuous.div (continuous_const.mul (continuous_pow 4))
      (((continuous_const.mul (continuous_pow 4)).add
        (continuous_const.mul (continuous_pow 2))).add continuous_const) fun Ω ↦ ?_
    have : 0 < coeffC3 r.atomic * Δ ^ 2 := mul_pos hC3 (sq_pos_of_ne_zero hΔ)
    linarith [show 0 ≤ coeffC1 r.atomic * Ω ^ 4 by positivity,
      show 0 ≤ coeffC2 r.atomic * Ω ^ 2 by positivity]

private lemma continuous_upsilonGain_fix (r : RydbergReceiver) (Δ : ℝ)
    (hC2 : 0 < coeffC2 r.atomic) (hC3 : 0 < coeffC3 r.atomic) :
    Continuous (fun Ω ↦ upsilonGain r Ω Δ) := by
  have hC1 : 0 ≤ coeffC1 r.atomic := by rw [coeffC1_def]; positivity
  have hexp : Continuous (fun Ω ↦ Real.exp (-readoutExponent r Ω Δ)) :=
    Real.continuous_exp.comp (continuous_readoutExponent_fix r Δ hC2 hC3).neg
  by_cases hΔ : Δ = 0
  · subst hΔ
    rw [show (fun Ω ↦ upsilonGain r Ω 0) = fun Ω ↦
        -2 * r.vIn * coeffB1 r.atomic * r.constC0 * Real.exp (-readoutExponent r Ω 0) *
          (coeffC2 r.atomic * Ω) / (coeffC1 r.atomic * Ω ^ 2 + coeffC2 r.atomic) ^ 2 by
      ext Ω; rw [upsilonGain_def]
      by_cases hΩ : Ω = 0
      · subst hΩ; simp
      · have hΩ2 : Ω ^ 2 ≠ 0 := pow_ne_zero 2 hΩ
        have hden : coeffC1 r.atomic * Ω ^ 2 + coeffC2 r.atomic ≠ 0 := by
          linarith [mul_nonneg hC1 (sq_nonneg Ω)]
        rw [show Ω ^ 4 = (Ω ^ 2) ^ 2 by ring, show Ω ^ 3 = Ω * Ω ^ 2 by ring]
        simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, mul_zero, add_zero]
        field_simp [hΩ2, hden]]
    exact Continuous.div ((continuous_const.mul hexp).mul (continuous_const.mul continuous_id))
      (((continuous_const.mul (continuous_pow 2)).add continuous_const).pow 2) fun Ω ↦
        pow_ne_zero 2 (by linarith [mul_nonneg hC1 (sq_nonneg Ω)])
  · rw [show (fun Ω ↦ upsilonGain r Ω Δ) = fun Ω ↦
        -2 * r.vIn * coeffB1 r.atomic * r.constC0 * Real.exp (-readoutExponent r Ω Δ) *
          (Ω ^ 3 * (coeffC2 r.atomic * Ω ^ 2 + 2 * coeffC3 r.atomic * Δ ^ 2)) /
          (coeffC1 r.atomic * Ω ^ 4 + coeffC2 r.atomic * Ω ^ 2 +
            coeffC3 r.atomic * Δ ^ 2) ^ 2 by ext Ω; rw [upsilonGain_def]]
    refine Continuous.div ((continuous_const.mul hexp).mul ((continuous_pow 3).mul
        ((continuous_const.mul (continuous_pow 2)).add continuous_const)))
      ((((continuous_const.mul (continuous_pow 4)).add
        (continuous_const.mul (continuous_pow 2))).add continuous_const).pow 2) fun Ω ↦ ?_
    have : 0 < coeffC3 r.atomic * Δ ^ 2 := mul_pos hC3 (sq_pos_of_ne_zero hΔ)
    have hpos : 0 < coeffC1 r.atomic * Ω ^ 4 + coeffC2 r.atomic * Ω ^ 2 +
        coeffC3 r.atomic * Δ ^ 2 := by
      linarith [show 0 ≤ coeffC1 r.atomic * Ω ^ 4 by positivity,
        show 0 ≤ coeffC2 r.atomic * Ω ^ 2 by positivity]
    exact pow_ne_zero 2 hpos.ne'

/-- Continuity of the practical objective `avgSquaredGain` on $\mathbb{R}^S$. -/
theorem continuous_avgSquaredGain (r : RydbergReceiver) (s : LfmLink)
    (τ' : ℝ) (S : ℕ) (hv : 0 < r.vIn) (hhb : r.hbar ≠ 0) (hq : 0 < r.chargeQ)
    (hR : 0 < r.loadImpedance) (hetn : 0 ≤ r.etnFieldSq)
    (hC2 : 0 < coeffC2 r.atomic) (hC3 : 0 < coeffC3 r.atomic) :
    Continuous (avgSquaredGain r s τ' S) := by
  rw [show avgSquaredGain r s τ' S = fun p ↦ (1 / (S : ℝ)) * ∑ i : Fin S,
      normalizedGain r s (p i) (refRabiFreq r s (p i))
        (selfHetInstDetuning s τ' (discreteSampleTime s S i)) ^ 2 by ext p; rw [avgSquaredGain_def]]
  refine continuous_const.mul (continuous_finsetSum _ fun i _ ↦ ?_)
  let Δi := selfHetInstDetuning s τ' (discreteSampleTime s S i)
  have hpi : Continuous (fun Ω ↦ piReadout r Ω Δi) := by
    rw [show (fun Ω ↦ piReadout r Ω Δi) = fun Ω ↦ r.vIn * Real.exp (-readoutExponent r Ω Δi) by
      ext Ω; rw [piReadout_def]]
    exact continuous_const.mul
      (Real.continuous_exp.comp (continuous_readoutExponent_fix r Δi hC2 hC3).neg)
  have hups := continuous_upsilonGain_fix r Δi hC2 hC3
  have href : Continuous (refRabiFreq r s) := by
    rw [show refRabiFreq r s = fun P ↦ (r.mu34 / r.hbar) *
        Real.sqrt (2 * s.vacuumImpedance * P * s.txGainRef * refChannelFading s ^ 2) by
      ext P; rw [refRabiFreq_def, refFieldAmp_def]]
    exact continuous_const.mul
      ((((continuous_const.mul continuous_id).mul continuous_const).mul continuous_const).sqrt)
  have hnoise : Continuous (fun Ω ↦ totalNoiseSpectralDensity r Ω Δi) := by
    rw [show (fun Ω ↦ totalNoiseSpectralDensity r Ω Δi) = fun Ω ↦
        (r.mu34 / r.hbar) ^ 2 * upsilonGain r Ω Δi ^ 2 * r.etnFieldSq +
          r.chargeQ * r.loadImpedance * piReadout r Ω Δi by
      ext Ω; rw [totalNoiseSpectralDensity_def, etnSpectralDensity_def, itnSpectralDensity_def]]
    exact ((continuous_const.mul (hups.pow 2)).mul continuous_const).add (continuous_const.mul hpi)
  have hnorm : Continuous (fun P ↦ normalizedGain r s P (refRabiFreq r s P) Δi) := by
    rw [show (fun P ↦ normalizedGain r s P (refRabiFreq r s P) Δi) = fun P ↦
        r.mu34 * upsilonGain r (refRabiFreq r s P) Δi *
          Real.sqrt (2 * s.vacuumImpedance * P * s.txGainTarget) /
          (r.hbar * Real.sqrt (totalNoiseSpectralDensity r (refRabiFreq r s P) Δi)) by
      ext P; rw [normalizedGain_def]]
    refine Continuous.div ((continuous_const.mul (hups.comp href)).mul
        (((continuous_const.mul continuous_id).mul continuous_const).sqrt))
      (continuous_const.mul ((hnoise.comp href).sqrt)) fun P ↦ ?_
    have hpos : 0 < totalNoiseSpectralDensity r (refRabiFreq r s P) Δi := by
      rw [totalNoiseSpectralDensity_def, etnSpectralDensity_def, itnSpectralDensity_def]
      have hp := piReadout_pos r hv (refRabiFreq r s P) Δi; positivity
    exact mul_ne_zero hhb (Real.sqrt_pos.mpr hpos).ne'
  exact (hnorm.comp (continuous_apply i)).pow 2

/-- Existence of a global maximizer for problem `(eq:apc)` on the feasible set `(C1)` & `(C2)`. -/
theorem exists_isMaxOn_avgSquaredGain (r : RydbergReceiver) (s : LfmLink)
    (τ' Pavg : ℝ) (S : ℕ) (hP : 0 ≤ Pavg)
    (hv : 0 < r.vIn) (hhb : r.hbar ≠ 0) (hq : 0 < r.chargeQ)
    (hR : 0 < r.loadImpedance) (hetn : 0 ≤ r.etnFieldSq)
    (hC2 : 0 < coeffC2 r.atomic) (hC3 : 0 < coeffC3 r.atomic) :
    ∃ p ∈ practicalPowerFeasible S Pavg,
      IsMaxOn (avgSquaredGain r s τ' S) (practicalPowerFeasible S Pavg) p :=
  (practicalPowerFeasible_isCompact S Pavg).exists_isMaxOn
    (practicalPowerFeasible_nonempty S hP)
    (continuous_avgSquaredGain r s τ' S hv hhb hq hR hetn hC2 hC3).continuousOn

/-- Average-power penalty $f(\mathbf{p}) = (\sum_{s=1}^S p_s - S P_{\rm avg})^+$ from
Appendix D. -/
def pdsAvgPenalty (S : ℕ) (Pavg : ℝ) (p : Fin S → ℝ) : ℝ :=
  max (∑ i : Fin S, p i - (S : ℝ) * Pavg) 0

theorem pdsAvgPenalty_def (S : ℕ) (Pavg : ℝ) (p : Fin S → ℝ) :
    pdsAvgPenalty S Pavg p = max (∑ i : Fin S, p i - (S : ℝ) * Pavg) 0 := by rfl

/-- Nonnegativity penalty component $h_s(\mathbf{p}) = (-p_s)^+$ from Appendix D. -/
def pdsNonnegPenalty {S : ℕ} (p : Fin S → ℝ) (i : Fin S) : ℝ := max (-p i) 0

theorem pdsNonnegPenalty_def {S : ℕ} (p : Fin S → ℝ) (i : Fin S) :
    pdsNonnegPenalty p i = max (-p i) 0 := by rfl

theorem mem_practicalPowerFeasible_iff_penalty_zero {S : ℕ} (hS : 0 < S) {Pavg : ℝ}
    (p : Fin S → ℝ) : p ∈ practicalPowerFeasible S Pavg ↔
      pdsAvgPenalty S Pavg p = 0 ∧ ∀ i : Fin S, pdsNonnegPenalty p i = 0 := by
  have hSpos : (0 : ℝ) < S := Nat.cast_pos.mpr hS
  rw [practicalPowerFeasible_def, pdsAvgPenalty_def]
  simp only [pdsNonnegPenalty_def, max_eq_right_iff, sub_nonpos, neg_nonpos]
  exact ⟨fun ⟨h1, h2⟩ ↦ ⟨by rw [one_div, inv_mul_le_iff₀ hSpos] at h1; linarith, h2⟩,
    fun ⟨h1, h2⟩ ↦ ⟨by rw [one_div, inv_mul_le_iff₀ hSpos]; linarith, h2⟩⟩

/-- Augmented Lagrangian $\mathcal{L}(\mathbf{p}, \upsilon, \boldsymbol{\nu})$ from eq. `(1815)`
in Appendix D. -/
noncomputable def pdsAugmentedLagrangian (r : RydbergReceiver) (s : LfmLink)
    (τ' Pavg β : ℝ) {S : ℕ} (p : Fin S → ℝ) (υ : ℝ) (ν : Fin S → ℝ) : ℝ :=
  -avgSquaredGain r s τ' S p + υ * pdsAvgPenalty S Pavg p +
    (∑ i : Fin S, ν i * pdsNonnegPenalty p i) +
    β * (pdsAvgPenalty S Pavg p ^ 2 + ∑ i : Fin S, pdsNonnegPenalty p i ^ 2)

theorem pdsAugmentedLagrangian_def (r : RydbergReceiver) (s : LfmLink)
    (τ' Pavg β : ℝ) {S : ℕ} (p : Fin S → ℝ) (υ : ℝ) (ν : Fin S → ℝ) :
    pdsAugmentedLagrangian r s τ' Pavg β p υ ν =
      -avgSquaredGain r s τ' S p + υ * pdsAvgPenalty S Pavg p +
        (∑ i : Fin S, ν i * pdsNonnegPenalty p i) +
        β * (pdsAvgPenalty S Pavg p ^ 2 + ∑ i : Fin S, pdsNonnegPenalty p i ^ 2) := by rfl

theorem pdsAugmentedLagrangian_eq_neg_avgSquaredGain_of_mem (r : RydbergReceiver)
    (s : LfmLink) (τ' Pavg β : ℝ) {S : ℕ} (hS : 0 < S) {p : Fin S → ℝ}
    (hp : p ∈ practicalPowerFeasible S Pavg) (υ : ℝ) (ν : Fin S → ℝ) :
    pdsAugmentedLagrangian r s τ' Pavg β p υ ν = -avgSquaredGain r s τ' S p := by
  obtain ⟨hf, hh⟩ := (mem_practicalPowerFeasible_iff_penalty_zero hS p).mp hp
  rw [pdsAugmentedLagrangian_def, hf]; simp [hh]

/-- Single PDS iteration update step from eqs. `(1833)–(1852)` in Appendix D. -/
noncomputable def pdsUpdateStep (r : RydbergReceiver) (s : LfmLink)
    (τ' Pavg β stepLen : ℝ) (S : ℕ) (st : PdsIterate S) : PdsIterate S where
  power := fun j ↦ st.power j - stepLen * deriv (fun t ↦ pdsAugmentedLagrangian r s τ' Pavg β
    (Function.update st.power j t) st.upsilon st.nu) (st.power j)
  upsilon := st.upsilon + stepLen *
    deriv (fun u ↦ pdsAugmentedLagrangian r s τ' Pavg β st.power u st.nu) st.upsilon
  nu := fun j ↦ st.nu j + stepLen * deriv (fun w ↦ pdsAugmentedLagrangian r s τ' Pavg β
    st.power st.upsilon (Function.update st.nu j w)) (st.nu j)

theorem pdsUpdateStep_def (r : RydbergReceiver) (s : LfmLink)
    (τ' Pavg β stepLen : ℝ) (S : ℕ) (st : PdsIterate S) :
    pdsUpdateStep r s τ' Pavg β stepLen S st =
      { power := fun j ↦ st.power j - stepLen * deriv (fun t ↦ pdsAugmentedLagrangian r s τ'
          Pavg β (Function.update st.power j t) st.upsilon st.nu) (st.power j),
        upsilon := st.upsilon + stepLen *
          deriv (fun u ↦ pdsAugmentedLagrangian r s τ' Pavg β st.power u st.nu) st.upsilon,
        nu := fun j ↦ st.nu j + stepLen * deriv (fun w ↦ pdsAugmentedLagrangian r s τ' Pavg β
          st.power st.upsilon (Function.update st.nu j w)) (st.nu j) } := by rfl

/-- Exact partial derivative $\partial \mathcal{L} / \partial \upsilon = f(\mathbf{p})$. -/
theorem hasDerivAt_pdsAugmentedLagrangian_upsilon (r : RydbergReceiver)
    (s : LfmLink) (τ' Pavg β : ℝ) {S : ℕ} (p : Fin S → ℝ) (υ : ℝ) (ν : Fin S → ℝ) :
    HasDerivAt (fun u ↦ pdsAugmentedLagrangian r s τ' Pavg β p u ν)
      (pdsAvgPenalty S Pavg p) υ := by
  have h1 := ((hasDerivAt_id υ).mul_const (pdsAvgPenalty S Pavg p)).add_const
    (-avgSquaredGain r s τ' S p + (∑ i : Fin S, ν i * pdsNonnegPenalty p i) +
      β * (pdsAvgPenalty S Pavg p ^ 2 + ∑ i : Fin S, pdsNonnegPenalty p i ^ 2))
  rw [one_mul] at h1
  exact h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun u ↦ by
    dsimp only; rw [pdsAugmentedLagrangian_def]; dsimp; ring)

/-- Exact coordinate partial derivative
$\partial \mathcal{L} / \partial \nu_j = h_j(\mathbf{p})$. -/
theorem hasDerivAt_pdsAugmentedLagrangian_nu (r : RydbergReceiver)
    (s : LfmLink) (τ' Pavg β : ℝ) {S : ℕ} (p : Fin S → ℝ) (υ : ℝ) (ν : Fin S → ℝ)
    (j : Fin S) :
    HasDerivAt (fun w ↦ pdsAugmentedLagrangian r s τ' Pavg β p υ (Function.update ν j w))
      (pdsNonnegPenalty p j) (ν j) := by
  have h1 := ((hasDerivAt_id (ν j)).mul_const (pdsNonnegPenalty p j)).add_const
    (-avgSquaredGain r s τ' S p + υ * pdsAvgPenalty S Pavg p +
      (∑ i ∈ Finset.univ.erase j, ν i * pdsNonnegPenalty p i) +
      β * (pdsAvgPenalty S Pavg p ^ 2 + ∑ i : Fin S, pdsNonnegPenalty p i ^ 2))
  rw [one_mul] at h1
  refine h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun w ↦ ?_)
  dsimp only
  rw [pdsAugmentedLagrangian_def, ← Finset.add_sum_erase Finset.univ
      (fun i ↦ Function.update ν j w i * pdsNonnegPenalty p i) (Finset.mem_univ j),
    Function.update_self,
    Finset.sum_congr rfl fun i hi ↦ by rw [Function.update_of_ne (Finset.ne_of_mem_erase hi)]]
  dsimp; ring

/-- Exact Fréchet derivative $\partial \mathcal{L} / \partial \boldsymbol{\nu}$ as the linear
functional $\delta\boldsymbol{\nu} \mapsto \sum_i \delta\nu_i h_i(\mathbf{p})$. -/
theorem hasFDerivAt_pdsAugmentedLagrangian_nu (r : RydbergReceiver)
    (s : LfmLink) (τ' Pavg β : ℝ) {S : ℕ} (p : Fin S → ℝ) (υ : ℝ) (ν : Fin S → ℝ) :
    HasFDerivAt (fun w ↦ pdsAugmentedLagrangian r s τ' Pavg β p υ w)
      (∑ i : Fin S, (pdsNonnegPenalty p i) •
        ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin S ↦ ℝ) i) ν := by
  let L : (Fin S → ℝ) →L[ℝ] ℝ := ∑ i : Fin S, (pdsNonnegPenalty p i) •
    ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin S ↦ ℝ) i
  have hL : HasFDerivAt (fun w : Fin S → ℝ ↦ ∑ i : Fin S, w i * pdsNonnegPenalty p i) L ν := by
    convert L.hasFDerivAt (x := ν) using 1
    ext w; simp [L, sum_apply, smul_apply, smul_eq_mul, mul_comm]
  rw [show (fun w ↦ pdsAugmentedLagrangian r s τ' Pavg β p υ w) =
      fun w ↦ (∑ i : Fin S, w i * pdsNonnegPenalty p i) +
        (-avgSquaredGain r s τ' S p + υ * pdsAvgPenalty S Pavg p +
        β * (pdsAvgPenalty S Pavg p ^ 2 + ∑ i : Fin S, pdsNonnegPenalty p i ^ 2)) by
    ext w; rw [pdsAugmentedLagrangian_def]; ring]
  exact hL.add_const _

/-- Simplified multiplier update formula for $\upsilon$ in `pdsUpdateStep`. -/
theorem pdsUpdateStep_upsilon_eq (r : RydbergReceiver) (s : LfmLink)
    (τ' Pavg β stepLen : ℝ) (S : ℕ) (st : PdsIterate S) :
    (pdsUpdateStep r s τ' Pavg β stepLen S st).upsilon =
      st.upsilon + stepLen * pdsAvgPenalty S Pavg st.power := by
  rw [pdsUpdateStep_def]; dsimp only
  rw [(hasDerivAt_pdsAugmentedLagrangian_upsilon r s τ' Pavg β st.power st.upsilon st.nu).deriv]

/-- Simplified multiplier update formula for $\nu_j$ in `pdsUpdateStep`. -/
theorem pdsUpdateStep_nu_eq (r : RydbergReceiver) (s : LfmLink)
    (τ' Pavg β stepLen : ℝ) (S : ℕ) (st : PdsIterate S) (j : Fin S) :
    (pdsUpdateStep r s τ' Pavg β stepLen S st).nu j =
      st.nu j + stepLen * pdsNonnegPenalty st.power j := by
  rw [pdsUpdateStep_def]; dsimp only
  rw [(hasDerivAt_pdsAugmentedLagrangian_nu r s τ' Pavg β st.power st.upsilon st.nu j).deriv]

/-- Exact everywhere differentiability of $(x^+)^2$:
$\frac{\mathrm{d}}{\mathrm{d}x}(x^+)^2 = 2 x^+$. -/
theorem hasDerivAt_sq_posPart (x : ℝ) :
    HasDerivAt (fun t : ℝ ↦ (max t 0) ^ 2) (2 * max x 0) x := by
  rcases lt_trichotomy x 0 with hx | rfl | hx
  · rw [max_eq_right hx.le, mul_zero]
    exact (hasDerivAt_const x (0 : ℝ)).congr_of_eventuallyEq
      (by filter_upwards [Iio_mem_nhds hx] with t ht; simp [max_eq_right ht.le])
  · rw [max_self, mul_zero, hasDerivAt_iff_tendsto_slope]
    refine squeeze_zero_norm (a := fun y : ℝ ↦ |y|) (fun y ↦ ?_)
      (by simpa [abs_zero] using (continuous_abs.tendsto (0 : ℝ)).mono_left nhdsWithin_le_nhds)
    by_cases hy : y = 0
    · simp [hy]
    rw [slope_def_field, Real.norm_eq_abs, max_self, sub_zero, zero_pow two_ne_zero, sub_zero,
      abs_div, abs_of_nonneg (sq_nonneg _)]
    have hm2 : (max y 0) ^ 2 ≤ |y| ^ 2 :=
      pow_le_pow_left₀ (le_max_right y 0) (max_le (le_abs_self y) (abs_nonneg y)) 2
    exact (div_le_div_of_nonneg_right hm2 (abs_nonneg y)).trans_eq
      (by rw [sq, mul_div_cancel_right₀ _ (abs_ne_zero.mpr hy)])
  · rw [max_eq_left hx.le]
    exact (by simpa using hasDerivAt_pow 2 x : HasDerivAt (fun t : ℝ ↦ t ^ 2) (2 * x) x)
      |>.congr_of_eventuallyEq
      (by filter_upwards [Ioi_mem_nhds hx] with t ht; rw [max_eq_left ht.le])

/-- Coordinate partial derivative of the squared average-power penalty $f(\mathbf{p})^2$. -/
theorem hasDerivAt_pdsAvgPenalty_sq_coord (S : ℕ) (Pavg : ℝ) (p : Fin S → ℝ) (j : Fin S) :
    HasDerivAt (fun t ↦ pdsAvgPenalty S Pavg (Function.update p j t) ^ 2)
      (2 * pdsAvgPenalty S Pavg p) (p j) := by
  let c := (∑ i ∈ Finset.univ.erase j, p i) - (S : ℝ) * Pavg
  have hsum : ∀ t : ℝ, ∑ i : Fin S, Function.update p j t i - (S : ℝ) * Pavg = t + c := fun t ↦ by
    rw [← Finset.add_sum_erase Finset.univ (fun i ↦ Function.update p j t i) (Finset.mem_univ j),
      Function.update_self,
      Finset.sum_congr rfl fun i hi ↦ Function.update_of_ne (Finset.ne_of_mem_erase hi) t p]
    dsimp [c]; ring
  have h1 := (hasDerivAt_sq_posPart (p j + c)).comp (p j) ((hasDerivAt_id (p j)).add_const c)
  rw [mul_one] at h1
  refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by
    rw [pdsAvgPenalty_def, hsum t]; rfl)).congr_deriv ?_
  rw [pdsAvgPenalty_def, show ∑ i : Fin S, p i - (S : ℝ) * Pavg = p j + c by
    simpa [Function.update_eq_self] using hsum (p j)]

/-- Coordinate partial derivative of the squared nonnegativity penalty
$\sum_i h_i(\mathbf{p})^2$. -/
theorem hasDerivAt_pdsNonnegPenalty_sq_coord {S : ℕ} (p : Fin S → ℝ) (j : Fin S) :
    HasDerivAt (fun t ↦ ∑ i : Fin S, pdsNonnegPenalty (Function.update p j t) i ^ 2)
      (-2 * pdsNonnegPenalty p j) (p j) := by
  have h1 := ((hasDerivAt_sq_posPart (-p j)).comp (p j) (hasDerivAt_id (p j)).neg).add_const
    (∑ i ∈ Finset.univ.erase j, pdsNonnegPenalty p i ^ 2)
  refine (h1.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ ?_)).congr_deriv ?_
  · dsimp only [Function.comp_def, id_eq]
    rw [← Finset.add_sum_erase Finset.univ
        (fun i ↦ pdsNonnegPenalty (Function.update p j t) i ^ 2) (Finset.mem_univ j),
      pdsNonnegPenalty_def, Function.update_self]
    congr 1
    exact Finset.sum_congr rfl fun i hi ↦ by
      rw [pdsNonnegPenalty_def, pdsNonnegPenalty_def,
        Function.update_of_ne (Finset.ne_of_mem_erase hi)]
  · rw [pdsNonnegPenalty_def]; ring

end Papers.arxiv_2504_21234
