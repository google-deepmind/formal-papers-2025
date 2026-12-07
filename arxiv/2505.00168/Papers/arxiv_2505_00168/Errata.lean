module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Loïck Degorre, Emmanuel Delaleau, Cédric
   Join, Michel Fliess, "Guidance and Control of Unmanned Surface Vehicles via HEOL",
   arXiv:2505.00168 (v1), https://arxiv.org/abs/2505.00168. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_00168.BrunovskyForm
public import Papers.arxiv_2505_00168.Flatness
public import Papers.arxiv_2505_00168.HEOLController
public import PaperLib.Optimization.ModelFreeControl.SecondOrder

import Mathlib.Analysis.Calculus.Deriv.Basic
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Counterexamples and Repaired Formulations for Compiled-TeX Discrepancies (`arXiv:2505.00168v1`)

This module provides compiling, counterexamples (under standard Lean axioms) and sharp repairs for
the three
compiled algebraic typos in `2025-ifac-flat-mfc-usv.tex`
(`arXiv:2505.00168v1`) documented in `README.md#formalization-notes`:

1. **Tracking-error definition and signs (`Section 4.2`, lines 513–524)**:
   - The displayed line `e_x = w_x^* - w_x`, `e_y = w_y^* - w_x` conflates position error
     `e_\zeta = \zeta^* - \zeta` with virtual control increment `w_\zeta^* - w_\zeta`, and uses
     `w_x` in the `e_y` expression.
   - Furthermore, under `w_\zeta = w_\zeta^* - \Delta w_\zeta` and `\ddot{\zeta} = w_\zeta`,
     `\ddot{e}_\zeta = \ddot{\zeta}^* - \ddot{\zeta} = \Delta w_\zeta`, whereas substituting
     `w_\zeta = \ddot{\zeta}^* + K_d \dot{e}_\zeta + K_p e_\zeta - \widehat{F}_\zeta` directly
     gives `\ddot{e}_\zeta + K_d \dot{e}_\zeta + K_p e_\zeta = \widehat{F}_\zeta - F_\zeta`
     (hence the sign of `\widehat{F}_\zeta` in `eq:ipd` / the displayed `(w_x, w_y)` equations
     flips between `-\widehat{F}` and `+\widehat{F}` depending on the sign convention of `F` in
     the homeostat `\ddot{e}_\zeta = F_\zeta + \Delta w_\zeta`).
2. **Algebraic disturbance estimator kernel (`Section 4.2`, `eq:estimat`, line 538)**:
   - The printed integrand writes `(T - \sigma^2) - 4(T - \sigma)\sigma + \sigma^2` instead of
     `(T - \sigma)^2 - 4(T - \sigma)\sigma + \sigma^2` and adds the control term with `+`
     instead of `-` (for the homeostat `\ddot{e}_\zeta = F_\zeta + \Delta w_\zeta`), which
     neither annihilates constant/linear trajectories nor cancels `\Delta w_\zeta`.
3. **Axis-swapped damping terms in reconstructed thruster commands (`Section 4.2`,
   `eq:reconstruct_final`, lines 607–608)**:
   - The printed expressions write `(w_y + \beta \dot{x}^*) / (w_x + \beta \dot{y}^*)` and
     `(w_x + \beta \dot{x}^*) \cos\psi + (w_y + \beta \dot{y}^*) \sin\psi`, swapping `\dot{x}^*`
     and `\dot{y}^*` relative to `(w_x + \beta v_x, w_y + \beta v_y)` in `eq:reconstruct`.

All results are proved under standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2505_00168

open MeasureTheory Set

/-! ### 1. Algebraic Estimator Kernel & Control Sign Discrepancy (`eq:estimat`) -/

/-- Literal printed integrand weight `(T - \sigma^2) - 4(T - \sigma)\sigma + \sigma^2` from
`eq:estimat` in Section 4.2 (line 538 of `2025-ifac-flat-mfc-usv.tex`). -/
def literalPrintedEstWeight (T σ : ℝ) : ℝ :=
  (T - σ ^ 2) - 4 * (T - σ) * σ + σ ^ 2

/-- Definitional equality for `literalPrintedEstWeight`. -/
theorem literalPrintedEstWeight_def :
    literalPrintedEstWeight = fun T σ ↦ (T - σ ^ 2) - 4 * (T - σ) * σ + σ ^ 2 := by
  rfl

/-- Evaluation formula for `literalPrintedEstWeight`. -/
@[simp]
theorem literalPrintedEstWeight_apply (T σ : ℝ) :
    literalPrintedEstWeight T σ = (T - σ ^ 2) - 4 * (T - σ) * σ + σ ^ 2 := by
  rfl

/-- Literal printed algebraic estimator from `eq:estimat` (Section 4.2, lines 537–539 of
`2025-ifac-flat-mfc-usv.tex`), with `(T - \sigma^2)` in the state weight and `+` before the
control term. -/
noncomputable def literalPrintedAlgebraicEst (T : ℝ) (e Δw : ℝ → ℝ) (t : ℝ) : ℝ :=
  (60 / T ^ 5) * ∫ σ in (0 : ℝ)..T,
    (literalPrintedEstWeight T σ * e (σ + t - T) +
      (1 / 2 : ℝ) * (T - σ) ^ 2 * σ ^ 2 * Δw (σ + t - T))

/-- Definitional equality for `literalPrintedAlgebraicEst`. -/
theorem literalPrintedAlgebraicEst_def :
    literalPrintedAlgebraicEst = fun T e Δw t ↦
      (60 / T ^ 5) * ∫ σ in (0 : ℝ)..T,
        (literalPrintedEstWeight T σ * e (σ + t - T) +
          (1 / 2 : ℝ) * (T - σ) ^ 2 * σ ^ 2 * Δw (σ + t - T)) := by
  rfl

/-- Evaluation formula for `literalPrintedAlgebraicEst`. -/
@[simp]
theorem literalPrintedAlgebraicEst_apply (T : ℝ) (e Δw : ℝ → ℝ) (t : ℝ) :
    literalPrintedAlgebraicEst T e Δw t =
      (60 / T ^ 5) * ∫ σ in (0 : ℝ)..T,
        (literalPrintedEstWeight T σ * e (σ + t - T) +
          (1 / 2 : ℝ) * (T - σ) ^ 2 * σ ^ 2 * Δw (σ + t - T)) := by
  rfl

/-- Counterexample for `eq:estimat` (lines 537–539): on the genuine zero-disturbance constant
equilibrium `e(t) = 1`, `de(t) = 0`, `Δw(t) = 0`, `F(t) = 0` (`\ddot{e} = F + Δw` holds
identically) with window `T = 1`, the literal printed formula evaluates to `20 ≠ 0` whereas
`Dynamics.secondOrderAlgebraicEst 1 1` evaluates to `0`. Moreover, on the zero-disturbance
constant acceleration trajectory `e(t) = (1/2) t ^ 2`, `Δw(t) = 1`, `F(t) = 0`, the literal
printed formula with `+` yields `5 ≠ 0` whereas `Dynamics.secondOrderAlgebraicEst` yields `0`. -/
theorem counterexample_literalPrintedAlgebraicEst :
    (Dynamics.IsSecondOrderUltraLocal (fun _ ↦ 0) 1 (fun _ ↦ 0) (fun _ ↦ 1) (fun _ ↦ 0) ∧
      literalPrintedAlgebraicEst 1 (fun _ ↦ 1) (fun _ ↦ 0) 1 = 20 ∧
      Dynamics.secondOrderAlgebraicEst 1 1 (fun _ ↦ 1) (fun _ ↦ 0) 1 = 0) ∧
    (Dynamics.IsSecondOrderUltraLocal (fun _ ↦ 0) 1 (fun _ ↦ 1)
        (fun t ↦ (1 / 2 : ℝ) * t ^ 2) id ∧
      literalPrintedAlgebraicEst 1 (fun t ↦ (1 / 2 : ℝ) * t ^ 2) (fun _ ↦ 1) 1 = 5 ∧
      Dynamics.secondOrderAlgebraicEst 1 1 (fun t ↦ (1 / 2 : ℝ) * t ^ 2) (fun _ ↦ 1) 1 = 0) := by
  have hsol1 : Dynamics.IsSecondOrderUltraLocal (fun _ ↦ 0) 1 (fun _ ↦ 0)
      (fun _ ↦ 1) (fun _ ↦ 0) := by
    rw [Dynamics.isSecondOrderUltraLocal_iff]
    intro t
    refine ⟨?_, ?_⟩
    · simpa using hasDerivAt_const t (1 : ℝ)
    · simpa using hasDerivAt_const t (0 : ℝ)
  have hlit1 : literalPrintedAlgebraicEst 1 (fun _ ↦ 1) (fun _ ↦ 0) 1 = 20 := by
    rw [literalPrintedAlgebraicEst_apply]
    have hcongr :
        (fun σ : ℝ ↦
          literalPrintedEstWeight 1 σ * 1 +
            (1 / 2 : ℝ) * (1 - σ) ^ 2 * σ ^ 2 * 0) =
          fun σ : ℝ ↦ (1 - σ ^ 2) - 4 * (1 - σ) * σ + σ ^ 2 := by
      ext σ
      rw [literalPrintedEstWeight_apply]
      ring
    rw [hcongr]
    have hP : ∀ σ ∈ uIcc (0 : ℝ) 1, HasDerivAt (fun r : ℝ ↦ r - 2 * r ^ 2 + (4 / 3 : ℝ) * r ^ 3)
        ((1 - σ ^ 2) - 4 * (1 - σ) * σ + σ ^ 2) σ := fun σ _ ↦ by
      have hd := ((hasDerivAt_id σ).sub ((hasDerivAt_pow 2 σ).const_mul 2)).add
        ((hasDerivAt_pow 3 σ).const_mul (4 / 3 : ℝ))
      refine hd.congr_deriv ?_
      ring
    have hint : IntervalIntegrable (fun σ : ℝ ↦ (1 - σ ^ 2) - 4 * (1 - σ) * σ + σ ^ 2)
        volume 0 1 :=
      (by fun_prop : Continuous fun σ : ℝ ↦
        (1 - σ ^ 2) - 4 * (1 - σ) * σ + σ ^ 2).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP hint]
    norm_num
  have hrep1 : Dynamics.secondOrderAlgebraicEst 1 1 (fun _ ↦ 1) (fun _ ↦ 0) 1 = 0 :=
    Dynamics.secondOrderAlgebraicEst_eq_const (Φ := 0) one_pos continuousOn_const
      continuousOn_const
      (Dynamics.isSecondOrderUltraLocalOn_iff.mpr fun t _ ↦
        (Dynamics.isSecondOrderUltraLocal_iff.mp hsol1) t)
      intervalIntegrable_const
  have hsol2 : Dynamics.IsSecondOrderUltraLocal (fun _ ↦ 0) 1 (fun _ ↦ 1)
      (fun t ↦ (1 / 2 : ℝ) * t ^ 2) id := by
    rw [Dynamics.isSecondOrderUltraLocal_iff]
    intro t
    refine ⟨?_, ?_⟩
    · have hd := (hasDerivAt_pow 2 t).const_mul (1 / 2 : ℝ)
      refine hd.congr_deriv ?_
      dsimp only [id_eq]
      ring
    · simpa using (hasDerivAt_id t : HasDerivAt id 1 t)
  have hlit2 : literalPrintedAlgebraicEst 1 (fun t ↦ (1 / 2 : ℝ) * t ^ 2) (fun _ ↦ 1) 1 = 5 := by
    rw [literalPrintedAlgebraicEst_apply]
    have hsimp : (fun σ : ℝ ↦
        literalPrintedEstWeight 1 σ * ((1 / 2 : ℝ) * (σ + 1 - 1) ^ 2) +
          (1 / 2 : ℝ) * (1 - σ) ^ 2 * σ ^ 2 * 1) =
        fun σ : ℝ ↦ σ ^ 2 - 3 * σ ^ 3 + (5 / 2 : ℝ) * σ ^ 4 := by
      ext σ
      rw [literalPrintedEstWeight_apply]
      ring
    rw [hsimp]
    have hP : ∀ σ ∈ uIcc (0 : ℝ) 1,
        HasDerivAt (fun r : ℝ ↦ (1 / 3 : ℝ) * r ^ 3 - (3 / 4 : ℝ) * r ^ 4 + (1 / 2 : ℝ) * r ^ 5)
          (σ ^ 2 - 3 * σ ^ 3 + (5 / 2 : ℝ) * σ ^ 4) σ := fun σ _ ↦ by
      have hd := (((hasDerivAt_pow 3 σ).const_mul (1 / 3 : ℝ)).sub
        ((hasDerivAt_pow 4 σ).const_mul (3 / 4 : ℝ))).add
        ((hasDerivAt_pow 5 σ).const_mul (1 / 2 : ℝ))
      refine hd.congr_deriv ?_
      ring
    have hint : IntervalIntegrable
        (fun σ : ℝ ↦ σ ^ 2 - 3 * σ ^ 3 + (5 / 2 : ℝ) * σ ^ 4) volume 0 1 :=
      (by fun_prop : Continuous fun σ : ℝ ↦
        σ ^ 2 - 3 * σ ^ 3 + (5 / 2 : ℝ) * σ ^ 4).intervalIntegrable 0 1
    rw [intervalIntegral.integral_eq_sub_of_hasDerivAt hP hint]
    norm_num
  have hrep2 :
      Dynamics.secondOrderAlgebraicEst 1 1 (fun t ↦ (1 / 2 : ℝ) * t ^ 2) (fun _ ↦ 1) 1 = 0 :=
    Dynamics.secondOrderAlgebraicEst_eq_const (Φ := 0) one_pos
      (by fun_prop : Continuous fun t : ℝ ↦ (1 / 2 : ℝ) * t ^ 2).continuousOn
      continuousOn_id
      (Dynamics.isSecondOrderUltraLocalOn_iff.mpr fun t _ ↦
        (Dynamics.isSecondOrderUltraLocal_iff.mp hsol2) t)
      intervalIntegrable_const
  exact ⟨⟨hsol1, hlit1, hrep1⟩, ⟨hsol2, hlit2, hrep2⟩⟩

/-! ### 2. Axis-Swapped Damping Terms in Reconstructed Inputs (`eq:reconstruct_final`) -/

/-- Literal printed heading angle from `eq:reconstruct_final` (line 607 of
`2025-ifac-flat-mfc-usv.tex`), with `\dot{x}^*` and `\dot{y}^*` swapped between numerator and
denominator. -/
noncomputable def literalPrintedPsiFinal
    (β : ℝ) (z_ref : PlanarFlatTrajectory) (w : BrunovskyControl) (t : ℝ) : ℝ :=
  Real.arctan ((w.wy t + β * z_ref.dx t) / (w.wx t + β * z_ref.dy t))

/-- Definitional equality for `literalPrintedPsiFinal`. -/
theorem literalPrintedPsiFinal_def :
    literalPrintedPsiFinal = fun β z_ref w t ↦
      Real.arctan ((w.wy t + β * z_ref.dx t) / (w.wx t + β * z_ref.dy t)) := by
  rfl

/-- Evaluation formula for `literalPrintedPsiFinal`. -/
@[simp]
theorem literalPrintedPsiFinal_apply
    (β : ℝ) (z_ref : PlanarFlatTrajectory) (w : BrunovskyControl) (t : ℝ) :
    literalPrintedPsiFinal β z_ref w t =
      Real.arctan ((w.wy t + β * z_ref.dx t) / (w.wx t + β * z_ref.dy t)) := by rfl

/-- Literal printed surge force from `eq:reconstruct_final` (line 608 of
`2025-ifac-flat-mfc-usv.tex`), with `\dot{x}^*` paired with `w_x` and `\dot{y}^*` paired with
`w_y` (matching `eq:reconstruct`, inconsistent with line 607). -/
noncomputable def literalPrintedFuFinal
    (β : ℝ) (z_ref : PlanarFlatTrajectory) (w : BrunovskyControl) (ψ : ℝ → ℝ) (t : ℝ) : ℝ :=
  (w.wx t + β * z_ref.dx t) * Real.cos (ψ t) + (w.wy t + β * z_ref.dy t) * Real.sin (ψ t)

/-- Definitional equality for `literalPrintedFuFinal`. -/
theorem literalPrintedFuFinal_def :
    literalPrintedFuFinal = fun β z_ref w ψ t ↦
      (w.wx t + β * z_ref.dx t) * Real.cos (ψ t) +
        (w.wy t + β * z_ref.dy t) * Real.sin (ψ t) := by
  rfl

/-- Evaluation formula for `literalPrintedFuFinal`. -/
@[simp]
theorem literalPrintedFuFinal_apply
    (β : ℝ) (z_ref : PlanarFlatTrajectory) (w : BrunovskyControl) (ψ : ℝ → ℝ) (t : ℝ) :
    literalPrintedFuFinal β z_ref w ψ t =
      (w.wx t + β * z_ref.dx t) * Real.cos (ψ t) +
        (w.wy t + β * z_ref.dy t) * Real.sin (ψ t) := by rfl

/-- Counterexample for `eq:reconstruct_final` (lines 607–608): for the hovercraft benchmark
damping `β = 10`, constant diagonal reference velocity `(\dot{x}^*, \dot{y}^*) = (2, 1)`, and
nominal acceleration `(w_x, w_y) = (0, 0)`, the literal printed angle `\psi` of line 607 has
`F_u = 40 / \sqrt{5}` and
`F_u \sin \psi - \beta \dot{y}^* = (40 / \sqrt{5}) \cdot (2 / \sqrt{5}) - 10 = 6 ≠ 0 = w_y`
and fails to invert the Brunovský input map, whereas the repaired heading formula yields exact
inversion. -/
theorem counterexample_literalPrintedPsiFinal :
    ∃ (z_ref : PlanarFlatTrajectory) (w : BrunovskyControl) (t : ℝ),
      z_ref.IsC2 ∧
      0 < w.wx t + 10 * z_ref.dx t ∧
      0 < w.wx t + 10 * z_ref.dy t ∧
      let ψ_lit := literalPrintedPsiFinal 10 z_ref w
      let Fu_lit := literalPrintedFuFinal 10 z_ref w ψ_lit
      Fu_lit t * Real.sin (ψ_lit t) - 10 * z_ref.dy t ≠ w.wy t := by
  let z_ref : PlanarFlatTrajectory :=
    { x := fun t ↦ 2 * t
      dx := fun _ ↦ 2
      ddx := fun _ ↦ 0
      y := fun t ↦ t
      dy := fun _ ↦ 1
      ddy := fun _ ↦ 0 }
  let w : BrunovskyControl := { wx := fun _ ↦ 0, wy := fun _ ↦ 0 }
  refine ⟨z_ref, w, 0, ?_, ?_, ?_, ?_⟩
  · rw [PlanarFlatTrajectory.isC2_iff]
    intro t
    refine ⟨?_, ?_, ?_, ?_⟩
    · simpa [z_ref] using (hasDerivAt_id t).const_mul (2 : ℝ)
    · simpa [z_ref] using hasDerivAt_const t (2 : ℝ)
    · exact hasDerivAt_id t
    · simpa [z_ref] using hasDerivAt_const t (1 : ℝ)
  · norm_num [z_ref, w]
  · norm_num [z_ref, w]
  · dsimp only [literalPrintedPsiFinal, literalPrintedFuFinal, z_ref, w]
    norm_num
    rw [Real.cos_arctan, Real.sin_arctan]
    have hs : Real.sqrt (1 + (2 : ℝ) ^ 2) ^ 2 = 5 := by
      rw [Real.sq_sqrt (by norm_num)]
      norm_num
    intro heq
    have hmul : ((20 * (1 / Real.sqrt (1 + 2 ^ 2)) + 10 * (2 / Real.sqrt (1 + 2 ^ 2))) *
        (2 / Real.sqrt (1 + 2 ^ 2)) - 10) * Real.sqrt (1 + 2 ^ 2) ^ 2 = 0 := by
      rw [heq, zero_mul]
    have hcalc : ((20 * (1 / Real.sqrt (1 + 2 ^ 2)) + 10 * (2 / Real.sqrt (1 + 2 ^ 2))) *
        (2 / Real.sqrt (1 + 2 ^ 2)) - 10) * Real.sqrt (1 + 2 ^ 2) ^ 2 =
        80 - 10 * Real.sqrt (1 + 2 ^ 2) ^ 2 := by
      have hne : Real.sqrt (1 + (2 : ℝ) ^ 2) ≠ 0 := by positivity
      field_simp
      ring
    rw [hcalc, hs] at hmul
    norm_num at hmul

/-! ### 3. Homeostat Error Definition & iPD Sign Consistency (`Section 4.2`, lines 513–524) -/

/-- Counterexample for the sign/variable mismatch in Section 4.2 (lines 513–524 and 595–600):
defining `e_x := w_x^* - w_x` conflates position error with virtual control increment, and on a
genuine constant-disturbance homeostat `\ddot{e} = F + \Delta w` (`F \equiv 5`) with Hurwitz
gains `(K_p, K_d) = (1, 2)` and exact estimate `\widehat{F} \equiv 5`, substituting the printed
law `w_{\mathrm{printed}} = w^* + K_d \dot{e} + K_p e - \widehat{F}` into
`\Delta w = w^* - w_{\mathrm{printed}}` fails to cancel `F` at equilibrium (`\ddot{e} = 10 ≠ 0`),
whereas the consistent law `w = w^* + K_d \dot{e} + K_p e + \widehat{F}` (`heolBrunovskyControl`
with `Dynamics.IsSecondOrderUltraLocal`) yields exact closed-loop cancellation `\ddot{e} = 0`. -/
theorem counterexample_ipd_sign_mismatch :
    ∃ (g : IPDGains) (z_ref : PlanarFlatTrajectory) (e de F Fhat w_printed : ℝ → ℝ),
      g.IsHurwitz ∧
      z_ref.IsC2 ∧
      F = (fun _ ↦ 5) ∧
      Fhat = (fun _ ↦ 5) ∧
      e = (fun _ ↦ 0) ∧
      de = (fun _ ↦ 0) ∧
      (∀ t : ℝ, w_printed t = z_ref.ddx t + g.kd * de t + g.kp * e t - Fhat t) ∧
      ¬ Dynamics.IsSecondOrderUltraLocal F 1 (fun t ↦ z_ref.ddx t - w_printed t) e de ∧
      Dynamics.IsSecondOrderUltraLocal F 1
        (fun t ↦ z_ref.ddx t -
          (heolBrunovskyControl g z_ref e de (fun _ ↦ 0) (fun _ ↦ 0) Fhat
            (fun _ ↦ 0)).wx t) e de := by
  let g : IPDGains := { kp := 1, kd := 2 }
  let z_ref : PlanarFlatTrajectory :=
    { x := fun _ ↦ 0, dx := fun _ ↦ 0, ddx := fun _ ↦ 0
      y := fun _ ↦ 0, dy := fun _ ↦ 0, ddy := fun _ ↦ 0 }
  let e : ℝ → ℝ := fun _ ↦ 0
  let de : ℝ → ℝ := fun _ ↦ 0
  let F : ℝ → ℝ := fun _ ↦ 5
  let Fhat : ℝ → ℝ := fun _ ↦ 5
  let w_printed : ℝ → ℝ := fun t ↦ z_ref.ddx t + g.kd * de t + g.kp * e t - Fhat t
  have hg : g.IsHurwitz := (IPDGains.isHurwitz_iff_pos g).mpr ⟨by norm_num [g], by norm_num [g]⟩
  have hz : z_ref.IsC2 := by
    rw [PlanarFlatTrajectory.isC2_iff]
    intro t
    refine ⟨?_, ?_, ?_, ?_⟩ <;> simpa [z_ref] using hasDerivAt_const t (0 : ℝ)
  refine ⟨g, z_ref, e, de, F, Fhat, w_printed, hg, hz, rfl, rfl, rfl, rfl,
    fun _ ↦ rfl, ?_, ?_⟩
  · rw [Dynamics.isSecondOrderUltraLocal_iff]
    intro h
    have h0 : HasDerivAt de (0 : ℝ) 0 := by simpa [de] using hasDerivAt_const (0 : ℝ) (0 : ℝ)
    have heq := (h 0).2.unique h0
    norm_num [F, w_printed, z_ref, g, e, de, Fhat] at heq
  · rw [Dynamics.isSecondOrderUltraLocal_iff]
    intro t
    refine ⟨?_, ?_⟩
    · simpa [e, de] using hasDerivAt_const t (0 : ℝ)
    · have h0 : HasDerivAt de (0 : ℝ) t := by simpa [de] using hasDerivAt_const t (0 : ℝ)
      refine h0.congr_deriv ?_
      simp [F, z_ref, g, e, de, Fhat]

end Papers.arxiv_2505_00168
