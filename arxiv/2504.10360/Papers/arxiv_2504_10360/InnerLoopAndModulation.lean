module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Sanjay Chandrasekaran, Catalin Arghir,
   Pieder Joerg, Florian Doerfler, Silvia Mastellone, "Reactive power flow optimization in AC
   drive systems", arXiv:2504.10360 (v2), https://arxiv.org/abs/2504.10360. Original paper
   copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import PaperLib.Optimization.TrustRegion.ProjectedGradient
public import Papers.arxiv_2504_10360.DriveModel

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow

/-!
# Inner-Loop PI Control, Steady-State Sensitivity, Minimum Modulation, and Activation Dynamics

This module formalizes Sections II.C and III.A (and Remark `\label{ssmap_lipschitz}`) of
Chandrasekaran et al., *Reactive power flow optimization in AC drive systems*
(`arXiv:2504.10360v2`), building directly on `Optimization.metricProj` and `TauCeti.projClosedBall`.

## Main declarations

* `scalarSat`, `circSat`, `circSat_eq_min_div_norm_smul`: scalar interval and Hilbert-space circular
  ball saturations defined via `Optimization.metricProj` and bridged to `max (-a) (min x a)`,
  `TauCeti.projClosedBall`, and polar-form scaling (`igs_block.pdf`, `mg_block.pdf`).
* `piKp`, `piKi`, `speedTorqueRef`, `dcPowerRef`, `currentRefSat`, `modVectorCtrl`,
  `IsInnerClosedLoopSolution`, `closedLoop_steady_state_activePower`,
  `closedLoop_steady_state_activePower_of_equilibrium`: cascaded PI control architecture
  (`\eqref{speedcontrol_eq}`–`\eqref{currentcontrol_eq}`) and exact closed-loop steady-state power
  balance (including grid resistance loss `R_g ‖i_g^\star‖^2`).
* `steadyStateCurrent`, `steadyStateSensitivity`: affine unsaturated steady-state map
  `h(Q_g^\star, d)` and its constant sensitivity `H`, proving exact power inversion,
  `‖H‖ = ‖v_g‖⁻¹`, and Lipschitz continuity.
* `unsatModVector`, `norm_sq_unsatModVector_mul_sq`, `hasDerivAt_norm_sq_unsatModVector`,
  `minModReactivePower`, `minModActivePower`, `norm_sq_v_sub_impedanceLin_eq_disk`,
  `isMinOn_norm_sq_unsatModVector_minModReactivePower`: exact quadratic expansion of modulation
  amplitude, 2D `(Q_g^\star, P_g^\star)` constraint disk (`PQ_map6.pdf`), derivative, and unique
  global minimizer `Q_g^{mm}`.
* `currentActivation`, `modActivation`, `IsActivationFlow`,
  `activationFlow_endpoint_drift`: activation functions `\Gamma_1, \Gamma_2`, rectangular vs.
  circular limiter geometry, and interval-invariance drift bounds for `\eqref{AF_eqn}`.

## Source correspondence

* `control.tex` (lines 88–241, 324) and
  `CDC2025.tex` (lines 147–149).

## Formalization Notes

* In the modulation-norm expansion and derivative (`control.tex`, lines 170 and 176), `\omega_g` is
  repaired to `\omega_0` (`ω₀`) to match `Z_g` and `Q_g^{mm}`.
* In the steady-state active-power equation (`control.tex`, line 324), the exact equilibrium of
  `\eqref{system_eq}` includes the resistive loss `+ R_g ‖i_g^\star‖^2` (vanishing when `R_g = 0`).

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_10360

open scoped InnerProductSpace RealInnerProductSpace

/-! ### Scalar and circular saturations via `Optimization.metricProj` -/

/-- Symmetric scalar saturation onto `[-a, a]` defined via `Optimization.metricProj`. -/
noncomputable def scalarSat (a x : ℝ) : ℝ :=
  Optimization.metricProj (Set.Icc (-a) a) x

/-- Definitional unfolding of `scalarSat`. -/
theorem scalarSat_def (a x : ℝ) :
    scalarSat a x = Optimization.metricProj (Set.Icc (-a) a) x := by
  rw [scalarSat]

/-- For `0 ≤ a`, `scalarSat a x` equals `max (-a) (min x a)`. -/
theorem scalarSat_eq_max_min {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    scalarSat a x = max (-a) (min x a) := by
  rw [scalarSat_def]
  have hne : (Set.Icc (-a) a).Nonempty := ⟨0, by linarith, ha⟩
  have hcl : IsClosed (Set.Icc (-a) a) := isClosed_Icc
  have hconv : Convex ℝ (Set.Icc (-a) a) := convex_Icc (-a) a
  symm
  rw [Optimization.eq_metricProj_iff hne hcl hconv]
  refine ⟨⟨le_max_left _ _, max_le (by linarith) (min_le_right x a)⟩, fun y hy ↦ ?_⟩
  simp only [RCLike.inner_apply, conj_trivial]
  rw [Set.mem_Icc] at hy
  rcases le_total x (-a) with hlo | hlo
  · have hmin : min x a = x := min_eq_left (hlo.trans (by linarith))
    have hmax : max (-a) (min x a) = -a := by rw [hmin]; exact max_eq_left hlo
    rw [hmax]
    exact mul_nonpos_of_nonneg_of_nonpos (sub_nonneg.mpr hy.1) (sub_nonpos.mpr hlo)
  · rcases le_total x a with hhi | hhi
    · have hmin : min x a = x := min_eq_left hhi
      have hmax : max (-a) (min x a) = x := by rw [hmin]; exact max_eq_right hlo
      rw [hmax, sub_self, mul_zero]
    · have hmin : min x a = a := min_eq_right hhi
      have hmax : max (-a) (min x a) = a := by rw [hmin]; exact max_eq_right (by linarith)
      rw [hmax]
      exact mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr hy.2) (sub_nonneg.mpr hhi)

theorem scalarSat_mem_Icc {a : ℝ} (ha : 0 ≤ a) (x : ℝ) :
    scalarSat a x ∈ Set.Icc (-a) a := by
  rw [scalarSat_eq_max_min ha]
  exact ⟨le_max_left _ _, max_le (by linarith) (min_le_right x a)⟩

theorem abs_scalarSat_le {a : ℝ} (ha : 0 ≤ a) (x : ℝ) : |scalarSat a x| ≤ a :=
  abs_le.mpr (scalarSat_mem_Icc ha x)

theorem scalarSat_eq_self_of_abs_le {a x : ℝ} (hx : |x| ≤ a) : scalarSat a x = x := by
  rw [scalarSat_def]
  exact Optimization.metricProj_eq_self (abs_le.mp hx)

/-- Circular norm saturation onto `Metric.closedBall (0 : E) a` defined via
`Optimization.metricProj`. -/
noncomputable def circSat {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a : ℝ) (x : E) : E :=
  Optimization.metricProj (Metric.closedBall (0 : E) a) x

/-- Definitional unfolding of `circSat`. -/
theorem circSat_def {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a : ℝ) (x : E) :
    circSat a x = Optimization.metricProj (Metric.closedBall (0 : E) a) x := by
  rw [circSat]

/-- For `0 ≤ a`, `circSat a x` coincides with `TauCeti.projClosedBall 0 a x`. -/
theorem circSat_eq_projClosedBall {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {a : ℝ} (ha : 0 ≤ a) (x : E) :
    circSat a x = TauCeti.projClosedBall 0 a x := by
  rw [circSat_def]
  have hne : (Metric.closedBall (0 : E) a).Nonempty := ⟨0, Metric.mem_closedBall_self ha⟩
  have hcl : IsClosed (Metric.closedBall (0 : E) a) := Metric.isClosed_closedBall
  have hconv : Convex ℝ (Metric.closedBall (0 : E) a) := convex_closedBall 0 a
  symm
  rw [Optimization.eq_metricProj_iff hne hcl hconv]
  exact ⟨TauCeti.mem_closedBall_projClosedBall ha x,
    fun y hy ↦ TauCeti.inner_sub_projClosedBall_nonpos 0 a x hy⟩

theorem norm_circSat_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {a : ℝ} (ha : 0 ≤ a) (x : E) : ‖circSat a x‖ ≤ a := by
  rw [circSat_eq_projClosedBall ha]
  simpa using TauCeti.norm_projClosedBall_sub_le (c := (0 : E)) ha x

theorem circSat_eq_self_of_norm_le {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {a : ℝ} {x : E} (hx : ‖x‖ ≤ a) : circSat a x = x := by
  rw [circSat_def]
  exact Optimization.metricProj_eq_self (by simpa [Metric.mem_closedBall, dist_zero_right] using hx)

theorem circSat_eq_self_iff {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {a : ℝ} (ha : 0 ≤ a) {x : E} : circSat a x = x ↔ ‖x‖ ≤ a := by
  rw [circSat_eq_projClosedBall ha, TauCeti.projClosedBall_eq_self_iff ha,
    Metric.mem_closedBall, dist_zero_right]

theorem lipschitzWith_one_circSat {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] (a : ℝ) : LipschitzWith 1 (circSat (E := E) a) := by
  have h : circSat (E := E) a = Optimization.metricProj (Metric.closedBall (0 : E) a) :=
    funext fun x ↦ circSat_def a x
  rw [h]
  exact Optimization.lipschitzWith_one_metricProj (Metric.closedBall (0 : E) a)

/-- Polar-form representation of circular saturation (`igs_block.pdf`, `mg_block.pdf`):
`circSat a u = (min ‖u‖ a / ‖u‖) • u` for `0 ≤ a` (with `0 / 0 = 0` at `u = 0`). -/
theorem circSat_eq_min_div_norm_smul {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [CompleteSpace E] {a : ℝ} (ha : 0 ≤ a) (u : E) :
    circSat a u = (min ‖u‖ a / ‖u‖) • u := by
  by_cases hu : u = 0
  · subst hu
    have h0 : ‖(0 : E)‖ ≤ a := by simpa using ha
    simp [circSat_eq_self_of_norm_le h0]
  · have hpos : 0 < ‖u‖ := norm_pos_iff.mpr hu
    by_cases hle : ‖u‖ ≤ a
    · rw [circSat_eq_self_of_norm_le hle, min_eq_left hle, div_self hpos.ne', one_smul]
    · push Not at hle
      rw [circSat_eq_projClosedBall ha, TauCeti.projClosedBall_def, min_eq_right hle.le]
      simp [hle.not_ge]

/-! ### Inner-loop PI controllers and unsaturated steady-state map -/

/-- Proportional gain `K_p = 2 \zeta \omega \cdot (\text{plant parameter})`. -/
def piKp (ζ ω param : ℝ) : ℝ := 2 * ζ * ω * param

/-- Integral gain `K_i = \omega^2 \cdot (\text{plant parameter})`. -/
def piKi (ω param : ℝ) : ℝ := ω ^ 2 * param

/-- Definitional unfolding of `piKp`. -/
theorem piKp_def (ζ ω param : ℝ) : piKp ζ ω param = 2 * ζ * ω * param := by
  rw [piKp]

/-- Definitional unfolding of `piKi`. -/
theorem piKi_def (ω param : ℝ) : piKi ω param = ω ^ 2 * param := by
  rw [piKi]

/-- Speed PI torque reference `\tau_m` (`\eqref{speedcontrol_eq}`). -/
noncomputable def speedTorqueRef (K_pm K_im τ_max w w_ref x_m : ℝ) : ℝ :=
  scalarSat τ_max (-K_pm * (w - w_ref) - K_im * x_m)

/-- Definitional unfolding of `speedTorqueRef`. -/
theorem speedTorqueRef_def (K_pm K_im τ_max w w_ref x_m : ℝ) :
    speedTorqueRef K_pm K_im τ_max w w_ref x_m =
      scalarSat τ_max (-K_pm * (w - w_ref) - K_im * x_m) := by
  rw [speedTorqueRef]

/-- DC-link voltage PI active power reference `P_g^\star` (`\eqref{dccontrol_eq}`). -/
noncomputable def dcPowerRef (K_pdc K_idc P_g_max v_dc v_dc_ref x_dc τ_m w_ref : ℝ) : ℝ :=
  scalarSat P_g_max ((-K_pdc * (v_dc - v_dc_ref) - K_idc * x_dc) * v_dc_ref + τ_m * w_ref)

/-- Definitional unfolding of `dcPowerRef`. -/
theorem dcPowerRef_def (K_pdc K_idc P_g_max v_dc v_dc_ref x_dc τ_m w_ref : ℝ) :
    dcPowerRef K_pdc K_idc P_g_max v_dc v_dc_ref x_dc τ_m w_ref =
      scalarSat P_g_max ((-K_pdc * (v_dc - v_dc_ref) - K_idc * x_dc) * v_dc_ref + τ_m * w_ref) := by
  rw [dcPowerRef]

/-- Unsaturated steady-state grid current reference map
`h(Q_g^\star, (P_g^\star, v_g)) = \|v_g\|^{-2} [v_g^T; v_g^T J] [P_g^\star; Q_g^\star]`. -/
noncomputable def steadyStateCurrent (P_g_star Q_g_star : ℝ)
    (v_g : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  (‖v_g‖ ^ 2)⁻¹ • (P_g_star • v_g - Q_g_star • jLin v_g)

/-- Definitional unfolding of `steadyStateCurrent`. -/
theorem steadyStateCurrent_def (P_g_star Q_g_star : ℝ) (v_g : EuclideanSpace ℝ (Fin 2)) :
    steadyStateCurrent P_g_star Q_g_star v_g =
      (‖v_g‖ ^ 2)⁻¹ • (P_g_star • v_g - Q_g_star • jLin v_g) := by
  rw [steadyStateCurrent]

/-- Matrix representation of `steadyStateCurrent`: agrees with
`\|v_g\|^{-2} [[v_g^T], [v_g^T J]] [P_g^\star, Q_g^\star]^T`. -/
theorem steadyStateCurrent_eq_matrix_mul (P_g_star Q_g_star : ℝ)
    (v_g : EuclideanSpace ℝ (Fin 2)) :
    steadyStateCurrent P_g_star Q_g_star v_g =
      (‖v_g‖ ^ 2)⁻¹ •
        (Matrix.of ![
          ![v_g 0, v_g 1],
          ![v_g 1, -v_g 0]
        ]).toEuclideanLin (WithLp.toLp 2 ![P_g_star, Q_g_star]) := by
  rw [steadyStateCurrent_def]
  congr 1
  ext i
  fin_cases i <;>
    simp [Matrix.toLpLin_apply, jLin_apply_zero, jLin_apply_one];
    ring

/-- Saturated grid current reference `i_g^\star` (`\eqref{igstar_ssmap}`). -/
noncomputable def currentRefSat (i_g_max P_g_star Q_g_star : ℝ)
    (v_g : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  circSat i_g_max (steadyStateCurrent P_g_star Q_g_star v_g)

/-- Definitional unfolding of `currentRefSat`. -/
theorem currentRefSat_def (i_g_max P_g_star Q_g_star : ℝ) (v_g : EuclideanSpace ℝ (Fin 2)) :
    currentRefSat i_g_max P_g_star Q_g_star v_g =
      circSat i_g_max (steadyStateCurrent P_g_star Q_g_star v_g) := by
  rw [currentRefSat]

/-- Current PI modulation vector `m_g` (`\eqref{currentcontrol_eq}`). -/
noncomputable def modVectorCtrl (R_g L_g ω₀ v_dc_ref K_pg K_ig : ℝ)
    (v_g i_g i_g_star x_g : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  circSat (1 / Real.sqrt 2)
    (v_dc_ref⁻¹ • (v_g - impedanceLin R_g L_g ω₀ i_g_star + K_pg • (i_g - i_g_star) +
      K_ig • x_g))

/-- Definitional unfolding of `modVectorCtrl`. -/
theorem modVectorCtrl_def (R_g L_g ω₀ v_dc_ref K_pg K_ig : ℝ)
    (v_g i_g i_g_star x_g : EuclideanSpace ℝ (Fin 2)) :
    modVectorCtrl R_g L_g ω₀ v_dc_ref K_pg K_ig v_g i_g i_g_star x_g =
      circSat (1 / Real.sqrt 2)
        (v_dc_ref⁻¹ • (v_g - impedanceLin R_g L_g ω₀ i_g_star + K_pg • (i_g - i_g_star) +
          K_ig • x_g)) := by
  rw [modVectorCtrl]

/-- Active power inversion for `steadyStateCurrent`: `P_g(v_g, h(Q_g^\star, d)) = P_g^\star`
whenever `v_g ≠ 0`. -/
@[simp]
theorem activePower_steadyStateCurrent (P_g_star Q_g_star : ℝ)
    {v_g : EuclideanSpace ℝ (Fin 2)} (hv : v_g ≠ 0) :
    activePower v_g (steadyStateCurrent P_g_star Q_g_star v_g) = P_g_star := by
  have hvsq : ‖v_g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  rw [activePower_def, steadyStateCurrent_def, inner_smul_right, inner_sub_right,
    inner_smul_right, inner_smul_right, real_inner_self_eq_norm_sq, inner_jLin_self,
    mul_zero, sub_zero]
  field_simp [hvsq]

/-- Reactive power inversion for `steadyStateCurrent`: `Q_g(v_g, h(Q_g^\star, d)) = Q_g^\star`
whenever `v_g ≠ 0`. -/
@[simp]
theorem reactivePower_steadyStateCurrent (P_g_star Q_g_star : ℝ)
    {v_g : EuclideanSpace ℝ (Fin 2)} (hv : v_g ≠ 0) :
    reactivePower v_g (steadyStateCurrent P_g_star Q_g_star v_g) = Q_g_star := by
  have hvsq : ‖v_g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  rw [reactivePower_def, steadyStateCurrent_def, map_smul, map_sub, map_smul, map_smul,
    jLin_jLin, smul_neg, sub_neg_eq_add, inner_smul_right, inner_add_right,
    inner_smul_right, inner_smul_right, inner_jLin_self, real_inner_self_eq_norm_sq,
    mul_zero, zero_add]
  field_simp [hvsq]

/-- Exact squared norm `‖h(Q_g^\star, d)‖^2 = (P_g^{\star 2} + Q_g^{\star 2}) / ‖v_g‖^2`. -/
theorem norm_sq_steadyStateCurrent (P_g_star Q_g_star : ℝ)
    {v_g : EuclideanSpace ℝ (Fin 2)} (hv : v_g ≠ 0) :
    ‖steadyStateCurrent P_g_star Q_g_star v_g‖ ^ 2 =
      (P_g_star ^ 2 + Q_g_star ^ 2) / ‖v_g‖ ^ 2 := by
  have hvsq : ‖v_g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hPQ := activePower_sq_add_reactivePower_sq v_g (steadyStateCurrent P_g_star Q_g_star v_g)
  rw [activePower_steadyStateCurrent P_g_star Q_g_star hv,
    reactivePower_steadyStateCurrent P_g_star Q_g_star hv] at hPQ
  exact (eq_div_iff hvsq).mpr (by linarith)

/-- Global optimality and uniqueness of `Q_g^\star = 0` for minimizing steady-state current
magnitude `‖h(Q_g^\star, d)‖^2` (`control.tex`, line 165). -/
theorem isMinOn_norm_sq_steadyStateCurrent_zero (P_g_star : ℝ)
    {v_g : EuclideanSpace ℝ (Fin 2)} (hv : v_g ≠ 0) :
    IsMinOn (fun Q ↦ ‖steadyStateCurrent P_g_star Q v_g‖ ^ 2) Set.univ 0 ∧
      ∀ Q, IsMinOn (fun Q' ↦ ‖steadyStateCurrent P_g_star Q' v_g‖ ^ 2) Set.univ Q → Q = 0 := by
  have hvsq : 0 < ‖v_g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  refine ⟨fun Q _ ↦ ?_, fun Q hQ ↦ ?_⟩
  · change ‖steadyStateCurrent P_g_star 0 v_g‖ ^ 2 ≤ ‖steadyStateCurrent P_g_star Q v_g‖ ^ 2
    rw [norm_sq_steadyStateCurrent P_g_star 0 hv, norm_sq_steadyStateCurrent P_g_star Q hv]
    exact div_le_div_of_nonneg_right (by nlinarith [sq_nonneg Q]) hvsq.le
  · have hle : ‖steadyStateCurrent P_g_star Q v_g‖ ^ 2 ≤ ‖steadyStateCurrent P_g_star 0 v_g‖ ^ 2 :=
      hQ (Set.mem_univ 0)
    rw [norm_sq_steadyStateCurrent P_g_star Q hv, norm_sq_steadyStateCurrent P_g_star 0 hv,
      div_le_div_iff_of_pos_right hvsq] at hle
    have hsq0 : Q ^ 2 = 0 := le_antisymm (by linarith) (sq_nonneg Q)
    exact sq_eq_zero_iff.mp hsq0

/-- Exact characterization of when circular saturation is inactive on `currentRefSat`. -/
theorem currentRefSat_eq_steadyStateCurrent_iff {i_g_max : ℝ} (hi : 0 ≤ i_g_max)
    (P_g_star Q_g_star : ℝ) {v_g : EuclideanSpace ℝ (Fin 2)} (hv : v_g ≠ 0) :
    currentRefSat i_g_max P_g_star Q_g_star v_g = steadyStateCurrent P_g_star Q_g_star v_g ↔
      P_g_star ^ 2 + Q_g_star ^ 2 ≤ ‖v_g‖ ^ 2 * i_g_max ^ 2 := by
  rw [currentRefSat_def, circSat_eq_self_iff hi]
  have hvsq : 0 < ‖v_g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hsq : ‖steadyStateCurrent P_g_star Q_g_star v_g‖ ≤ i_g_max ↔
      ‖steadyStateCurrent P_g_star Q_g_star v_g‖ ^ 2 ≤ i_g_max ^ 2 :=
    ⟨fun h ↦ sq_le_sq' (by linarith [norm_nonneg (steadyStateCurrent P_g_star Q_g_star v_g)]) h,
      fun h ↦ nonneg_le_nonneg_of_sq_le_sq hi (by simpa only [sq] using h)⟩
  rw [hsq, norm_sq_steadyStateCurrent P_g_star Q_g_star hv, div_le_iff₀ hvsq,
    mul_comm (i_g_max ^ 2)]

/-- Closed-loop inner-loop PI feedback predicate combining `IsDriveSolution` with the speed,
DC-link voltage, and current PI integrator dynamics (`\eqref{speedcontrol_eq}`–
`\eqref{currentcontrol_eq}`). -/
def IsInnerClosedLoopSolution (M D C_dc G_dc L_g R_g ω₀ : ℝ)
    (K_pm K_im τ_max K_pdc K_idc P_g_max K_pg K_ig i_g_max : ℝ)
    (w_ref v_dc_ref Q_g_star τ_l : ℝ → ℝ) (v_g : ℝ → EuclideanSpace ℝ (Fin 2))
    (w x_m v_dc x_dc : ℝ → ℝ) (i_g x_g : ℝ → EuclideanSpace ℝ (Fin 2))
    (s : Set ℝ) : Prop :=
  let τ_m (t : ℝ) := speedTorqueRef K_pm K_im τ_max (w t) (w_ref t) (x_m t)
  let P_g_star (t : ℝ) :=
    dcPowerRef K_pdc K_idc P_g_max (v_dc t) (v_dc_ref t) (x_dc t) (τ_m t) (w_ref t)
  let i_g_star (t : ℝ) := currentRefSat i_g_max (P_g_star t) (Q_g_star t) (v_g t)
  let m_g (t : ℝ) :=
    modVectorCtrl R_g L_g ω₀ (v_dc_ref t) K_pg K_ig (v_g t) (i_g t) (i_g_star t) (x_g t)
  IsDriveSolution M D C_dc G_dc L_g R_g ω₀ τ_m τ_l m_g v_g w v_dc i_g s ∧
  ∀ t ∈ s,
    HasDerivAt x_m (w t - w_ref t) t ∧
    HasDerivAt x_dc (v_dc t - v_dc_ref t) t ∧
    HasDerivAt x_g (i_g t - i_g_star t) t

/-- Unfolding equivalence for `IsInnerClosedLoopSolution`. -/
@[simp]
theorem isInnerClosedLoopSolution_iff (M D C_dc G_dc L_g R_g ω₀ : ℝ)
    (K_pm K_im τ_max K_pdc K_idc P_g_max K_pg K_ig i_g_max : ℝ)
    (w_ref v_dc_ref Q_g_star τ_l : ℝ → ℝ) (v_g : ℝ → EuclideanSpace ℝ (Fin 2))
    (w x_m v_dc x_dc : ℝ → ℝ) (i_g x_g : ℝ → EuclideanSpace ℝ (Fin 2))
    (s : Set ℝ) :
    IsInnerClosedLoopSolution M D C_dc G_dc L_g R_g ω₀ K_pm K_im τ_max K_pdc K_idc P_g_max
      K_pg K_ig i_g_max w_ref v_dc_ref Q_g_star τ_l v_g w x_m v_dc x_dc i_g x_g s ↔
      (IsDriveSolution M D C_dc G_dc L_g R_g ω₀
        (fun t ↦ speedTorqueRef K_pm K_im τ_max (w t) (w_ref t) (x_m t))
        τ_l
        (fun t ↦ modVectorCtrl R_g L_g ω₀ (v_dc_ref t) K_pg K_ig (v_g t) (i_g t)
          (currentRefSat i_g_max
            (dcPowerRef K_pdc K_idc P_g_max (v_dc t) (v_dc_ref t) (x_dc t)
              (speedTorqueRef K_pm K_im τ_max (w t) (w_ref t) (x_m t)) (w_ref t))
            (Q_g_star t) (v_g t))
          (x_g t))
        v_g w v_dc i_g s ∧
      ∀ t ∈ s,
        HasDerivAt x_m (w t - w_ref t) t ∧
        HasDerivAt x_dc (v_dc t - v_dc_ref t) t ∧
        HasDerivAt x_g (i_g t - currentRefSat i_g_max
          (dcPowerRef K_pdc K_idc P_g_max (v_dc t) (v_dc_ref t) (x_dc t)
            (speedTorqueRef K_pm K_im τ_max (w t) (w_ref t) (x_m t)) (w_ref t))
          (Q_g_star t) (v_g t)) t) := by
  rw [IsInnerClosedLoopSolution]

/-- **Exact closed-loop steady-state active power balance**: at a steady-state tracking
equilibrium of `\eqref{system_eq}` with `w = w_ref`, `v_dc = v_dc_ref ≠ 0`, `i_g = i_g^\star`,
and `v_dc_ref • m_g = v_g - Z_g i_g^\star`, the steady-state active power equals
`D w_ref^2 + G_dc v_dc_ref^2 + w_ref τ_l + R_g ‖i_g^\star‖^2`
(reducing to `D w_ref^2 + G_dc v_dc_ref^2 + w_ref τ_l` when `R_g = 0`). -/
theorem closedLoop_steady_state_activePower {D G_dc L_g R_g ω₀ : ℝ}
    {w_ref v_dc_ref τ_m τ_l : ℝ} {v_g i_g_star m_g : EuclideanSpace ℝ (Fin 2)}
    (hvdc : v_dc_ref ≠ 0)
    (h_w : -D * w_ref + τ_m - τ_l = 0)
    (h_vdc : -G_dc * v_dc_ref - (w_ref / v_dc_ref) * τ_m + ⟪m_g, i_g_star⟫_ℝ = 0)
    (h_ig : -(impedanceLin R_g L_g ω₀ i_g_star) + v_g - v_dc_ref • m_g = 0) :
    activePower v_g i_g_star =
      D * w_ref ^ 2 + G_dc * v_dc_ref ^ 2 + w_ref * τ_l + R_g * ‖i_g_star‖ ^ 2 := by
  have hτm : τ_m = D * w_ref + τ_l := by linarith
  have hm_eq : v_dc_ref • m_g = v_g - impedanceLin R_g L_g ω₀ i_g_star := by
    have h1 : v_dc_ref • m_g =
        (v_g - impedanceLin R_g L_g ω₀ i_g_star) -
          (-(impedanceLin R_g L_g ω₀ i_g_star) + v_g - v_dc_ref • m_g) := by abel
    rw [h1, h_ig, sub_zero]
  have hinner_m : v_dc_ref * ⟪m_g, i_g_star⟫_ℝ =
      activePower v_g i_g_star - R_g * ‖i_g_star‖ ^ 2 := by
    rw [← real_inner_smul_left, hm_eq, inner_sub_left, activePower_def,
      real_inner_comm i_g_star (impedanceLin R_g L_g ω₀ i_g_star), inner_self_impedanceLin]
  have hvdc_inner : v_dc_ref * ⟪m_g, i_g_star⟫_ℝ =
      G_dc * v_dc_ref ^ 2 + w_ref * τ_m := by
    have hmul : v_dc_ref * (-G_dc * v_dc_ref - (w_ref / v_dc_ref) * τ_m + ⟪m_g, i_g_star⟫_ℝ) = 0 :=
      by rw [h_vdc, mul_zero]
    have hdiv : v_dc_ref * (w_ref / v_dc_ref * τ_m) = w_ref * τ_m := by field_simp [hvdc]
    linear_combination hmul + hdiv
  rw [hinner_m, hτm] at hvdc_inner
  linarith

/-! ### Steady-state sensitivity `H` and Lipschitz continuity -/

/-- Constant sensitivity vector `H(v_g) = \partial h / \partial Q_g^\star = -\|v_g\|^{-2} J v_g`. -/
noncomputable def steadyStateSensitivity (v_g : EuclideanSpace ℝ (Fin 2)) :
    EuclideanSpace ℝ (Fin 2) :=
  -((‖v_g‖ ^ 2)⁻¹ • jLin v_g)

/-- Definitional unfolding of `steadyStateSensitivity`. -/
theorem steadyStateSensitivity_def (v_g : EuclideanSpace ℝ (Fin 2)) :
    steadyStateSensitivity v_g = -((‖v_g‖ ^ 2)⁻¹ • jLin v_g) := by
  rw [steadyStateSensitivity]

/-- Affine increment formula for the steady-state current map with respect to `Q_g^\star`. -/
theorem steadyStateCurrent_sub (P_g_star Q₁ Q₂ : ℝ) (v_g : EuclideanSpace ℝ (Fin 2)) :
    steadyStateCurrent P_g_star Q₁ v_g - steadyStateCurrent P_g_star Q₂ v_g =
      (Q₁ - Q₂) • steadyStateSensitivity v_g := by
  rw [steadyStateCurrent_def, steadyStateCurrent_def, steadyStateSensitivity_def]
  module

/-- Derivative of `Q_g^\star \mapsto h(Q_g^\star, d)` is the constant sensitivity `H(v_g)`. -/
theorem hasDerivAt_steadyStateCurrent (P_g_star Q_g_star : ℝ)
    (v_g : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun Q ↦ steadyStateCurrent P_g_star Q v_g)
      (steadyStateSensitivity v_g) Q_g_star := by
  have haff : (fun Q : ℝ ↦ steadyStateCurrent P_g_star Q v_g) =
      fun Q ↦ (‖v_g‖ ^ 2)⁻¹ • (P_g_star • v_g) + Q • steadyStateSensitivity v_g := by
    ext Q i
    simp [steadyStateCurrent_def, steadyStateSensitivity_def]
    ring
  rw [haff]
  simpa using (hasDerivAt_id Q_g_star).smul_const (steadyStateSensitivity v_g) |>.const_add
    ((‖v_g‖ ^ 2)⁻¹ • (P_g_star • v_g))

/-- Exact norm of sensitivity: `‖H(v_g)‖ = ‖v_g‖⁻¹` for `v_g ≠ 0`. -/
theorem norm_steadyStateSensitivity {v_g : EuclideanSpace ℝ (Fin 2)} (hv : v_g ≠ 0) :
    ‖steadyStateSensitivity v_g‖ = ‖v_g‖⁻¹ := by
  have hvpos : 0 < ‖v_g‖ := norm_pos_iff.mpr hv
  rw [steadyStateSensitivity_def, norm_neg, norm_smul, Real.norm_of_nonneg (by positivity),
    norm_jLin, sq, mul_inv_rev, mul_assoc, inv_mul_cancel₀ hvpos.ne', mul_one]

/-- Lipschitz constant of the steady-state map:
`‖H(v_g)‖ ≤ ‖v_g‖⁻¹` unconditionally (`0 ≤ 0` when `v_g = 0`). -/
theorem norm_steadyStateSensitivity_le (v_g : EuclideanSpace ℝ (Fin 2)) :
    ‖steadyStateSensitivity v_g‖ ≤ ‖v_g‖⁻¹ := by
  by_cases hv : v_g = 0
  · simp [steadyStateSensitivity_def, hv]
  · exact (norm_steadyStateSensitivity hv).le

/-- Lipschitz continuity of `Q_g^\star \mapsto h(Q_g^\star, d)` with constant `‖v_g‖⁻¹`. -/
theorem lipschitzWith_steadyStateCurrent (P_g_star : ℝ) (v_g : EuclideanSpace ℝ (Fin 2)) :
    LipschitzWith (‖v_g‖⁻¹).toNNReal (fun Q ↦ steadyStateCurrent P_g_star Q v_g) := by
  rw [lipschitzWith_iff_dist_le_mul]
  intro Q₁ Q₂
  rw [dist_eq_norm, steadyStateCurrent_sub, norm_smul, Real.norm_eq_abs, ← Real.dist_eq,
    Real.coe_toNNReal _ (inv_nonneg.mpr (norm_nonneg v_g)), mul_comm]
  exact mul_le_mul_of_nonneg_right (norm_steadyStateSensitivity_le v_g) dist_nonneg

/-! ### Modulation amplitude quadratic identity and minimum-modulation reactive power -/

/-- Unsaturated steady-state modulation vector
`m_g^{\mathrm{unsat}}(Q_g^\star) = (v_{dc}^{\mathrm{ref}})^{-1} (v_g - Z_g h(Q_g^\star, d))`. -/
noncomputable def unsatModVector (R_g L_g ω₀ v_dc_ref P_g_star Q_g_star : ℝ)
    (v_g : EuclideanSpace ℝ (Fin 2)) : EuclideanSpace ℝ (Fin 2) :=
  v_dc_ref⁻¹ •
    (v_g - impedanceLin R_g L_g ω₀ (steadyStateCurrent P_g_star Q_g_star v_g))

/-- Definitional unfolding of `unsatModVector`. -/
theorem unsatModVector_def (R_g L_g ω₀ v_dc_ref P_g_star Q_g_star : ℝ)
    (v_g : EuclideanSpace ℝ (Fin 2)) :
    unsatModVector R_g L_g ω₀ v_dc_ref P_g_star Q_g_star v_g =
      v_dc_ref⁻¹ •
        (v_g - impedanceLin R_g L_g ω₀ (steadyStateCurrent P_g_star Q_g_star v_g)) := by
  rw [unsatModVector]

/-- Equilibrium specialization of `closedLoop_steady_state_activePower` directly along an
unsaturated steady-state solution of `IsInnerClosedLoopSolution` (`control.tex`, line 324):
when `w ≡ w_ref`, `v_dc ≡ v_dc_ref ≠ 0`, `i_g ≡ h(P_g^\star, Q_g^\star, v_g)`, `x_g ≡ 0`, and
both saturations are inactive at `t`, the steady-state active power reference equals
`D w_ref^2 + G_dc v_dc_ref^2 + w_ref τ_l(t) + R_g ‖i_g(t)‖^2`. -/
theorem closedLoop_steady_state_activePower_of_equilibrium
    {M D C_dc G_dc L_g R_g ω₀ K_pm K_im τ_max K_pdc K_idc P_g_max K_pg K_ig i_g_max : ℝ}
    {w_ref v_dc_ref Q_g_star τ_l : ℝ → ℝ} {v_g : ℝ → EuclideanSpace ℝ (Fin 2)}
    {x_m x_dc : ℝ → ℝ} {w0 v_dc0 P_g0 Q_g0 : ℝ} {v_g0 : EuclideanSpace ℝ (Fin 2)}
    (hsol : IsInnerClosedLoopSolution M D C_dc G_dc L_g R_g ω₀ K_pm K_im τ_max
      K_pdc K_idc P_g_max K_pg K_ig i_g_max w_ref v_dc_ref Q_g_star τ_l v_g
      (fun _ ↦ w0) x_m (fun _ ↦ v_dc0) x_dc
      (fun _ ↦ steadyStateCurrent P_g0 Q_g0 v_g0) (fun _ ↦ 0) Set.univ)
    {t : ℝ} (hvdc_eq : v_dc_ref t = v_dc0) (hvdc_ne : v_dc0 ≠ 0)
    (hv_eq : v_g t = v_g0) (hv_ne : v_g0 ≠ 0) (hQ_eq : Q_g_star t = Q_g0)
    (hi_max : 0 ≤ i_g_max)
    (hP_eq : dcPowerRef K_pdc K_idc P_g_max v_dc0 (v_dc_ref t) (x_dc t)
      (speedTorqueRef K_pm K_im τ_max w0 (w_ref t) (x_m t)) (w_ref t) = P_g0)
    (hi_unsat : P_g0 ^ 2 + Q_g0 ^ 2 ≤ ‖v_g0‖ ^ 2 * i_g_max ^ 2)
    (hm_unsat : ‖unsatModVector R_g L_g ω₀ v_dc0 P_g0 Q_g0 v_g0‖ ≤ 1 / Real.sqrt 2) :
    P_g0 = D * w0 ^ 2 + G_dc * v_dc0 ^ 2 + w0 * τ_l t +
      R_g * ‖steadyStateCurrent P_g0 Q_g0 v_g0‖ ^ 2 := by
  obtain ⟨hdr, _⟩ := (isInnerClosedLoopSolution_iff ..).mp hsol
  obtain ⟨_, w', v_dc', i_g', hw', hv', hi', hMw, hCv, hLi⟩ :=
    (isDriveSolution_iff ..).mp hdr t (Set.mem_univ t)
  have hw0 : w' = 0 := hw'.unique (hasDerivAt_const t w0)
  have hv0 : v_dc' = 0 := hv'.unique (hasDerivAt_const t v_dc0)
  have hi0 : i_g' = 0 := hi'.unique (hasDerivAt_const t (steadyStateCurrent P_g0 Q_g0 v_g0))
  have hi_sat : currentRefSat i_g_max P_g0 Q_g0 v_g0 = steadyStateCurrent P_g0 Q_g0 v_g0 :=
    (currentRefSat_eq_steadyStateCurrent_iff hi_max P_g0 Q_g0 hv_ne).mpr hi_unsat
  have hm_sat : modVectorCtrl R_g L_g ω₀ v_dc0 K_pg K_ig v_g0
      (steadyStateCurrent P_g0 Q_g0 v_g0) (steadyStateCurrent P_g0 Q_g0 v_g0) 0 =
      unsatModVector R_g L_g ω₀ v_dc0 P_g0 Q_g0 v_g0 := by
    rw [modVectorCtrl_def, unsatModVector_def, sub_self, smul_zero, add_zero, smul_zero, add_zero]
    exact circSat_eq_self_of_norm_le hm_unsat
  rw [hw0, mul_zero] at hMw
  rw [hv0, mul_zero] at hCv
  rw [hi0, smul_zero, hv_eq, hQ_eq, hP_eq, hi_sat, hvdc_eq, hm_sat] at hLi
  rw [hv_eq, hQ_eq, hP_eq, hi_sat, hvdc_eq, hm_sat] at hCv
  have hact := closedLoop_steady_state_activePower hvdc_ne hMw.symm hCv.symm hLi.symm
  rwa [activePower_steadyStateCurrent P_g0 Q_g0 hv_ne] at hact

/-- Exact quadratic expansion of `(v_g - Z_g h(Q_g^\star, d))`:
`‖v_g - Z_g i_g^\star‖^2 = ‖v_g‖^2 - 2 R_g P_g^\star - 2 \omega_0 L_g Q_g^\star +
(\|Z_g\|^2 / \|v_g\|^2) (P_g^{\star 2} + Q_g^{\star 2})`. -/
theorem norm_sq_v_sub_impedanceLin_steadyStateCurrent (R_g L_g ω₀ P_g_star Q_g_star : ℝ)
    {v_g : EuclideanSpace ℝ (Fin 2)} (hv : v_g ≠ 0) :
    ‖v_g - impedanceLin R_g L_g ω₀ (steadyStateCurrent P_g_star Q_g_star v_g)‖ ^ 2 =
      ‖v_g‖ ^ 2 - 2 * R_g * P_g_star - 2 * ω₀ * L_g * Q_g_star +
        (‖impedanceCLM R_g L_g ω₀‖ ^ 2 / ‖v_g‖ ^ 2) * (P_g_star ^ 2 + Q_g_star ^ 2) := by
  set i_s := steadyStateCurrent P_g_star Q_g_star v_g
  rw [norm_sub_sq_real, norm_sq_impedanceLin, norm_sq_steadyStateCurrent P_g_star Q_g_star hv,
    norm_sq_impedanceCLM]
  have hinner : ⟪v_g, impedanceLin R_g L_g ω₀ i_s⟫_ℝ =
      R_g * P_g_star + ω₀ * L_g * Q_g_star := by
    rw [impedanceLin_apply, inner_add_right, inner_smul_right, inner_smul_right,
      ← activePower_def, ← reactivePower_def,
      activePower_steadyStateCurrent P_g_star Q_g_star hv,
      reactivePower_steadyStateCurrent P_g_star Q_g_star hv]
  rw [hinner]
  ring

/-- Scaled squared modulation norm identity (`control.tex`, lines 170–171, with `\omega_g` repaired
to `\omega_0`): `‖m_g^{\mathrm{unsat}}‖^2 (v_{dc}^{\mathrm{ref}})^2 = ‖v_g‖^2 - 2 R_g P_g^\star -
2 \omega_0 L_g Q_g^\star + (\|Z_g\|^2 / \|v_g\|^2)(P_g^{\star 2} + Q_g^{\star 2})`. -/
theorem norm_sq_unsatModVector_mul_sq (R_g L_g ω₀ v_dc_ref P_g_star Q_g_star : ℝ)
    (hvdc : v_dc_ref ≠ 0) {v_g : EuclideanSpace ℝ (Fin 2)} (hv : v_g ≠ 0) :
    ‖unsatModVector R_g L_g ω₀ v_dc_ref P_g_star Q_g_star v_g‖ ^ 2 * v_dc_ref ^ 2 =
      ‖v_g‖ ^ 2 - 2 * R_g * P_g_star - 2 * ω₀ * L_g * Q_g_star +
        (‖impedanceCLM R_g L_g ω₀‖ ^ 2 / ‖v_g‖ ^ 2) * (P_g_star ^ 2 + Q_g_star ^ 2) := by
  rw [unsatModVector_def, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, inv_pow, mul_right_comm,
    inv_mul_cancel₀ (pow_ne_zero 2 hvdc), one_mul,
    norm_sq_v_sub_impedanceLin_steadyStateCurrent R_g L_g ω₀ P_g_star Q_g_star hv]

/-- Derivative of `Q_g^\star \mapsto ‖m_g^{\mathrm{unsat}}(Q_g^\star)‖^2`
(`control.tex`, line 176, repaired with `\omega_0`). -/
theorem hasDerivAt_norm_sq_unsatModVector (R_g L_g ω₀ v_dc_ref P_g_star Q_g_star : ℝ)
    (hvdc : v_dc_ref ≠ 0) {v_g : EuclideanSpace ℝ (Fin 2)} (hv : v_g ≠ 0) :
    HasDerivAt (fun Q ↦ ‖unsatModVector R_g L_g ω₀ v_dc_ref P_g_star Q v_g‖ ^ 2)
      ((2 / v_dc_ref ^ 2) *
        (-ω₀ * L_g + (‖impedanceCLM R_g L_g ω₀‖ ^ 2 / ‖v_g‖ ^ 2) * Q_g_star)) Q_g_star := by
  have hvdc2 : v_dc_ref ^ 2 ≠ 0 := pow_ne_zero 2 hvdc
  have heq : (fun Q : ℝ ↦ ‖unsatModVector R_g L_g ω₀ v_dc_ref P_g_star Q v_g‖ ^ 2) =
      fun Q ↦ (v_dc_ref ^ 2)⁻¹ *
        (‖v_g‖ ^ 2 - 2 * R_g * P_g_star - 2 * ω₀ * L_g * Q +
          (‖impedanceCLM R_g L_g ω₀‖ ^ 2 / ‖v_g‖ ^ 2) * (P_g_star ^ 2 + Q ^ 2)) := by
    ext Q
    rw [← norm_sq_unsatModVector_mul_sq R_g L_g ω₀ v_dc_ref P_g_star Q hvdc hv]
    field_simp [hvdc2]
  rw [heq]
  have hd_lin : HasDerivAt (fun Q : ℝ ↦ ‖v_g‖ ^ 2 - 2 * R_g * P_g_star - 2 * ω₀ * L_g * Q)
      (-(2 * ω₀ * L_g)) Q_g_star := by
    simpa using ((hasDerivAt_id Q_g_star).const_mul (2 * ω₀ * L_g)).const_sub
      (‖v_g‖ ^ 2 - 2 * R_g * P_g_star)
  have hd_quad : HasDerivAt
      (fun Q : ℝ ↦ (‖impedanceCLM R_g L_g ω₀‖ ^ 2 / ‖v_g‖ ^ 2) * (P_g_star ^ 2 + Q ^ 2))
      ((‖impedanceCLM R_g L_g ω₀‖ ^ 2 / ‖v_g‖ ^ 2) * (2 * Q_g_star ^ (2 - 1) * 1)) Q_g_star :=
    (((hasDerivAt_id Q_g_star).pow 2).const_add (P_g_star ^ 2)).const_mul _
  have htot := (hd_lin.add hd_quad).const_mul (v_dc_ref ^ 2)⁻¹
  have hderiv : (v_dc_ref ^ 2)⁻¹ * (-(2 * ω₀ * L_g) +
      (‖impedanceCLM R_g L_g ω₀‖ ^ 2 / ‖v_g‖ ^ 2) * (2 * Q_g_star ^ (2 - 1) * 1)) =
      (2 / v_dc_ref ^ 2) *
        (-ω₀ * L_g + (‖impedanceCLM R_g L_g ω₀‖ ^ 2 / ‖v_g‖ ^ 2) * Q_g_star) := by
    simp only [Nat.add_one_sub_one, pow_one, mul_one]
    ring
  rwa [hderiv] at htot

/-- Minimum-modulation reactive power setpoint `Q_g^{mm} = \omega_0 L_g ‖v_g‖^2 / ‖Z_g‖^2`. -/
noncomputable def minModReactivePower (R_g L_g ω₀ : ℝ)
    (v_g : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ω₀ * L_g * ‖v_g‖ ^ 2 / ‖impedanceCLM R_g L_g ω₀‖ ^ 2

/-- Definitional unfolding of `minModReactivePower`. -/
theorem minModReactivePower_def (R_g L_g ω₀ : ℝ) (v_g : EuclideanSpace ℝ (Fin 2)) :
    minModReactivePower R_g L_g ω₀ v_g =
      ω₀ * L_g * ‖v_g‖ ^ 2 / ‖impedanceCLM R_g L_g ω₀‖ ^ 2 := by
  rw [minModReactivePower]

/-- Completing-the-square identity for `‖m_g^{\mathrm{unsat}}‖^2` centered at `Q_g^{mm}`,
proving `Q_g^{mm}` is the unique global minimizer of modulation amplitude. -/
theorem norm_sq_unsatModVector_sub_minMod (R_g L_g ω₀ v_dc_ref P_g_star Q : ℝ)
    (hvdc : v_dc_ref ≠ 0) {v_g : EuclideanSpace ℝ (Fin 2)} (hv : v_g ≠ 0)
    (hZ : 0 < R_g ^ 2 + (ω₀ * L_g) ^ 2) :
    ‖unsatModVector R_g L_g ω₀ v_dc_ref P_g_star Q v_g‖ ^ 2 -
        ‖unsatModVector R_g L_g ω₀ v_dc_ref P_g_star (minModReactivePower R_g L_g ω₀ v_g) v_g‖ ^ 2 =
      (‖impedanceCLM R_g L_g ω₀‖ ^ 2 / (v_dc_ref ^ 2 * ‖v_g‖ ^ 2)) *
        (Q - minModReactivePower R_g L_g ω₀ v_g) ^ 2 := by
  have hvdc2 : v_dc_ref ^ 2 ≠ 0 := pow_ne_zero 2 hvdc
  have hv2 : ‖v_g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have h1 := norm_sq_unsatModVector_mul_sq R_g L_g ω₀ v_dc_ref P_g_star Q hvdc hv
  have h2 := norm_sq_unsatModVector_mul_sq R_g L_g ω₀ v_dc_ref P_g_star
    (minModReactivePower R_g L_g ω₀ v_g) hvdc hv
  rw [minModReactivePower_def] at h2 ⊢
  set Z2 := ‖impedanceCLM R_g L_g ω₀‖ ^ 2
  have hZne : Z2 ≠ 0 := by
    dsimp only [Z2]; rw [norm_sq_impedanceCLM]; exact hZ.ne'
  have hdiff := congrArg₂ (· - ·) h1 h2
  rw [← sub_mul] at hdiff
  have halg : ‖unsatModVector R_g L_g ω₀ v_dc_ref P_g_star Q v_g‖ ^ 2 -
      ‖unsatModVector R_g L_g ω₀ v_dc_ref P_g_star
        (ω₀ * L_g * ‖v_g‖ ^ 2 / Z2) v_g‖ ^ 2 =
      ((‖unsatModVector R_g L_g ω₀ v_dc_ref P_g_star Q v_g‖ ^ 2 -
        ‖unsatModVector R_g L_g ω₀ v_dc_ref P_g_star
          (ω₀ * L_g * ‖v_g‖ ^ 2 / Z2) v_g‖ ^ 2) * v_dc_ref ^ 2) /
        v_dc_ref ^ 2 := by
    field_simp [hvdc2]
  rw [halg, hdiff]
  field_simp [hvdc2, hv2, hZne]
  ring

/-- Global optimality and uniqueness of `Q_g^{mm} = minModReactivePower R_g L_g ω₀ v_g`. -/
theorem isMinOn_norm_sq_unsatModVector_minModReactivePower (R_g L_g ω₀ v_dc_ref P_g_star : ℝ)
    (hvdc : v_dc_ref ≠ 0) {v_g : EuclideanSpace ℝ (Fin 2)} (hv : v_g ≠ 0)
    (hZ : 0 < R_g ^ 2 + (ω₀ * L_g) ^ 2) :
    IsMinOn (fun Q ↦ ‖unsatModVector R_g L_g ω₀ v_dc_ref P_g_star Q v_g‖ ^ 2) Set.univ
        (minModReactivePower R_g L_g ω₀ v_g) ∧
      ∀ Q, IsMinOn (fun Q' ↦ ‖unsatModVector R_g L_g ω₀ v_dc_ref P_g_star Q' v_g‖ ^ 2)
        Set.univ Q → Q = minModReactivePower R_g L_g ω₀ v_g := by
  have hpos : 0 < ‖impedanceCLM R_g L_g ω₀‖ ^ 2 / (v_dc_ref ^ 2 * ‖v_g‖ ^ 2) := by
    rw [norm_sq_impedanceCLM]
    exact div_pos hZ (mul_pos (sq_pos_of_ne_zero hvdc) (sq_pos_of_pos (norm_pos_iff.mpr hv)))
  refine ⟨fun Q _ ↦ ?_, fun Q hQ ↦ ?_⟩
  · change ‖unsatModVector R_g L_g ω₀ v_dc_ref P_g_star
        (minModReactivePower R_g L_g ω₀ v_g) v_g‖ ^ 2 ≤
      ‖unsatModVector R_g L_g ω₀ v_dc_ref P_g_star Q v_g‖ ^ 2
    have h := norm_sq_unsatModVector_sub_minMod R_g L_g ω₀ v_dc_ref P_g_star Q hvdc hv hZ
    have hnn : 0 ≤ (‖impedanceCLM R_g L_g ω₀‖ ^ 2 / (v_dc_ref ^ 2 * ‖v_g‖ ^ 2)) *
        (Q - minModReactivePower R_g L_g ω₀ v_g) ^ 2 :=
      mul_nonneg hpos.le (sq_nonneg _)
    linarith
  · have hle : ‖unsatModVector R_g L_g ω₀ v_dc_ref P_g_star Q v_g‖ ^ 2 ≤
        ‖unsatModVector R_g L_g ω₀ v_dc_ref P_g_star
          (minModReactivePower R_g L_g ω₀ v_g) v_g‖ ^ 2 :=
      hQ (Set.mem_univ _)
    have h := norm_sq_unsatModVector_sub_minMod R_g L_g ω₀ v_dc_ref P_g_star Q hvdc hv hZ
    have hsq0 : (Q - minModReactivePower R_g L_g ω₀ v_g) ^ 2 = 0 := by
      have hle0 : (‖impedanceCLM R_g L_g ω₀‖ ^ 2 / (v_dc_ref ^ 2 * ‖v_g‖ ^ 2)) *
          (Q - minModReactivePower R_g L_g ω₀ v_g) ^ 2 ≤ 0 := by linarith
      exact le_antisymm (nonpos_of_mul_nonpos_right hle0 hpos) (sq_nonneg _)
    exact sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)

/-- Minimum-modulation active power coordinate `P_g^{mm} = R_g ‖v_g‖^2 / ‖Z_g‖^2` in the
`(Q_g^\star, P_g^\star)` constraint diagram (`PQ_map6.pdf`, `control.tex`, lines 178–183). -/
noncomputable def minModActivePower (R_g L_g ω₀ : ℝ)
    (v_g : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  R_g * ‖v_g‖ ^ 2 / ‖impedanceCLM R_g L_g ω₀‖ ^ 2

/-- Definitional unfolding of `minModActivePower`. -/
theorem minModActivePower_def (R_g L_g ω₀ : ℝ) (v_g : EuclideanSpace ℝ (Fin 2)) :
    minModActivePower R_g L_g ω₀ v_g =
      R_g * ‖v_g‖ ^ 2 / ‖impedanceCLM R_g L_g ω₀‖ ^ 2 := by
  rw [minModActivePower]

/-- Exact 2D `(P_g^\star, Q_g^\star)` disk identity for the modulation constraint (`PQ_map6.pdf`,
`control.tex`, lines 178–183): `‖v_g - Z_g h(P_g^\star, Q_g^\star, v_g)‖^2 =
(‖Z_g‖^2 / ‖v_g‖^2) ((P_g^\star - P_g^{mm})^2 + (Q_g^\star - Q_g^{mm})^2)`. -/
theorem norm_sq_v_sub_impedanceLin_eq_disk (R_g L_g ω₀ P_g_star Q_g_star : ℝ)
    {v_g : EuclideanSpace ℝ (Fin 2)} (hv : v_g ≠ 0)
    (hZ : 0 < R_g ^ 2 + (ω₀ * L_g) ^ 2) :
    ‖v_g - impedanceLin R_g L_g ω₀ (steadyStateCurrent P_g_star Q_g_star v_g)‖ ^ 2 =
      (‖impedanceCLM R_g L_g ω₀‖ ^ 2 / ‖v_g‖ ^ 2) *
        ((P_g_star - minModActivePower R_g L_g ω₀ v_g) ^ 2 +
          (Q_g_star - minModReactivePower R_g L_g ω₀ v_g) ^ 2) := by
  have hv2 : ‖v_g‖ ^ 2 ≠ 0 := pow_ne_zero 2 (norm_ne_zero_iff.mpr hv)
  have hZ_eq : ‖impedanceCLM R_g L_g ω₀‖ ^ 2 = R_g ^ 2 + (ω₀ * L_g) ^ 2 :=
    norm_sq_impedanceCLM R_g L_g ω₀
  have hZne : ‖impedanceCLM R_g L_g ω₀‖ ^ 2 ≠ 0 := by rw [hZ_eq]; exact hZ.ne'
  rw [norm_sq_v_sub_impedanceLin_steadyStateCurrent R_g L_g ω₀ P_g_star Q_g_star hv,
    minModActivePower_def, minModReactivePower_def]
  set Z2 := ‖impedanceCLM R_g L_g ω₀‖ ^ 2
  have hZ_split : R_g ^ 2 + (ω₀ * L_g) ^ 2 = Z2 := hZ_eq.symm
  field_simp [hv2, hZne]
  linear_combination -‖v_g‖ ^ 4 * hZ_split

/-! ### Activation-function approach and rectangular vs. circular limiters -/

/-- Current-constraint activation function `\Gamma_1(i_g^\star) = ‖i_g^\star‖ - min(‖i_g^\star‖,
i_{g,max})`. -/
noncomputable def currentActivation (i_g_max : ℝ)
    (i_g_star : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖i_g_star‖ - min ‖i_g_star‖ i_g_max

/-- Modulation-constraint activation function `\Gamma_2(m_g) = ‖m_g‖ - min(‖m_g‖, 1 / \sqrt{2})`. -/
noncomputable def modActivation (m_g : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  ‖m_g‖ - min ‖m_g‖ (1 / Real.sqrt 2)

/-- Definitional unfolding of `currentActivation`. -/
theorem currentActivation_def (i_g_max : ℝ) (i_g_star : EuclideanSpace ℝ (Fin 2)) :
    currentActivation i_g_max i_g_star = ‖i_g_star‖ - min ‖i_g_star‖ i_g_max := by
  rw [currentActivation]

/-- Definitional unfolding of `modActivation`. -/
theorem modActivation_def (m_g : EuclideanSpace ℝ (Fin 2)) :
    modActivation m_g = ‖m_g‖ - min ‖m_g‖ (1 / Real.sqrt 2) := by
  rw [modActivation]

theorem currentActivation_eq_max (i_g_max : ℝ) (i_g_star : EuclideanSpace ℝ (Fin 2)) :
    currentActivation i_g_max i_g_star = max (‖i_g_star‖ - i_g_max) 0 := by
  rw [currentActivation_def]
  rcases le_total ‖i_g_star‖ i_g_max with h | h
  · rw [min_eq_left h, sub_self, max_eq_right (sub_nonpos.mpr h)]
  · rw [min_eq_right h, max_eq_left (sub_nonneg.mpr h)]

theorem currentActivation_nonneg (i_g_max : ℝ) (i_g_star : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ currentActivation i_g_max i_g_star := by
  rw [currentActivation_eq_max]
  exact le_max_right _ _

theorem currentActivation_eq_zero_iff (i_g_max : ℝ) (i_g_star : EuclideanSpace ℝ (Fin 2)) :
    currentActivation i_g_max i_g_star = 0 ↔ ‖i_g_star‖ ≤ i_g_max := by
  rw [currentActivation_def, sub_eq_zero, eq_comm, min_eq_left_iff]

theorem currentActivation_eq_norm_sub_circSat {i_g_max : ℝ} (hi : 0 ≤ i_g_max)
    (i_g_star : EuclideanSpace ℝ (Fin 2)) :
    currentActivation i_g_max i_g_star = ‖i_g_star - circSat i_g_max i_g_star‖ := by
  rw [currentActivation_def, circSat_eq_projClosedBall hi, TauCeti.projClosedBall_def]
  by_cases h : ‖i_g_star‖ ≤ i_g_max
  · simp [h, sub_zero, norm_zero]
  · push Not at h
    have hpos : 0 < ‖i_g_star‖ := lt_of_le_of_lt hi h
    have hcoeff : 0 ≤ 1 - i_g_max / ‖i_g_star‖ :=
      sub_nonneg.mpr ((div_le_one hpos).mpr h.le)
    simp only [sub_zero, zero_add, h.not_ge, ↓reduceIte]
    have hvec : i_g_star - (i_g_max / ‖i_g_star‖) • i_g_star =
        (1 - i_g_max / ‖i_g_star‖) • i_g_star := by
      module
    rw [hvec, norm_smul, Real.norm_of_nonneg hcoeff,
      sub_mul, one_mul, div_mul_cancel₀ _ hpos.ne', min_eq_right h.le]

theorem modActivation_nonneg (m_g : EuclideanSpace ℝ (Fin 2)) : 0 ≤ modActivation m_g := by
  rw [modActivation_def]
  exact sub_nonneg.mpr (min_le_left _ _)

theorem modActivation_eq_zero_iff (m_g : EuclideanSpace ℝ (Fin 2)) :
    modActivation m_g = 0 ↔ ‖m_g‖ ≤ 1 / Real.sqrt 2 := by
  rw [modActivation_def, sub_eq_zero, eq_comm, min_eq_left_iff]

theorem modActivation_eq_norm_sub_circSat (m_g : EuclideanSpace ℝ (Fin 2)) :
    modActivation m_g = ‖m_g - circSat (1 / Real.sqrt 2) m_g‖ := by
  rw [modActivation_def, ← currentActivation_def,
    currentActivation_eq_norm_sub_circSat (by positivity)]

/-- Circular modulation limit `‖m_g‖ ≤ 1 / \sqrt{2}` implies componentwise rectangular bounds
`|m_g 0| ≤ 1 / \sqrt{2}` and `|m_g 1| ≤ 1 / \sqrt{2}`; conversely the rectangular box is
inscribed inside the unit disk (`control.tex`, line 216). -/
theorem norm_le_inv_sqrt_two_imp_abs_le {m : EuclideanSpace ℝ (Fin 2)}
    (hm : ‖m‖ ≤ 1 / Real.sqrt 2) (i : Fin 2) : |m i| ≤ 1 / Real.sqrt 2 :=
  (PiLp.norm_apply_le m i).trans hm

theorem abs_le_inv_sqrt_two_imp_norm_le_one {m : EuclideanSpace ℝ (Fin 2)}
    (hm : ∀ i : Fin 2, |m i| ≤ 1 / Real.sqrt 2) : ‖m‖ ≤ 1 := by
  have h2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num)
  have hsq : ‖m‖ ^ 2 ≤ 1 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two]
    have h0 : ‖m 0‖ ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
      rw [Real.norm_eq_abs, sq_le_sq, abs_abs]
      exact (hm 0).trans (le_abs_self _)
    have h1 : ‖m 1‖ ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
      rw [Real.norm_eq_abs, sq_le_sq, abs_abs]
      exact (hm 1).trans (le_abs_self _)
    have hhalf : (1 / Real.sqrt 2) ^ 2 = 1 / 2 := by
      rw [div_pow, one_pow, h2]
    linarith
  exact nonneg_le_nonneg_of_sq_le_sq zero_le_one (by simpa only [sq, one_mul] using hsq)

/-- Continuous-time activation-function ODE (`\eqref{AF_eqn}`, `control.tex`, lines 195–199). -/
def IsActivationFlow (ω_q κ₁ κ₂ i_g_max Q_g_ref Q_g_mm : ℝ)
    (i_g_star m_g : ℝ → EuclideanSpace ℝ (Fin 2)) (Q_g_star : ℝ → ℝ) (s : Set ℝ) : Prop :=
  ∀ t ∈ s,
    HasDerivAt Q_g_star
      (-ω_q * (Q_g_star t - Q_g_ref) -
        κ₁ * currentActivation i_g_max (i_g_star t) * Q_g_star t -
        κ₂ * modActivation (m_g t) * (Q_g_star t - Q_g_mm)) t

/-- Unfolding equivalence for `IsActivationFlow`. -/
@[simp]
theorem isActivationFlow_iff (ω_q κ₁ κ₂ i_g_max Q_g_ref Q_g_mm : ℝ)
    (i_g_star m_g : ℝ → EuclideanSpace ℝ (Fin 2)) (Q_g_star : ℝ → ℝ) (s : Set ℝ) :
    IsActivationFlow ω_q κ₁ κ₂ i_g_max Q_g_ref Q_g_mm i_g_star m_g Q_g_star s ↔
      ∀ t ∈ s,
        HasDerivAt Q_g_star
          (-ω_q * (Q_g_star t - Q_g_ref) -
            κ₁ * currentActivation i_g_max (i_g_star t) * Q_g_star t -
            κ₂ * modActivation (m_g t) * (Q_g_star t - Q_g_mm)) t := by
  rw [IsActivationFlow]

/-- Endpoint inward-drift property for the activation-function dynamics `\eqref{AF_eqn}`:
for `ω_q > 0`, `κ₁, κ₂ ≥ 0`, whenever `Q_g_ref, 0, Q_g_mm ∈ [a, b]`, the vector field is
nonnegative at `Q = a` and nonpositive at `Q = b`. -/
theorem activationFlow_endpoint_drift {ω_q κ₁ κ₂ i_g_max Q_g_ref Q_g_mm a b : ℝ}
    (hω : 0 ≤ ω_q) (hκ₁ : 0 ≤ κ₁) (hκ₂ : 0 ≤ κ₂)
    (href : Q_g_ref ∈ Set.Icc a b) (h0 : (0 : ℝ) ∈ Set.Icc a b) (hmm : Q_g_mm ∈ Set.Icc a b)
    (i_g_star m_g : EuclideanSpace ℝ (Fin 2)) :
    0 ≤ -ω_q * (a - Q_g_ref) - κ₁ * currentActivation i_g_max i_g_star * a -
        κ₂ * modActivation m_g * (a - Q_g_mm) ∧
      -ω_q * (b - Q_g_ref) - κ₁ * currentActivation i_g_max i_g_star * b -
        κ₂ * modActivation m_g * (b - Q_g_mm) ≤ 0 := by
  have hg₁ : 0 ≤ κ₁ * currentActivation i_g_max i_g_star :=
    mul_nonneg hκ₁ (currentActivation_nonneg i_g_max i_g_star)
  have hg₂ : 0 ≤ κ₂ * modActivation m_g := mul_nonneg hκ₂ (modActivation_nonneg m_g)
  refine ⟨?_, ?_⟩
  · have t1 : 0 ≤ -ω_q * (a - Q_g_ref) := by
      have : a - Q_g_ref ≤ 0 := sub_nonpos.mpr href.1
      nlinarith
    have t2 : 0 ≤ -(κ₁ * currentActivation i_g_max i_g_star * a) := by
      have : a ≤ 0 := h0.1
      nlinarith
    have t3 : 0 ≤ -(κ₂ * modActivation m_g * (a - Q_g_mm)) := by
      have : a - Q_g_mm ≤ 0 := sub_nonpos.mpr hmm.1
      nlinarith
    linarith
  · have t1 : -ω_q * (b - Q_g_ref) ≤ 0 := by
      have : 0 ≤ b - Q_g_ref := sub_nonneg.mpr href.2
      nlinarith
    have t2 : 0 ≤ κ₁ * currentActivation i_g_max i_g_star * b :=
      mul_nonneg hg₁ h0.2
    have t3 : 0 ≤ κ₂ * modActivation m_g * (b - Q_g_mm) :=
      mul_nonneg hg₂ (sub_nonneg.mpr hmm.2)
    linarith

end Papers.arxiv_2504_10360
