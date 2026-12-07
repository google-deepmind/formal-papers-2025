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

public import Mathlib.Order.LiminfLimsup
public import Papers.arxiv_2504_10360.OfoFormulation

import Mathlib.Analysis.SpecialFunctions.Exp
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Order.LiminfLimsup

/-!
# Closed-Loop Convergence Analysis for Online Feedback Optimization

This module formalizes Section IV (`\label{convGar}`, lines 314–370 of `control.tex`) and the
Appendix proof (`\label{maintheoremproof}`, lines 118–190 of `CDC2025.tex`) of Chandrasekaran
et al., *Reactive power flow optimization in AC drive systems* (`arXiv:2504.10360v2`).

## Main declarations

* `ofoContractionRate`, `abs_ofoContractionRate_lt_one`, `abs_ofoContractionRate_le`: outer-loop
  contraction factor `\epsilon(k) = 1 - \mu(k) (\gamma + \|v_g(k)\|^{-2})` and step-size
  conditions ensuring `|\epsilon(k)| < 1`.
* `ofoError`: tracking error metric `\psi(k) = |Q_g^\star(k) - \bar{Q}_g^\star(k)|`.
* `IsInnerLoopExpStable`, `IsPiecewiseConstantDisturbance`: inner-loop exponential stability and
  slow-disturbance periodicity,
  plus `ofoMinimizer_piecewiseConstant` and `ofoError_le_of_not_trigger` (`\eqref{notriggereqn}`).
* `theorem1_ofo_recursive_bound_general_mu`, `theorem1_ofo_recursive_bound`,
  `theorem1_ofo_recursive_bound_contractive`, `theorem1_ofo_recursive_bound_nonneg`: Theorem 1
  (`\label{maintheorem}`, `\eqref{convergence}`), bounding `\psi((l+1)m)` in terms of `\psi(lm)`,
  optimizer drift `|\bar{Q}_g^\star(lm) - \bar{Q}_g^\star((l+1)m)|`, and inner-loop tracking error.
* `ofoError_unroll`: recursive unrolling over `l` outer-loop sampling periods
  (`\eqref{recursivetracing}`).
* `innerLoop_transient_bound`: inner-loop transient bound across periodic set-point updates
  (`\eqref{transients}`).
* `corollary1_ofo_asymptotic_bound`, `corollary1_ofo_asymptotic_bound_of_feasible`,
  `corollary1_ofo_asymptotic_bound_nominal`, `corollary1_ofo_asymptotic_bound_of_step_bound`:
  Corollary 1 (`\label{asymptoticresults}`, `\eqref{convergence_asymptotic}`), bounding
  `\limsup_{l \to \infty} \psi(lm)` under time-scale separation `C_1 e^{-C_2 m} < 1`.

## Source correspondence

* `control.tex` (`\label{convGar}`, lines 314–370) and
  `CDC2025.tex` (`\label{maintheoremproof}`, lines 118–190).

## Formalization Notes

* Theorem 1 (`control.tex:335, 338`) uses `|\epsilon(lm)|` (matching `CDC2025.tex:162, 173`) and
  the inter-trigger optimizer jump `|\bar{Q}_g^\star(lm) - \bar{Q}_g^\star((l+1)m)|`; the
  intermediate display `\eqref{firsteqn}` (`CDC2025.tex:137`) has a sign typo repaired in
  `\eqref{secondeqn}`; `\eqref{transients}` (`CDC2025.tex:187`) uses the per-period ratio
  `r = C_1 e^{-C_2 m}`; and Corollary 1 (`control.tex:357`) includes the overvoltage factor
  `\alpha_v` (recovering `\eqref{convergence_asymptotic}` verbatim at `\alpha_v = 1`). See
  `README.md#formalization-notes` and `WitnessesAndErrata.lean`. All proofs use only standard
  Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_10360

open scoped InnerProductSpace RealInnerProductSpace

/-! ### Outer-loop contraction factor `\epsilon(k)` -/

/-- Outer-loop projected gradient descent contraction rate
`\epsilon(k) = 1 - \mu (\gamma + \|v_g\|^{-2})` (`control.tex:338`). -/
noncomputable def ofoContractionRate (γ μ : ℝ) (v_g : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  1 - μ * (γ + (‖v_g‖ ^ 2)⁻¹)

/-- Definitional unfolding of `ofoContractionRate`. -/
theorem ofoContractionRate_def (γ μ : ℝ) (v_g : EuclideanSpace ℝ (Fin 2)) :
    ofoContractionRate γ μ v_g = 1 - μ * (γ + (‖v_g‖ ^ 2)⁻¹) := by
  rw [ofoContractionRate]

/-- Strict contractivity `|\epsilon(k)| < 1` for `0 < \mu < 2 \|v_g\|^2 / (1 + \gamma \|v_g\|^2)`
(`CDC2025.tex:162`). -/
theorem abs_ofoContractionRate_lt_one {γ μ : ℝ} {v_g : EuclideanSpace ℝ (Fin 2)}
    (hv : v_g ≠ 0) (hγ : 0 ≤ γ) (hμ_pos : 0 < μ)
    (hμ_lt : μ < 2 * ‖v_g‖ ^ 2 / (1 + γ * ‖v_g‖ ^ 2)) :
    |ofoContractionRate γ μ v_g| < 1 := by
  rw [ofoContractionRate_def, abs_lt]
  have hv2_pos : 0 < ‖v_g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hden_pos : 0 < 1 + γ * ‖v_g‖ ^ 2 := by positivity
  have hrate_pos : 0 < γ + (‖v_g‖ ^ 2)⁻¹ := by positivity
  refine ⟨?_, ?_⟩
  · have hmul : μ * (1 + γ * ‖v_g‖ ^ 2) < 2 * ‖v_g‖ ^ 2 := (lt_div_iff₀ hden_pos).mp hμ_lt
    have hrewrite : μ * (γ + (‖v_g‖ ^ 2)⁻¹) = μ * (1 + γ * ‖v_g‖ ^ 2) / ‖v_g‖ ^ 2 := by
      field_simp [hv2_pos.ne']
      ring
    have hlt2 : μ * (γ + (‖v_g‖ ^ 2)⁻¹) < 2 := by
      rw [hrewrite, div_lt_iff₀ hv2_pos]
      exact hmul
    linarith
  · have hpos : 0 < μ * (γ + (‖v_g‖ ^ 2)⁻¹) := mul_pos hμ_pos hrate_pos
    linarith

/-- Strict contractivity under the adaptive step size `\mu = C_3 \|v_g\|^2` with
`0 < C_3 < 2 / (1 + \gamma v_{g,\max}^2)` and `\|v_g\| \le v_{g,\max}` (`control.tex:338`). -/
theorem abs_ofoContractionRate_le {γ C_3 v_g_max μ : ℝ} {v_g : EuclideanSpace ℝ (Fin 2)}
    (hμ : μ = C_3 * ‖v_g‖ ^ 2) (hγ : 0 ≤ γ) (hC3_pos : 0 < C_3)
    (hC3_lt : C_3 < 2 / (1 + γ * v_g_max ^ 2)) (hv : v_g ≠ 0) (hv_le : ‖v_g‖ ≤ v_g_max) :
    |ofoContractionRate γ μ v_g| < 1 := by
  have hv2_pos : 0 < ‖v_g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
  have hv2_le : ‖v_g‖ ^ 2 ≤ v_g_max ^ 2 :=
    pow_le_pow_left₀ (norm_nonneg v_g) hv_le 2
  have hden_max_pos : 0 < 1 + γ * v_g_max ^ 2 := by
    have : 0 ≤ v_g_max ^ 2 := sq_nonneg v_g_max
    positivity
  have hden_pos : 0 < 1 + γ * ‖v_g‖ ^ 2 := by positivity
  have hden_le : 1 + γ * ‖v_g‖ ^ 2 ≤ 1 + γ * v_g_max ^ 2 := by nlinarith
  have hC3_mul : C_3 * (1 + γ * v_g_max ^ 2) < 2 := (lt_div_iff₀ hden_max_pos).mp hC3_lt
  have hC3_local : C_3 * (1 + γ * ‖v_g‖ ^ 2) < 2 := by
    nlinarith [mul_le_mul_of_nonneg_left hden_le hC3_pos.le]
  have hμ_pos : 0 < μ := by rw [hμ]; exact mul_pos hC3_pos hv2_pos
  have hμ_lt : μ < 2 * ‖v_g‖ ^ 2 / (1 + γ * ‖v_g‖ ^ 2) := by
    rw [hμ, lt_div_iff₀ hden_pos]
    nlinarith
  exact abs_ofoContractionRate_lt_one hv hγ hμ_pos hμ_lt

/-! ### Tracking error, inner-loop stability, and slow-disturbance assumptions -/

/-- Distance `\psi(k) = |Q_g^\star(k) - \bar{Q}_g^\star(k)|` from the OFO iterate to the
instantaneous optimal reactive power (`control.tex:327`). -/
def ofoError (Q_g_star Q_bar : ℕ → ℝ) (k : ℕ) : ℝ :=
  |Q_g_star k - Q_bar k|

/-- Definitional unfolding of `ofoError`. -/
theorem ofoError_def (Q_g_star Q_bar : ℕ → ℝ) (k : ℕ) :
    ofoError Q_g_star Q_bar k = |Q_g_star k - Q_bar k| := by
  rw [ofoError]

@[simp]
theorem ofoError_nonneg (Q_g_star Q_bar : ℕ → ℝ) (k : ℕ) :
    0 ≤ ofoError Q_g_star Q_bar k :=
  abs_nonneg _

/-- Exponential stability of the PI-regulated inner loop over each OFO sampling period
`[lm, (l+1)m]` (`\label{PI_assumption}`, `control.tex:318–320`). -/
noncomputable def IsInnerLoopExpStable (m : ℕ) (C_1 C_2 : ℝ) (P_g_star Q_g_star : ℕ → ℝ)
    (v_g i_g : ℕ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ (l d : ℕ), d ≤ m →
    ‖i_g (l * m + d) -
        steadyStateCurrent (P_g_star (l * m)) (Q_g_star (l * m)) (v_g (l * m))‖ ≤
      C_1 * ‖i_g (l * m) -
          steadyStateCurrent (P_g_star (l * m)) (Q_g_star (l * m)) (v_g (l * m))‖ *
        Real.exp (-C_2 * (d : ℝ))

/-- Definitional unfolding of `IsInnerLoopExpStable`. -/
theorem isInnerLoopExpStable_def (m : ℕ) (C_1 C_2 : ℝ) (P_g_star Q_g_star : ℕ → ℝ)
    (v_g i_g : ℕ → EuclideanSpace ℝ (Fin 2)) :
    IsInnerLoopExpStable m C_1 C_2 P_g_star Q_g_star v_g i_g ↔
      ∀ (l d : ℕ), d ≤ m →
        ‖i_g (l * m + d) -
            steadyStateCurrent (P_g_star (l * m)) (Q_g_star (l * m)) (v_g (l * m))‖ ≤
          C_1 * ‖i_g (l * m) -
              steadyStateCurrent (P_g_star (l * m)) (Q_g_star (l * m)) (v_g (l * m))‖ *
            Real.exp (-C_2 * (d : ℝ)) :=
  Iff.rfl

/-- Piecewise-constant disturbance `d(k) = (P_g^\star(k), v_g(k))` over each OFO sampling window
`[lm, (l+1)m - 1]` (`\label{disturbance_assumption}`, `control.tex:262, 321–323`). -/
def IsPiecewiseConstantDisturbance (m : ℕ) (P_g_star : ℕ → ℝ)
    (v_g : ℕ → EuclideanSpace ℝ (Fin 2)) : Prop :=
  ∀ (l j : ℕ), j < m →
    P_g_star (l * m + j) = P_g_star (l * m) ∧
      v_g (l * m + j) = v_g (l * m)

/-- Definitional unfolding of `IsPiecewiseConstantDisturbance`. -/
theorem isPiecewiseConstantDisturbance_def (m : ℕ) (P_g_star : ℕ → ℝ)
    (v_g : ℕ → EuclideanSpace ℝ (Fin 2)) :
    IsPiecewiseConstantDisturbance m P_g_star v_g ↔
      ∀ (l j : ℕ), j < m →
        P_g_star (l * m + j) = P_g_star (l * m) ∧
          v_g (l * m + j) = v_g (l * m) :=
  Iff.rfl

/-- Under Assumption 3 (`IsPiecewiseConstantDisturbance`) and piecewise-constant external reference
`Q_g^{\mathrm{ref}}`, strong convexity of `\eqref{optimizationproblem}` implies that the optimal
trajectory `\bar{Q}_g^\star(k)` remains constant across each OFO sampling window
`[lm, lm + m - 1]` (`CDC2025.tex:124`). -/
theorem ofoMinimizer_piecewiseConstant {R_g L_g ω₀ v_dc_ref i_g_max γ : ℝ} {m : ℕ}
    {P_g_star Q_g_ref Q_bar : ℕ → ℝ} {v_g : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hγ : 0 ≤ γ)
    (hpc : IsPiecewiseConstantDisturbance m P_g_star v_g)
    (href : ∀ (l j : ℕ), j < m → Q_g_ref (l * m + j) = Q_g_ref (l * m))
    (hv : ∀ k, v_g k ≠ 0)
    (hopt : ∀ k,
      Q_bar k ∈ ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k) ∧
      IsMinOn (ofoReducedObjective γ (Q_g_ref k) (P_g_star k) (v_g k))
        (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k)) (Q_bar k))
    (l j : ℕ) (hj : j < m) :
    Q_bar (l * m + j) = Q_bar (l * m) := by
  obtain ⟨hP, hv_eq⟩ := hpc l j hj
  have hQref := href l j hj
  have huniq := existsUnique_ofoMinimizer (R_g := R_g) (L_g := L_g) (ω₀ := ω₀)
    (v_dc_ref := v_dc_ref) (i_g_max := i_g_max) hγ (Q_g_ref (l * m)) (P_g_star (l * m))
    (hv (l * m)) ⟨Q_bar (l * m), (hopt (l * m)).1⟩
  have hmem_j : Q_bar (l * m + j) ∈
      ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star (l * m)) (v_g (l * m)) ∧
      IsMinOn (ofoReducedObjective γ (Q_g_ref (l * m)) (P_g_star (l * m)) (v_g (l * m)))
        (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star (l * m)) (v_g (l * m)))
        (Q_bar (l * m + j)) := by
    have h := hopt (l * m + j)
    rwa [hP, hv_eq, hQref] at h
  exact huniq.unique hmem_j (hopt (l * m))

/-! ### Theorem 1: One-period contractive error recursion -/

/-- Holding property across non-trigger steps: `Q_g^\star((l+1)m) = Q_g^\star(lm + 1)`
(`CDC2025.tex:124–127`, `176`). -/
private theorem ofoTrajectory_hold_period {R_g L_g ω₀ v_dc_ref i_g_max γ : ℝ} {m : ℕ}
    {P_g_star Q_g_ref μ Q_g_star : ℕ → ℝ} {v_g i_g : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hm : 0 < m)
    (htraj : IsOfoTrajectory R_g L_g ω₀ v_dc_ref i_g_max γ m P_g_star Q_g_ref μ v_g i_g Q_g_star)
    (hpc : IsPiecewiseConstantDisturbance m P_g_star v_g) (l : ℕ) :
    Q_g_star ((l + 1) * m) = Q_g_star (l * m + 1) := by
  have hstep1 : Q_g_star (l * m + 1) =
      Optimization.metricProj
        (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star (l * m)) (v_g (l * m)))
        (Q_g_star (l * m) -
          μ (l * m) * ofoTrigger m (l * m) *
            ofoCompositeGrad γ (Q_g_ref (l * m)) (v_g (l * m))
              (i_g (l * m + 1)) (Q_g_star (l * m))) :=
    (isOfoTrajectory_iff ..).mp htraj (l * m)
  have hhold : ∀ j : ℕ, 1 ≤ j → j ≤ m → Q_g_star (l * m + j) = Q_g_star (l * m + 1) := by
    intro j hj1 hjm
    induction j with
    | zero => omega
    | succ j ih =>
      rcases Nat.eq_zero_or_pos j with rfl | hj_pos
      · rfl
      · have hj_lt : j < m := by omega
        have h_ih : Q_g_star (l * m + j) = Q_g_star (l * m + 1) := ih (by omega) hj_lt.le
        have hndvd : ¬ m ∣ (l * m + j) := by
          rw [Nat.dvd_add_right (dvd_mul_left m l)]
          exact Nat.not_dvd_of_pos_of_lt hj_pos hj_lt
        have htrig : ofoTrigger m (l * m + j) = 0 := ofoTrigger_of_not_dvd hndvd
        have hpc_j := hpc l j hj_lt
        have hstep := (isOfoTrajectory_iff ..).mp htraj (l * m + j)
        rw [htrig, mul_zero, zero_mul, sub_zero, hpc_j.1, hpc_j.2, h_ih] at hstep
        rw [← Nat.add_assoc, hstep, hstep1, Optimization.metricProj_idem]
  have heq_idx : (l + 1) * m = l * m + m := by ring
  rw [heq_idx]
  exact hhold m hm le_rfl

/-- Non-trigger error monotonicity (`\eqref{notriggereqn}`, `CDC2025.tex:125–127`): between OFO
trigger instants (`1 ≤ j` and `j + 1 < m`), `\psi(lm + j + 1) \le \psi(lm + j)` (in fact equal).
-/
theorem ofoError_le_of_not_trigger {R_g L_g ω₀ v_dc_ref i_g_max γ : ℝ} {m : ℕ}
    {P_g_star Q_g_ref μ Q_g_star Q_bar : ℕ → ℝ} {v_g i_g : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hγ : 0 ≤ γ)
    (htraj : IsOfoTrajectory R_g L_g ω₀ v_dc_ref i_g_max γ m P_g_star Q_g_ref μ v_g i_g Q_g_star)
    (hpc : IsPiecewiseConstantDisturbance m P_g_star v_g)
    (href : ∀ (l j : ℕ), j < m → Q_g_ref (l * m + j) = Q_g_ref (l * m))
    (hv : ∀ k, v_g k ≠ 0)
    (hopt : ∀ k,
      Q_bar k ∈ ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k) ∧
      IsMinOn (ofoReducedObjective γ (Q_g_ref k) (P_g_star k) (v_g k))
        (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k)) (Q_bar k))
    (l j : ℕ) (hj1 : 1 ≤ j) (hjm : j + 1 < m) :
    ofoError Q_g_star Q_bar (l * m + j + 1) ≤ ofoError Q_g_star Q_bar (l * m + j) := by
  have hj_lt : j < m := by omega
  have hQbar_j : Q_bar (l * m + j) = Q_bar (l * m) :=
    ofoMinimizer_piecewiseConstant hγ hpc href hv hopt l j hj_lt
  have hQbar_j1 : Q_bar (l * m + j + 1) = Q_bar (l * m) := by
    rw [Nat.add_assoc]
    exact ofoMinimizer_piecewiseConstant hγ hpc href hv hopt l (j + 1) hjm
  have hpc_j := hpc l j hj_lt
  have hndvd : ¬ m ∣ (l * m + j) := by
    rw [Nat.dvd_add_right (dvd_mul_left m l)]
    exact Nat.not_dvd_of_pos_of_lt (by omega) hj_lt
  have hprev : ∃ x, Q_g_star (l * m + j) =
      Optimization.metricProj
        (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star (l * m)) (v_g (l * m))) x := by
    have hpc_prev := hpc l (j - 1) (by omega)
    have hstep := (isOfoTrajectory_iff ..).mp htraj (l * m + (j - 1))
    rw [show l * m + (j - 1) + 1 = l * m + j by omega, hpc_prev.1, hpc_prev.2] at hstep
    exact ⟨_, hstep⟩
  obtain ⟨x, hx⟩ := hprev
  have hQeq : Q_g_star (l * m + j + 1) = Q_g_star (l * m + j) := by
    have hstep := (isOfoTrajectory_iff ..).mp htraj (l * m + j)
    rw [ofoTrigger_of_not_dvd hndvd, mul_zero, zero_mul, sub_zero, hpc_j.1, hpc_j.2] at hstep
    rw [hstep, hx, Optimization.metricProj_idem]
  rw [ofoError_def, ofoError_def, hQeq, hQbar_j, hQbar_j1]

/-- General-step-size trigger-step contraction bound (`CDC2025.tex:132–166`):
`|Q_g^\star(lm + 1) - \bar{Q}_g^\star(lm)| \le |\epsilon(lm)| \psi(lm) +
C_1 (\mu(lm) / \|v_g(lm)\|) \|i_g(lm) - i_g^\star(lm)\| e^{-C_2}` for any `0 \le \mu(lm)`. -/
private theorem trigger_step_bound_general_mu {R_g L_g ω₀ v_dc_ref i_g_max γ C_1 C_2 : ℝ} {m : ℕ}
    {P_g_star Q_g_ref μ Q_g_star Q_bar : ℕ → ℝ} {v_g i_g : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hm : 0 < m)
    (htraj : IsOfoTrajectory R_g L_g ω₀ v_dc_ref i_g_max γ m P_g_star Q_g_ref μ v_g i_g Q_g_star)
    (hpi : IsInnerLoopExpStable m C_1 C_2 P_g_star Q_g_star v_g i_g)
    (hv : ∀ k, v_g k ≠ 0) (hμ_nn : ∀ k, 0 ≤ μ k)
    (hopt : ∀ k,
      Q_bar k ∈ ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k) ∧
      IsMinOn (ofoReducedObjective γ (Q_g_ref k) (P_g_star k) (v_g k))
        (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k)) (Q_bar k))
    (l : ℕ) :
    |Q_g_star (l * m + 1) - Q_bar (l * m)| ≤
      |ofoContractionRate γ (μ (l * m)) (v_g (l * m))| * ofoError Q_g_star Q_bar (l * m) +
        C_1 * (μ (l * m) / ‖v_g (l * m)‖) *
          ‖i_g (l * m) - steadyStateCurrent (P_g_star (l * m)) (Q_g_star (l * m)) (v_g (l * m))‖ *
          Real.exp (-C_2) := by
  set k := l * m
  set Ω := ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k)
  set i_star := steadyStateCurrent (P_g_star k) (Q_g_star k) (v_g k)
  set i_bar := steadyStateCurrent (P_g_star k) (Q_bar k) (v_g k)
  have hμk_nn : 0 ≤ μ k := hμ_nn k
  have htrig : ofoTrigger m k = 1 := ofoTrigger_of_dvd (dvd_mul_left m l)
  have hpgd : Q_g_star (k + 1) =
      Optimization.metricProj Ω
        (Q_g_star k - μ k * ofoCompositeGrad γ (Q_g_ref k) (v_g k) (i_g (k + 1)) (Q_g_star k)) := by
    have h := (isOfoTrajectory_iff ..).mp htraj k
    rwa [htrig, mul_one] at h
  have hstat : Q_bar k =
      Optimization.metricProj Ω
        (Q_bar k - μ k * ofoCompositeGrad γ (Q_g_ref k) (v_g k) i_bar (Q_bar k)) :=
    ofoMinimizer_eq_metricProj_sub_smul_compositeGrad
      γ (Q_g_ref k) (P_g_star k) (Q_bar k) hμk_nn (hv k) (hopt k).1 (hopt k).2
  have hproj : |Q_g_star (k + 1) - Q_bar k| ≤
      |(Q_g_star k - μ k * ofoCompositeGrad γ (Q_g_ref k) (v_g k) (i_g (k + 1)) (Q_g_star k)) -
        (Q_bar k - μ k * ofoCompositeGrad γ (Q_g_ref k) (v_g k) i_bar (Q_bar k))| := by
    rw [hpgd]
    conv_lhs => rw [hstat]
    rw [← Real.dist_eq, ← Real.dist_eq]
    simpa only [NNReal.coe_one, one_mul] using
      (Optimization.lipschitzWith_one_metricProj Ω).dist_le_mul _ _
  have hgrad_split :
      ofoCompositeGrad γ (Q_g_ref k) (v_g k) (i_g (k + 1)) (Q_g_star k) -
        ofoCompositeGrad γ (Q_g_ref k) (v_g k) i_bar (Q_bar k) =
      (γ + (‖v_g k‖ ^ 2)⁻¹) * (Q_g_star k - Q_bar k) +
        ⟪steadyStateSensitivity (v_g k), i_g (k + 1) - i_star⟫_ℝ := by
    have hss := ofoCompositeGrad_sub_steadyState
      γ (Q_g_ref k) (P_g_star k) (Q_g_star k) (Q_bar k) (hv k)
    have hmeas : ofoCompositeGrad γ (Q_g_ref k) (v_g k) (i_g (k + 1)) (Q_g_star k) -
        ofoCompositeGrad γ (Q_g_ref k) (v_g k) i_star (Q_g_star k) =
        ⟪steadyStateSensitivity (v_g k), i_g (k + 1) - i_star⟫_ℝ := by
      simp only [ofoCompositeGrad_def, inner_sub_right]
      ring
    linarith
  have hdecomp :
      (Q_g_star k - μ k * ofoCompositeGrad γ (Q_g_ref k) (v_g k) (i_g (k + 1)) (Q_g_star k)) -
        (Q_bar k - μ k * ofoCompositeGrad γ (Q_g_ref k) (v_g k) i_bar (Q_bar k)) =
      ofoContractionRate γ (μ k) (v_g k) * (Q_g_star k - Q_bar k) -
        μ k * ⟪steadyStateSensitivity (v_g k), i_g (k + 1) - i_star⟫_ℝ := by
    rw [ofoContractionRate_def]
    linear_combination -μ k * hgrad_split
  have htri : |Q_g_star (k + 1) - Q_bar k| ≤
      |ofoContractionRate γ (μ k) (v_g k)| * ofoError Q_g_star Q_bar k +
        μ k * |⟪steadyStateSensitivity (v_g k), i_g (k + 1) - i_star⟫_ℝ| := by
    refine hproj.trans ?_
    rw [hdecomp, ofoError_def]
    calc
      |ofoContractionRate γ (μ k) (v_g k) * (Q_g_star k - Q_bar k) -
          μ k * ⟪steadyStateSensitivity (v_g k), i_g (k + 1) - i_star⟫_ℝ|
        ≤ |ofoContractionRate γ (μ k) (v_g k) * (Q_g_star k - Q_bar k)| +
            |μ k * ⟪steadyStateSensitivity (v_g k), i_g (k + 1) - i_star⟫_ℝ| := abs_sub _ _
      _ = |ofoContractionRate γ (μ k) (v_g k)| * |Q_g_star k - Q_bar k| +
            μ k * |⟪steadyStateSensitivity (v_g k), i_g (k + 1) - i_star⟫_ℝ| := by
          rw [abs_mul, abs_mul, abs_of_nonneg hμk_nn]
  have hcs : μ k * |⟪steadyStateSensitivity (v_g k), i_g (k + 1) - i_star⟫_ℝ| ≤
      (μ k / ‖v_g k‖) * ‖i_g (k + 1) - i_star‖ := by
    have hinner := abs_real_inner_le_norm (steadyStateSensitivity (v_g k)) (i_g (k + 1) - i_star)
    rw [norm_steadyStateSensitivity (hv k)] at hinner
    calc
      μ k * |⟪steadyStateSensitivity (v_g k), i_g (k + 1) - i_star⟫_ℝ|
        ≤ μ k * (‖v_g k‖⁻¹ * ‖i_g (k + 1) - i_star‖) :=
          mul_le_mul_of_nonneg_left hinner hμk_nn
      _ = (μ k / ‖v_g k‖) * ‖i_g (k + 1) - i_star‖ := by rw [div_eq_mul_inv]; ring
  have hpi1 : ‖i_g (k + 1) - i_star‖ ≤ C_1 * ‖i_g k - i_star‖ * Real.exp (-C_2) := by
    have h := hpi l 1 hm
    simpa [Nat.cast_one, mul_one] using h
  have hT2 : μ k * |⟪steadyStateSensitivity (v_g k), i_g (k + 1) - i_star⟫_ℝ| ≤
      C_1 * (μ k / ‖v_g k‖) * ‖i_g k - i_star‖ * Real.exp (-C_2) := by
    have hfac_nn : 0 ≤ μ k / ‖v_g k‖ := div_nonneg hμk_nn (norm_nonneg _)
    calc
      μ k * |⟪steadyStateSensitivity (v_g k), i_g (k + 1) - i_star⟫_ℝ|
        ≤ (μ k / ‖v_g k‖) * ‖i_g (k + 1) - i_star‖ := hcs
      _ ≤ (μ k / ‖v_g k‖) * (C_1 * ‖i_g k - i_star‖ * Real.exp (-C_2)) :=
          mul_le_mul_of_nonneg_left hpi1 hfac_nn
      _ = C_1 * (μ k / ‖v_g k‖) * ‖i_g k - i_star‖ * Real.exp (-C_2) := by ring
  linarith

/-- General-step-size form of **Theorem 1** (`\label{maintheorem}`, `CDC2025.tex:166–176`):
valid for any nonnegative learning-rate schedule `\mu(k) \ge 0` without specializing
`\mu(k) = C_3 \|v_g(k)\|^2`. -/
theorem theorem1_ofo_recursive_bound_general_mu {R_g L_g ω₀ v_dc_ref i_g_max γ C_1 C_2 : ℝ} {m : ℕ}
    {P_g_star Q_g_ref μ Q_g_star Q_bar : ℕ → ℝ} {v_g i_g : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hm : 0 < m)
    (htraj : IsOfoTrajectory R_g L_g ω₀ v_dc_ref i_g_max γ m P_g_star Q_g_ref μ v_g i_g Q_g_star)
    (hpi : IsInnerLoopExpStable m C_1 C_2 P_g_star Q_g_star v_g i_g)
    (hpc : IsPiecewiseConstantDisturbance m P_g_star v_g)
    (hv : ∀ k, v_g k ≠ 0) (hμ_nn : ∀ k, 0 ≤ μ k)
    (hopt : ∀ k,
      Q_bar k ∈ ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k) ∧
      IsMinOn (ofoReducedObjective γ (Q_g_ref k) (P_g_star k) (v_g k))
        (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k)) (Q_bar k))
    (l : ℕ) :
    ofoError Q_g_star Q_bar ((l + 1) * m) ≤
      |ofoContractionRate γ (μ (l * m)) (v_g (l * m))| * ofoError Q_g_star Q_bar (l * m) +
        |Q_bar (l * m) - Q_bar ((l + 1) * m)| +
        C_1 * (μ (l * m) / ‖v_g (l * m)‖) *
          ‖i_g (l * m) - steadyStateCurrent (P_g_star (l * m)) (Q_g_star (l * m)) (v_g (l * m))‖ *
          Real.exp (-C_2) := by
  rw [ofoError_def, ofoTrajectory_hold_period hm htraj hpc l]
  have htri : |Q_g_star (l * m + 1) - Q_bar ((l + 1) * m)| ≤
      |Q_g_star (l * m + 1) - Q_bar (l * m)| + |Q_bar (l * m) - Q_bar ((l + 1) * m)| := by
    simpa [sub_add_sub_cancel] using
      abs_add_le (Q_g_star (l * m + 1) - Q_bar (l * m)) (Q_bar (l * m) - Q_bar ((l + 1) * m))
  have htrig := trigger_step_bound_general_mu hm htraj hpi hv hμ_nn hopt l
  linarith

/-- **Theorem 1 (`\label{maintheorem}`, `\eqref{convergence}`, `control.tex:330–340`)**:
One-period recursive error bound for the closed-loop OFO outer loop with PI-regulated inner loop
under piecewise-constant disturbances over each sampling period `m`. -/
theorem theorem1_ofo_recursive_bound {R_g L_g ω₀ v_dc_ref i_g_max γ C_1 C_2 C_3 : ℝ} {m : ℕ}
    {P_g_star Q_g_ref μ Q_g_star Q_bar : ℕ → ℝ} {v_g i_g : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hm : 0 < m) (hC3 : 0 < C_3)
    (htraj : IsOfoTrajectory R_g L_g ω₀ v_dc_ref i_g_max γ m P_g_star Q_g_ref μ v_g i_g Q_g_star)
    (hpi : IsInnerLoopExpStable m C_1 C_2 P_g_star Q_g_star v_g i_g)
    (hpc : IsPiecewiseConstantDisturbance m P_g_star v_g)
    (hv : ∀ k, v_g k ≠ 0) (hμ : ∀ k, μ k = C_3 * ‖v_g k‖ ^ 2)
    (hopt : ∀ k,
      Q_bar k ∈ ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k) ∧
      IsMinOn (ofoReducedObjective γ (Q_g_ref k) (P_g_star k) (v_g k))
        (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k)) (Q_bar k))
    (l : ℕ) :
    ofoError Q_g_star Q_bar ((l + 1) * m) ≤
      |ofoContractionRate γ (μ (l * m)) (v_g (l * m))| * ofoError Q_g_star Q_bar (l * m) +
        |Q_bar (l * m) - Q_bar ((l + 1) * m)| +
        C_1 * C_3 * ‖v_g (l * m)‖ *
          ‖i_g (l * m) - steadyStateCurrent (P_g_star (l * m)) (Q_g_star (l * m)) (v_g (l * m))‖ *
          Real.exp (-C_2) := by
  have hμ_nn : ∀ k, 0 ≤ μ k := fun k ↦ by rw [hμ k]; positivity
  have hgen := theorem1_ofo_recursive_bound_general_mu hm htraj hpi hpc hv hμ_nn hopt l
  have hv_ne : ‖v_g (l * m)‖ ≠ 0 := norm_ne_zero_iff.mpr (hv (l * m))
  have hcoeff : μ (l * m) / ‖v_g (l * m)‖ = C_3 * ‖v_g (l * m)‖ := by
    rw [hμ (l * m)]; field_simp [hv_ne]
  rw [hcoeff] at hgen
  linarith

/-- Specialization of Theorem 1 with the full paper step-size condition
`0 ≤ γ`, `0 < C_3 < 2 / (1 + γ v_{g,\max}^2)`, and `‖v_g(k)‖ ≤ v_{g,\max}` guaranteeing
strict contraction `|ε(lm)| < 1` (`control.tex:330–340`). -/
theorem theorem1_ofo_recursive_bound_contractive {R_g L_g ω₀ v_dc_ref i_g_max γ C_1 C_2 C_3
    v_g_max : ℝ} {m : ℕ} {P_g_star Q_g_ref μ Q_g_star Q_bar : ℕ → ℝ}
    {v_g i_g : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hC3 : 0 < C_3) (hC3_lt : C_3 < 2 / (1 + γ * v_g_max ^ 2))
    (hv_le : ∀ k, ‖v_g k‖ ≤ v_g_max)
    (htraj : IsOfoTrajectory R_g L_g ω₀ v_dc_ref i_g_max γ m P_g_star Q_g_ref μ v_g i_g Q_g_star)
    (hpi : IsInnerLoopExpStable m C_1 C_2 P_g_star Q_g_star v_g i_g)
    (hpc : IsPiecewiseConstantDisturbance m P_g_star v_g)
    (hv : ∀ k, v_g k ≠ 0) (hμ : ∀ k, μ k = C_3 * ‖v_g k‖ ^ 2)
    (hopt : ∀ k,
      Q_bar k ∈ ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k) ∧
      IsMinOn (ofoReducedObjective γ (Q_g_ref k) (P_g_star k) (v_g k))
        (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k)) (Q_bar k))
    (l : ℕ) :
    |ofoContractionRate γ (μ (l * m)) (v_g (l * m))| < 1 ∧
      ofoError Q_g_star Q_bar ((l + 1) * m) ≤
        |ofoContractionRate γ (μ (l * m)) (v_g (l * m))| * ofoError Q_g_star Q_bar (l * m) +
          |Q_bar (l * m) - Q_bar ((l + 1) * m)| +
          C_1 * C_3 * ‖v_g (l * m)‖ *
            ‖i_g (l * m) -
              steadyStateCurrent (P_g_star (l * m)) (Q_g_star (l * m)) (v_g (l * m))‖ *
            Real.exp (-C_2) :=
  ⟨abs_ofoContractionRate_le (hμ (l * m)) hγ hC3 hC3_lt (hv (l * m)) (hv_le (l * m)),
    theorem1_ofo_recursive_bound hm hC3 htraj hpi hpc hv hμ hopt l⟩

/-- Specialization of Theorem 1 when `0 \le \epsilon(lm)`, matching `\eqref{convergence}`
verbatim (`control.tex:335–337`). -/
theorem theorem1_ofo_recursive_bound_nonneg {R_g L_g ω₀ v_dc_ref i_g_max γ C_1 C_2 C_3 : ℝ}
    {m : ℕ} {P_g_star Q_g_ref μ Q_g_star Q_bar : ℕ → ℝ} {v_g i_g : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hm : 0 < m) (hC3 : 0 < C_3)
    (htraj : IsOfoTrajectory R_g L_g ω₀ v_dc_ref i_g_max γ m P_g_star Q_g_ref μ v_g i_g Q_g_star)
    (hpi : IsInnerLoopExpStable m C_1 C_2 P_g_star Q_g_star v_g i_g)
    (hpc : IsPiecewiseConstantDisturbance m P_g_star v_g)
    (hv : ∀ k, v_g k ≠ 0) (hμ : ∀ k, μ k = C_3 * ‖v_g k‖ ^ 2)
    (hopt : ∀ k,
      Q_bar k ∈ ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k) ∧
      IsMinOn (ofoReducedObjective γ (Q_g_ref k) (P_g_star k) (v_g k))
        (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k)) (Q_bar k))
    (l : ℕ) (hε : 0 ≤ ofoContractionRate γ (μ (l * m)) (v_g (l * m))) :
    ofoError Q_g_star Q_bar ((l + 1) * m) ≤
      ofoContractionRate γ (μ (l * m)) (v_g (l * m)) * ofoError Q_g_star Q_bar (l * m) +
        |Q_bar (l * m) - Q_bar ((l + 1) * m)| +
        C_1 * C_3 * ‖v_g (l * m)‖ *
          ‖i_g (l * m) - steadyStateCurrent (P_g_star (l * m)) (Q_g_star (l * m)) (v_g (l * m))‖ *
          Real.exp (-C_2) := by
  have h := theorem1_ofo_recursive_bound hm hC3 htraj hpi hpc hv hμ hopt l
  rwa [abs_of_nonneg hε] at h

/-! ### Recursive unrolling and inner-loop transient bounds -/

/-- Recursive unrolling of Theorem 1 over `l` outer-loop sampling periods
(`\eqref{recursivetracing}`, `CDC2025.tex:178–179`). -/
theorem ofoError_unroll {R_g L_g ω₀ v_dc_ref i_g_max γ C_1 C_2 C_3 ε_max ΔQ_max v_g_max : ℝ}
    {m : ℕ} {P_g_star Q_g_ref μ Q_g_star Q_bar : ℕ → ℝ} {v_g i_g : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hm : 0 < m) (hC1 : 0 ≤ C_1) (hC3 : 0 < C_3)
    (htraj : IsOfoTrajectory R_g L_g ω₀ v_dc_ref i_g_max γ m P_g_star Q_g_ref μ v_g i_g Q_g_star)
    (hpi : IsInnerLoopExpStable m C_1 C_2 P_g_star Q_g_star v_g i_g)
    (hpc : IsPiecewiseConstantDisturbance m P_g_star v_g)
    (hv : ∀ k, v_g k ≠ 0) (hμ : ∀ k, μ k = C_3 * ‖v_g k‖ ^ 2)
    (hopt : ∀ k,
      Q_bar k ∈ ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k) ∧
      IsMinOn (ofoReducedObjective γ (Q_g_ref k) (P_g_star k) (v_g k))
        (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k)) (Q_bar k))
    (hε_nonneg : 0 ≤ ε_max)
    (hε_le : ∀ l, |ofoContractionRate γ (μ (l * m)) (v_g (l * m))| ≤ ε_max)
    (hΔQ_le : ∀ l, |Q_bar (l * m) - Q_bar ((l + 1) * m)| ≤ ΔQ_max)
    (hv_le : ∀ l, ‖v_g (l * m)‖ ≤ v_g_max) (l : ℕ) :
    ofoError Q_g_star Q_bar (l * m) ≤
      ε_max ^ l * ofoError Q_g_star Q_bar 0 +
        ΔQ_max * (∑ t ∈ Finset.range l, ε_max ^ (l - t - 1)) +
        C_1 * C_3 * v_g_max * Real.exp (-C_2) *
          (∑ t ∈ Finset.range l, ε_max ^ (l - t - 1) *
            ‖i_g (t * m) -
              steadyStateCurrent (P_g_star (t * m)) (Q_g_star (t * m)) (v_g (t * m))‖) := by
  induction l with
  | zero => simp
  | succ l ih =>
    have hrec := theorem1_ofo_recursive_bound hm hC3 htraj hpi hpc hv hμ hopt l
    have h1 : |ofoContractionRate γ (μ (l * m)) (v_g (l * m))| * ofoError Q_g_star Q_bar (l * m) ≤
        ε_max * ofoError Q_g_star Q_bar (l * m) :=
      mul_le_mul_of_nonneg_right (hε_le l) (ofoError_nonneg _ _ _)
    have h2 : C_1 * C_3 * ‖v_g (l * m)‖ *
        ‖i_g (l * m) - steadyStateCurrent (P_g_star (l * m)) (Q_g_star (l * m)) (v_g (l * m))‖ *
        Real.exp (-C_2) ≤
        C_1 * C_3 * v_g_max * Real.exp (-C_2) *
          ‖i_g (l * m) -
            steadyStateCurrent (P_g_star (l * m)) (Q_g_star (l * m)) (v_g (l * m))‖ := by
      have hfac : 0 ≤ C_1 * C_3 *
          ‖i_g (l * m) - steadyStateCurrent (P_g_star (l * m)) (Q_g_star (l * m)) (v_g (l * m))‖ *
          Real.exp (-C_2) := by positivity
      calc
        C_1 * C_3 * ‖v_g (l * m)‖ *
            ‖i_g (l * m) - steadyStateCurrent (P_g_star (l * m)) (Q_g_star (l * m)) (v_g (l * m))‖ *
            Real.exp (-C_2)
          = ‖v_g (l * m)‖ * (C_1 * C_3 *
              ‖i_g (l * m) -
                steadyStateCurrent (P_g_star (l * m)) (Q_g_star (l * m)) (v_g (l * m))‖ *
              Real.exp (-C_2)) := by ring
        _ ≤ v_g_max * (C_1 * C_3 *
              ‖i_g (l * m) -
                steadyStateCurrent (P_g_star (l * m)) (Q_g_star (l * m)) (v_g (l * m))‖ *
              Real.exp (-C_2)) := mul_le_mul_of_nonneg_right (hv_le l) hfac
        _ = C_1 * C_3 * v_g_max * Real.exp (-C_2) *
              ‖i_g (l * m) -
                steadyStateCurrent (P_g_star (l * m)) (Q_g_star (l * m)) (v_g (l * m))‖ := by
            ring
    have hstep : ofoError Q_g_star Q_bar ((l + 1) * m) ≤
        ε_max * ofoError Q_g_star Q_bar (l * m) + ΔQ_max +
          C_1 * C_3 * v_g_max * Real.exp (-C_2) *
            ‖i_g (l * m) -
              steadyStateCurrent (P_g_star (l * m)) (Q_g_star (l * m)) (v_g (l * m))‖ := by
      linarith [hΔQ_le l]
    have hmul_ih := mul_le_mul_of_nonneg_left ih hε_nonneg
    have hsum1 : ε_max * (∑ t ∈ Finset.range l, ε_max ^ (l - t - 1)) + 1 =
        ∑ t ∈ Finset.range (l + 1), ε_max ^ (l + 1 - t - 1) := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      have hcongr : ∑ t ∈ Finset.range l, ε_max * ε_max ^ (l - t - 1) =
          ∑ t ∈ Finset.range l, ε_max ^ (l + 1 - t - 1) := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hlt : t < l := Finset.mem_range.mp ht
        have hexp : l + 1 - t - 1 = (l - t - 1) + 1 := by omega
        rw [hexp, pow_succ']
      rw [hcongr]
      simp
    have hsum2 : ε_max * (∑ t ∈ Finset.range l, ε_max ^ (l - t - 1) *
          ‖i_g (t * m) - steadyStateCurrent (P_g_star (t * m)) (Q_g_star (t * m)) (v_g (t * m))‖) +
        ‖i_g (l * m) - steadyStateCurrent (P_g_star (l * m)) (Q_g_star (l * m)) (v_g (l * m))‖ =
        ∑ t ∈ Finset.range (l + 1), ε_max ^ (l + 1 - t - 1) *
          ‖i_g (t * m) -
            steadyStateCurrent (P_g_star (t * m)) (Q_g_star (t * m)) (v_g (t * m))‖ := by
      rw [Finset.sum_range_succ, Finset.mul_sum]
      have hcongr : ∑ t ∈ Finset.range l, ε_max * (ε_max ^ (l - t - 1) *
            ‖i_g (t * m) -
              steadyStateCurrent (P_g_star (t * m)) (Q_g_star (t * m)) (v_g (t * m))‖) =
          ∑ t ∈ Finset.range l, ε_max ^ (l + 1 - t - 1) *
            ‖i_g (t * m) -
              steadyStateCurrent (P_g_star (t * m)) (Q_g_star (t * m)) (v_g (t * m))‖ := by
        refine Finset.sum_congr rfl fun t ht ↦ ?_
        have hlt : t < l := Finset.mem_range.mp ht
        have hexp : l + 1 - t - 1 = (l - t - 1) + 1 := by omega
        rw [hexp, pow_succ']
        ring
      rw [hcongr]
      simp
    calc
      ofoError Q_g_star Q_bar ((l + 1) * m)
        ≤ ε_max * (ε_max ^ l * ofoError Q_g_star Q_bar 0 +
            ΔQ_max * (∑ t ∈ Finset.range l, ε_max ^ (l - t - 1)) +
            C_1 * C_3 * v_g_max * Real.exp (-C_2) *
              (∑ t ∈ Finset.range l, ε_max ^ (l - t - 1) *
                ‖i_g (t * m) -
                  steadyStateCurrent (P_g_star (t * m)) (Q_g_star (t * m)) (v_g (t * m))‖)) +
          ΔQ_max + C_1 * C_3 * v_g_max * Real.exp (-C_2) *
            ‖i_g (l * m) -
              steadyStateCurrent (P_g_star (l * m)) (Q_g_star (l * m)) (v_g (l * m))‖ := by
          linarith
      _ = (ε_max * ε_max ^ l) * ofoError Q_g_star Q_bar 0 +
            ΔQ_max * (ε_max * (∑ t ∈ Finset.range l, ε_max ^ (l - t - 1)) + 1) +
            C_1 * C_3 * v_g_max * Real.exp (-C_2) *
              (ε_max * (∑ t ∈ Finset.range l, ε_max ^ (l - t - 1) *
                ‖i_g (t * m) -
                  steadyStateCurrent (P_g_star (t * m)) (Q_g_star (t * m)) (v_g (t * m))‖) +
                ‖i_g (l * m) -
                  steadyStateCurrent (P_g_star (l * m)) (Q_g_star (l * m)) (v_g (l * m))‖) := by
          ring
      _ = ε_max ^ (l + 1) * ofoError Q_g_star Q_bar 0 +
            ΔQ_max * (∑ t ∈ Finset.range (l + 1), ε_max ^ (l + 1 - t - 1)) +
            C_1 * C_3 * v_g_max * Real.exp (-C_2) *
              (∑ t ∈ Finset.range (l + 1), ε_max ^ (l + 1 - t - 1) *
                ‖i_g (t * m) -
                  steadyStateCurrent (P_g_star (t * m)) (Q_g_star (t * m)) (v_g (t * m))‖) := by
          rw [← pow_succ', hsum1, hsum2]

/-- Inner-loop transient bound across periodic OFO set-point updates (`\eqref{transients}`,
`CDC2025.tex:185–188`): with `r = C_1 e^{-C_2 m} \in [0, 1)`, the inner-loop tracking error at
sample `tm` decays geometrically up to the steady-state jump diameter `2 i_{g,\max}`. -/
theorem innerLoop_transient_bound {C_1 C_2 i_g_max : ℝ} {m : ℕ}
    {P_g_star Q_g_star : ℕ → ℝ} {v_g i_g : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hpi : IsInnerLoopExpStable m C_1 C_2 P_g_star Q_g_star v_g i_g)
    (hcur : ∀ k, ‖steadyStateCurrent (P_g_star k) (Q_g_star k) (v_g k)‖ ≤ i_g_max)
    (hr_nonneg : 0 ≤ C_1 * Real.exp (-C_2 * (m : ℝ)))
    (hr_lt_one : C_1 * Real.exp (-C_2 * (m : ℝ)) < 1) (t : ℕ) :
    ‖i_g (t * m) - steadyStateCurrent (P_g_star (t * m)) (Q_g_star (t * m)) (v_g (t * m))‖ ≤
      (C_1 * Real.exp (-C_2 * (m : ℝ))) ^ t *
        ‖i_g 0 - steadyStateCurrent (P_g_star 0) (Q_g_star 0) (v_g 0)‖ +
        2 * i_g_max *
          ((1 - (C_1 * Real.exp (-C_2 * (m : ℝ))) ^ t) /
            (1 - C_1 * Real.exp (-C_2 * (m : ℝ)))) := by
  set r := C_1 * Real.exp (-C_2 * (m : ℝ))
  have h1r_ne : 1 - r ≠ 0 := sub_ne_zero.mpr hr_lt_one.ne'
  induction t with
  | zero => simp
  | succ t ih =>
    set i_prev := steadyStateCurrent (P_g_star (t * m)) (Q_g_star (t * m)) (v_g (t * m))
    set i_next :=
      steadyStateCurrent (P_g_star ((t + 1) * m)) (Q_g_star ((t + 1) * m)) (v_g ((t + 1) * m))
    have hidx : (t + 1) * m = t * m + m := by ring
    have htri : ‖i_g ((t + 1) * m) - i_next‖ ≤
        ‖i_g (t * m + m) - i_prev‖ + ‖i_prev - i_next‖ := by
      rw [hidx]
      simpa [sub_add_sub_cancel] using norm_add_le (i_g (t * m + m) - i_prev) (i_prev - i_next)
    have hdecay : ‖i_g (t * m + m) - i_prev‖ ≤ r * ‖i_g (t * m) - i_prev‖ := by
      have h := hpi t m le_rfl
      linarith [show C_1 * ‖i_g (t * m) - i_prev‖ * Real.exp (-C_2 * (m : ℝ)) =
        r * ‖i_g (t * m) - i_prev‖ by dsimp [r]; ring]
    have hjump : ‖i_prev - i_next‖ ≤ 2 * i_g_max := by
      calc
        ‖i_prev - i_next‖ ≤ ‖i_prev‖ + ‖i_next‖ := norm_sub_le i_prev i_next
        _ ≤ i_g_max + i_g_max := add_le_add (hcur (t * m)) (hcur ((t + 1) * m))
        _ = 2 * i_g_max := by ring
    have hstep : ‖i_g ((t + 1) * m) - i_next‖ ≤ r * ‖i_g (t * m) - i_prev‖ + 2 * i_g_max := by
      linarith
    have hmul_ih := mul_le_mul_of_nonneg_left ih hr_nonneg
    have halg : r * ((1 - r ^ t) / (1 - r)) + 1 = (1 - r ^ (t + 1)) / (1 - r) := by
      field_simp [h1r_ne]
      ring
    calc
      ‖i_g ((t + 1) * m) - i_next‖
        ≤ r * (r ^ t * ‖i_g 0 - steadyStateCurrent (P_g_star 0) (Q_g_star 0) (v_g 0)‖ +
            2 * i_g_max * ((1 - r ^ t) / (1 - r))) + 2 * i_g_max := by linarith
      _ = (r * r ^ t) * ‖i_g 0 - steadyStateCurrent (P_g_star 0) (Q_g_star 0) (v_g 0)‖ +
            2 * i_g_max * (r * ((1 - r ^ t) / (1 - r)) + 1) := by ring
      _ = r ^ (t + 1) * ‖i_g 0 - steadyStateCurrent (P_g_star 0) (Q_g_star 0) (v_g 0)‖ +
            2 * i_g_max * ((1 - r ^ (t + 1)) / (1 - r)) := by rw [← pow_succ', halg]

/-! ### Corollary 1: Asymptotic convergence bound -/

/-- Reindexing of reversed finite geometric sums:
`\sum_{t < l} x^{l - t - 1} = \sum_{s < l} x^s`. -/
private theorem sum_range_pow_rev (x : ℝ) (l : ℕ) :
    (∑ t ∈ Finset.range l, x ^ (l - t - 1)) = ∑ s ∈ Finset.range l, x ^ s := by
  induction l with
  | zero => simp
  | succ l ih =>
    rw [Finset.sum_range_succ, Finset.sum_range_succ']
    simp_rw [pow_succ']
    rw [← Finset.mul_sum, ← ih]
    have hcongr : ∑ t ∈ Finset.range l, x ^ (l + 1 - t - 1) =
        ∑ t ∈ Finset.range l, x * x ^ (l - t - 1) := by
      refine Finset.sum_congr rfl fun t ht ↦ ?_
      have hlt : t < l := Finset.mem_range.mp ht
      have hexp : l + 1 - t - 1 = (l - t - 1) + 1 := by omega
      rw [hexp, pow_succ']
    rw [hcongr, Finset.mul_sum]
    simp

/-- Partial geometric sums converge to `(1 - x)⁻¹` for `0 \le x < 1`. -/
private theorem tendsto_sum_range_pow_rev {x : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1) :
    Filter.Tendsto (fun l ↦ ∑ t ∈ Finset.range l, x ^ (l - t - 1))
      Filter.atTop (nhds (1 - x)⁻¹) := by
  have hx_ne : x ≠ 1 := hx1.ne
  have heq : (fun l ↦ ∑ t ∈ Finset.range l, x ^ (l - t - 1)) =
      fun l ↦ (1 - x ^ l) / (1 - x) := by
    ext l
    rw [sum_range_pow_rev, geom_sum_eq hx_ne, ← neg_div_neg_eq, neg_sub, neg_sub]
  rw [heq]
  have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one hx0 hx1
  simpa [div_eq_mul_inv] using
    ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).div_const (1 - x)

/-- Linear-times-exponential decay `(l : ℝ) * q ^ (l - 1) \to 0` for `0 \le q < 1`. -/
private theorem tendsto_natCast_mul_pow_sub_one {q : ℝ} (hq0 : 0 ≤ q) (hq1 : q < 1) :
    Filter.Tendsto (fun l : ℕ ↦ (l : ℝ) * q ^ (l - 1)) Filter.atTop (nhds 0) := by
  rcases eq_or_lt_of_le hq0 with rfl | hq_pos
  · refine tendsto_atTop_of_eventually_const (i₀ := 2) fun l hl ↦ ?_
    have hsub : l - 1 ≠ 0 := by omega
    simp [zero_pow hsub]
  · set a := (1 + q) / 2
    have hqa : q < a := by dsimp [a]; linarith
    have ha1 : a < 1 := by dsimp [a]; linarith
    have ha_pos : 0 < a := by linarith
    set s := q / a
    have hs_pos : 0 < s := div_pos hq_pos ha_pos
    have hs_lt : s < 1 := (div_lt_one ha_pos).mpr hqa
    obtain ⟨N, hN⟩ := exists_nat_gt (s / (1 - s))
    have hN_pos : 0 < N := by
      have : 0 < s / (1 - s) := div_pos hs_pos (sub_pos.mpr hs_lt)
      exact Nat.cast_pos.mp (this.trans hN)
    have hmono : ∀ k : ℕ, N ≤ k → ((k + 1 : ℕ) : ℝ) * s ^ (k + 1) ≤ (k : ℝ) * s ^ k := by
      intro k hk
      have hk_pos : (0 : ℝ) < k := Nat.cast_pos.mpr (lt_of_lt_of_le hN_pos hk)
      have hk_ge : s / (1 - s) ≤ k := hN.le.trans (Nat.cast_le.mpr hk)
      have hs_mul : ((k : ℝ) + 1) * s ≤ k := by
        have h1 : s ≤ (k : ℝ) * (1 - s) := (div_le_iff₀ (sub_pos.mpr hs_lt)).mp hk_ge
        linarith
      rw [Nat.cast_add_one, pow_succ]
      calc
        ((k : ℝ) + 1) * (s ^ k * s) = (((k : ℝ) + 1) * s) * s ^ k := by ring
        _ ≤ (k : ℝ) * s ^ k := mul_le_mul_of_nonneg_right hs_mul (pow_nonneg hs_pos.le k)
    have hbound_s : ∀ k : ℕ, N ≤ k → (k : ℝ) * s ^ k ≤ (N : ℝ) * s ^ N := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih => exact (hmono k hk).trans ih
    set C := ((N : ℝ) * s ^ N) * a⁻¹
    have hC_nn : 0 ≤ C := by positivity
    have hev_le : ∀ᶠ l : ℕ in Filter.atTop, (l : ℝ) * q ^ (l - 1) ≤ (2 * C) * a ^ l := by
      rw [Filter.eventually_atTop]
      refine ⟨N + 1, fun l hl ↦ ?_⟩
      have hl1 : 1 ≤ l := by omega
      have hN_le : N ≤ l - 1 := by omega
      have hq_eq : q = s * a := by dsimp [s]; field_simp [ha_pos.ne']
      have hpow_a : a ^ (l - 1) = a ^ l * a⁻¹ := by
        conv_rhs => rw [← Nat.sub_add_cancel hl1, pow_succ]
        field_simp [ha_pos.ne']
      have hrewrite : (l : ℝ) * q ^ (l - 1) =
          (((l - 1 : ℕ) : ℝ) * s ^ (l - 1) + s ^ (l - 1)) * (a ^ l * a⁻¹) := by
        have hl_cast : (l : ℝ) = ((l - 1 : ℕ) : ℝ) + 1 := by
          rw [Nat.cast_sub hl1, Nat.cast_one]
          ring
        rw [hq_eq, mul_pow, hpow_a, hl_cast]
        ring
      have hs_pow_le : s ^ (l - 1) ≤ (N : ℝ) * s ^ N := by
        have hN_one : (1 : ℝ) ≤ N := Nat.one_le_cast.mpr hN_pos
        have hs_antitone : s ^ (l - 1) ≤ s ^ N := pow_le_pow_of_le_one hs_pos.le hs_lt.le hN_le
        nlinarith [pow_nonneg hs_pos.le N]
      rw [hrewrite]
      have hbracket : ((l - 1 : ℕ) : ℝ) * s ^ (l - 1) + s ^ (l - 1) ≤
          2 * ((N : ℝ) * s ^ N) := by
        linarith [hbound_s (l - 1) hN_le]
      have ha_fac : 0 ≤ a ^ l * a⁻¹ := by positivity
      calc
        (((l - 1 : ℕ) : ℝ) * s ^ (l - 1) + s ^ (l - 1)) * (a ^ l * a⁻¹)
          ≤ (2 * ((N : ℝ) * s ^ N)) * (a ^ l * a⁻¹) :=
            mul_le_mul_of_nonneg_right hbracket ha_fac
        _ = (2 * C) * a ^ l := by dsimp [C]; ring
    have h_upper : Filter.Tendsto (fun l : ℕ ↦ (2 * C) * a ^ l) Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one ha_pos.le ha1).const_mul (2 * C)
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds h_upper
      (Filter.Eventually.of_forall fun l ↦ by positivity) hev_le

/-- Discrete convolution of two geometric sequences decays to zero:
`\sum_{t < l} x^{l - t - 1} y^t \to 0` when `0 \le x < 1` and `0 \le y < 1`. -/
private theorem tendsto_geom_conv_zero {x y : ℝ} (hx0 : 0 ≤ x) (hx1 : x < 1)
    (hy0 : 0 ≤ y) (hy1 : y < 1) :
    Filter.Tendsto (fun l : ℕ ↦ ∑ t ∈ Finset.range l, x ^ (l - t - 1) * y ^ t)
      Filter.atTop (nhds 0) := by
  set q := max x y
  have hq0 : 0 ≤ q := le_max_of_le_left hx0
  have hq1 : q < 1 := max_lt hx1 hy1
  have hle : ∀ l : ℕ, ∑ t ∈ Finset.range l, x ^ (l - t - 1) * y ^ t ≤ (l : ℝ) * q ^ (l - 1) := by
    intro l
    have hterm : ∀ t ∈ Finset.range l, x ^ (l - t - 1) * y ^ t ≤ q ^ (l - 1) := by
      intro t ht
      have hlt : t < l := Finset.mem_range.mp ht
      have h1 : x ^ (l - t - 1) ≤ q ^ (l - t - 1) :=
        pow_le_pow_left₀ hx0 (le_max_left x y) _
      have h2 : y ^ t ≤ q ^ t :=
        pow_le_pow_left₀ hy0 (le_max_right x y) _
      have hexp : (l - t - 1) + t = l - 1 := by omega
      calc
        x ^ (l - t - 1) * y ^ t ≤ q ^ (l - t - 1) * q ^ t :=
          mul_le_mul h1 h2 (pow_nonneg hy0 t) (pow_nonneg hq0 _)
        _ = q ^ ((l - t - 1) + t) := (pow_add q _ _).symm
        _ = q ^ (l - 1) := by rw [hexp]
    calc
      ∑ t ∈ Finset.range l, x ^ (l - t - 1) * y ^ t
        ≤ ∑ _t ∈ Finset.range l, q ^ (l - 1) := Finset.sum_le_sum hterm
      _ = (l : ℝ) * q ^ (l - 1) := by simp
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_natCast_mul_pow_sub_one hq0 hq1)
    (fun l ↦ Finset.sum_nonneg fun t _ ↦ by positivity) hle

/-- **Corollary 1 (`\label{asymptoticresults}`, `control.tex:352–360`)**:
Asymptotic upper bound on `\limsup_{l \to \infty} \psi(lm)` under outer-loop contractivity
`\epsilon_{\max} < 1` and inner-loop time-scale separation `C_1 e^{-C_2 m} < 1`. -/
theorem corollary1_ofo_asymptotic_bound
    {R_g L_g ω₀ v_dc_ref i_g_max γ C_1 C_2 C_3 ε_max ΔQ_max v_g_max α_v α_q P_g_max v_g_nom : ℝ}
    {m : ℕ} {P_g_star Q_g_ref μ Q_g_star Q_bar : ℕ → ℝ} {v_g i_g : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hm : 0 < m) (hC1 : 0 ≤ C_1) (hC3 : 0 < C_3)
    (htraj : IsOfoTrajectory R_g L_g ω₀ v_dc_ref i_g_max γ m P_g_star Q_g_ref μ v_g i_g Q_g_star)
    (hpi : IsInnerLoopExpStable m C_1 C_2 P_g_star Q_g_star v_g i_g)
    (hpc : IsPiecewiseConstantDisturbance m P_g_star v_g)
    (hv : ∀ k, v_g k ≠ 0) (hμ : ∀ k, μ k = C_3 * ‖v_g k‖ ^ 2)
    (hopt : ∀ k,
      Q_bar k ∈ ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k) ∧
      IsMinOn (ofoReducedObjective γ (Q_g_ref k) (P_g_star k) (v_g k))
        (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k)) (Q_bar k))
    (hcur : ∀ k, ‖steadyStateCurrent (P_g_star k) (Q_g_star k) (v_g k)‖ ≤ i_g_max)
    (hε_nonneg : 0 ≤ ε_max) (hε_lt_one : ε_max < 1)
    (hε_le : ∀ l, |ofoContractionRate γ (μ (l * m)) (v_g (l * m))| ≤ ε_max)
    (hΔQ_le : ∀ l, |Q_bar (l * m) - Q_bar ((l + 1) * m)| ≤ ΔQ_max)
    (hv_le : ∀ l, ‖v_g (l * m)‖ ≤ v_g_max)
    (hr_nonneg : 0 ≤ C_1 * Real.exp (-C_2 * (m : ℝ)))
    (hr_lt_one : C_1 * Real.exp (-C_2 * (m : ℝ)) < 1)
    (hv_nom : v_g_nom ≠ 0)
    (hv_max_eq : v_g_max = α_v * v_g_nom)
    (hi_max_eq : i_g_max = α_q * P_g_max / v_g_nom) :
    Filter.limsup (fun l ↦ ofoError Q_g_star Q_bar (l * m)) Filter.atTop ≤
      (1 - ε_max)⁻¹ *
        (ΔQ_max +
          2 * C_1 * C_3 * α_v * α_q * P_g_max * Real.exp (-C_2) /
            (1 - C_1 * Real.exp (-C_2 * (m : ℝ)))) := by
  set r := C_1 * Real.exp (-C_2 * (m : ℝ))
  have h1r_pos : 0 < 1 - r := sub_pos.mpr hr_lt_one
  have hv_max_nn : 0 ≤ v_g_max := (norm_nonneg (v_g (0 * m))).trans (hv_le 0)
  have hi_max_nn : 0 ≤ i_g_max := (norm_nonneg _).trans (hcur 0)
  have hvi_prod : v_g_max * i_g_max = α_v * α_q * P_g_max := by
    rw [hv_max_eq, hi_max_eq]
    field_simp [hv_nom]
  set e0 := ‖i_g 0 - steadyStateCurrent (P_g_star 0) (Q_g_star 0) (v_g 0)‖
  set A := ΔQ_max + 2 * C_1 * C_3 * α_v * α_q * P_g_max * Real.exp (-C_2) / (1 - r)
  set B := C_1 * C_3 * v_g_max * Real.exp (-C_2) * e0
  set U : ℕ → ℝ := fun l ↦
    ε_max ^ l * ofoError Q_g_star Q_bar 0 +
      A * (∑ t ∈ Finset.range l, ε_max ^ (l - t - 1)) +
      B * (∑ t ∈ Finset.range l, ε_max ^ (l - t - 1) * r ^ t)
  have hle_U : ∀ l : ℕ, ofoError Q_g_star Q_bar (l * m) ≤ U l := by
    intro l
    have hunroll := ofoError_unroll hm hC1 hC3 htraj hpi hpc hv hμ hopt
      hε_nonneg hε_le hΔQ_le hv_le l
    have hsum_trans :
        ∑ t ∈ Finset.range l, ε_max ^ (l - t - 1) *
          ‖i_g (t * m) - steadyStateCurrent (P_g_star (t * m)) (Q_g_star (t * m)) (v_g (t * m))‖ ≤
        e0 * (∑ t ∈ Finset.range l, ε_max ^ (l - t - 1) * r ^ t) +
          (2 * i_g_max / (1 - r)) * (∑ t ∈ Finset.range l, ε_max ^ (l - t - 1)) := by
      have hterm : ∀ t ∈ Finset.range l,
          ε_max ^ (l - t - 1) *
            ‖i_g (t * m) - steadyStateCurrent (P_g_star (t * m)) (Q_g_star (t * m)) (v_g (t * m))‖ ≤
          e0 * (ε_max ^ (l - t - 1) * r ^ t) +
            (2 * i_g_max / (1 - r)) * ε_max ^ (l - t - 1) := by
        intro t _
        have htr := innerLoop_transient_bound hpi hcur hr_nonneg hr_lt_one t
        have hfrac_le : (1 - r ^ t) / (1 - r) ≤ 1 / (1 - r) :=
          div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hr_nonneg t)) h1r_pos.le
        have htr' :
            ‖i_g (t * m) - steadyStateCurrent (P_g_star (t * m)) (Q_g_star (t * m)) (v_g (t * m))‖ ≤
            r ^ t * e0 + 2 * i_g_max / (1 - r) := by
          have hmul := mul_le_mul_of_nonneg_left hfrac_le (by positivity : 0 ≤ 2 * i_g_max)
          linarith [show 2 * i_g_max * (1 / (1 - r)) = 2 * i_g_max / (1 - r) by ring]
        have hmul_ε := mul_le_mul_of_nonneg_left htr' (pow_nonneg hε_nonneg (l - t - 1))
        linarith [show ε_max ^ (l - t - 1) * (r ^ t * e0 + 2 * i_g_max / (1 - r)) =
          e0 * (ε_max ^ (l - t - 1) * r ^ t) +
            (2 * i_g_max / (1 - r)) * ε_max ^ (l - t - 1) by ring]
      calc
        ∑ t ∈ Finset.range l, ε_max ^ (l - t - 1) *
            ‖i_g (t * m) - steadyStateCurrent (P_g_star (t * m)) (Q_g_star (t * m)) (v_g (t * m))‖
          ≤ ∑ t ∈ Finset.range l, (e0 * (ε_max ^ (l - t - 1) * r ^ t) +
              (2 * i_g_max / (1 - r)) * ε_max ^ (l - t - 1)) := Finset.sum_le_sum hterm
        _ = e0 * (∑ t ∈ Finset.range l, ε_max ^ (l - t - 1) * r ^ t) +
              (2 * i_g_max / (1 - r)) * (∑ t ∈ Finset.range l, ε_max ^ (l - t - 1)) := by
            rw [Finset.sum_add_distrib, ← Finset.mul_sum, ← Finset.mul_sum]
    have hcoeff_nn : 0 ≤ C_1 * C_3 * v_g_max * Real.exp (-C_2) := by positivity
    have hprod_eq : C_1 * C_3 * v_g_max * Real.exp (-C_2) * (2 * i_g_max / (1 - r)) =
        2 * C_1 * C_3 * α_v * α_q * P_g_max * Real.exp (-C_2) / (1 - r) := by
      calc
        C_1 * C_3 * v_g_max * Real.exp (-C_2) * (2 * i_g_max / (1 - r))
          = 2 * C_1 * C_3 * (v_g_max * i_g_max) * Real.exp (-C_2) / (1 - r) := by ring
        _ = 2 * C_1 * C_3 * α_v * α_q * P_g_max * Real.exp (-C_2) / (1 - r) := by
            rw [hvi_prod]; ring
    calc
      ofoError Q_g_star Q_bar (l * m)
        ≤ ε_max ^ l * ofoError Q_g_star Q_bar 0 +
            ΔQ_max * (∑ t ∈ Finset.range l, ε_max ^ (l - t - 1)) +
            C_1 * C_3 * v_g_max * Real.exp (-C_2) *
              (e0 * (∑ t ∈ Finset.range l, ε_max ^ (l - t - 1) * r ^ t) +
                (2 * i_g_max / (1 - r)) * (∑ t ∈ Finset.range l, ε_max ^ (l - t - 1))) := by
          linarith [mul_le_mul_of_nonneg_left hsum_trans hcoeff_nn]
      _ = U l := by
          dsimp [U, A, B]
          linear_combination (∑ t ∈ Finset.range l, ε_max ^ (l - t - 1)) * hprod_eq
  have hU_tendsto : Filter.Tendsto U Filter.atTop (nhds ((1 - ε_max)⁻¹ * A)) := by
    have h1 : Filter.Tendsto (fun l ↦ ε_max ^ l * ofoError Q_g_star Q_bar 0)
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_pow_atTop_nhds_zero_of_lt_one hε_nonneg hε_lt_one).mul_const
        (ofoError Q_g_star Q_bar 0)
    have h2 : Filter.Tendsto (fun l ↦ A * (∑ t ∈ Finset.range l, ε_max ^ (l - t - 1)))
        Filter.atTop (nhds (A * (1 - ε_max)⁻¹)) :=
      (tendsto_sum_range_pow_rev hε_nonneg hε_lt_one).const_mul A
    have h3 : Filter.Tendsto (fun l ↦ B * (∑ t ∈ Finset.range l, ε_max ^ (l - t - 1) * r ^ t))
        Filter.atTop (nhds 0) := by
      simpa using (tendsto_geom_conv_zero hε_nonneg hε_lt_one hr_nonneg hr_lt_one).const_mul B
    have hsum := (h1.add h2).add h3
    simpa [U, zero_add, add_zero, mul_comm] using hsum
  have h_bdd_U : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop U := hU_tendsto.isBoundedUnder_le
  have h_bdd_f : Filter.IsBoundedUnder (· ≤ ·) Filter.atTop
      (fun l ↦ ofoError Q_g_star Q_bar (l * m)) :=
    h_bdd_U.mono_le (Filter.Eventually.of_forall hle_U)
  have h_cobdd_f : Filter.IsCoboundedUnder (· ≤ ·) Filter.atTop
      (fun l ↦ ofoError Q_g_star Q_bar (l * m)) :=
    Filter.isCoboundedUnder_le_of_le Filter.atTop (fun l ↦ ofoError_nonneg Q_g_star Q_bar (l * m))
  calc
    Filter.limsup (fun l ↦ ofoError Q_g_star Q_bar (l * m)) Filter.atTop
      ≤ Filter.limsup U Filter.atTop :=
        Filter.limsup_le_limsup (Filter.Eventually.of_forall hle_U) h_cobdd_f h_bdd_U
    _ = (1 - ε_max)⁻¹ * A := hU_tendsto.limsup_eq

/-- Feasible-trajectory specialization of Corollary 1 (`\eqref{constraintspace}`,
`CDC2025.tex:189`): derives `‖h(Q_g^\star(k), d(k))‖ ≤ i_{g,\max}` directly from constraint
membership `Q_g^\star(k) ∈ \mathcal{C}(k)`. -/
theorem corollary1_ofo_asymptotic_bound_of_feasible
    {R_g L_g ω₀ v_dc_ref i_g_max γ C_1 C_2 C_3 ε_max ΔQ_max v_g_max α_v α_q P_g_max v_g_nom : ℝ}
    {m : ℕ} {P_g_star Q_g_ref μ Q_g_star Q_bar : ℕ → ℝ} {v_g i_g : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hm : 0 < m) (hi_max : 0 ≤ i_g_max) (hC1 : 0 ≤ C_1) (hC3 : 0 < C_3)
    (htraj : IsOfoTrajectory R_g L_g ω₀ v_dc_ref i_g_max γ m P_g_star Q_g_ref μ v_g i_g Q_g_star)
    (hpi : IsInnerLoopExpStable m C_1 C_2 P_g_star Q_g_star v_g i_g)
    (hpc : IsPiecewiseConstantDisturbance m P_g_star v_g)
    (hv : ∀ k, v_g k ≠ 0) (hμ : ∀ k, μ k = C_3 * ‖v_g k‖ ^ 2)
    (hopt : ∀ k,
      Q_bar k ∈ ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k) ∧
      IsMinOn (ofoReducedObjective γ (Q_g_ref k) (P_g_star k) (v_g k))
        (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k)) (Q_bar k))
    (hfeas : ∀ k, Q_g_star k ∈ ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k))
    (hε_nonneg : 0 ≤ ε_max) (hε_lt_one : ε_max < 1)
    (hε_le : ∀ l, |ofoContractionRate γ (μ (l * m)) (v_g (l * m))| ≤ ε_max)
    (hΔQ_le : ∀ l, |Q_bar (l * m) - Q_bar ((l + 1) * m)| ≤ ΔQ_max)
    (hv_le : ∀ l, ‖v_g (l * m)‖ ≤ v_g_max)
    (hr_nonneg : 0 ≤ C_1 * Real.exp (-C_2 * (m : ℝ)))
    (hr_lt_one : C_1 * Real.exp (-C_2 * (m : ℝ)) < 1)
    (hv_nom : v_g_nom ≠ 0)
    (hv_max_eq : v_g_max = α_v * v_g_nom)
    (hi_max_eq : i_g_max = α_q * P_g_max / v_g_nom) :
    Filter.limsup (fun l ↦ ofoError Q_g_star Q_bar (l * m)) Filter.atTop ≤
      (1 - ε_max)⁻¹ *
        (ΔQ_max +
          2 * C_1 * C_3 * α_v * α_q * P_g_max * Real.exp (-C_2) /
            (1 - C_1 * Real.exp (-C_2 * (m : ℝ)))) :=
  corollary1_ofo_asymptotic_bound hm hC1 hC3 htraj hpi hpc hv hμ hopt
    (fun k ↦ norm_steadyStateCurrent_le_of_mem_ofoConstraintSet (hv k) hi_max (hfeas k))
    hε_nonneg hε_lt_one hε_le hΔQ_le hv_le hr_nonneg hr_lt_one hv_nom hv_max_eq hi_max_eq

/-- Nominal-voltage specialization (`\alpha_v = 1`, `v_{g,\max} = v_{g,\mathrm{nom}}`) of
Corollary 1, matching `\eqref{convergence_asymptotic}` verbatim (`control.tex:356–358`). -/
theorem corollary1_ofo_asymptotic_bound_nominal
    {R_g L_g ω₀ v_dc_ref i_g_max γ C_1 C_2 C_3 ε_max ΔQ_max α_q P_g_max v_g_nom : ℝ}
    {m : ℕ} {P_g_star Q_g_ref μ Q_g_star Q_bar : ℕ → ℝ} {v_g i_g : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hm : 0 < m) (hC1 : 0 ≤ C_1) (hC3 : 0 < C_3)
    (htraj : IsOfoTrajectory R_g L_g ω₀ v_dc_ref i_g_max γ m P_g_star Q_g_ref μ v_g i_g Q_g_star)
    (hpi : IsInnerLoopExpStable m C_1 C_2 P_g_star Q_g_star v_g i_g)
    (hpc : IsPiecewiseConstantDisturbance m P_g_star v_g)
    (hv : ∀ k, v_g k ≠ 0) (hμ : ∀ k, μ k = C_3 * ‖v_g k‖ ^ 2)
    (hopt : ∀ k,
      Q_bar k ∈ ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k) ∧
      IsMinOn (ofoReducedObjective γ (Q_g_ref k) (P_g_star k) (v_g k))
        (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k)) (Q_bar k))
    (hcur : ∀ k, ‖steadyStateCurrent (P_g_star k) (Q_g_star k) (v_g k)‖ ≤ i_g_max)
    (hε_nonneg : 0 ≤ ε_max) (hε_lt_one : ε_max < 1)
    (hε_le : ∀ l, |ofoContractionRate γ (μ (l * m)) (v_g (l * m))| ≤ ε_max)
    (hΔQ_le : ∀ l, |Q_bar (l * m) - Q_bar ((l + 1) * m)| ≤ ΔQ_max)
    (hv_le : ∀ l, ‖v_g (l * m)‖ ≤ v_g_nom)
    (hr_nonneg : 0 ≤ C_1 * Real.exp (-C_2 * (m : ℝ)))
    (hr_lt_one : C_1 * Real.exp (-C_2 * (m : ℝ)) < 1)
    (hv_nom : v_g_nom ≠ 0)
    (hi_max_eq : i_g_max = α_q * P_g_max / v_g_nom) :
    Filter.limsup (fun l ↦ ofoError Q_g_star Q_bar (l * m)) Filter.atTop ≤
      (1 - ε_max)⁻¹ *
        (ΔQ_max +
          2 * C_1 * C_3 * α_q * P_g_max * Real.exp (-C_2) /
            (1 - C_1 * Real.exp (-C_2 * (m : ℝ)))) := by
  have h := corollary1_ofo_asymptotic_bound (α_v := 1) hm hC1 hC3 htraj hpi hpc hv hμ hopt
    hcur hε_nonneg hε_lt_one hε_le hΔQ_le hv_le hr_nonneg hr_lt_one hv_nom
    (one_mul v_g_nom).symm hi_max_eq
  simpa only [mul_one] using h

/-- Adaptive-step specialization of Corollary 1 (`\label{asymptoticresults}`,
`control.tex:352–360`) where `v_{g,\max} = \alpha_v v_{g,\mathrm{nom}}` bounds the grid voltage
and `0 < C_3 < 2 / (1 + \gamma v_{g,\max}^2)` automatically yields uniform contraction
`\epsilon_{\max} = \max(|1 - C_3(1 + \gamma v_{g,\min}^2)|,
|1 - C_3(1 + \gamma v_{g,\max}^2)|) < 1`.
-/
theorem corollary1_ofo_asymptotic_bound_of_step_bound
    {R_g L_g ω₀ v_dc_ref i_g_max γ C_1 C_2 C_3 ΔQ_max v_g_min v_g_max α_v α_q P_g_max
      v_g_nom : ℝ}
    {m : ℕ} {P_g_star Q_g_ref μ Q_g_star Q_bar : ℕ → ℝ} {v_g i_g : ℕ → EuclideanSpace ℝ (Fin 2)}
    (hm : 0 < m) (hγ : 0 ≤ γ) (hC1 : 0 ≤ C_1) (hC3 : 0 < C_3)
    (hC3_lt : C_3 < 2 / (1 + γ * v_g_max ^ 2))
    (htraj : IsOfoTrajectory R_g L_g ω₀ v_dc_ref i_g_max γ m P_g_star Q_g_ref μ v_g i_g Q_g_star)
    (hpi : IsInnerLoopExpStable m C_1 C_2 P_g_star Q_g_star v_g i_g)
    (hpc : IsPiecewiseConstantDisturbance m P_g_star v_g)
    (hv_min_pos : 0 < v_g_min)
    (hv_bounds : ∀ l, v_g_min ≤ ‖v_g (l * m)‖ ∧ ‖v_g (l * m)‖ ≤ v_g_max)
    (hμ : ∀ k, μ k = C_3 * ‖v_g k‖ ^ 2)
    (hopt : ∀ k,
      Q_bar k ∈ ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k) ∧
      IsMinOn (ofoReducedObjective γ (Q_g_ref k) (P_g_star k) (v_g k))
        (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k)) (Q_bar k))
    (hcur : ∀ k, ‖steadyStateCurrent (P_g_star k) (Q_g_star k) (v_g k)‖ ≤ i_g_max)
    (hΔQ_le : ∀ l, |Q_bar (l * m) - Q_bar ((l + 1) * m)| ≤ ΔQ_max)
    (hr_nonneg : 0 ≤ C_1 * Real.exp (-C_2 * (m : ℝ)))
    (hr_lt_one : C_1 * Real.exp (-C_2 * (m : ℝ)) < 1)
    (hv_nom : v_g_nom ≠ 0)
    (hv_max_eq : v_g_max = α_v * v_g_nom)
    (hi_max_eq : i_g_max = α_q * P_g_max / v_g_nom) :
    let ε_max := max |1 - C_3 * (1 + γ * v_g_min ^ 2)| |1 - C_3 * (1 + γ * v_g_max ^ 2)|
    ε_max < 1 ∧
      Filter.limsup (fun l ↦ ofoError Q_g_star Q_bar (l * m)) Filter.atTop ≤
        (1 - ε_max)⁻¹ *
          (ΔQ_max +
            2 * C_1 * C_3 * α_v * α_q * P_g_max * Real.exp (-C_2) /
              (1 - C_1 * Real.exp (-C_2 * (m : ℝ)))) := by
  dsimp only
  set ε_max := max |1 - C_3 * (1 + γ * v_g_min ^ 2)| |1 - C_3 * (1 + γ * v_g_max ^ 2)|
  have hv_max_ge_min : v_g_min ≤ v_g_max := (hv_bounds 0).1.trans (hv_bounds 0).2
  have hv_max_pos : 0 < v_g_max := lt_of_lt_of_le hv_min_pos hv_max_ge_min
  have hden_max_pos : 0 < 1 + γ * v_g_max ^ 2 := by positivity
  have hC3_max_lt2 : C_3 * (1 + γ * v_g_max ^ 2) < 2 := (lt_div_iff₀ hden_max_pos).mp hC3_lt
  have hC3_min_pos : 0 < C_3 * (1 + γ * v_g_min ^ 2) := by positivity
  have hC3_min_le_max : C_3 * (1 + γ * v_g_min ^ 2) ≤ C_3 * (1 + γ * v_g_max ^ 2) := by
    have hsq : v_g_min ^ 2 ≤ v_g_max ^ 2 := pow_le_pow_left₀ hv_min_pos.le hv_max_ge_min 2
    have hγsq : 1 + γ * v_g_min ^ 2 ≤ 1 + γ * v_g_max ^ 2 :=
      add_le_add_right (mul_le_mul_of_nonneg_left hsq hγ) 1
    exact mul_le_mul_of_nonneg_left hγsq hC3.le
  have hε1 : |1 - C_3 * (1 + γ * v_g_min ^ 2)| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have hε2 : |1 - C_3 * (1 + γ * v_g_max ^ 2)| < 1 := by
    rw [abs_lt]; constructor <;> linarith
  have hε_lt_one : ε_max < 1 := max_lt hε1 hε2
  have hε_nonneg : 0 ≤ ε_max := le_max_of_le_left (abs_nonneg _)
  have hv_ne : ∀ k, v_g k ≠ 0 := by
    intro k hk
    by_cases hdiv : m ∣ k
    · obtain ⟨l, rfl⟩ := hdiv
      have hmin := (hv_bounds l).1
      rw [mul_comm, hk, norm_zero] at hmin
      linarith
    · set l := k / m
      set j := k % m
      have hj_lt : j < m := Nat.mod_lt k hm
      have hkj : l * m + j = k := by rw [mul_comm]; exact Nat.div_add_mod k m
      have hpc_eq := (hpc l j hj_lt).2
      rw [hkj, hk] at hpc_eq
      have hmin := (hv_bounds l).1
      rw [← hpc_eq, norm_zero] at hmin
      linarith
  have hε_le : ∀ l, |ofoContractionRate γ (μ (l * m)) (v_g (l * m))| ≤ ε_max := by
    intro l
    have hvl_pos : 0 < ‖v_g (l * m)‖ := lt_of_lt_of_le hv_min_pos (hv_bounds l).1
    have hrate : ofoContractionRate γ (μ (l * m)) (v_g (l * m)) =
        1 - C_3 * (1 + γ * ‖v_g (l * m)‖ ^ 2) := by
      rw [ofoContractionRate_def, hμ (l * m)]
      field_simp [hvl_pos.ne']
      ring
    have hsq_min : v_g_min ^ 2 ≤ ‖v_g (l * m)‖ ^ 2 :=
      pow_le_pow_left₀ hv_min_pos.le (hv_bounds l).1 2
    have hsq_max : ‖v_g (l * m)‖ ^ 2 ≤ v_g_max ^ 2 :=
      pow_le_pow_left₀ (norm_nonneg _) (hv_bounds l).2 2
    have hC3_le_max : C_3 * (1 + γ * ‖v_g (l * m)‖ ^ 2) ≤ C_3 * (1 + γ * v_g_max ^ 2) :=
      mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left hsq_max hγ) 1) hC3.le
    have hC3_ge_min : C_3 * (1 + γ * v_g_min ^ 2) ≤ C_3 * (1 + γ * ‖v_g (l * m)‖ ^ 2) :=
      mul_le_mul_of_nonneg_left
        (add_le_add_right (mul_le_mul_of_nonneg_left hsq_min hγ) 1) hC3.le
    have hlo : 1 - C_3 * (1 + γ * v_g_max ^ 2) ≤
        ofoContractionRate γ (μ (l * m)) (v_g (l * m)) := by
      rw [hrate]; linarith
    have hhi : ofoContractionRate γ (μ (l * m)) (v_g (l * m)) ≤
        1 - C_3 * (1 + γ * v_g_min ^ 2) := by
      rw [hrate]; linarith
    rw [abs_le]
    refine ⟨?_, ?_⟩
    · have h1 : -ε_max ≤ -|1 - C_3 * (1 + γ * v_g_max ^ 2)| :=
        neg_le_neg (le_max_right _ _)
      linarith [neg_abs_le (1 - C_3 * (1 + γ * v_g_max ^ 2))]
    · have h2 : |1 - C_3 * (1 + γ * v_g_min ^ 2)| ≤ ε_max := le_max_left _ _
      linarith [le_abs_self (1 - C_3 * (1 + γ * v_g_min ^ 2))]
  exact ⟨hε_lt_one, corollary1_ofo_asymptotic_bound hm hC1 hC3 htraj hpi hpc hv_ne hμ hopt
    hcur hε_nonneg hε_lt_one hε_le hΔQ_le (fun l ↦ (hv_bounds l).2) hr_nonneg hr_lt_one
    hv_nom hv_max_eq hi_max_eq⟩

end Papers.arxiv_2504_10360
