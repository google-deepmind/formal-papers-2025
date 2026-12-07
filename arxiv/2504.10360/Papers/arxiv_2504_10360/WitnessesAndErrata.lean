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

public import Papers.arxiv_2504_10360.Convergence

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Log.Basic

/-!
# Intended-Domain Non-Vacuity Witness and Formal Errata Counterexamples

This module provides:
1. `nonvacuity_drive_and_ofo_witness`: an explicit, non-degenerate AC drive parameter instantiation
   satisfying the rating relations (`rating_product_eq`), the average-switch drive ODEs
   (`IsDriveSolution`), the inner-loop PI feedback dynamics (`IsInnerClosedLoopSolution`), the
   convex OFO feasibility and optimality conditions (`ofoConstraintSet`, `ofoReducedObjective`),
   and every hypothesis and conclusion of `theorem1_ofo_recursive_bound_contractive` and
   `corollary1_ofo_asymptotic_bound_of_step_bound` along a nontrivial, non-constant converging
   trajectory (`m = 2`, `Q_g^\star(0) = 2 \neq 1 = \bar{Q}_g^\star(0)`).
2. Explicit, totalization-free counterexamples on canonical `EuclideanSpace ℝ (Fin 2)` carriers
   for all compiled discrepancies in `arXiv:2504.10360v2` documented in
   `README.md#formalization-notes`.

## Source correspondence

* `control.tex` (lines 170, 176, 203–223, 324, 335, 338, 357),
  `CDC2025.tex` (lines 124–137, 187), and
  `results.tex` (lines 33, 39–47).

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_10360

open scoped InnerProductSpace RealInnerProductSpace

/-! ### Helper definitions and lemmas for unit grid voltage trajectories -/

private noncomputable def unitGridVoltage : EuclideanSpace ℝ (Fin 2) :=
  EuclideanSpace.single 0 1

private theorem norm_unitGridVoltage : ‖unitGridVoltage‖ = 1 := by simp [unitGridVoltage]

private theorem unitGridVoltage_ne_zero : unitGridVoltage ≠ 0 := by simp [unitGridVoltage]

private theorem jLin_unitGridVoltage : jLin unitGridVoltage = EuclideanSpace.single 1 1 := by
  ext i; fin_cases i <;> simp [unitGridVoltage, jLin_apply_zero, jLin_apply_one]

private theorem norm_single_one_sub (a b : ℝ) :
    ‖(EuclideanSpace.single 1 a : EuclideanSpace ℝ (Fin 2)) - EuclideanSpace.single 1 b‖ =
      |a - b| := by
  have heq : (EuclideanSpace.single 1 a : EuclideanSpace ℝ (Fin 2)) -
      EuclideanSpace.single 1 b = EuclideanSpace.single 1 (a - b) := by
    ext i; fin_cases i <;> simp
  rw [heq, PiLp.norm_single, Real.norm_eq_abs]

private theorem steadyStateCurrent_zero_unitGridVoltage (Q : ℝ) :
    steadyStateCurrent 0 Q unitGridVoltage = EuclideanSpace.single 1 (-Q) := by
  rw [steadyStateCurrent_def, norm_unitGridVoltage, jLin_unitGridVoltage]
  ext i; fin_cases i <;> simp [unitGridVoltage]

private theorem norm_steadyStateCurrent_zero_unitGridVoltage_sub (Q₁ Q₂ : ℝ) :
    ‖steadyStateCurrent 0 Q₁ unitGridVoltage - steadyStateCurrent 0 Q₂ unitGridVoltage‖ =
      |Q₁ - Q₂| := by
  rw [steadyStateCurrent_zero_unitGridVoltage, steadyStateCurrent_zero_unitGridVoltage,
    norm_single_one_sub, ← abs_neg (-Q₁ - -Q₂)]
  ring_nf

private theorem mem_ofoConstraintSet_unitGridVoltage {v_dc_ref i_g_max Q : ℝ}
    (hQ_i : Q ^ 2 ≤ i_g_max ^ 2)
    (hQ_v : 1 - 2 * Q + 2 * Q ^ 2 ≤ (1 / 2 : ℝ) * v_dc_ref ^ 2) :
    Q ∈ ofoConstraintSet 1 1 1 v_dc_ref i_g_max 0 unitGridVoltage := by
  rw [mem_ofoConstraintSet_iff,
    norm_sq_v_sub_impedanceLin_steadyStateCurrent 1 1 1 0 Q unitGridVoltage_ne_zero,
    norm_unitGridVoltage, norm_sq_impedanceCLM]
  refine ⟨by nlinarith, by nlinarith⟩

private theorem isMinOn_ofoReducedObjective_unitGridVoltage_zero (C : Set ℝ) :
    IsMinOn (ofoReducedObjective 1 0 0 unitGridVoltage) C 0 := by
  intro Q _
  change ofoReducedObjective 1 0 0 unitGridVoltage 0 ≤
    ofoReducedObjective 1 0 0 unitGridVoltage Q
  rw [ofoReducedObjective_eq 1 0 0 unitGridVoltage_ne_zero 0,
    ofoReducedObjective_eq 1 0 0 unitGridVoltage_ne_zero Q, norm_unitGridVoltage]
  nlinarith [sq_nonneg Q]

private theorem isPiecewiseConstantDisturbance_const (m : ℕ) (P : ℝ)
    (v : EuclideanSpace ℝ (Fin 2)) :
    IsPiecewiseConstantDisturbance m (fun _ ↦ P) (fun _ ↦ v) := by
  rw [isPiecewiseConstantDisturbance_def]; intro _ _ _; exact ⟨rfl, rfl⟩

/-! ### Joint intended-domain non-vacuity witness -/

/-- **Joint intended-domain non-vacuity witness**: establishes that `dq0Transform` power
invariance, converter rating relations (`rating_product_eq`), the average-switch drive ODEs
(`IsDriveSolution` with positive shaft speed `w = 1`, load torque `\tau_l = 1/4`, damping
`D = 1/4`, conductance `G_{dc} = 1/8`, resistance `R_g = 1/5`, active power `P_g^\star = 2`,
DC-link voltage `v_{dc} = 2`, and steady-state current `i_g^\star = (2, -1)`), the inner-loop PI
closed-loop dynamics (`IsInnerClosedLoopSolution`), the OFO constraint and optimality conditions
with non-zero optimal setpoint `\bar{Q}_g^\star = 1`, and all hypotheses and conclusions of
`theorem1_ofo_recursive_bound_contractive` and `corollary1_ofo_asymptotic_bound_of_step_bound`
are jointly satisfiable on a non-degenerate AC drive system with a non-constant converging OFO
trajectory (`m = 2`, `Q_g^\star(0) = 2 \neq 1`). -/
theorem nonvacuity_drive_and_ofo_witness :
    let v_g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let C := ofoConstraintSet (1 / 5) (2 / 5) 1 2 6 2 v_g
    let i_eq : EuclideanSpace ℝ (Fin 2) := steadyStateCurrent 2 1 v_g
    let m_eq : EuclideanSpace ℝ (Fin 2) := unsatModVector (1 / 5) (2 / 5) 1 2 2 1 v_g
    let Q_g_star : ℕ → ℝ := fun k ↦ 1 + (1 / 2 : ℝ) ^ ((k + 1) / 2)
    let q_curr : ℕ → ℝ :=
      fun k ↦ 1 + if Even k then 2 * (1 / 2 : ℝ) ^ (k / 2) else (1 / 2 : ℝ) ^ (k / 2)
    let i_g : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ steadyStateCurrent 2 (q_curr k) v_g
    let ε_max := max |1 - (1 / 4 : ℝ) * (1 + 1 * 1 ^ 2)| |1 - (1 / 4 : ℝ) * (1 + 1 * 1 ^ 2)|
    v_g ≠ 0 ∧ ‖v_g‖ = 1 ∧
    (∀ x : EuclideanSpace ℝ (Fin 3), ‖dq0Transform (Real.pi / 6) x‖ = ‖x‖) ∧
    ((1 : ℝ) * 6 = 1 * 2 * 3 * 1 ∧ Real.sqrt (3 ^ 2 + (3 * Real.sqrt 3) ^ 2) = 2 * 3) ∧
    IsDriveSolution 1 (1 / 4) 1 (1 / 8) (2 / 5) (1 / 5) 1
      (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 4) (fun _ ↦ m_eq) (fun _ ↦ v_g)
      (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ i_eq) Set.univ ∧
    IsInnerClosedLoopSolution 1 (1 / 4) 1 (1 / 8) (2 / 5) (1 / 5) 1 1 1 4 1 1 4 1 1 6
      (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 1 / 4) (fun _ ↦ v_g)
      (fun _ ↦ 1) (fun _ ↦ -1 / 2) (fun _ ↦ 2) (fun _ ↦ -3 / 4) (fun _ ↦ i_eq) (fun _ ↦ 0)
      Set.univ ∧
    (2 : ℝ) = (1 / 4) * 1 ^ 2 + (1 / 8) * 2 ^ 2 + 1 * (1 / 4) + (1 / 5) * ‖i_eq‖ ^ 2 ∧
    (1 : ℝ) ∈ C ∧ IsMinOn (ofoReducedObjective 1 2 2 v_g) C 1 ∧
    IsOfoTrajectory (1 / 5) (2 / 5) 1 2 6 1 2
      (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 1 / 4) (fun _ ↦ v_g) i_g Q_g_star ∧
    IsInnerLoopExpStable 2 1 1 (fun _ ↦ 2) Q_g_star (fun _ ↦ v_g) i_g ∧
    IsPiecewiseConstantDisturbance 2 (fun _ ↦ 2) (fun _ ↦ v_g) ∧
    ofoError Q_g_star (fun _ ↦ 1) 0 = 1 ∧
    ofoError Q_g_star (fun _ ↦ 1) 2 = 1 / 2 ∧
    (∀ l : ℕ, |ofoContractionRate 1 (1 / 4) v_g| < 1 ∧
      ofoError Q_g_star (fun _ ↦ 1) ((l + 1) * 2) ≤
        |ofoContractionRate 1 (1 / 4) v_g| * ofoError Q_g_star (fun _ ↦ 1) (l * 2) +
          |(1 : ℝ) - 1| + 1 * (1 / 4) * ‖v_g‖ *
            ‖i_g (l * 2) - steadyStateCurrent 2 (Q_g_star (l * 2)) v_g‖ * Real.exp (-1)) ∧
    (ε_max < 1 ∧
      Filter.limsup (fun l ↦ ofoError Q_g_star (fun _ ↦ 1) (l * 2)) Filter.atTop ≤
        (1 - ε_max)⁻¹ *
          (0 + 2 * 1 * (1 / 4) * 1 * 2 * 3 * Real.exp (-1) /
            (1 - 1 * Real.exp (-1 * (2 : ℝ))))) := by
  dsimp only
  set i_eq : EuclideanSpace ℝ (Fin 2) := steadyStateCurrent 2 1 unitGridVoltage
  set m_eq : EuclideanSpace ℝ (Fin 2) := unsatModVector (1 / 5) (2 / 5) 1 2 2 1 unitGridVoltage
  set Q_g_star : ℕ → ℝ := fun k ↦ 1 + (1 / 2 : ℝ) ^ ((k + 1) / 2)
  set q_curr : ℕ → ℝ :=
    fun k ↦ 1 + if Even k then 2 * (1 / 2 : ℝ) ^ (k / 2) else (1 / 2 : ℝ) ^ (k / 2)
  set i_g : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ steadyStateCurrent 2 (q_curr k) unitGridVoltage
  set C := ofoConstraintSet (1 / 5) (2 / 5) 1 2 6 2 unitGridVoltage
  have hrat : (1 : ℝ) * 6 = 1 * 2 * 3 * 1 ∧
      Real.sqrt (3 ^ 2 + (3 * Real.sqrt 3) ^ 2) = 2 * 3 := by
    refine rating_product_eq 3 1 3 (3 * Real.sqrt 3) 2 1 1 6 1
      (by norm_num) one_ne_zero (by norm_num) ?_ (by norm_num) (by norm_num)
    have h3 : Real.sqrt 3 ^ 2 = 3 := Real.sq_sqrt (by norm_num)
    have hsq : 3 ^ 2 + (3 * Real.sqrt 3) ^ 2 = 6 ^ 2 := by
      calc (3 : ℝ) ^ 2 + (3 * Real.sqrt 3) ^ 2 = 9 + 9 * Real.sqrt 3 ^ 2 := by ring
        _ = 6 ^ 2 := by rw [h3]; norm_num
    rw [hsq, Real.sqrt_sq (by norm_num)]
    norm_num
  have hi_eq_coord : i_eq 0 = 2 ∧ i_eq 1 = -1 := by
    dsimp only [i_eq]
    rw [steadyStateCurrent_def, norm_unitGridVoltage, jLin_unitGridVoltage]
    constructor <;> simp [unitGridVoltage]
  have hm_eq_coord : m_eq 0 = 1 / 10 ∧ m_eq 1 = -3 / 10 := by
    dsimp only [m_eq]
    rw [unsatModVector_def, impedanceLin_apply, jLin_eq_planarSkew]
    have hi0 : (steadyStateCurrent 2 1 unitGridVoltage) 0 = 2 := hi_eq_coord.1
    have hi1 : (steadyStateCurrent 2 1 unitGridVoltage) 1 = -1 := hi_eq_coord.2
    constructor
    · simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul,
        GameTheory.planarSkew_apply_zero, hi0, hi1]
      simp [unitGridVoltage]
      norm_num
    · simp only [PiLp.smul_apply, PiLp.sub_apply, PiLp.add_apply, smul_eq_mul,
        GameTheory.planarSkew_apply_one, hi0, hi1]
      simp [unitGridVoltage]
      norm_num
  have hi_eq_norm2 : ‖i_eq‖ ^ 2 = 5 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, hi_eq_coord.1, hi_eq_coord.2]
    norm_num
  have hm_eq_norm2 : ‖m_eq‖ ^ 2 = 1 / 10 := by
    rw [PiLp.norm_sq_eq_of_L2, Fin.sum_univ_two, Real.norm_eq_abs, Real.norm_eq_abs,
      sq_abs, sq_abs, hm_eq_coord.1, hm_eq_coord.2]
    norm_num
  have hmi_inner : ⟪m_eq, i_eq⟫_ℝ = 1 / 2 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp only [RCLike.inner_apply, conj_trivial, hm_eq_coord.1, hm_eq_coord.2,
      hi_eq_coord.1, hi_eq_coord.2]
    norm_num
  have hdrive : IsDriveSolution 1 (1 / 4) 1 (1 / 8) (2 / 5) (1 / 5) 1
      (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 4) (fun _ ↦ m_eq) (fun _ ↦ unitGridVoltage)
      (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ i_eq) Set.univ := by
    rw [isDriveSolution_iff]; intro t _
    refine ⟨by norm_num, 0, 0, 0, hasDerivAt_const t 1, hasDerivAt_const t 2,
      hasDerivAt_const t i_eq, by norm_num, ?_, ?_⟩
    · rw [hmi_inner]; norm_num
    · ext idx; rw [impedanceLin_apply, jLin_eq_planarSkew]
      fin_cases idx
      · simp [unitGridVoltage, GameTheory.planarSkew_apply_zero, hi_eq_coord.1, hi_eq_coord.2,
          hm_eq_coord.1]
        norm_num
      · simp [unitGridVoltage, GameTheory.planarSkew_apply_one, hi_eq_coord.1, hi_eq_coord.2,
          hm_eq_coord.2]
        norm_num
  have hτ_eq : speedTorqueRef 1 1 4 1 1 (-1 / 2) = 1 / 2 := by
    rw [speedTorqueRef_def, show (-1 * (1 - 1) - 1 * (-1 / 2) : ℝ) = 1 / 2 by norm_num]
    exact scalarSat_eq_self_of_abs_le (by norm_num)
  have hP_eq : dcPowerRef 1 1 4 2 2 (-3 / 4) (speedTorqueRef 1 1 4 1 1 (-1 / 2)) 1 = 2 := by
    rw [dcPowerRef_def, hτ_eq,
      show ((-1 * (2 - 2) - 1 * (-3 / 4)) * 2 + (1 / 2) * 1 : ℝ) = 2 by norm_num]
    exact scalarSat_eq_self_of_abs_le (by norm_num)
  have hcl : IsInnerClosedLoopSolution 1 (1 / 4) 1 (1 / 8) (2 / 5) (1 / 5) 1 1 1 4 1 1 4 1 1 6
      (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 1 / 4) (fun _ ↦ unitGridVoltage)
      (fun _ ↦ 1) (fun _ ↦ -1 / 2) (fun _ ↦ 2) (fun _ ↦ -3 / 4) (fun _ ↦ i_eq) (fun _ ↦ 0)
      Set.univ := by
    have hi : currentRefSat 6 2 1 unitGridVoltage = i_eq := by
      rw [currentRefSat_def]
      apply circSat_eq_self_of_norm_le
      have hsq : ‖i_eq‖ ^ 2 ≤ 6 ^ 2 := by rw [hi_eq_norm2]; norm_num
      exact nonneg_le_nonneg_of_sq_le_sq (by norm_num) (by simpa only [sq] using hsq)
    have hm : modVectorCtrl (1 / 5) (2 / 5) 1 2 1 1 unitGridVoltage i_eq i_eq 0 = m_eq := by
      have hm_val : m_eq =
          (2 : ℝ)⁻¹ • (unitGridVoltage - impedanceLin (1 / 5) (2 / 5) 1 i_eq) := by
        dsimp only [m_eq, i_eq]
        rw [unsatModVector_def]
      rw [modVectorCtrl_def, sub_self, smul_zero, add_zero, add_zero, ← hm_val]
      apply circSat_eq_self_of_norm_le
      have hsq : ‖m_eq‖ ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
        rw [hm_eq_norm2, div_pow, one_pow, Real.sq_sqrt (by norm_num)]
        norm_num
      exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)
    have hdrive_cl : IsDriveSolution 1 (1 / 4) 1 (1 / 8) (2 / 5) (1 / 5) 1
        (fun _ ↦ speedTorqueRef 1 1 4 1 1 (-1 / 2))
        (fun _ ↦ 1 / 4)
        (fun _ ↦ modVectorCtrl (1 / 5) (2 / 5) 1 2 1 1 unitGridVoltage i_eq
          (currentRefSat 6 (dcPowerRef 1 1 4 2 2 (-3 / 4)
            (speedTorqueRef 1 1 4 1 1 (-1 / 2)) 1) 1 unitGridVoltage) 0)
        (fun _ ↦ unitGridVoltage) (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ i_eq) Set.univ := by
      rw [show (fun _ : ℝ ↦ modVectorCtrl (1 / 5) (2 / 5) 1 2 1 1 unitGridVoltage i_eq
          (currentRefSat 6 (dcPowerRef 1 1 4 2 2 (-3 / 4)
            (speedTorqueRef 1 1 4 1 1 (-1 / 2)) 1) 1 unitGridVoltage) 0) = fun _ ↦ m_eq by
          ext _; rw [hP_eq, hi, hm],
        show (fun _ : ℝ ↦ speedTorqueRef 1 1 4 1 1 (-1 / 2)) = fun _ ↦ (1 / 2 : ℝ) by
          ext _; exact hτ_eq]
      exact hdrive
    rw [isInnerClosedLoopSolution_iff]
    refine ⟨hdrive_cl, fun t _ ↦ ⟨?_, ?_, ?_⟩⟩
    · simpa using hasDerivAt_const t (-1 / 2 : ℝ)
    · simpa using hasDerivAt_const t (-3 / 4 : ℝ)
    · rw [hP_eq, hi, sub_self]
      exact hasDerivAt_const t (0 : EuclideanSpace ℝ (Fin 2))
  have hbal : (2 : ℝ) = (1 / 4) * 1 ^ 2 + (1 / 8) * 2 ^ 2 + 1 * (1 / 4) + (1 / 5) * ‖i_eq‖ ^ 2 := by
    rw [hi_eq_norm2]; norm_num
  have hmem : ∀ Q : ℝ, 0 ≤ Q → Q ≤ 3 → Q ∈ C := fun Q h0 h3 ↦ by
    rw [mem_ofoConstraintSet_iff,
      norm_sq_v_sub_impedanceLin_steadyStateCurrent (1 / 5) (2 / 5) 1 2 Q unitGridVoltage_ne_zero,
      norm_unitGridVoltage, norm_sq_impedanceCLM]
    have hq2 : Q ^ 2 ≤ 9 := by nlinarith
    have hq4 : Q * (Q - 4) ≤ 0 := mul_nonpos_of_nonneg_of_nonpos h0 (by linarith)
    refine ⟨by nlinarith, by nlinarith⟩
  have honeC : (1 : ℝ) ∈ C := hmem 1 zero_le_one (by norm_num)
  have hmin_one : IsMinOn (ofoReducedObjective 1 2 2 unitGridVoltage) C 1 := by
    intro Q _
    change ofoReducedObjective 1 2 2 unitGridVoltage 1 ≤
      ofoReducedObjective 1 2 2 unitGridVoltage Q
    rw [ofoReducedObjective_eq 1 2 2 unitGridVoltage_ne_zero 1,
      ofoReducedObjective_eq 1 2 2 unitGridVoltage_ne_zero Q, norm_unitGridVoltage]
    nlinarith [sq_nonneg (Q - 1)]
  have hQ_mem : ∀ k : ℕ, Q_g_star k ∈ C := fun k ↦ by
    have hp_pos : (0 : ℝ) < (1 / 2 : ℝ) ^ ((k + 1) / 2) := by positivity
    have hp_le : (1 / 2 : ℝ) ^ ((k + 1) / 2) ≤ 1 :=
      pow_le_one₀ (by norm_num) (by norm_num)
    exact hmem (Q_g_star k) (by dsimp [Q_g_star]; linarith) (by dsimp [Q_g_star]; linarith)
  have htraj : IsOfoTrajectory (1 / 5) (2 / 5) 1 2 6 1 2
      (fun _ ↦ 2) (fun _ ↦ 2) (fun _ ↦ 1 / 4) (fun _ ↦ unitGridVoltage) i_g Q_g_star := by
    rw [isOfoTrajectory_iff]; intro k
    by_cases hk : Even k
    · obtain ⟨l, rfl⟩ := hk
      have hneven : ¬ Even (l + l + 1) := by intro ⟨m, hm⟩; omega
      have hq1 : q_curr (l + l + 1) = 1 + (1 / 2 : ℝ) ^ l := by
        simp [q_curr, hneven, show (l + l + 1) / 2 = l by omega]
      have hQ0 : Q_g_star (l + l) = 1 + (1 / 2 : ℝ) ^ l := by
        simp [Q_g_star, show (l + l + 1) / 2 = l by omega]
      have hQ1 : Q_g_star (l + l + 1) = 1 + (1 / 2 : ℝ) ^ (l + 1) := by
        simp [Q_g_star, show (l + l + 1 + 1) / 2 = l + 1 by omega]
      rw [ofoTrigger_of_dvd (⟨l, by ring⟩ : 2 ∣ (l + l))]
      dsimp only [i_g]
      rw [hq1, ← hQ0, ofoCompositeGrad_steadyState 1 2 2 _ unitGridVoltage_ne_zero,
        norm_unitGridVoltage, hQ0]
      have hstep : (1 + (1 / 2 : ℝ) ^ l) -
          (1 / 4 : ℝ) * 1 *
            (1 * (1 + (1 / 2 : ℝ) ^ l - 2) + (1 ^ 2)⁻¹ * (1 + (1 / 2 : ℝ) ^ l)) =
          Q_g_star (l + l + 1) := by
        rw [hQ1, pow_succ']; ring
      rw [hstep, Optimization.metricProj_eq_self (hQ_mem (l + l + 1))]
    · have hndvd : ¬ 2 ∣ k := by intro ⟨l, hl⟩; exact hk ⟨l, by omega⟩
      have hQeq : Q_g_star (k + 1) = Q_g_star k := by
        simp [Q_g_star, show (k + 1 + 1) / 2 = (k + 1) / 2 by omega]
      rw [ofoTrigger_of_not_dvd hndvd, mul_zero, zero_mul, sub_zero,
        Optimization.metricProj_eq_self (hQ_mem k), hQeq]
  have hpi : IsInnerLoopExpStable 2 1 1 (fun _ ↦ 2) Q_g_star (fun _ ↦ unitGridVoltage) i_g := by
    rw [isInnerLoopExpStable_def]; intro l d hd
    dsimp only [i_g]
    rw [steadyStateCurrent_sub, norm_smul, norm_steadyStateSensitivity unitGridVoltage_ne_zero,
      norm_unitGridVoltage, inv_one, mul_one, Real.norm_eq_abs,
      steadyStateCurrent_sub, norm_smul, norm_steadyStateSensitivity unitGridVoltage_ne_zero,
      norm_unitGridVoltage, inv_one, mul_one, Real.norm_eq_abs]
    have hev0 : Even (l * 2) := ⟨l, by ring⟩
    have hq0 : q_curr (l * 2) = 1 + 2 * (1 / 2 : ℝ) ^ l := by
      simp [q_curr, hev0, show (l * 2) / 2 = l by omega]
    have hQ0 : Q_g_star (l * 2) = 1 + (1 / 2 : ℝ) ^ l := by
      simp [Q_g_star, show (l * 2 + 1) / 2 = l by omega]
    have herr0 : |q_curr (l * 2) - Q_g_star (l * 2)| = (1 / 2 : ℝ) ^ l := by
      have hp : (0 : ℝ) ≤ (1 / 2 : ℝ) ^ l := by positivity
      rw [hq0, hQ0, show 1 + 2 * (1 / 2 : ℝ) ^ l - (1 + (1 / 2 : ℝ) ^ l) = (1 / 2 : ℝ) ^ l by ring,
        abs_of_nonneg hp]
    rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
    · rw [add_zero, herr0, Nat.cast_zero, mul_zero, Real.exp_zero, one_mul, mul_one]
    · have hodd1 : ¬ Even (l * 2 + 1) := by intro ⟨m, hm⟩; omega
      have hq1 : q_curr (l * 2 + 1) = 1 + (1 / 2 : ℝ) ^ l := by
        simp [q_curr, hodd1, show (l * 2 + 1) / 2 = l by omega]
      rw [hq1, hQ0, sub_self, abs_zero]; positivity
    · have hev2 : Even (l * 2 + 2) := ⟨l + 1, by ring⟩
      have hq2 : q_curr (l * 2 + 2) = 1 + (1 / 2 : ℝ) ^ l := by
        simp [q_curr, hev2, show (l * 2 + 2) / 2 = l + 1 by omega, pow_succ']
        ring
      rw [hq2, hQ0, sub_self, abs_zero]; positivity
  have hpc := isPiecewiseConstantDisturbance_const 2 2 unitGridVoltage
  have herr0 : ofoError Q_g_star (fun _ ↦ 1) 0 = 1 := by
    rw [ofoError_def]; norm_num [Q_g_star]
  have herr2 : ofoError Q_g_star (fun _ ↦ 1) 2 = 1 / 2 := by
    rw [ofoError_def]; norm_num [Q_g_star]
  have hr : 0 ≤ 1 * Real.exp (-1 * (2 : ℝ)) ∧ 1 * Real.exp (-1 * (2 : ℝ)) < 1 :=
    ⟨by positivity, by rw [one_mul, Real.exp_lt_one_iff]; norm_num⟩
  have hcur : ∀ k : ℕ, ‖steadyStateCurrent 2 (Q_g_star k) unitGridVoltage‖ ≤ 6 := fun k ↦ by
    have hq_pos : 0 < Q_g_star k := by dsimp [Q_g_star]; positivity
    have hq_le : Q_g_star k ≤ 2 := by
      have hp : (1 / 2 : ℝ) ^ ((k + 1) / 2) ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
      dsimp [Q_g_star]; linarith
    have hsq : ‖steadyStateCurrent 2 (Q_g_star k) unitGridVoltage‖ ^ 2 ≤ 6 ^ 2 := by
      rw [norm_sq_steadyStateCurrent 2 (Q_g_star k) unitGridVoltage_ne_zero, norm_unitGridVoltage]
      nlinarith
    exact nonneg_le_nonneg_of_sq_le_sq (by norm_num) (by simpa only [sq] using hsq)
  have hthm1 := theorem1_ofo_recursive_bound_contractive (C_3 := 1 / 4) (v_g_max := 1)
    (by norm_num : 0 < 2) zero_le_one (by norm_num) (by norm_num)
    (fun _ ↦ by rw [norm_unitGridVoltage]) htraj hpi hpc
    (fun _ ↦ unitGridVoltage_ne_zero) (fun _ ↦ by rw [norm_unitGridVoltage]; norm_num)
    (fun _ ↦ ⟨honeC, hmin_one⟩)
  have hcor1 := corollary1_ofo_asymptotic_bound_of_step_bound (C_3 := 1 / 4) (ΔQ_max := 0)
    (v_g_min := 1) (v_g_max := 1) (α_v := 1) (α_q := 2) (P_g_max := 3) (v_g_nom := 1)
    (by norm_num : 0 < 2) zero_le_one zero_le_one (by norm_num) (by norm_num)
    htraj hpi hpc one_pos (fun _ ↦ ⟨by rw [norm_unitGridVoltage], by rw [norm_unitGridVoltage]⟩)
    (fun _ ↦ by rw [norm_unitGridVoltage]; norm_num) (fun _ ↦ ⟨honeC, hmin_one⟩)
    hcur (fun _ ↦ by norm_num) hr.1 hr.2 one_ne_zero (by norm_num) (by norm_num)
  exact ⟨unitGridVoltage_ne_zero, norm_unitGridVoltage,
    fun x ↦ norm_dq0Transform (Real.pi / 6) x, hrat, hdrive, hcl, hbal,
    honeC, hmin_one, htraj, hpi, hpc, herr0, herr2, hthm1, hcor1⟩

/-! ### Formal counterexamples for source discrepancies -/

/-- **Erratum 1 counterexample (`control.tex`, lines 170 and 176)**:
Replacing `\omega_0` (`ω₀ = 1`) by `\omega_g` (`ω_g = 2`) in the modulation-norm expansion yields
`-1 < 0` on the right-hand side for `R_g = 1, L_g = 1, ω₀ = 1, v_{dc}^{ref} = 1, P_g^\star = 0,
Q_g^\star = 1, v_g = (1, 0)`, whereas the true scaled squared modulation norm equals `1`. -/
theorem erratum1_mod_norm_omega_g_counterexample :
    let v_g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    ‖unsatModVector 1 1 1 1 0 1 v_g‖ ^ 2 * 1 ^ 2 = 1 ∧
      ‖v_g‖ ^ 2 - 2 * 1 * 0 - 2 * 2 * 1 * 1 +
        (‖impedanceCLM 1 1 1‖ ^ 2 / ‖v_g‖ ^ 2) * (0 ^ 2 + 1 ^ 2) = -1 ∧
      ‖unsatModVector 1 1 1 1 0 1 v_g‖ ^ 2 * 1 ^ 2 ≠
        ‖v_g‖ ^ 2 - 2 * 1 * 0 - 2 * 2 * 1 * 1 +
          (‖impedanceCLM 1 1 1‖ ^ 2 / ‖v_g‖ ^ 2) * (0 ^ 2 + 1 ^ 2) := by
  dsimp only
  have htrue := norm_sq_unsatModVector_mul_sq 1 1 1 1 0 1 one_ne_zero unitGridVoltage_ne_zero
  rw [norm_unitGridVoltage, norm_sq_impedanceCLM] at htrue
  have hlhs : ‖unsatModVector 1 1 1 1 0 1 unitGridVoltage‖ ^ 2 * 1 ^ 2 = 1 := by linarith
  have hrhs : ‖unitGridVoltage‖ ^ 2 - 2 * 1 * 0 - 2 * 2 * 1 * 1 +
      (‖impedanceCLM 1 1 1‖ ^ 2 / ‖unitGridVoltage‖ ^ 2) * (0 ^ 2 + 1 ^ 2) = -1 := by
    rw [norm_unitGridVoltage, norm_sq_impedanceCLM]; norm_num
  exact ⟨hlhs, hrhs, ne_of_eq_of_ne hlhs (ne_of_ne_of_eq (by norm_num) hrhs.symm)⟩

/-- **Erratum 2 counterexample (`control.tex`, line 324)**:
Along a complete unsaturated steady-state equilibrium of both `\eqref{system_eq}`
(`IsDriveSolution`) and the cascaded PI inner loop (`IsInnerClosedLoopSolution`) with strictly
positive grid impedance `R_g = 1/5 > 0, L_g = 2/5 > 0`, `‖m_g‖ ≤ 1/\sqrt{2}`, and
`‖i_g^\star‖ ≤ 6`, the steady-state active power is `P_g^\star = 2`, whereas the resistive-lossless
formula `D (\omega^{\mathrm{ref}})^2 + G_{dc} (v_{dc}^{\mathrm{ref}})^2 + \omega^{\mathrm{ref}}
\tau_l = 1` omits `R_g ‖i_g^\star‖^2 = 1`. -/
theorem erratum2_steady_state_active_power_resistance_counterexample :
    let v_g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let i_eq : EuclideanSpace ℝ (Fin 2) := steadyStateCurrent 2 1 v_g
    let m_eq : EuclideanSpace ℝ (Fin 2) := unsatModVector (1 / 5) (2 / 5) 1 2 2 1 v_g
    IsDriveSolution 1 (1 / 4) 1 (1 / 8) (2 / 5) (1 / 5) 1
      (fun _ ↦ 1 / 2) (fun _ ↦ 1 / 4) (fun _ ↦ m_eq) (fun _ ↦ v_g)
      (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ i_eq) Set.univ ∧
    IsInnerClosedLoopSolution 1 (1 / 4) 1 (1 / 8) (2 / 5) (1 / 5) 1 1 1 4 1 1 4 1 1 6
      (fun _ ↦ 1) (fun _ ↦ 2) (fun _ ↦ 1) (fun _ ↦ 1 / 4) (fun _ ↦ v_g)
      (fun _ ↦ 1) (fun _ ↦ -1 / 2) (fun _ ↦ 2) (fun _ ↦ -3 / 4) (fun _ ↦ i_eq) (fun _ ↦ 0)
      Set.univ ∧
    ‖m_eq‖ ≤ 1 / Real.sqrt 2 ∧
    activePower v_g i_eq = 2 ∧
    ((1 / 4 : ℝ) * 1 ^ 2 + (1 / 8) * 2 ^ 2 + 1 * (1 / 4)) = 1 ∧
    activePower v_g i_eq ≠ (1 / 4 : ℝ) * 1 ^ 2 + (1 / 8) * 2 ^ 2 + 1 * (1 / 4) := by
  dsimp only
  obtain ⟨_, _, _, _, hdrive, hcl, hbal, _⟩ := nonvacuity_drive_and_ofo_witness
  set i_eq : EuclideanSpace ℝ (Fin 2) := steadyStateCurrent 2 1 unitGridVoltage
  set m_eq : EuclideanSpace ℝ (Fin 2) := unsatModVector (1 / 5) (2 / 5) 1 2 2 1 unitGridVoltage
  have hm_norm : ‖m_eq‖ ≤ 1 / Real.sqrt 2 := by
    have hm_sq : ‖m_eq‖ ^ 2 * (2 : ℝ) ^ 2 = 2 / 5 := by
      have h := norm_sq_unsatModVector_mul_sq (1 / 5) (2 / 5) 1 2 2 1 (by norm_num)
        unitGridVoltage_ne_zero
      rw [norm_unitGridVoltage, norm_sq_impedanceCLM] at h
      linarith
    have hsq : ‖m_eq‖ ^ 2 ≤ (1 / Real.sqrt 2) ^ 2 := by
      rw [div_pow, one_pow, Real.sq_sqrt (by norm_num)]
      linarith
    exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)
  have hP : activePower unitGridVoltage i_eq = 2 :=
    activePower_steadyStateCurrent 2 1 unitGridVoltage_ne_zero
  exact ⟨hdrive, hcl, hm_norm, hP, by norm_num, ne_of_eq_of_ne hP (by norm_num)⟩

/-- **Erratum 3 counterexample (`control.tex`, line 335)**:
When `\mu(k) \in ((\gamma + \|v_g(k)\|^{-2})^{-1}, 2\|v_g(k)\|^2 / (1 + \gamma\|v_g(k)\|^2))`
(here `\gamma = 1, \|v_g\| = 1, \mu = 3/4`), the contraction factor `\epsilon(k) = -1/2` is
negative, so the unsigned bound `\psi((l+1)m) \le \epsilon(lm)\psi(lm) + \dots` fails along a
complete closed-loop trajectory `Q_g^\star(k) = (-1/2)^k` satisfying all hypotheses of Theorem 1
(`\psi(1) = 1/2 > -1/2 = \epsilon(0)\psi(0) + \dots`). -/
theorem erratum3_signed_contraction_counterexample :
    let v_g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let μ : ℝ := 3 / 4
    let Q_g_star : ℕ → ℝ := fun k ↦ (-1 / 2 : ℝ) ^ k
    let Q_bar : ℕ → ℝ := fun _ ↦ 0
    let i_g : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ steadyStateCurrent 0 (Q_g_star (k - 1)) v_g
    0 < μ ∧ μ < 2 * ‖v_g‖ ^ 2 / (1 + 1 * ‖v_g‖ ^ 2) ∧
      ofoContractionRate 1 μ v_g = -1 / 2 ∧
      IsOfoTrajectory 1 1 1 4 2 1 1
        (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ μ) (fun _ ↦ v_g) i_g Q_g_star ∧
      IsInnerLoopExpStable 1 1 1 (fun _ ↦ 0) Q_g_star (fun _ ↦ v_g) i_g ∧
      IsPiecewiseConstantDisturbance 1 (fun _ ↦ 0) (fun _ ↦ v_g) ∧
      (∀ k : ℕ, Q_bar k ∈ ofoConstraintSet 1 1 1 4 2 0 v_g ∧
        IsMinOn (ofoReducedObjective 1 0 0 v_g)
          (ofoConstraintSet 1 1 1 4 2 0 v_g) (Q_bar k)) ∧
      ofoError Q_g_star Q_bar 1 = 1 / 2 ∧
      ofoContractionRate 1 μ v_g * ofoError Q_g_star Q_bar 0 +
          |Q_bar 0 - Q_bar 1| + 1 * (3 / 4) * ‖v_g‖ *
            ‖i_g 0 - steadyStateCurrent 0 (Q_g_star 0) v_g‖ * Real.exp (-1) = -1 / 2 ∧
      ofoContractionRate 1 μ v_g * ofoError Q_g_star Q_bar 0 +
          |Q_bar 0 - Q_bar 1| + 1 * (3 / 4) * ‖v_g‖ *
            ‖i_g 0 - steadyStateCurrent 0 (Q_g_star 0) v_g‖ * Real.exp (-1) <
        ofoError Q_g_star Q_bar 1 := by
  dsimp only
  set Q_g_star : ℕ → ℝ := fun k ↦ (-1 / 2 : ℝ) ^ k
  set Q_bar : ℕ → ℝ := fun _ ↦ 0
  set i_g : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ steadyStateCurrent 0 (Q_g_star (k - 1)) unitGridVoltage
  have hμ_lt : (3 / 4 : ℝ) < 2 * ‖unitGridVoltage‖ ^ 2 / (1 + 1 * ‖unitGridVoltage‖ ^ 2) := by
    rw [norm_unitGridVoltage]; norm_num
  have hε : ofoContractionRate 1 (3 / 4) unitGridVoltage = -1 / 2 := by
    rw [ofoContractionRate_def, norm_unitGridVoltage]; norm_num
  have hmem : ∀ Q : ℝ, -1 ≤ Q → Q ≤ 1 →
      Q ∈ ofoConstraintSet 1 1 1 4 2 0 unitGridVoltage := fun Q hlo hhi ↦ by
    have hq2 : Q ^ 2 ≤ 1 := by nlinarith
    exact mem_ofoConstraintSet_unitGridVoltage (by nlinarith) (by nlinarith)
  have htraj : IsOfoTrajectory 1 1 1 4 2 1 1
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 3 / 4) (fun _ ↦ unitGridVoltage) i_g Q_g_star := by
    rw [isOfoTrajectory_iff]; intro k
    dsimp only [i_g]
    simp only [Nat.add_sub_cancel, ofoTrigger_of_dvd (one_dvd k), mul_one]
    rw [ofoCompositeGrad_steadyState 1 0 0 _ unitGridVoltage_ne_zero, norm_unitGridVoltage]
    have hq_le := abs_le.mp (show |Q_g_star (k + 1)| ≤ 1 by
      dsimp only [Q_g_star]
      rw [abs_pow, abs_div, abs_neg, abs_one, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
      exact pow_le_one₀ (by norm_num) (by norm_num))
    have hstep : Q_g_star k - (3 / 4 : ℝ) * (1 * (Q_g_star k - 0) +
        (1 ^ 2)⁻¹ * Q_g_star k) = Q_g_star (k + 1) := by dsimp only [Q_g_star]; rw [pow_succ']; ring
    rw [hstep, Optimization.metricProj_eq_self (hmem _ hq_le.1 hq_le.2)]
  have hpi : IsInnerLoopExpStable 1 1 1 (fun _ ↦ 0) Q_g_star (fun _ ↦ unitGridVoltage) i_g := by
    rw [isInnerLoopExpStable_def]; intro l d hd
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
    · simp
    · dsimp only [i_g]
      simp only [mul_one, add_tsub_cancel_right, sub_self, norm_zero, one_mul, Nat.cast_one]
      positivity
  have hpc := isPiecewiseConstantDisturbance_const 1 0 unitGridVoltage
  have hopt : ∀ k : ℕ, Q_bar k ∈ ofoConstraintSet 1 1 1 4 2 0 unitGridVoltage ∧
      IsMinOn (ofoReducedObjective 1 0 0 unitGridVoltage)
        (ofoConstraintSet 1 1 1 4 2 0 unitGridVoltage) (Q_bar k) := fun _ ↦
    ⟨hmem 0 (by norm_num) zero_le_one, isMinOn_ofoReducedObjective_unitGridVoltage_zero _⟩
  have herr1 : ofoError Q_g_star Q_bar 1 = 1 / 2 := by rw [ofoError_def]; norm_num [Q_g_star, Q_bar]
  have herr0 : ofoError Q_g_star Q_bar 0 = 1 := by rw [ofoError_def]; norm_num [Q_g_star, Q_bar]
  have hrhs : ofoContractionRate 1 (3 / 4) unitGridVoltage * ofoError Q_g_star Q_bar 0 +
      |Q_bar 0 - Q_bar 1| + 1 * (3 / 4) * ‖unitGridVoltage‖ *
        ‖i_g 0 - steadyStateCurrent 0 (Q_g_star 0) unitGridVoltage‖ * Real.exp (-1) = -1 / 2 := by
    dsimp only [i_g, Q_bar]; rw [hε, herr0]; simp
  exact ⟨by norm_num, hμ_lt, hε, htraj, hpi, hpc, hopt, herr1, hrhs,
    lt_of_eq_of_lt hrhs (by rw [herr1]; norm_num)⟩

/-- **Erratum 4 counterexample (`CDC2025.tex`, lines 124–127)**:
When the optimal setpoint `\bar{Q}_g^\star(k)` jumps between trigger instants (here `m = 2` with
`\bar{Q}_g^\star(0) = \bar{Q}_g^\star(1) = 0` and `\bar{Q}_g^\star(2) = 1`), the intermediate
bound `\psi((l+1)m) \le |\epsilon(lm)|\psi(lm) + |\bar{Q}_g^\star(lm) - \bar{Q}_g^\star(lm+1)| +
\dots` fails along a complete closed-loop trajectory satisfying all hypotheses of Theorem 1
(`1 > 0`), whereas Theorem 1 (`theorem1_ofo_recursive_bound`) uses the full period jump
`|\bar{Q}_g^\star(lm) - \bar{Q}_g^\star((l+1)m)|`. -/
theorem erratum4_inter_trigger_opt_jump_counterexample :
    let v_g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let Q_g_ref : ℕ → ℝ := fun k ↦ if k < 2 then 0 else 2
    let Q_bar : ℕ → ℝ := fun k ↦ if k < 2 then 0 else 1
    let Q_g_star : ℕ → ℝ := fun k ↦ if k = 0 then 20 else if k < 3 then 0 else 1
    let q_curr : ℕ → ℝ := fun k ↦ if k ≤ 2 then 20 else if k = 3 then 0 else 1
    let i_g : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ steadyStateCurrent 0 (q_curr k) v_g
    IsOfoTrajectory 1 1 1 42 20 1 2
      (fun _ ↦ 0) Q_g_ref (fun _ ↦ 1 / 2) (fun _ ↦ v_g) i_g Q_g_star ∧
    IsInnerLoopExpStable 2 1 1 (fun _ ↦ 0) Q_g_star (fun _ ↦ v_g) i_g ∧
    IsPiecewiseConstantDisturbance 2 (fun _ ↦ 0) (fun _ ↦ v_g) ∧
    (∀ k : ℕ, Q_bar k ∈ ofoConstraintSet 1 1 1 42 20 0 v_g ∧
      IsMinOn (ofoReducedObjective 1 (Q_g_ref k) 0 v_g)
        (ofoConstraintSet 1 1 1 42 20 0 v_g) (Q_bar k)) ∧
    ofoError Q_g_star Q_bar 2 = 1 ∧
    |ofoContractionRate 1 (1 / 2) v_g| * ofoError Q_g_star Q_bar 0 +
        |Q_bar 0 - Q_bar 1| + 1 * (1 / 2) * ‖v_g‖ *
          ‖i_g 0 - steadyStateCurrent 0 (Q_g_star 0) v_g‖ * Real.exp (-1) = 0 ∧
    |ofoContractionRate 1 (1 / 2) v_g| * ofoError Q_g_star Q_bar 0 +
        |Q_bar 0 - Q_bar 1| + 1 * (1 / 2) * ‖v_g‖ *
          ‖i_g 0 - steadyStateCurrent 0 (Q_g_star 0) v_g‖ * Real.exp (-1) <
      ofoError Q_g_star Q_bar 2 := by
  dsimp only
  set Q_g_ref : ℕ → ℝ := fun k ↦ if k < 2 then 0 else 2
  set Q_bar : ℕ → ℝ := fun k ↦ if k < 2 then 0 else 1
  set Q_g_star : ℕ → ℝ := fun k ↦ if k = 0 then 20 else if k < 3 then 0 else 1
  set q_curr : ℕ → ℝ := fun k ↦ if k ≤ 2 then 20 else if k = 3 then 0 else 1
  set i_g : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦ steadyStateCurrent 0 (q_curr k) unitGridVoltage
  set C := ofoConstraintSet 1 1 1 42 20 0 unitGridVoltage
  have hmem : ∀ Q : ℝ, -20 ≤ Q → Q ≤ 20 → Q ∈ C := fun Q hlo hhi ↦ by
    have hq2 : Q ^ 2 ≤ 400 := by nlinarith
    exact mem_ofoConstraintSet_unitGridVoltage (by nlinarith) (by nlinarith)
  have hQ_mem : ∀ k : ℕ, Q_g_star k ∈ C := fun k ↦ by
    dsimp only [Q_g_star]; split_ifs <;> exact hmem _ (by norm_num) (by norm_num)
  have htraj : IsOfoTrajectory 1 1 1 42 20 1 2
      (fun _ ↦ 0) Q_g_ref (fun _ ↦ 1 / 2) (fun _ ↦ unitGridVoltage) i_g Q_g_star := by
    rw [isOfoTrajectory_iff]; intro k
    rcases k with _ | _ | _ | k
    · dsimp only [i_g]
      have hq1 : q_curr 1 = 20 := by simp [q_curr]
      have hQ0 : Q_g_star 0 = 20 := by simp [Q_g_star]
      have hQ1 : Q_g_star 1 = 0 := by simp [Q_g_star]
      rw [ofoTrigger_of_dvd (dvd_zero 2), hq1, ← hQ0,
        ofoCompositeGrad_steadyState 1 (Q_g_ref 0) 0 _ unitGridVoltage_ne_zero,
        norm_unitGridVoltage, hQ0]
      have hstep : (20 : ℝ) - (1 / 2 : ℝ) * 1 * (1 * (20 - Q_g_ref 0) + (1 ^ 2)⁻¹ * 20) =
          Q_g_star 1 := by simp [Q_g_ref, hQ1]; norm_num
      rw [hstep, Optimization.metricProj_eq_self (hQ_mem 1)]
    · rw [ofoTrigger_of_not_dvd (by decide : ¬ 2 ∣ (1 : ℕ)), mul_zero, zero_mul, sub_zero,
        Optimization.metricProj_eq_self (hQ_mem 1)]
      simp [Q_g_star]
    · dsimp only [i_g]
      have hq3 : q_curr 3 = 0 := by simp [q_curr]
      have hQ2 : Q_g_star 2 = 0 := by simp [Q_g_star]
      have hQ3 : Q_g_star 3 = 1 := by simp [Q_g_star]
      have hgrad : ofoCompositeGrad 1 (Q_g_ref 2) unitGridVoltage
          (steadyStateCurrent 0 (q_curr 3) unitGridVoltage) (Q_g_star 2) =
          1 * (Q_g_star 2 - Q_g_ref 2) + (1 ^ 2)⁻¹ * Q_g_star 2 := by
        rw [hq3, hQ2, ofoCompositeGrad_steadyState 1 (Q_g_ref 2) 0 0 unitGridVoltage_ne_zero,
          norm_unitGridVoltage]
      rw [ofoTrigger_of_dvd (dvd_refl 2), hgrad]
      have hstep : Q_g_star 2 - (1 / 2 : ℝ) * 1 *
          (1 * (Q_g_star 2 - Q_g_ref 2) + (1 ^ 2)⁻¹ * Q_g_star 2) = Q_g_star 3 := by
        simp [Q_g_ref, hQ2, hQ3]
      rw [hstep, Optimization.metricProj_eq_self (hQ_mem 3)]
    · dsimp only [i_g]
      have hq4 : q_curr (k + 3 + 1) = 1 := by simp [q_curr]
      have hQ3 : Q_g_star (k + 3) = 1 := by simp [Q_g_star]
      have hQ4 : Q_g_star (k + 3 + 1) = 1 := by simp [Q_g_star]
      have hgrad : ofoCompositeGrad 1 (Q_g_ref (k + 3)) unitGridVoltage
          (steadyStateCurrent 0 (q_curr (k + 3 + 1)) unitGridVoltage) (Q_g_star (k + 3)) =
          1 * (Q_g_star (k + 3) - Q_g_ref (k + 3)) + (1 ^ 2)⁻¹ * Q_g_star (k + 3) := by
        rw [hq4, hQ3, ofoCompositeGrad_steadyState 1 (Q_g_ref (k + 3)) 0 1 unitGridVoltage_ne_zero,
          norm_unitGridVoltage]
      rw [hgrad]
      have hstep : Q_g_star (k + 3) - (1 / 2 : ℝ) * ofoTrigger 2 (k + 3) *
          (1 * (Q_g_star (k + 3) - Q_g_ref (k + 3)) + (1 ^ 2)⁻¹ * Q_g_star (k + 3)) =
          Q_g_star (k + 3 + 1) := by simp [Q_g_ref, hQ3, hQ4]; norm_num
      rw [hstep, Optimization.metricProj_eq_self (hQ_mem (k + 3 + 1))]
  have hpi : IsInnerLoopExpStable 2 1 1 (fun _ ↦ 0) Q_g_star (fun _ ↦ unitGridVoltage) i_g := by
    rw [isInnerLoopExpStable_def]; intro l d hd
    dsimp only [i_g]
    rw [norm_steadyStateCurrent_zero_unitGridVoltage_sub,
      norm_steadyStateCurrent_zero_unitGridVoltage_sub]
    rcases l with _ | _ | l
    · have hq : q_curr (0 * 2 + d) = 20 := by simp [q_curr]; omega
      have hQ : Q_g_star (0 * 2) = 20 := by simp [Q_g_star]
      rw [hq, hQ, sub_self, abs_zero]; positivity
    · have hq2 : q_curr (1 * 2) = 20 := by simp [q_curr]
      have hQ2 : Q_g_star (1 * 2) = 0 := by simp [Q_g_star]
      rw [show |q_curr (1 * 2) - Q_g_star (1 * 2)| = 20 by rw [hq2, hQ2]; norm_num]
      rcases (by omega : d = 0 ∨ d = 1 ∨ d = 2) with rfl | rfl | rfl
      · simp [hq2, hQ2]
      · have hq3 : q_curr (1 * 2 + 1) = 0 := by simp [q_curr]
        rw [hq3, hQ2, sub_self, abs_zero]; positivity
      · have hq4 : q_curr (1 * 2 + 2) = 1 := by simp [q_curr]
        rw [hq4, hQ2, sub_zero, abs_of_pos zero_lt_one, one_mul]
        have hexp2 : Real.exp 2 ≤ 20 := by
          have h2 : Real.exp 2 = Real.exp 1 * Real.exp 1 := by rw [← Real.exp_add]; norm_num
          nlinarith [Real.exp_pos 1, Real.exp_one_lt_d9]
        have hinv : (20 : ℝ)⁻¹ ≤ Real.exp (-2) := by
          rw [Real.exp_neg]; exact inv_anti₀ (Real.exp_pos 2) hexp2
        calc (1 : ℝ) = 20 * (20 : ℝ)⁻¹ := by norm_num
          _ ≤ 20 * Real.exp (-2) := mul_le_mul_of_nonneg_left hinv (by norm_num)
          _ = 20 * Real.exp (-1 * ((2 : ℕ) : ℝ)) := by norm_num
    · have hq_big : q_curr ((l + 1 + 1) * 2 + d) = 1 := by
        dsimp only [q_curr]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
      have hQ_big : Q_g_star ((l + 1 + 1) * 2) = 1 := by
        dsimp only [Q_g_star]; rw [ite_eq_right_iff.mpr (by omega), ite_eq_right_iff.mpr (by omega)]
      rw [hq_big, hQ_big, sub_self, abs_zero]; positivity
  have hpc := isPiecewiseConstantDisturbance_const 2 0 unitGridVoltage
  have hopt : ∀ k : ℕ, Q_bar k ∈ C ∧
      IsMinOn (ofoReducedObjective 1 (Q_g_ref k) 0 unitGridVoltage) C (Q_bar k) := fun k ↦ by
    dsimp only [Q_bar, Q_g_ref]
    by_cases hk : k < 2
    · rw [ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hk),
        ite_eq_left_iff.mpr fun hn ↦ False.elim (hn hk)]
      exact ⟨hmem 0 (by norm_num) (by norm_num),
        isMinOn_ofoReducedObjective_unitGridVoltage_zero C⟩
    · rw [ite_eq_right_iff.mpr fun hp ↦ False.elim (hk hp),
        ite_eq_right_iff.mpr fun hp ↦ False.elim (hk hp)]
      refine ⟨hmem 1 (by norm_num) (by norm_num), fun Q _ ↦ ?_⟩
      change ofoReducedObjective 1 2 0 unitGridVoltage 1 ≤
        ofoReducedObjective 1 2 0 unitGridVoltage Q
      rw [ofoReducedObjective_eq 1 2 0 unitGridVoltage_ne_zero 1,
        ofoReducedObjective_eq 1 2 0 unitGridVoltage_ne_zero Q, norm_unitGridVoltage]
      nlinarith [sq_nonneg (Q - 1)]
  have herr2 : ofoError Q_g_star Q_bar 2 = 1 := by rw [ofoError_def]; norm_num [Q_g_star, Q_bar]
  have hrhs : |ofoContractionRate 1 (1 / 2) unitGridVoltage| * ofoError Q_g_star Q_bar 0 +
      |Q_bar 0 - Q_bar 1| + 1 * (1 / 2) * ‖unitGridVoltage‖ *
        ‖i_g 0 - steadyStateCurrent 0 (Q_g_star 0) unitGridVoltage‖ * Real.exp (-1) = 0 := by
    have hε : ofoContractionRate 1 (1 / 2) unitGridVoltage = 0 := by
      rw [ofoContractionRate_def, norm_unitGridVoltage]; norm_num
    dsimp only [i_g, Q_bar]; rw [hε]; simp [q_curr, Q_g_star]
  exact ⟨htraj, hpi, hpc, hopt, herr2, hrhs, lt_of_eq_of_lt hrhs (by rw [herr2]; norm_num)⟩

/-- **Erratum 5 counterexample (`control.tex`, line 357)**:
Under overvoltage (`\alpha_v = 5 > 1`, `\|v_g\| = 5 = \alpha_v v_{g,\mathrm{nom}}`), Corollary 1's
asymptotic upper bound requires the factor `\alpha_v \alpha_q P_{g,\mathrm{max}}`. Along an
explicit closed-loop trajectory satisfying all hypotheses of Corollary 1, the asymptotic tracking
error equals `\limsup_{l \to \infty} \psi(l) = 5/4`, strictly exceeding the un-repaired bound
`1 < 5/4` (which omits `\alpha_v`), while satisfying the repaired bound `5 \ge 5/4`. -/
theorem erratum5_corollary1_overvoltage_factor_counterexample :
    let v_g : EuclideanSpace ℝ (Fin 2) := (5 : ℝ) • EuclideanSpace.single 0 1
    let C_2 : ℝ := Real.log 5
    let Q_g_star : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * (5 / 4)
    let Q_bar : ℕ → ℝ := fun _ ↦ 0
    let i_g : ℕ → EuclideanSpace ℝ (Fin 2) :=
      fun k ↦ EuclideanSpace.single 1 ((-1 : ℝ) ^ k * (3 / 8))
    IsOfoTrajectory 1 1 1 10 1 0 1
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 100 / 3) (fun _ ↦ v_g) i_g Q_g_star ∧
    IsInnerLoopExpStable 1 1 C_2 (fun _ ↦ 0) Q_g_star (fun _ ↦ v_g) i_g ∧
    IsPiecewiseConstantDisturbance 1 (fun _ ↦ 0) (fun _ ↦ v_g) ∧
    (∀ k : ℕ, Q_bar k ∈ ofoConstraintSet 1 1 1 10 1 0 v_g ∧
      IsMinOn (ofoReducedObjective 0 0 0 v_g)
        (ofoConstraintSet 1 1 1 10 1 0 v_g) (Q_bar k)) ∧
    (∀ k : ℕ, ‖steadyStateCurrent 0 (Q_g_star k) v_g‖ ≤ 1) ∧
    (∀ _ : ℕ, |ofoContractionRate 0 (100 / 3) v_g| ≤ 1 / 3) ∧
    (0 ≤ 1 * Real.exp (-C_2 * (1 : ℝ)) ∧ 1 * Real.exp (-C_2 * (1 : ℝ)) < 1) ∧
    (1 : ℝ) < 5 ∧
    Filter.limsup (fun l ↦ ofoError Q_g_star Q_bar (l * 1)) Filter.atTop = 5 / 4 ∧
    (1 - (1 / 3 : ℝ))⁻¹ *
        (0 + 2 * 1 * (4 / 3) * 1 * 1 * Real.exp (-C_2) /
          (1 - 1 * Real.exp (-C_2 * (1 : ℝ)))) = 1 ∧
    (1 - (1 / 3 : ℝ))⁻¹ *
        (0 + 2 * 1 * (4 / 3) * 1 * 1 * Real.exp (-C_2) /
          (1 - 1 * Real.exp (-C_2 * (1 : ℝ)))) <
      Filter.limsup (fun l ↦ ofoError Q_g_star Q_bar (l * 1)) Filter.atTop ∧
    Filter.limsup (fun l ↦ ofoError Q_g_star Q_bar (l * 1)) Filter.atTop ≤
      (1 - (1 / 3 : ℝ))⁻¹ *
        (0 + 2 * 1 * (4 / 3) * 5 * 1 * 1 * Real.exp (-C_2) /
          (1 - 1 * Real.exp (-C_2 * (1 : ℝ)))) := by
  dsimp only
  set v_g : EuclideanSpace ℝ (Fin 2) := (5 : ℝ) • unitGridVoltage
  set C_2 : ℝ := Real.log 5
  set Q_g_star : ℕ → ℝ := fun k ↦ (-1 : ℝ) ^ k * (5 / 4)
  set Q_bar : ℕ → ℝ := fun _ ↦ 0
  set i_g : ℕ → EuclideanSpace ℝ (Fin 2) :=
    fun k ↦ EuclideanSpace.single 1 ((-1 : ℝ) ^ k * (3 / 8))
  have hv_norm : ‖v_g‖ = 5 := by
    rw [norm_smul, norm_unitGridVoltage, Real.norm_of_nonneg (by norm_num)]; norm_num
  have hv_ne : v_g ≠ 0 := by intro h; rw [h, norm_zero] at hv_norm; norm_num at hv_norm
  have hexp_val : Real.exp (-C_2) = 1 / 5 := by
    dsimp only [C_2]; rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hss : ∀ k : ℕ, steadyStateCurrent 0 (Q_g_star k) v_g =
      EuclideanSpace.single 1 (-((-1 : ℝ) ^ k * (1 / 4))) := fun k ↦ by
    rw [steadyStateCurrent_def, hv_norm]; ext i
    fin_cases i <;>
      simp [v_g, unitGridVoltage, jLin_apply_zero, jLin_apply_one, Q_g_star]; ring
  have hmem : ∀ Q : ℝ, -2 ≤ Q → Q ≤ 2 → Q ∈ ofoConstraintSet 1 1 1 10 1 0 v_g := fun Q hlo hhi ↦ by
    rw [mem_ofoConstraintSet_iff, norm_sq_v_sub_impedanceLin_steadyStateCurrent 1 1 1 0 Q hv_ne,
      hv_norm, norm_sq_impedanceCLM]
    have hq2 : Q ^ 2 ≤ 4 := by nlinarith
    refine ⟨by nlinarith, by nlinarith⟩
  have hsens : steadyStateSensitivity v_g = EuclideanSpace.single 1 (-1 / 5) := by
    rw [steadyStateSensitivity_def, hv_norm]; ext i
    fin_cases i <;> simp [v_g, unitGridVoltage, jLin_apply_zero, jLin_apply_one]; ring
  have htraj : IsOfoTrajectory 1 1 1 10 1 0 1
      (fun _ ↦ 0) (fun _ ↦ 0) (fun _ ↦ 100 / 3) (fun _ ↦ v_g) i_g Q_g_star := by
    rw [isOfoTrajectory_iff]; intro k
    rw [ofoTrigger_of_dvd (one_dvd k), ofoCompositeGrad_def, hsens]
    have hinner :
        ⟪(EuclideanSpace.single 1 (-1 / 5) : EuclideanSpace ℝ (Fin 2)), i_g (k + 1)⟫_ℝ =
          (-1 : ℝ) ^ k * (3 / 40) := by
      dsimp only [i_g]; rw [PiLp.inner_apply, Fin.sum_univ_two]; simp [pow_succ']; ring
    rw [hinner]
    have hstep : Q_g_star k - (100 / 3 : ℝ) * 1 * (0 * (Q_g_star k - 0) +
        (-1 : ℝ) ^ k * (3 / 40)) = Q_g_star (k + 1) := by
      dsimp only [Q_g_star]; rw [pow_succ']; ring
    have hq_le := abs_le.mp (show |Q_g_star (k + 1)| ≤ 2 by
      dsimp only [Q_g_star]
      rw [abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
      norm_num)
    rw [hstep, Optimization.metricProj_eq_self (hmem _ hq_le.1 hq_le.2)]
  have hpi : IsInnerLoopExpStable 1 1 C_2 (fun _ ↦ 0) Q_g_star (fun _ ↦ v_g) i_g := by
    rw [isInnerLoopExpStable_def]; intro l d hd
    have herr_l : ‖i_g (l * 1) - steadyStateCurrent 0 (Q_g_star (l * 1)) v_g‖ = 5 / 8 := by
      dsimp only [i_g]; rw [hss, norm_single_one_sub]
      have hid : (-1 : ℝ) ^ (l * 1) * (3 / 8) - -((-1 : ℝ) ^ (l * 1) * (1 / 4)) =
          (-1 : ℝ) ^ (l * 1) * (5 / 8) := by ring
      rw [hid, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 5 / 8)]
    rcases (by omega : d = 0 ∨ d = 1) with rfl | rfl
    · simp
    · have herr_l1 :
          ‖i_g (l * 1 + 1) - steadyStateCurrent 0 (Q_g_star (l * 1)) v_g‖ = 1 / 8 := by
        dsimp only [i_g]; rw [hss, norm_single_one_sub]
        have hid : (-1 : ℝ) ^ (l * 1 + 1) * (3 / 8) - -((-1 : ℝ) ^ (l * 1) * (1 / 4)) =
            (-1 : ℝ) ^ (l * 1) * (-1 / 8) := by rw [pow_succ']; ring
        rw [hid, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
          abs_div, abs_neg, abs_one, abs_of_pos (by norm_num : (0 : ℝ) < 8)]
      rw [herr_l1, herr_l, Nat.cast_one, mul_one, hexp_val]; norm_num
  have hpc := isPiecewiseConstantDisturbance_const 1 0 v_g
  have hopt : ∀ k : ℕ, Q_bar k ∈ ofoConstraintSet 1 1 1 10 1 0 v_g ∧
      IsMinOn (ofoReducedObjective 0 0 0 v_g)
        (ofoConstraintSet 1 1 1 10 1 0 v_g) (Q_bar k) := fun _ ↦
    ⟨hmem 0 (by norm_num) (by norm_num), fun Q _ ↦ by
      change ofoReducedObjective 0 0 0 v_g 0 ≤ ofoReducedObjective 0 0 0 v_g Q
      rw [ofoReducedObjective_eq 0 0 0 hv_ne 0, ofoReducedObjective_eq 0 0 0 hv_ne Q, hv_norm]
      nlinarith [sq_nonneg Q]⟩
  have hcur : ∀ k : ℕ, ‖steadyStateCurrent 0 (Q_g_star k) v_g‖ ≤ 1 := fun k ↦ by
    rw [hss, PiLp.norm_single, Real.norm_eq_abs, abs_neg, abs_mul, abs_pow, abs_neg, abs_one,
      one_pow, one_mul, abs_of_pos (by norm_num : (0 : ℝ) < 1 / 4)]; norm_num
  have hε : ∀ _ : ℕ, |ofoContractionRate 0 (100 / 3) v_g| ≤ 1 / 3 := fun _ ↦ by
    rw [ofoContractionRate_def, hv_norm]; norm_num
  have hr : 0 ≤ 1 * Real.exp (-C_2 * (1 : ℝ)) ∧ 1 * Real.exp (-C_2 * (1 : ℝ)) < 1 := by
    simp only [mul_one, one_mul, hexp_val]; exact ⟨by norm_num, by norm_num⟩
  have hlimsup : Filter.limsup (fun l ↦ ofoError Q_g_star Q_bar (l * 1)) Filter.atTop = 5 / 4 := by
    have hconst : (fun l ↦ ofoError Q_g_star Q_bar (l * 1)) = fun _ ↦ (5 / 4 : ℝ) := by
      ext l; rw [ofoError_def]; dsimp only [Q_g_star, Q_bar]
      rw [sub_zero, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
        abs_of_pos (by norm_num : (0 : ℝ) < 5 / 4)]
    rw [hconst]; exact tendsto_const_nhds.limsup_eq
  have hunrep : (1 - (1 / 3 : ℝ))⁻¹ *
      (0 + 2 * 1 * (4 / 3) * 1 * 1 * Real.exp (-C_2) /
        (1 - 1 * Real.exp (-C_2 * (1 : ℝ)))) = 1 := by
    simp only [mul_one, one_mul, hexp_val]; norm_num
  have hcor1 := corollary1_ofo_asymptotic_bound (C_3 := 4 / 3) (ΔQ_max := 0) (v_g_max := 5)
    (α_v := 5) (α_q := 1) (P_g_max := 1) (v_g_nom := 1)
    (by norm_num : 0 < 1) zero_le_one (by norm_num) htraj hpi hpc (fun _ ↦ hv_ne)
    (fun _ ↦ by rw [hv_norm]; norm_num) hopt hcur (by norm_num) (by norm_num) hε
    (fun _ ↦ by norm_num) (fun _ ↦ by rw [hv_norm])
    (by simpa only [Nat.cast_one] using hr.1) (by simpa only [Nat.cast_one] using hr.2)
    one_ne_zero (by norm_num) (by ring)
  simp only [Nat.cast_one] at hcor1
  refine ⟨htraj, hpi, hpc, hopt, hcur, hε, hr, by norm_num, hlimsup, hunrep,
    by rw [hunrep, hlimsup]; norm_num, hcor1⟩

/-- **Erratum 6 theorem (`control.tex`, lines 203–223; `results.tex`, lines 39–41)**:
Evaluating the activation functions `\Gamma_1` and `\Gamma_2` on the post-saturation signals
`i_g^\star = \mathrm{circSat}_{i_{g,\max}}(h(Q_g^\star, d))` and
`m_g = \mathrm{circSat}_{1/\sqrt{2}}(\dots)` yields `\Gamma_1(i_g^\star) = 0` and
`\Gamma_2(m_g) = 0` identically whenever `0 \le i_{g,\max}`. -/
theorem erratum6_post_saturation_activation_vanishes
    {i_g_max : ℝ} (hi : 0 ≤ i_g_max)
    (R_g L_g ω₀ v_dc_ref K_pg K_ig P_g_star Q_g_star : ℝ)
    (v_g i_g i_g_star x_g : EuclideanSpace ℝ (Fin 2)) :
    currentActivation i_g_max (currentRefSat i_g_max P_g_star Q_g_star v_g) = 0 ∧
      modActivation (modVectorCtrl R_g L_g ω₀ v_dc_ref K_pg K_ig v_g i_g i_g_star x_g) = 0 := by
  refine ⟨?_, ?_⟩
  · rw [currentActivation_eq_zero_iff, currentRefSat_def]; exact norm_circSat_le hi _
  · rw [modActivation_eq_zero_iff, modVectorCtrl_def]; exact norm_circSat_le (by positivity) _

/-- **Erratum 7 theorem (`CDC2025.tex`, line 187)**:
The unrolling `\eqref{transients}` prints the single-step factor `(1 - (C_1 e^{-C_2})^t) /
(1 - C_1 e^{-C_2})` instead of the per-period factor `(1 - r^t) / (1 - r)` with
`r = C_1 e^{-C_2 m}`. Without any division-by-zero totalization:
1. At `m = 2, C_1 = 2 > 0, C_2 = \log 2 > 0`, time-scale separation `C_1 e^{-2 C_2} = 1/2 < 1`
   holds while the printed denominator `1 - C_1 e^{-C_2} = 0` vanishes.
2. At `m = 2, C_1 = 3 > 0, C_2 = \log 2 > 0`, time-scale separation `r = C_1 e^{-2 C_2} = 3/4 < 1`
   holds and the printed denominator `1 - C_1 e^{-C_2} = -1/2 ≠ 0` is strictly nonzero, yet the
   printed factor `(1 - (C_1 e^{-C_2})^t) / (1 - C_1 e^{-C_2})` equals `65/8 > 4 = (1 - r)⁻¹` at
   `t = 4` and diverges to `+\infty` as `t \to \infty`, whereas the repaired per-period factor
   `(1 - r^t) / (1 - r)` stays below `(1 - r)⁻¹ = 4` and converges to `4`. -/
theorem erratum7_transient_geom_ratio_counterexample :
    let C_2 : ℝ := Real.log 2
    let r₁ : ℝ := 2 * Real.exp (-C_2 * (2 : ℝ))
    let r₂ : ℝ := 3 * Real.exp (-C_2 * (2 : ℝ))
    let q₂ : ℝ := 3 * Real.exp (-C_2)
    (0 < (2 : ℝ) ∧ 0 < C_2 ∧ 0 ≤ r₁ ∧ r₁ < 1 ∧ 1 - 2 * Real.exp (-C_2) = 0) ∧
    (0 < (3 : ℝ) ∧ 0 ≤ r₂ ∧ r₂ < 1 ∧ 1 - q₂ ≠ 0 ∧
      (1 - r₂)⁻¹ = 4 ∧
      (1 - q₂ ^ 4) / (1 - q₂) = 65 / 8 ∧
      (1 - r₂)⁻¹ < (1 - q₂ ^ 4) / (1 - q₂) ∧
      Filter.Tendsto (fun t : ℕ ↦ (1 - q₂ ^ t) / (1 - q₂)) Filter.atTop Filter.atTop ∧
      Filter.Tendsto (fun t : ℕ ↦ (1 - r₂ ^ t) / (1 - r₂)) Filter.atTop (nhds (1 - r₂)⁻¹)) := by
  dsimp only
  set C_2 : ℝ := Real.log 2
  have hC2_pos : 0 < C_2 := Real.log_pos (by norm_num)
  have hexp1 : Real.exp (-C_2) = 1 / 2 := by
    dsimp only [C_2]; rw [Real.exp_neg, Real.exp_log (by norm_num)]; norm_num
  have hexp2 : Real.exp (-C_2 * 2) = 1 / 4 := by
    rw [show -C_2 * 2 = (-C_2) + (-C_2) by ring, Real.exp_add, hexp1]; norm_num
  have hr1 : 2 * Real.exp (-C_2 * (2 : ℝ)) = 1 / 2 := by rw [hexp2]; norm_num
  have hr2 : 3 * Real.exp (-C_2 * (2 : ℝ)) = 3 / 4 := by rw [hexp2]; norm_num
  have hq2 : 3 * Real.exp (-C_2) = 3 / 2 := by rw [hexp1]; norm_num
  have hdiv : Filter.Tendsto
      (fun t : ℕ ↦ (1 - (3 * Real.exp (-C_2)) ^ t) / (1 - 3 * Real.exp (-C_2)))
      Filter.atTop Filter.atTop := by
    have heq : (fun t : ℕ ↦ (1 - (3 * Real.exp (-C_2)) ^ t) / (1 - 3 * Real.exp (-C_2))) =
        fun t : ℕ ↦ 2 * ((3 / 2 : ℝ) ^ t - 1) := by
      ext t; rw [hq2]; ring
    rw [heq]
    have hpow : Filter.Tendsto (fun t : ℕ ↦ (3 / 2 : ℝ) ^ t) Filter.atTop Filter.atTop :=
      tendsto_pow_atTop_atTop_of_one_lt (by norm_num)
    have hsub : Filter.Tendsto (fun t : ℕ ↦ (3 / 2 : ℝ) ^ t - 1) Filter.atTop Filter.atTop :=
      Filter.Tendsto.atTop_add hpow tendsto_const_nhds
    exact Filter.Tendsto.const_mul_atTop (by norm_num) hsub
  have hconv : Filter.Tendsto
      (fun t : ℕ ↦ (1 - (3 * Real.exp (-C_2 * (2 : ℝ))) ^ t) /
        (1 - 3 * Real.exp (-C_2 * (2 : ℝ))))
      Filter.atTop (nhds (1 - 3 * Real.exp (-C_2 * (2 : ℝ)))⁻¹) := by
    rw [hr2]
    have hpow := tendsto_pow_atTop_nhds_zero_of_lt_one (by norm_num : (0 : ℝ) ≤ 3 / 4) (by norm_num)
    simpa [div_eq_mul_inv] using
      ((tendsto_const_nhds (x := (1 : ℝ))).sub hpow).div_const (1 - (3 / 4 : ℝ))
  refine ⟨⟨by norm_num, hC2_pos, by rw [hr1]; norm_num, by rw [hr1]; norm_num,
    by rw [hexp1]; norm_num⟩,
    ⟨by norm_num, by rw [hr2]; norm_num, by rw [hr2]; norm_num, by rw [hq2]; norm_num,
      by rw [hr2]; norm_num, by rw [hq2]; norm_num, by rw [hr2, hq2]; norm_num, hdiv, hconv⟩⟩

/-- **Erratum 4 (intermediate display `\eqref{firsteqn}`, `CDC2025.tex`, line 137)**:
Printing `+ \bar{H}(k)^\top \bar{i}_g^\star(k)` instead of `- \bar{H}(k)^\top \bar{i}_g^\star(k)`
in `\eqref{firsteqn}` makes the displayed upper bound strictly false: for `v_g = (1, 0)`,
`\gamma = 1`, `Q_g^{\mathrm{ref}} = 2`, `\bar{Q}_g^\star = 1`, `Q_g^\star = 2`, `\mu = 1/2`,
`i_g(k+1) = h(0, -1, v_g)`, and `C = ofoConstraintSet 1 1 1 24 10 0 v_g`, the true post-step
distance `|Q_g^\star(k+1) - \bar{Q}_g^\star| = 3/2` strictly exceeds the printed right-hand side
`1/2`. -/
theorem erratum4_firsteqn_sign_counterexample :
    let v_g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let C := ofoConstraintSet 1 1 1 24 10 0 v_g
    let i_bar := steadyStateCurrent 0 1 v_g
    let i_next := steadyStateCurrent 0 (-1) v_g
    let Q_next := Optimization.metricProj C
      (2 - (1 / 2 : ℝ) * ofoCompositeGrad 1 2 v_g i_next 2)
    (1 : ℝ) ∈ C ∧
      IsMinOn (ofoReducedObjective 1 2 0 v_g) C 1 ∧
      |Q_next - 1| = 3 / 2 ∧
      |(1 - 1 * (1 / 2 : ℝ)) * (2 - 1) -
          (1 / 2 : ℝ) *
            (⟪steadyStateSensitivity v_g, i_next⟫_ℝ +
              ⟪steadyStateSensitivity v_g, i_bar⟫_ℝ)| = 1 / 2 ∧
      |(1 - 1 * (1 / 2 : ℝ)) * (2 - 1) -
          (1 / 2 : ℝ) *
            (⟪steadyStateSensitivity v_g, i_next⟫_ℝ +
              ⟪steadyStateSensitivity v_g, i_bar⟫_ℝ)| < |Q_next - 1| := by
  dsimp only
  set C := ofoConstraintSet 1 1 1 24 10 0 unitGridVoltage
  set i_bar := steadyStateCurrent 0 1 unitGridVoltage
  set i_next := steadyStateCurrent 0 (-1) unitGridVoltage
  have hmem : ∀ Q : ℝ, -10 ≤ Q → Q ≤ 10 → Q ∈ C := fun Q hlo hhi ↦ by
    have hq2 : Q ^ 2 ≤ 100 := by nlinarith
    exact mem_ofoConstraintSet_unitGridVoltage (by nlinarith) (by nlinarith)
  have h1C : (1 : ℝ) ∈ C := hmem 1 (by norm_num) (by norm_num)
  have hmin1 : IsMinOn (ofoReducedObjective 1 2 0 unitGridVoltage) C 1 := by
    intro Q _
    change ofoReducedObjective 1 2 0 unitGridVoltage 1 ≤
      ofoReducedObjective 1 2 0 unitGridVoltage Q
    rw [ofoReducedObjective_eq 1 2 0 unitGridVoltage_ne_zero 1,
      ofoReducedObjective_eq 1 2 0 unitGridVoltage_ne_zero Q, norm_unitGridVoltage]
    nlinarith [sq_nonneg (Q - 1)]
  have hi_next : ⟪steadyStateSensitivity unitGridVoltage, i_next⟫_ℝ = -1 := by
    rw [inner_steadyStateSensitivity_steadyStateCurrent 0 (-1) unitGridVoltage_ne_zero,
      norm_unitGridVoltage]
    norm_num
  have hi_bar : ⟪steadyStateSensitivity unitGridVoltage, i_bar⟫_ℝ = 1 := by
    rw [inner_steadyStateSensitivity_steadyStateCurrent 0 1 unitGridVoltage_ne_zero,
      norm_unitGridVoltage]
    norm_num
  have hQ_next : Optimization.metricProj C
      (2 - (1 / 2 : ℝ) * ofoCompositeGrad 1 2 unitGridVoltage i_next 2) = 5 / 2 := by
    rw [ofoCompositeGrad_def, hi_next]
    have harg : (2 : ℝ) - (1 / 2 : ℝ) * (1 * (2 - 2) + -1) = 5 / 2 := by norm_num
    rw [harg]
    exact Optimization.metricProj_eq_self (hmem (5 / 2) (by norm_num) (by norm_num))
  have hlhs : |Optimization.metricProj C
      (2 - (1 / 2 : ℝ) * ofoCompositeGrad 1 2 unitGridVoltage i_next 2) - 1| = 3 / 2 := by
    rw [hQ_next]; norm_num
  have hrhs : |(1 - 1 * (1 / 2 : ℝ)) * (2 - 1) -
      (1 / 2 : ℝ) *
        (⟪steadyStateSensitivity unitGridVoltage, i_next⟫_ℝ +
          ⟪steadyStateSensitivity unitGridVoltage, i_bar⟫_ℝ)| = 1 / 2 := by
    rw [hi_next, hi_bar]; norm_num
  exact ⟨h1C, hmin1, hlhs, hrhs, lt_of_eq_of_lt hrhs (lt_of_lt_of_eq (by norm_num) hlhs.symm)⟩

/-- **Erratum 8 counterexample (`results.tex`, line 46, Fig. `OFO_Block.pdf`)**:
For a standard `d`-axis aligned grid voltage `v_g = (1, 0)` and current `i_g = (0, 1)`, the
sensitivity matrix `S = [[0, 1], [1, 0]]` gives `S v_g = (0, 1) ≠ (0, -1) = -J v_g`, so the
block-diagram update `ofoBlockStep` steps to `-1`, opposite in sign to the projected gradient
descent update `\eqref{PGD}` which steps to `+1`. -/
theorem erratum8_ofo_block_sensitivity_counterexample :
    let v_g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 0 1
    let i_g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
    let C := ofoConstraintSet 1 1 1 24 10 0 v_g
    sLin v_g ≠ -jLin v_g ∧
      ofoBlockStep 1 1 1 24 10 1 0 1 0 0 0 v_g i_g = -1 ∧
      Optimization.metricProj C (0 - 1 * ofoCompositeGrad 0 0 v_g i_g 0) = 1 ∧
      ofoBlockStep 1 1 1 24 10 1 0 1 0 0 0 v_g i_g ≠
        Optimization.metricProj C (0 - 1 * ofoCompositeGrad 0 0 v_g i_g 0) := by
  dsimp only
  set i_g : EuclideanSpace ℝ (Fin 2) := EuclideanSpace.single 1 1
  set C := ofoConstraintSet 1 1 1 24 10 0 unitGridVoltage
  have hmem : ∀ Q : ℝ, -10 ≤ Q → Q ≤ 10 → Q ∈ C := fun Q hlo hhi ↦ by
    have hq2 : Q ^ 2 ≤ 100 := by nlinarith
    exact mem_ofoConstraintSet_unitGridVoltage (by nlinarith) (by nlinarith)
  have hne : sLin unitGridVoltage ≠ -jLin unitGridVoltage := by
    intro h
    have h1 := congrArg (fun x : EuclideanSpace ℝ (Fin 2) ↦ x 1) h
    simp [unitGridVoltage, sLin_apply_one, jLin_apply_one] at h1
    norm_num at h1
  have hs_inner : ⟪sLin unitGridVoltage, i_g⟫_ℝ = 1 := by
    rw [PiLp.inner_apply, Fin.sum_univ_two]
    simp [unitGridVoltage, i_g, sLin_apply_zero, sLin_apply_one]
  have hsens_inner : ⟪steadyStateSensitivity unitGridVoltage, i_g⟫_ℝ = -1 := by
    rw [steadyStateSensitivity_def, norm_unitGridVoltage, inner_neg_left, real_inner_smul_left,
      jLin_unitGridVoltage, PiLp.inner_apply, Fin.sum_univ_two]
    simp [i_g]
  have hblock : ofoBlockStep 1 1 1 24 10 1 0 1 0 0 0 unitGridVoltage i_g = -1 := by
    rw [ofoBlockStep_def, hs_inner]
    have harg : (0 : ℝ) + 1 * (-0 * (0 - 0) - 1 * 1) = -1 := by norm_num
    rw [harg]
    exact Optimization.metricProj_eq_self (hmem (-1) (by norm_num) (by norm_num))
  have hpgd : Optimization.metricProj C
      (0 - 1 * ofoCompositeGrad 0 0 unitGridVoltage i_g 0) = 1 := by
    rw [ofoCompositeGrad_def, hsens_inner]
    have harg : (0 : ℝ) - 1 * (0 * (0 - 0) + -1) = 1 := by norm_num
    rw [harg]
    exact Optimization.metricProj_eq_self (hmem 1 (by norm_num) (by norm_num))
  exact ⟨hne, hblock, hpgd, ne_of_eq_of_ne hblock (ne_of_ne_of_eq (by norm_num) hpgd.symm)⟩

end Papers.arxiv_2504_10360
