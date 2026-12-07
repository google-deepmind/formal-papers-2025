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

public import Mathlib.Analysis.Convex.Strong
public import Papers.arxiv_2504_10360.InnerLoopAndModulation

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Pow
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.InnerProductSpace.Calculus

/-!
# Online Feedback Optimization (OFO) Problem Formulation and Discrete Controllers

This module formalizes Sections III.B–C (`\label{optimizationproblem}`,
`\eqref{PGD}`) and Section V of Chandrasekaran et al., *Reactive power flow
optimization in AC drive systems* (`arXiv:2504.10360v2`).

## Main declarations

* `ofoObjective`, `ofoReducedObjective`, `ofoReducedObjective_eq`,
  `hasDerivAt_ofoObjective_Q`, `hasFDerivAt_ofoObjective_i`: composite quadratic cost
  `\varphi(Q_g^\star, i_g)` (`\eqref{opt_cost}`), its partial derivatives, and its reduced form
  along the steady-state map `h(Q_g^\star, d)`.
* `ofoConstraintSet`, `mem_ofoConstraintSet_iff`, `isClosed_ofoConstraintSet`,
  `convex_ofoConstraintSet`, `isCompact_ofoConstraintSet`,
  `norm_steadyStateCurrent_le_of_mem_ofoConstraintSet`: feasible reactive-power set
  `\mathcal{C}(k)` (`\eqref{Qconstraints}`) encoding current and modulation magnitude limits,
  together with closedness, convexity, compactness, and steady-state current bound.
* `strongConvexOn_ofoReducedObjective`: strong convexity of the reduced objective with modulus
  `‖v_g‖^{-2} + \gamma`.
* `ofoCompositeGrad`, `hasDerivAt_ofoReducedObjective`, `ofoCompositeGrad_sub_steadyState`:
  OFO composite gradient `\Phi(Q_g^\star, i_g)`, exact derivative identity, and linear increment
  along steady-state currents.
* `existsUnique_ofoMinimizer`, `existsUnique_ofoOptimalTrajectory`, `ofoMinimizer_variational_ineq`,
  `ofoMinimizer_eq_metricProj_sub_smul_compositeGrad`: existence, uniqueness (pointwise and
  over disturbance sequences `{d(k)}_{k=0}^N`), variational inequality, and projected-gradient
  fixed-point stationarity of `\bar{Q}_g^\star`.
* `ofoTrigger`, `IsOfoTrajectory`, `afDiscreteStep`, `sMatrix`, `sLin`, `ofoBlockStep`: periodic
  trigger `\zeta(k)`, projected gradient descent trajectory (`\eqref{PGD}`), Forward Euler
  activation-function step (`AF_Block.pdf`), and OFO block-diagram step (`OFO_Block.pdf`).

## Source correspondence

* `control.tex` (lines 244–302),
  `CDC2025.tex` (line 132), and
  `results.tex` (lines 31–48, Figs. `AF_Block.pdf`, `OFO_Block.pdf`).

## Formalization Notes

* In `results.tex` (line 46, Fig. `OFO_Block.pdf`), the sensitivity block uses
  `S = [[0, 1], [1, 0]]` (`sMatrix`) rather than `-J = [[0, 1], [-1, 0]]`, and line 33 writes
  `\gamma = k_\gamma T_s / ‖v_g‖^2` where `\mu \gamma = k_\gamma T_s` matches the diagram gain.
  `ofoBlockStep` formalizes the block diagram verbatim, and `ofoBlockStep_eq_pgd_of_neg_jLin`
  characterizes exact agreement with `\eqref{PGD}` under `-jLin`.

All proofs use only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

namespace Papers.arxiv_2504_10360

open scoped InnerProductSpace RealInnerProductSpace

/-! ### OFO composite objective and reduced objective (`\eqref{opt_cost}`) -/

/-- Composite OFO cost function
`\varphi(Q_g^\star, i_g) = (1/2) (‖i_g‖^2 + \gamma (Q_g^\star - Q_g^{\mathrm{ref}})^2)`
(`\eqref{opt_cost}`, `control.tex`, line 259). -/
noncomputable def ofoObjective (γ Q_g_ref Q_g_star : ℝ)
    (i_g : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (1 / 2 : ℝ) * (‖i_g‖ ^ 2 + γ * (Q_g_star - Q_g_ref) ^ 2)

/-- Definitional unfolding of `ofoObjective`. -/
theorem ofoObjective_def (γ Q_g_ref Q_g_star : ℝ) (i_g : EuclideanSpace ℝ (Fin 2)) :
    ofoObjective γ Q_g_ref Q_g_star i_g =
      (1 / 2 : ℝ) * (‖i_g‖ ^ 2 + γ * (Q_g_star - Q_g_ref) ^ 2) := by
  rw [ofoObjective]

/-- Partial derivative
`\nabla_{Q_g^\star} \varphi(Q_g^\star, i_g) = \gamma (Q_g^\star - Q_g^{\mathrm{ref}})`
(`control.tex`, line 290). -/
theorem hasDerivAt_ofoObjective_Q (γ Q_g_ref Q_g_star : ℝ)
    (i_g : EuclideanSpace ℝ (Fin 2)) :
    HasDerivAt (fun Q ↦ ofoObjective γ Q_g_ref Q i_g)
      (γ * (Q_g_star - Q_g_ref)) Q_g_star := by
  have heq : (fun Q : ℝ ↦ ofoObjective γ Q_g_ref Q i_g) =
      fun Q ↦ (1 / 2 : ℝ) * (‖i_g‖ ^ 2 + γ * (Q - Q_g_ref) ^ 2) :=
    funext fun Q ↦ ofoObjective_def γ Q_g_ref Q i_g
  rw [heq]
  have hd : HasDerivAt (fun Q : ℝ ↦ ‖i_g‖ ^ 2 + γ * (Q - Q_g_ref) ^ 2)
      (γ * (2 * (Q_g_star - Q_g_ref) ^ (2 - 1) * 1)) Q_g_star :=
    ((((hasDerivAt_id Q_g_star).sub_const Q_g_ref).pow 2).const_mul γ).const_add (‖i_g‖ ^ 2)
  have htot := hd.const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) * (γ * (2 * (Q_g_star - Q_g_ref) ^ (2 - 1) * 1)) =
      γ * (Q_g_star - Q_g_ref) := by
    simp only [Nat.add_one_sub_one, pow_one, mul_one]
    ring
  rwa [hval] at htot

/-- Fréchet derivative `\nabla_{i_g} \varphi(Q_g^\star, i_g) = \langle i_g, \cdot \rangle`
(`control.tex`, line 290). -/
theorem hasFDerivAt_ofoObjective_i (γ Q_g_ref Q_g_star : ℝ)
    (i_g : EuclideanSpace ℝ (Fin 2)) :
    HasFDerivAt (fun i ↦ ofoObjective γ Q_g_ref Q_g_star i)
      (innerSL ℝ i_g) i_g := by
  have heq : (fun i : EuclideanSpace ℝ (Fin 2) ↦ ofoObjective γ Q_g_ref Q_g_star i) =
      fun i ↦ (1 / 2 : ℝ) * (‖i‖ ^ 2 + γ * (Q_g_star - Q_g_ref) ^ 2) :=
    funext fun i ↦ ofoObjective_def γ Q_g_ref Q_g_star i
  rw [heq]
  have hid : HasFDerivAt (id : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2))
      (ContinuousLinearMap.id ℝ (EuclideanSpace ℝ (Fin 2))) i_g :=
    hasFDerivAt_id i_g
  have hnorm : HasFDerivAt (fun i : EuclideanSpace ℝ (Fin 2) ↦ ‖i‖ ^ 2)
      ((2 : ℕ) • innerSL ℝ i_g) i_g := by
    simpa only [id_eq, ContinuousLinearMap.comp_id] using hid.norm_sq
  have hd : HasFDerivAt (fun i : EuclideanSpace ℝ (Fin 2) ↦ ‖i‖ ^ 2 + γ * (Q_g_star - Q_g_ref) ^ 2)
      ((2 : ℕ) • innerSL ℝ i_g) i_g :=
    hnorm.add_const (γ * (Q_g_star - Q_g_ref) ^ 2)
  have htot := hd.const_mul (1 / 2 : ℝ)
  have hval : (1 / 2 : ℝ) • ((2 : ℕ) • innerSL ℝ i_g) = innerSL ℝ i_g := by
    rw [two_smul, smul_add, ← add_smul]
    norm_num
  rwa [hval] at htot

/-- Reduced OFO cost `\varphi(Q_g^\star, h(Q_g^\star, d))` evaluated along the unsaturated
steady-state current map `h(Q_g^\star, d)`. -/
noncomputable def ofoReducedObjective (γ Q_g_ref P_g_star : ℝ)
    (v_g : EuclideanSpace ℝ (Fin 2)) (Q_g_star : ℝ) : ℝ :=
  ofoObjective γ Q_g_ref Q_g_star (steadyStateCurrent P_g_star Q_g_star v_g)

/-- Definitional unfolding of `ofoReducedObjective`. -/
theorem ofoReducedObjective_def (γ Q_g_ref P_g_star : ℝ)
    (v_g : EuclideanSpace ℝ (Fin 2)) (Q_g_star : ℝ) :
    ofoReducedObjective γ Q_g_ref P_g_star v_g Q_g_star =
      ofoObjective γ Q_g_ref Q_g_star (steadyStateCurrent P_g_star Q_g_star v_g) := by
  rw [ofoReducedObjective]

/-- Explicit quadratic formula for `ofoReducedObjective` when `v_g ≠ 0`:
`\varphi(Q, h(Q, d)) = (1/2) ((P_g^{\star 2} + Q^2) / ‖v_g‖^2 + \gamma (Q - Q_g^{\mathrm{ref}})^2)`.
-/
theorem ofoReducedObjective_eq (γ Q_g_ref P_g_star : ℝ)
    {v_g : EuclideanSpace ℝ (Fin 2)} (hv : v_g ≠ 0) (Q : ℝ) :
    ofoReducedObjective γ Q_g_ref P_g_star v_g Q =
      (1 / 2 : ℝ) * ((P_g_star ^ 2 + Q ^ 2) / ‖v_g‖ ^ 2 + γ * (Q - Q_g_ref) ^ 2) := by
  rw [ofoReducedObjective_def, ofoObjective_def, norm_sq_steadyStateCurrent P_g_star Q hv]

/-- Continuity of `ofoReducedObjective` for `v_g ≠ 0`. -/
theorem continuous_ofoReducedObjective (γ Q_g_ref P_g_star : ℝ)
    {v_g : EuclideanSpace ℝ (Fin 2)} (hv : v_g ≠ 0) :
    Continuous (ofoReducedObjective γ Q_g_ref P_g_star v_g) := by
  have heq : ofoReducedObjective γ Q_g_ref P_g_star v_g =
      fun Q ↦ (1 / 2 : ℝ) * ((P_g_star ^ 2 + Q ^ 2) / ‖v_g‖ ^ 2 + γ * (Q - Q_g_ref) ^ 2) :=
    funext (ofoReducedObjective_eq γ Q_g_ref P_g_star hv)
  rw [heq]
  fun_prop

/-! ### Feasible reactive-power constraint set `\mathcal{C}` (`\eqref{Qconstraints}`) -/

/-- Admissible reactive-power constraint set `\mathcal{C}` (`\eqref{Qconstraints}`, `control.tex`,
lines 267–268), enforcing both current magnitude and modulation magnitude bounds. -/
noncomputable def ofoConstraintSet (R_g L_g ω₀ v_dc_ref i_g_max P_g_star : ℝ)
    (v_g : EuclideanSpace ℝ (Fin 2)) : Set ℝ :=
  {Q : ℝ | P_g_star ^ 2 + Q ^ 2 ≤ ‖v_g‖ ^ 2 * i_g_max ^ 2 ∧
    ‖v_g - impedanceLin R_g L_g ω₀ (steadyStateCurrent P_g_star Q v_g)‖ ^ 2 ≤
      (1 / 2 : ℝ) * v_dc_ref ^ 2}

/-- Membership characterization for `ofoConstraintSet`. -/
@[simp]
theorem mem_ofoConstraintSet_iff (R_g L_g ω₀ v_dc_ref i_g_max P_g_star : ℝ)
    (v_g : EuclideanSpace ℝ (Fin 2)) (Q : ℝ) :
    Q ∈ ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g ↔
      P_g_star ^ 2 + Q ^ 2 ≤ ‖v_g‖ ^ 2 * i_g_max ^ 2 ∧
      ‖v_g - impedanceLin R_g L_g ω₀ (steadyStateCurrent P_g_star Q v_g)‖ ^ 2 ≤
        (1 / 2 : ℝ) * v_dc_ref ^ 2 :=
  Iff.rfl

/-- `ofoConstraintSet` is closed in `ℝ`. -/
theorem isClosed_ofoConstraintSet (R_g L_g ω₀ v_dc_ref i_g_max P_g_star : ℝ)
    (v_g : EuclideanSpace ℝ (Fin 2)) :
    IsClosed (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g) := by
  have hset : ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g =
      {Q : ℝ | P_g_star ^ 2 + Q ^ 2 ≤ ‖v_g‖ ^ 2 * i_g_max ^ 2} ∩
        {Q : ℝ |
          ‖v_g - impedanceLin R_g L_g ω₀ (steadyStateCurrent P_g_star Q v_g)‖ ^ 2 ≤
            (1 / 2 : ℝ) * v_dc_ref ^ 2} := rfl
  rw [hset]
  have hc1 : Continuous (fun Q : ℝ ↦ P_g_star ^ 2 + Q ^ 2) := by fun_prop
  have hss : Continuous (fun Q : ℝ ↦ steadyStateCurrent P_g_star Q v_g) :=
    (lipschitzWith_steadyStateCurrent P_g_star v_g).continuous
  have hc2 : Continuous
      (fun Q : ℝ ↦
        ‖v_g - impedanceLin R_g L_g ω₀ (steadyStateCurrent P_g_star Q v_g)‖ ^ 2) := by
    have hclm : Continuous (fun Q : ℝ ↦
        ‖v_g - impedanceCLM R_g L_g ω₀ (steadyStateCurrent P_g_star Q v_g)‖ ^ 2) := by
      fun_prop
    simpa only [impedanceCLM_apply] using hclm
  exact (isClosed_le hc1 continuous_const).inter (isClosed_le hc2 continuous_const)

/-- `ofoConstraintSet` is convex (`\label{convexityremark}`, `control.tex`, line 273). -/
theorem convex_ofoConstraintSet (R_g L_g ω₀ v_dc_ref i_g_max P_g_star : ℝ)
    (v_g : EuclideanSpace ℝ (Fin 2)) :
    Convex ℝ (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g) := by
  intro Q₁ hQ₁ Q₂ hQ₂ a b ha hb hab
  rw [mem_ofoConstraintSet_iff] at hQ₁ hQ₂ ⊢
  rw [smul_eq_mul, smul_eq_mul]
  have hquad : (a * Q₁ + b * Q₂) ^ 2 ≤ a * Q₁ ^ 2 + b * Q₂ ^ 2 := by
    have hsq : 0 ≤ a * b * (Q₁ - Q₂) ^ 2 := by positivity
    have hb_eq : b = 1 - a := by linarith
    subst hb_eq
    nlinarith
  refine ⟨?_, ?_⟩
  · nlinarith [hQ₁.1, hQ₂.1]
  · by_cases hv : v_g = 0
    · subst hv
      have h0 : ∀ Q : ℝ,
          ‖(0 : EuclideanSpace ℝ (Fin 2)) -
            impedanceLin R_g L_g ω₀ (steadyStateCurrent P_g_star Q 0)‖ ^ 2 = 0 := by
        intro Q
        simp [steadyStateCurrent_def]
      rw [h0] at hQ₁ ⊢
      exact hQ₁.2
    · have h1 := norm_sq_v_sub_impedanceLin_steadyStateCurrent R_g L_g ω₀ P_g_star Q₁ hv
      have h2 := norm_sq_v_sub_impedanceLin_steadyStateCurrent R_g L_g ω₀ P_g_star Q₂ hv
      have h12 := norm_sq_v_sub_impedanceLin_steadyStateCurrent
        R_g L_g ω₀ P_g_star (a * Q₁ + b * Q₂) hv
      have hc : 0 ≤ ‖impedanceCLM R_g L_g ω₀‖ ^ 2 / ‖v_g‖ ^ 2 := by positivity
      rw [h1] at hQ₁
      rw [h2] at hQ₂
      rw [h12]
      have hmul : (‖impedanceCLM R_g L_g ω₀‖ ^ 2 / ‖v_g‖ ^ 2) * (a * Q₁ + b * Q₂) ^ 2 ≤
          (‖impedanceCLM R_g L_g ω₀‖ ^ 2 / ‖v_g‖ ^ 2) * (a * Q₁ ^ 2 + b * Q₂ ^ 2) :=
        mul_le_mul_of_nonneg_left hquad hc
      have hid : a * (‖v_g‖ ^ 2 - 2 * R_g * P_g_star - 2 * ω₀ * L_g * Q₁ +
          (‖impedanceCLM R_g L_g ω₀‖ ^ 2 / ‖v_g‖ ^ 2) * (P_g_star ^ 2 + Q₁ ^ 2)) +
          b * (‖v_g‖ ^ 2 - 2 * R_g * P_g_star - 2 * ω₀ * L_g * Q₂ +
          (‖impedanceCLM R_g L_g ω₀‖ ^ 2 / ‖v_g‖ ^ 2) * (P_g_star ^ 2 + Q₂ ^ 2)) =
          ‖v_g‖ ^ 2 - 2 * R_g * P_g_star - 2 * ω₀ * L_g * (a * Q₁ + b * Q₂) +
          (‖impedanceCLM R_g L_g ω₀‖ ^ 2 / ‖v_g‖ ^ 2) *
            (P_g_star ^ 2 + a * Q₁ ^ 2 + b * Q₂ ^ 2) := by
        linear_combination
          (‖v_g‖ ^ 2 - 2 * R_g * P_g_star +
            (‖impedanceCLM R_g L_g ω₀‖ ^ 2 / ‖v_g‖ ^ 2) * P_g_star ^ 2) * hab
      have ha_mul : a * (‖v_g‖ ^ 2 - 2 * R_g * P_g_star - 2 * ω₀ * L_g * Q₁ +
          (‖impedanceCLM R_g L_g ω₀‖ ^ 2 / ‖v_g‖ ^ 2) * (P_g_star ^ 2 + Q₁ ^ 2)) ≤
          a * ((1 / 2 : ℝ) * v_dc_ref ^ 2) :=
        mul_le_mul_of_nonneg_left hQ₁.2 ha
      have hb_mul : b * (‖v_g‖ ^ 2 - 2 * R_g * P_g_star - 2 * ω₀ * L_g * Q₂ +
          (‖impedanceCLM R_g L_g ω₀‖ ^ 2 / ‖v_g‖ ^ 2) * (P_g_star ^ 2 + Q₂ ^ 2)) ≤
          b * ((1 / 2 : ℝ) * v_dc_ref ^ 2) :=
        mul_le_mul_of_nonneg_left hQ₂.2 hb
      have hrhs : a * ((1 / 2 : ℝ) * v_dc_ref ^ 2) + b * ((1 / 2 : ℝ) * v_dc_ref ^ 2) =
          (1 / 2 : ℝ) * v_dc_ref ^ 2 := by
        linear_combination ((1 / 2 : ℝ) * v_dc_ref ^ 2) * hab
      linarith

/-- `ofoConstraintSet` is bounded in `ℝ`, since `|Q| ≤ ‖v_g‖ |i_{g,max}|` for every `Q ∈ C`. -/
theorem isBounded_ofoConstraintSet (R_g L_g ω₀ v_dc_ref i_g_max P_g_star : ℝ)
    (v_g : EuclideanSpace ℝ (Fin 2)) :
    Bornology.IsBounded (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g) := by
  refine (Metric.isBounded_closedBall (x := (0 : ℝ)) (r := ‖v_g‖ * |i_g_max|)).subset
    (fun Q hQ ↦ ?_)
  rw [mem_ofoConstraintSet_iff] at hQ
  rw [Metric.mem_closedBall, Real.dist_eq, sub_zero]
  have hsq : |Q| ^ 2 ≤ (‖v_g‖ * |i_g_max|) ^ 2 := by
    rw [sq_abs, mul_pow, sq_abs]
    nlinarith [sq_nonneg P_g_star, hQ.1]
  exact nonneg_le_nonneg_of_sq_le_sq (by positivity) (by simpa only [sq] using hsq)

/-- `ofoConstraintSet` is compact in `ℝ`. -/
theorem isCompact_ofoConstraintSet (R_g L_g ω₀ v_dc_ref i_g_max P_g_star : ℝ)
    (v_g : EuclideanSpace ℝ (Fin 2)) :
    IsCompact (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g) :=
  Metric.isCompact_of_isClosed_isBounded
    (isClosed_ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g)
    (isBounded_ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g)

/-- Every `Q \in \mathcal{C}` satisfies the steady-state current magnitude limit
`‖h(Q, (P_g^\star, v_g))‖ ≤ i_{g,\max}` (`CDC2025.tex`, line 189). -/
theorem norm_steadyStateCurrent_le_of_mem_ofoConstraintSet
    {R_g L_g ω₀ v_dc_ref i_g_max P_g_star Q : ℝ} {v_g : EuclideanSpace ℝ (Fin 2)}
    (hv : v_g ≠ 0) (hi : 0 ≤ i_g_max)
    (hQ : Q ∈ ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g) :
    ‖steadyStateCurrent P_g_star Q v_g‖ ≤ i_g_max := by
  have h1 := ((mem_ofoConstraintSet_iff ..).mp hQ).1
  rwa [← currentRefSat_eq_steadyStateCurrent_iff hi P_g_star Q hv,
    currentRefSat_def, circSat_eq_self_iff hi] at h1

/-! ### Strong convexity of the reduced objective -/

/-- Strong convexity of the reduced OFO objective with modulus `‖v_g‖^{-2} + \gamma`
(`\label{convexityremark}`, `control.tex`, lines 272–274). -/
theorem strongConvexOn_ofoReducedObjective (γ Q_g_ref P_g_star : ℝ)
    {v_g : EuclideanSpace ℝ (Fin 2)} (hv : v_g ≠ 0) :
    StrongConvexOn Set.univ ((‖v_g‖ ^ 2)⁻¹ + γ)
      (ofoReducedObjective γ Q_g_ref P_g_star v_g) := by
  rw [strongConvexOn_iff_convex]
  have hdiff : (fun Q : ℝ ↦
      ofoReducedObjective γ Q_g_ref P_g_star v_g Q - (((‖v_g‖ ^ 2)⁻¹ + γ) / 2) * ‖Q‖ ^ 2) =
      fun Q ↦ (1 / 2 : ℝ) * (P_g_star ^ 2 / ‖v_g‖ ^ 2 + γ * Q_g_ref ^ 2) - γ * Q_g_ref * Q := by
    ext Q
    rw [ofoReducedObjective_eq γ Q_g_ref P_g_star hv Q, Real.norm_eq_abs, sq_abs, div_eq_mul_inv]
    ring
  rw [hdiff]
  refine ⟨convex_univ, fun Q₁ _ Q₂ _ a b _ _ hab ↦ ?_⟩
  dsimp only
  rw [smul_eq_mul, smul_eq_mul]
  have hid : (1 / 2 : ℝ) * (P_g_star ^ 2 / ‖v_g‖ ^ 2 + γ * Q_g_ref ^ 2) -
      γ * Q_g_ref * (a * Q₁ + b * Q₂) =
      a * ((1 / 2 : ℝ) * (P_g_star ^ 2 / ‖v_g‖ ^ 2 + γ * Q_g_ref ^ 2) - γ * Q_g_ref * Q₁) +
      b * ((1 / 2 : ℝ) * (P_g_star ^ 2 / ‖v_g‖ ^ 2 + γ * Q_g_ref ^ 2) - γ * Q_g_ref * Q₂) := by
    linear_combination -((1 / 2 : ℝ) * (P_g_star ^ 2 / ‖v_g‖ ^ 2 + γ * Q_g_ref ^ 2)) * hab
  exact hid.le

/-! ### Composite gradient `\Phi` and exact derivative (`control.tex`, line 290) -/

/-- OFO composite gradient
`\Phi(Q_g^\star, i_g) = \gamma (Q_g^\star - Q_g^{\mathrm{ref}}) + \langle H(v_g), i_g \rangle`
(`control.tex`, line 290). -/
noncomputable def ofoCompositeGrad (γ Q_g_ref : ℝ)
    (v_g i_g : EuclideanSpace ℝ (Fin 2)) (Q_g_star : ℝ) : ℝ :=
  γ * (Q_g_star - Q_g_ref) + ⟪steadyStateSensitivity v_g, i_g⟫_ℝ

/-- Definitional unfolding of `ofoCompositeGrad`. -/
theorem ofoCompositeGrad_def (γ Q_g_ref : ℝ)
    (v_g i_g : EuclideanSpace ℝ (Fin 2)) (Q_g_star : ℝ) :
    ofoCompositeGrad γ Q_g_ref v_g i_g Q_g_star =
      γ * (Q_g_star - Q_g_ref) + ⟪steadyStateSensitivity v_g, i_g⟫_ℝ := by
  rw [ofoCompositeGrad]

/-- Inner product of sensitivity `H(v_g)` with the steady-state current `h(Q_g^\star, d)`
equals `‖v_g‖^{-2} Q_g^\star`. -/
theorem inner_steadyStateSensitivity_steadyStateCurrent (P_g_star Q_g_star : ℝ)
    {v_g : EuclideanSpace ℝ (Fin 2)} (hv : v_g ≠ 0) :
    ⟪steadyStateSensitivity v_g, steadyStateCurrent P_g_star Q_g_star v_g⟫_ℝ =
      (‖v_g‖ ^ 2)⁻¹ * Q_g_star := by
  rw [steadyStateSensitivity_def, inner_neg_left, real_inner_smul_left, inner_jLin_left,
    ← reactivePower_def, reactivePower_steadyStateCurrent P_g_star Q_g_star hv]
  ring

/-- Closed-form evaluation of `ofoCompositeGrad` at the steady-state current `h(Q_g^\star, d)`. -/
theorem ofoCompositeGrad_steadyState (γ Q_g_ref P_g_star Q_g_star : ℝ)
    {v_g : EuclideanSpace ℝ (Fin 2)} (hv : v_g ≠ 0) :
    ofoCompositeGrad γ Q_g_ref v_g (steadyStateCurrent P_g_star Q_g_star v_g) Q_g_star =
      γ * (Q_g_star - Q_g_ref) + (‖v_g‖ ^ 2)⁻¹ * Q_g_star := by
  rw [ofoCompositeGrad_def, inner_steadyStateSensitivity_steadyStateCurrent P_g_star Q_g_star hv]

/-- Exact linear increment of `ofoCompositeGrad` along steady-state currents:
`\Phi(Q_1, h(Q_1, d)) - \Phi(Q_2, h(Q_2, d)) = (\gamma + ‖v_g‖^{-2})(Q_1 - Q_2)`. -/
theorem ofoCompositeGrad_sub_steadyState (γ Q_g_ref P_g_star Q₁ Q₂ : ℝ)
    {v_g : EuclideanSpace ℝ (Fin 2)} (hv : v_g ≠ 0) :
    ofoCompositeGrad γ Q_g_ref v_g (steadyStateCurrent P_g_star Q₁ v_g) Q₁ -
      ofoCompositeGrad γ Q_g_ref v_g (steadyStateCurrent P_g_star Q₂ v_g) Q₂ =
      (γ + (‖v_g‖ ^ 2)⁻¹) * (Q₁ - Q₂) := by
  rw [ofoCompositeGrad_steadyState γ Q_g_ref P_g_star Q₁ hv,
    ofoCompositeGrad_steadyState γ Q_g_ref P_g_star Q₂ hv]
  ring

/-- Chain-rule derivative of the reduced objective `Q_g^\star \mapsto \varphi(Q_g^\star,
h(Q_g^\star, d))` equals `\Phi(Q_g^\star, h(Q_g^\star, d))` (`control.tex`, lines 290–292). -/
theorem hasDerivAt_ofoReducedObjective (γ Q_g_ref P_g_star Q_g_star : ℝ)
    {v_g : EuclideanSpace ℝ (Fin 2)} (hv : v_g ≠ 0) :
    HasDerivAt (ofoReducedObjective γ Q_g_ref P_g_star v_g)
      (ofoCompositeGrad γ Q_g_ref v_g (steadyStateCurrent P_g_star Q_g_star v_g) Q_g_star)
      Q_g_star := by
  have heq : ofoReducedObjective γ Q_g_ref P_g_star v_g =
      fun Q ↦ (1 / 2 : ℝ) * ((P_g_star ^ 2 + Q ^ 2) / ‖v_g‖ ^ 2 + γ * (Q - Q_g_ref) ^ 2) :=
    funext (ofoReducedObjective_eq γ Q_g_ref P_g_star hv)
  rw [heq, ofoCompositeGrad_steadyState γ Q_g_ref P_g_star Q_g_star hv]
  have h1 : HasDerivAt (fun Q : ℝ ↦ (P_g_star ^ 2 + Q ^ 2) / ‖v_g‖ ^ 2)
      ((2 * Q_g_star ^ (2 - 1) * 1) / ‖v_g‖ ^ 2) Q_g_star :=
    (((hasDerivAt_id Q_g_star).pow 2).const_add (P_g_star ^ 2)).div_const _
  have h2 : HasDerivAt (fun Q : ℝ ↦ γ * (Q - Q_g_ref) ^ 2)
      (γ * (2 * (Q_g_star - Q_g_ref) ^ (2 - 1) * 1)) Q_g_star :=
    (((hasDerivAt_id Q_g_star).sub_const Q_g_ref).pow 2).const_mul γ
  have htot := (h1.add h2).const_mul (1 / 2 : ℝ)
  have hderiv : (1 / 2 : ℝ) * ((2 * Q_g_star ^ (2 - 1) * 1) / ‖v_g‖ ^ 2 +
      γ * (2 * (Q_g_star - Q_g_ref) ^ (2 - 1) * 1)) =
      γ * (Q_g_star - Q_g_ref) + (‖v_g‖ ^ 2)⁻¹ * Q_g_star := by
    simp only [Nat.add_one_sub_one, pow_one, mul_one, div_eq_mul_inv]
    ring
  rwa [hderiv] at htot

/-! ### Constrained minimizer existence, uniqueness, and stationarity -/

/-- Existence and uniqueness of the constrained OFO minimizer `\bar{Q}_g^\star \in \mathcal{C}`
(`\label{convexityremark}`, `control.tex`, lines 272–274). -/
theorem existsUnique_ofoMinimizer {R_g L_g ω₀ v_dc_ref i_g_max γ : ℝ} (hγ : 0 ≤ γ)
    (Q_g_ref P_g_star : ℝ) {v_g : EuclideanSpace ℝ (Fin 2)} (hv : v_g ≠ 0)
    (hne : (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g).Nonempty) :
    ∃! Q_bar,
      Q_bar ∈ ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g ∧
      IsMinOn (ofoReducedObjective γ Q_g_ref P_g_star v_g)
        (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g) Q_bar := by
  set C := ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g
  set f := ofoReducedObjective γ Q_g_ref P_g_star v_g
  obtain ⟨Q_bar, hmem, hmin⟩ :=
    (isCompact_ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g).exists_isMinOn
      hne (continuous_ofoReducedObjective γ Q_g_ref P_g_star hv).continuousOn
  refine ⟨Q_bar, ⟨hmem, hmin⟩, fun Q ⟨hQ_mem, hQ_min⟩ ↦ ?_⟩
  have hsc := strongConvexOn_ofoReducedObjective γ Q_g_ref P_g_star hv
  have hconv := convex_ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g
  set mid : ℝ := (1 / 2 : ℝ) * Q + (1 / 2 : ℝ) * Q_bar
  have hmid_mem : mid ∈ C := by
    have : (1 / 2 : ℝ) • Q + (1 / 2 : ℝ) • Q_bar ∈ C :=
      hconv hQ_mem hmem (by norm_num) (by norm_num) (by norm_num)
    simpa only [mid, smul_eq_mul] using this
  have hsc_mid := hsc.2 (Set.mem_univ Q) (Set.mem_univ Q_bar)
    (show (0 : ℝ) ≤ 1 / 2 by norm_num) (show (0 : ℝ) ≤ 1 / 2 by norm_num) (by norm_num)
  simp only [smul_eq_mul] at hsc_mid
  have hle1 : f Q ≤ f mid := hQ_min hmid_mem
  have hle2 : f Q_bar ≤ f mid := hmin hmid_mem
  have hmpos : 0 < ((‖v_g‖ ^ 2)⁻¹ + γ) / 2 * (1 / 2) * (1 / 2) := by
    have hvpos : 0 < ‖v_g‖ ^ 2 := sq_pos_of_pos (norm_pos_iff.mpr hv)
    positivity
  have hnorm0 : ‖Q - Q_bar‖ ^ 2 ≤ 0 := by
    nlinarith [sq_nonneg ‖Q - Q_bar‖]
  have hnorm_eq : ‖Q - Q_bar‖ = 0 :=
    le_antisymm (nonneg_le_nonneg_of_sq_le_sq le_rfl (by simpa only [sq, mul_zero] using hnorm0))
      (norm_nonneg _)
  exact sub_eq_zero.mp (norm_eq_zero.mp hnorm_eq)

/-- Unique finite-horizon optimal trajectory `{i_g^\star(k), \bar{Q}_g^\star(k)}_{k=0}^N`
for any disturbance sequence `{d(k)}_{k=0}^N` with nonempty feasible sets `\mathcal{C}(k)`
(`\label{convexityremark}`, `control.tex`, lines 272–274). -/
theorem existsUnique_ofoOptimalTrajectory {R_g L_g ω₀ v_dc_ref i_g_max γ : ℝ} (hγ : 0 ≤ γ)
    (N : ℕ) (Q_g_ref P_g_star : Fin (N + 1) → ℝ)
    (v_g : Fin (N + 1) → EuclideanSpace ℝ (Fin 2))
    (hv : ∀ k, v_g k ≠ 0)
    (hne : ∀ k, (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k)).Nonempty) :
    ∃! (traj : Fin (N + 1) → EuclideanSpace ℝ (Fin 2) × ℝ),
      ∀ k : Fin (N + 1),
        (traj k).2 ∈ ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k) ∧
        IsMinOn (ofoReducedObjective γ (Q_g_ref k) (P_g_star k) (v_g k))
          (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k)) (traj k).2 ∧
        (traj k).1 = steadyStateCurrent (P_g_star k) (traj k).2 (v_g k) := by
  have huniq : ∀ k : Fin (N + 1),
      ∃! Q_bar, Q_bar ∈ ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k) ∧
        IsMinOn (ofoReducedObjective γ (Q_g_ref k) (P_g_star k) (v_g k))
          (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k)) Q_bar :=
    fun k ↦ existsUnique_ofoMinimizer hγ (Q_g_ref k) (P_g_star k) (hv k) (hne k)
  choose Q_bar hQ_prop hQ_uniq using huniq
  refine ⟨fun k ↦ (steadyStateCurrent (P_g_star k) (Q_bar k) (v_g k), Q_bar k),
    fun k ↦ ⟨(hQ_prop k).1, (hQ_prop k).2, rfl⟩, fun traj htraj ↦ ?_⟩
  funext k
  have hQ_eq : (traj k).2 = Q_bar k := hQ_uniq k (traj k).2 ⟨(htraj k).1, (htraj k).2.1⟩
  exact Prod.ext (by rw [(htraj k).2.2, hQ_eq]) hQ_eq

/-- First-order variational inequality at a constrained minimizer
`\bar{Q}_g^\star \in \mathcal{C}`:
`0 ≤ \Phi(\bar{Q}_g^\star, h(\bar{Q}_g^\star, d)) (Q - \bar{Q}_g^\star)`
for all `Q \in \mathcal{C}`. -/
theorem ofoMinimizer_variational_ineq {R_g L_g ω₀ v_dc_ref i_g_max : ℝ}
    (γ Q_g_ref P_g_star Q_bar : ℝ) {v_g : EuclideanSpace ℝ (Fin 2)} (hv : v_g ≠ 0)
    (hQ_bar : Q_bar ∈ ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g)
    (hmin : IsMinOn (ofoReducedObjective γ Q_g_ref P_g_star v_g)
      (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g) Q_bar) :
    ∀ Q ∈ ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g,
      0 ≤ ofoCompositeGrad γ Q_g_ref v_g
        (steadyStateCurrent P_g_star Q_bar v_g) Q_bar * (Q - Q_bar) := by
  intro Q hQ
  set C := ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g
  set f := ofoReducedObjective γ Q_g_ref P_g_star v_g
  set g := ofoCompositeGrad γ Q_g_ref v_g (steadyStateCurrent P_g_star Q_bar v_g) Q_bar
  have hconv := convex_ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g
  have hf' : HasDerivAt f g Q_bar := hasDerivAt_ofoReducedObjective γ Q_g_ref P_g_star Q_bar hv
  let path : ℝ → ℝ := fun t ↦ Q_bar + t * (Q - Q_bar)
  have hpath0 : path 0 = Q_bar := by simp [path]
  have hpath_deriv : HasDerivAt path (Q - Q_bar) 0 := by
    simpa [path] using ((hasDerivAt_id (0 : ℝ)).mul_const (Q - Q_bar)).const_add Q_bar
  have hcomp : HasDerivAt (fun t ↦ f (path t)) (g * (Q - Q_bar)) 0 :=
    (hpath0 ▸ hf').comp (0 : ℝ) hpath_deriv
  have htend := hcomp.tendsto_slope_zero_right
  simp only [zero_add, hpath0, smul_eq_mul, inv_mul_eq_div] at htend
  refine ge_of_tendsto htend (Filter.Eventually.mono (Ioo_mem_nhdsGT zero_lt_one) fun t ht ↦ ?_)
  have hpath_mem : path t ∈ C := by
    rw [show path t = (1 - t) • Q_bar + t • Q by simp only [path, smul_eq_mul]; ring]
    exact hconv hQ_bar hQ (by linarith [ht.2]) ht.1.le (by ring)
  exact div_nonneg (sub_nonneg.mpr (hmin hpath_mem)) ht.1.le

/-- Projected-gradient fixed-point stationarity of the constrained optimizer
(`CDC2025.tex`, line 132):
`\bar{Q}_g^\star = \Pi_{\mathcal{C}}(\bar{Q}_g^\star - \mu \Phi(\bar{Q}_g^\star,
h(\bar{Q}_g^\star, d)))` for every `\mu ≥ 0`. -/
theorem ofoMinimizer_eq_metricProj_sub_smul_compositeGrad {R_g L_g ω₀ v_dc_ref i_g_max : ℝ}
    (γ Q_g_ref P_g_star Q_bar : ℝ) {μ : ℝ} (hμ : 0 ≤ μ)
    {v_g : EuclideanSpace ℝ (Fin 2)} (hv : v_g ≠ 0)
    (hQ_bar : Q_bar ∈ ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g)
    (hmin : IsMinOn (ofoReducedObjective γ Q_g_ref P_g_star v_g)
      (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g) Q_bar) :
    Q_bar = Optimization.metricProj
      (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g)
      (Q_bar - μ * ofoCompositeGrad γ Q_g_ref v_g
        (steadyStateCurrent P_g_star Q_bar v_g) Q_bar) := by
  set C := ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g
  set g := ofoCompositeGrad γ Q_g_ref v_g (steadyStateCurrent P_g_star Q_bar v_g) Q_bar
  rw [Optimization.eq_metricProj_iff ⟨Q_bar, hQ_bar⟩
    (isClosed_ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g)
    (convex_ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g)]
  refine ⟨hQ_bar, fun Q hQ ↦ ?_⟩
  simp only [RCLike.inner_apply, conj_trivial]
  have hvi := ofoMinimizer_variational_ineq γ Q_g_ref P_g_star Q_bar hv hQ_bar hmin Q hQ
  have hprod : 0 ≤ μ * (g * (Q - Q_bar)) := mul_nonneg hμ hvi
  linarith

/-! ### Periodic trigger, PGD trajectory (`\eqref{PGD}`), and block-diagram steps -/

/-- Periodic OFO trigger `\zeta(k)` (`control.tex`, line 292): equal to `1` when `m ∣ k` and
`0` otherwise. -/
def ofoTrigger (m k : ℕ) : ℝ :=
  if m ∣ k then 1 else 0

/-- Definitional unfolding of `ofoTrigger`. -/
theorem ofoTrigger_def (m k : ℕ) : ofoTrigger m k = if m ∣ k then 1 else 0 := by
  rw [ofoTrigger]

@[simp]
theorem ofoTrigger_of_dvd {m k : ℕ} (h : m ∣ k) : ofoTrigger m k = 1 :=
  ite_eq_left_iff.mpr fun hn ↦ False.elim (hn h)

@[simp]
theorem ofoTrigger_of_not_dvd {m k : ℕ} (h : ¬ m ∣ k) : ofoTrigger m k = 0 :=
  ite_eq_right_iff.mpr fun hp ↦ False.elim (h hp)

/-- Discrete-time OFO projected gradient descent trajectory (`\eqref{PGD}`, `control.tex`,
line 286). -/
def IsOfoTrajectory (R_g L_g ω₀ v_dc_ref i_g_max γ : ℝ) (m : ℕ)
    (P_g_star Q_g_ref μ : ℕ → ℝ) (v_g i_g : ℕ → EuclideanSpace ℝ (Fin 2))
    (Q_g_star : ℕ → ℝ) : Prop :=
  ∀ k : ℕ,
    Q_g_star (k + 1) =
      Optimization.metricProj
        (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k))
        (Q_g_star k - μ k * ofoTrigger m k *
          ofoCompositeGrad γ (Q_g_ref k) (v_g k) (i_g (k + 1)) (Q_g_star k))

/-- Unfolding equivalence for `IsOfoTrajectory`. -/
@[simp]
theorem isOfoTrajectory_iff (R_g L_g ω₀ v_dc_ref i_g_max γ : ℝ) (m : ℕ)
    (P_g_star Q_g_ref μ : ℕ → ℝ) (v_g i_g : ℕ → EuclideanSpace ℝ (Fin 2))
    (Q_g_star : ℕ → ℝ) :
    IsOfoTrajectory R_g L_g ω₀ v_dc_ref i_g_max γ m P_g_star Q_g_ref μ v_g i_g Q_g_star ↔
      ∀ k : ℕ,
        Q_g_star (k + 1) =
          Optimization.metricProj
            (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k))
            (Q_g_star k - μ k * ofoTrigger m k *
              ofoCompositeGrad γ (Q_g_ref k) (v_g k) (i_g (k + 1)) (Q_g_star k)) := by
  rw [IsOfoTrajectory]

/-- Between OFO trigger instants (`¬ m ∣ k`), if `Q_g^\star(k) \in \mathcal{C}(k)` then
`Q_g^\star(k + 1) = Q_g^\star(k)` (`CDC2025.tex`, line 124). -/
theorem IsOfoTrajectory.eq_of_not_dvd {R_g L_g ω₀ v_dc_ref i_g_max γ : ℝ} {m : ℕ}
    {P_g_star Q_g_ref μ : ℕ → ℝ} {v_g i_g : ℕ → EuclideanSpace ℝ (Fin 2)}
    {Q_g_star : ℕ → ℝ}
    (htraj : IsOfoTrajectory R_g L_g ω₀ v_dc_ref i_g_max γ m P_g_star Q_g_ref μ v_g i_g Q_g_star)
    {k : ℕ} (hk : ¬ m ∣ k)
    (hmem : Q_g_star k ∈
      ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max (P_g_star k) (v_g k)) :
    Q_g_star (k + 1) = Q_g_star k := by
  rw [htraj k, ofoTrigger_of_not_dvd hk, mul_zero, zero_mul, sub_zero]
  exact Optimization.metricProj_eq_self hmem

/-- One Forward Euler discrete-time update of the activation-function controller (`AF_Block.pdf`,
`\eqref{AF_eqn}`, `results.tex`, lines 39–41). -/
noncomputable def afDiscreteStep (T_s ω_q κ₁ κ₂ i_g_max Q_g_ref Q_g_mm Q_g_star : ℝ)
    (i_g_star m_g : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Q_g_star + T_s *
    (-ω_q * (Q_g_star - Q_g_ref) -
      κ₁ * currentActivation i_g_max i_g_star * Q_g_star -
      κ₂ * modActivation m_g * (Q_g_star - Q_g_mm))

/-- Definitional unfolding of `afDiscreteStep`. -/
theorem afDiscreteStep_def (T_s ω_q κ₁ κ₂ i_g_max Q_g_ref Q_g_mm Q_g_star : ℝ)
    (i_g_star m_g : EuclideanSpace ℝ (Fin 2)) :
    afDiscreteStep T_s ω_q κ₁ κ₂ i_g_max Q_g_ref Q_g_mm Q_g_star i_g_star m_g =
      Q_g_star + T_s *
        (-ω_q * (Q_g_star - Q_g_ref) -
          κ₁ * currentActivation i_g_max i_g_star * Q_g_star -
          κ₂ * modActivation m_g * (Q_g_star - Q_g_mm)) := by
  rw [afDiscreteStep]

/-- Sensitivity matrix `S = [[0, 1], [1, 0]]` in the OFO block diagram (`OFO_Block.pdf`,
`results.tex`, line 46). -/
def sMatrix : Matrix (Fin 2) (Fin 2) ℝ :=
  Matrix.of ![![0, 1], ![1, 0]]

/-- Definitional unfolding of `sMatrix`. -/
theorem sMatrix_def : sMatrix = Matrix.of ![![0, 1], ![1, 0]] := by
  rw [sMatrix]

/-- Linear action of `S = [[0, 1], [1, 0]]` on `EuclideanSpace ℝ (Fin 2)`. -/
noncomputable def sLin : EuclideanSpace ℝ (Fin 2) →ₗ[ℝ] EuclideanSpace ℝ (Fin 2) :=
  sMatrix.toEuclideanLin

/-- Definitional unfolding of `sLin`. -/
theorem sLin_def : sLin = sMatrix.toEuclideanLin := by
  rw [sLin]

@[simp]
theorem sLin_apply_zero (x : EuclideanSpace ℝ (Fin 2)) : sLin x 0 = x 1 := by
  rw [sLin_def, sMatrix_def, Matrix.toLpLin_apply]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

@[simp]
theorem sLin_apply_one (x : EuclideanSpace ℝ (Fin 2)) : sLin x 1 = x 0 := by
  rw [sLin_def, sMatrix_def, Matrix.toLpLin_apply]
  simp [Matrix.mulVec, dotProduct, Fin.sum_univ_two]

/-- Involution property `S^2 = I` on `EuclideanSpace ℝ (Fin 2)`. -/
@[simp]
theorem sLin_sLin (x : EuclideanSpace ℝ (Fin 2)) : sLin (sLin x) = x := by
  ext i; fin_cases i <;> simp

/-- Discrete-time OFO block-diagram step (`OFO_Block.pdf`, `results.tex`, lines 33, 45–47):
`Q_g^\star(k+1) = \Pi_{\mathcal{C}}(Q_g^\star(k) + T_s (-k_\gamma (Q_g^\star(k) -
Q_g^{\mathrm{ref}}) - k_\mu \langle S v_g, i_g \rangle))`. -/
noncomputable def ofoBlockStep (R_g L_g ω₀ v_dc_ref i_g_max T_s k_γ k_μ : ℝ)
    (Q_g_ref P_g_star Q_g_star : ℝ) (v_g i_g : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  Optimization.metricProj (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g)
    (Q_g_star + T_s * (-k_γ * (Q_g_star - Q_g_ref) - k_μ * ⟪sLin v_g, i_g⟫_ℝ))

/-- Definitional unfolding of `ofoBlockStep`. -/
theorem ofoBlockStep_def (R_g L_g ω₀ v_dc_ref i_g_max T_s k_γ k_μ : ℝ)
    (Q_g_ref P_g_star Q_g_star : ℝ) (v_g i_g : EuclideanSpace ℝ (Fin 2)) :
    ofoBlockStep R_g L_g ω₀ v_dc_ref i_g_max T_s k_γ k_μ Q_g_ref P_g_star Q_g_star v_g i_g =
      Optimization.metricProj (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g)
        (Q_g_star + T_s * (-k_γ * (Q_g_star - Q_g_ref) - k_μ * ⟪sLin v_g, i_g⟫_ℝ)) := by
  rw [ofoBlockStep]

/-- When `sLin v_g = -jLin v_g`, `\mu ‖v_g‖^{-2} = k_\mu T_s`, and `\mu \gamma = k_\gamma T_s`,
the block-diagram update (`OFO_Block.pdf`) coincides with the projected gradient descent step
(`\eqref{PGD}`). -/
theorem ofoBlockStep_eq_pgd_of_neg_jLin (R_g L_g ω₀ v_dc_ref i_g_max T_s k_γ k_μ γ μ : ℝ)
    (Q_g_ref P_g_star Q_g_star : ℝ) (v_g i_g : EuclideanSpace ℝ (Fin 2))
    (hs : sLin v_g = -jLin v_g)
    (hμ : μ * (‖v_g‖ ^ 2)⁻¹ = k_μ * T_s)
    (hγ : μ * γ = k_γ * T_s) :
    ofoBlockStep R_g L_g ω₀ v_dc_ref i_g_max T_s k_γ k_μ Q_g_ref P_g_star Q_g_star v_g i_g =
      Optimization.metricProj (ofoConstraintSet R_g L_g ω₀ v_dc_ref i_g_max P_g_star v_g)
        (Q_g_star - μ * ofoCompositeGrad γ Q_g_ref v_g i_g Q_g_star) := by
  rw [ofoBlockStep_def, hs, ofoCompositeGrad_def, steadyStateSensitivity_def,
    ← neg_smul, real_inner_smul_left, inner_neg_left]
  congr 1
  calc
    Q_g_star + T_s * (-k_γ * (Q_g_star - Q_g_ref) - k_μ * -⟪jLin v_g, i_g⟫_ℝ) =
        Q_g_star - ((k_γ * T_s) * (Q_g_star - Q_g_ref) - (k_μ * T_s) * ⟪jLin v_g, i_g⟫_ℝ) := by
      ring
    _ = Q_g_star - ((μ * γ) * (Q_g_star - Q_g_ref) -
          (μ * (‖v_g‖ ^ 2)⁻¹) * ⟪jLin v_g, i_g⟫_ℝ) := by
      rw [hγ, hμ]
    _ = Q_g_star - μ * (γ * (Q_g_star - Q_g_ref) + -(‖v_g‖ ^ 2)⁻¹ * ⟪jLin v_g, i_g⟫_ℝ) := by
      ring

end Papers.arxiv_2504_10360
