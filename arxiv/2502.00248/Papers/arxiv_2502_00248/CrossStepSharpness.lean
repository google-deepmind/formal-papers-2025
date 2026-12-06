module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anran Li, John P. Swensen, Mehdi
   Hosseinzadeh, "Provably-Stable Neural Network-Based Control of Nonlinear Systems",
   arXiv:2502.00248, https://arxiv.org/abs/2502.00248, DOI:
   https://doi.org/10.1016/j.engappai.2024.109252. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_00248.OneStepPredictive

import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Inv
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi
import Mathlib.Topology.Order.Compact

/-!
# Sharpness Counterexamples for Time-Varying One-Step Lyapunov Matrices

Genuine nonlinear and bilinear control counterexamples demonstrating that when the optimal
Lyapunov weighting matrix $P^\ast(t)$ varies with time, both the cross-step optimality comparison
inequality and the closed-loop trajectory boundedness conclusion fail unless cross-step
feasibility and uniform spectral bounds hold along the trajectory. All results hold under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2502_00248.counterexample_optimality_cross_step`: concrete 1D bilinear system on
  $\mathcal{X} = [0, 1]$ with linear drift ($\delta = 0$) satisfying all standing assumptions and
  pointwise optimality at $t = 0$ and $t = 1$, for which $(u^\ast(1), P^\ast(0))$ is infeasible at
  $x(1)$ and the one-step Lyapunov decrease bound fails without cross-step feasibility.
- `Papers.arxiv_2502_00248.counterexample_theorem_mainController_unbounded`: smooth rational 1D
  affine nonlinear system on $\mathcal{X} = \mathbb{R}$ satisfying all standing assumptions
  (stabilizable linearization, uniform linearization residual bound $\delta = 1$, global Lipschitz
  bounds $\mu_f = 2$ and $\mu_g = 2$, steady-state admissibility at the origin, and
  $Q_x \succeq 0$, $Q_u \succ 0$), admitting a globally optimal sequence $(u^\ast(t), P^\ast(t))$
  at every $t \in \mathbb{N}$ whose closed-loop state trajectory diverges to $+\infty$.

## Source correspondence

- `main.tex:325-409` (Theorem 2, Eqs. (10), (13)–(15)): `counterexample_optimality_cross_step`,
  `counterexample_theorem_mainController_unbounded`.
- `main.tex:524-635` (Theorem 3 at $\Delta u = 0$, $\Delta P = 0$):
  `counterexample_theorem_mainController_unbounded`.

## Formalization Notes

See `README.md#formalization-notes` for the cross-step feasibility and uniform spectral-bound
conditions in `main.tex:325-409` and `main.tex:524-635`.
-/

namespace Papers.arxiv_2502_00248

open scoped Matrix

public section

/-! ### Shared 1D Norm and Quadratic Form Helpers -/

private theorem euclidNorm_fin1 (v : Fin 1 → ℝ) : euclidNorm v = |v 0| := by
  have hsq : euclidNorm v ^ 2 = |v 0| ^ 2 := by
    rw [euclidNorm_sq_eq_dotProduct, sq_abs]
    simp [dotProduct, sq]
  exact (sq_eq_sq₀ (euclidNorm_nonneg v) (abs_nonneg (v 0))).mp hsq

private theorem quadNorm_smul_one_fin1 {p : ℝ} (hp : 0 ≤ p) (z : Fin 1 → ℝ) :
    quadNorm (p • (1 : Matrix (Fin 1) (Fin 1) ℝ)) z = Real.sqrt p * |z 0| := by
  rw [quadNorm_smul_matrix hp, quadNorm_apply, Matrix.one_mulVec]
  have hdot : z ⬝ᵥ z = |z 0| ^ 2 := by
    rw [sq_abs]
    simp [dotProduct, sq]
  rw [hdot, abs_of_nonneg (sq_nonneg |z 0|), Real.sqrt_sq (abs_nonneg (z 0))]

private theorem quadNorm_one_fin1 (z : Fin 1 → ℝ) :
    quadNorm (1 : Matrix (Fin 1) (Fin 1) ℝ) z = |z 0| := by
  simpa using quadNorm_smul_one_fin1 zero_le_one z

private theorem posDef_fin1_quadNorm {P : Matrix (Fin 1) (Fin 1) ℝ} (hP : P.PosDef) :
    0 < P 0 0 ∧ ∀ z : Fin 1 → ℝ, quadNorm P z = Real.sqrt (P 0 0) * |z 0| := by
  have hp_pos : 0 < P 0 0 := by
    have h1 : (fun _ : Fin 1 ↦ (1 : ℝ)) ≠ 0 := fun h ↦ by simpa using congr_fun h 0
    simpa [dotProduct, Matrix.mulVec] using hP.dotProduct_mulVec_pos h1
  refine ⟨hp_pos, fun z ↦ ?_⟩
  have hP_eq : P = P 0 0 • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
    ext i j; fin_cases i; fin_cases j; simp
  conv_lhs => rw [hP_eq]
  exact quadNorm_smul_one_fin1 (le_of_lt hp_pos) z

private theorem matrixOpNorm_smul_one_le {n : ℕ} (c : ℝ) :
    matrixOpNorm (c • (1 : Matrix (Fin n) (Fin n) ℝ)) ≤ |c| := by
  rw [matrixOpNorm_apply]
  refine ContinuousLinearMap.opNorm_le_bound _ (abs_nonneg c) fun v ↦ ?_
  rw [LinearMap.coe_toContinuousLinearMap', Matrix.toLpLin_apply, Matrix.smul_mulVec,
    Matrix.one_mulVec, WithLp.toLp_smul, norm_smul, Real.norm_eq_abs, WithLp.toLp_ofLp]

/-! ### Cross-Step Feasibility Counterexample on a Compact Operating Interval -/

private theorem isOneStepOptimal_fin1_bilinear {b s : ℝ} (hb : 0 < b) (hs1 : 1 < s)
    (hbs : b * s ^ 2 = 4) {x : Fin 1 → ℝ} (hx : 0 < x 0) :
    IsOneStepOptimal
      (0 : Matrix (Fin 1) (Fin 1) ℝ) ((16 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      (0 : Fin 1 → ℝ) (0 : Fin 1 → ℝ)
      (1 : Matrix (Fin 1) (Fin 1) ℝ) (b • (1 : Matrix (Fin 1) (Fin 1) ℝ))
      1 x (fun _ ↦ -(x 0) / (b * s)) ((s ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) := by
  have hs0 : 0 < s := lt_trans zero_lt_one hs1
  rw [isOneStepOptimal_iff]
  refine ⟨?_, ?_⟩
  · rw [isOneStepFeasible_iff]
    refine ⟨Matrix.PosDef.one.smul (sq_pos_of_pos hs0), ?_⟩
    rw [lyapunovFun_apply, lyapunovFun_apply,
      quadNorm_smul_one_fin1 (sq_nonneg s), quadNorm_smul_one_fin1 (sq_nonneg s),
      Real.sqrt_sq (le_of_lt hs0), euclidNorm_fin1]
    have hstep_val : ((1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x +
        (b • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ (fun _ : Fin 1 ↦ -(x 0) / (b * s)) - 0) 0 =
        x 0 * (1 - 1 / s) := by
      simp only [Matrix.one_mulVec, Matrix.smul_mulVec, sub_zero, Pi.add_apply, Pi.smul_apply,
        smul_eq_mul]
      field_simp [ne_of_gt hb, ne_of_gt hs0]
      ring
    have hpos_step : 0 ≤ x 0 * (1 - 1 / s) :=
      mul_nonneg (le_of_lt hx) (sub_nonneg.mpr ((div_le_one hs0).mpr (le_of_lt hs1)))
    rw [hstep_val, abs_of_nonneg hpos_step]
    simp only [sub_zero, abs_of_pos hx]
    have hcalc : s * (x 0 * (1 - 1 / s)) - s * x 0 = -1 * x 0 := by
      field_simp [ne_of_gt hs0]; ring
    linarith
  · intro u P hfeas
    obtain ⟨hP, hdesc⟩ := (isOneStepFeasible_iff _ _ _ _ _ _ _).mp hfeas
    let p : ℝ := P 0 0
    obtain ⟨hp_pos, hquad_P⟩ := posDef_fin1_quadNorm hP
    rw [lyapunovFun_apply, lyapunovFun_apply, hquad_P, hquad_P, euclidNorm_fin1] at hdesc
    simp only [Matrix.one_mulVec, Matrix.smul_mulVec, sub_zero, Pi.add_apply, Pi.smul_apply,
      smul_eq_mul, abs_of_pos hx] at hdesc
    let r : ℝ := Real.sqrt p
    have hr_pos : 0 < r := Real.sqrt_pos.mpr hp_pos
    have hr_sq : r ^ 2 = p := Real.sq_sqrt (le_of_lt hp_pos)
    have hub : r * (x 0 + b * u 0) - r * x 0 ≤ -1 * x 0 :=
      le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hr_pos)) _)
        hdesc
    have hrbu : x 0 ≤ -(r * b * u 0) := by linarith
    have hsq_ineq : x 0 ^ 2 ≤ p * b ^ 2 * u 0 ^ 2 := by
      have h1 : x 0 ^ 2 ≤ (-(r * b * u 0)) ^ 2 :=
        sq_le_sq.mpr (by rw [abs_of_pos hx, abs_of_nonneg (by linarith)]; exact hrbu)
      calc x 0 ^ 2 ≤ (-(r * b * u 0)) ^ 2 := h1
        _ = r ^ 2 * b ^ 2 * u 0 ^ 2 := by ring
        _ = p * b ^ 2 * u 0 ^ 2 := by rw [hr_sq]
    rw [oneStepCost_apply, oneStepCost_apply, lyapunovFun_apply, lyapunovFun_apply]
    have hQx0 : ∀ z : Fin 1 → ℝ, quadNorm 0 z ^ 2 = 0 := by
      intro z
      rw [quadNorm_sq]
      simp
    rw [hQx0, hQx0, zero_add, zero_add, quadNorm_smul_one_fin1 (by norm_num : (0 : ℝ) ≤ 16),
      quadNorm_smul_one_fin1 (by norm_num : (0 : ℝ) ≤ 16),
      quadNorm_smul_one_fin1 (sq_nonneg s), hquad_P]
    simp only [sub_zero]
    have h_lhs :
        (Real.sqrt 16 * |-(x 0) / (b * s)|) ^ 2 + (Real.sqrt (s ^ 2) * |x 0|) ^ 2 =
          2 * s ^ 2 * x 0 ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), Real.sq_sqrt (sq_nonneg s),
        sq_abs, sq_abs]
      have hb2s2 : (b * s) ^ 2 = 4 * b := by
        calc (b * s) ^ 2 = b * (b * s ^ 2) := by ring
          _ = 4 * b := by rw [hbs]; ring
      calc 16 * (-(x 0) / (b * s)) ^ 2 + s ^ 2 * x 0 ^ 2
          = 16 * x 0 ^ 2 / (b * s) ^ 2 + s ^ 2 * x 0 ^ 2 := by ring
        _ = 16 * x 0 ^ 2 / (4 * b) + s ^ 2 * x 0 ^ 2 := by rw [hb2s2]
        _ = (4 / b) * x 0 ^ 2 + s ^ 2 * x 0 ^ 2 := by
            field_simp [ne_of_gt hb]
            ring
        _ = 2 * s ^ 2 * x 0 ^ 2 := by
            have h4b : 4 / b = s ^ 2 := by
              rw [div_eq_iff (ne_of_gt hb)]
              linarith
            rw [h4b]
            ring
    have h_rhs :
        (Real.sqrt 16 * |u 0|) ^ 2 + (r * |x 0|) ^ 2 = 16 * u 0 ^ 2 + p * x 0 ^ 2 := by
      rw [mul_pow, mul_pow, Real.sq_sqrt (by norm_num), hr_sq, sq_abs, sq_abs]
    rw [h_lhs, h_rhs]
    have hpb2_pos : 0 < p * b ^ 2 := by positivity
    have hmul_le :
        (2 * s ^ 2 * x 0 ^ 2) * (p * b ^ 2) ≤ (16 * u 0 ^ 2 + p * x 0 ^ 2) * (p * b ^ 2) := by
      have hlhs_eq : (2 * s ^ 2 * x 0 ^ 2) * (p * b ^ 2) = 8 * (p * b) * x 0 ^ 2 := by
        calc (2 * s ^ 2 * x 0 ^ 2) * (p * b ^ 2)
            = 2 * (b * s ^ 2) * (p * b) * x 0 ^ 2 := by ring
          _ = 8 * (p * b) * x 0 ^ 2 := by rw [hbs]; ring
      rw [hlhs_eq]
      nlinarith [sq_nonneg (p * b - 4), sq_nonneg (x 0)]
    exact le_of_mul_le_mul_right hmul_le hpb2_pos

/-- Concrete 1D bilinear system $x(t + 1) = x(t) + (\tfrac{1}{8} + \tfrac{7}{8} x(t)) u(t)$ on
$\mathcal{X} = [0, 1]$ with linear drift ($\delta = 0$), $\bar{x}_r = 0$, $\bar{u}_r = 0$,
$Q_x = 0 \succeq 0$, $Q_u = 16 I_1 \succ 0$, $\theta = 1$, and $x(0) = 1$: all standing
assumptions and `IsOneStepOptimal` at $t = 0$ and $t = 1$ hold, yet $(u^\ast(1), P^\ast(0))$ is
infeasible at $t = 1$,
$J(u^\ast(1), P^\ast(1) \mid x(1), r) > J(u^\ast(1), P^\ast(0) \mid x(1), r)$, and the one-step
Lyapunov bound without cross-step feasibility is strictly violated. -/
theorem counterexample_optimality_cross_step :
    let sys : AffineNonlinearSystem 1 1 1 :=
      { f := fun x ↦ x
        g := fun x ↦ ((1 / 8 : ℝ) + (7 / 8 : ℝ) * x 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
        h := fun x _ ↦ x }
    let 𝒳 : Set (Fin 1 → ℝ) := {x | 0 ≤ x 0 ∧ x 0 ≤ 1}
    let Qx : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Qu : Matrix (Fin 1) (Fin 1) ℝ := (16 : ℝ) • 1
    let x₀ : Fin 1 → ℝ := fun _ ↦ 1
    let uStar : ℕ → Fin 1 → ℝ :=
      fun t ↦ if t = 0 then (fun _ ↦ -1 / 2) else (fun _ ↦ -1 / 3)
    let PStar : ℕ → Matrix (Fin 1) (Fin 1) ℝ :=
      fun t ↦ if t = 0 then (4 : ℝ) • 1 else (64 / 9 : ℝ) • 1
    IsLinearizationStabilizable sys 𝒳 ∧
      HasLinearizationErrorBound sys 𝒳 0 ∧
      HasLipschitzDynamics sys 𝒳 1 (7 / 8) ∧
      IsSteadyStateAdmissible sys 𝒳 0 0 0 ∧
      (IsOneStepOptimal Qx Qu 0 0
        (sys.jacobianAt (sys.trajectory x₀ uStar 0))
        (sys.inputMatrixAt (sys.trajectory x₀ uStar 0))
        1 (sys.trajectory x₀ uStar 0) (uStar 0) (PStar 0) ∧
      IsOneStepOptimal Qx Qu 0 0
        (sys.jacobianAt (sys.trajectory x₀ uStar 1))
        (sys.inputMatrixAt (sys.trajectory x₀ uStar 1))
        1 (sys.trajectory x₀ uStar 1) (uStar 1) (PStar 1)) ∧
      (¬ IsOneStepFeasible
        (sys.jacobianAt (sys.trajectory x₀ uStar 1))
        (sys.inputMatrixAt (sys.trajectory x₀ uStar 1))
        0 1 (sys.trajectory x₀ uStar 1) (uStar 1) (PStar 0)) ∧
      oneStepCost Qx Qu 0 0
          (sys.jacobianAt (sys.trajectory x₀ uStar 1))
          (sys.inputMatrixAt (sys.trajectory x₀ uStar 1))
          (sys.trajectory x₀ uStar 1) (uStar 1) (PStar 0) <
        oneStepCost Qx Qu 0 0
          (sys.jacobianAt (sys.trajectory x₀ uStar 1))
          (sys.inputMatrixAt (sys.trajectory x₀ uStar 1))
          (sys.trajectory x₀ uStar 1) (uStar 1) (PStar 1) ∧
      ∀ lamMaxBar : ℝ,
        ¬ (lyapunovFun 0 (PStar 1) (sys.trajectory x₀ uStar 1) -
            lyapunovFun 0 (PStar 0) (sys.trajectory x₀ uStar 0) ≤
          3 * Real.sqrt lamMaxBar * 0 -
            1 * euclidNorm (sys.trajectory x₀ uStar 0 - 0)) := by
  intro sys 𝒳 Qx Qu x₀ uStar PStar
  have hf_lin : sys.f = fun x ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x := by
    ext x i
    simp [sys]
  have hf_aff : sys.f = fun x ↦ (1 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ x + 0 := by
    ext x i
    simp [sys]
  have hjac : ∀ x : Fin 1 → ℝ, sys.jacobianAt x = 1 :=
    jacobianAt_affine sys 1 0 hf_aff
  have hdiff : ∀ x : Fin 1 → ℝ, DifferentiableAt ℝ sys.f x :=
    differentiableAt_affine sys 1 0 hf_aff
  have hx1 : sys.trajectory x₀ uStar 1 = fun _ ↦ 1 / 2 := by
    ext i
    simp only [AffineNonlinearSystem.trajectory_succ, AffineNonlinearSystem.trajectory_zero,
      AffineNonlinearSystem.step_apply, sys, x₀, uStar, ↓reduceIte, Matrix.smul_mulVec,
      Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    norm_num
  refine ⟨?_, hasLinearizationErrorBound_zero_of_linear sys 𝒳 1 hf_lin, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isLinearizationStabilizable_iff]
    intro x hx
    refine ⟨hdiff x, ?_⟩
    rw [hjac x, AffineNonlinearSystem.inputMatrixAt_apply, Matrix.isStabilizable_iff]
    let b : ℝ := 1 / 8 + (7 / 8) * x 0
    have hb_pos : 0 < b := by
      have hx0 : 0 ≤ x 0 := hx.1
      dsimp only [b]
      linarith
    refine ⟨b⁻¹ • (1 : Matrix (Fin 1) (Fin 1) ℝ), ?_⟩
    have hcl : (1 : Matrix (Fin 1) (Fin 1) ℝ) - sys.g x * (b⁻¹ • 1) = 0 := by
      change (1 : Matrix (Fin 1) (Fin 1) ℝ) - (b • 1) * (b⁻¹ • 1) = 0
      rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
        mul_inv_cancel₀ (ne_of_gt hb_pos), one_smul, sub_self]
    rw [hcl]
    exact Matrix.isSchurStable_zero
  · rw [hasLipschitzDynamics_iff]
    refine ⟨by norm_num, by norm_num, fun x₁ _ x₂ _ ↦ ?_, fun x₁ _ x₂ _ ↦ ?_⟩
    · simp [sys]
    · have hdiff_g : sys.g x₁ - sys.g x₂ =
          ((7 / 8 : ℝ) * (x₁ 0 - x₂ 0)) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
        ext i j
        simp only [sys, Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul]
        ring
      have hle := matrixOpNorm_smul_one_le (n := 1) ((7 / 8 : ℝ) * (x₁ 0 - x₂ 0))
      rw [abs_mul, show |(7 / 8 : ℝ)| = 7 / 8 by norm_num] at hle
      rw [hdiff_g, euclidNorm_fin1]
      exact hle
  · rw [isSteadyStateAdmissible_iff]
    refine ⟨⟨le_rfl, zero_le_one⟩, ?_, ?_⟩
    · simp [AffineNonlinearSystem.step_apply, sys]
    · simp [AffineNonlinearSystem.output_apply, sys]
  · constructor
    · rw [AffineNonlinearSystem.trajectory_zero, hjac x₀,
        AffineNonlinearSystem.inputMatrixAt_apply]
      have hg0 : sys.g x₀ = (1 : ℝ) • 1 := by
        ext i j; simp [sys, x₀]; norm_num
      have hu0 : uStar 0 = fun _ ↦ -(x₀ 0) / (1 * 2) := by
        ext i; simp [uStar, x₀]
      have hP0 : PStar 0 = (2 ^ 2 : ℝ) • 1 := by
        ext i j; simp [PStar]; norm_num
      rw [hg0, hu0, hP0]
      exact isOneStepOptimal_fin1_bilinear (by norm_num) (by norm_num) (by norm_num)
        (by simp [x₀])
    · rw [hx1, hjac, AffineNonlinearSystem.inputMatrixAt_apply]
      have hg1 : sys.g (fun _ ↦ 1 / 2) = (9 / 16 : ℝ) • 1 := by
        ext i j; simp [sys]; norm_num
      have hu1 : uStar 1 = fun _ ↦ -((1 / 2 : ℝ)) / ((9 / 16 : ℝ) * (8 / 3 : ℝ)) := by
        ext i; simp [uStar]; norm_num
      have hP1 : PStar 1 = ((8 / 3 : ℝ) ^ 2) • 1 := by
        ext i j; simp [PStar]; norm_num
      rw [hg1, hu1, hP1]
      exact isOneStepOptimal_fin1_bilinear (by norm_num) (by norm_num) (by norm_num)
        (by norm_num)
  · rw [hx1, isOneStepFeasible_iff, hjac, AffineNonlinearSystem.inputMatrixAt_apply]
    rintro ⟨_, hdesc⟩
    have hP0 : PStar 0 = (4 : ℝ) • 1 := rfl
    have hu1_val : uStar 1 = fun _ ↦ -1 / 3 := rfl
    rw [hP0, hu1_val, lyapunovFun_apply, lyapunovFun_apply,
      quadNorm_smul_one_fin1 (by norm_num : (0 : ℝ) ≤ 4),
      quadNorm_smul_one_fin1 (by norm_num : (0 : ℝ) ≤ 4), euclidNorm_fin1] at hdesc
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [sys, Matrix.one_mulVec, Matrix.smul_mulVec,
      sub_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul, hsqrt4] at hdesc
    norm_num at hdesc
  · rw [hx1, oneStepCost_apply, oneStepCost_apply, lyapunovFun_apply, lyapunovFun_apply]
    have hP0 : PStar 0 = (4 : ℝ) • 1 := rfl
    have hP1 : PStar 1 = (64 / 9 : ℝ) • 1 := rfl
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt64_9 : Real.sqrt (64 / 9) = 8 / 3 := by
      rw [show (64 / 9 : ℝ) = (8 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    rw [hP0, hP1,
      quadNorm_smul_one_fin1 (by norm_num : (0 : ℝ) ≤ 4),
      quadNorm_smul_one_fin1 (by norm_num : (0 : ℝ) ≤ 64 / 9)]
    simp only [sub_zero, hsqrt4, hsqrt64_9]
    norm_num
  · intro lamMaxBar hdv
    rw [hx1, AffineNonlinearSystem.trajectory_zero] at hdv
    have hP0 : PStar 0 = (4 : ℝ) • 1 := rfl
    have hP1 : PStar 1 = (64 / 9 : ℝ) • 1 := rfl
    rw [hP0, hP1, lyapunovFun_apply, lyapunovFun_apply,
      quadNorm_smul_one_fin1 (by norm_num : (0 : ℝ) ≤ 64 / 9),
      quadNorm_smul_one_fin1 (by norm_num : (0 : ℝ) ≤ 4), euclidNorm_fin1] at hdv
    have hsqrt4 : Real.sqrt 4 = 2 := by
      rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    have hsqrt64_9 : Real.sqrt (64 / 9) = 8 / 3 := by
      rw [show (64 / 9 : ℝ) = (8 / 3) ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [x₀, sub_zero, hsqrt4, hsqrt64_9] at hdv
    norm_num at hdv

/-! ### Unbounded Closed-Loop Trajectory Counterexample Under Pointwise Optimality -/

private noncomputable def divergeSys : AffineNonlinearSystem 1 1 1 where
  f x _ := x 0 + (x 0) ^ 2 / (1 + (x 0) ^ 2)
  g x := (1 / (1 + (x 0) ^ 2) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
  h x _ := x

private noncomputable def divergeACoeff (z : ℝ) : ℝ :=
  1 + 2 * z / (1 + z ^ 2) ^ 2

private noncomputable def divergeBCoeff (z : ℝ) : ℝ :=
  1 / (1 + z ^ 2) ^ 2

private theorem hasDerivAt_divergeScalar (z : ℝ) :
    HasDerivAt (fun w : ℝ ↦ w + w ^ 2 / (1 + w ^ 2)) (divergeACoeff z) z := by
  have hsq : HasDerivAt (fun w : ℝ ↦ w ^ 2) (2 * z) z := by
    rw [show (fun w : ℝ ↦ w ^ 2) = fun w ↦ w * w from funext sq,
      show 2 * z = 1 * z + z * 1 by ring]
    exact (hasDerivAt_id' z).fun_mul (hasDerivAt_id' z)
  have hden : HasDerivAt (fun w : ℝ ↦ 1 + w ^ 2) (2 * z) z := by
    rw [show 2 * z = 0 + 2 * z by ring]
    exact (hasDerivAt_const z (1 : ℝ)).fun_add hsq
  have hquot : HasDerivAt (fun w : ℝ ↦ w ^ 2 / (1 + w ^ 2)) (2 * z / (1 + z ^ 2) ^ 2) z := by
    rw [show 2 * z / (1 + z ^ 2) ^ 2 =
      (2 * z * (1 + z ^ 2) - z ^ 2 * (2 * z)) / (1 + z ^ 2) ^ 2 by ring]
    exact hsq.fun_div hden (by positivity)
  exact (hasDerivAt_id' z).fun_add hquot

private theorem hasFDerivAt_divergeSys (x : Fin 1 → ℝ) :
    HasFDerivAt divergeSys.f
      (ContinuousLinearMap.pi fun _ : Fin 1 ↦
        divergeACoeff (x 0) •
          ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) x := by
  refine hasFDerivAt_pi.mpr fun _ ↦ ?_
  have hproj : HasFDerivAt (fun y : Fin 1 → ℝ ↦ y 0)
      (ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin 1 ↦ ℝ) 0) x :=
    hasFDerivAt_apply (𝕜 := ℝ) (0 : Fin 1) x
  simpa [divergeSys, Function.comp_def] using
    HasDerivAt.comp_hasFDerivAt x (hasDerivAt_divergeScalar (x 0)) hproj

private theorem differentiableAt_divergeSys (x : Fin 1 → ℝ) :
    DifferentiableAt ℝ divergeSys.f x :=
  (hasFDerivAt_divergeSys x).differentiableAt

private theorem jacobianAt_divergeSys (x : Fin 1 → ℝ) :
    divergeSys.jacobianAt x = divergeACoeff (x 0) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
  ext i j; fin_cases i; fin_cases j
  have hmv := congr_fun (divergeSys.jacobianAt_mulVec x (fun _ ↦ 1)) 0
  rw [(hasFDerivAt_divergeSys x).fderiv] at hmv
  simpa [Matrix.mulVec, dotProduct] using hmv

private theorem isLinearizationStabilizable_divergeSys :
    IsLinearizationStabilizable divergeSys Set.univ := by
  rw [isLinearizationStabilizable_iff]
  intro x _
  refine ⟨differentiableAt_divergeSys x, ?_⟩
  rw [jacobianAt_divergeSys x, AffineNonlinearSystem.inputMatrixAt_apply,
    Matrix.isStabilizable_iff]
  let a : ℝ := divergeACoeff (x 0)
  let b : ℝ := divergeBCoeff (x 0)
  have hb_pos : 0 < b := by dsimp [b, divergeBCoeff]; positivity
  refine ⟨(a / b) • (1 : Matrix (Fin 1) (Fin 1) ℝ), ?_⟩
  have hcl : a • (1 : Matrix (Fin 1) (Fin 1) ℝ) - divergeSys.g x * ((a / b) • 1) = 0 := by
    change a • (1 : Matrix (Fin 1) (Fin 1) ℝ) - (b • 1) * ((a / b) • 1) = 0
    rw [Matrix.smul_mul, Matrix.mul_smul, Matrix.one_mul, smul_smul,
      mul_div_cancel₀ a (ne_of_gt hb_pos), sub_self]
  rw [hcl]
  exact Matrix.isSchurStable_zero

private theorem hasLinearizationErrorBound_divergeSys :
    HasLinearizationErrorBound divergeSys Set.univ 1 := by
  rw [hasLinearizationErrorBound_iff]
  refine ⟨zero_le_one, fun x _ ↦ differentiableAt_divergeSys x, fun x _ ↦ ?_⟩
  rw [jacobianAt_divergeSys x, euclidNorm_fin1]
  let z : ℝ := x 0
  have hden_pos : 0 < (1 + z ^ 2) ^ 2 := by positivity
  have hden_ne : 1 + z ^ 2 ≠ 0 := by positivity
  have hres : (divergeSys.f x - (divergeACoeff z • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ x) 0 =
      z ^ 2 * (z ^ 2 - 1) / (1 + z ^ 2) ^ 2 := by
    simp only [divergeSys, divergeACoeff, Matrix.smul_mulVec, Matrix.one_mulVec, Pi.sub_apply,
      Pi.smul_apply, smul_eq_mul]
    change z + z ^ 2 / (1 + z ^ 2) - (1 + 2 * z / (1 + z ^ 2) ^ 2) * z =
      z ^ 2 * (z ^ 2 - 1) / (1 + z ^ 2) ^ 2
    field_simp [hden_ne]; ring
  rw [hres, abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg z, sq_nonneg (z ^ 2)], by nlinarith [sq_nonneg z]⟩

private theorem abs_add_div_one_add_sq_le_one (z w : ℝ) :
    |(z + w) / ((1 + z ^ 2) * (1 + w ^ 2))| ≤ 1 := by
  have hden_pos : 0 < (1 + z ^ 2) * (1 + w ^ 2) := by positivity
  rw [abs_div, abs_of_pos hden_pos, div_le_one hden_pos]
  exact abs_le.mpr ⟨by nlinarith [sq_nonneg (z + 1), sq_nonneg (w + 1), sq_nonneg (z * w)],
    by nlinarith [sq_nonneg (z - 1), sq_nonneg (w - 1), sq_nonneg (z * w)]⟩

private theorem hasLipschitzDynamics_divergeSys :
    HasLipschitzDynamics divergeSys Set.univ 2 2 := by
  rw [hasLipschitzDynamics_iff]
  refine ⟨by norm_num, by norm_num, fun x₁ _ x₂ _ ↦ ?_, fun x₁ _ x₂ _ ↦ ?_⟩
  · rw [euclidNorm_fin1, euclidNorm_fin1]
    let z : ℝ := x₁ 0
    let w : ℝ := x₂ 0
    have hz : 1 + z ^ 2 ≠ 0 := by positivity
    have hw : 1 + w ^ 2 ≠ 0 := by positivity
    have hdiff : (divergeSys.f x₁ - divergeSys.f x₂) 0 =
        (z - w) + (z - w) * ((z + w) / ((1 + z ^ 2) * (1 + w ^ 2))) := by
      change (z + z ^ 2 / (1 + z ^ 2)) - (w + w ^ 2 / (1 + w ^ 2)) = _
      field_simp [hz, hw]; ring
    have hfrac := abs_add_div_one_add_sq_le_one z w
    calc |(divergeSys.f x₁ - divergeSys.f x₂) 0|
        = |(z - w) + (z - w) * ((z + w) / ((1 + z ^ 2) * (1 + w ^ 2)))| := by rw [hdiff]
      _ ≤ |z - w| + |(z - w) * ((z + w) / ((1 + z ^ 2) * (1 + w ^ 2)))| := abs_add_le _ _
      _ = |z - w| + |z - w| * |(z + w) / ((1 + z ^ 2) * (1 + w ^ 2))| := by rw [abs_mul]
      _ ≤ |z - w| + |z - w| * 1 :=
          add_le_add_right (mul_le_mul_of_nonneg_left hfrac (abs_nonneg _)) _
      _ = 2 * |(x₁ - x₂) 0| := by simp [z, w]; ring
  · rw [euclidNorm_fin1]
    let z : ℝ := x₁ 0
    let w : ℝ := x₂ 0
    let αz : ℝ := 1 / (1 + z ^ 2)
    let αw : ℝ := 1 / (1 + w ^ 2)
    have hz : 1 + z ^ 2 ≠ 0 := by positivity
    have hw : 1 + w ^ 2 ≠ 0 := by positivity
    have hdiff_g : divergeSys.g x₁ - divergeSys.g x₂ =
        (αz ^ 2 - αw ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ) := by
      ext i j; fin_cases i; fin_cases j
      simp only [divergeSys, αz, αw, z, w, Matrix.sub_apply, Matrix.smul_apply,
        Matrix.one_apply_eq, smul_eq_mul, mul_one, div_pow, one_pow]
    have hα_sub : αz - αw = -(z - w) * ((z + w) / ((1 + z ^ 2) * (1 + w ^ 2))) := by
      dsimp [αz, αw]; field_simp [hz, hw]; ring
    have hαz_le : αz ≤ 1 := div_le_one_of_le₀ (by nlinarith [sq_nonneg z]) (by positivity)
    have hαw_le : αw ≤ 1 := div_le_one_of_le₀ (by nlinarith [sq_nonneg w]) (by positivity)
    have hα_sum_abs : |αz + αw| ≤ 2 := by
      rw [abs_of_pos (by dsimp [αz, αw]; positivity)]; linarith
    have hα_diff_abs : |αz - αw| ≤ |z - w| := by
      rw [hα_sub, neg_mul, abs_neg, abs_mul]
      simpa using mul_le_mul_of_nonneg_left (abs_add_div_one_add_sq_le_one z w) (abs_nonneg _)
    calc matrixOpNorm (divergeSys.g x₁ - divergeSys.g x₂)
        ≤ |αz ^ 2 - αw ^ 2| := by rw [hdiff_g]; exact matrixOpNorm_smul_one_le _
      _ = |αz - αw| * |αz + αw| := by
          rw [show αz ^ 2 - αw ^ 2 = (αz - αw) * (αz + αw) by ring, abs_mul]
      _ ≤ |z - w| * 2 := mul_le_mul hα_diff_abs hα_sum_abs (abs_nonneg _) (abs_nonneg _)
      _ = 2 * |(x₁ - x₂) 0| := by simp [z, w, mul_comm]

private noncomputable def divergePhi (z s : ℝ) : ℝ :=
  (2 * z + (1 + z ^ 2) ^ 2 / s) ^ 2 + s ^ 2

private noncomputable def divergeCandU (z s : ℝ) : Fin 1 → ℝ :=
  fun _ ↦ -(2 * z + (1 + z ^ 2) ^ 2 / s) * z

private noncomputable def divergeCandP (s : ℝ) : Matrix (Fin 1) (Fin 1) ℝ :=
  (s ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)

private theorem isOneStepFeasible_divergeCand {x : Fin 1 → ℝ} (hx : 0 < x 0)
    {s : ℝ} (hs : 1 ≤ s) :
    IsOneStepFeasible (divergeSys.jacobianAt x) (divergeSys.inputMatrixAt x)
      0 1 x (divergeCandU (x 0) s) (divergeCandP s) := by
  have hs0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  let z : ℝ := x 0
  have hden_ne : 1 + z ^ 2 ≠ 0 := by positivity
  rw [isOneStepFeasible_iff, jacobianAt_divergeSys x, AffineNonlinearSystem.inputMatrixAt_apply]
  refine ⟨Matrix.PosDef.one.smul (sq_pos_of_pos hs0), ?_⟩
  rw [divergeCandP, lyapunovFun_apply, lyapunovFun_apply,
    quadNorm_smul_one_fin1 (sq_nonneg s), quadNorm_smul_one_fin1 (sq_nonneg s),
    Real.sqrt_sq (le_of_lt hs0), euclidNorm_fin1]
  have hstep_val :
      ((divergeACoeff z • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ x +
        divergeSys.g x *ᵥ divergeCandU z s - 0) 0 = z * (1 - 1 / s) := by
    simp only [divergeSys, divergeACoeff, divergeCandU, Matrix.smul_mulVec, Matrix.one_mulVec,
      sub_zero, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
    change (1 + 2 * z / (1 + z ^ 2) ^ 2) * z +
      1 / (1 + z ^ 2) ^ 2 * (-(2 * z + (1 + z ^ 2) ^ 2 / s) * z) = z * (1 - 1 / s)
    field_simp [hden_ne, ne_of_gt hs0]; ring
  have hnonneg : 0 ≤ z * (1 - 1 / s) :=
    mul_nonneg (le_of_lt hx) (sub_nonneg.mpr ((div_le_one hs0).mpr hs))
  rw [hstep_val, abs_of_nonneg hnonneg]
  simp only [sub_zero, abs_of_pos hx]
  have hcalc : s * (z * (1 - 1 / s)) - s * z = -1 * z := by field_simp [ne_of_gt hs0]; ring
  linarith

private theorem oneStepCost_divergeCand (x : Fin 1 → ℝ) {s : ℝ} (hs0 : 0 ≤ s) :
    oneStepCost 0 1 0 0 (divergeSys.jacobianAt x) (divergeSys.inputMatrixAt x)
      x (divergeCandU (x 0) s) (divergeCandP s) = divergePhi (x 0) s * (x 0) ^ 2 := by
  rw [oneStepCost_apply, lyapunovFun_apply]
  have hQx0 : ∀ v : Fin 1 → ℝ, quadNorm 0 v ^ 2 = 0 := fun v ↦ by rw [quadNorm_sq]; simp
  rw [hQx0, zero_add, quadNorm_one_fin1, divergeCandP, quadNorm_smul_one_fin1 (sq_nonneg s),
    Real.sqrt_sq hs0]
  simp only [divergeCandU, divergePhi, sub_zero, sq_abs, mul_pow]
  ring

private theorem divergePhi_le_oneStepCost_of_feasible {x : Fin 1 → ℝ} (hx : 0 < x 0)
    {u : Fin 1 → ℝ} {P : Matrix (Fin 1) (Fin 1) ℝ}
    (hfeas : IsOneStepFeasible (divergeSys.jacobianAt x) (divergeSys.inputMatrixAt x)
      0 1 x u P) :
    ∃ s : ℝ, 1 ≤ s ∧
      divergePhi (x 0) s * (x 0) ^ 2 ≤
        oneStepCost 0 1 0 0 (divergeSys.jacobianAt x) (divergeSys.inputMatrixAt x) x u P := by
  obtain ⟨hP, hdesc⟩ := (isOneStepFeasible_iff _ _ _ _ _ _ _).mp hfeas
  let z : ℝ := x 0
  let p : ℝ := P 0 0
  obtain ⟨hp_pos, hquad_P⟩ := posDef_fin1_quadNorm hP
  let s : ℝ := Real.sqrt p
  have hs_pos : 0 < s := Real.sqrt_pos.mpr hp_pos
  have hs_sq : s ^ 2 = p := Real.sq_sqrt (le_of_lt hp_pos)
  rw [jacobianAt_divergeSys x, AffineNonlinearSystem.inputMatrixAt_apply,
    lyapunovFun_apply, lyapunovFun_apply, hquad_P, hquad_P, euclidNorm_fin1] at hdesc
  simp only [divergeSys, Matrix.smul_mulVec, Matrix.one_mulVec, sub_zero, Pi.add_apply,
    Pi.smul_apply, smul_eq_mul, abs_of_pos hx] at hdesc
  have hs_ge_one : 1 ≤ s := by
    have hnonneg : 0 ≤ s * |divergeACoeff z * z + 1 / (1 + z ^ 2) ^ 2 * u 0| :=
      mul_nonneg (le_of_lt hs_pos) (abs_nonneg _)
    exact le_of_mul_le_mul_right (by linarith : 1 * z ≤ s * z) hx
  have hub : s * (divergeACoeff z * z + 1 / (1 + z ^ 2) ^ 2 * u 0) - s * z ≤ -1 * z :=
    le_trans (sub_le_sub_right (mul_le_mul_of_nonneg_left (le_abs_self _) (le_of_lt hs_pos)) _)
      hdesc
  have hden_pos : 0 < (1 + z ^ 2) ^ 2 := by positivity
  have hden_ne : 1 + z ^ 2 ≠ 0 := by positivity
  have hlin_u : (2 * z + (1 + z ^ 2) ^ 2 / s) * z ≤ -(u 0) := by
    have hmul_den :
        (s * (divergeACoeff z * z + 1 / (1 + z ^ 2) ^ 2 * u 0) - s * z) * (1 + z ^ 2) ^ 2 ≤
          (-1 * z) * (1 + z ^ 2) ^ 2 :=
      mul_le_mul_of_nonneg_right hub (le_of_lt hden_pos)
    have hlhs_simp :
        (s * (divergeACoeff z * z + 1 / (1 + z ^ 2) ^ 2 * u 0) - s * z) * (1 + z ^ 2) ^ 2 =
          s * (2 * z ^ 2 + u 0) := by
      dsimp [divergeACoeff]; field_simp [hden_ne]; ring
    rw [hlhs_simp] at hmul_den
    have hmul_s : ((2 * z + (1 + z ^ 2) ^ 2 / s) * z) * s ≤ (-(u 0)) * s := by
      have h1 : ((2 * z + (1 + z ^ 2) ^ 2 / s) * z) * s =
          2 * s * z ^ 2 + z * (1 + z ^ 2) ^ 2 := by field_simp [ne_of_gt hs_pos]
      linarith
    exact le_of_mul_le_mul_right hmul_s hs_pos
  have hlhs_pos : 0 ≤ (2 * z + (1 + z ^ 2) ^ 2 / s) * z := by positivity
  have hsq_u : (2 * z + (1 + z ^ 2) ^ 2 / s) ^ 2 * z ^ 2 ≤ (u 0) ^ 2 := by
    have h1 : ((2 * z + (1 + z ^ 2) ^ 2 / s) * z) ^ 2 ≤ (-(u 0)) ^ 2 :=
      sq_le_sq.mpr (by
        rw [abs_of_nonneg hlhs_pos, abs_of_nonneg (le_trans hlhs_pos hlin_u)]
        exact hlin_u)
    nlinarith
  refine ⟨s, hs_ge_one, ?_⟩
  rw [oneStepCost_apply, lyapunovFun_apply]
  have hQx0 : ∀ v : Fin 1 → ℝ, quadNorm 0 v ^ 2 = 0 := fun v ↦ by rw [quadNorm_sq]; simp
  rw [hQx0, zero_add, quadNorm_one_fin1, hquad_P]
  simp only [sub_zero, sq_abs, mul_pow, Real.sq_sqrt (le_of_lt hp_pos), divergePhi]
  rw [hs_sq]
  dsimp [z, p] at hsq_u ⊢
  linarith

private theorem exists_min_divergePhi {z : ℝ} (hz : 10 ≤ z) :
    ∃ sStar : ℝ, 1 ≤ sStar ∧ (∀ s : ℝ, 1 ≤ s → divergePhi z sStar ≤ divergePhi z s) ∧
      4 * z < sStar := by
  let B : ℝ := 3 * (1 + z ^ 2)
  let I : Set ℝ := Set.Icc 1 B
  have hI_ne : I.Nonempty := ⟨1, Set.left_mem_Icc.mpr (by dsimp [B]; nlinarith)⟩
  have hs_ne : ∀ s ∈ I, s ≠ 0 := fun s hs ↦ ne_of_gt (lt_of_lt_of_le zero_lt_one hs.1)
  have hcont : ContinuousOn (divergePhi z) I := by
    change ContinuousOn (fun s : ℝ ↦ (2 * z + (1 + z ^ 2) ^ 2 / s) ^ 2 + s ^ 2) I
    exact ((continuousOn_const.add (continuousOn_const.div continuousOn_id hs_ne)).pow 2).add
      (continuousOn_id.pow 2)
  obtain ⟨sStar, hsStar_mem, hsStar_min⟩ := isCompact_Icc.exists_isMinOn hI_ne hcont
  let sCand : ℝ := 2 * (1 + z ^ 2)
  have hsCand_mem : sCand ∈ I := ⟨by dsimp [sCand]; nlinarith, by dsimp [sCand, B]; nlinarith⟩
  have hCand_le : divergePhi z sCand ≤ (25 / 4) * (1 + z ^ 2) ^ 2 := by
    have hden_ne : 1 + z ^ 2 ≠ 0 := by positivity
    have hdiv : (1 + z ^ 2) ^ 2 / sCand = (1 + z ^ 2) / 2 := by
      dsimp [sCand]; field_simp [hden_ne]
    have hterm_le : 2 * z + (1 + z ^ 2) / 2 ≤ (3 / 2) * (1 + z ^ 2) := by
      nlinarith [sq_nonneg (z - 1)]
    have hterm_nonneg : 0 ≤ 2 * z + (1 + z ^ 2) / 2 := by positivity
    have hsq_le : (2 * z + (1 + z ^ 2) / 2) ^ 2 ≤ (9 / 4) * (1 + z ^ 2) ^ 2 := by nlinarith
    dsimp [divergePhi]; rw [hdiv]; dsimp [sCand]; nlinarith
  have hsStar_le : divergePhi z sStar ≤ (25 / 4) * (1 + z ^ 2) ^ 2 :=
    le_trans (hsStar_min hsCand_mem) hCand_le
  refine ⟨sStar, hsStar_mem.1, ?_, ?_⟩
  · intro s hs1
    by_cases hsB : s ≤ B
    · exact hsStar_min ⟨hs1, hsB⟩
    · push Not at hsB
      have hlarge : (25 / 4) * (1 + z ^ 2) ^ 2 ≤ divergePhi z s := by
        dsimp [divergePhi]
        have hB_sq : 9 * (1 + z ^ 2) ^ 2 < s ^ 2 := by dsimp [B] at hsB; nlinarith
        nlinarith [sq_nonneg (2 * z + (1 + z ^ 2) ^ 2 / s)]
      exact le_trans hsStar_le hlarge
  · by_contra hle
    push Not at hle
    have hsStar_pos : 0 < sStar := lt_of_lt_of_le zero_lt_one hsStar_mem.1
    have h10z : 10 * z < 1 + z ^ 2 := by nlinarith
    have hdiv_gt : (5 / 2) * (1 + z ^ 2) < (1 + z ^ 2) ^ 2 / sStar := by
      rw [lt_div_iff₀ hsStar_pos]; nlinarith
    have hterm_gt : (5 / 2) * (1 + z ^ 2) < 2 * z + (1 + z ^ 2) ^ 2 / sStar := by linarith
    have hpos_lhs : 0 < (5 / 2) * (1 + z ^ 2) := by positivity
    have hphi_gt : (25 / 4) * (1 + z ^ 2) ^ 2 < divergePhi z sStar := by
      dsimp [divergePhi]; nlinarith [sq_nonneg sStar]
    linarith

private theorem exists_optimal_step_ge_ten {x : Fin 1 → ℝ} (hx : 10 ≤ x 0) :
    ∃ (u : Fin 1 → ℝ) (P : Matrix (Fin 1) (Fin 1) ℝ),
      IsOneStepOptimal 0 1 0 0
        (divergeSys.jacobianAt x) (divergeSys.inputMatrixAt x) 1 x u P ∧
      x 0 + 1 / 4 ≤ (divergeSys.step x u) 0 := by
  let z : ℝ := x 0
  have hz_pos : 0 < z := by dsimp [z]; linarith
  obtain ⟨sStar, hs1, hs_min, hs_gt⟩ := exists_min_divergePhi hx
  have hs_pos : 0 < sStar := lt_of_lt_of_le zero_lt_one hs1
  refine ⟨divergeCandU z sStar, divergeCandP sStar, ?_, ?_⟩
  · rw [isOneStepOptimal_iff]
    refine ⟨isOneStepFeasible_divergeCand hz_pos hs1, fun u P hfeas ↦ ?_⟩
    obtain ⟨s, hs_ge_one, hcost_lb⟩ := divergePhi_le_oneStepCost_of_feasible hz_pos hfeas
    rw [oneStepCost_divergeCand x (le_of_lt hs_pos)]
    exact le_trans (mul_le_mul_of_nonneg_right (hs_min s hs_ge_one) (sq_nonneg z)) hcost_lb
  · have hden_pos : 0 < (1 + z ^ 2) ^ 2 := by positivity
    have hden_ne : 1 + z ^ 2 ≠ 0 := by positivity
    have hstep_eq : (divergeSys.step x (divergeCandU z sStar)) 0 =
        z + z ^ 2 * (z ^ 2 - 1) / (1 + z ^ 2) ^ 2 - z / sStar := by
      simp only [AffineNonlinearSystem.step_apply, divergeSys, divergeCandU,
        Matrix.smul_mulVec, Matrix.one_mulVec, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
      change z + z ^ 2 / (1 + z ^ 2) +
        1 / (1 + z ^ 2) ^ 2 * (-(2 * z + (1 + z ^ 2) ^ 2 / sStar) * z) =
        z + z ^ 2 * (z ^ 2 - 1) / (1 + z ^ 2) ^ 2 - z / sStar
      field_simp [hden_ne, ne_of_gt hs_pos]; ring
    have hres_lb : (1 / 2 : ℝ) ≤ z ^ 2 * (z ^ 2 - 1) / (1 + z ^ 2) ^ 2 := by
      rw [le_div_iff₀ hden_pos]
      have hz2 : 100 ≤ z ^ 2 := by dsimp [z]; nlinarith
      nlinarith
    have hctrl_ub : z / sStar < 1 / 4 := by rw [div_lt_iff₀ hs_pos]; linarith
    rw [hstep_eq]; dsimp [z]; linarith

private noncomputable def divergeBoundedSeq : ℕ → {x : Fin 1 → ℝ // 10 ≤ x 0}
  | 0 => ⟨fun _ ↦ 10, le_rfl⟩
  | t + 1 =>
    let h := exists_optimal_step_ge_ten (divergeBoundedSeq t).2
    ⟨divergeSys.step (divergeBoundedSeq t).1 h.choose,
      by linarith [(divergeBoundedSeq t).2, h.choose_spec.choose_spec.2]⟩

private theorem divergeBoundedSeq_lb (t : ℕ) :
    10 + (t : ℝ) / 4 ≤ (divergeBoundedSeq t).1 0 := by
  induction t with
  | zero => simp [divergeBoundedSeq]
  | succ t ih =>
    have hstep := (exists_optimal_step_ge_ten (divergeBoundedSeq t).2).choose_spec.choose_spec.2
    change _ ≤ (divergeSys.step (divergeBoundedSeq t).1 _ ) 0
    push_cast
    linarith

private theorem trajectory_divergeBoundedSeq_eq (t : ℕ) :
    divergeSys.trajectory (fun _ ↦ 10)
        (fun k ↦ (exists_optimal_step_ge_ten (divergeBoundedSeq k).2).choose) t =
      (divergeBoundedSeq t).1 := by
  induction t with
  | zero => rw [AffineNonlinearSystem.trajectory_zero]; rfl
  | succ t ih => rw [AffineNonlinearSystem.trajectory_succ, ih]; rfl

/-- Smooth rational 1D affine nonlinear system
$$x(t + 1) = x(t) + \frac{x(t)^2}{1 + x(t)^2} + \frac{1}{(1 + x(t)^2)^2} u(t), \qquad
  y(t) = x(t)$$
on $\mathcal{X} = \mathbb{R}$ with $Q_x = 0 \succeq 0$, $Q_u = I_1 \succ 0$,
$r = \bar{x}_r = \bar{u}_r = 0$, $\theta = 1$, and initial state $x(0) = 10$: all standing
assumptions (pointwise stabilizability of $(A^\dagger, B^\dagger)$, uniform linearization error
bound $\delta = 1$, global Lipschitz bounds $\mu_f = 2$ and $\mu_g = 2$, and steady-state
admissibility at the origin) hold simultaneously, and there exists a sequence $(u^\ast(t),
P^\ast(t))$ satisfying `IsOneStepOptimal` at every $t \in \mathbb{N}$ whose closed-loop state
trajectory is unbounded ($\Vert x(t) - \bar{x}_r \Vert \ge 10 + t / 4 \to +\infty$). -/
theorem counterexample_theorem_mainController_unbounded :
    let sys : AffineNonlinearSystem 1 1 1 :=
      { f := fun x _ ↦ x 0 + (x 0) ^ 2 / (1 + (x 0) ^ 2)
        g := fun x ↦ (1 / (1 + (x 0) ^ 2) ^ 2) • (1 : Matrix (Fin 1) (Fin 1) ℝ)
        h := fun x _ ↦ x }
    let Qx : Matrix (Fin 1) (Fin 1) ℝ := 0
    let Qu : Matrix (Fin 1) (Fin 1) ℝ := 1
    let x₀ : Fin 1 → ℝ := fun _ ↦ 10
    (Qx.PosSemidef ∧ Qu.PosDef) ∧
      IsLinearizationStabilizable sys Set.univ ∧
      HasLinearizationErrorBound sys Set.univ 1 ∧
      HasLipschitzDynamics sys Set.univ 2 2 ∧
      IsSteadyStateAdmissible sys Set.univ 0 0 0 ∧
      ∃ (uStar : ℕ → Fin 1 → ℝ) (PStar : ℕ → Matrix (Fin 1) (Fin 1) ℝ),
        (∀ t : ℕ,
          IsOneStepOptimal Qx Qu 0 0
            (sys.jacobianAt (sys.trajectory x₀ uStar t))
            (sys.inputMatrixAt (sys.trajectory x₀ uStar t))
            1 (sys.trajectory x₀ uStar t) (uStar t) (PStar t)) ∧
        ¬ ∃ M : ℝ, ∀ t : ℕ, euclidNorm (sys.trajectory x₀ uStar t - 0) ≤ M := by
  intro sys Qx Qu x₀
  have hsys : sys = divergeSys := rfl
  rw [hsys]
  refine ⟨⟨Matrix.PosSemidef.zero, Matrix.PosDef.one⟩,
    isLinearizationStabilizable_divergeSys,
    hasLinearizationErrorBound_divergeSys,
    hasLipschitzDynamics_divergeSys,
    ?_, ?_⟩
  · rw [isSteadyStateAdmissible_iff]
    refine ⟨Set.mem_univ _, ?_, ?_⟩
    · ext i; simp [AffineNonlinearSystem.step_apply, divergeSys]
    · ext i; simp [AffineNonlinearSystem.output_apply, divergeSys]
  · let uStar : ℕ → Fin 1 → ℝ :=
      fun t ↦ (exists_optimal_step_ge_ten (divergeBoundedSeq t).2).choose
    let PStar : ℕ → Matrix (Fin 1) (Fin 1) ℝ :=
      fun t ↦ (exists_optimal_step_ge_ten (divergeBoundedSeq t).2).choose_spec.choose
    refine ⟨uStar, PStar, fun t ↦ ?_, ?_⟩
    · rw [trajectory_divergeBoundedSeq_eq t]
      exact (exists_optimal_step_ge_ten (divergeBoundedSeq t).2).choose_spec.choose_spec.1
    · rintro ⟨M, hM⟩
      obtain ⟨t, ht⟩ := exists_nat_gt (4 * M)
      have hbound := hM t
      rw [sub_zero, trajectory_divergeBoundedSeq_eq t, euclidNorm_fin1] at hbound
      have hlb := divergeBoundedSeq_lb t
      have habs : (divergeBoundedSeq t).1 0 ≤ |(divergeBoundedSeq t).1 0| := le_abs_self _
      linarith

end

end Papers.arxiv_2502_00248
