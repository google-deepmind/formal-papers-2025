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

public import PaperLib.Optimization.Control.Riccati.Basic
public import Papers.arxiv_2502_00248.NormBounds

import PaperLib.Optimization.Control.DiscreteLyapunov.Stein
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Basic
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Pi

/-!
# One-Step-Ahead Predictive Control: Linear Equivalence and Recursive Feasibility

Linear-system properties and recursive feasibility analysis for the one-step-ahead predictive
control scheme: exponential stability under a constant quadratic Lyapunov matrix, equivalence of
the linear one-step objective and minimizers with horizon-one finite-time LQR, exact equilibrium
characterization and Stein-scaling proof of pointwise and recursive feasibility under
equilibrium-offset compatibility, and an explicit counterexample when the nonzero steady-state
offset condition is omitted. All results hold under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_00248.linear_lyapunov_decay_factor`,
  `Papers.arxiv_2502_00248.linear_exponential_stability`, and
  `Papers.arxiv_2502_00248.linear_system_exponential_stability`: contractive decay rate
  $\rho = 1 - \theta / \sqrt{\lambda_{\max}(P)} \in [0, 1)$ and exponential tracking error decay
  under a constant Lyapunov matrix $P \succ 0$ satisfying $\theta < \sqrt{\lambda_{\min}(P)}$.
- `Papers.arxiv_2502_00248.oneStepCost_eq_lqrFiniteCost` and
  `Papers.arxiv_2502_00248.isMinOn_oneStepCost_iff_lqrFiniteCost`: identity of objectives and
  equivalence of minimizers between `oneStepCost` for a linear system at $(\bar{x}_r, \bar{u}_r)$
  and the horizon-one finite-time LQR cost `Matrix.lqrFiniteCost` with stage state weight $P$,
  control weight $Q_u$, and terminal weight $Q_x$.
- `Papers.arxiv_2502_00248.exists_oneStepFeasible_at_equilibrium_iff`,
  `Papers.arxiv_2502_00248.exists_oneStepFeasible_of_isStabilizable_of_offset`,
  `Papers.arxiv_2502_00248.recursive_feasibility`,
  `Papers.arxiv_2502_00248.recursive_feasibility_zero_equilibrium`, and
  `Papers.arxiv_2502_00248.recursive_feasibility_linear`: necessity of the equilibrium-offset
  condition at $x = \bar{x}_r$, Stein Lyapunov scaling proof of pointwise and recursive
  feasibility, and unconditional specializations for $\bar{x}_r = 0$ and linear systems.
- `Papers.arxiv_2502_00248.counterexample_theorem_feasibility`: explicit 1D affine system
  satisfying all standing assumptions and feasibility at $t = 0$ whose one-step optimization
  problem becomes infeasible at $t = 1$ when $\bar{x}_r \neq 0$.

## Source correspondence

- `main.tex:282-284`: `linear_lyapunov_decay_factor`,
  `linear_exponential_stability`, `linear_system_exponential_stability`.
- `main.tex:288-294` (Remark 2, Eq. (4)):
  `oneStepCost_eq_lqrFiniteCost`, `isMinOn_oneStepCost_iff_lqrFiniteCost`.
- `main.tex:311-318`:
  `exists_oneStepFeasible_at_equilibrium_iff`,
  `exists_oneStepFeasible_of_isStabilizable_of_offset`, `recursive_feasibility`,
  `recursive_feasibility_zero_equilibrium`, `recursive_feasibility_linear`,
  `counterexample_theorem_feasibility`.
- `main.tex:416-418`: `hasLinearizationErrorBound_zero_of_linear`.

## Formalization Notes

See `README.md#formalization-notes` for the equilibrium-offset compatibility condition in
recursive feasibility (`main.tex:311-318`) when $\bar{x}_r \neq 0$.
-/

namespace Papers.arxiv_2502_00248

open scoped Matrix

public section

/-! ### Affine Drift Differentiability and Jacobian Lemmas -/

private theorem hasFDerivAt_affine_drift {n : ℕ}
    (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ) (x : Fin n → ℝ) :
    HasFDerivAt (fun y : Fin n → ℝ ↦ A *ᵥ y + d)
      (ContinuousLinearMap.pi fun i ↦
        ∑ j : Fin n, A i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x := by
  let φ : Fin n → (Fin n → ℝ) →L[ℝ] ℝ :=
    fun i ↦ ∑ j : Fin n, A i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j
  have hf_coord : (fun y : Fin n → ℝ ↦ A *ᵥ y + d) =
      fun y i ↦ (∑ j : Fin n, A i j * y j) + d i := by
    ext y i
    simp only [Pi.add_apply, Matrix.mulVec, dotProduct]
  rw [hf_coord]
  refine hasFDerivAt_pi.mpr fun i ↦ ?_
  have hsum : HasFDerivAt (fun y : Fin n → ℝ ↦ ∑ j : Fin n, A i j * y j) (φ i) x := by
    have hraw := HasFDerivAt.sum (u := Finset.univ) fun j _ ↦
      (hasFDerivAt_apply (𝕜 := ℝ) j x).const_mul (A i j)
    have hfun : (∑ j : Fin n, fun y : Fin n → ℝ ↦ A i j * y j) =
        fun y : Fin n → ℝ ↦ ∑ j : Fin n, A i j * y j := by
      ext y
      simp
    rwa [hfun] at hraw
  exact hsum.add_const (d i)

/-- Differentiability of an affine drift map $f(x) = A x + d$ at every state $x \in \mathbb{R}^n$.
-/
theorem differentiableAt_affine {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (hf : sys.f = fun x ↦ A *ᵥ x + d) (x : Fin n → ℝ) :
    DifferentiableAt ℝ sys.f x := by
  rw [hf]
  exact (hasFDerivAt_affine_drift A d x).differentiableAt

/-- Jacobian matrix $A^\dagger = A$ of an affine drift map $f(x) = A x + d$. -/
theorem jacobianAt_affine {n p m : ℕ} (sys : AffineNonlinearSystem n p m)
    (A : Matrix (Fin n) (Fin n) ℝ) (d : Fin n → ℝ)
    (hf : sys.f = fun x ↦ A *ᵥ x + d) (x : Fin n → ℝ) :
    sys.jacobianAt x = A := by
  have hfderiv : HasFDerivAt sys.f
      (ContinuousLinearMap.pi fun i ↦
        ∑ j : Fin n, A i j • ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin n ↦ ℝ) j) x := by
    rw [hf]
    exact hasFDerivAt_affine_drift A d x
  rw [AffineNonlinearSystem.jacobianAt_apply, hfderiv.fderiv]
  ext i k
  rw [LinearMap.toMatrix'_apply]
  simp [Pi.single_apply]

/-- For a system with linear drift $f(x) = A x$, the linearization residual vanishes identically
($\delta = 0$) on every operating region $\mathcal{X}$. -/
theorem hasLinearizationErrorBound_zero_of_linear {n p m : ℕ}
    (sys : AffineNonlinearSystem n p m) (𝒳 : Set (Fin n → ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) (hf : sys.f = fun x ↦ A *ᵥ x) :
    HasLinearizationErrorBound sys 𝒳 0 := by
  have hf0 : sys.f = fun x ↦ A *ᵥ x + 0 := by
    ext x i
    rw [hf, Pi.add_apply, Pi.zero_apply, add_zero]
  rw [hasLinearizationErrorBound_iff]
  refine ⟨le_rfl, fun x _ ↦ differentiableAt_affine sys A 0 hf0 x, fun x _ ↦ ?_⟩
  rw [jacobianAt_affine sys A 0 hf0 x, hf, sub_self, euclidNorm_zero]

/-! ### Exponential Stability under Constant Lyapunov Matrix -/

/-- One-step contraction factor $\rho = 1 - \theta / \sqrt{\lambda_{\max}(P)}$ for a constant
positive definite Lyapunov matrix $P \succ 0$ with $0 < \theta < \sqrt{\lambda_{\min}(P)}$:
$\rho \in [0, 1)$, and the linear descent condition
$V(x^+, r, P) - V(x, r, P) \le -\theta \Vert x - \bar{x}_r \Vert$ implies
$V(x^+, r, P) \le \rho \, V(x, r, P)$. -/
theorem linear_lyapunov_decay_factor {n : ℕ} [NeZero n] (xr : Fin n → ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {θ : ℝ}
    (hθ0 : 0 < θ) (hθP : θ < Real.sqrt (lambdaMin hP)) (x xPlus : Fin n → ℝ) :
    0 ≤ 1 - θ / Real.sqrt (lambdaMax hP) ∧
      1 - θ / Real.sqrt (lambdaMax hP) < 1 ∧
      (lyapunovFun xr P xPlus - lyapunovFun xr P x ≤ -θ * euclidNorm (x - xr) →
        lyapunovFun xr P xPlus ≤
          (1 - θ / Real.sqrt (lambdaMax hP)) * lyapunovFun xr P x) := by
  have hmin_le_max : Real.sqrt (lambdaMin hP) ≤ Real.sqrt (lambdaMax hP) :=
    Real.sqrt_le_sqrt (lambdaMin_le_lambdaMax hP)
  have hmax_pos : 0 < Real.sqrt (lambdaMax hP) :=
    Real.sqrt_pos.mpr (lambdaMax_pos hP)
  have hθ_lt_max : θ < Real.sqrt (lambdaMax hP) := lt_of_lt_of_le hθP hmin_le_max
  have hdiv_pos : 0 < θ / Real.sqrt (lambdaMax hP) := div_pos hθ0 hmax_pos
  have hdiv_lt_one : θ / Real.sqrt (lambdaMax hP) < 1 :=
    (div_lt_one hmax_pos).mpr hθ_lt_max
  refine ⟨by linarith, by linarith, fun hdesc ↦ ?_⟩
  have hV_upper : lyapunovFun xr P x ≤ Real.sqrt (lambdaMax hP) * euclidNorm (x - xr) := by
    rw [lyapunovFun_apply]
    exact quadNorm_le_sqrt_lambdaMax_mul_euclidNorm hP (x - xr)
  have hmul : θ / Real.sqrt (lambdaMax hP) * lyapunovFun xr P x ≤ θ * euclidNorm (x - xr) := by
    calc θ / Real.sqrt (lambdaMax hP) * lyapunovFun xr P x
        ≤ θ / Real.sqrt (lambdaMax hP) *
            (Real.sqrt (lambdaMax hP) * euclidNorm (x - xr)) :=
          mul_le_mul_of_nonneg_left hV_upper (le_of_lt hdiv_pos)
      _ = θ * euclidNorm (x - xr) := by
          field_simp [ne_of_gt hmax_pos]
  linarith

/-- Exponential stability of a discrete-time state sequence satisfying
$V(x(t + 1), r, P) - V(x(t), r, P) \le -\theta \Vert x(t) - \bar{x}_r \Vert$ for a constant
positive definite matrix $P \succ 0$ with $0 < \theta < \sqrt{\lambda_{\min}(P)}$. -/
theorem linear_exponential_stability {n : ℕ} [NeZero n] (xr : Fin n → ℝ)
    {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef) {θ : ℝ}
    (hθ0 : 0 < θ) (hθP : θ < Real.sqrt (lambdaMin hP)) (x : ℕ → Fin n → ℝ)
    (hstep : ∀ t : ℕ,
      lyapunovFun xr P (x (t + 1)) - lyapunovFun xr P (x t) ≤ -θ * euclidNorm (x t - xr))
    (t : ℕ) :
    euclidNorm (x t - xr) ≤
      Real.sqrt (lambdaMax hP / lambdaMin hP) *
        (1 - θ / Real.sqrt (lambdaMax hP)) ^ t * euclidNorm (x 0 - xr) := by
  let ρ : ℝ := 1 - θ / Real.sqrt (lambdaMax hP)
  have hρ0 : 0 ≤ ρ := (linear_lyapunov_decay_factor xr hP hθ0 hθP (x 0) (x 1)).1
  have hV_pow : lyapunovFun xr P (x t) ≤ ρ ^ t * lyapunovFun xr P (x 0) := by
    induction t with
    | zero =>
      simp only [pow_zero, one_mul, le_refl]
    | succ k ih =>
      have hk := (linear_lyapunov_decay_factor xr hP hθ0 hθP (x k) (x (k + 1))).2.2 (hstep k)
      calc lyapunovFun xr P (x (k + 1))
          ≤ ρ * lyapunovFun xr P (x k) := hk
        _ ≤ ρ * (ρ ^ k * lyapunovFun xr P (x 0)) := mul_le_mul_of_nonneg_left ih hρ0
        _ = ρ ^ (k + 1) * lyapunovFun xr P (x 0) := by rw [pow_succ']; ring
  have hmin_pos : 0 < Real.sqrt (lambdaMin hP) := Real.sqrt_pos.mpr (lambdaMin_pos hP)
  have hlow : Real.sqrt (lambdaMin hP) * euclidNorm (x t - xr) ≤ lyapunovFun xr P (x t) := by
    rw [lyapunovFun_apply]
    exact sqrt_lambdaMin_mul_euclidNorm_le_quadNorm hP (x t - xr)
  have hhigh : lyapunovFun xr P (x 0) ≤ Real.sqrt (lambdaMax hP) * euclidNorm (x 0 - xr) := by
    rw [lyapunovFun_apply]
    exact quadNorm_le_sqrt_lambdaMax_mul_euclidNorm hP (x 0 - xr)
  have hcomb : Real.sqrt (lambdaMin hP) * euclidNorm (x t - xr) ≤
      ρ ^ t * (Real.sqrt (lambdaMax hP) * euclidNorm (x 0 - xr)) :=
    le_trans hlow (le_trans hV_pow (mul_le_mul_of_nonneg_left hhigh (pow_nonneg hρ0 t)))
  have hdiv : euclidNorm (x t - xr) ≤
      (Real.sqrt (lambdaMax hP) / Real.sqrt (lambdaMin hP)) * ρ ^ t * euclidNorm (x 0 - xr) := by
    rw [← le_div_iff₀' hmin_pos] at hcomb
    calc euclidNorm (x t - xr)
        ≤ ρ ^ t * (Real.sqrt (lambdaMax hP) * euclidNorm (x 0 - xr)) /
            Real.sqrt (lambdaMin hP) := hcomb
      _ = (Real.sqrt (lambdaMax hP) / Real.sqrt (lambdaMin hP)) *
            ρ ^ t * euclidNorm (x 0 - xr) := by ring
  rwa [← Real.sqrt_div (le_of_lt (lambdaMax_pos hP)) (lambdaMin hP)] at hdiv

/-- Exponential stability of a linear `AffineNonlinearSystem` $x(t + 1) = A x(t) + B u(t)$ whose
control sequence satisfies the one-step predictive constraint `IsOneStepFeasible` with a constant
positive definite matrix $P \succ 0$ satisfying $0 < \theta < \sqrt{\lambda_{\min}(P)}$. -/
theorem linear_system_exponential_stability {n p m : ℕ} [NeZero n]
    (sys : AffineNonlinearSystem n p m)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (hf : sys.f = fun x ↦ A *ᵥ x) (hg : sys.g = fun _ ↦ B)
    (xr : Fin n → ℝ) {P : Matrix (Fin n) (Fin n) ℝ} (hP : P.PosDef)
    {θ : ℝ} (hθ0 : 0 < θ) (hθP : θ < Real.sqrt (lambdaMin hP))
    (x₀ : Fin n → ℝ) (u : ℕ → Fin p → ℝ)
    (hfeas : ∀ t : ℕ,
      IsOneStepFeasible
        (sys.jacobianAt (sys.trajectory x₀ u t))
        (sys.inputMatrixAt (sys.trajectory x₀ u t))
        xr θ (sys.trajectory x₀ u t) (u t) P)
    (t : ℕ) :
    euclidNorm (sys.trajectory x₀ u t - xr) ≤
      Real.sqrt (lambdaMax hP / lambdaMin hP) *
        (1 - θ / Real.sqrt (lambdaMax hP)) ^ t * euclidNorm (x₀ - xr) := by
  have hf0 : sys.f = fun x ↦ A *ᵥ x + 0 := by
    ext x i
    rw [hf, Pi.add_apply, Pi.zero_apply, add_zero]
  have hstep : ∀ k : ℕ,
      lyapunovFun xr P (sys.trajectory x₀ u (k + 1)) -
        lyapunovFun xr P (sys.trajectory x₀ u k) ≤
        -θ * euclidNorm (sys.trajectory x₀ u k - xr) := by
    intro k
    have hk := (isOneStepFeasible_iff _ _ _ _ _ _ _).mp (hfeas k) |>.2
    rw [jacobianAt_affine sys A 0 hf0 (sys.trajectory x₀ u k),
      AffineNonlinearSystem.inputMatrixAt_apply, hg] at hk
    rw [AffineNonlinearSystem.trajectory_succ, AffineNonlinearSystem.step_apply, hf, hg]
    exact hk
  simpa only [AffineNonlinearSystem.trajectory_zero] using
    linear_exponential_stability xr hP hθ0 hθP (sys.trajectory x₀ u) hstep t

/-! ### Equivalence with Horizon-One Finite-Time LQR -/

/-- For a linear system with steady-state equilibrium $A \bar{x}_r + B \bar{u}_r = \bar{x}_r$ and
weighting matrices $Q_x \succeq 0$, $Q_u \succ 0$, $P \succ 0$, the one-step predictive cost
equals the horizon-one finite-time LQR cost `Matrix.lqrFiniteCost` in error coordinates with stage
state weight $R_x = P$, input weight $R_u = Q_u$, and terminal state weight $R_f = Q_x$. -/
theorem oneStepCost_eq_lqrFiniteCost {n p : ℕ}
    {Qx : Matrix (Fin n) (Fin n) ℝ} {Qu : Matrix (Fin p) (Fin p) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ}
    (hQx : Qx.PosSemidef) (hQu : Qu.PosDef) (hP : P.PosDef)
    (xr : Fin n → ℝ) (ur : Fin p → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (heq : A *ᵥ xr + B *ᵥ ur = xr)
    (x : Fin n → ℝ) (u : Fin p → ℝ) :
    oneStepCost Qx Qu xr ur A B x u P =
      Matrix.lqrFiniteCost A B P Qu Qx 1 (x - xr) (fun _ ↦ u - ur) := by
  have h1 : 0 ≤ (A *ᵥ x + B *ᵥ u - xr) ⬝ᵥ (Qx *ᵥ (A *ᵥ x + B *ᵥ u - xr)) := by
    simpa only [star_trivial] using hQx.dotProduct_mulVec_nonneg (A *ᵥ x + B *ᵥ u - xr)
  have h2 : 0 ≤ (u - ur) ⬝ᵥ (Qu *ᵥ (u - ur)) := by
    simpa only [star_trivial] using hQu.posSemidef.dotProduct_mulVec_nonneg (u - ur)
  have h3 : 0 ≤ (x - xr) ⬝ᵥ (P *ᵥ (x - xr)) := by
    simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg (x - xr)
  have hstep_err : A *ᵥ (x - xr) + B *ᵥ (u - ur) = A *ᵥ x + B *ᵥ u - xr := by
    calc A *ᵥ (x - xr) + B *ᵥ (u - ur)
        = A *ᵥ x + B *ᵥ u - (A *ᵥ xr + B *ᵥ ur) := by
            rw [Matrix.mulVec_sub, Matrix.mulVec_sub]
            abel
      _ = A *ᵥ x + B *ᵥ u - xr := by rw [heq]
  rw [oneStepCost_apply, lyapunovFun_apply, quadNorm_sq, quadNorm_sq, quadNorm_sq,
    abs_of_nonneg h1, abs_of_nonneg h2, abs_of_nonneg h3,
    Matrix.lqrFiniteCost_succ, Finset.range_zero, Finset.sum_empty, zero_add,
    Matrix.controlTrajectory_zero, Matrix.controlTrajectory_succ,
    Matrix.controlTrajectory_zero, hstep_err]
  ring

/-- Equivalence of control minimizers for `oneStepCost` (at fixed $P \succ 0$) and the horizon-one
finite-time LQR objective `Matrix.lqrFiniteCost` with $R_x = P$, $R_u = Q_u$, and $R_f = Q_x$. -/
theorem isMinOn_oneStepCost_iff_lqrFiniteCost {n p : ℕ}
    {Qx : Matrix (Fin n) (Fin n) ℝ} {Qu : Matrix (Fin p) (Fin p) ℝ}
    {P : Matrix (Fin n) (Fin n) ℝ}
    (hQx : Qx.PosSemidef) (hQu : Qu.PosDef) (hP : P.PosDef)
    (xr : Fin n → ℝ) (ur : Fin p → ℝ)
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (heq : A *ᵥ xr + B *ᵥ ur = xr)
    (x : Fin n → ℝ) (S : Set (Fin p → ℝ)) (uStar : Fin p → ℝ) :
    IsMinOn (fun u ↦ oneStepCost Qx Qu xr ur A B x u P) S uStar ↔
      IsMinOn (fun u ↦ Matrix.lqrFiniteCost A B P Qu Qx 1 (x - xr) (fun _ ↦ u - ur)) S uStar := by
  have hfun : (fun u ↦ oneStepCost Qx Qu xr ur A B x u P) =
      fun u ↦ Matrix.lqrFiniteCost A B P Qu Qx 1 (x - xr) (fun _ ↦ u - ur) := by
    ext u
    exact oneStepCost_eq_lqrFiniteCost hQx hQu hP xr ur A B heq x u
  rw [hfun]

/-! ### Pointwise and Recursive Feasibility -/

/-- Exact characterization of feasibility at the steady-state target $x = \bar{x}_r$: the
one-step-ahead predictive control constraints are feasible at $\bar{x}_r$ if and only if
$\bar{x}_r$ satisfies the linearized equilibrium-offset relation
$\exists u_0 \in \mathbb{R}^p,\, A \bar{x}_r + B u_0 = \bar{x}_r$. -/
theorem exists_oneStepFeasible_at_equilibrium_iff {n p : ℕ} [NeZero n]
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (xr : Fin n → ℝ) (θ : ℝ) :
    (∃ (u : Fin p → ℝ) (P : Matrix (Fin n) (Fin n) ℝ),
      IsOneStepFeasible A B xr θ xr u P) ↔
      ∃ u₀ : Fin p → ℝ, A *ᵥ xr + B *ᵥ u₀ = xr := by
  constructor
  · rintro ⟨u, P, hfeas⟩
    obtain ⟨hP, hdesc⟩ := (isOneStepFeasible_iff A B xr θ xr u P).mp hfeas
    rw [lyapunovFun_self, sub_zero, sub_self, euclidNorm_zero, mul_zero] at hdesc
    have hzero : lyapunovFun xr P (A *ᵥ xr + B *ᵥ u) = 0 :=
      le_antisymm hdesc (lyapunovFun_nonneg xr P _)
    exact ⟨u, (lyapunovFun_eq_zero_iff_of_posDef xr hP _).mp hzero⟩
  · rintro ⟨u₀, hu₀⟩
    refine ⟨u₀, (1 : Matrix (Fin n) (Fin n) ℝ), ?_⟩
    rw [isOneStepFeasible_iff]
    refine ⟨Matrix.PosDef.one, ?_⟩
    rw [hu₀, lyapunovFun_self, sub_self, sub_self, euclidNorm_zero, mul_zero]

/-- Pointwise feasibility of the one-step-ahead predictive control constraints whenever $(A, B)$
is stabilizable and the equilibrium state $\bar{x}_r$ admits an affine offset input $u_0$ with
$A \bar{x}_r + B u_0 = \bar{x}_r$. -/
theorem exists_oneStepFeasible_of_isStabilizable_of_offset {n p : ℕ} [NeZero n]
    {A : Matrix (Fin n) (Fin n) ℝ} {B : Matrix (Fin n) (Fin p) ℝ}
    (hstab : Matrix.IsStabilizable A B) {xr : Fin n → ℝ}
    (hoff : ∃ u₀ : Fin p → ℝ, A *ᵥ xr + B *ᵥ u₀ = xr)
    (θ : ℝ) (x : Fin n → ℝ) :
    ∃ (u : Fin p → ℝ) (P : Matrix (Fin n) (Fin n) ℝ),
      IsOneStepFeasible A B xr θ x u P := by
  obtain ⟨u₀, hu₀⟩ := hoff
  obtain ⟨K, hK⟩ := Matrix.isStabilizable_iff.mp hstab
  let Acl : Matrix (Fin n) (Fin n) ℝ := A - B * K
  obtain ⟨P₀, ⟨hstein, hP₀⟩, _⟩ :=
    (Matrix.isSchurStable_iff_forall_posDef_existsUnique_steinLinearMap.mp hK)
      (1 : Matrix (Fin n) (Fin n) ℝ) Matrix.PosDef.one
  let c : ℝ := max 1 (2 * |θ| * Real.sqrt (lambdaMax hP₀))
  have hc1 : 1 ≤ c := le_max_left _ _
  have hc_pos : 0 < c := lt_of_lt_of_le zero_lt_one hc1
  have hc_θ : 2 * |θ| * Real.sqrt (lambdaMax hP₀) ≤ c := le_max_right _ _
  let u : Fin p → ℝ := u₀ - K *ᵥ (x - xr)
  let P : Matrix (Fin n) (Fin n) ℝ := (c ^ 2) • P₀
  refine ⟨u, P, ?_⟩
  rw [isOneStepFeasible_iff]
  have hP : P.PosDef := hP₀.smul (sq_pos_of_pos hc_pos)
  refine ⟨hP, ?_⟩
  let z : Fin n → ℝ := x - xr
  have hstep_z : A *ᵥ x + B *ᵥ u - xr = Acl *ᵥ z := by
    have hmul : B *ᵥ (K *ᵥ z) = (B * K) *ᵥ z := Matrix.mulVec_mulVec z B K
    calc A *ᵥ x + B *ᵥ (u₀ - K *ᵥ z) - xr
        = A *ᵥ (x - xr) + (A *ᵥ xr + B *ᵥ u₀) - B *ᵥ (K *ᵥ z) - xr := by
            rw [Matrix.mulVec_sub B u₀ (K *ᵥ z), Matrix.mulVec_sub A x xr]
            abel
      _ = A *ᵥ z + xr - (B * K) *ᵥ z - xr := by rw [hu₀, hmul]
      _ = (A - B * K) *ᵥ z := by
            rw [Matrix.sub_mulVec]
            abel
  have hP₀_z : 0 ≤ z ⬝ᵥ (P₀ *ᵥ z) := by
    simpa only [star_trivial] using hP₀.posSemidef.dotProduct_mulVec_nonneg z
  have hP₀_Az : 0 ≤ (Acl *ᵥ z) ⬝ᵥ (P₀ *ᵥ (Acl *ᵥ z)) := by
    simpa only [star_trivial] using hP₀.posSemidef.dotProduct_mulVec_nonneg (Acl *ᵥ z)
  have hdiff_sq : quadNorm P₀ z ^ 2 - quadNorm P₀ (Acl *ᵥ z) ^ 2 = euclidNorm z ^ 2 := by
    rw [quadNorm_sq, quadNorm_sq, abs_of_nonneg hP₀_z, abs_of_nonneg hP₀_Az,
      Matrix.dotProduct_steinLinearMap_mulVec, hstein, Matrix.one_mulVec,
      euclidNorm_sq_eq_dotProduct]
  have hq0 : 0 ≤ quadNorm P₀ z := quadNorm_nonneg P₀ z
  have hqA : 0 ≤ quadNorm P₀ (Acl *ᵥ z) := quadNorm_nonneg P₀ (Acl *ᵥ z)
  have ha_nonpos : quadNorm P₀ (Acl *ᵥ z) - quadNorm P₀ z ≤ 0 := by
    nlinarith [sq_nonneg (euclidNorm z)]
  have hb_upper : quadNorm P₀ (Acl *ᵥ z) + quadNorm P₀ z ≤
      2 * Real.sqrt (lambdaMax hP₀) * euclidNorm z := by
    have hmax := quadNorm_le_sqrt_lambdaMax_mul_euclidNorm hP₀ z
    linarith
  have hbase_decay :
      2 * Real.sqrt (lambdaMax hP₀) * (quadNorm P₀ (Acl *ᵥ z) - quadNorm P₀ z) ≤
        -euclidNorm z := by
    by_cases hz : z = 0
    · rw [hz, Matrix.mulVec_zero, quadNorm_zero, sub_self, mul_zero, euclidNorm_zero, neg_zero]
    · have hnorm_pos : 0 < euclidNorm z :=
        lt_of_le_of_ne (euclidNorm_nonneg z) (Ne.symm ((euclidNorm_eq_zero_iff z).not.mpr hz))
      have hprod :
          (quadNorm P₀ (Acl *ᵥ z) - quadNorm P₀ z) *
              (2 * Real.sqrt (lambdaMax hP₀) * euclidNorm z) ≤ -(euclidNorm z ^ 2) := by
        calc (quadNorm P₀ (Acl *ᵥ z) - quadNorm P₀ z) *
                (2 * Real.sqrt (lambdaMax hP₀) * euclidNorm z)
            ≤ (quadNorm P₀ (Acl *ᵥ z) - quadNorm P₀ z) *
                (quadNorm P₀ (Acl *ᵥ z) + quadNorm P₀ z) :=
              mul_le_mul_of_nonpos_left hb_upper ha_nonpos
          _ = -(euclidNorm z ^ 2) := by linarith
      nlinarith
  have hscale : ∀ w : Fin n → ℝ, quadNorm P w = c * quadNorm P₀ w := by
    intro w
    rw [quadNorm_smul_matrix (sq_nonneg c), Real.sqrt_sq (le_of_lt hc_pos)]
  rw [lyapunovFun_apply, lyapunovFun_apply, hstep_z, hscale (Acl *ᵥ z), hscale z]
  have habs_θ : -|θ| * euclidNorm z ≤ -θ * euclidNorm z := by
    nlinarith [le_abs_self θ, euclidNorm_nonneg z]
  calc c * quadNorm P₀ (Acl *ᵥ z) - c * quadNorm P₀ z
      = c * (quadNorm P₀ (Acl *ᵥ z) - quadNorm P₀ z) := by ring
    _ ≤ (2 * |θ| * Real.sqrt (lambdaMax hP₀)) *
          (quadNorm P₀ (Acl *ᵥ z) - quadNorm P₀ z) :=
        mul_le_mul_of_nonpos_right hc_θ ha_nonpos
    _ = |θ| * (2 * Real.sqrt (lambdaMax hP₀) *
          (quadNorm P₀ (Acl *ᵥ z) - quadNorm P₀ z)) := by ring
    _ ≤ |θ| * (-euclidNorm z) := mul_le_mul_of_nonneg_left hbase_decay (abs_nonneg θ)
    _ = -|θ| * euclidNorm z := by ring
    _ ≤ -θ * euclidNorm z := habs_θ

/-- Recursive feasibility of the one-step-ahead predictive control problem along any trajectory in
$\mathcal{X}$ when $(A^\dagger, B^\dagger)$ is stabilizable on $\mathcal{X}$ and $\bar{x}_r$
satisfies the linearized offset compatibility
$\exists u_0,\, A^\dagger \bar{x}_r + B^\dagger u_0 = \bar{x}_r$ throughout $\mathcal{X}$. -/
theorem recursive_feasibility {n p m : ℕ} [NeZero n]
    (sys : AffineNonlinearSystem n p m) (𝒳 : Set (Fin n → ℝ))
    (hstab : IsLinearizationStabilizable sys 𝒳)
    (xr : Fin n → ℝ)
    (hoff : ∀ x ∈ 𝒳, ∃ u₀ : Fin p → ℝ, sys.jacobianAt x *ᵥ xr + sys.inputMatrixAt x *ᵥ u₀ = xr)
    (θ : ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin p → ℝ)
    (htraj : ∀ t : ℕ, sys.trajectory x₀ u t ∈ 𝒳) (t : ℕ) :
    ∃ (u_t : Fin p → ℝ) (P_t : Matrix (Fin n) (Fin n) ℝ),
      IsOneStepFeasible
        (sys.jacobianAt (sys.trajectory x₀ u t))
        (sys.inputMatrixAt (sys.trajectory x₀ u t))
        xr θ (sys.trajectory x₀ u t) u_t P_t := by
  have hxt : sys.trajectory x₀ u t ∈ 𝒳 := htraj t
  exact exists_oneStepFeasible_of_isStabilizable_of_offset
    (((isLinearizationStabilizable_iff sys 𝒳).mp hstab _ hxt).2)
    (hoff _ hxt) θ (sys.trajectory x₀ u t)

/-- Recursive feasibility at the origin equilibrium $\bar{x}_r = 0$ without any additional offset
hypothesis. -/
theorem recursive_feasibility_zero_equilibrium {n p m : ℕ} [NeZero n]
    (sys : AffineNonlinearSystem n p m) (𝒳 : Set (Fin n → ℝ))
    (hstab : IsLinearizationStabilizable sys 𝒳)
    (xr : Fin n → ℝ) (hxr : xr = 0)
    (θ : ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin p → ℝ)
    (htraj : ∀ t : ℕ, sys.trajectory x₀ u t ∈ 𝒳) (t : ℕ) :
    ∃ (u_t : Fin p → ℝ) (P_t : Matrix (Fin n) (Fin n) ℝ),
      IsOneStepFeasible
        (sys.jacobianAt (sys.trajectory x₀ u t))
        (sys.inputMatrixAt (sys.trajectory x₀ u t))
        xr θ (sys.trajectory x₀ u t) u_t P_t := by
  refine recursive_feasibility sys 𝒳 hstab xr (fun x _ ↦ ⟨0, ?_⟩) θ x₀ u htraj t
  rw [hxr, Matrix.mulVec_zero, Matrix.mulVec_zero, add_zero]

/-- Recursive feasibility for linear systems $f(x) = A x$, $g(x) = B$ at any steady-state
admissible reference $(\bar{x}_r, \bar{u}_r)$. -/
theorem recursive_feasibility_linear {n p m : ℕ} [NeZero n]
    (sys : AffineNonlinearSystem n p m) (𝒳 : Set (Fin n → ℝ))
    (A : Matrix (Fin n) (Fin n) ℝ) (B : Matrix (Fin n) (Fin p) ℝ)
    (hf : sys.f = fun x ↦ A *ᵥ x) (hg : sys.g = fun _ ↦ B)
    (hstab : IsLinearizationStabilizable sys 𝒳)
    (r : Fin m → ℝ) (xr : Fin n → ℝ) (ur : Fin p → ℝ)
    (hadm : IsSteadyStateAdmissible sys 𝒳 r xr ur)
    (θ : ℝ) (x₀ : Fin n → ℝ) (u : ℕ → Fin p → ℝ)
    (htraj : ∀ t : ℕ, sys.trajectory x₀ u t ∈ 𝒳) (t : ℕ) :
    ∃ (u_t : Fin p → ℝ) (P_t : Matrix (Fin n) (Fin n) ℝ),
      IsOneStepFeasible
        (sys.jacobianAt (sys.trajectory x₀ u t))
        (sys.inputMatrixAt (sys.trajectory x₀ u t))
        xr θ (sys.trajectory x₀ u t) u_t P_t := by
  have hf0 : sys.f = fun x ↦ A *ᵥ x + 0 := by
    ext x i
    rw [hf, Pi.add_apply, Pi.zero_apply, add_zero]
  have hstep_xr : A *ᵥ xr + B *ᵥ ur = xr := by
    have h := ((isSteadyStateAdmissible_iff sys 𝒳 r xr ur).mp hadm).2.1
    rwa [AffineNonlinearSystem.step_apply, hf, hg] at h
  refine recursive_feasibility sys 𝒳 hstab xr (fun x _ ↦ ⟨ur, ?_⟩) θ x₀ u htraj t
  rw [jacobianAt_affine sys A 0 hf0 x, AffineNonlinearSystem.inputMatrixAt_apply, hg, hstep_xr]

/-! ### Counterexample to Unconditional Recursive Feasibility for Nonzero Equilibria -/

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

/-- Concrete 1D affine system $x(t + 1) = \tfrac{1}{2} x(t) + 1$ with $g(x) = 0$, operating region
$\mathcal{X} = \mathbb{R}$, steady-state equilibrium $\bar{x}_r = 2$, $\bar{u}_r = 0$,
$\theta = 1$, and initial state $x(0) = -2$: all standing assumptions and $t = 0$ feasibility
hold, yet at $t = 1$ the trajectory reaches $x(1) = 0$ where the one-step optimization problem
is infeasible. -/
theorem counterexample_theorem_feasibility :
    let sys : AffineNonlinearSystem 1 1 1 :=
      { f := fun x ↦ (1 / 2 : ℝ) • x + 1
        g := fun _ ↦ 0
        h := fun x _ ↦ x }
    let r : Fin 1 → ℝ := fun _ ↦ 2
    let xr : Fin 1 → ℝ := fun _ ↦ 2
    let ur : Fin 1 → ℝ := 0
    let x₀ : Fin 1 → ℝ := fun _ ↦ -2
    IsLinearizationStabilizable sys Set.univ ∧
      HasLinearizationErrorBound sys Set.univ 1 ∧
      HasLipschitzDynamics sys Set.univ (1 / 2) 0 ∧
      IsSteadyStateAdmissible sys Set.univ r xr ur ∧
      (∃ u₀ P₀,
        IsOneStepFeasible (sys.jacobianAt x₀) (sys.inputMatrixAt x₀) xr 1 x₀ u₀ P₀) ∧
      ∀ u : ℕ → Fin 1 → ℝ,
        ¬ ∃ u₁ P₁,
          IsOneStepFeasible
            (sys.jacobianAt (sys.trajectory x₀ u 1))
            (sys.inputMatrixAt (sys.trajectory x₀ u 1))
            xr 1 (sys.trajectory x₀ u 1) u₁ P₁ := by
  dsimp only
  let sys : AffineNonlinearSystem 1 1 1 :=
    { f := fun x ↦ (1 / 2 : ℝ) • x + 1
      g := fun _ ↦ 0
      h := fun x _ ↦ x }
  have hf_aff : sys.f = fun x ↦ ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ x + 1 := by
    ext x i
    simp [sys, Matrix.smul_mulVec, Matrix.one_mulVec]
  have hjac : ∀ x : Fin 1 → ℝ, sys.jacobianAt x = (1 / 2 : ℝ) • 1 :=
    jacobianAt_affine sys ((1 / 2 : ℝ) • 1) 1 hf_aff
  have hdiff : ∀ x : Fin 1 → ℝ, DifferentiableAt ℝ sys.f x :=
    differentiableAt_affine sys ((1 / 2 : ℝ) • 1) 1 hf_aff
  refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
  · rw [isLinearizationStabilizable_iff]
    intro x _
    refine ⟨hdiff x, ?_⟩
    rw [hjac x]
    exact (Matrix.isSchurStable_smul_one (by norm_num : |(1 / 2 : ℝ)| < 1)).isStabilizable _
  · rw [hasLinearizationErrorBound_iff]
    refine ⟨by norm_num, fun x _ ↦ hdiff x, fun x _ ↦ ?_⟩
    rw [hjac x, euclidNorm_fin1]
    simp [Matrix.smul_mulVec, Matrix.one_mulVec]
  · rw [hasLipschitzDynamics_iff]
    refine ⟨by norm_num, by norm_num, fun x₁ _ x₂ _ ↦ ?_, fun x₁ _ x₂ _ ↦ ?_⟩
    · have hsub : sys.f x₁ - sys.f x₂ = (1 / 2 : ℝ) • (x₁ - x₂) := by
        ext i
        simp only [sys, Pi.sub_apply, Pi.add_apply, Pi.smul_apply, smul_eq_mul]
        ring
      rw [hsub, euclidNorm_smul]
      norm_num
    · simp [matrixOpNorm_apply]
  · rw [isSteadyStateAdmissible_iff]
    refine ⟨Set.mem_univ _, ?_, ?_⟩
    · ext i
      simp only [AffineNonlinearSystem.step_apply, Matrix.zero_mulVec,
        Pi.add_apply, Pi.smul_apply, Pi.one_apply, smul_eq_mul]
      norm_num
    · ext i
      simp [AffineNonlinearSystem.output_apply]
  · refine ⟨0, (16 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ), ?_⟩
    rw [isOneStepFeasible_iff, hjac, AffineNonlinearSystem.inputMatrixAt_apply]
    refine ⟨Matrix.PosDef.one.smul (by norm_num : (0 : ℝ) < 16), ?_⟩
    rw [lyapunovFun_apply, lyapunovFun_apply,
      quadNorm_smul_one_fin1 (by norm_num : (0 : ℝ) ≤ 16),
      quadNorm_smul_one_fin1 (by norm_num : (0 : ℝ) ≤ 16), euclidNorm_fin1]
    have hsqrt16 : Real.sqrt 16 = 4 := by
      rw [show (16 : ℝ) = 4 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    simp only [Matrix.smul_mulVec, Matrix.one_mulVec, Matrix.zero_mulVec, add_zero,
      Pi.sub_apply, Pi.smul_apply, smul_eq_mul, hsqrt16]
    norm_num
  · intro u ⟨u₁, P₁, hfeas₁⟩
    have hx₁ : sys.trajectory (fun _ ↦ -2) u 1 = 0 := by
      ext i
      simp only [AffineNonlinearSystem.trajectory_succ, AffineNonlinearSystem.trajectory_zero,
        AffineNonlinearSystem.step_apply, sys, Matrix.zero_mulVec, add_zero, Pi.add_apply,
        Pi.smul_apply, Pi.one_apply, Pi.zero_apply, smul_eq_mul]
      norm_num
    rw [hx₁, isOneStepFeasible_iff, hjac 0, AffineNonlinearSystem.inputMatrixAt_apply] at hfeas₁
    have hstep0 : ((1 / 2 : ℝ) • (1 : Matrix (Fin 1) (Fin 1) ℝ)) *ᵥ (0 : Fin 1 → ℝ) +
        (0 : Matrix (Fin 1) (Fin 1) ℝ) *ᵥ u₁ = 0 := by
      simp
    have hcontra := hfeas₁.2
    rw [hstep0, sub_self, euclidNorm_fin1] at hcontra
    simp only [Pi.sub_apply, Pi.zero_apply] at hcontra
    norm_num at hcontra

end

end Papers.arxiv_2502_00248
