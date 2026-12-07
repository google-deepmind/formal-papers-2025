module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Anant A. Joshi, Saviz Mowlavi, Mouhacine
   Benosman, "A Dual Ensemble Kalman Filter Approach to Robust Control of Nonlinear Systems: An
   Application to Partial Differential Equations", arXiv:2508.21684,
   https://arxiv.org/abs/2508.21684v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2508_21684.Helpers

import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Prod
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Normed.Algebra.MatrixExponential
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Linear-Quadratic Optimal Control, Riccati Equations, and Closed-Loop Stability

Formalization of Section II-A (finite-horizon LQR completion of squares for the differential
Riccati equation, continuous algebraic Riccati equation quadratic dissipation, Hurwitz stability of
the CARE closed-loop matrix under observability, and exponential/asymptotic convergence of the
undisturbed LQR closed-loop system) of:
Anant A. Joshi, Saviz Mowlavi, and Mouhacine Benosman, *A Dual Ensemble Kalman Filter Approach to
Robust Control of Nonlinear Systems: An Application to Partial Differential Equations*,
`arXiv:2508.21684`.

## Main declarations

- Finite-horizon LQR and differential Riccati completion of squares:
  `hasDerivAt_dre_quadForm`, `dre_finiteHorizon_identity`,
  `dre_finiteHorizon_completion_of_squares`.
- Continuous algebraic Riccati equation (CARE) quadratic dissipation:
  `care_closedLoop_quadForm_eq`, `care_closedLoop_quadForm_nonpos`,
  `hasDerivAt_linearQuadraticLyapunov`, `undisturbed_lqr_lyapunov_nonincreasing`.
- Closed-loop Hurwitz and asymptotic stability (`main.tex:209`):
  `isHurwitzStable_careClosedLoop`, `undisturbed_lqr_asymptotic_stability`.

## Source correspondence

Corresponds to `main.tex` (`arXiv:2508.21684v1`, Section II-A,
lines 180–213):
- Eq. (3) (`main.tex:186-205`): `hasDerivAt_dre_quadForm`,
  `dre_finiteHorizon_identity`, `dre_finiteHorizon_completion_of_squares`.
- CARE closed-loop stability and Lyapunov dissipation (`main.tex:205-213`):
  `care_closedLoop_quadForm_eq`, `care_closedLoop_quadForm_nonpos`,
  `hasDerivAt_linearQuadraticLyapunov`, `undisturbed_lqr_lyapunov_nonincreasing`,
  `isHurwitzStable_careClosedLoop`, `undisturbed_lqr_asymptotic_stability`.

## Formalization notes

See `Papers/arxiv_2508_21684/README.md` (`## Formalization Notes`, Notes 4 and 5) and
`Papers/arxiv_2508_21684/Counterexamples.lean` regarding the factor-of-2 terminal condition
`P T = 2 • G` in Eq. (3) (captured in full generality by `dre_finiteHorizon_identity`)
and the sign in the undisturbed quadratic Lyapunov derivative (`main.tex:213`).
-/

public section

open Filter MeasureTheory Set
open scoped Matrix Topology

namespace Papers.arxiv_2508_21684

/-! ### 1. Finite-Horizon LQR and Differential Riccati Equations -/

section FiniteHorizonLQR

variable {n m n₁ : Type*}

/-- Along a trajectory `x'(t) = A x(t) + B u(t)` and symmetric differential Riccati solution
`-P'(t) = careResidual A B R⁻¹ Q (P t)`, the time derivative of `(1/2) x(t)ᵀ P(t) x(t)` equals
`(1/2) (u(t) + K(t) x(t))ᵀ R (u(t) + K(t) x(t)) - (1/2) (x(t)ᵀ Q x(t) + u(t)ᵀ R u(t))`
(Eq. (3), `main.tex:187-205`). -/
theorem hasDerivAt_dre_quadForm [Fintype n] [Fintype m] [DecidableEq m]
    (A : Matrix n n ℝ) (B : Matrix n m ℝ) (Q : Matrix n n ℝ)
    {R : Matrix m m ℝ} (hR : R.PosDef)
    {P : ℝ → Matrix n n ℝ} {x : ℝ → n → ℝ} {u : ℝ → m → ℝ} {t : ℝ}
    (hPsymm : (P t).IsSymm)
    (hPderiv : HasDerivAt P (-Matrix.careResidual A B R⁻¹ Q (P t)) t)
    (hx : HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t) :
    HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * (x τ ⬝ᵥ (P τ *ᵥ x τ)))
      ((1 / 2 : ℝ) * ((u t + Matrix.careGain B R (P t) *ᵥ x t) ⬝ᵥ
          (R *ᵥ (u t + Matrix.careGain B R (P t) *ᵥ x t))) -
        (1 / 2 : ℝ) * (x t ⬝ᵥ (Q *ᵥ x t) + u t ⬝ᵥ (R *ᵥ u t))) t := by
  have hPmul : HasDerivAt (fun τ ↦ P τ *ᵥ x τ)
      ((-Matrix.careResidual A B R⁻¹ Q (P t)) *ᵥ x t + P t *ᵥ (A *ᵥ x t + B *ᵥ u t)) t := by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    simpa only [Matrix.mulVec, dotProduct, Pi.mul_apply, Pi.add_apply, Matrix.add_apply,
      Finset.sum_add_distrib] using HasDerivAt.fun_sum fun (j : n) (_ : j ∈ Finset.univ) ↦
        ((hasDerivAt_pi.mp (hasDerivAt_pi.mp hPderiv i) j).mul (hasDerivAt_pi.mp hx j))
  refine ((hasDerivAt_dotProduct hx hPmul).const_mul (1 / 2 : ℝ)).congr_deriv ?_
  have hq_eq := (hasDerivAt_dotProduct hx (hasDerivAt_const_mulVec (P t) hx)).unique
    (Matrix.hasDerivAt_quadForm_of_hasDerivAt_trajectory A B Q hPsymm hR hx)
  rw [Matrix.neg_mulVec, dotProduct_add, dotProduct_neg]
  linarith

/-- General finite-horizon `[0, T]` LQR completion-of-squares identity for an arbitrary terminal
matrix `P_T` (Eq. (3), `main.tex:187, 203`):
`lqrFiniteHorizonCost C R G T x u` equals
`(1/2) x(0)ᵀ P(0) x(0) + x(T)ᵀ (G - (1/2) P(T)) x(T) + (1/2) ∫₀ᵀ ‖u(t) + K(t) x(t)‖_R² dt`. -/
theorem dre_finiteHorizon_identity [Fintype n] [Fintype m] [Fintype n₁]
    [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix n₁ n ℝ}
    {R : Matrix m m ℝ} {G P_T : Matrix n n ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hR : R.PosDef)
    {P : ℝ → Matrix n n ℝ} (hDRE : IsDifferentialRiccatiSolution A B (Cᵀ * C) R P_T T P)
    {x : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    (hx : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t)
    (hint_run : IntervalIntegrable (fun t ↦ lqrRunningCost C R (x t) (u t)) volume 0 T)
    (hint_res : IntervalIntegrable
      (fun t ↦ (u t + Matrix.careGain B R (P t) *ᵥ x t) ⬝ᵥ
        (R *ᵥ (u t + Matrix.careGain B R (P t) *ᵥ x t))) volume 0 T) :
    lqrFiniteHorizonCost C R G T x u =
      (1 / 2 : ℝ) * (x 0 ⬝ᵥ (P 0 *ᵥ x 0)) +
        x T ⬝ᵥ ((G - (1 / 2 : ℝ) • P T) *ᵥ x T) +
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T,
          (u t + Matrix.careGain B R (P t) *ᵥ x t) ⬝ᵥ
            (R *ᵥ (u t + Matrix.careGain B R (P t) *ᵥ x t)) := by
  rw [isDifferentialRiccatiSolution_iff] at hDRE
  have hderiv : ∀ t ∈ Set.Icc (0 : ℝ) T,
      HasDerivAt (fun τ ↦ (1 / 2 : ℝ) * (x τ ⬝ᵥ (P τ *ᵥ x τ)))
        ((1 / 2 : ℝ) * ((u t + Matrix.careGain B R (P t) *ᵥ x t) ⬝ᵥ
            (R *ᵥ (u t + Matrix.careGain B R (P t) *ᵥ x t))) -
          (1 / 2 : ℝ) * lqrRunningCost C R (x t) (u t)) t := by
    intro t ht
    obtain ⟨hPsymm, hPderiv⟩ := hDRE.1 t ht
    refine (hasDerivAt_dre_quadForm A B (Cᵀ * C) hR hPsymm hPderiv (hx t ht)).congr_deriv ?_
    rw [lqrRunningCost_apply, ← Matrix.mulVec_mulVec, dotProduct_comm (x t),
      transpose_mulVec_dotProduct, dotProduct_comm (C *ᵥ x t), euclidNorm_sq]
  have hftc := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hT
    (fun t ht ↦ (hderiv t ht).continuousAt.continuousWithinAt)
    (fun t ht ↦ hderiv t (Ioo_subset_Icc_self ht))
    ((hint_res.const_mul (1 / 2 : ℝ)).sub (hint_run.const_mul (1 / 2 : ℝ)))
  rw [intervalIntegral.integral_sub (hint_res.const_mul (1 / 2 : ℝ))
    (hint_run.const_mul (1 / 2 : ℝ)),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul] at hftc
  have hterm : x T ⬝ᵥ ((G - (1 / 2 : ℝ) • P T) *ᵥ x T) =
      x T ⬝ᵥ (G *ᵥ x T) - (1 / 2 : ℝ) * (x T ⬝ᵥ (P T *ᵥ x T)) := by
    rw [Matrix.sub_mulVec, Matrix.smul_mulVec, dotProduct_sub, dotProduct_smul, smul_eq_mul]
  rw [lqrFiniteHorizonCost_def, hterm]
  linarith

/-- Finite-horizon `[0, T]` LQR completion of squares for a differential Riccati solution
`IsDifferentialRiccatiSolution A B (Cᵀ * C) R (2 • G) T P`:
`lqrFiniteHorizonCost C R G T x u` equals `(1/2) x(0)ᵀ P(0) x(0)` plus the nonnegative quadratic
control residual `(1/2) ∫₀ᵀ (u(t) + K(t) x(t))ᵀ R (u(t) + K(t) x(t)) dt`, is bounded below by
`(1/2) x(0)ᵀ P(0) x(0)`, and achieves equality when `u(t) = -K(t) x(t)` on `[0, T]`. -/
theorem dre_finiteHorizon_completion_of_squares [Fintype n] [Fintype m] [Fintype n₁]
    [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix n₁ n ℝ}
    {R : Matrix m m ℝ} {G : Matrix n n ℝ} {T : ℝ} (hT : 0 ≤ T)
    (hsetup : IsLQROptimalControlSetup A B C R G)
    {P : ℝ → Matrix n n ℝ} (hDRE : IsDifferentialRiccatiSolution A B (Cᵀ * C) R (2 • G) T P)
    {x : ℝ → n → ℝ} {u : ℝ → m → ℝ}
    (hx : ∀ t ∈ Set.Icc (0 : ℝ) T, HasDerivAt x (A *ᵥ x t + B *ᵥ u t) t)
    (hint_run : IntervalIntegrable (fun t ↦ lqrRunningCost C R (x t) (u t)) volume 0 T)
    (hint_res : IntervalIntegrable
      (fun t ↦ (u t + Matrix.careGain B R (P t) *ᵥ x t) ⬝ᵥ
        (R *ᵥ (u t + Matrix.careGain B R (P t) *ᵥ x t))) volume 0 T) :
    lqrFiniteHorizonCost C R G T x u =
      (1 / 2 : ℝ) * (x 0 ⬝ᵥ (P 0 *ᵥ x 0)) +
        (1 / 2 : ℝ) * ∫ t in (0 : ℝ)..T,
          (u t + Matrix.careGain B R (P t) *ᵥ x t) ⬝ᵥ
            (R *ᵥ (u t + Matrix.careGain B R (P t) *ᵥ x t)) ∧
      (1 / 2 : ℝ) * (x 0 ⬝ᵥ (P 0 *ᵥ x 0)) ≤ lqrFiniteHorizonCost C R G T x u ∧
      ((∀ t ∈ Set.Icc (0 : ℝ) T, u t = -(Matrix.careGain B R (P t) *ᵥ x t)) →
        lqrFiniteHorizonCost C R G T x u = (1 / 2 : ℝ) * (x 0 ⬝ᵥ (P 0 *ᵥ x 0))) := by
  have hid := dre_finiteHorizon_identity (G := G) hT hsetup.posDef_R hDRE hx hint_run hint_res
  rw [isDifferentialRiccatiSolution_iff] at hDRE
  have hPT : G - (1 / 2 : ℝ) • P T = 0 := by
    rw [hDRE.2]
    ext i j
    simp only [Matrix.sub_apply, Matrix.smul_apply, smul_eq_mul, Matrix.zero_apply]
    ring
  rw [hPT, Matrix.zero_mulVec, dotProduct_zero, add_zero] at hid
  refine ⟨hid, ?_, ?_⟩
  · have hint_nn : 0 ≤ ∫ t in (0 : ℝ)..T,
        (u t + Matrix.careGain B R (P t) *ᵥ x t) ⬝ᵥ
          (R *ᵥ (u t + Matrix.careGain B R (P t) *ᵥ x t)) :=
      intervalIntegral.integral_nonneg hT fun t _ ↦ by
        simpa only [star_trivial] using hsetup.posDef_R.posSemidef.dotProduct_mulVec_nonneg _
    linarith
  · intro hu
    have hint_zero :
        (∫ t in (0 : ℝ)..T,
          (u t + Matrix.careGain B R (P t) *ᵥ x t) ⬝ᵥ
            (R *ᵥ (u t + Matrix.careGain B R (P t) *ᵥ x t))) =
        ∫ _t in (0 : ℝ)..T, (0 : ℝ) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hT] at ht
      rw [hu t ht, neg_add_cancel, Matrix.mulVec_zero, dotProduct_zero]
    rw [hid, hint_zero, intervalIntegral.integral_zero, mul_zero, add_zero]

end FiniteHorizonLQR

/-! ### 2. CARE Quadratic Dissipation and Closed-Loop Stability (`main.tex:205-213`) -/

section CAREAndStability

variable {n m n₁ : Type*}

/-- Exact quadratic dissipation identity along the CARE closed-loop matrix
`A - B * R⁻¹ * Bᵀ * P` (Eq. (3), `main.tex:193-213`):
`(P *ᵥ x) ⬝ᵥ (careClosedLoop A B R P *ᵥ x)` equals
`-(1 / 2) * (‖C *ᵥ x‖² + (Bᵀ *ᵥ (P *ᵥ x)) ⬝ᵥ (R⁻¹ *ᵥ (Bᵀ *ᵥ (P *ᵥ x))))`. -/
theorem care_closedLoop_quadForm_eq [Fintype n] [Fintype m] [Fintype n₁] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix n₁ n ℝ}
    {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hcare : Matrix.IsContinuousARE A B R (Cᵀ * C) P) (x : n → ℝ) :
    (P *ᵥ x) ⬝ᵥ (Matrix.careClosedLoop A B R P *ᵥ x) =
      -(1 / 2 : ℝ) *
        (euclidNorm (C *ᵥ x) ^ 2 +
          (Bᵀ *ᵥ (P *ᵥ x)) ⬝ᵥ (R⁻¹ *ᵥ (Bᵀ *ᵥ (P *ᵥ x)))) := by
  obtain ⟨hP, hres⟩ := hcare
  have hres_x : x ⬝ᵥ (Matrix.careResidual A B R⁻¹ (Cᵀ * C) P *ᵥ x) = 0 := by
    rw [hres, Matrix.zero_mulVec, dotProduct_zero]
  have hquad_R :
      x ⬝ᵥ ((P * B * R⁻¹ * Bᵀ * P) *ᵥ x) =
        (Bᵀ *ᵥ (P *ᵥ x)) ⬝ᵥ (R⁻¹ *ᵥ (Bᵀ *ᵥ (P *ᵥ x))) := by
    have h1 : (P * B * R⁻¹ * Bᵀ * P) *ᵥ x = P *ᵥ (B *ᵥ (R⁻¹ *ᵥ (Bᵀ *ᵥ (P *ᵥ x)))) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h1, dotProduct_mulVec_symm hP x _, dotProduct_comm (B *ᵥ _),
      ← transpose_mulVec_dotProduct]
  have hres_expand :
      x ⬝ᵥ (Matrix.careResidual A B R⁻¹ (Cᵀ * C) P *ᵥ x) =
        2 * ((P *ᵥ x) ⬝ᵥ (A *ᵥ x)) -
          (Bᵀ *ᵥ (P *ᵥ x)) ⬝ᵥ (R⁻¹ *ᵥ (Bᵀ *ᵥ (P *ᵥ x))) +
          euclidNorm (C *ᵥ x) ^ 2 := by
    rw [Matrix.careResidual_def, Matrix.add_mulVec, Matrix.sub_mulVec, Matrix.add_mulVec,
      dotProduct_add, dotProduct_sub, dotProduct_add]
    have hAtP : x ⬝ᵥ ((Aᵀ * P) *ᵥ x) = (P *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_comm, transpose_mulVec_dotProduct]
    have hPA : x ⬝ᵥ ((P * A) *ᵥ x) = (P *ᵥ x) ⬝ᵥ (A *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, dotProduct_mulVec_symm hP x (A *ᵥ x), dotProduct_comm]
    have hC : x ⬝ᵥ ((Cᵀ * C) *ᵥ x) = euclidNorm (C *ᵥ x) ^ 2 := by
      rw [← Matrix.mulVec_mulVec, dotProduct_comm, transpose_mulVec_dotProduct, dotProduct_comm,
        euclidNorm_sq]
    rw [hAtP, hPA, hquad_R, hC]
    ring
  have hcl_expand :
      (P *ᵥ x) ⬝ᵥ (Matrix.careClosedLoop A B R P *ᵥ x) =
        (P *ᵥ x) ⬝ᵥ (A *ᵥ x) -
          (Bᵀ *ᵥ (P *ᵥ x)) ⬝ᵥ (R⁻¹ *ᵥ (Bᵀ *ᵥ (P *ᵥ x))) := by
    rw [Matrix.careClosedLoop_def, Matrix.careGain_def, Matrix.sub_mulVec, dotProduct_sub]
    have h3 : (B * (R⁻¹ * Bᵀ * P)) *ᵥ x = B *ᵥ (R⁻¹ *ᵥ (Bᵀ *ᵥ (P *ᵥ x))) := by
      simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
    rw [h3, ← transpose_mulVec_dotProduct B (P *ᵥ x)]
  linarith

/-- Nonpositivity of `(P *ᵥ x) ⬝ᵥ (careClosedLoop A B R P *ᵥ x)` when `P` solves the CARE and
`R` is positive definite. -/
theorem care_closedLoop_quadForm_nonpos [Fintype n] [Fintype m] [Fintype n₁] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix n₁ n ℝ}
    {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hcare : Matrix.IsContinuousARE A B R (Cᵀ * C) P) (hR : R.PosDef) (x : n → ℝ) :
    (P *ᵥ x) ⬝ᵥ (Matrix.careClosedLoop A B R P *ᵥ x) ≤ 0 := by
  rw [care_closedLoop_quadForm_eq hcare x]
  have hc : 0 ≤ euclidNorm (C *ᵥ x) ^ 2 := sq_nonneg _
  have hr : 0 ≤ (Bᵀ *ᵥ (P *ᵥ x)) ⬝ᵥ (R⁻¹ *ᵥ (Bᵀ *ᵥ (P *ᵥ x))) := by
    simpa only [star_trivial] using hR.inv.posSemidef.dotProduct_mulVec_nonneg _
  nlinarith

/-- Time derivative of the quadratic Lyapunov function `V(x) = (1/2) x ⬝ᵥ (P *ᵥ x)` along a
differentiable trajectory `x` when `P` is symmetric. -/
theorem hasDerivAt_linearQuadraticLyapunov [Fintype n] {P : Matrix n n ℝ} (hP : P.IsSymm)
    {x : ℝ → (n → ℝ)} {dx : n → ℝ} {t : ℝ} (hx : HasDerivAt x dx t) :
    HasDerivAt (fun τ ↦ linearQuadraticLyapunov P (x τ)) ((P *ᵥ x t) ⬝ᵥ dx) t := by
  have hfn : (fun τ ↦ linearQuadraticLyapunov P (x τ)) =
      fun τ ↦ (1 / 2 : ℝ) * (x τ ⬝ᵥ (P *ᵥ x τ)) :=
    funext fun τ ↦ linearQuadraticLyapunov_apply P (x τ)
  rw [hfn]
  refine ((hasDerivAt_dotProduct hx (hasDerivAt_const_mulVec P hx)).const_mul
    (1 / 2 : ℝ)).congr_deriv ?_
  rw [dotProduct_mulVec_symm hP (x t) dx, dotProduct_comm dx (P *ᵥ x t)]
  ring

/-- Along the undisturbed LQR closed-loop trajectory `x' = (A - B * careGain B R P) x`,
the Lyapunov function `V(x) = (1/2) x ⬝ᵥ (P *ᵥ x)` is nonincreasing (`main.tex:213`). -/
theorem undisturbed_lqr_lyapunov_nonincreasing [Fintype n] [Fintype m] [Fintype n₁]
    [DecidableEq m] {sys : LTISystem n m} {C : Matrix n₁ n ℝ}
    {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hcare : Matrix.IsContinuousARE sys.A sys.B R (Cᵀ * C) P) (hR : R.PosDef)
    {x : ℝ → (n → ℝ)}
    (hx : IsUndisturbedTrajectory sys.toControlAffine
      (fun z ↦ -(Matrix.careGain sys.B R P *ᵥ z)) x)
    {t : ℝ} (ht : 0 ≤ t) :
    HasDerivAt (fun τ ↦ linearQuadraticLyapunov P (x τ))
      ((P *ᵥ x t) ⬝ᵥ (Matrix.careClosedLoop sys.A sys.B R P *ᵥ x t)) t ∧
    (P *ᵥ x t) ⬝ᵥ (Matrix.careClosedLoop sys.A sys.B R P *ᵥ x t) ≤ 0 := by
  rw [isUndisturbedTrajectory_iff] at hx
  have hdx : HasDerivAt x (Matrix.careClosedLoop sys.A sys.B R P *ᵥ x t) t := by
    convert hx t ht using 1
    simp only [LTISystem.toControlAffine_a, LTISystem.toControlAffine_b,
      Matrix.careClosedLoop_def, Matrix.sub_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    rw [sub_eq_add_neg]
  exact ⟨hasDerivAt_linearQuadraticLyapunov hcare.1 hdx,
    care_closedLoop_quadForm_nonpos hcare hR (x t)⟩

private lemma re_map_mulVec {κ ι : Type*} [Fintype ι]
    (N : Matrix κ ι ℝ) (w : ι → ℂ) (i : κ) :
    (((N.map (algebraMap ℝ ℂ)) *ᵥ w) i).re = (N *ᵥ (fun j ↦ (w j).re)) i := by
  simp [Matrix.mulVec, dotProduct]

private lemma im_map_mulVec {κ ι : Type*} [Fintype ι]
    (N : Matrix κ ι ℝ) (w : ι → ℂ) (i : κ) :
    (((N.map (algebraMap ℝ ℂ)) *ᵥ w) i).im = (N *ᵥ (fun j ↦ (w j).im)) i := by
  simp [Matrix.mulVec, dotProduct]

/-- **Kwakernaak & Sivan Theorem 3.7 (`main.tex:209`)**:
If `P` solves the continuous algebraic Riccati equation `Aᵀ P + P A - P B R⁻¹ Bᵀ P + Cᵀ C = 0`
with `R ≻ 0`, `P ≻ 0`, and `(A, C)` observable, then the closed-loop LQR matrix
`careClosedLoop A B R P = A - B R⁻¹ Bᵀ P` is Hurwitz stable and `P` is the stabilizing CARE
solution. -/
theorem isHurwitzStable_careClosedLoop [Fintype n] [Fintype m] [Fintype n₁]
    [DecidableEq n] [DecidableEq m]
    {A : Matrix n n ℝ} {B : Matrix n m ℝ} {C : Matrix n₁ n ℝ}
    {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hcare : Matrix.IsContinuousARE A B R (Cᵀ * C) P)
    (hR : R.PosDef) (hP : P.PosDef) (hobs : A.IsObservable C) :
    (Matrix.careClosedLoop A B R P).IsHurwitzStable ∧
      Matrix.IsStabilizingCARE A B R (Cᵀ * C) P := by
  set M : Matrix n n ℝ := Matrix.careClosedLoop A B R P
  have hPsymm : P.IsSymm := hP.isHermitian.isSymm
  have hHurw : M.IsHurwitzStable := by
    rw [Matrix.isHurwitzStable_iff_forall_eigenvector]
    intro μ v hv_ne hv_eig
    set v_re : n → ℝ := fun i ↦ (v i).re
    set v_im : n → ℝ := fun i ↦ (v i).im
    have hM_re : M *ᵥ v_re = μ.re • v_re - μ.im • v_im := by
      ext i
      have h1 := congrArg Complex.re (congrFun hv_eig i)
      rw [re_map_mulVec] at h1
      simpa [v_re, v_im, Pi.smul_apply, smul_eq_mul, Complex.mul_re] using h1
    have hM_im : M *ᵥ v_im = μ.im • v_re + μ.re • v_im := by
      ext i
      have h1 := congrArg Complex.im (congrFun hv_eig i)
      rw [im_map_mulVec] at h1
      simpa [v_re, v_im, Pi.smul_apply, smul_eq_mul, Complex.mul_im, add_comm] using h1
    have hbilin :
        (P *ᵥ v_re) ⬝ᵥ (M *ᵥ v_re) + (P *ᵥ v_im) ⬝ᵥ (M *ᵥ v_im) =
          μ.re * (v_re ⬝ᵥ (P *ᵥ v_re) + v_im ⬝ᵥ (P *ᵥ v_im)) := by
      rw [hM_re, hM_im]
      simp only [dotProduct_sub, dotProduct_add, dotProduct_smul, smul_eq_mul]
      have hsymm : (P *ᵥ v_re) ⬝ᵥ v_im = (P *ᵥ v_im) ⬝ᵥ v_re := by
        rw [dotProduct_comm (P *ᵥ v_re) v_im, dotProduct_mulVec_symm hPsymm v_im v_re,
          dotProduct_comm v_re (P *ᵥ v_im)]
      rw [hsymm, dotProduct_comm (P *ᵥ v_re) v_re, dotProduct_comm (P *ᵥ v_im) v_im]
      ring
    have hquad_sum :
        (P *ᵥ v_re) ⬝ᵥ (M *ᵥ v_re) + (P *ᵥ v_im) ⬝ᵥ (M *ᵥ v_im) =
          -(1 / 2 : ℝ) *
            (euclidNorm (C *ᵥ v_re) ^ 2 + euclidNorm (C *ᵥ v_im) ^ 2 +
              (Bᵀ *ᵥ (P *ᵥ v_re)) ⬝ᵥ (R⁻¹ *ᵥ (Bᵀ *ᵥ (P *ᵥ v_re))) +
              (Bᵀ *ᵥ (P *ᵥ v_im)) ⬝ᵥ (R⁻¹ *ᵥ (Bᵀ *ᵥ (P *ᵥ v_im)))) := by
      rw [care_closedLoop_quadForm_eq hcare v_re, care_closedLoop_quadForm_eq hcare v_im]
      ring
    by_contra! hmu
    have hv_re_or_im : v_re ≠ 0 ∨ v_im ≠ 0 := by
      by_contra! hzero
      exact hv_ne (funext fun i ↦ Complex.ext (congrFun hzero.1 i) (congrFun hzero.2 i))
    have hP_pos : 0 < v_re ⬝ᵥ (P *ᵥ v_re) + v_im ⬝ᵥ (P *ᵥ v_im) := by
      have h1 : 0 ≤ v_re ⬝ᵥ (P *ᵥ v_re) := by
        simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg v_re
      have h2 : 0 ≤ v_im ⬝ᵥ (P *ᵥ v_im) := by
        simpa only [star_trivial] using hP.posSemidef.dotProduct_mulVec_nonneg v_im
      rcases hv_re_or_im with hne | hne
      · have hp := hP.dotProduct_mulVec_pos hne; simp only [star_trivial] at hp; linarith
      · have hp := hP.dotProduct_mulVec_pos hne; simp only [star_trivial] at hp; linarith
    have hsum_nn : 0 ≤ (P *ᵥ v_re) ⬝ᵥ (M *ᵥ v_re) + (P *ᵥ v_im) ⬝ᵥ (M *ᵥ v_im) :=
      hbilin ▸ mul_nonneg hmu hP_pos.le
    have hc1_nn : 0 ≤ euclidNorm (C *ᵥ v_re) ^ 2 := sq_nonneg _
    have hc2_nn : 0 ≤ euclidNorm (C *ᵥ v_im) ^ 2 := sq_nonneg _
    have hr1_nn : 0 ≤ (Bᵀ *ᵥ (P *ᵥ v_re)) ⬝ᵥ (R⁻¹ *ᵥ (Bᵀ *ᵥ (P *ᵥ v_re))) := by
      simpa only [star_trivial] using hR.inv.posSemidef.dotProduct_mulVec_nonneg _
    have hr2_nn : 0 ≤ (Bᵀ *ᵥ (P *ᵥ v_im)) ⬝ᵥ (R⁻¹ *ᵥ (Bᵀ *ᵥ (P *ᵥ v_im))) := by
      simpa only [star_trivial] using hR.inv.posSemidef.dotProduct_mulVec_nonneg _
    have hCv_re : C *ᵥ v_re = 0 :=
      (euclidNorm_eq_zero_iff _).mp (sq_eq_zero_iff.mp (by linarith))
    have hCv_im : C *ᵥ v_im = 0 :=
      (euclidNorm_eq_zero_iff _).mp (sq_eq_zero_iff.mp (by linarith))
    have hBtPv_re : Bᵀ *ᵥ (P *ᵥ v_re) = 0 := by
      by_contra hne
      have hp := hR.inv.dotProduct_mulVec_pos hne; simp only [star_trivial] at hp; linarith
    have hBtPv_im : Bᵀ *ᵥ (P *ᵥ v_im) = 0 := by
      by_contra hne
      have hp := hR.inv.dotProduct_mulVec_pos hne; simp only [star_trivial] at hp; linarith
    have hM_eq_A : ∀ z : n → ℝ, Bᵀ *ᵥ (P *ᵥ z) = 0 → M *ᵥ z = A *ᵥ z := fun z hz ↦ by
      dsimp only [M]
      rw [Matrix.careClosedLoop_def, Matrix.careGain_def, Matrix.sub_mulVec]
      have hassoc : (B * (R⁻¹ * Bᵀ * P)) *ᵥ z = B *ᵥ (R⁻¹ *ᵥ (Bᵀ *ᵥ (P *ᵥ z))) := by
        simp only [Matrix.mulVec_mulVec, Matrix.mul_assoc]
      rw [hassoc, hz, Matrix.mulVec_zero, Matrix.mulVec_zero, sub_zero]
    have hAv : (A.map (algebraMap ℝ ℂ)) *ᵥ v = μ • v := by
      ext i
      refine Complex.ext ?_ ?_
      · rw [re_map_mulVec, (hM_eq_A v_re hBtPv_re).symm, ← re_map_mulVec, congrFun hv_eig i]
      · rw [im_map_mulVec, (hM_eq_A v_im hBtPv_im).symm, ← im_map_mulVec, congrFun hv_eig i]
    have hCAk : ∀ k : ℕ, ((C * A ^ k).map (algebraMap ℝ ℂ)) *ᵥ v = 0 := fun k ↦ by
      induction k with
      | zero =>
          rw [pow_zero, Matrix.mul_one]
          ext i
          exact Complex.ext (by rw [re_map_mulVec]; exact congrFun hCv_re i)
            (by rw [im_map_mulVec]; exact congrFun hCv_im i)
      | succ k ih =>
          rw [pow_succ, ← Matrix.mul_assoc, Matrix.map_mul, ← Matrix.mulVec_mulVec, hAv,
            Matrix.mulVec_smul, ih, smul_zero]
    have hv_re_z : v_re = 0 := (Matrix.isObservable_iff_forall_fin.mp hobs) v_re fun k ↦ by
      ext i; have hk := congrArg Complex.re (congrFun (hCAk (k : ℕ)) i); rwa [re_map_mulVec] at hk
    have hv_im_z : v_im = 0 := (Matrix.isObservable_iff_forall_fin.mp hobs) v_im fun k ↦ by
      ext i; have hk := congrArg Complex.im (congrFun (hCAk (k : ℕ)) i); rwa [im_map_mulVec] at hk
    exact hv_re_or_im.elim (fun h ↦ h hv_re_z) (fun h ↦ h hv_im_z)
  exact ⟨hHurw, Matrix.isStabilizingCARE_iff.mpr ⟨hcare, hHurw⟩⟩

section ExponentialDecay

open scoped Matrix.Norms.L2Operator

private lemma hasDerivAt_exp_smul_mulVec [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) (x₀ : n → ℝ) (s : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • M) *ᵥ x₀)
      (M *ᵥ (NormedSpace.exp (s • M) *ᵥ x₀)) s := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  have hE := hasDerivAt_exp_smul_const' M s
  have hpi : HasDerivAt (fun τ : ℝ ↦ NormedSpace.exp (τ • M) *ᵥ x₀)
      ((M * NormedSpace.exp (s • M)) *ᵥ x₀) s := by
    refine hasDerivAt_pi.mpr fun i ↦ ?_
    simpa only [Matrix.mulVec, dotProduct] using HasDerivAt.fun_sum
      fun (j : n) (_ : j ∈ Finset.univ) ↦
        (hasDerivAt_pi.mp (hasDerivAt_pi.mp hE i) j).mul_const (x₀ j)
  refine hpi.congr_deriv ?_
  rw [Matrix.mulVec_mulVec]

private lemma eq_exp_smul_mulVec_of_hasDerivAt [Fintype n] [DecidableEq n]
    (M : Matrix n n ℝ) {x : ℝ → n → ℝ}
    (hx : ∀ t : ℝ, 0 ≤ t → HasDerivAt x (M *ᵥ x t) t)
    {t : ℝ} (ht : 0 ≤ t) :
    x t = NormedSpace.exp (t • M) *ᵥ x 0 := by
  let : NormedAlgebra ℚ (Matrix n n ℝ) := .restrictScalars ℚ ℝ _
  let g : ℝ → n → ℝ := fun τ ↦ NormedSpace.exp ((-τ) • M) *ᵥ x τ
  have hg0 : ∀ τ : ℝ, 0 ≤ τ → HasDerivAt g 0 τ := fun τ hτ ↦ by
    have hE_neg := ((hasDerivAt_exp_smul_const M (-τ)).scomp τ
      (hasDerivAt_neg τ)).congr_deriv (neg_one_smul ℝ _)
    have hg_deriv :
        HasDerivAt g
          ((-(NormedSpace.exp ((-τ) • M) * M)) *ᵥ x τ +
            NormedSpace.exp ((-τ) • M) *ᵥ (M *ᵥ x τ)) τ := by
      refine hasDerivAt_pi.mpr fun i ↦ ?_
      simpa only [g, Function.comp_apply, Matrix.mulVec, dotProduct, Pi.mul_apply, Pi.add_apply,
        Matrix.add_apply, Finset.sum_add_distrib] using HasDerivAt.fun_sum
          fun (j : n) (_ : j ∈ Finset.univ) ↦
            (hasDerivAt_pi.mp (hasDerivAt_pi.mp hE_neg i) j).mul (hasDerivAt_pi.mp (hx τ hτ) j)
    refine hg_deriv.congr_deriv ?_
    rw [Matrix.neg_mulVec, ← Matrix.mulVec_mulVec, neg_add_cancel]
  have hg_eq : g t = g 0 := by
    by_cases ht0 : t = 0
    · subst ht0; rfl
    · have ht_pos : 0 < t := lt_of_le_of_ne ht (Ne.symm ht0)
      ext i
      obtain ⟨c, _, hc⟩ := exists_hasDerivAt_eq_slope (fun τ ↦ g τ i) (fun _ ↦ (0 : ℝ)) ht_pos
        (fun τ hτ ↦ (hasDerivAt_pi.mp (hg0 τ hτ.1) i).continuousAt.continuousWithinAt)
        (fun τ hτ ↦ hasDerivAt_pi.mp (hg0 τ hτ.1.le) i)
      exact sub_eq_zero.mp ((div_eq_zero_iff.mp hc.symm).resolve_right (sub_ne_zero.mpr ht_pos.ne'))
  have hmul : NormedSpace.exp (t • M) *ᵥ g t = NormedSpace.exp (t • M) *ᵥ x 0 := by
    rw [hg_eq]
    dsimp only [g]
    rw [neg_zero, zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec]
  dsimp only [g] at hmul
  have hexp_inv : NormedSpace.exp (t • M) * NormedSpace.exp ((-t) • M) = 1 := by
    rw [← NormedSpace.exp_add_of_commute
      (Commute.smul_left (Commute.smul_right (Commute.refl M) (-t)) t),
      ← add_smul, add_neg_cancel, zero_smul, NormedSpace.exp_zero]
  rw [Matrix.mulVec_mulVec, hexp_inv, Matrix.one_mulVec] at hmul
  exact hmul

end ExponentialDecay

/-- **Undisturbed LQR Closed-Loop Exponential and Asymptotic Stability (`main.tex:209`)**:
Under `IsContinuousARE sys.A sys.B R (Cᵀ * C) P`, `R.PosDef`, `P.PosDef`, and observability of
`(sys.A, C)`, the undisturbed LQR closed-loop controller `u(z) = -careGain sys.B R P *ᵥ z`
achieves uniform exponential decay `‖x t‖ ≤ K * Real.exp (-α * t) * ‖x 0‖` for all `t ≥ 0` and
global asymptotic convergence `Tendsto x atTop (𝓝 0)`. -/
theorem undisturbed_lqr_asymptotic_stability [Fintype n] [Fintype m] [Fintype n₁]
    [DecidableEq n] [DecidableEq m] {sys : LTISystem n m} {C : Matrix n₁ n ℝ}
    {R : Matrix m m ℝ} {P : Matrix n n ℝ}
    (hcare : Matrix.IsContinuousARE sys.A sys.B R (Cᵀ * C) P)
    (hR : R.PosDef) (hP : P.PosDef) (hobs : sys.A.IsObservable C) :
    (∃ K α : ℝ, 0 < K ∧ 0 < α ∧
      ∀ x : ℝ → (n → ℝ),
        IsUndisturbedTrajectory sys.toControlAffine
          (fun z ↦ -(Matrix.careGain sys.B R P *ᵥ z)) x →
        ∀ t : ℝ, 0 ≤ t → ‖x t‖ ≤ K * Real.exp (-α * t) * ‖x 0‖) ∧
    (∀ x : ℝ → (n → ℝ),
      IsUndisturbedTrajectory sys.toControlAffine
        (fun z ↦ -(Matrix.careGain sys.B R P *ᵥ z)) x →
      Tendsto x atTop (𝓝 0)) := by
  set M : Matrix n n ℝ := Matrix.careClosedLoop sys.A sys.B R P
  have hHurw : M.IsHurwitzStable := (isHurwitzStable_careClosedLoop hcare hR hP hobs).1
  have hode :
      ∀ x : ℝ → (n → ℝ),
        IsUndisturbedTrajectory sys.toControlAffine
          (fun z ↦ -(Matrix.careGain sys.B R P *ᵥ z)) x →
        ∀ t : ℝ, 0 ≤ t → HasDerivAt x (M *ᵥ x t) t := by
    intro x hx t ht
    rw [isUndisturbedTrajectory_iff] at hx
    convert hx t ht using 1
    simp only [M, LTISystem.toControlAffine_a, LTISystem.toControlAffine_b,
      Matrix.careClosedLoop_def, Matrix.sub_mulVec, Matrix.mulVec_neg, Matrix.mulVec_mulVec]
    rw [sub_eq_add_neg]
  obtain ⟨K, α, hK, hα, hdecay⟩ := hHurw.exists_exp_decay
  refine ⟨⟨K, α, hK, hα, fun x hx t ht ↦ ?_⟩, fun x hx ↦ ?_⟩
  · let e : ℝ → n → ℝ := fun τ ↦ NormedSpace.exp (τ • M) *ᵥ x 0
    have h1 := hdecay t ht e (fun s ↦ hasDerivAt_exp_smul_mulVec M (x 0) s)
    dsimp only [e] at h1
    rw [zero_smul, NormedSpace.exp_zero, Matrix.one_mulVec] at h1
    rwa [eq_exp_smul_mulVec_of_hasDerivAt M (hode x hx) ht]
  · let e : ℝ → n → ℝ := fun τ ↦ NormedSpace.exp (τ • M) *ᵥ x 0
    refine (hHurw.tendsto_atTop_zero (fun s ↦ hasDerivAt_exp_smul_mulVec M (x 0) s)).congr' ?_
    filter_upwards [eventually_ge_atTop (0 : ℝ)] with t ht
    exact (eq_exp_smul_mulVec_of_hasDerivAt M (hode x hx) ht).symm

end CAREAndStability

end Papers.arxiv_2508_21684
