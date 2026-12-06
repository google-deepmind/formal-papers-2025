module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Zaijun Ye, Chen-Song Zhang, Wansheng Wang,
   "Recurrent Neural Operators: Stable Long-Term PDE Prediction", arXiv:2505.20721 (v1),
   https://arxiv.org/abs/2505.20721v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Complex.Exponential
public import Mathlib.Analysis.Normed.Module.Basic

import Mathlib.Algebra.Ring.GeomSum
import PaperLib.NumericalAnalysis.TimeIntegration.DiscreteGronwall

/-!
# Error Propagation Analysis for Teacher Forcing vs. Recurrent Neural Operators

This module formalizes the time-stepping framework, teacher-forcing and recurrent training
objectives, the comparative error propagation theorem (exponential vs. linear error growth over
the prediction horizon $[0, T]$), and the mean relative $L^2$ evaluation metric from
`arXiv:2505.20721v1`:

1. **Euler discretization and training objectives (`eulerStep`, `autoregressiveRollout`,
   `teacherForcingLoss`, `rnoTrajectoryLoss`)**: forward Euler time-marching
   $u_{n+1} = u_n + \Delta t\,\mathcal{D}(u_n, f_{n+1})$, single-step teacher-forcing loss,
   autoregressive rollout $\hat{u}_{n+1} = \hat{u}_n + \Delta t\,\mathcal{G}_\theta(\hat{u}_n,
   f_{n+1})$, and full-trajectory recurrent training loss.
2. **Error propagation comparison (`theorem_error_estimate_tf`, `theorem_error_estimate_rno`,
   `theorem_error_estimate_comparison`)**: step-by-step derivation from the one-step local
   truncation recurrence $e_{n+1} \le e_n + \Delta t\,\|\mathcal{G}_\theta(\hat{u}_n, f) -
   \mathcal{D}(u_n, f)\| + M \Delta t^2$ to the worst-case exponential bound
   $\max_{0 \le n \le N} \|\hat{u}_n^{\mathrm{TF}} - u_n\| \le e^{CT}\|\hat{u}_0 - u_0\| +
   \frac{e^{CT}-1}{C}(\epsilon + M \Delta t)$ for teacher forcing and linear bound
   $\max_{0 \le n \le N} \|\hat{u}_n^{\mathrm{RNO}} - u_n\| \le \|\hat{u}_0 - u_0\| +
   T(\epsilon + M \Delta t)$ for recurrent training, together with strict dominance
   (`rno_bound_lt_tf_bound`).
3. **Mean relative $L^2$ error (`meanRelativeL2Error`)**: nonnegativity, exact-match vanishing,
   and scale invariance.

## Main declarations

- `Papers.arxiv_2505_20721.eulerStep`,
  `Papers.arxiv_2505_20721.IsEulerSequence`,
  `Papers.arxiv_2505_20721.teacherForcingLoss`,
  `Papers.arxiv_2505_20721.teacherForcingLoss_eq_zero_iff`,
  `Papers.arxiv_2505_20721.autoregressiveRollout`,
  `Papers.arxiv_2505_20721.rnoTrajectoryLoss`,
  `Papers.arxiv_2505_20721.rnoTrajectoryLoss_eq_zero_iff`,
  `Papers.arxiv_2505_20721.horizonMaxError`.
- `Papers.arxiv_2505_20721.error_recurrence_base`,
  `Papers.arxiv_2505_20721.tf_one_step_error`,
  `Papers.arxiv_2505_20721.tf_error_pow_bound`,
  `Papers.arxiv_2505_20721.tf_error_exp_bound`,
  `Papers.arxiv_2505_20721.theorem_error_estimate_tf`,
  `Papers.arxiv_2505_20721.rno_one_step_error`,
  `Papers.arxiv_2505_20721.rno_error_step_bound`,
  `Papers.arxiv_2505_20721.rno_error_horizon_bound`,
  `Papers.arxiv_2505_20721.theorem_error_estimate_rno`,
  `Papers.arxiv_2505_20721.theorem_error_estimate_comparison`,
  `Papers.arxiv_2505_20721.theorem_error_estimate_comparison_timeDep`,
  `Papers.arxiv_2505_20721.rno_bound_lt_tf_bound`.
- `Papers.arxiv_2505_20721.meanRelativeL2Error`,
  `Papers.arxiv_2505_20721.meanRelativeL2Error_nonneg`,
  `Papers.arxiv_2505_20721.meanRelativeL2Error_self`,
  `Papers.arxiv_2505_20721.meanRelativeL2Error_smul`.

## Source correspondence

From `RNO.tex` (`arXiv:2505.20721v1`):

- Section 3.2, Eqs. (4)–(7) (`RNO.tex:166-190`): `eulerStep`, `IsEulerSequence`,
  `teacherForcingLoss`, `autoregressiveRollout`, `rnoTrajectoryLoss`.
- Section 3.3, Theorem 1 (`RNO.tex:197-210`), and Appendix B, Eq. (10) (`RNO.tex:478-549`):
  `horizonMaxError`, `error_recurrence_base`, `tf_one_step_error`, `tf_error_pow_bound`,
  `tf_error_exp_bound`, `theorem_error_estimate_tf`, `rno_one_step_error`,
  `rno_error_step_bound`, `rno_error_horizon_bound`, `theorem_error_estimate_rno`,
  `theorem_error_estimate_comparison`, `rno_bound_lt_tf_bound`.
- Appendix D.3, Error Definition (`RNO.tex:647-655`): `meanRelativeL2Error`,
  `meanRelativeL2Error_nonneg`, `meanRelativeL2Error_self`, `meanRelativeL2Error_smul`.

## Formalization Notes

- **Theorem 1 Explicit Hypotheses (`RNO.tex:197-210`, `478-549`)**:
  The asymptotic $O(\Delta t^2)$ Euler truncation residual in `RNO.tex` is stated via an explicit
  non-negative truncation constant `M : ℝ` (`‖u (n + 1) - (u n + dt • D (u n) f)‖ ≤ M * dt ^ 2`),
  and the universal approximation and Lipschitz assumptions used in the Appendix B proof are stated
  as explicit hypotheses (`hLip`, `hTF_approx`, `hRNO_approx`).
-/

public section

namespace Papers.arxiv_2505_20721

open scoped BigOperators

/-! ### 1. Time Discretization, Teacher Forcing, and Recurrent Rollout -/

section RolloutAndLosses

/-- Forward Euler single-step update $u_{n+1} = u_n + \Delta t \, \mathcal{D}(u_n, f_{n+1})$. -/
def eulerStep {U F : Type*} [Add U] [SMul ℝ U] (D : U → F → U) (dt : ℝ) (u : U) (f : F) : U :=
  u + dt • D u f

@[simp, grind =]
lemma eulerStep_apply {U F : Type*} [Add U] [SMul ℝ U] (D : U → F → U) (dt : ℝ) (u : U) (f : F) :
    eulerStep D dt u f = u + dt • D u f := by rfl

/-- Exact forward Euler trajectory predicate over `N` steps. -/
def IsEulerSequence {U F : Type*} [Add U] [SMul ℝ U] (D : U → F → U) (dt : ℝ)
    (u : ℕ → U) (f : ℕ → F) (N : ℕ) : Prop :=
  ∀ n < N, u (n + 1) = eulerStep D dt (u n) (f (n + 1))

lemma isEulerSequence_iff {U F : Type*} [Add U] [SMul ℝ U] (D : U → F → U) (dt : ℝ)
    (u : ℕ → U) (f : ℕ → F) (N : ℕ) :
    IsEulerSequence D dt u f N ↔ ∀ n < N, u (n + 1) = eulerStep D dt (u n) (f (n + 1)) := by rfl

/-- Teacher-forcing single-step training loss
$\sum_{n=0}^{N-1} \|u_n + \Delta t \, \mathcal{G}_\theta(u_n, f_{n+1}) - u_{n+1}\|$. -/
def teacherForcingLoss {U F : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (G : U → F → U) (dt : ℝ) (u : ℕ → U) (f : ℕ → F) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.range N, ‖eulerStep G dt (u n) (f (n + 1)) - u (n + 1)‖

lemma teacherForcingLoss_def {U F : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (G : U → F → U) (dt : ℝ) (u : ℕ → U) (f : ℕ → F) (N : ℕ) :
    teacherForcingLoss G dt u f N =
      ∑ n ∈ Finset.range N, ‖eulerStep G dt (u n) (f (n + 1)) - u (n + 1)‖ := by rfl

/-- Autoregressive rollout sequence generated by $\mathcal{G}_\theta$ starting from `u0`:
$\hat{u}_0 = u_0$, $\hat{u}_{n+1} = \hat{u}_n + \Delta t \, \mathcal{G}_\theta(\hat{u}_n,
f_{n+1})$. -/
def autoregressiveRollout {U F : Type*} [Add U] [SMul ℝ U]
    (G : U → F → U) (dt : ℝ) (u0 : U) (f : ℕ → F) : ℕ → U
  | 0 => u0
  | n + 1 => eulerStep G dt (autoregressiveRollout G dt u0 f n) (f (n + 1))

@[simp]
lemma autoregressiveRollout_zero {U F : Type*} [Add U] [SMul ℝ U]
    (G : U → F → U) (dt : ℝ) (u0 : U) (f : ℕ → F) :
    autoregressiveRollout G dt u0 f 0 = u0 := by rfl

@[simp]
lemma autoregressiveRollout_succ {U F : Type*} [Add U] [SMul ℝ U]
    (G : U → F → U) (dt : ℝ) (u0 : U) (f : ℕ → F) (n : ℕ) :
    autoregressiveRollout G dt u0 f (n + 1) =
      eulerStep G dt (autoregressiveRollout G dt u0 f n) (f (n + 1)) := by rfl

/-- Recurrent Neural Operator (RNO) trajectory loss
$\sum_{n=1}^{N} \|\hat{u}_n - u_n\|$. -/
def rnoTrajectoryLoss {U : Type*} [NormedAddCommGroup U] (uHat u : ℕ → U) (N : ℕ) : ℝ :=
  ∑ n ∈ Finset.Icc 1 N, ‖uHat n - u n‖

lemma rnoTrajectoryLoss_def {U : Type*} [NormedAddCommGroup U] (uHat u : ℕ → U) (N : ℕ) :
    rnoTrajectoryLoss uHat u N = ∑ n ∈ Finset.Icc 1 N, ‖uHat n - u n‖ := by rfl

/-- Maximum rollout error $\max_{0 \le n \le N} \|\hat{u}_n - u_n\|$ over the horizon
`0 ≤ n ≤ N`. -/
def horizonMaxError {U : Type*} [NormedAddCommGroup U] (uHat u : ℕ → U) (N : ℕ) : ℝ :=
  (Finset.Icc 0 N).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le N)) fun n ↦ ‖uHat n - u n‖

lemma horizonMaxError_def {U : Type*} [NormedAddCommGroup U] (uHat u : ℕ → U) (N : ℕ) :
    horizonMaxError uHat u N =
      (Finset.Icc 0 N).sup' (Finset.nonempty_Icc.mpr (Nat.zero_le N)) fun n ↦
        ‖uHat n - u n‖ := by rfl

/-- Characterization of upper bounds on `horizonMaxError`. -/
@[simp]
theorem horizonMaxError_le_iff {U : Type*} [NormedAddCommGroup U]
    (uHat u : ℕ → U) (N : ℕ) (B : ℝ) :
    horizonMaxError uHat u N ≤ B ↔ ∀ n ≤ N, ‖uHat n - u n‖ ≤ B := by
  unfold horizonMaxError
  rw [Finset.sup'_le_iff]
  simp only [Finset.mem_Icc, zero_le, true_and]

/-- Zero teacher-forcing training loss is equivalent to exact single-step prediction on every
ground-truth state `u n` (`0 ≤ n < N`). -/
theorem teacherForcingLoss_eq_zero_iff {U F : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (G : U → F → U) (dt : ℝ) (u : ℕ → U) (f : ℕ → F) (N : ℕ) :
    teacherForcingLoss G dt u f N = 0 ↔
      ∀ n < N, eulerStep G dt (u n) (f (n + 1)) = u (n + 1) := by
  unfold teacherForcingLoss
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _]
  simp only [Finset.mem_range, norm_eq_zero, sub_eq_zero]

/-- Zero recurrent trajectory loss is equivalent to exact trajectory agreement `uHat n = u n`
for all `1 ≤ n ≤ N`. -/
theorem rnoTrajectoryLoss_eq_zero_iff {U : Type*} [NormedAddCommGroup U]
    (uHat u : ℕ → U) (N : ℕ) :
    rnoTrajectoryLoss uHat u N = 0 ↔ ∀ n ∈ Finset.Icc 1 N, uHat n = u n := by
  unfold rnoTrajectoryLoss
  rw [Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ norm_nonneg _]
  simp only [norm_eq_zero, sub_eq_zero]

end RolloutAndLosses

/-! ### 2. Error Propagation Bounds: Teacher Forcing vs. Recurrent Training -/

section ErrorPropagationProofs

variable {U F : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]

/-- Base single-step error recurrence: if the exact trajectory satisfies
$\|u_{n+1} - (u_n + \Delta t\,\mathcal{D}(u_n, f))\| \le M \Delta t^2$ and
$\hat{u}_{n+1} = \hat{u}_n + \Delta t\,\mathcal{G}_\theta(\hat{u}_n, f)$ with $\Delta t \ge 0$,
then $e_{n+1} \le e_n + \Delta t\,\|\mathcal{G}_\theta(\hat{u}_n, f) - \mathcal{D}(u_n, f)\| +
M \Delta t^2$. -/
theorem error_recurrence_base {D G : U → F → U} {f : F} {u uHat : ℕ → U}
    {dt M : ℝ} (hdt : 0 ≤ dt) {n : ℕ}
    (hExact : ‖u (n + 1) - (u n + dt • D (u n) f)‖ ≤ M * dt ^ 2)
    (hPred : uHat (n + 1) = uHat n + dt • G (uHat n) f) :
    ‖uHat (n + 1) - u (n + 1)‖ ≤
      ‖uHat n - u n‖ + dt * ‖G (uHat n) f - D (u n) f‖ + M * dt ^ 2 := by
  have hdecomp :
      uHat (n + 1) - u (n + 1) =
        (uHat n - u n) + dt • (G (uHat n) f - D (u n) f) -
          (u (n + 1) - (u n + dt • D (u n) f)) := by
    rw [hPred, smul_sub]
    abel
  calc ‖uHat (n + 1) - u (n + 1)‖
      = ‖(uHat n - u n) + dt • (G (uHat n) f - D (u n) f) -
          (u (n + 1) - (u n + dt • D (u n) f))‖ := by rw [hdecomp]
    _ ≤ ‖(uHat n - u n) + dt • (G (uHat n) f - D (u n) f)‖ +
          ‖u (n + 1) - (u n + dt • D (u n) f)‖ := norm_sub_le _ _
    _ ≤ (‖uHat n - u n‖ + ‖dt • (G (uHat n) f - D (u n) f)‖) + M * dt ^ 2 :=
        add_le_add (norm_add_le _ _) hExact
    _ = ‖uHat n - u n‖ + dt * ‖G (uHat n) f - D (u n) f‖ + M * dt ^ 2 := by
        rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg hdt]

omit [NormedSpace ℝ U] in
/-- Teacher-forcing operator error decomposition via triangle inequality, $C$-Lipschitz continuity
of $\mathcal{G}_\theta(\cdot, f)$, and single-step approximation accuracy $\epsilon$ on $u_n$:
$\|\mathcal{G}_\theta(\hat{u}_n^{\mathrm{TF}}, f) - \mathcal{D}(u_n, f)\| \le
C \|\hat{u}_n^{\mathrm{TF}} - u_n\| + \epsilon$. -/
theorem tf_operator_error_le {D G : U → F → U} {f : F} {u uTF : ℕ → U}
    {C eps : ℝ} {n : ℕ}
    (hLip : ∀ v₁ v₂, ‖G v₁ f - G v₂ f‖ ≤ C * ‖v₁ - v₂‖)
    (hApprox : ‖G (u n) f - D (u n) f‖ ≤ eps) :
    ‖G (uTF n) f - D (u n) f‖ ≤ C * ‖uTF n - u n‖ + eps := by
  have hsplit : G (uTF n) f - D (u n) f =
      (G (uTF n) f - G (u n) f) + (G (u n) f - D (u n) f) := by abel
  calc ‖G (uTF n) f - D (u n) f‖
      ≤ ‖G (uTF n) f - G (u n) f‖ + ‖G (u n) f - D (u n) f‖ := by
        rw [hsplit]; exact norm_add_le _ _
    _ ≤ C * ‖uTF n - u n‖ + eps := add_le_add (hLip (uTF n) (u n)) hApprox

/-- Teacher-forcing single-step error recurrence:
$e_{n+1}^{\mathrm{TF}} \le (1 + C \Delta t) e_n^{\mathrm{TF}} +
(\epsilon + M \Delta t) \Delta t$. -/
theorem tf_one_step_error {D G : U → F → U} {f : F} {u uTF : ℕ → U}
    {dt C eps M : ℝ} (hdt : 0 ≤ dt) {n : ℕ}
    (hExact : ‖u (n + 1) - (u n + dt • D (u n) f)‖ ≤ M * dt ^ 2)
    (hPred : uTF (n + 1) = uTF n + dt • G (uTF n) f)
    (hLip : ∀ v₁ v₂, ‖G v₁ f - G v₂ f‖ ≤ C * ‖v₁ - v₂‖)
    (hApprox : ‖G (u n) f - D (u n) f‖ ≤ eps) :
    ‖uTF (n + 1) - u (n + 1)‖ ≤
      (1 + C * dt) * ‖uTF n - u n‖ + (eps + M * dt) * dt := by
  have hbase := error_recurrence_base hdt hExact hPred
  have hop := tf_operator_error_le (uTF := uTF) (n := n) hLip hApprox
  have hmul : dt * ‖G (uTF n) f - D (u n) f‖ ≤ dt * (C * ‖uTF n - u n‖ + eps) :=
    mul_le_mul_of_nonneg_left hop hdt
  linarith [show dt * (C * ‖uTF n - u n‖ + eps) + M * dt ^ 2 =
    C * dt * ‖uTF n - u n‖ + (eps + M * dt) * dt by ring]

/-- Unrolled discrete geometric bound for teacher forcing at step `n ≤ N`:
$e_n^{\mathrm{TF}} \le (1 + C \Delta t)^n e_0^{\mathrm{TF}} +
\frac{\epsilon + M \Delta t}{C} ((1 + C \Delta t)^n - 1)$. -/
theorem tf_error_pow_bound {D G : U → F → U} {f : F} {u uTF : ℕ → U}
    {dt C eps M : ℝ} {N : ℕ} (hdt : 0 < dt) (hC : 0 < C)
    (hExact : ∀ n < N, ‖u (n + 1) - (u n + dt • D (u n) f)‖ ≤ M * dt ^ 2)
    (hPred : ∀ n < N, uTF (n + 1) = uTF n + dt • G (uTF n) f)
    (hLip : ∀ v₁ v₂, ‖G v₁ f - G v₂ f‖ ≤ C * ‖v₁ - v₂‖)
    (hApprox : ∀ n < N, ‖G (u n) f - D (u n) f‖ ≤ eps)
    {n : ℕ} (hn : n ≤ N) :
    ‖uTF n - u n‖ ≤
      (1 + C * dt) ^ n * ‖uTF 0 - u 0‖ +
        ((eps + M * dt) / C) * ((1 + C * dt) ^ n - 1) := by
  have ha : 0 ≤ 1 + C * dt := by positivity
  have hgron := discrete_gronwall_step_affine_pow (E := fun k ↦ ‖uTF k - u k‖)
    (a := C * dt) (b := (eps + M * dt) * dt) (M := N) ha
    (fun k hk ↦ tf_one_step_error hdt.le (hExact k hk) (hPred k hk) hLip (hApprox k hk)) n hn
  have hne : 1 + C * dt ≠ 1 := by
    have : 0 < C * dt := mul_pos hC hdt
    linarith
  have hgeom : ∑ j ∈ Finset.range n, (1 + C * dt) ^ j = ((1 + C * dt) ^ n - 1) / (C * dt) := by
    rw [geom_sum_eq hne]
    ring
  rw [hgeom] at hgron
  have hdt_ne : dt ≠ 0 := hdt.ne'
  have hC_ne : C ≠ 0 := hC.ne'
  have hsimp : (eps + M * dt) * dt * (((1 + C * dt) ^ n - 1) / (C * dt)) =
      ((eps + M * dt) / C) * ((1 + C * dt) ^ n - 1) := by
    field_simp [hdt_ne, hC_ne]
  linarith

/-- Pointwise exponential horizon bound for teacher forcing at any step `n ≤ N` with
`N * dt = T`:
$\|\hat{u}_n^{\mathrm{TF}} - u_n\| \le e^{CT} \|\hat{u}_0^{\mathrm{TF}} - u_0\| +
\frac{e^{CT} - 1}{C}(\epsilon + M \Delta t)$. -/
theorem tf_error_exp_bound {D G : U → F → U} {f : F} {u uTF : ℕ → U}
    {T dt C eps M : ℝ} {N : ℕ}
    (hdt : 0 < dt) (hC : 0 < C) (heps : 0 ≤ eps) (hM : 0 ≤ M)
    (hN : (N : ℝ) * dt = T)
    (hExact : ∀ n < N, ‖u (n + 1) - (u n + dt • D (u n) f)‖ ≤ M * dt ^ 2)
    (hPred : ∀ n < N, uTF (n + 1) = uTF n + dt • G (uTF n) f)
    (hLip : ∀ v₁ v₂, ‖G v₁ f - G v₂ f‖ ≤ C * ‖v₁ - v₂‖)
    (hApprox : ∀ n < N, ‖G (u n) f - D (u n) f‖ ≤ eps)
    {n : ℕ} (hn : n ≤ N) :
    ‖uTF n - u n‖ ≤
      Real.exp (C * T) * ‖uTF 0 - u 0‖ +
        ((Real.exp (C * T) - 1) / C) * (eps + M * dt) := by
  have hpow := tf_error_pow_bound hdt hC hExact hPred hLip hApprox hn
  have h1le : 1 ≤ 1 + C * dt := by linarith [mul_pos hC hdt]
  have hpow_le_N : (1 + C * dt) ^ n ≤ (1 + C * dt) ^ N :=
    pow_le_pow_right₀ h1le hn
  have hexp_step : 1 + C * dt ≤ Real.exp (C * dt) := by
    linarith [Real.add_one_le_exp (C * dt)]
  have hpow_le_exp : (1 + C * dt) ^ N ≤ Real.exp (C * T) := by
    calc (1 + C * dt) ^ N
        ≤ (Real.exp (C * dt)) ^ N := pow_le_pow_left₀ (by positivity) hexp_step N
      _ = Real.exp ((N : ℝ) * (C * dt)) := by rw [← Real.exp_nat_mul]
      _ = Real.exp (C * ((N : ℝ) * dt)) := by ring_nf
      _ = Real.exp (C * T) := by rw [hN]
  have hbound : (1 + C * dt) ^ n ≤ Real.exp (C * T) := hpow_le_N.trans hpow_le_exp
  have ht1 : (1 + C * dt) ^ n * ‖uTF 0 - u 0‖ ≤ Real.exp (C * T) * ‖uTF 0 - u 0‖ :=
    mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
  have hcoeff_nonneg : 0 ≤ (eps + M * dt) / C := by positivity
  have ht2 : ((eps + M * dt) / C) * ((1 + C * dt) ^ n - 1) ≤
      ((Real.exp (C * T) - 1) / C) * (eps + M * dt) := by
    have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hbound 1) hcoeff_nonneg
    linarith [show ((eps + M * dt) / C) * (Real.exp (C * T) - 1) =
      ((Real.exp (C * T) - 1) / C) * (eps + M * dt) by ring]
  linarith

/-- **Theorem 1, Part (i) (Teacher Forcing Error Bound)**:
$\max_{0 \le n \le N} \|\hat{u}_n^{\mathrm{TF}} - u_n\| \le
e^{CT} \|\hat{u}_0^{\mathrm{TF}} - u_0\| + \frac{e^{CT} - 1}{C}(\epsilon + M \Delta t)$. -/
theorem theorem_error_estimate_tf {D G : U → F → U} {f : F} {u uTF : ℕ → U}
    {T dt C eps M : ℝ} {N : ℕ}
    (hdt : 0 < dt) (hC : 0 < C) (heps : 0 ≤ eps) (hM : 0 ≤ M)
    (hN : (N : ℝ) * dt = T)
    (hExact : ∀ n < N, ‖u (n + 1) - (u n + dt • D (u n) f)‖ ≤ M * dt ^ 2)
    (hPred : ∀ n < N, uTF (n + 1) = uTF n + dt • G (uTF n) f)
    (hLip : ∀ v₁ v₂, ‖G v₁ f - G v₂ f‖ ≤ C * ‖v₁ - v₂‖)
    (hApprox : ∀ n < N, ‖G (u n) f - D (u n) f‖ ≤ eps) :
    horizonMaxError uTF u N ≤
      Real.exp (C * T) * ‖uTF 0 - u 0‖ +
        ((Real.exp (C * T) - 1) / C) * (eps + M * dt) :=
  (horizonMaxError_le_iff _ _ _ _).mpr fun _ hn ↦
    tf_error_exp_bound hdt hC heps hM hN hExact hPred hLip hApprox hn

/-- Recurrent training (RNO) single-step error recurrence:
$e_{n+1}^{\mathrm{RNO}} \le e_n^{\mathrm{RNO}} + (\epsilon + M \Delta t) \Delta t$. -/
theorem rno_one_step_error {D G : U → F → U} {f : F} {u uRNO : ℕ → U}
    {dt eps M : ℝ} (hdt : 0 ≤ dt) {n : ℕ}
    (hExact : ‖u (n + 1) - (u n + dt • D (u n) f)‖ ≤ M * dt ^ 2)
    (hPred : uRNO (n + 1) = uRNO n + dt • G (uRNO n) f)
    (hRolloutApprox : ‖G (uRNO n) f - D (u n) f‖ ≤ eps) :
    ‖uRNO (n + 1) - u (n + 1)‖ ≤ ‖uRNO n - u n‖ + (eps + M * dt) * dt := by
  have hbase := error_recurrence_base hdt hExact hPred
  have hmul : dt * ‖G (uRNO n) f - D (u n) f‖ ≤ dt * eps :=
    mul_le_mul_of_nonneg_left hRolloutApprox hdt
  linarith [show dt * eps + M * dt ^ 2 = (eps + M * dt) * dt by ring]

/-- Unrolled linear step bound for recurrent training (RNO) at step `n ≤ N`:
$e_n^{\mathrm{RNO}} \le e_0^{\mathrm{RNO}} + n \Delta t (\epsilon + M \Delta t)$. -/
theorem rno_error_step_bound {D G : U → F → U} {f : F} {u uRNO : ℕ → U}
    {dt eps M : ℝ} {N : ℕ} (hdt : 0 ≤ dt)
    (hExact : ∀ n < N, ‖u (n + 1) - (u n + dt • D (u n) f)‖ ≤ M * dt ^ 2)
    (hPred : ∀ n < N, uRNO (n + 1) = uRNO n + dt • G (uRNO n) f)
    (hRolloutApprox : ∀ n < N, ‖G (uRNO n) f - D (u n) f‖ ≤ eps)
    {n : ℕ} (hn : n ≤ N) :
    ‖uRNO n - u n‖ ≤ ‖uRNO 0 - u 0‖ + (n : ℝ) * dt * (eps + M * dt) := by
  induction n with
  | zero => simp
  | succ k ih =>
    have hkN : k < N := Nat.lt_of_succ_le hn
    have hstep := rno_one_step_error hdt (hExact k hkN) (hPred k hkN) (hRolloutApprox k hkN)
    have hprev := ih hkN.le
    push_cast
    linarith [show ((k : ℝ) + 1) * dt * (eps + M * dt) =
      (k : ℝ) * dt * (eps + M * dt) + (eps + M * dt) * dt by ring]

/-- Pointwise linear horizon bound for recurrent training (RNO) at any step `n ≤ N` with
`N * dt = T`:
$\|\hat{u}_n^{\mathrm{RNO}} - u_n\| \le \|\hat{u}_0^{\mathrm{RNO}} - u_0\| +
T (\epsilon + M \Delta t)$. -/
theorem rno_error_horizon_bound {D G : U → F → U} {f : F} {u uRNO : ℕ → U}
    {T dt eps M : ℝ} {N : ℕ}
    (hdt : 0 ≤ dt) (heps : 0 ≤ eps) (hM : 0 ≤ M) (hN : (N : ℝ) * dt = T)
    (hExact : ∀ n < N, ‖u (n + 1) - (u n + dt • D (u n) f)‖ ≤ M * dt ^ 2)
    (hPred : ∀ n < N, uRNO (n + 1) = uRNO n + dt • G (uRNO n) f)
    (hRolloutApprox : ∀ n < N, ‖G (uRNO n) f - D (u n) f‖ ≤ eps)
    {n : ℕ} (hn : n ≤ N) :
    ‖uRNO n - u n‖ ≤ ‖uRNO 0 - u 0‖ + T * (eps + M * dt) := by
  have hstep := rno_error_step_bound hdt hExact hPred hRolloutApprox hn
  have hndt : (n : ℝ) * dt ≤ T := by
    calc (n : ℝ) * dt ≤ (N : ℝ) * dt := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdt
      _ = T := hN
  have hprod : (n : ℝ) * dt * (eps + M * dt) ≤ T * (eps + M * dt) :=
    mul_le_mul_of_nonneg_right hndt (by positivity)
  linarith

/-- **Theorem 1, Part (ii) (Recurrent Training Error Bound)**:
$\max_{0 \le n \le N} \|\hat{u}_n^{\mathrm{RNO}} - u_n\| \le
\|\hat{u}_0^{\mathrm{RNO}} - u_0\| + T (\epsilon + M \Delta t)$. -/
theorem theorem_error_estimate_rno {D G : U → F → U} {f : F} {u uRNO : ℕ → U}
    {T dt eps M : ℝ} {N : ℕ}
    (hdt : 0 ≤ dt) (heps : 0 ≤ eps) (hM : 0 ≤ M) (hN : (N : ℝ) * dt = T)
    (hExact : ∀ n < N, ‖u (n + 1) - (u n + dt • D (u n) f)‖ ≤ M * dt ^ 2)
    (hPred : ∀ n < N, uRNO (n + 1) = uRNO n + dt • G (uRNO n) f)
    (hRolloutApprox : ∀ n < N, ‖G (uRNO n) f - D (u n) f‖ ≤ eps) :
    horizonMaxError uRNO u N ≤ ‖uRNO 0 - u 0‖ + T * (eps + M * dt) :=
  (horizonMaxError_le_iff _ _ _ _).mpr fun _ hn ↦
    rno_error_horizon_bound hdt heps hM hN hExact hPred hRolloutApprox hn

/-- **Theorem 1 (Error Bounds for Teacher Forcing vs. Recurrent Training)**:
Under the Euler truncation bound $\|u_{n+1} - (u_n + \Delta t\,\mathcal{D}(u_n, f))\| \le
M \Delta t^2$ on a grid $N \Delta t = T$, teacher forcing exhibits exponential horizon error growth
$e^{CT}\|\hat{u}_0^{\mathrm{TF}} - u_0\| + \frac{e^{CT}-1}{C}(\epsilon + M \Delta t)$, whereas
recurrent training achieves linear horizon error growth
$\|\hat{u}_0^{\mathrm{RNO}} - u_0\| + T(\epsilon + M \Delta t)$. -/
theorem theorem_error_estimate_comparison {D G_TF G_RNO : U → F → U} {f : F}
    {u uTF uRNO : ℕ → U} {T dt C eps M : ℝ} {N : ℕ}
    (hdt : 0 < dt) (hC : 0 < C) (heps : 0 ≤ eps) (hM : 0 ≤ M)
    (hN : (N : ℝ) * dt = T)
    (hExact : ∀ n < N, ‖u (n + 1) - (u n + dt • D (u n) f)‖ ≤ M * dt ^ 2)
    (hTF_step : ∀ n < N, uTF (n + 1) = uTF n + dt • G_TF (uTF n) f)
    (hLip : ∀ v₁ v₂, ‖G_TF v₁ f - G_TF v₂ f‖ ≤ C * ‖v₁ - v₂‖)
    (hTF_approx : ∀ n < N, ‖G_TF (u n) f - D (u n) f‖ ≤ eps)
    (hRNO_step : ∀ n < N, uRNO (n + 1) = uRNO n + dt • G_RNO (uRNO n) f)
    (hRNO_approx : ∀ n < N, ‖G_RNO (uRNO n) f - D (u n) f‖ ≤ eps) :
    horizonMaxError uTF u N ≤
      Real.exp (C * T) * ‖uTF 0 - u 0‖ +
        ((Real.exp (C * T) - 1) / C) * (eps + M * dt) ∧
    horizonMaxError uRNO u N ≤ ‖uRNO 0 - u 0‖ + T * (eps + M * dt) :=
  ⟨theorem_error_estimate_tf hdt hC heps hM hN hExact hTF_step hLip hTF_approx,
   theorem_error_estimate_rno hdt.le heps hM hN hExact hRNO_step hRNO_approx⟩

/-- **Theorem 1 (Time-Dependent Forcing Generalization)**: extension of
`theorem_error_estimate_comparison` to step-varying external forcing `f_{n+1}` (`f : ℕ → F`). -/
theorem theorem_error_estimate_comparison_timeDep {D G_TF G_RNO : U → F → U} {f : ℕ → F}
    {u uTF uRNO : ℕ → U} {T dt C eps M : ℝ} {N : ℕ}
    (hdt : 0 < dt) (hC : 0 < C) (heps : 0 ≤ eps) (hM : 0 ≤ M)
    (hN : (N : ℝ) * dt = T)
    (hExact : ∀ n < N, ‖u (n + 1) - (u n + dt • D (u n) (f (n + 1)))‖ ≤ M * dt ^ 2)
    (hTF_step : ∀ n < N, uTF (n + 1) = uTF n + dt • G_TF (uTF n) (f (n + 1)))
    (hLip : ∀ n < N, ∀ v₁ v₂, ‖G_TF v₁ (f (n + 1)) - G_TF v₂ (f (n + 1))‖ ≤ C * ‖v₁ - v₂‖)
    (hTF_approx : ∀ n < N, ‖G_TF (u n) (f (n + 1)) - D (u n) (f (n + 1))‖ ≤ eps)
    (hRNO_step : ∀ n < N, uRNO (n + 1) = uRNO n + dt • G_RNO (uRNO n) (f (n + 1)))
    (hRNO_approx : ∀ n < N, ‖G_RNO (uRNO n) (f (n + 1)) - D (u n) (f (n + 1))‖ ≤ eps) :
    horizonMaxError uTF u N ≤
      Real.exp (C * T) * ‖uTF 0 - u 0‖ +
        ((Real.exp (C * T) - 1) / C) * (eps + M * dt) ∧
    horizonMaxError uRNO u N ≤ ‖uRNO 0 - u 0‖ + T * (eps + M * dt) := by
  refine ⟨(horizonMaxError_le_iff _ _ _ _).mpr fun n hn ↦ ?_,
    (horizonMaxError_le_iff _ _ _ _).mpr fun n hn ↦ ?_⟩
  · have ha : 0 ≤ 1 + C * dt := by positivity
    have hgron := discrete_gronwall_step_affine_pow (E := fun k ↦ ‖uTF k - u k‖)
      (a := C * dt) (b := (eps + M * dt) * dt) (M := N) ha
      (fun k hk ↦ tf_one_step_error hdt.le (hExact k hk) (hTF_step k hk) (hLip k hk)
        (hTF_approx k hk)) n hn
    have hne : 1 + C * dt ≠ 1 := by linarith [mul_pos hC hdt]
    have hgeom : ∑ j ∈ Finset.range n, (1 + C * dt) ^ j = ((1 + C * dt) ^ n - 1) / (C * dt) := by
      rw [geom_sum_eq hne]; ring
    rw [hgeom] at hgron
    have hdt_ne : dt ≠ 0 := hdt.ne'
    have hC_ne : C ≠ 0 := hC.ne'
    have hsimp : (eps + M * dt) * dt * (((1 + C * dt) ^ n - 1) / (C * dt)) =
        ((eps + M * dt) / C) * ((1 + C * dt) ^ n - 1) := by field_simp [hdt_ne, hC_ne]
    have h1le : 1 ≤ 1 + C * dt := by linarith [mul_pos hC hdt]
    have hexp_step : 1 + C * dt ≤ Real.exp (C * dt) := by
      linarith [Real.add_one_le_exp (C * dt)]
    have hbound : (1 + C * dt) ^ n ≤ Real.exp (C * T) := by
      calc (1 + C * dt) ^ n ≤ (1 + C * dt) ^ N := pow_le_pow_right₀ h1le hn
        _ ≤ (Real.exp (C * dt)) ^ N := pow_le_pow_left₀ (by positivity) hexp_step N
        _ = Real.exp ((N : ℝ) * (C * dt)) := by rw [← Real.exp_nat_mul]
        _ = Real.exp (C * ((N : ℝ) * dt)) := by ring_nf
        _ = Real.exp (C * T) := by rw [hN]
    have ht1 : (1 + C * dt) ^ n * ‖uTF 0 - u 0‖ ≤ Real.exp (C * T) * ‖uTF 0 - u 0‖ :=
      mul_le_mul_of_nonneg_right hbound (norm_nonneg _)
    have hcoeff_nonneg : 0 ≤ (eps + M * dt) / C := by positivity
    have ht2 : ((eps + M * dt) / C) * ((1 + C * dt) ^ n - 1) ≤
        ((Real.exp (C * T) - 1) / C) * (eps + M * dt) := by
      have hmul := mul_le_mul_of_nonneg_left (sub_le_sub_right hbound 1) hcoeff_nonneg
      linarith [show ((eps + M * dt) / C) * (Real.exp (C * T) - 1) =
        ((Real.exp (C * T) - 1) / C) * (eps + M * dt) by ring]
    linarith
  · have hstep : ∀ m ≤ N, ‖uRNO m - u m‖ ≤ ‖uRNO 0 - u 0‖ + (m : ℝ) * dt * (eps + M * dt) := by
      intro m
      induction m with
      | zero => intro _; simp
      | succ k ih =>
        intro hk
        have hkN : k < N := Nat.lt_of_succ_le hk
        have h1 := rno_one_step_error hdt.le (hExact k hkN) (hRNO_step k hkN) (hRNO_approx k hkN)
        have hprev := ih hkN.le
        push_cast
        linarith [show ((k : ℝ) + 1) * dt * (eps + M * dt) =
          (k : ℝ) * dt * (eps + M * dt) + (eps + M * dt) * dt by ring]
    have hndt : (n : ℝ) * dt ≤ T := by
      calc (n : ℝ) * dt ≤ (N : ℝ) * dt := mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hn) hdt.le
        _ = T := hN
    have hprod : (n : ℝ) * dt * (eps + M * dt) ≤ T * (eps + M * dt) :=
      mul_le_mul_of_nonneg_right hndt (by positivity)
    linarith [hstep n hn]

/-- Quantitative separation: for any $C > 0$, $T > 0$, $e_0 \ge 0$, and $\eta \ge 0$ with
$e_0 > 0$ or $\eta > 0$, the RNO linear upper bound is strictly tighter than the teacher-forcing
exponential upper bound. -/
theorem rno_bound_lt_tf_bound {C T e0 eta : ℝ} (hC : 0 < C) (hT : 0 < T)
    (he0 : 0 ≤ e0) (heta : 0 ≤ eta) (hpos : 0 < e0 ∨ 0 < eta) :
    e0 + T * eta < Real.exp (C * T) * e0 + ((Real.exp (C * T) - 1) / C) * eta := by
  have hCT : C * T ≠ 0 := mul_ne_zero hC.ne' hT.ne'
  have hexp_gt : C * T + 1 < Real.exp (C * T) := Real.add_one_lt_exp hCT
  have hexp_gt_one : 1 < Real.exp (C * T) := by linarith [mul_pos hC hT]
  have hT_lt : T < (Real.exp (C * T) - 1) / C := by
    rw [lt_div_iff₀ hC]
    linarith
  rcases hpos with he0_pos | heta_pos
  · have h1 : e0 < Real.exp (C * T) * e0 := by nlinarith
    have h2 : T * eta ≤ ((Real.exp (C * T) - 1) / C) * eta :=
      mul_le_mul_of_nonneg_right hT_lt.le heta
    linarith
  · have h1 : e0 ≤ Real.exp (C * T) * e0 := by nlinarith
    have h2 : T * eta < ((Real.exp (C * T) - 1) / C) * eta :=
      mul_lt_mul_of_pos_right hT_lt heta_pos
    linarith

end ErrorPropagationProofs

/-! ### 3. Mean Relative $L^2$ Error Metric (Appendix D.3) -/

section ErrorMetric

/-- Mean relative $L^2$ error
$\frac{1}{N} \sum_{i=0}^{N-1} \frac{\|\hat{y}^{(i)} - y^{(i)}\|}{\|y^{(i)}\|}$
across `N` test trajectories/samples. -/
noncomputable def meanRelativeL2Error {U : Type*} [NormedAddCommGroup U]
    (N : ℕ) (yHat y : ℕ → U) : ℝ :=
  (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, ‖yHat i - y i‖ / ‖y i‖

lemma meanRelativeL2Error_def {U : Type*} [NormedAddCommGroup U]
    (N : ℕ) (yHat y : ℕ → U) :
    meanRelativeL2Error N yHat y =
      (1 / (N : ℝ)) * ∑ i ∈ Finset.range N, ‖yHat i - y i‖ / ‖y i‖ := by rfl

/-- `meanRelativeL2Error` is always nonnegative. -/
theorem meanRelativeL2Error_nonneg {U : Type*} [NormedAddCommGroup U] (N : ℕ) (yHat y : ℕ → U) :
    0 ≤ meanRelativeL2Error N yHat y := by
  unfold meanRelativeL2Error
  refine mul_nonneg (by positivity) (Finset.sum_nonneg fun i _ ↦ ?_)
  exact div_nonneg (norm_nonneg _) (norm_nonneg _)

/-- `meanRelativeL2Error` vanishes when predictions match ground truth. -/
@[simp]
theorem meanRelativeL2Error_self {U : Type*} [NormedAddCommGroup U] (N : ℕ) (y : ℕ → U) :
    meanRelativeL2Error N y y = 0 := by
  simp [meanRelativeL2Error]

/-- `meanRelativeL2Error` is invariant under nonzero scalar rescaling of nonvanishing ground-truth
targets. -/
theorem meanRelativeL2Error_smul {U : Type*} [NormedAddCommGroup U] [NormedSpace ℝ U]
    (N : ℕ) (yHat y : ℕ → U) {c : ℝ} (hc : c ≠ 0) (hy : ∀ i < N, y i ≠ 0) :
    meanRelativeL2Error N (fun i ↦ c • yHat i) (fun i ↦ c • y i) =
      meanRelativeL2Error N yHat y := by
  unfold meanRelativeL2Error
  congr 1
  refine Finset.sum_congr rfl fun i hi ↦ ?_
  have hyi : ‖y i‖ ≠ 0 := norm_ne_zero_iff.mpr (hy i (Finset.mem_range.mp hi))
  have hc_abs : |c| ≠ 0 := abs_ne_zero.mpr hc
  rw [← smul_sub, norm_smul, norm_smul, Real.norm_eq_abs]
  field_simp [hc_abs, hyi]

end ErrorMetric

attribute [nolint defsWithUnderscore]
  eulerStep IsEulerSequence teacherForcingLoss autoregressiveRollout
  rnoTrajectoryLoss horizonMaxError meanRelativeL2Error

end Papers.arxiv_2505_20721
