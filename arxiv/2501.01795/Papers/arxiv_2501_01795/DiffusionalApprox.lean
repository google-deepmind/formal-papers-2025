module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. O. Mchedlov-Petrosyan, L. N. Davydov,
   "Kinetic Model of the Emergence of Autocatalysis", arXiv:2501.01795 (v1),
   https://arxiv.org/abs/2501.01795. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2501_01795.Basic

import Mathlib.Analysis.Calculus.Taylor
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Sqrt

/-!
# Diffusional Approximation for the Master Equation

Formalization of Section 3 of P. O. Mchedlov-Petrosyan and L. N. Davydov (`arXiv:2501.01795v1`)
under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_01795.jumpParamTransition`,
  `Papers.arxiv_2501_01795.kramersMoyalDrift`, `Papers.arxiv_2501_01795.kramersMoyalDiff`:
  Jump-length transition integral `(3.3)` and Kramers-Moyal jump moments `(3.7)`.
* `Papers.arxiv_2501_01795.isDiffusionalPDESol`,
  `Papers.arxiv_2501_01795.const_kramersMoyal_eq_diffusionalRHS`:
  Constant-coefficient nonlinear diffusional PDE `(3.9)`–`(3.11)`.
* `Papers.arxiv_2501_01795.diffFourierSol`:
  Exact Fourier-space solution `(3.21)`.
* `Papers.arxiv_2501_01795.diffMeanFormula`,
  `Papers.arxiv_2501_01795.diffSecondMomentFormula`,
  `Papers.arxiv_2501_01795.diffDispersionFormula`:
  Mean productivity `(3.22)`, second moment `(3.23)`, dispersion `(3.24)`, and Gaussian
  non-monotonicity `(3.25)`–`(3.29)`.
* `Papers.arxiv_2501_01795.diffRealSol`, `Papers.arxiv_2501_01795.diffDiracSol`:
  Exact real-space solutions `(3.30)` and `(3.31)` solving `(3.11)` classically on
  `ℝ × Set.Ioi 0`.

## Source correspondence

* Section 3, equations `(3.1)`–`(3.31)` in `main.tex`
  (`arXiv:2501.01795v1`).

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2501_01795

open Real Complex MeasureTheory Filter Set
open scoped Topology FourierTransform NNReal ENNReal ProbabilityTheory

section KramersMoyal

/-- Jump-length transition integral `(3.3)`:
`(∫ r, w(x - r, r) f(x - r) dr) - f(x) ∫ r, w(x, -r) dr`. -/
@[nolint defsWithUnderscore]
noncomputable def jumpParamTransition (wJump : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) : ℝ :=
  (∫ r : ℝ, wJump (x - r) r * f (x - r)) - f x * ∫ r : ℝ, wJump x (-r)

/-- Unfolding lemma for `jumpParamTransition`. -/
theorem jumpParamTransition_def (wJump : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (x : ℝ) :
    jumpParamTransition wJump f x = (∫ r : ℝ, wJump (x - r) r * f (x - r)) -
      f x * ∫ r : ℝ, wJump x (-r) := by unfold jumpParamTransition; rfl

/-- Equivalence `(3.2)`–`(3.3)` between the state-to-state transition integral `(3.1)` and
the jump-length parametrization `jumpParamTransition` when `wCond y z = wJump z (y - z)`. -/
theorem integral_transition_eq_jumpParamTransition (wCond wJump : ℝ → ℝ → ℝ)
    (f : ℝ → ℝ) (x : ℝ) (hw : ∀ y z : ℝ, wCond y z = wJump z (y - z))
    (h_int1 : Integrable (fun r : ℝ ↦ wJump (x - r) r * f (x - r)))
    (h_int2 : Integrable (fun r : ℝ ↦ wJump x (-r))) :
    (∫ x' : ℝ, (wCond x x' * f x' - wCond x' x * f x)) = jumpParamTransition wJump f x := by
  have h1 : Integrable (fun x' ↦ wJump x' (x - x') * f x') :=
    (by simpa [sub_sub_cancel] using h_int1.comp_sub_left x)
  have h2 : Integrable (fun x' ↦ wJump x (x' - x) * f x) :=
    (by simpa [neg_sub] using (h_int2.comp_sub_left x).mul_const (f x))
  rw [show (fun x' ↦ wCond x x' * f x' - wCond x' x * f x) = fun x' ↦
      wJump x' (x - x') * f x' - wJump x (x' - x) * f x from funext fun x' ↦ by rw [hw, hw],
    integral_sub h1 h2, jumpParamTransition_def]
  refine congr_arg₂ (· - ·)
    (by simpa [sub_sub_cancel] using
      integral_sub_left_eq_self (fun r ↦ wJump (x - r) r * f (x - r)) volume x)
    (by rw [integral_mul_const, mul_comm _ (f x)]; congr 1
        simpa [neg_sub] using integral_sub_left_eq_self (fun r ↦ wJump x (-r)) volume x)

/-- First jump-length moment `φ(x) = ∫ r w(x, r) dr` from `(3.7)`. -/
@[nolint defsWithUnderscore] noncomputable def kramersMoyalDrift (wJump : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ r : ℝ, r * wJump x r
/-- Unfolding lemma for `kramersMoyalDrift`. -/
theorem kramersMoyalDrift_def (wJump : ℝ → ℝ → ℝ) (x : ℝ) :
    kramersMoyalDrift wJump x = ∫ r : ℝ, r * wJump x r := by unfold kramersMoyalDrift; rfl
/-- Second jump-length moment `ψ(x) = ∫ r² w(x, r) dr` from `(3.7)`. -/
@[nolint defsWithUnderscore] noncomputable def kramersMoyalDiff (wJump : ℝ → ℝ → ℝ) (x : ℝ) : ℝ :=
  ∫ r : ℝ, r ^ 2 * wJump x r

/-- Unfolding lemma for `kramersMoyalDiff`. -/
theorem kramersMoyalDiff_def (wJump : ℝ → ℝ → ℝ) (x : ℝ) :
    kramersMoyalDiff wJump x = ∫ r : ℝ, r ^ 2 * wJump x r := by unfold kramersMoyalDiff; rfl

private theorem contDiff_two_deriv_differentiable {φ : ℝ → ℝ} (hφ : ContDiff ℝ 2 φ) :
    Differentiable ℝ (deriv φ) :=
  (contDiff_succ_iff_deriv.mp (show ContDiff ℝ ((1 : WithTop ℕ∞) + 1) φ by
    rwa [show ((1 : WithTop ℕ∞) + 1) = 2 by norm_num])).2.2.differentiable (by simp)

/-- Pointwise 2nd-order Taylor expansion `(3.4)` of `y ↦ wJump y r * f y` at `x - r`
with explicit Lagrange remainder. -/
theorem kramersMoyal_taylor_pointwise (wJump : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (x r : ℝ)
    (hg : ContDiff ℝ 2 (fun y : ℝ ↦ wJump y r * f y)) :
    ∃ c ∈ Set.uIcc (x - r) x,
      wJump (x - r) r * f (x - r) = wJump x r * f x - r * deriv (fun y : ℝ ↦ wJump y r * f y) x +
        (1 / 2 : ℝ) * r ^ 2 * iteratedDeriv 2 (fun y : ℝ ↦ wJump y r * f y) x +
        (1 / 2 : ℝ) * r ^ 2 * (iteratedDeriv 2 (fun y : ℝ ↦ wJump y r * f y) c -
          iteratedDeriv 2 (fun y : ℝ ↦ wJump y r * f y) x) := by
  set φ : ℝ → ℝ := fun y ↦ wJump y r * f y
  by_cases hr : r = 0
  · exact ⟨x, Set.right_mem_uIcc, by simp [hr]⟩
  have hne : x ≠ x - r := fun h ↦ hr (by linarith)
  have hu : UniqueDiffOn ℝ (Set.uIcc x (x - r)) := uniqueDiffOn_Icc (min_lt_max.mpr hne)
  have hφ1 : ContDiff ℝ 1 φ := hg.of_le (by norm_num)
  have hd1 : DifferentiableOn ℝ (iteratedDerivWithin 1 φ (Set.uIcc x (x - r)))
      (Set.uIoo x (x - r)) := ((contDiff_two_deriv_differentiable hg).differentiableOn.mono
    Set.Ioo_subset_Icc_self).congr fun y hy ↦ by rw [iteratedDerivWithin_eq_iteratedDeriv hu
    hφ1.contDiffAt (Set.Ioo_subset_Icc_self hy), iteratedDeriv_one]
  obtain ⟨c, hcm, hrem⟩ := taylor_mean_remainder_lagrange hne hφ1.contDiffOn hd1
  have hc' : c ∈ Set.uIcc x (x - r) := Set.Ioo_subset_Icc_self hcm
  have ht1 : taylorWithinEval φ 1 (Set.uIcc x (x - r)) x (x - r) = φ x - r * deriv φ x := by
    rw [taylorWithinEval_succ, taylor_within_zero_eval]
    simp [iteratedDerivWithin_eq_iteratedDeriv hu hφ1.contDiffAt Set.left_mem_uIcc]; ring
  rw [ht1, show (1 + 1 : ℕ) = 2 from rfl,
    iteratedDerivWithin_eq_iteratedDeriv hu ((hg.contDiffAt).of_le le_rfl) hc'] at hrem
  refine ⟨c, Set.uIcc_comm (x - r) x ▸ hc', ?_⟩
  dsimp only [φ] at hrem; rw [sub_eq_iff_eq_add.mp hrem]; norm_num [Nat.factorial]; ring

private theorem aestronglyMeasurable_deriv_of_ball {F : ℝ → ℝ → ℝ} {x δ y : ℝ}
    (hy : y ∈ Metric.ball x δ) (hFm : ∀ y' ∈ Metric.ball x δ, AEStronglyMeasurable (F y') volume)
    (hFd : ∀ r : ℝ, DifferentiableAt ℝ (fun y' : ℝ ↦ F y' r) y) :
    AEStronglyMeasurable (fun r : ℝ ↦ deriv (fun y' : ℝ ↦ F y' r) y) volume := by
  obtain ⟨ε, hε, hsub⟩ := Metric.mem_nhds_iff.mp (Metric.isOpen_ball.mem_nhds hy)
  let seq : ℕ → ℝ := fun n ↦ (ε / 2) / ((n : ℝ) + 1)
  have hmem (n : ℕ) : y + seq n ∈ Metric.ball x δ := hsub (by
    rw [Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, Real.norm_eq_abs,
      abs_of_pos (by positivity : 0 < seq n)]
    exact (div_le_self (half_pos hε).le (by linarith [Nat.cast_nonneg (α := ℝ) n])).trans_lt
      (half_lt_self hε))
  refine aestronglyMeasurable_of_tendsto_ae atTop (fun n ↦ ((hFm _ (hmem n)).sub
      (hFm y hy)).const_mul (seq n)⁻¹) (Eventually.of_forall fun r ↦ by
    simpa only [seq, Function.comp_def, smul_eq_mul, Pi.sub_apply] using
      (hFd r).hasDerivAt.tendsto_slope_zero.comp (tendsto_nhdsWithin_iff.mpr
        ⟨tendsto_const_nhds.div_atTop
          (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds),
        Eventually.of_forall fun n ↦ (by positivity : 0 < seq n).ne'⟩))

private theorem hasDerivAt_integral_ball_at {G : ℝ → ℝ → ℝ} {x δ y₀ : ℝ}
    (hy₀ : y₀ ∈ Metric.ball x δ) (hGm : ∀ y ∈ Metric.ball x δ, AEStronglyMeasurable (G y) volume)
    (hGi : Integrable (G y₀)) (hGd : ∀ r : ℝ, ∀ y ∈ Metric.ball x δ, DifferentiableAt ℝ (G · r) y)
    {B : ℝ → ℝ} (hBi : Integrable B)
    (hB : ∀ᵐ r : ℝ ∂volume, ∀ y ∈ Metric.ball x δ, ‖deriv (fun y' ↦ G y' r) y‖ ≤ B r) :
    AEStronglyMeasurable (fun r : ℝ ↦ deriv (fun y' ↦ G y' r) y₀) volume ∧
      Integrable (fun r : ℝ ↦ deriv (fun y' ↦ G y' r) y₀) ∧
      HasDerivAt (fun y : ℝ ↦ ∫ r : ℝ, G y r) (∫ r : ℝ, deriv (fun y' ↦ G y' r) y₀) y₀ := by
  have hm := aestronglyMeasurable_deriv_of_ball hy₀ hGm (fun r ↦ hGd r y₀ hy₀)
  have hd := hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.isOpen_ball.mem_nhds hy₀)
    (eventually_nhds_iff.mpr ⟨Metric.ball x δ, hGm, Metric.isOpen_ball, hy₀⟩)
    hGi hm hB hBi (Eventually.of_forall fun r y hy ↦ (hGd r y hy).hasDerivAt)
  exact ⟨hm, hd.1, hd.2⟩

/-- Kramers-Moyal 2nd-order integral identity `(3.5)`–`(3.7)`: under `C^2` regularity and
dominated differentiation under the integral, integrating the 2nd-order Taylor approximation
of `(3.3)` produces `-∂_x(φ(x) f(x)) + (1/2) ∂_x^2(ψ(x) f(x))`. -/
theorem kramersMoyal_taylor_integral_eq (wJump : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (x δ : ℝ) (hδ : 0 < δ)
    (hf : ContDiff ℝ 2 f) (hw_diff : ∀ r : ℝ, ContDiff ℝ 2 (fun y : ℝ ↦ wJump y r))
    (hw_meas : ∀ y ∈ Metric.ball x δ, AEStronglyMeasurable (fun r : ℝ ↦ wJump y r) volume)
    (h_int0 : Integrable (fun r : ℝ ↦ wJump x r * f x))
    (h_int1 : Integrable (fun r : ℝ ↦ r * wJump x r * f x))
    (h_int2 : ∀ y ∈ Metric.ball x δ, Integrable (fun r : ℝ ↦ r ^ 2 * wJump y r * f y))
    (B₁ B₂₁ B₂₂ : ℝ → ℝ) (hB₁_int : Integrable B₁) (hB₁ : ∀ᵐ r : ℝ ∂volume, ∀ y ∈ Metric.ball x δ,
      ‖deriv (fun y' : ℝ ↦ r * wJump y' r * f y') y‖ ≤ B₁ r) (hB₂₁_int : Integrable B₂₁)
    (hB₂₁ : ∀ᵐ r : ℝ ∂volume, ∀ y ∈ Metric.ball x δ,
      ‖deriv (fun y' : ℝ ↦ r ^ 2 * wJump y' r * f y') y‖ ≤ B₂₁ r) (hB₂₂_int : Integrable B₂₂)
    (hB₂₂ : ∀ᵐ r : ℝ ∂volume, ∀ y ∈ Metric.ball x δ,
      ‖iteratedDeriv 2 (fun y' : ℝ ↦ r ^ 2 * wJump y' r * f y') y‖ ≤ B₂₂ r) :
    (∫ r : ℝ, (wJump x r * f x - r * deriv (fun y : ℝ ↦ wJump y r * f y) x +
        (1 / 2 : ℝ) * r ^ 2 * iteratedDeriv 2 (fun y : ℝ ↦ wJump y r * f y) x -
        wJump x (-r) * f x)) = -deriv (fun y : ℝ ↦ kramersMoyalDrift wJump y * f y) x +
      (1 / 2 : ℝ) * iteratedDeriv 2 (fun y : ℝ ↦ kramersMoyalDiff wJump y * f y) x := by
  let F₁ (y r : ℝ) := r * wJump y r * f y; let F₂ (y r : ℝ) := r ^ 2 * wJump y r * f y
  have hcd (r : ℝ) : ContDiff ℝ 2 (fun y ↦ F₁ y r) ∧ ContDiff ℝ 2 (fun y ↦ F₂ y r) :=
    ⟨(contDiff_const.mul (hw_diff r)).mul hf, (contDiff_const.mul (hw_diff r)).mul hf⟩
  have hx : x ∈ Metric.ball x δ := Metric.mem_ball_self hδ
  have hd1 := hasDerivAt_integral_ball_at (G := F₁) hx
    (fun y hy ↦ (continuous_id.aestronglyMeasurable.mul (hw_meas y hy)).mul_const (f y)) h_int1
    (fun r y _ ↦ (hcd r).1.differentiable (by norm_num) y) hB₁_int hB₁
  have hd2 := fun y hy ↦ hasDerivAt_integral_ball_at (G := F₂) hy
    (fun y' hy' ↦ ((continuous_pow 2).aestronglyMeasurable.mul (hw_meas y' hy')).mul_const (f y'))
    (h_int2 y hy) (fun r y' _ ↦ (hcd r).2.differentiable (by norm_num) y') hB₂₁_int hB₂₁
  have hd22 := hasDerivAt_integral_ball_at (G := fun y r ↦ deriv (fun y' ↦ F₂ y' r) y) hx
    (fun y hy ↦ (hd2 y hy).1) (hd2 x hx).2.1
    (fun r y _ ↦ contDiff_two_deriv_differentiable (hcd r).2 y) hB₂₂_int (by
      filter_upwards [hB₂₂] with r hr y hy
      have h := hr y hy; rw [iteratedDeriv_succ, iteratedDeriv_one] at h; exact h)
  have h_F₁ : (fun y ↦ ∫ r, F₁ y r) = fun y ↦ kramersMoyalDrift wJump y * f y := funext fun y ↦
    by rw [kramersMoyalDrift_def, mul_comm, ← integral_const_mul]; congr with r; ring
  have h_F₂ : (fun y ↦ ∫ r, F₂ y r) = fun y ↦ kramersMoyalDiff wJump y * f y := funext fun y ↦
    by rw [kramersMoyalDiff_def, mul_comm, ← integral_const_mul]; congr with r; ring
  have h_dF₁ (r : ℝ) : deriv (fun y' ↦ F₁ y' r) x = r * deriv (fun y ↦ wJump y r * f y) x := by
    rw [show (fun y' ↦ F₁ y' r) = fun y' ↦ r * (wJump y' r * f y') from funext fun _ ↦
      mul_assoc _ _ _, deriv_const_mul _ (((hw_diff r).mul hf).differentiable (by norm_num) x)]
  have h_iF₂ (r : ℝ) : deriv (fun y' ↦ deriv (fun y'' ↦ F₂ y'' r) y') x =
      r ^ 2 * iteratedDeriv 2 (fun y ↦ wJump y r * f y) x := by
    rw [show deriv (fun y' ↦ deriv (fun y'' ↦ F₂ y'' r) y') x =
          iteratedDeriv 2 (fun y' ↦ F₂ y' r) x by rw [iteratedDeriv_succ, iteratedDeriv_one],
      show (fun y' ↦ F₂ y' r) = fun y' ↦ r ^ 2 * (wJump y' r * f y') from funext fun _ ↦
        mul_assoc _ _ _, iteratedDeriv_const_mul_field]
  have h_drift : deriv (fun y ↦ kramersMoyalDrift wJump y * f y) x =
      ∫ r, r * deriv (fun y ↦ wJump y r * f y) x := by
    rw [← h_F₁, hd1.2.2.deriv]; congr with r; exact h_dF₁ r
  have h_diff : iteratedDeriv 2 (fun y ↦ kramersMoyalDiff wJump y * f y) x =
      ∫ r, r ^ 2 * iteratedDeriv 2 (fun y ↦ wJump y r * f y) x := by
    have h_ev : deriv (fun y ↦ kramersMoyalDiff wJump y * f y) =ᶠ[𝓝 x]
        fun y ↦ ∫ r, deriv (fun y' ↦ F₂ y' r) y := by
      rw [← h_F₂]; exact eventually_nhds_iff.mpr
        ⟨Metric.ball x δ, fun y hy ↦ (hd2 y hy).2.2.deriv, Metric.isOpen_ball, hx⟩
    rw [iteratedDeriv_succ, iteratedDeriv_one, h_ev.deriv_eq, hd22.2.2.deriv]
    congr with r; exact h_iF₂ r
  have hi1' := hd1.2.1.congr (Eventually.of_forall h_dF₁)
  have hi2' : Integrable (fun r ↦ (1 / 2 : ℝ) * r ^ 2 *
      iteratedDeriv 2 (fun y ↦ wJump y r * f y) x) := by
    simpa [mul_assoc] using (hd22.2.1.congr (Eventually.of_forall h_iF₂)).const_mul (1 / 2 : ℝ)
  have hi_sub : Integrable (fun r ↦ wJump x r * f x - r * deriv (fun y ↦ wJump y r * f y) x) :=
    h_int0.sub hi1'
  have hi_add : Integrable (fun r ↦ wJump x r * f x - r * deriv (fun y ↦ wJump y r * f y) x +
      (1 / 2 : ℝ) * r ^ 2 * iteratedDeriv 2 (fun y ↦ wJump y r * f y) x) := hi_sub.add hi2'
  rw [integral_sub hi_add h_int0.comp_neg, integral_add hi_sub hi2', integral_sub h_int0 hi1',
    integral_neg_eq_self (fun r ↦ wJump x r * f x) volume, ← h_drift]
  simp_rw [mul_assoc (1 / 2 : ℝ)]; rw [integral_const_mul, ← h_diff]; ring

/-- Equation `(3.8)`: adding the reaction term `k (x - ∫ y f(y) dy) f(x)` to the
2nd-order Kramers-Moyal transition integral yields the Fokker-Planck master equation RHS. -/
theorem kramersMoyal_master_rhs (k : ℝ) (wJump : ℝ → ℝ → ℝ) (f : ℝ → ℝ) (x δ : ℝ) (hδ : 0 < δ)
    (hf : ContDiff ℝ 2 f) (hw_diff : ∀ r : ℝ, ContDiff ℝ 2 (fun y : ℝ ↦ wJump y r))
    (hw_meas : ∀ y ∈ Metric.ball x δ, AEStronglyMeasurable (fun r : ℝ ↦ wJump y r) volume)
    (h_int0 : Integrable (fun r : ℝ ↦ wJump x r * f x))
    (h_int1 : Integrable (fun r : ℝ ↦ r * wJump x r * f x))
    (h_int2 : ∀ y ∈ Metric.ball x δ, Integrable (fun r : ℝ ↦ r ^ 2 * wJump y r * f y))
    (B₁ B₂₁ B₂₂ : ℝ → ℝ) (hB₁_int : Integrable B₁) (hB₁ : ∀ᵐ r : ℝ ∂volume, ∀ y ∈ Metric.ball x δ,
      ‖deriv (fun y' : ℝ ↦ r * wJump y' r * f y') y‖ ≤ B₁ r) (hB₂₁_int : Integrable B₂₁)
    (hB₂₁ : ∀ᵐ r : ℝ ∂volume, ∀ y ∈ Metric.ball x δ,
      ‖deriv (fun y' : ℝ ↦ r ^ 2 * wJump y' r * f y') y‖ ≤ B₂₁ r) (hB₂₂_int : Integrable B₂₂)
    (hB₂₂ : ∀ᵐ r : ℝ ∂volume, ∀ y ∈ Metric.ball x δ,
      ‖iteratedDeriv 2 (fun y' : ℝ ↦ r ^ 2 * wJump y' r * f y') y‖ ≤ B₂₂ r) :
    k * (x - ∫ y : ℝ, y * f y) * f x + (∫ r : ℝ, (wJump x r * f x - r *
        deriv (fun y : ℝ ↦ wJump y r * f y) x + (1 / 2 : ℝ) * r ^ 2 *
        iteratedDeriv 2 (fun y : ℝ ↦ wJump y r * f y) x - wJump x (-r) * f x)) =
      k * (x - ∫ y : ℝ, y * f y) * f x - deriv (fun y : ℝ ↦ kramersMoyalDrift wJump y * f y) x +
        (1 / 2 : ℝ) * iteratedDeriv 2 (fun y : ℝ ↦ kramersMoyalDiff wJump y * f y) x := by
  rw [kramersMoyal_taylor_integral_eq wJump f x δ hδ hf hw_diff hw_meas h_int0 h_int1 h_int2
    B₁ B₂₁ B₂₂ hB₁_int hB₁ hB₂₁_int hB₂₁ hB₂₂_int hB₂₂]; ring

end KramersMoyal

section DiffusionalPDE

/-- Classical solution predicate for the constant-coefficient diffusional PDE `(3.9)`–`(3.11)`:
on time domain `T`, `∫ y, f y t = 1`, `z ↦ z f(z, t)` is integrable, and
`∂_t f(x, t) = k(x - γ(t)) f(x, t) - ν ∂_x f(x, t) + ζ ∂_x^2 f(x, t)` where
`γ(t) = ∫ z, z f(z, t)`. -/
@[nolint defsWithUnderscore]
def isDiffusionalPDESol (k ν ζ : ℝ) (f : ℝ → ℝ → ℝ) (T : Set ℝ) : Prop :=
  ∀ t ∈ T, (∫ y : ℝ, f y t = 1) ∧ Integrable (fun z : ℝ ↦ z * f z t) ∧ ∀ x : ℝ,
    DifferentiableAt ℝ (fun τ : ℝ ↦ f x τ) t ∧ DifferentiableAt ℝ (fun y : ℝ ↦ f y t) x ∧
    DifferentiableAt ℝ (deriv (fun y : ℝ ↦ f y t)) x ∧ deriv (fun τ : ℝ ↦ f x τ) t =
      k * (x - ∫ z : ℝ, z * f z t) * f x t - ν * deriv (fun y : ℝ ↦ f y t) x +
        ζ * iteratedDeriv 2 (fun y : ℝ ↦ f y t) x

/-- Characterization lemma for `isDiffusionalPDESol`. -/
theorem isDiffusionalPDESol_iff (k ν ζ : ℝ) (f : ℝ → ℝ → ℝ) (T : Set ℝ) :
    isDiffusionalPDESol k ν ζ f T ↔ ∀ t ∈ T, (∫ y : ℝ, f y t = 1) ∧
      Integrable (fun z : ℝ ↦ z * f z t) ∧ ∀ x : ℝ,
      DifferentiableAt ℝ (fun τ : ℝ ↦ f x τ) t ∧ DifferentiableAt ℝ (fun y : ℝ ↦ f y t) x ∧
      DifferentiableAt ℝ (deriv (fun y : ℝ ↦ f y t)) x ∧ deriv (fun τ : ℝ ↦ f x τ) t =
        k * (x - ∫ z : ℝ, z * f z t) * f x t - ν * deriv (fun y : ℝ ↦ f y t) x +
          ζ * iteratedDeriv 2 (fun y : ℝ ↦ f y t) x := by unfold isDiffusionalPDESol; rfl

/-- Constant-moment specialization `(3.9)`–`(3.11)`: when `φ(x) = ν` and `ψ(x) = 2ζ` are
independent of `x`, the Kramers-Moyal RHS `(3.8)` simplifies to the diffusional PDE `(3.11)`. -/
theorem const_kramersMoyal_eq_diffusionalRHS (k ν ζ x : ℝ) {wJump : ℝ → ℝ → ℝ} {g : ℝ → ℝ}
    (hg : ContDiff ℝ 2 g) (hφ : ∀ y : ℝ, kramersMoyalDrift wJump y = ν)
    (hψ : ∀ y : ℝ, kramersMoyalDiff wJump y = 2 * ζ) :
    k * (x - ∫ y : ℝ, y * g y) * g x - deriv (fun y : ℝ ↦ kramersMoyalDrift wJump y * g y) x +
        (1 / 2 : ℝ) * iteratedDeriv 2 (fun y : ℝ ↦ kramersMoyalDiff wJump y * g y) x =
      k * (x - ∫ y : ℝ, y * g y) * g x - ν * deriv g x + ζ * iteratedDeriv 2 g x := by
  simp_rw [hφ, hψ]
  rw [deriv_const_mul _ (hg.differentiable (by norm_num) x), iteratedDeriv_const_mul_field]; ring

end DiffusionalPDE

section FourierReduction

private theorem two_pi_complex_ne_zero' : (2 * π : ℂ) ≠ 0 :=
  mul_ne_zero two_ne_zero (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero)

private theorem hasDerivAt_ofReal_comp {g : ℝ → ℝ} {g' x : ℝ} (h : HasDerivAt g g' x) :
    HasDerivAt (fun y : ℝ ↦ (g y : ℂ)) (g' : ℂ) x := by
  simpa [Function.comp_def, Complex.real_smul] using
    (Complex.ofRealCLM.hasDerivAt (x := g x)).scomp x h

private theorem hasDerivAt_comp_add_const {f : ℂ → ℂ} {f' c ω : ℂ}
    (hf : HasDerivAt f f' (ω + c)) : HasDerivAt (fun w : ℂ ↦ f (w + c)) f' ω := by
  simpa [Function.comp_def] using hf.comp ω ((hasDerivAt_id ω).add_const c)

private theorem hasDerivAt_comp_affine_real {f : ℂ → ℂ} {f' ω c : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' (ω + c * (t : ℂ))) :
    HasDerivAt (fun τ : ℝ ↦ f (ω + c * (τ : ℂ))) (c * f') t := by
  simpa [Function.comp_def, Complex.real_smul, mul_comm] using
    hf.scomp t (((Complex.ofRealCLM.hasDerivAt (x := t)).const_mul c).const_add ω)

private theorem hasDerivAt_comp_mul_real {f : ℂ → ℂ} {f' c : ℂ} {t : ℝ}
    (hf : HasDerivAt f f' (c * (t : ℂ))) :
    HasDerivAt (fun τ : ℝ ↦ f (c * (τ : ℂ))) (c * f') t := by
  simpa [zero_add] using hasDerivAt_comp_affine_real (ω := 0) (by simpa [zero_add] using hf)

/-- Integration by parts `(3.12)` for `fourierRep` of a derivative:
`(2π)⁻¹ ∫ exp(-iωx) g'(x) dx = iω F(ω)`. -/
theorem fourierRep_deriv {g g' : ℝ → ℝ} {ω : ℂ} (hderiv : ∀ x : ℝ, HasDerivAt g (g' x) x)
    (hg : Integrable (fun x : ℝ ↦ Complex.exp (-I * ω * x) * (g x : ℂ)))
    (hg' : Integrable (fun x : ℝ ↦ Complex.exp (-I * ω * x) * (g' x : ℂ)))
    (hbot : Tendsto (fun x : ℝ ↦ Complex.exp (-I * ω * x) * (g x : ℂ)) atBot (𝓝 0))
    (htop : Tendsto (fun x : ℝ ↦ Complex.exp (-I * ω * x) * (g x : ℂ)) atTop (𝓝 0)) :
    (2 * π : ℂ)⁻¹ * ∫ x : ℝ, Complex.exp (-I * ω * x) * (g' x : ℂ) = I * ω * fourierRep g ω := by
  have hH (x : ℝ) : HasDerivAt (fun y : ℝ ↦ Complex.exp (-I * ω * y) * (g y : ℂ))
      ((-I * ω) * (Complex.exp (-I * ω * x) * (g x : ℂ)) +
        Complex.exp (-I * ω * x) * (g' x : ℂ)) x := by
    have h1 : HasDerivAt (fun y : ℝ ↦ -I * ω * (y : ℂ)) (-I * ω) x := by
      simpa using (Complex.ofRealCLM.hasDerivAt (x := x)).const_mul (-I * ω)
    exact (h1.cexp.mul (hasDerivAt_ofReal_comp (hderiv x))).congr_deriv (by ring)
  have hz := integral_of_hasDerivAt_of_tendsto hH ((hg.const_mul (-I * ω)).add hg') hbot htop
  rw [sub_self, integral_add (hg.const_mul (-I * ω)) hg', integral_const_mul] at hz
  rw [show ∫ x : ℝ, Complex.exp (-I * ω * x) * (g' x : ℂ) = I * ω *
    ∫ x : ℝ, Complex.exp (-I * ω * x) * (g x : ℂ) by linear_combination hz, fourierRep_def]; ring

/-- Integration by parts `(3.12)` for `fourierRep` of a second derivative:
`(2π)⁻¹ ∫ exp(-iωx) g''(x) dx = -ω² F(ω)`. -/
theorem fourierRep_second_deriv {g : ℝ → ℝ} {ω : ℂ} (hg_diff : ∀ x : ℝ, DifferentiableAt ℝ g x)
    (hg'_diff : ∀ x : ℝ, DifferentiableAt ℝ (deriv g) x)
    (hg : Integrable (fun x : ℝ ↦ Complex.exp (-I * ω * x) * (g x : ℂ)))
    (hg' : Integrable (fun x : ℝ ↦ Complex.exp (-I * ω * x) * ((deriv g x : ℝ) : ℂ)))
    (hg'' : Integrable (fun x : ℝ ↦ Complex.exp (-I * ω * x) * ((iteratedDeriv 2 g x : ℝ) : ℂ)))
    (hbot : Tendsto (fun x : ℝ ↦ Complex.exp (-I * ω * x) * (g x : ℂ)) atBot (𝓝 0))
    (htop : Tendsto (fun x : ℝ ↦ Complex.exp (-I * ω * x) * (g x : ℂ)) atTop (𝓝 0))
    (hbot' : Tendsto (fun x : ℝ ↦ Complex.exp (-I * ω * x) * ((deriv g x : ℝ) : ℂ)) atBot (𝓝 0))
    (htop' : Tendsto (fun x : ℝ ↦ Complex.exp (-I * ω * x) * ((deriv g x : ℝ) : ℂ)) atTop (𝓝 0)) :
    (2 * π : ℂ)⁻¹ * ∫ x : ℝ, Complex.exp (-I * ω * x) * ((iteratedDeriv 2 g x : ℝ) : ℂ) =
      -(ω ^ 2) * fourierRep g ω := by
  have h1 := fourierRep_deriv (fun x ↦ (hg_diff x).hasDerivAt) hg hg' hbot htop
  have h2 := fourierRep_deriv (g := deriv g) (g' := iteratedDeriv 2 g) (fun x ↦ by
    rw [iteratedDeriv_succ, iteratedDeriv_one]; exact (hg'_diff x).hasDerivAt)
    hg' hg'' hbot' htop'
  rw [h2, fourierRep_def, h1]; ring_nf; rw [Complex.I_sq]; ring

/-- Fourier transform of `x g(x)` equals `i ∂_ω F(ω)` up to the `k` factor `(3.12)`. -/
theorem I_mul_k_mul_deriv_fourierRep {g : ℝ → ℝ}
    (hg_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * g z)) (k : ℝ) (ω : ℂ) :
    I * k * deriv (fourierRep g) ω =
      k * ((2 * π : ℂ)⁻¹ * ∫ x : ℝ, Complex.exp (-I * ω * x) * ((x * g x : ℝ) : ℂ)) := by
  rw [(hasDerivAt_fourierRep g hg_exp ω).deriv, show ∫ x : ℝ, (-I * (x : ℂ)) *
      Complex.exp (-I * ω * x) * (g x : ℂ) = (-I) * ∫ x : ℝ, Complex.exp (-I * ω * x) *
      ((x * g x : ℝ) : ℂ) by rw [← integral_const_mul]; congr with x; push_cast; ring]
  ring_nf; rw [Complex.I_sq]; ring

/-- Derivation of the Fourier PDE `(3.12)` from the real-space diffusional PDE `(3.11)`:
`∂_t F(ω, t) = i k ∂_ω F(ω, t) - (k γ(t) + i ν ω + ζ ω²) F(ω, t)`. -/
theorem isDiffusionalPDESol_fourierPDE {k ν ζ : ℝ} {f : ℝ → ℝ → ℝ} {T : Set ℝ}
    (hf_sol : isDiffusionalPDESol k ν ζ f T) {t δ : ℝ} (ht : t ∈ T) (hδ : 0 < δ) (ω : ℂ)
    (hf_diff_τ : ∀ τ ∈ Metric.ball t δ, ∀ x : ℝ, DifferentiableAt ℝ (fun u : ℝ ↦ f x u) τ)
    (hf_meas_τ : ∀ τ ∈ Metric.ball t δ, AEStronglyMeasurable (fun x : ℝ ↦ f x τ) volume)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f z t))
    (hf'_int : Integrable (fun x : ℝ ↦ Complex.exp (-I * ω * x) *
      ((deriv (fun y : ℝ ↦ f y t) x : ℝ) : ℂ)))
    (hf''_int : Integrable (fun x : ℝ ↦ Complex.exp (-I * ω * x) *
      ((iteratedDeriv 2 (fun y : ℝ ↦ f y t) x : ℝ) : ℂ)))
    (hbot : Tendsto (fun x : ℝ ↦ Complex.exp (-I * ω * x) * (f x t : ℂ)) atBot (𝓝 0))
    (htop : Tendsto (fun x : ℝ ↦ Complex.exp (-I * ω * x) * (f x t : ℂ)) atTop (𝓝 0))
    (hbot' : Tendsto (fun x : ℝ ↦ Complex.exp (-I * ω * x) *
      ((deriv (fun y : ℝ ↦ f y t) x : ℝ) : ℂ)) atBot (𝓝 0))
    (htop' : Tendsto (fun x : ℝ ↦ Complex.exp (-I * ω * x) *
      ((deriv (fun y : ℝ ↦ f y t) x : ℝ) : ℂ)) atTop (𝓝 0))
    (B : ℝ → ℝ) (hB_int : Integrable B) (hB : ∀ᵐ x : ℝ ∂volume, ∀ τ ∈ Metric.ball t δ,
      ‖Complex.exp (-I * ω * x) * ((deriv (fun u : ℝ ↦ f x u) τ : ℝ) : ℂ)‖ ≤ B x) :
    HasDerivAt (fun τ : ℝ ↦ fourierRep (fun x : ℝ ↦ f x τ) ω)
      (I * k * deriv (fourierRep (fun x : ℝ ↦ f x t)) ω -
        ((k : ℂ) * ((∫ z : ℝ, z * f z t : ℝ) : ℂ) + I * ν * ω + ζ * ω ^ 2) *
          fourierRep (fun x : ℝ ↦ f x t) ω) t := by
  have hpde := (isDiffusionalPDESol_iff k ν ζ f T).mp hf_sol t ht
  set γ : ℝ := ∫ z : ℝ, z * f z t; let e : ℝ → ℂ := fun x ↦ Complex.exp (-I * ω * x)
  have hFm (τ : ℝ) (hτ : τ ∈ Metric.ball t δ) :
      AEStronglyMeasurable (fun x : ℝ ↦ e x * (f x τ : ℂ)) volume :=
    ((continuous_const.mul Complex.continuous_ofReal).cexp).aestronglyMeasurable.mul
      (Complex.continuous_ofReal.comp_aestronglyMeasurable (hf_meas_τ τ hτ))
  have hi0 : Integrable (fun x : ℝ ↦ e x * (f x t : ℂ)) := by
    simpa [e] using integrable_pow_mul_cexp_mul (fun x ↦ f x t) hf_exp 0 ω
  have hxi : Integrable (fun x : ℝ ↦ e x * ((x * f x t : ℝ) : ℂ)) :=
    (integrable_pow_mul_cexp_mul (fun x ↦ f x t) hf_exp 1 ω).congr
      (Eventually.of_forall fun x ↦ by simp [e, mul_assoc, mul_left_comm, mul_comm])
  let g1 (x : ℝ) : ℂ := (k : ℂ) * (e x * ((x * f x t : ℝ) : ℂ))
  let g2 (x : ℝ) : ℂ := ((k : ℂ) * (γ : ℂ)) * (e x * (f x t : ℂ))
  let g3 (x : ℝ) : ℂ := (ν : ℂ) * (e x * ((deriv (fun y : ℝ ↦ f y t) x : ℝ) : ℂ))
  let g4 (x : ℝ) : ℂ := (ζ : ℂ) * (e x * ((iteratedDeriv 2 (fun y : ℝ ↦ f y t) x : ℝ) : ℂ))
  have hteq : (fun x : ℝ ↦ e x * ((deriv (fun u : ℝ ↦ f x u) t : ℝ) : ℂ)) =
      fun x : ℝ ↦ g1 x - g2 x - g3 x + g4 x := by
    ext x; dsimp [g1, g2, g3, g4]; rw [(hpde.2.2 x).2.2.2]; push_cast; ring
  have hg1 : Integrable g1 := hxi.const_mul _; have hg2 : Integrable g2 := hi0.const_mul _
  have hg3 : Integrable g3 := hf'_int.const_mul _; have hg4 := hf''_int.const_mul (ζ : ℂ)
  have ht1 : Integrable (fun x ↦ g1 x - g2 x) := hg1.sub hg2
  have ht2 : Integrable (fun x ↦ g1 x - g2 x - g3 x) := ht1.sub hg3
  have hti : Integrable (fun x : ℝ ↦ e x * ((deriv (fun u : ℝ ↦ f x u) t : ℝ) : ℂ)) :=
    hteq ▸ ht2.add hg4
  have hdF : HasDerivAt (fun τ : ℝ ↦ fourierRep (fun x : ℝ ↦ f x τ) ω)
      ((2 * π : ℂ)⁻¹ * ∫ x : ℝ, e x * ((deriv (fun u : ℝ ↦ f x u) t : ℝ) : ℂ)) t := by
    simpa [fourierRep_def, e] using (hasDerivAt_integral_of_dominated_loc_of_deriv_le
      (Metric.ball_mem_nhds t hδ) (eventually_nhds_iff.mpr ⟨Metric.ball t δ, hFm,
        Metric.isOpen_ball, Metric.mem_ball_self hδ⟩) hi0 hti.aestronglyMeasurable hB hB_int
      (Eventually.of_forall fun x τ hτ ↦ (hasDerivAt_ofReal_comp
        (hf_diff_τ τ hτ x).hasDerivAt).const_mul _)).2.const_mul _
  refine hdF.congr_deriv ?_
  have hibp1 := fourierRep_deriv (fun x ↦ (hpde.2.2 x).2.1.hasDerivAt) hi0 hf'_int hbot htop
  have hibp2 := fourierRep_second_deriv (fun x ↦ (hpde.2.2 x).2.1) (fun x ↦ (hpde.2.2 x).2.2.1)
    hi0 hf'_int hf''_int hbot htop hbot' htop'
  rw [hteq, integral_add ht2 hg4, integral_sub ht1 hg3, integral_sub hg1 hg2]
  dsimp only [g1, g2, g3, g4, e]; rw [integral_const_mul, integral_const_mul, integral_const_mul,
    integral_const_mul, mul_add, mul_sub, mul_sub, mul_left_comm (2 * π : ℂ)⁻¹ (k : ℂ),
    ← I_mul_k_mul_deriv_fourierRep hf_exp k ω, mul_left_comm (2 * π : ℂ)⁻¹
    ((k : ℂ) * (γ : ℂ)), ← fourierRep_def, mul_left_comm (2 * π : ℂ)⁻¹ (ν : ℂ), hibp1,
    mul_left_comm (2 * π : ℂ)⁻¹ (ζ : ℂ), hibp2]; ring

/-- Characteristic substitution `(3.13)`–`(3.14)`: `F(ω, t) = u(ω, t) exp(-k Γ(t) +
(ν / (2k)) ω² + (ζ / (3ki)) ω³)` solves `(3.12)` if and only if `∂_t u = i k ∂_ω u`. -/
theorem char_substitution_iff {k ν ζ : ℝ} (hk : k ≠ 0) {F u : ℂ → ℝ → ℂ} {Γ γ : ℝ → ℝ}
    {ω : ℂ} {t : ℝ} {u_t u_ω : ℂ} (hΓ : HasDerivAt Γ (γ t) t)
    (hF : ∀ w : ℂ, ∀ τ : ℝ, F w τ = u w τ * Complex.exp (-(k : ℂ) * (Γ τ : ℂ) +
      ((ν : ℂ) / (2 * (k : ℂ))) * w ^ 2 + ((ζ : ℂ) / (3 * (k : ℂ) * I)) * w ^ 3))
    (hut : HasDerivAt (fun τ : ℝ ↦ u ω τ) u_t t) (huω : HasDerivAt (fun w : ℂ ↦ u w t) u_ω ω) :
    (deriv (fun τ : ℝ ↦ F ω τ) t = I * k * deriv (fun w : ℂ ↦ F w t) ω -
        ((k : ℂ) * (γ t : ℂ) + I * ν * ω + ζ * ω ^ 2) * F ω t) ↔ u_t = I * k * u_ω := by
  let c₁ := (ν : ℂ) / (2 * (k : ℂ)); let c₂ := (ζ : ℂ) / (3 * (k : ℂ) * I)
  let E (w : ℂ) (τ : ℝ) := Complex.exp (-(k : ℂ) * (Γ τ : ℂ) + c₁ * w ^ 2 + c₂ * w ^ 3)
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hEt : HasDerivAt (fun τ ↦ E ω τ) ((-(k : ℂ) * (γ t : ℂ)) * E ω t) t := by
    simpa [E, add_assoc, mul_comm] using (((hasDerivAt_ofReal_comp hΓ).const_mul
      (-(k : ℂ))).add_const (c₁ * ω ^ 2 + c₂ * ω ^ 3)).cexp
  have hEω : HasDerivAt (fun w ↦ E w t)
      ((((ν : ℂ) / (k : ℂ)) * ω + ((ζ : ℂ) / ((k : ℂ) * I)) * ω ^ 2) * E ω t) ω :=
    (((((hasDerivAt_pow 2 ω).const_mul c₁).const_add (-(k : ℂ) * (Γ t : ℂ))).add
      ((hasDerivAt_pow 3 ω).const_mul c₂)).cexp).congr_deriv
      (by dsimp [E, c₁, c₂]; field_simp [hkC, Complex.I_ne_zero])
  have hFt : HasDerivAt (fun τ ↦ F ω τ) ((u_t - (k : ℂ) * (γ t : ℂ) * u ω t) * E ω t) t :=
    ((hut.mul hEt).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ hF ω τ)
  have hFω : HasDerivAt (fun w ↦ F w t) ((u_ω + (((ν : ℂ) / (k : ℂ)) * ω +
      ((ζ : ℂ) / ((k : ℂ) * I)) * ω ^ 2) * u ω t) * E ω t) ω :=
    ((huω.mul hEω).congr_deriv (by ring)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ hF w t)
  rw [hFt.deriv, hFω.deriv, hF ω t, show I * k * ((u_ω + (((ν : ℂ) / (k : ℂ)) * ω +
        ((ζ : ℂ) / ((k : ℂ) * I)) * ω ^ 2) * u ω t) * E ω t) -
      ((k : ℂ) * (γ t : ℂ) + I * ν * ω + ζ * ω ^ 2) * (u ω t * E ω t) =
      (I * k * u_ω - (k : ℂ) * (γ t : ℂ) * u ω t) * E ω t by
    dsimp [E]; field_simp [hkC, Complex.I_ne_zero]; ring, mul_left_inj' (Complex.exp_ne_zero _)]
  exact ⟨fun h ↦ by linear_combination h, fun h ↦ by rw [h]⟩

/-- Traveling-wave solution `u(ω, t) = ρ(ω + i k t)` satisfies the transport equation `(3.14)`. -/
theorem traveling_wave_solves_transport {k : ℝ} {ρ : ℂ → ℂ} {ρ' ω : ℂ} {t : ℝ}
    (hρ : HasDerivAt ρ ρ' (ω + I * k * t)) :
    HasDerivAt (fun τ : ℝ ↦ ρ (ω + I * k * τ)) (I * k * ρ') t ∧
      HasDerivAt (fun w : ℂ ↦ ρ (w + I * k * t)) ρ' ω := by
  refine ⟨?_, hasDerivAt_comp_add_const hρ⟩
  simpa [mul_assoc] using
    hasDerivAt_comp_affine_real (ω := ω) (c := I * k) (by simpa [mul_assoc] using hρ)

/-- Derivative formula `(3.15)` at `ω = 0` for `F(ω, t) = ρ(ω + i k t) exp(...)`. -/
theorem deriv_char_ansatz_zero {k ν ζ : ℝ} {ρ : ℂ → ℂ} {Γ : ℝ → ℝ} {ρ' : ℂ} {t : ℝ}
    (hρ : HasDerivAt ρ ρ' (I * k * t)) :
    HasDerivAt (fun ω : ℂ ↦ ρ (ω + I * k * t) *
        Complex.exp (-(k : ℂ) * (Γ t : ℂ) + ((ν : ℂ) / (2 * (k : ℂ))) * ω ^ 2 +
          ((ζ : ℂ) / (3 * (k : ℂ) * I)) * ω ^ 3))
      (ρ' * Complex.exp (-(k : ℂ) * (Γ t : ℂ))) 0 := by
  have hE : HasDerivAt (fun ω : ℂ ↦ Complex.exp (-(k : ℂ) * (Γ t : ℂ) +
      ((ν : ℂ) / (2 * (k : ℂ))) * ω ^ 2 + ((ζ : ℂ) / (3 * (k : ℂ) * I)) * ω ^ 3)) 0 0 :=
    (((((hasDerivAt_pow 2 (0 : ℂ)).const_mul _).const_add _).add
      ((hasDerivAt_pow 3 (0 : ℂ)).const_mul _)).cexp).congr_deriv (by simp)
  exact ((hasDerivAt_comp_add_const (by simpa using hρ)).mul hE).congr_deriv (by simp)

/-- Equations `(3.17)`–`(3.18)` for `R(t) = exp(k Γ(t))`: from `(2πi)⁻¹ γ(t) = ρ'(ikt) e^{-kΓ(t)}`
we obtain `(ik)⁻¹ R'(t) = 2π ρ'(ikt)` and hence `R(t) = 1 - 2π ρ(0) + 2π ρ(ikt)`. -/
theorem R_ode_and_explicit {k : ℝ} (hk : k ≠ 0) {Γ γ : ℝ → ℝ} {ρ ρ' : ℂ → ℂ} (hΓ0 : Γ 0 = 0)
    (hΓ : ∀ τ : ℝ, HasDerivAt Γ (γ τ) τ) (hρ : ∀ y : ℂ, HasDerivAt ρ (ρ' y) y)
    (h_match : ∀ τ : ℝ, (γ τ : ℂ) =
      2 * π * I * ρ' (I * k * τ) * Complex.exp (-(k : ℂ) * (Γ τ : ℂ))) (t : ℝ) :
    (I * k)⁻¹ * deriv (fun τ : ℝ ↦ Complex.exp ((k : ℂ) * (Γ τ : ℂ))) t = 2 * π * ρ' (I * k * t) ∧
      Complex.exp ((k : ℂ) * (Γ t : ℂ)) = 1 - 2 * π * ρ 0 + 2 * π * ρ (I * k * t) := by
  let R (τ : ℝ) := Complex.exp ((k : ℂ) * (Γ τ : ℂ))
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  have hR (τ : ℝ) : HasDerivAt R (2 * π * I * k * ρ' (I * k * τ)) τ := by
    refine ((hasDerivAt_ofReal_comp (hΓ τ)).const_mul (k : ℂ)).cexp.congr_deriv ?_
    rw [h_match τ, show Complex.exp ((k : ℂ) * (Γ τ : ℂ)) * ((k : ℂ) * (2 * π * I *
        ρ' (I * k * τ) * Complex.exp (-(k : ℂ) * (Γ τ : ℂ)))) = 2 * π * I * k * ρ' (I * k * τ) *
        (Complex.exp (-(k : ℂ) * (Γ τ : ℂ)) * Complex.exp ((k : ℂ) * (Γ τ : ℂ))) by ring,
      ← Complex.exp_add]; simp [neg_mul]
  refine ⟨by rw [(hR t).deriv]; field_simp [Complex.I_ne_zero, hkC], ?_⟩
  let D (τ : ℝ) := R τ - (1 - 2 * π * ρ 0 + 2 * π * ρ (I * k * τ))
  have hD (τ : ℝ) : HasDerivAt D 0 τ := by
    have hρc : HasDerivAt (fun u : ℝ ↦ ρ (I * (k : ℂ) * (u : ℂ))) (I * k * ρ' (I * k * τ)) τ := by
      simpa [mul_assoc] using hasDerivAt_comp_mul_real (c := I * k)
        (by simpa [mul_assoc] using hρ (I * k * τ))
    exact ((hR τ).sub ((hρc.const_mul (2 * π : ℂ)).const_add _)).congr_deriv (by ring)
  have hc := is_const_of_deriv_eq_zero (fun τ ↦ (hD τ).differentiableAt)
    (fun τ ↦ (hD τ).deriv) t 0
  rw [show D 0 = 0 by simp [D, R, hΓ0]] at hc; exact sub_eq_zero.mp hc

/-- Auxiliary function `ρ(y)` from `(3.20)`:
`ρ(y) = F₀(y) * exp(-(ν / (2k)) y² + (i ζ / (3k)) y³)`. -/
@[nolint defsWithUnderscore] noncomputable def diffRho (k ν ζ : ℝ) (f₀ : ℝ → ℝ) (y : ℂ) : ℂ :=
  fourierRep f₀ y *
    Complex.exp (-((ν : ℂ) / (2 * (k : ℂ))) * y ^ 2 + ((I * ζ) / (3 * (k : ℂ))) * y ^ 3)
/-- Unfolding lemma for `diffRho`. -/
theorem diffRho_def (k ν ζ : ℝ) (f₀ : ℝ → ℝ) (y : ℂ) :
    diffRho k ν ζ f₀ y = fourierRep f₀ y * Complex.exp (-((ν : ℂ) / (2 * (k : ℂ))) * y ^ 2 +
      ((I * ζ) / (3 * (k : ℂ))) * y ^ 3) := by unfold diffRho; rfl
/-- Normalization `ρ(0) = F₀(0) = (2π)⁻¹` from `(3.20)` and `(1.1)`. -/
theorem diffRho_zero {f₀ : ℝ → ℝ} (hf_int1 : ∫ z : ℝ, f₀ z = 1) (k ν ζ : ℝ) :
    diffRho k ν ζ f₀ 0 = (2 * π : ℂ)⁻¹ := by rw [diffRho_def, fourierRep_zero, hf_int1]; simp

/-- Exact Fourier-space solution `(3.21)` of the diffusional PDE `(3.11)`:
`F(ω, t) = (F₀(ω + ikt) / (2π F₀(ikt))) exp(-iω(νt + ζkt²) - ζω²t)`. -/
@[nolint defsWithUnderscore]
noncomputable def diffFourierSol (k ν ζ : ℝ) (f₀ : ℝ → ℝ) (ω : ℂ) (t : ℝ) : ℂ :=
  (fourierRep f₀ (ω + I * k * t) / (2 * π * fourierRep f₀ (I * k * t))) *
    Complex.exp (-I * ω * (ν * t + ζ * k * t ^ 2) - ζ * ω ^ 2 * t)

/-- Unfolding lemma for `diffFourierSol`. -/
theorem diffFourierSol_def (k ν ζ : ℝ) (f₀ : ℝ → ℝ) (ω : ℂ) (t : ℝ) :
    diffFourierSol k ν ζ f₀ ω t = (fourierRep f₀ (ω + I * k * t) /
      (2 * π * fourierRep f₀ (I * k * t))) * Complex.exp (-I * ω * (ν * t + ζ * k * t ^ 2) -
      ζ * ω ^ 2 * t) := by unfold diffFourierSol; rfl

/-- Compatibility between `(3.18)` with `(3.20)` and `(3.21)` `diffFourierSol`. -/
theorem diffRho_ratio_eq_diffFourierSol {k ν ζ : ℝ} (hk : k ≠ 0) {f₀ : ℝ → ℝ}
    (hf_int1 : ∫ z : ℝ, f₀ z = 1) (ω : ℂ) (t : ℝ) :
    (diffRho k ν ζ f₀ (ω + I * k * t) /
        (1 - 2 * π * diffRho k ν ζ f₀ 0 + 2 * π * diffRho k ν ζ f₀ (I * k * t))) *
        Complex.exp (((ν : ℂ) / (2 * (k : ℂ))) * ω ^ 2 - (I / (3 * (k : ℂ))) * ζ * ω ^ 3) =
      diffFourierSol k ν ζ f₀ ω t := by
  rw [diffRho_zero hf_int1, mul_inv_cancel₀ two_pi_complex_ne_zero', sub_self, zero_add,
    diffRho_def, diffRho_def, diffFourierSol_def]
  have hkC : (k : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hk
  let E₁ := Complex.exp (-((ν : ℂ) / (2 * (k : ℂ))) * (ω + I * (k : ℂ) * (t : ℂ)) ^ 2 +
    ((I * ζ) / (3 * (k : ℂ))) * (ω + I * (k : ℂ) * (t : ℂ)) ^ 3)
  let E₂ := Complex.exp (-((ν : ℂ) / (2 * (k : ℂ))) * (I * (k : ℂ) * (t : ℂ)) ^ 2 +
    ((I * ζ) / (3 * (k : ℂ))) * (I * (k : ℂ) * (t : ℂ)) ^ 3)
  let E₃ := Complex.exp (((ν : ℂ) / (2 * (k : ℂ))) * ω ^ 2 - (I / (3 * (k : ℂ))) * ζ * ω ^ 3)
  have hexp : E₁ / E₂ * E₃ = Complex.exp (-I * ω * (ν * t + ζ * k * t ^ 2) - ζ * ω ^ 2 * t) := by
    dsimp [E₁, E₂, E₃]; rw [← Complex.exp_sub, ← Complex.exp_add]; congr 1; field_simp [hkC]
    ring_nf; rw [show I ^ 3 = -I from by rw [pow_succ, Complex.I_sq]; ring, Complex.I_sq]; ring
  rw [show (fourierRep f₀ (ω + I * k * t) * E₁ / (2 * π * (fourierRep f₀ (I * k * t) * E₂))) *
        E₃ = (fourierRep f₀ (ω + I * k * t) / (2 * π * fourierRep f₀ (I * k * t))) *
      (E₁ / E₂ * E₃) from by rw [div_eq_mul_inv, div_eq_mul_inv, mul_inv, mul_inv]; ring, hexp]

/-- Initial condition at `t = 0`: `diffFourierSol k ν ζ f₀ ω 0 = F₀(ω)`. -/
theorem diffFourierSol_zero_time (k ν ζ : ℝ) {f₀ : ℝ → ℝ} (hf_int1 : ∫ z : ℝ, f₀ z = 1)
    (ω : ℂ) : diffFourierSol k ν ζ f₀ ω 0 = fourierRep f₀ ω := by
  rw [diffFourierSol_def]; simp [fourierRep_zero, hf_int1]
  field_simp [Complex.ofReal_ne_zero.mpr Real.pi_ne_zero]

/-- Zero-frequency normalization at all times: `diffFourierSol k ν ζ f₀ 0 t = (2π)⁻¹`. -/
theorem diffFourierSol_zero_freq (k ν ζ : ℝ) {f₀ : ℝ → ℝ} (t : ℝ)
    (h_ne : fourierRep f₀ (I * k * t) ≠ 0) : diffFourierSol k ν ζ f₀ 0 t = (2 * π : ℂ)⁻¹ := by
  rw [diffFourierSol_def]; simp [mul_comm (2 * π : ℂ) _, ← div_div, div_self h_ne]; ring

private theorem two_pi_mul_fourierRep_I_mul_ne_zero {f₀ : ℝ → ℝ} (hf_nn : ∀ z : ℝ, 0 ≤ f₀ z)
    (hf_int1 : ∫ z : ℝ, f₀ z = 1)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) (s : ℝ) :
    (2 * π : ℂ) * fourierRep f₀ (I * s) ≠ 0 := by
  rw [two_pi_mul_fourierRep_I_mul f₀ s]
  exact Complex.ofReal_ne_zero.mpr (integral_exp_mul_pos hf_nn hf_int1 hf_exp s).ne'

private theorem hasDerivAt_diffExp_t (k ν ζ : ℝ) (ω : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ Complex.exp (-I * ω * (ν * τ + ζ * k * τ ^ 2) - ζ * ω ^ 2 * τ))
      ((-I * ω * (ν + 2 * ζ * k * t) - ζ * ω ^ 2) *
        Complex.exp (-I * ω * (ν * t + ζ * k * t ^ 2) - ζ * ω ^ 2 * t)) t := by
  let hid := hasDerivAt_ofReal_comp (hasDerivAt_id' t)
  exact ((((hid.const_mul (ν : ℂ)).add ((hid.pow 2).const_mul ((ζ : ℂ) * k))).const_mul
    (-I * ω)).sub (hid.const_mul (ζ * ω ^ 2))).cexp.congr_deriv
    (by simp only [Pi.sub_apply, Pi.add_apply, Pi.pow_apply, Complex.ofReal_one]; ring)

private theorem hasDerivAt_diffExp_omega (k ν ζ : ℝ) (t : ℝ) (ω : ℂ) :
    HasDerivAt (fun w : ℂ ↦ Complex.exp (-I * w * (ν * t + ζ * k * t ^ 2) - ζ * w ^ 2 * t))
      ((-I * (ν * t + ζ * k * t ^ 2) - 2 * ζ * t * ω) *
        Complex.exp (-I * ω * (ν * t + ζ * k * t ^ 2) - ζ * ω ^ 2 * t)) ω :=
  ((((hasDerivAt_id' ω).const_mul (-I)).mul_const ((ν : ℂ) * t + ζ * k * t ^ 2)).sub
    (((hasDerivAt_pow 2 ω).const_mul (ζ : ℂ)).mul_const (t : ℂ))).cexp.congr_deriv
    (by simp only [Pi.sub_apply]; ring)

private theorem two_pi_I_deriv_div_two_pi_eq_tilted {f₀ : ℝ → ℝ}
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) (s : ℝ) :
    (2 * π * I : ℂ) * deriv (fourierRep f₀) (I * s) / (2 * π * fourierRep f₀ (I * s)) =
      (tiltedMoment f₀ 1 s : ℂ) := by
  rw [show (2 * π * I : ℂ) * deriv (fourierRep f₀) (I * s) = ((∫ z : ℝ,
      z * Real.exp (s * z) * f₀ z : ℝ) : ℂ) by
    simpa [mul_assoc] using I_mul_deriv_fourierRep_I_mul f₀ hf_exp s,
    show (2 * π : ℂ) * fourierRep f₀ (I * s) = ((∫ z : ℝ, Real.exp (s * z) * f₀ z : ℝ) : ℂ) by
      simpa [mul_assoc] using two_pi_mul_fourierRep_I_mul f₀ s, tiltedMoment_def]
  simp only [pow_one]; push_cast; rfl

/-- Direct verification that `diffFourierSol` solves the Fourier PDE `(3.12)` with
`γ(t) = tiltedMoment f₀ 1 (k t) + ν t + ζ k t²`. -/
theorem diffFourierSol_solves_fourierPDE (k ν ζ : ℝ) {f₀ : ℝ → ℝ} (hf_nn : ∀ z : ℝ, 0 ≤ f₀ z)
    (hf_int1 : ∫ z : ℝ, f₀ z = 1)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) (ω : ℂ) (t : ℝ) :
    HasDerivAt (fun τ : ℝ ↦ diffFourierSol k ν ζ f₀ ω τ)
      (I * k * deriv (fun w : ℂ ↦ diffFourierSol k ν ζ f₀ w t) ω -
        ((k : ℂ) * ((tiltedMoment f₀ 1 (k * t) + ν * t + ζ * k * t ^ 2 : ℝ) : ℂ) +
          I * ν * ω + ζ * ω ^ 2) * diffFourierSol k ν ζ f₀ ω t) t := by
  let A := fourierRep f₀; let A' := deriv A; let B (τ : ℝ) := 2 * π * A (I * k * τ)
  let E (w : ℂ) (τ : ℝ) := Complex.exp (-I * w * (ν * τ + ζ * k * τ ^ 2) - ζ * w ^ 2 * τ)
  have hA (w : ℂ) : HasDerivAt A (A' w) w :=
    (hasDerivAt_fourierRep f₀ hf_exp w).congr_deriv (hasDerivAt_fourierRep f₀ hf_exp w).deriv.symm
  have hBne : B t ≠ 0 := by
    simpa [B, A, mul_assoc] using two_pi_mul_fourierRep_I_mul_ne_zero hf_nn hf_int1 hf_exp (k * t)
  have hnumt : HasDerivAt (fun τ : ℝ ↦ A (ω + I * k * τ)) (I * k * A' (ω + I * k * t)) t := by
    simpa [mul_assoc] using hasDerivAt_comp_affine_real (ω := ω) (c := I * k)
      (by simpa [mul_assoc] using hA (ω + I * k * t))
  have hBd : HasDerivAt B (2 * π * (I * k * A' (I * k * t))) t := by
    simpa [B, mul_assoc] using (hasDerivAt_comp_mul_real (c := I * k)
      (by simpa [mul_assoc] using hA (I * k * t))).const_mul (2 * π : ℂ)
  have hFt : HasDerivAt (fun τ ↦ diffFourierSol k ν ζ f₀ ω τ)
      (((I * k * A' (ω + I * k * t) * B t - A (ω + I * k * t) *
          (2 * π * (I * k * A' (I * k * t)))) / (B t) ^ 2) * E ω t + (A (ω + I * k * t) / B t) *
        ((-I * ω * (ν + 2 * ζ * k * t) - ζ * ω ^ 2) * E ω t)) t :=
    ((hnumt.div hBd hBne).mul (hasDerivAt_diffExp_t k ν ζ ω t)).congr_of_eventuallyEq
      (Eventually.of_forall fun τ ↦ diffFourierSol_def k ν ζ f₀ ω τ)
  have hFω : HasDerivAt (fun w ↦ diffFourierSol k ν ζ f₀ w t)
      ((A' (ω + I * k * t) / B t) * E ω t + (A (ω + I * k * t) / B t) *
        ((-I * (ν * t + ζ * k * t ^ 2) - 2 * ζ * t * ω) * E ω t)) ω :=
    (((hasDerivAt_comp_add_const (hA (ω + I * k * t))).div_const (B t)).mul
      (hasDerivAt_diffExp_omega k ν ζ t ω)).congr_of_eventuallyEq
      (Eventually.of_forall fun w ↦ diffFourierSol_def k ν ζ f₀ w t)
  have htilt : 2 * π * I * A' (I * k * t) = (tiltedMoment f₀ 1 (k * t) : ℂ) * B t := by
    have h := two_pi_I_deriv_div_two_pi_eq_tilted hf_exp (k * t)
    rw [div_eq_iff (by simpa [B, A, mul_assoc] using hBne)] at h
    simpa [A, A', B, mul_assoc] using h
  rw [hFω.deriv]; refine hFt.congr_deriv ?_; rw [diffFourierSol_def,
    show 2 * π * (I * k * A' (I * k * t)) = (k : ℂ) * (2 * π * I * A' (I * k * t)) by ring, htilt]
  dsimp only [A, B, E]; field_simp [hBne]; push_cast; ring_nf; rw [Complex.I_sq]; ring

end FourierReduction

section MomentsAndDispersion

/-- Mean productivity `(3.22)` at time `t`:
`⟨x⟩(t) = tiltedMoment f₀ 1 (k t) + ν t + ζ k t²`. -/
@[nolint defsWithUnderscore]
noncomputable def diffMeanFormula (k ν ζ : ℝ) (f₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  tiltedMoment f₀ 1 (k * t) + (ν * t + ζ * k * t ^ 2)

/-- Unfolding lemma for `diffMeanFormula`. -/
theorem diffMeanFormula_def (k ν ζ : ℝ) (f₀ : ℝ → ℝ) (t : ℝ) :
    diffMeanFormula k ν ζ f₀ t = tiltedMoment f₀ 1 (k * t) + (ν * t + ζ * k * t ^ 2) := by
  unfold diffMeanFormula; rfl

/-- Second moment `(3.23)` at time `t`. -/
@[nolint defsWithUnderscore]
noncomputable def diffSecondMomentFormula (k ν ζ : ℝ) (f₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  tiltedMoment f₀ 2 (k * t) + 2 * tiltedMoment f₀ 1 (k * t) * (ν * t + ζ * k * t ^ 2) +
    (ν * t + ζ * k * t ^ 2) ^ 2 + 2 * ζ * t

/-- Unfolding lemma for `diffSecondMomentFormula`. -/
theorem diffSecondMomentFormula_def (k ν ζ : ℝ) (f₀ : ℝ → ℝ) (t : ℝ) :
    diffSecondMomentFormula k ν ζ f₀ t = tiltedMoment f₀ 2 (k * t) +
      2 * tiltedMoment f₀ 1 (k * t) * (ν * t + ζ * k * t ^ 2) + (ν * t + ζ * k * t ^ 2) ^ 2 +
      2 * ζ * t := by unfold diffSecondMomentFormula; rfl

/-- Dispersion `(3.24)` at time `t`:
`⟨x²⟩ - ⟨x⟩² = tiltedVariance f₀ (k t) + 2 ζ t`. -/
@[nolint defsWithUnderscore]
noncomputable def diffDispersionFormula (k ζ : ℝ) (f₀ : ℝ → ℝ) (t : ℝ) : ℝ :=
  tiltedVariance f₀ (k * t) + 2 * ζ * t

/-- Unfolding lemma for `diffDispersionFormula`. -/
theorem diffDispersionFormula_def (k ζ : ℝ) (f₀ : ℝ → ℝ) (t : ℝ) :
    diffDispersionFormula k ζ f₀ t = tiltedVariance f₀ (k * t) + 2 * ζ * t := by
  unfold diffDispersionFormula; rfl

/-- Algebraic dispersion identity `(3.24)`: `⟨x²⟩ - ⟨x⟩² = diffDispersionFormula k ζ f₀ t`. -/
theorem diffSecondMomentFormula_sub_mean_sq (k ν ζ : ℝ) (f₀ : ℝ → ℝ) (t : ℝ) :
    diffSecondMomentFormula k ν ζ f₀ t - (diffMeanFormula k ν ζ f₀ t) ^ 2 =
      diffDispersionFormula k ζ f₀ t := by
  rw [diffSecondMomentFormula_def, diffMeanFormula_def, diffDispersionFormula_def,
    tiltedVariance_def]; ring

private theorem diffFourierSol_deriv_everywhere (k ν ζ : ℝ) {f₀ : ℝ → ℝ}
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) (t : ℝ) (ω : ℂ) :
    HasDerivAt (fun w : ℂ ↦ diffFourierSol k ν ζ f₀ w t)
      ((2 * π * fourierRep f₀ (I * k * t))⁻¹ *
        ((deriv (fourierRep f₀) (ω + I * k * t) +
          fourierRep f₀ (ω + I * k * t) * (-I * (ν * t + ζ * k * t ^ 2) - 2 * ζ * t * ω)) *
          Complex.exp (-I * ω * (ν * t + ζ * k * t ^ 2) - ζ * ω ^ 2 * t))) ω := by
  have hA0 := (hasDerivAt_fourierRep f₀ hf_exp (ω + I * k * t)).congr_deriv
    (hasDerivAt_fourierRep f₀ hf_exp (ω + I * k * t)).deriv.symm
  rw [show (fun w : ℂ ↦ diffFourierSol k ν ζ f₀ w t) = fun w ↦ (2 * π *
      fourierRep f₀ (I * k * t))⁻¹ * (fourierRep f₀ (w + I * k * t) * Complex.exp (-I * w *
      (ν * t + ζ * k * t ^ 2) - ζ * w ^ 2 * t)) from funext fun w ↦ by
    rw [diffFourierSol_def, div_eq_mul_inv]; ring]
  exact (((hasDerivAt_comp_add_const hA0).mul (hasDerivAt_diffExp_omega k ν ζ t ω)).const_mul
    _).congr_deriv (by ring)

/-- Derivation of mean productivity `(3.22)` from `2πi ∂_ω F(0, t)`. -/
theorem two_pi_I_mul_deriv_diffFourierSol_zero (k ν ζ : ℝ) {f₀ : ℝ → ℝ}
    (hf_nn : ∀ z : ℝ, 0 ≤ f₀ z) (hf_int1 : ∫ z : ℝ, f₀ z = 1)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) (t : ℝ) :
    (2 * π * I : ℂ) * deriv (fun ω : ℂ ↦ diffFourierSol k ν ζ f₀ ω t) 0 =
      (diffMeanFormula k ν ζ f₀ t : ℂ) := by
  have hZne : (2 * π * fourierRep f₀ (I * k * t)) ≠ 0 := by
    simpa [mul_assoc] using two_pi_mul_fourierRep_I_mul_ne_zero hf_nn hf_int1 hf_exp (k * t)
  have hFne : fourierRep f₀ (I * k * t) ≠ 0 := right_ne_zero_of_mul hZne
  rw [(diffFourierSol_deriv_everywhere k ν ζ hf_exp t 0).deriv, diffMeanFormula_def]
  simp only [zero_add, mul_zero, zero_mul, zero_pow two_ne_zero, sub_zero, Complex.exp_zero,
    mul_one]
  rw [show (2 * π * I : ℂ) * ((2 * π * fourierRep f₀ (I * k * t))⁻¹ *
        (deriv (fourierRep f₀) (I * k * t) + fourierRep f₀ (I * k * t) *
          (-I * (ν * t + ζ * k * t ^ 2)))) = (2 * π * I : ℂ) * deriv (fourierRep f₀) (I * k * t)
      / (2 * π * fourierRep f₀ (I * k * t)) + ((ν : ℂ) * t + ζ * k * t ^ 2) by
      field_simp [hZne, hFne]; ring_nf; rw [Complex.I_sq]; ring,
    show (2 * π * I : ℂ) * deriv (fourierRep f₀) (I * k * t) / (2 * π * fourierRep f₀ (I * k * t))
      = (tiltedMoment f₀ 1 (k * t) : ℂ) by
        simpa [mul_assoc] using two_pi_I_deriv_div_two_pi_eq_tilted hf_exp (k * t)]
  push_cast; ring

/-- Derivation of second moment `(3.23)` from `-2π ∂_ω² F(0, t)`. -/
theorem neg_two_pi_mul_second_deriv_diffFourierSol_zero (k ν ζ : ℝ) {f₀ : ℝ → ℝ}
    (hf_nn : ∀ z : ℝ, 0 ≤ f₀ z) (hf_int1 : ∫ z : ℝ, f₀ z = 1)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) (t : ℝ) :
    -(2 * π : ℂ) * iteratedDeriv 2 (fun ω : ℂ ↦ diffFourierSol k ν ζ f₀ ω t) 0 =
      (diffSecondMomentFormula k ν ζ f₀ t : ℂ) := by
  let F₀ := fourierRep f₀ (I * k * t); let F₁ := deriv (fourierRep f₀) (I * k * t)
  let F₂ := iteratedDeriv 2 (fourierRep f₀) (I * k * t)
  let Z := 2 * π * F₀; let a : ℂ := (ν : ℂ) * t + ζ * k * t ^ 2
  have hdf : deriv (fun w : ℂ ↦ diffFourierSol k ν ζ f₀ w t) = fun w ↦ Z⁻¹ *
      ((deriv (fourierRep f₀) (w + I * k * t) + fourierRep f₀ (w + I * k * t) *
        (-I * a - 2 * ζ * t * w)) * Complex.exp (-I * w * a - ζ * w ^ 2 * t)) :=
    funext fun w ↦ (diffFourierSol_deriv_everywhere k ν ζ hf_exp t w).deriv
  have hd := hasDerivAt_deriv_fourierRep f₀ hf_exp (I * k * t)
  have hd1 : HasDerivAt (fun w : ℂ ↦ deriv (fourierRep f₀) (w + I * k * t)) F₂ 0 :=
    hasDerivAt_comp_add_const (by rw [zero_add]; exact hd.congr_deriv (by
      simpa [F₂, iteratedDeriv_succ, iteratedDeriv_one] using hd.deriv.symm))
  have h0 := hasDerivAt_fourierRep f₀ hf_exp (I * k * t)
  have hd0 : HasDerivAt (fun w : ℂ ↦ fourierRep f₀ (w + I * k * t)) F₁ 0 :=
    hasDerivAt_comp_add_const (by rw [zero_add]; exact h0.congr_deriv h0.deriv.symm)
  have hlin : HasDerivAt (fun w : ℂ ↦ -I * a - 2 * (ζ : ℂ) * t * w) (-2 * (ζ : ℂ) * t) 0 :=
    (((hasDerivAt_id' (0 : ℂ)).const_mul (2 * (ζ : ℂ) * t)).const_sub (-I * a)).congr_deriv
      (by ring)
  have hfac : HasDerivAt (fun w : ℂ ↦ deriv (fourierRep f₀) (w + I * k * t) +
      fourierRep f₀ (w + I * k * t) * (-I * a - 2 * ζ * t * w))
      (F₂ + (F₁ * (-I * a) + F₀ * (-2 * ζ * t))) 0 :=
    (hd1.add (hd0.mul hlin)).congr_deriv (by simp only [F₀, zero_add, mul_zero, sub_zero])
  have hE0 : HasDerivAt (fun w : ℂ ↦ Complex.exp (-I * w * a - (ζ : ℂ) * w ^ 2 * t))
      (-I * a) 0 := by simpa [a] using hasDerivAt_diffExp_omega k ν ζ t (0 : ℂ)
  have htot : HasDerivAt (fun w : ℂ ↦ Z⁻¹ * ((deriv (fourierRep f₀) (w + I * k * t) +
      fourierRep f₀ (w + I * k * t) * (-I * a - 2 * ζ * t * w)) *
      Complex.exp (-I * w * a - ζ * w ^ 2 * t))) (Z⁻¹ * ((F₂ + (F₁ * (-I * a) +
      F₀ * (-2 * ζ * t))) * 1 + (F₁ + F₀ * (-I * a)) * (-I * a))) 0 :=
    ((hfac.mul hE0).const_mul Z⁻¹).congr_deriv (by simp [F₀, F₁])
  rw [iteratedDeriv_succ, iteratedDeriv_one, hdf, htot.deriv]
  have hZne : Z ≠ 0 := by simpa [Z, F₀, mul_assoc] using
    two_pi_mul_fourierRep_I_mul_ne_zero hf_nn hf_int1 hf_exp (k * t)
  have hFne : F₀ ≠ 0 := right_ne_zero_of_mul hZne
  have hm1 : (2 * π * I : ℂ) * F₁ / Z = (tiltedMoment f₀ 1 (k * t) : ℂ) := by
    simpa [Z, F₀, F₁, mul_assoc] using two_pi_I_deriv_div_two_pi_eq_tilted hf_exp (k * t)
  have hm2 : -(2 * π : ℂ) * F₂ / Z = (tiltedMoment f₀ 2 (k * t) : ℂ) := by
    rw [show -(2 * π : ℂ) * F₂ = ((∫ z : ℝ, z ^ 2 * Real.exp ((k * t) * z) * f₀ z : ℝ) : ℂ)
        by simpa [F₂, mul_assoc] using
          neg_two_pi_mul_second_deriv_fourierRep_I_mul f₀ hf_exp (k * t),
      show Z = ((∫ z : ℝ, Real.exp ((k * t) * z) * f₀ z : ℝ) : ℂ) by
        simpa [Z, F₀, mul_assoc] using two_pi_mul_fourierRep_I_mul f₀ (k * t), tiltedMoment_def]
    push_cast; rfl
  rw [show -(2 * π : ℂ) * (Z⁻¹ * ((F₂ + (F₁ * (-I * a) + F₀ * (-2 * ζ * t))) * 1 +
        (F₁ + F₀ * (-I * a)) * (-I * a))) = (-(2 * π : ℂ) * F₂ / Z) +
      2 * a * ((2 * π * I : ℂ) * F₁ / Z) + (a ^ 2 + 2 * ζ * t) by
    dsimp only [Z]; field_simp [hZne, hFne]; ring_nf; rw [Complex.I_sq]; ring,
    hm2, hm1, diffSecondMomentFormula_def]; dsimp [a]; push_cast; ring

/-- Gaussian specialization `(3.26)` of the mean productivity formula `(3.22)`. -/
theorem diffMeanFormula_gaussian {α : ℝ} (hα : 0 < α) (k ν ζ X t : ℝ) :
    diffMeanFormula k ν ζ (gaussianDensity α X) t =
      X + (k / (2 * α ^ 2) + ν) * t + ζ * k * t ^ 2 := by
  rw [diffMeanFormula_def, tiltedMoment_one_gaussianDensity hα X (k * t)]; ring

/-- Derivative of Gaussian mean productivity `(3.27)`. -/
theorem hasDerivAt_diffMeanFormula_gaussian {α : ℝ} (hα : 0 < α) (k ν ζ X t : ℝ) :
    HasDerivAt (diffMeanFormula k ν ζ (gaussianDensity α X))
      (k / (2 * α ^ 2) + ν + 2 * ζ * k * t) t := by
  rw [show diffMeanFormula k ν ζ (gaussianDensity α X) = fun τ ↦ X + (k / (2 * α ^ 2) + ν) * τ +
      ζ * k * τ ^ 2 from funext (diffMeanFormula_gaussian hα k ν ζ X)]
  exact ((((hasDerivAt_id' t).const_mul _).const_add X).add
    ((hasDerivAt_pow 2 t).const_mul (ζ * k))).congr_deriv (by ring)

/-- Derivative formula `(3.27)` for negative drift `ν < 0`. -/
theorem deriv_diffMeanFormula_gaussian_neg_drift {α : ℝ} (hα : 0 < α) {ν : ℝ} (hν : ν < 0)
    (k ζ X t : ℝ) :
    deriv (diffMeanFormula k ν ζ (gaussianDensity α X)) t =
      k / (2 * α ^ 2) - |ν| + 2 * ζ * k * t := by
  rw [(hasDerivAt_diffMeanFormula_gaussian hα k ν ζ X t).deriv, abs_of_neg hν]; ring

/-- Non-monotonicity and turning-time analysis `(3.28)` for Gaussian initial data when
`0 < α, 0 < k, 0 < ζ` and `ν < -k / (2α²)`: mean productivity decreases on `[0, t_s]`, has zero
derivative at `t_s = (|ν| - k / (2α²)) / (2ζk) = (|ν| / (2k) - 1 / (4α²)) / ζ`, and increases
strictly on `[t_s, ∞)`. -/
theorem diffMeanFormula_gaussian_sign_analysis {α k ν ζ : ℝ} (hα : 0 < α) (hk : 0 < k)
    (hζ : 0 < ζ) (hν : ν < -(k / (2 * α ^ 2))) (X : ℝ) :
    let t_s := (|ν| - k / (2 * α ^ 2)) / (2 * ζ * k)
    t_s = (|ν| / (2 * k) - 1 / (4 * α ^ 2)) / ζ ∧ 0 < t_s ∧
      (∀ t ∈ Set.Ico 0 t_s, deriv (diffMeanFormula k ν ζ (gaussianDensity α X)) t < 0) ∧
      deriv (diffMeanFormula k ν ζ (gaussianDensity α X)) t_s = 0 ∧
      (∀ t ∈ Set.Ioi t_s, 0 < deriv (diffMeanFormula k ν ζ (gaussianDensity α X)) t) ∧
      StrictAntiOn (diffMeanFormula k ν ζ (gaussianDensity α X)) (Set.Icc 0 t_s) ∧
      StrictMonoOn (diffMeanFormula k ν ζ (gaussianDensity α X)) (Set.Ici t_s) := by
  intro t_s; have hν_neg : ν < 0 := lt_trans hν (neg_neg_of_pos (by positivity))
  have hgap : 0 < |ν| - k / (2 * α ^ 2) := by rw [abs_of_neg hν_neg]; linarith
  have hden : 0 < 2 * ζ * k := by positivity
  have hd (t : ℝ) :
      deriv (diffMeanFormula k ν ζ (gaussianDensity α X)) t = 2 * ζ * k * (t - t_s) := by
    rw [deriv_diffMeanFormula_gaussian_neg_drift hα hν_neg]; dsimp [t_s]
    field_simp [hζ.ne', hk.ne', hα.ne']; ring
  have hcont : Continuous (diffMeanFormula k ν ζ (gaussianDensity α X)) :=
    continuous_iff_continuousAt.mpr fun t ↦
      (hasDerivAt_diffMeanFormula_gaussian hα k ν ζ X t).continuousAt
  refine ⟨by dsimp [t_s]; field_simp [hζ.ne', hk.ne', hα.ne']; ring, div_pos hgap hden,
    fun t ht ↦ by rw [hd t]; exact mul_neg_of_pos_of_neg hden (sub_neg.mpr ht.2),
    by rw [hd t_s, sub_self, mul_zero],
    fun t ht ↦ by rw [hd t]; exact mul_pos hden (sub_pos.mpr ht),
    strictAntiOn_of_deriv_neg (convex_Icc 0 t_s) hcont.continuousOn fun t ht ↦ by
      rw [interior_Icc] at ht; rw [hd t]; exact mul_neg_of_pos_of_neg hden (sub_neg.mpr ht.2),
    strictMonoOn_of_deriv_pos (convex_Ici t_s) hcont.continuousOn fun t ht ↦ by
      rw [interior_Ici] at ht; rw [hd t]; exact mul_pos hden (sub_pos.mpr ht)⟩

/-- Gaussian specialization `(3.29)` of the dispersion formula `(3.24)`. -/
theorem diffDispersionFormula_gaussian {α : ℝ} (hα : 0 < α) (k ζ X t : ℝ) :
    diffDispersionFormula k ζ (gaussianDensity α X) t = (2 * α ^ 2)⁻¹ + 2 * ζ * t := by
  rw [diffDispersionFormula_def, tiltedVariance_gaussianDensity hα X (k * t)]

/-- Strict monotonicity of the Gaussian dispersion `(3.29)` for `0 < ζ`. -/
theorem strictMono_diffDispersionFormula_gaussian {α ζ : ℝ} (hα : 0 < α) (hζ : 0 < ζ)
    (k X : ℝ) : StrictMono (diffDispersionFormula k ζ (gaussianDensity α X)) := fun t₁ t₂ ht ↦ by
  rw [diffDispersionFormula_gaussian hα k ζ X t₁, diffDispersionFormula_gaussian hα k ζ X t₂]
  linarith [mul_lt_mul_of_pos_left ht (by positivity : 0 < 2 * ζ)]

end MomentsAndDispersion

section ExactRealSpaceSolution

private theorem abs_mul_exp_neg_sq_le_one (u : ℝ) : |u| * Real.exp (-u ^ 2) ≤ 1 :=
  (mul_le_mul_of_nonneg_right ((by nlinarith [sq_abs u, sq_nonneg (|u| - 1)] :
    |u| ≤ 1 + u ^ 2).trans (by linarith [Real.add_one_le_exp (u ^ 2)] :
      1 + u ^ 2 ≤ Real.exp (u ^ 2))) (Real.exp_pos _).le).trans_eq
    (by rw [← Real.exp_add, add_neg_cancel, Real.exp_zero])

private theorem sq_mul_exp_neg_sq_le_one (u : ℝ) : u ^ 2 * Real.exp (-u ^ 2) ≤ 1 :=
  (mul_le_mul_of_nonneg_right (by linarith [Real.add_one_le_exp (u ^ 2)] : u ^ 2 ≤
    Real.exp (u ^ 2)) (Real.exp_pos _).le).trans_eq (by rw [← Real.exp_add]; simp)

private theorem inv_two_sqrt_sq {a : ℝ} (ha : 0 ≤ a) : ((2 * √a)⁻¹) ^ 2 = (4 * a)⁻¹ := by
  rw [inv_pow, mul_pow, Real.sq_sqrt ha]; ring

/-- Exact Dirac-initial solution `(3.31)` of the diffusional PDE `(3.11)`:
`f(x, t) = (2 √(π ζ t))⁻¹ exp(-(x - X - ν t - ζ k t²)² / (4 ζ t))`. -/
@[nolint defsWithUnderscore] noncomputable def diffDiracSol (k ν ζ X x t : ℝ) : ℝ :=
  (2 * √(π * ζ * t))⁻¹ * Real.exp (-(x - X - ν * t - ζ * k * t ^ 2) ^ 2 / (4 * ζ * t))
/-- Unfolding lemma for `diffDiracSol`. -/
theorem diffDiracSol_def (k ν ζ X x t : ℝ) :
    diffDiracSol k ν ζ X x t = (2 * √(π * ζ * t))⁻¹ *
      Real.exp (-(x - X - ν * t - ζ * k * t ^ 2) ^ 2 / (4 * ζ * t)) := by unfold diffDiracSol; rfl

/-- Positivity of `diffDiracSol` for `0 < ζ` and `0 < t`. -/
theorem diffDiracSol_pos {ζ t : ℝ} (hζ : 0 < ζ) (ht : 0 < t) (k ν X x : ℝ) :
    0 < diffDiracSol k ν ζ X x t := by rw [diffDiracSol_def]; positivity

/-- Identification of `diffDiracSol` with `gaussianDensity` from `Basic.lean`. -/
theorem diffDiracSol_eq_gaussianDensity {ζ t : ℝ} (hζ : 0 < ζ) (ht : 0 < t) (k ν X x : ℝ) :
    diffDiracSol k ν ζ X x t =
      gaussianDensity (2 * √(ζ * t))⁻¹ (X + ν * t + ζ * k * t ^ 2) x := by
  rw [diffDiracSol_def, gaussianDensity_def, inv_two_sqrt_sq (mul_pos hζ ht).le]
  have h1 : (2 * √(ζ * t))⁻¹ / √π = (2 * √(π * ζ * t))⁻¹ := by
    rw [show π * ζ * t = π * (ζ * t) by ring, Real.sqrt_mul Real.pi_pos.le]
    field_simp [(Real.sqrt_pos.mpr (mul_pos hζ ht)).ne', (Real.sqrt_pos.mpr Real.pi_pos).ne']
  rw [h1]; congr 2; field_simp [(mul_pos hζ ht).ne']; ring

private theorem diffDiracSol_fun_eq {ζ t : ℝ} (hζ : 0 < ζ) (ht : 0 < t) (k ν X : ℝ) :
    (fun x : ℝ ↦ diffDiracSol k ν ζ X x t) = gaussianDensity (2 * √(ζ * t))⁻¹
      (X + ν * t + ζ * k * t ^ 2) := funext (diffDiracSol_eq_gaussianDensity hζ ht k ν X)

/-- Bridge from `diffDiracSol` to Mathlib's `ProbabilityTheory.gaussianPDFReal`. -/
theorem diffDiracSol_eq_gaussianPDFReal {ζ t : ℝ} (hζ : 0 < ζ) (ht : 0 < t) (k ν X x : ℝ) :
    diffDiracSol k ν ζ X x t = ProbabilityTheory.gaussianPDFReal (X + ν * t + ζ * k * t ^ 2)
      ⟨2 * ζ * t, by positivity⟩ x := by
  rw [diffDiracSol_eq_gaussianDensity hζ ht, gaussianDensity_eq_gaussianPDFReal (by positivity)]
  congr 1; refine Subtype.ext ?_; dsimp only
  rw [inv_two_sqrt_sq (mul_pos hζ ht).le]; field_simp [(mul_pos hζ ht).ne']; norm_num

/-- Normalization `(1.1)` of `diffDiracSol` for `0 < ζ` and `0 < t`. -/
theorem integral_diffDiracSol {ζ t : ℝ} (hζ : 0 < ζ) (ht : 0 < t) (k ν X : ℝ) :
    ∫ x : ℝ, diffDiracSol k ν ζ X x t = 1 := by
  rw [diffDiracSol_fun_eq hζ ht]; exact integral_gaussianDensity (by positivity) _

/-- Exponential-moment integrability of `diffDiracSol`. -/
theorem integrable_exp_mul_diffDiracSol {ζ t : ℝ} (hζ : 0 < ζ) (ht : 0 < t) (k ν X a : ℝ) :
    Integrable (fun x : ℝ ↦ Real.exp (a * x) * diffDiracSol k ν ζ X x t) := by
  simp_rw [diffDiracSol_eq_gaussianDensity hζ ht]
  exact integrable_exp_mul_gaussianDensity (by positivity) _ a

/-- Moment-generating integral of `diffDiracSol`. -/
theorem integral_exp_mul_diffDiracSol {ζ t : ℝ} (hζ : 0 < ζ) (ht : 0 < t) (k ν X a : ℝ) :
    ∫ x : ℝ, Real.exp (a * x) * diffDiracSol k ν ζ X x t =
      Real.exp (a * (X + ν * t + ζ * k * t ^ 2) + a ^ 2 * ζ * t) := by
  simp_rw [diffDiracSol_eq_gaussianDensity hζ ht]
  rw [integral_exp_mul_gaussianDensity (by positivity), inv_two_sqrt_sq (mul_pos hζ ht).le]
  congr 1; field_simp [(mul_pos hζ ht).ne']

/-- Fourier transform of `diffDiracSol`. -/
theorem fourierRep_diffDiracSol {ζ t : ℝ} (hζ : 0 < ζ) (ht : 0 < t) (k ν X : ℝ) (ω : ℂ) :
    fourierRep (fun x : ℝ ↦ diffDiracSol k ν ζ X x t) ω =
      (2 * π : ℂ)⁻¹ * Complex.exp (-I * ω * (X + ν * t + ζ * k * t ^ 2) - ζ * ω ^ 2 * t) := by
  rw [diffDiracSol_fun_eq hζ ht, fourierRep_gaussianDensity (by positivity)]
  congr 2; rw [← Complex.ofReal_pow, inv_two_sqrt_sq (mul_pos hζ ht).le]; push_cast
  field_simp [Complex.ofReal_ne_zero.mpr (mul_pos hζ ht).ne']

/-- Mean productivity of `diffDiracSol`: `X + ν t + ζ k t²`. -/
theorem meanProductivity_diffDiracSol {ζ t : ℝ} (hζ : 0 < ζ) (ht : 0 < t) (k ν X : ℝ) :
    meanProductivity (fun x : ℝ ↦ diffDiracSol k ν ζ X x t) = X + ν * t + ζ * k * t ^ 2 := by
  have hα : 0 < (2 * √(ζ * t))⁻¹ := by positivity
  have hm := tiltedMoment_one_gaussianDensity hα (X + ν * t + ζ * k * t ^ 2) 0
  simp only [tiltedMoment_def, zero_mul, Real.exp_zero, one_mul, pow_one, mul_one,
    integral_gaussianDensity hα, div_one, zero_div, add_zero] at hm
  rw [diffDiracSol_fun_eq hζ ht, meanProductivity_def, hm]

/-- Second moment of `diffDiracSol`: `2 ζ t + (X + ν t + ζ k t²)²`. -/
theorem secondMoment_diffDiracSol {ζ t : ℝ} (hζ : 0 < ζ) (ht : 0 < t) (k ν X : ℝ) :
    secondMoment (fun x : ℝ ↦ diffDiracSol k ν ζ X x t) =
      2 * ζ * t + (X + ν * t + ζ * k * t ^ 2) ^ 2 := by
  have hα : 0 < (2 * √(ζ * t))⁻¹ := by positivity
  have hm := tiltedMoment_two_gaussianDensity hα (X + ν * t + ζ * k * t ^ 2) 0
  simp only [tiltedMoment_def, zero_mul, Real.exp_zero, one_mul, mul_one,
    integral_gaussianDensity hα, div_one, zero_div, add_zero] at hm
  rw [diffDiracSol_fun_eq hζ ht, secondMoment_def, hm, inv_two_sqrt_sq (mul_pos hζ ht).le]
  field_simp [(mul_pos hζ ht).ne']; ring

/-- Dispersion of `diffDiracSol`: `2 ζ t`. -/
theorem dispersion_diffDiracSol {ζ t : ℝ} (hζ : 0 < ζ) (ht : 0 < t) (k ν X : ℝ) :
    dispersion (fun x : ℝ ↦ diffDiracSol k ν ζ X x t) = 2 * ζ * t := by
  rw [dispersion_def, secondMoment_diffDiracSol hζ ht, meanProductivity_diffDiracSol hζ ht]; ring

private noncomputable def diracDx (k ν ζ z x t : ℝ) : ℝ :=
  -(x - z - ν * t - ζ * k * t ^ 2) / (2 * ζ * t)

private noncomputable def diracDxx (k ν ζ z x t : ℝ) : ℝ :=
  (x - z - ν * t - ζ * k * t ^ 2) ^ 2 / (4 * ζ ^ 2 * t ^ 2) - 1 / (2 * ζ * t)

private noncomputable def diracDt (k ν ζ z x t : ℝ) : ℝ :=
  k * (x - z - ν * t - ζ * k * t ^ 2) - ν * diracDx k ν ζ z x t + ζ * diracDxx k ν ζ z x t

private theorem diffDiracSol_kernel_bounds (k ν : ℝ) {ζ t : ℝ} (hζ : 0 < ζ) (ht : 0 < t)
    (z x : ℝ) :
    let Δ := x - z - ν * t - ζ * k * t ^ 2; let M := (2 * √(π * ζ * t))⁻¹
    diffDiracSol k ν ζ z x t ≤ M ∧ |Δ| * diffDiracSol k ν ζ z x t ≤ 2 * √(ζ * t) * M ∧
      |diracDx k ν ζ z x t| * diffDiracSol k ν ζ z x t ≤ (√(ζ * t))⁻¹ * M ∧
      |diracDxx k ν ζ z x t| * diffDiracSol k ν ζ z x t ≤
        (1 / (ζ * t) + 1 / (2 * ζ * t)) * M := by
  intro Δ M; set u := Δ / (2 * √(ζ * t)); have hrt : 0 < √(ζ * t) := by positivity
  have hΔ : Δ = 2 * √(ζ * t) * u := by dsimp [u]; field_simp [hrt.ne']
  have hK : diffDiracSol k ν ζ z x t = M * Real.exp (-u ^ 2) := by
    rw [diffDiracSol_def, neg_div, show Δ ^ 2 / (4 * ζ * t) = u ^ 2 by
      dsimp [u]; rw [div_pow, mul_pow, Real.sq_sqrt (mul_pos hζ ht).le]; ring]
  have hbd (c : ℝ) (hc : 0 ≤ c) : c * |u| * (M * Real.exp (-u ^ 2)) ≤ c * M := by
    rw [show c * |u| * (M * Real.exp (-u ^ 2)) = c * M * (|u| * Real.exp (-u ^ 2)) by ring]
    exact (mul_le_mul_of_nonneg_left (abs_mul_exp_neg_sq_le_one u) (by positivity)).trans_eq
      (mul_one _)
  have he : Real.exp (-u ^ 2) ≤ 1 := Real.exp_le_one_iff.mpr (neg_nonpos.mpr (sq_nonneg u))
  refine ⟨by rw [hK]; simpa using mul_le_mul_of_nonneg_left he (by positivity), ?_, ?_, ?_⟩
  · rw [hK, hΔ, abs_mul, abs_of_nonneg (by positivity : 0 ≤ 2 * √(ζ * t))]
    exact hbd _ (by positivity)
  · rw [hK, diracDx, show -(x - z - ν * t - ζ * k * t ^ 2) / (2 * ζ * t) = -(√(ζ * t))⁻¹ * u by
        rw [show x - z - ν * t - ζ * k * t ^ 2 = Δ from rfl, hΔ]; field_simp [hrt.ne']
        rw [Real.sq_sqrt (mul_pos hζ ht).le], abs_mul, abs_neg, abs_of_pos (inv_pos.mpr hrt)]
    exact hbd _ (by positivity)
  · have heq : (x - z - ν * t - ζ * k * t ^ 2) ^ 2 / (4 * ζ ^ 2 * t ^ 2) = u ^ 2 / (ζ * t) := by
      rw [show x - z - ν * t - ζ * k * t ^ 2 = Δ from rfl, hΔ, mul_pow, mul_pow,
        Real.sq_sqrt (mul_pos hζ ht).le]; field_simp [hζ.ne', ht.ne']; ring
    have htri : |u ^ 2 / (ζ * t) - 1 / (2 * ζ * t)| ≤ u ^ 2 / (ζ * t) + 1 / (2 * ζ * t) :=
      (abs_sub _ _).trans (by rw [abs_of_nonneg (div_nonneg (sq_nonneg _) (mul_pos hζ ht).le),
        abs_of_pos (by positivity : 0 < 1 / (2 * ζ * t))])
    rw [hK, diracDxx, heq]
    calc |u ^ 2 / (ζ * t) - 1 / (2 * ζ * t)| * (M * Real.exp (-u ^ 2))
        ≤ (u ^ 2 / (ζ * t) + 1 / (2 * ζ * t)) * (M * Real.exp (-u ^ 2)) := by gcongr
      _ = M * ((u ^ 2 * Real.exp (-u ^ 2)) / (ζ * t) + Real.exp (-u ^ 2) / (2 * ζ * t)) := by ring
      _ ≤ M * (1 / (ζ * t) + 1 / (2 * ζ * t)) := by gcongr; exact sq_mul_exp_neg_sq_le_one u
      _ = _ := by ring

private theorem hasDerivAt_x_diffDiracSol (k ν : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (X x : ℝ)
    {τ : ℝ} (hτ : 0 < τ) : HasDerivAt (fun y : ℝ ↦ diffDiracSol k ν ζ X y τ)
      (diracDx k ν ζ X x τ * diffDiracSol k ν ζ X x τ) x := by
  have hsq : HasDerivAt (fun y : ℝ ↦ -(y - X - ν * τ - ζ * k * τ ^ 2) ^ 2 / (4 * ζ * τ))
      (-(x - X - ν * τ - ζ * k * τ ^ 2) / (2 * ζ * τ)) x :=
    ((((((hasDerivAt_id' x).sub_const X).sub_const (ν * τ)).sub_const
      (ζ * k * τ ^ 2)).pow 2).neg.div_const (4 * ζ * τ)).congr_deriv
      (by field_simp [hζ.ne', hτ.ne']; ring)
  simp_rw [diffDiracSol_def]; exact (hsq.exp.const_mul _).congr_deriv (by dsimp [diracDx]; ring)

private theorem hasDerivAt_deriv_x_diffDiracSol (k ν : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (X x : ℝ)
    {τ : ℝ} (hτ : 0 < τ) : HasDerivAt (fun y : ℝ ↦ deriv (fun y' : ℝ ↦
      diffDiracSol k ν ζ X y' τ) y) (diracDxx k ν ζ X x τ * diffDiracSol k ν ζ X x τ) x := by
  have hlin : HasDerivAt (fun y ↦ diracDx k ν ζ X y τ) (-(2 * ζ * τ)⁻¹) x := by
    simp only [diracDx]; exact (((((hasDerivAt_id' x).sub_const X).sub_const (ν * τ)).sub_const
      (ζ * k * τ ^ 2)).neg.div_const (2 * ζ * τ)).congr_deriv (by ring)
  refine ((hlin.mul (hasDerivAt_x_diffDiracSol k ν hζ X x hτ)).congr_deriv ?_
    ).congr_of_eventuallyEq (Eventually.of_forall fun y ↦
      (hasDerivAt_x_diffDiracSol k ν hζ X y hτ).deriv)
  dsimp [diracDx, diracDxx]; field_simp [hζ.ne', hτ.ne']; ring

private theorem hasDerivAt_t_diffDiracSol (k ν : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (X x : ℝ)
    {t : ℝ} (ht : 0 < t) : HasDerivAt (fun τ : ℝ ↦ diffDiracSol k ν ζ X x τ)
      (diracDt k ν ζ X x t * diffDiracSol k ν ζ X x t) t := by
  have hsq (τ : ℝ) : (2 * √(π * ζ * τ))⁻¹ = (2 * √(π * ζ))⁻¹ * (√τ)⁻¹ := by
    rw [show π * ζ * τ = (π * ζ) * τ by ring, Real.sqrt_mul (by positivity), ← mul_assoc, mul_inv]
  have hev : (fun τ ↦ diffDiracSol k ν ζ X x τ) =ᶠ[𝓝 t] fun τ ↦ (2 * √(π * ζ))⁻¹ * (√τ)⁻¹ *
      Real.exp (-(x - X - ν * τ - ζ * k * τ ^ 2) ^ 2 / (4 * ζ * τ)) := by
    filter_upwards [Ioi_mem_nhds ht] with τ _; rw [diffDiracSol_def, hsq τ]
  have h1 : HasDerivAt (fun τ ↦ (2 * √(π * ζ))⁻¹ * (√τ)⁻¹) (-(2 * t)⁻¹ * ((2 * √(π * ζ))⁻¹ *
      (√t)⁻¹)) t := (((Real.hasDerivAt_sqrt ht.ne').inv (Real.sqrt_pos.mpr ht).ne').const_mul
    _).congr_deriv (by rw [Real.sq_sqrt ht.le]; field_simp [(Real.sqrt_pos.mpr ht).ne',
      (Real.sqrt_pos.mpr (mul_pos Real.pi_pos hζ)).ne', ht.ne'])
  have hm : HasDerivAt (fun τ ↦ x - X - ν * τ - ζ * k * τ ^ 2) (-(ν + 2 * ζ * k * t)) t :=
    ((((hasDerivAt_id' t).const_mul ν).const_sub (x - X)).sub
      ((hasDerivAt_pow 2 t).const_mul (ζ * k))).congr_deriv (by ring)
  have hden : HasDerivAt (fun τ ↦ 4 * ζ * τ) (4 * ζ) t := by
    simpa [mul_assoc] using (hasDerivAt_id' t).const_mul (4 * ζ)
  have h2 : HasDerivAt (fun τ ↦ -(x - X - ν * τ - ζ * k * τ ^ 2) ^ 2 / (4 * ζ * τ))
      ((x - X - ν * t - ζ * k * t ^ 2) * (ν + 2 * ζ * k * t) / (2 * ζ * t) +
        (x - X - ν * t - ζ * k * t ^ 2) ^ 2 / (4 * ζ * t ^ 2)) t :=
    ((hm.pow 2).neg.div hden (by positivity)).congr_deriv
      (by simp only [Pi.neg_apply, Pi.pow_apply]; field_simp [hζ.ne', ht.ne']; ring)
  refine ((h1.mul h2.exp).congr_of_eventuallyEq hev).congr_deriv ?_
  rw [diffDiracSol_def, hsq t]; dsimp [diracDt, diracDx, diracDxx]
  field_simp [hζ.ne', ht.ne']; ring

/-- Classical verification that `diffDiracSol` `(3.31)` solves the diffusional PDE `(3.11)` on
`ℝ × Set.Ioi 0`. -/
theorem diffDiracSol_isDiffusionalPDESol (k ν : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (X : ℝ) :
    isDiffusionalPDESol k ν ζ (diffDiracSol k ν ζ X) (Set.Ioi 0) := by
  rw [isDiffusionalPDESol_iff]; intro t (ht : 0 < t)
  have h_z_int : Integrable (fun z : ℝ ↦ z * diffDiracSol k ν ζ X z t) := by
    simpa using integrable_pow_mul_exp_mul (fun z ↦ diffDiracSol k ν ζ X z t)
      (integrable_exp_mul_diffDiracSol hζ ht k ν X) 1 0
  refine ⟨integral_diffDiracSol hζ ht k ν X, h_z_int, fun x ↦ ?_⟩
  have hdt := hasDerivAt_t_diffDiracSol k ν hζ X x ht
  have hdx := hasDerivAt_x_diffDiracSol k ν hζ X x ht
  have hdxx := hasDerivAt_deriv_x_diffDiracSol k ν hζ X x ht
  refine ⟨hdt.differentiableAt, hdx.differentiableAt, hdxx.differentiableAt, ?_⟩
  rw [show ∫ z : ℝ, z * diffDiracSol k ν ζ X z t = X + ν * t + ζ * k * t ^ 2 by
      rw [← meanProductivity_def, meanProductivity_diffDiracSol hζ ht k ν X],
    hdt.deriv, hdx.deriv, iteratedDeriv_succ, iteratedDeriv_one, hdxx.deriv]
  dsimp [diracDt, diracDx, diracDxx]; ring

/-- Exact real-space solution `(3.30)` of the diffusional PDE `(3.11)` for arbitrary initial
density `f₀`:
`(∫ z, f₀ z exp(k t z - (x - z - ν t - ζ k t²)² / (4 ζ t))) / (2 √(π ζ t) ∫ z, exp(k t z) f₀ z)`.
-/
@[nolint defsWithUnderscore] noncomputable def diffRealSol (k ν ζ : ℝ) (f₀ : ℝ → ℝ) (x t : ℝ) : ℝ :=
  (∫ z : ℝ, f₀ z * Real.exp (k * t * z - (x - z - ν * t - ζ * k * t ^ 2) ^ 2 / (4 * ζ * t))) /
    (2 * √(π * ζ * t) * ∫ z : ℝ, Real.exp (k * t * z) * f₀ z)
/-- Unfolding lemma for `diffRealSol`. -/
theorem diffRealSol_def (k ν ζ : ℝ) (f₀ : ℝ → ℝ) (x t : ℝ) :
    diffRealSol k ν ζ f₀ x t = (∫ z : ℝ, f₀ z * Real.exp (k * t * z -
        (x - z - ν * t - ζ * k * t ^ 2) ^ 2 / (4 * ζ * t))) /
      (2 * √(π * ζ * t) * ∫ z : ℝ, Real.exp (k * t * z) * f₀ z) := by unfold diffRealSol; rfl

private theorem diffRealSol_eq_div_Z (k ν ζ : ℝ) (f₀ : ℝ → ℝ) (x t : ℝ) :
    diffRealSol k ν ζ f₀ x t = (∫ z : ℝ, Real.exp (k * t * z) * f₀ z *
      diffDiracSol k ν ζ z x t) / ∫ z : ℝ, Real.exp (k * t * z) * f₀ z := by
  rw [diffRealSol_def, show (fun z : ℝ ↦ Real.exp (k * t * z) * f₀ z * diffDiracSol k ν ζ z x t) =
      fun z ↦ (2 * √(π * ζ * t))⁻¹ * (f₀ z * Real.exp (k * t * z -
        (x - z - ν * t - ζ * k * t ^ 2) ^ 2 / (4 * ζ * t))) from funext fun z ↦ by
      rw [diffDiracSol_def, neg_div, sub_eq_add_neg (k * t * z), Real.exp_add]; ring,
    integral_const_mul, inv_mul_eq_div, div_div]

private theorem aesm_exp_poly_kernel {c : ℝ} {q : ℝ → ℝ} (hq : Continuous q) (k ν ζ x t : ℝ)
    {f₀ : ℝ → ℝ} (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) :
    AEStronglyMeasurable (fun z : ℝ ↦ Real.exp (c * z) * f₀ z *
      (q z * diffDiracSol k ν ζ z x t)) volume := by
  rw [show (fun z ↦ Real.exp (c * z) * f₀ z * (q z * diffDiracSol k ν ζ z x t)) = fun z ↦
      (Real.exp (c * z) * q z * diffDiracSol k ν ζ z x t) * f₀ z from funext fun _ ↦ by ring]
  exact (((continuous_const.mul continuous_id).rexp.mul hq).mul
    (by simp_rw [diffDiracSol_def]; fun_prop :
      Continuous fun z : ℝ ↦ diffDiracSol k ν ζ z x t)).aestronglyMeasurable.mul
    (by simpa using (hf_exp 0).aestronglyMeasurable)

private theorem integrable_exp_f0_diffDiracSol (k ν : ℝ) {ζ t : ℝ} (hζ : 0 < ζ) (ht : 0 < t)
    {f₀ : ℝ → ℝ} (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) (x : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (k * t * z) * f₀ z * diffDiracSol k ν ζ z x t) := by
  have haesm : AEStronglyMeasurable (fun z ↦ Real.exp (k * t * z) * f₀ z *
      diffDiracSol k ν ζ z x t) volume := by
    simpa using aesm_exp_poly_kernel (c := k * t) (q := fun _ ↦ (1 : ℝ))
      continuous_const k ν ζ x t hf_exp
  refine ((hf_exp (k * t)).norm.const_mul (2 * √(π * ζ * t))⁻¹).mono' haesm
    (Eventually.of_forall fun z ↦ ?_)
  simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
    abs_of_pos (diffDiracSol_pos hζ ht k ν z x)]
  exact (mul_le_mul_of_nonneg_left (diffDiracSol_kernel_bounds k ν hζ ht z x).1
    (by positivity)).trans_eq (mul_comm _ _)

/-- Strict positivity of `diffRealSol` `(3.30)` for `0 < ζ` and `0 < t`. -/
theorem diffRealSol_pos (k ν : ℝ) {ζ : ℝ} (hζ : 0 < ζ) {f₀ : ℝ → ℝ} (hf_nn : ∀ z : ℝ, 0 ≤ f₀ z)
    (hf_int1 : ∫ z : ℝ, f₀ z = 1)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z))
    (x : ℝ) {t : ℝ} (ht : 0 < t) : 0 < diffRealSol k ν ζ f₀ x t := by
  rw [diffRealSol_eq_div_Z]
  refine div_pos ?_ (integral_exp_mul_pos hf_nn hf_int1 hf_exp (k * t))
  have hnn (z : ℝ) : 0 ≤ Real.exp (k * t * z) * f₀ z * diffDiracSol k ν ζ z x t :=
    mul_nonneg (mul_nonneg (Real.exp_pos _).le (hf_nn z)) (diffDiracSol_pos hζ ht k ν z x).le
  by_contra hle
  have hae := (integral_eq_zero_iff_of_nonneg hnn (integrable_exp_f0_diffDiracSol k ν hζ ht
    hf_exp x)).mp (le_antisymm (not_lt.mp hle) (integral_nonneg hnn))
  have h0 : f₀ =ᵐ[volume] 0 := hae.mono fun z hz ↦ (mul_eq_zero.mp hz).elim
    (fun h1 ↦ (mul_eq_zero.mp h1).resolve_left (Real.exp_pos _).ne')
    (fun h2 ↦ absurd h2 (diffDiracSol_pos hζ ht k ν z x).ne')
  linarith [show ∫ z : ℝ, f₀ z = 0 by rw [integral_congr_ae h0]; simp]

private theorem integrable_exp_mul_abs {f₀ : ℝ → ℝ}
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) (c : ℝ) :
    Integrable (fun z : ℝ ↦ Real.exp (c * z) * |f₀ z|) :=
  (integrable_abs_pow_mul_exp_mul_abs f₀ hf_exp 0 c).congr (Eventually.of_forall fun _ ↦ by simp)

private theorem aesm_prod_exp_diffDiracSol {a c : ℝ} {g : ℝ → ℝ}
    (hg : AEStronglyMeasurable g volume) (k ν ζ t : ℝ) :
    AEStronglyMeasurable (fun p : ℝ × ℝ ↦ Real.exp (a * p.1) * (Real.exp (c * p.2) * g p.2 *
      diffDiracSol k ν ζ p.2 p.1 t)) (volume.prod volume) := by
  rw [show (fun p : ℝ × ℝ ↦ Real.exp (a * p.1) * (Real.exp (c * p.2) * g p.2 *
      diffDiracSol k ν ζ p.2 p.1 t)) = fun p ↦ (Real.exp (a * p.1) * Real.exp (c * p.2) *
      diffDiracSol k ν ζ p.2 p.1 t) * g p.2 from funext fun _ ↦ by ring]
  exact ((((continuous_const.mul continuous_fst).rexp).mul ((continuous_const.mul
    continuous_snd).rexp)).mul (by simp_rw [diffDiracSol_def]; fun_prop :
      Continuous fun p : ℝ × ℝ ↦ diffDiracSol k ν ζ p.2 p.1 t)).aestronglyMeasurable.mul
    (hg.comp_quasiMeasurePreserving Measure.quasiMeasurePreserving_snd)

private theorem integrable_prod_exp_abs_diffDiracSol (k ν : ℝ) {ζ t : ℝ} (hζ : 0 < ζ)
    (ht : 0 < t) {f₀ : ℝ → ℝ} (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z))
    (a : ℝ) : Integrable (fun p : ℝ × ℝ ↦ Real.exp (a * p.1) * (Real.exp (k * t * p.2) *
      |f₀ p.2| * diffDiracSol k ν ζ p.2 p.1 t)) (volume.prod volume) := by
  rw [integrable_prod_iff' (aesm_prod_exp_diffDiracSol (continuous_abs.comp_aestronglyMeasurable
    (by simpa using (hf_exp 0).aestronglyMeasurable)) k ν ζ t)]
  refine ⟨Eventually.of_forall fun z ↦ ?_, ?_⟩
  · exact ((integrable_exp_mul_diffDiracSol hζ ht k ν z a).const_mul
      (Real.exp (k * t * z) * |f₀ z|)).congr (Eventually.of_forall fun _ ↦ by ring)
  · have hix : (fun z : ℝ ↦ ∫ x : ℝ, ‖Real.exp (a * x) * (Real.exp (k * t * z) * |f₀ z| *
        diffDiracSol k ν ζ z x t)‖) = fun z ↦ Real.exp (a * (ν * t + ζ * k * t ^ 2) +
        a ^ 2 * ζ * t) * (Real.exp ((k * t + a) * z) * |f₀ z|) := by
      ext z; rw [show (fun x ↦ ‖Real.exp (a * x) * (Real.exp (k * t * z) * |f₀ z| *
          diffDiracSol k ν ζ z x t)‖) = fun x ↦ (Real.exp (k * t * z) * |f₀ z|) *
          (Real.exp (a * x) * diffDiracSol k ν ζ z x t) from funext fun x ↦ by
        have := (diffDiracSol_pos hζ ht k ν z x).le
        rw [Real.norm_of_nonneg (by positivity)]; ring, integral_const_mul,
        integral_exp_mul_diffDiracSol hζ ht, mul_right_comm, ← Real.exp_add,
        show k * t * z + (a * (z + ν * t + ζ * k * t ^ 2) + a ^ 2 * ζ * t) =
          (a * (ν * t + ζ * k * t ^ 2) + a ^ 2 * ζ * t) + (k * t + a) * z by ring,
        Real.exp_add]; ring
    rw [hix]; exact (integrable_exp_mul_abs hf_exp (k * t + a)).const_mul _

private theorem integrable_prod_exp_diffDiracSol (k ν : ℝ) {ζ t : ℝ} (hζ : 0 < ζ) (ht : 0 < t)
    {f₀ : ℝ → ℝ} (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) (a : ℝ) :
    Integrable (fun p : ℝ × ℝ ↦ Real.exp (a * p.1) * (Real.exp (k * t * p.2) * f₀ p.2 *
      diffDiracSol k ν ζ p.2 p.1 t)) (volume.prod volume) :=
  (integrable_prod_exp_abs_diffDiracSol k ν hζ ht hf_exp a).mono' (aesm_prod_exp_diffDiracSol
    (by simpa using (hf_exp 0).aestronglyMeasurable) k ν ζ t) (Eventually.of_forall fun p ↦ by
    rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (Real.exp_pos _), abs_of_pos (diffDiracSol_pos hζ ht k ν p.2 p.1)])

/-- Unit integral normalization `(1.1)` of `diffRealSol` `(3.30)` for `0 < ζ` and `0 < t`. -/
theorem integral_diffRealSol (k ν : ℝ) {ζ : ℝ} (hζ : 0 < ζ) {f₀ : ℝ → ℝ}
    (hf_nn : ∀ z : ℝ, 0 ≤ f₀ z) (hf_int1 : ∫ z : ℝ, f₀ z = 1)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) {t : ℝ} (ht : 0 < t) :
    ∫ x : ℝ, diffRealSol k ν ζ f₀ x t = 1 := by
  have hZ := integral_exp_mul_pos hf_nn hf_int1 hf_exp (k * t)
  rw [show (fun x : ℝ ↦ diffRealSol k ν ζ f₀ x t) = fun x ↦ (∫ z : ℝ, Real.exp (k * t * z) *
      f₀ z)⁻¹ * (∫ z : ℝ, Real.exp (k * t * z) * f₀ z * diffDiracSol k ν ζ z x t)
    from funext fun x ↦ by rw [diffRealSol_eq_div_Z, div_eq_inv_mul],
    integral_const_mul, integral_integral_swap ((integrable_prod_exp_diffDiracSol k ν hζ ht
      hf_exp 0).congr (Eventually.of_forall fun _ ↦ by simp [Function.uncurry])),
    show (fun z : ℝ ↦ ∫ x : ℝ, Real.exp (k * t * z) * f₀ z * diffDiracSol k ν ζ z x t) =
      fun z ↦ Real.exp (k * t * z) * f₀ z from funext fun z ↦ by
      rw [integral_const_mul, integral_diffDiracSol hζ ht k ν z, mul_one], inv_mul_cancel₀ hZ.ne']

/-- Exponential-moment integrability of `diffRealSol` `(3.30)` for all `a : ℝ`. -/
theorem integrable_exp_mul_diffRealSol (k ν : ℝ) {ζ : ℝ} (hζ : 0 < ζ) {f₀ : ℝ → ℝ}
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z))
    (a : ℝ) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x : ℝ ↦ Real.exp (a * x) * diffRealSol k ν ζ f₀ x t) := by
  rw [show (fun x : ℝ ↦ Real.exp (a * x) * diffRealSol k ν ζ f₀ x t) = fun x ↦
      (∫ z : ℝ, Real.exp (k * t * z) * f₀ z)⁻¹ * ∫ z : ℝ, Real.exp (a * x) *
      (Real.exp (k * t * z) * f₀ z * diffDiracSol k ν ζ z x t) from funext fun x ↦ by
      rw [diffRealSol_eq_div_Z, div_eq_inv_mul, mul_left_comm, ← integral_const_mul]]
  exact (integrable_prod_exp_diffDiracSol k ν hζ ht hf_exp a).integral_prod_left.const_mul _

/-- Exact Fourier transform identity `(3.21)` for `diffRealSol` `(3.30)`. -/
theorem fourierRep_diffRealSol (k ν : ℝ) {ζ : ℝ} (hζ : 0 < ζ) {f₀ : ℝ → ℝ}
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z))
    (ω : ℂ) {t : ℝ} (ht : 0 < t) :
    fourierRep (fun x : ℝ ↦ diffRealSol k ν ζ f₀ x t) ω = diffFourierSol k ν ζ f₀ ω t := by
  set Z : ℝ := ∫ z : ℝ, Real.exp (k * t * z) * f₀ z
  have h_prod : Integrable (fun p : ℝ × ℝ ↦ Complex.exp (-I * ω * p.1) *
      ((Real.exp (k * t * p.2) * f₀ p.2 * diffDiracSol k ν ζ p.2 p.1 t : ℝ) : ℂ))
      (volume.prod volume) :=
    (integrable_prod_exp_abs_diffDiracSol k ν hζ ht hf_exp ω.im).mono'
      (((continuous_const.mul (Complex.continuous_ofReal.comp
        continuous_fst)).cexp).aestronglyMeasurable.mul
        (Complex.continuous_ofReal.comp_aestronglyMeasurable (by simpa using
          (integrable_prod_exp_diffDiracSol k ν hζ ht hf_exp 0).aestronglyMeasurable)))
      (Eventually.of_forall fun p ↦ by
        rw [norm_mul, Complex.norm_exp, show (-I * ω * (p.1 : ℂ)).re = ω.im * p.1 by
            simp [Complex.mul_re], Complex.norm_real, Real.norm_eq_abs, abs_mul, abs_mul,
          abs_of_pos (Real.exp_pos _), abs_of_pos (diffDiracSol_pos hζ ht k ν p.2 p.1)])
  have h_pull : (fun x : ℝ ↦ Complex.exp (-I * ω * x) * (diffRealSol k ν ζ f₀ x t : ℂ)) =
      fun x : ℝ ↦ (Z : ℂ)⁻¹ * ∫ z : ℝ, Complex.exp (-I * ω * (x : ℂ)) * ((Real.exp (k * t * z) *
        f₀ z * diffDiracSol k ν ζ z x t : ℝ) : ℂ) := by
    ext x; rw [diffRealSol_eq_div_Z, div_eq_inv_mul, Complex.ofReal_mul, Complex.ofReal_inv,
      show ((∫ z : ℝ, Real.exp (k * t * z) * f₀ z * diffDiracSol k ν ζ z x t : ℝ) : ℂ) =
        ∫ z : ℝ, ((Real.exp (k * t * z) * f₀ z * diffDiracSol k ν ζ z x t : ℝ) : ℂ) from
        (integral_ofReal (𝕜 := ℂ)).symm, mul_left_comm, ← integral_const_mul]
  rw [fourierRep_def, h_pull, integral_const_mul, mul_left_comm (2 * π : ℂ)⁻¹ (Z : ℂ)⁻¹,
    integral_integral_swap (h_prod.congr (Eventually.of_forall fun _ ↦ by
      simp [Function.uncurry])), ← integral_const_mul]
  have h_inner : (fun z : ℝ ↦ (2 * π : ℂ)⁻¹ * ∫ x : ℝ, Complex.exp (-I * ω * x) *
      ((Real.exp (k * t * z) * f₀ z * diffDiracSol k ν ζ z x t : ℝ) : ℂ)) = fun z : ℝ ↦
      (Complex.exp (-I * (ω + I * k * t) * z) * (f₀ z : ℂ)) * ((2 * π : ℂ)⁻¹ *
      Complex.exp (-I * ω * (ν * t + ζ * k * t ^ 2) - ζ * ω ^ 2 * t)) := by
    ext z; rw [show (fun x : ℝ ↦ Complex.exp (-I * ω * x) * ((Real.exp (k * t * z) * f₀ z *
        diffDiracSol k ν ζ z x t : ℝ) : ℂ)) = fun x : ℝ ↦ ((Real.exp (k * t * z) * f₀ z : ℝ) :
        ℂ) * (Complex.exp (-I * ω * x) * (diffDiracSol k ν ζ z x t : ℂ))
      from funext fun x : ℝ ↦ by push_cast; ring, integral_const_mul,
      mul_left_comm (2 * π : ℂ)⁻¹ _, ← fourierRep_def, fourierRep_diffDiracSol hζ ht k ν z ω]
    have h1 : Complex.exp ((k : ℂ) * t * z) * Complex.exp (-I * ω * (z + ν * t + ζ * k * t ^ 2) -
        ζ * ω ^ 2 * t) = Complex.exp (-I * (ω + I * k * t) * z) *
        Complex.exp (-I * ω * (ν * t + ζ * k * t ^ 2) - ζ * ω ^ 2 * t) := by
      rw [← Complex.exp_add, ← Complex.exp_add]; congr 1; ring_nf; rw [Complex.I_sq]; ring
    push_cast; linear_combination ((f₀ z : ℂ) * (2 * π : ℂ)⁻¹) * h1
  have hZ : (Z : ℂ) = 2 * π * fourierRep f₀ (I * k * t) := by
    simpa [Z, mul_assoc] using (two_pi_mul_fourierRep_I_mul f₀ (k * t)).symm
  rw [h_inner, integral_mul_const, show ∫ z : ℝ, Complex.exp (-I * (ω + I * k * t) * z) *
      (f₀ z : ℂ) = 2 * π * fourierRep f₀ (ω + I * k * t) by rw [fourierRep_def, ← mul_assoc,
      mul_inv_cancel₀ two_pi_complex_ne_zero', one_mul], hZ, diffFourierSol_def, div_eq_mul_inv]
  linear_combination (fourierRep f₀ (ω + I * k * t) * (2 * π * fourierRep f₀ (I * k * t))⁻¹ *
    Complex.exp (-I * ω * (ν * t + ζ * k * t ^ 2) - ζ * ω ^ 2 * t)) *
    (mul_inv_cancel₀ two_pi_complex_ne_zero')

/-- Mean productivity `(3.22)` of `diffRealSol` `(3.30)`. -/
theorem meanProductivity_diffRealSol (k ν : ℝ) {ζ : ℝ} (hζ : 0 < ζ) {f₀ : ℝ → ℝ}
    (hf_nn : ∀ z : ℝ, 0 ≤ f₀ z) (hf_int1 : ∫ z : ℝ, f₀ z = 1)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) {t : ℝ} (ht : 0 < t) :
    meanProductivity (fun x : ℝ ↦ diffRealSol k ν ζ f₀ x t) = diffMeanFormula k ν ζ f₀ t := by
  have h1 := two_pi_I_mul_deriv_fourierRep_zero (fun x ↦ diffRealSol k ν ζ f₀ x t)
    (fun a ↦ integrable_exp_mul_diffRealSol k ν hζ hf_exp a ht)
  rw [show fourierRep (fun x ↦ diffRealSol k ν ζ f₀ x t) = fun ω ↦ diffFourierSol k ν ζ f₀ ω t
      from funext fun ω ↦ fourierRep_diffRealSol k ν hζ hf_exp ω ht,
    two_pi_I_mul_deriv_diffFourierSol_zero k ν ζ hf_nn hf_int1 hf_exp t] at h1
  rw [meanProductivity_def]; exact Complex.ofReal_inj.mp h1.symm

/-- Second moment `(3.23)` of `diffRealSol` `(3.30)`. -/
theorem secondMoment_diffRealSol (k ν : ℝ) {ζ : ℝ} (hζ : 0 < ζ) {f₀ : ℝ → ℝ}
    (hf_nn : ∀ z : ℝ, 0 ≤ f₀ z) (hf_int1 : ∫ z : ℝ, f₀ z = 1)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) {t : ℝ} (ht : 0 < t) :
    secondMoment (fun x : ℝ ↦ diffRealSol k ν ζ f₀ x t) = diffSecondMomentFormula k ν ζ f₀ t := by
  have h2 := neg_two_pi_mul_second_deriv_fourierRep_zero (fun x ↦ diffRealSol k ν ζ f₀ x t)
    (fun a ↦ integrable_exp_mul_diffRealSol k ν hζ hf_exp a ht)
  rw [show fourierRep (fun x ↦ diffRealSol k ν ζ f₀ x t) = fun ω ↦ diffFourierSol k ν ζ f₀ ω t
      from funext fun ω ↦ fourierRep_diffRealSol k ν hζ hf_exp ω ht,
    neg_two_pi_mul_second_deriv_diffFourierSol_zero k ν ζ hf_nn hf_int1 hf_exp t] at h2
  rw [secondMoment_def]; exact Complex.ofReal_inj.mp h2.symm

/-- Dispersion `(3.24)` of `diffRealSol` `(3.30)`. -/
theorem dispersion_diffRealSol (k ν : ℝ) {ζ : ℝ} (hζ : 0 < ζ) {f₀ : ℝ → ℝ}
    (hf_nn : ∀ z : ℝ, 0 ≤ f₀ z) (hf_int1 : ∫ z : ℝ, f₀ z = 1)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) {t : ℝ} (ht : 0 < t) :
    dispersion (fun x : ℝ ↦ diffRealSol k ν ζ f₀ x t) = diffDispersionFormula k ζ f₀ t := by
  rw [dispersion_def, secondMoment_diffRealSol k ν hζ hf_nn hf_int1 hf_exp ht,
    meanProductivity_diffRealSol k ν hζ hf_nn hf_int1 hf_exp ht,
    diffSecondMomentFormula_sub_mean_sq]

private theorem diffRealSol_num_derivs_x (k ν : ℝ) {ζ : ℝ} (hζ : 0 < ζ) {f₀ : ℝ → ℝ}
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z))
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    let N : ℝ → ℝ := fun y ↦ ∫ z : ℝ, Real.exp (k * t * z) * f₀ z * diffDiracSol k ν ζ z y t
    let Ix : ℝ → ℝ → ℝ := fun y z ↦ Real.exp (k * t * z) * f₀ z * (diracDx k ν ζ z y t *
      diffDiracSol k ν ζ z y t)
    let Ixx : ℝ → ℝ → ℝ := fun y z ↦ Real.exp (k * t * z) * f₀ z * (diracDxx k ν ζ z y t *
      diffDiracSol k ν ζ z y t)
    (∀ y : ℝ, HasDerivAt N (∫ z : ℝ, Ix y z) y) ∧
      Integrable (Ix x) ∧ Integrable (Ixx x) ∧ HasDerivAt (deriv N) (∫ z : ℝ, Ixx x z) x := by
  intro N Ix Ixx
  have hIxm (y : ℝ) := aesm_exp_poly_kernel (c := k * t) (q := fun z ↦ diracDx k ν ζ z y t)
    (by dsimp [diracDx]; fun_prop) k ν ζ y t hf_exp
  have h0i := integrable_exp_mul_abs hf_exp (k * t)
  have hbd {C : ℝ} {q : ℝ → ℝ → ℝ} (hq : ∀ y z, |q y z| * diffDiracSol k ν ζ z y t ≤
      C * (2 * √(π * ζ * t))⁻¹) (y z : ℝ) : ‖Real.exp (k * t * z) * f₀ z * (q y z *
      diffDiracSol k ν ζ z y t)‖ ≤ (C * (2 * √(π * ζ * t))⁻¹) *
      (Real.exp (k * t * z) * |f₀ z|) := by
    simp only [Real.norm_eq_abs, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_pos (diffDiracSol_pos hζ ht k ν z y)]
    exact (mul_le_mul_of_nonneg_left (hq y z) (by positivity)).trans_eq (mul_comm _ _)
  have hNx (y : ℝ) : Integrable (Ix y) ∧ HasDerivAt N (∫ z, Ix y z) y :=
    hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds y one_pos)
      (Eventually.of_forall fun y' ↦ (integrable_exp_f0_diffDiracSol k ν hζ ht hf_exp y'
        ).aestronglyMeasurable) (integrable_exp_f0_diffDiracSol k ν hζ ht hf_exp y) (hIxm y)
      (Eventually.of_forall fun z y' _ ↦ hbd (fun a b ↦ (diffDiracSol_kernel_bounds k ν hζ ht b
        a).2.2.1) y' z) (h0i.const_mul _) (Eventually.of_forall fun z y' _ ↦ by
        simpa [Ix] using (hasDerivAt_x_diffDiracSol k ν hζ z y' ht).const_mul _)
  have hNxx : Integrable (Ixx x) ∧ HasDerivAt (deriv N) (∫ z, Ixx x z) x := by
    rw [show deriv N = fun y ↦ ∫ z, Ix y z from funext fun y ↦ (hNx y).2.deriv]
    refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds x one_pos)
      (Eventually.of_forall hIxm) (hNx x).1 (aesm_exp_poly_kernel (c := k * t)
        (q := fun z ↦ diracDxx k ν ζ z x t) (by dsimp [diracDxx]; fun_prop) k ν ζ x t hf_exp)
      (Eventually.of_forall fun z y' _ ↦ hbd (fun a b ↦
        (diffDiracSol_kernel_bounds k ν hζ ht b a).2.2.2) y' z) (h0i.const_mul _)
      (Eventually.of_forall fun z y' _ ↦ ((hasDerivAt_deriv_x_diffDiracSol k ν hζ z y'
        ht).const_mul _).congr_of_eventuallyEq (Eventually.of_forall fun w ↦ by
        dsimp [Ix]; rw [(hasDerivAt_x_diffDiracSol k ν hζ z w ht).deriv]))
  exact ⟨fun y ↦ (hNx y).2, (hNx x).1, hNxx.1, hNxx.2⟩

private theorem diffRealSol_t_bound (k ν : ℝ) {ζ : ℝ} (hζ : 0 < ζ) (f₀ : ℝ → ℝ)
    {t : ℝ} (ht : 0 < t) (x z τ : ℝ) (hτ : τ ∈ Metric.ball t (t / 2)) :
    let M₀ : ℝ := (2 * √(π * ζ * (t / 2)))⁻¹
    let M₁ : ℝ := (2 * |k| * √(ζ * (3 * t / 2)) + |ν| / √(ζ * (t / 2)) + 1 / (t / 2) +
      1 / (2 * (t / 2))) * M₀
    let K_z : ℝ := 3 * |k| * t / 2
    ‖(k * z) * (Real.exp (k * τ * z) * f₀ z * diffDiracSol k ν ζ z x τ) + Real.exp (k * τ * z) *
      f₀ z * (diracDt k ν ζ z x τ * diffDiracSol k ν ζ z x τ)‖ ≤ (|k| * M₀ * |z| + M₁) *
      (Real.exp (K_z * z) * |f₀ z| + Real.exp (-K_z * z) * |f₀ z|) := by
  intro M₀ M₁ K_z
  have hd := abs_sub_lt_iff.mp (by simpa [Real.dist_eq] using Metric.mem_ball.mp hτ)
  have ⟨hτl, hτh⟩ : t / 2 < τ ∧ τ < 3 * t / 2 := ⟨by linarith [hd.2], by linarith [hd.1]⟩
  have hτp : 0 < τ := lt_trans (half_pos ht) hτl
  have hexp_τ : Real.exp (k * τ * z) ≤ Real.exp (K_z * z) + Real.exp (-K_z * z) := by
    have hkτ : k * τ * z ≤ K_z * |z| := (le_abs_self _).trans <| by
      rw [abs_mul, abs_mul, abs_of_pos hτp]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hτh.le (abs_nonneg _))
        (abs_nonneg _)).trans_eq (by dsimp [K_z]; ring)
    refine (Real.exp_le_exp.mpr hkτ).trans ?_; rcases le_total 0 z with hz | hz
    · rw [abs_of_nonneg hz]; linarith [Real.exp_pos (-K_z * z)]
    · rw [abs_of_nonpos hz, mul_neg, ← neg_mul]; linarith [Real.exp_pos (K_z * z)]
  obtain ⟨hb0, hb1, hb2, hb3⟩ := diffDiracSol_kernel_bounds k ν hζ hτp z x
  have hM : (2 * √(π * ζ * τ))⁻¹ ≤ M₀ := inv_anti₀ (by positivity) (mul_le_mul_of_nonneg_left
    (Real.sqrt_le_sqrt (by gcongr)) zero_le_two)
  set K := diffDiracSol k ν ζ z x τ
  have hA : |k * (x - z - ν * τ - ζ * k * τ ^ 2)| * K ≤ 2 * |k| * √(ζ * (3 * t / 2)) * M₀ := by
    have h1 : 2 * √(ζ * τ) * (2 * √(π * ζ * τ))⁻¹ ≤ 2 * √(ζ * (3 * t / 2)) * M₀ :=
      mul_le_mul (mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt (by gcongr)) zero_le_two)
        hM (by positivity) (by positivity)
    rw [abs_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hb1.trans h1) (abs_nonneg _)).trans_eq (by ring)
  have hB : |-(ν * diracDx k ν ζ z x τ)| * K ≤ |ν| / √(ζ * (t / 2)) * M₀ := by
    have h1 : (√(ζ * τ))⁻¹ * (2 * √(π * ζ * τ))⁻¹ ≤ (√(ζ * (t / 2)))⁻¹ * M₀ :=
      mul_le_mul (inv_anti₀ (by positivity) (Real.sqrt_le_sqrt (by gcongr))) hM
        (by positivity) (by positivity)
    rw [abs_neg, abs_mul, mul_assoc]
    exact (mul_le_mul_of_nonneg_left (hb2.trans h1) (abs_nonneg _)).trans_eq
      (by rw [div_eq_mul_inv]; ring)
  have hC : |ζ * diracDxx k ν ζ z x τ| * K ≤ (1 / (t / 2) + 1 / (2 * (t / 2))) * M₀ := by
    have h1 : |diracDxx k ν ζ z x τ| * K ≤ (1 / (ζ * (t / 2)) + 1 / (2 * ζ * (t / 2))) * M₀ :=
      hb3.trans (by gcongr)
    rw [abs_mul, abs_of_pos hζ, mul_assoc]
    exact (mul_le_mul_of_nonneg_left h1 hζ.le).trans_eq (by field_simp [hζ.ne', ht.ne'])
  have hkt : |diracDt k ν ζ z x τ| * K ≤ M₁ := by
    have htri : |diracDt k ν ζ z x τ| ≤ |k * (x - z - ν * τ - ζ * k * τ ^ 2)| +
        |-(ν * diracDx k ν ζ z x τ)| + |ζ * diracDxx k ν ζ z x τ| := by
      dsimp [diracDt]; rw [sub_eq_add_neg]
      exact (abs_add_le _ _).trans (add_le_add (abs_add_le _ _) le_rfl)
    refine (mul_le_mul_of_nonneg_right htri (diffDiracSol_pos hζ hτp k ν z x).le).trans ?_
    rw [add_mul, add_mul]; dsimp [M₁]; linarith [hA, hB, hC]
  rw [show (k * z) * (Real.exp (k * τ * z) * f₀ z * K) + Real.exp (k * τ * z) * f₀ z *
      (diracDt k ν ζ z x τ * K) = (Real.exp (k * τ * z) * f₀ z) * ((k * z) * K +
      diracDt k ν ζ z x τ * K) by ring, Real.norm_eq_abs, abs_mul, abs_mul,
    abs_of_pos (Real.exp_pos _)]
  have hbr : |(k * z) * K + diracDt k ν ζ z x τ * K| ≤ |k| * M₀ * |z| + M₁ := by
    refine (abs_add_le _ _).trans (add_le_add ?_ ?_)
    · rw [abs_mul, abs_mul, abs_of_pos (diffDiracSol_pos hζ hτp k ν z x)]
      exact (mul_le_mul_of_nonneg_left (hb0.trans hM) (by positivity)).trans_eq (by ring)
    · rw [abs_mul, abs_of_pos (diffDiracSol_pos hζ hτp k ν z x)]; exact hkt
  exact (mul_le_mul (mul_le_mul_of_nonneg_right hexp_τ (abs_nonneg _)) hbr (abs_nonneg _)
    (by positivity)).trans_eq (by ring)

private theorem diffRealSol_num_deriv_t (k ν : ℝ) {ζ : ℝ} (hζ : 0 < ζ) {f₀ : ℝ → ℝ}
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z))
    {t : ℝ} (ht : 0 < t) (x : ℝ) :
    let It : ℝ → ℝ := fun z ↦ (k * z) * (Real.exp (k * t * z) * f₀ z * diffDiracSol k ν ζ z x t) +
      Real.exp (k * t * z) * f₀ z * (diracDt k ν ζ z x t * diffDiracSol k ν ζ z x t)
    Integrable It ∧ HasDerivAt (fun τ : ℝ ↦ ∫ z : ℝ, Real.exp (k * τ * z) * f₀ z *
      diffDiracSol k ν ζ z x τ) (∫ z : ℝ, It z) t := by
  intro It; let δ : ℝ := t / 2; have hδ : 0 < δ := half_pos ht
  have hτp (τ : ℝ) (hτ : τ ∈ Metric.ball t δ) : 0 < τ := by
    linarith [(abs_sub_lt_iff.mp (by simpa [Real.dist_eq, δ] using Metric.mem_ball.mp hτ)).2]
  have hItm : AEStronglyMeasurable It volume := by
    rw [show It = fun z ↦ Real.exp (k * t * z) * f₀ z * ((k * z + diracDt k ν ζ z x t) *
        diffDiracSol k ν ζ z x t) from funext fun _ ↦ by dsimp [It]; ring]
    exact aesm_exp_poly_kernel (by dsimp [diracDt, diracDx, diracDxx]; fun_prop) k ν ζ x t hf_exp
  let M₀ := (2 * √(π * ζ * (t / 2)))⁻¹; let K_z := 3 * |k| * t / 2
  let M₁ := (2 * |k| * √(ζ * (3 * t / 2)) + |ν| / √(ζ * (t / 2)) + 1 / (t / 2) +
    1 / (2 * (t / 2))) * M₀
  have hi (d : ℕ) (c : ℝ) := integrable_abs_pow_mul_exp_mul_abs f₀ hf_exp d c
  have hBti : Integrable (fun z : ℝ ↦ (|k| * M₀ * |z| + M₁) * (Real.exp (K_z * z) * |f₀ z| +
      Real.exp (-K_z * z) * |f₀ z|)) :=
    ((((hi 1 K_z).add (hi 1 (-K_z))).const_mul (|k| * M₀)).add
      (((hi 0 K_z).add (hi 0 (-K_z))).const_mul M₁)).congr (Eventually.of_forall fun _ ↦ by
        simp only [Pi.add_apply, pow_one, pow_zero, one_mul]; ring)
  refine hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds t hδ)
    (eventually_nhds_iff.mpr ⟨Metric.ball t δ, fun τ hτ ↦ (integrable_exp_f0_diffDiracSol k ν hζ
      (hτp τ hτ) hf_exp x).aestronglyMeasurable, Metric.isOpen_ball, Metric.mem_ball_self hδ⟩)
    (integrable_exp_f0_diffDiracSol k ν hζ ht hf_exp x) hItm (Eventually.of_forall fun z τ hτ ↦
      diffRealSol_t_bound k ν hζ f₀ ht x z τ hτ) hBti (Eventually.of_forall fun z τ hτ ↦ ?_)
  have hed : HasDerivAt (fun u : ℝ ↦ Real.exp (k * u * z) * f₀ z)
      ((k * z) * (Real.exp (k * τ * z) * f₀ z)) τ := by
    simpa [mul_comm, mul_assoc, mul_left_comm] using
      (((hasDerivAt_id' τ).const_mul k).mul_const z).exp.mul_const (f₀ z)
  exact (hed.mul (hasDerivAt_t_diffDiracSol k ν hζ z x (hτp τ hτ))).congr_deriv (by ring)

/-- Classical verification that `diffRealSol` `(3.30)` solves the nonlinear diffusional PDE
`(3.11)` on `ℝ × Set.Ioi 0`. -/
theorem diffRealSol_isDiffusionalPDESol (k ν : ℝ) {ζ : ℝ} (hζ : 0 < ζ) {f₀ : ℝ → ℝ}
    (hf_nn : ∀ z : ℝ, 0 ≤ f₀ z) (hf_int1 : ∫ z : ℝ, f₀ z = 1)
    (hf_exp : ∀ a : ℝ, Integrable (fun z : ℝ ↦ Real.exp (a * z) * f₀ z)) :
    isDiffusionalPDESol k ν ζ (diffRealSol k ν ζ f₀) (Set.Ioi 0) := by
  rw [isDiffusionalPDESol_iff]; intro t (ht : 0 < t)
  have h_z_int : Integrable (fun z : ℝ ↦ z * diffRealSol k ν ζ f₀ z t) := by
    simpa using integrable_pow_mul_exp_mul (fun z ↦ diffRealSol k ν ζ f₀ z t)
      (fun a ↦ integrable_exp_mul_diffRealSol k ν hζ hf_exp a ht) 1 0
  refine ⟨integral_diffRealSol k ν hζ hf_nn hf_int1 hf_exp ht, h_z_int, fun x ↦ ?_⟩
  let N (y τ : ℝ) := ∫ z : ℝ, Real.exp (k * τ * z) * f₀ z * diffDiracSol k ν ζ z y τ
  let Z (τ : ℝ) := ∫ z : ℝ, Real.exp (k * τ * z) * f₀ z
  obtain ⟨hNx, hIx, hIxx, hNxx⟩ := diffRealSol_num_derivs_x k ν hζ hf_exp ht x
  obtain ⟨_, hNt⟩ := diffRealSol_num_deriv_t k ν hζ hf_exp ht x
  let Ix (z : ℝ) := Real.exp (k * t * z) * f₀ z * (diracDx k ν ζ z x t * diffDiracSol k ν ζ z x t)
  let Ixx (z : ℝ) :=
    Real.exp (k * t * z) * f₀ z * (diracDxx k ν ζ z x t * diffDiracSol k ν ζ z x t)
  have hi0 := (integrable_exp_f0_diffDiracSol k ν hζ ht hf_exp x).const_mul
    (k * (x - ν * t - ζ * k * t ^ 2))
  have hsub : Integrable (fun z ↦ k * (x - ν * t - ζ * k * t ^ 2) * (Real.exp (k * t * z) *
      f₀ z * diffDiracSol k ν ζ z x t) - ν * Ix z) := hi0.sub (hIx.const_mul ν)
  have hNt_val : (∫ z : ℝ, (k * z) * (Real.exp (k * t * z) * f₀ z * diffDiracSol k ν ζ z x t) +
        Real.exp (k * t * z) * f₀ z * (diracDt k ν ζ z x t * diffDiracSol k ν ζ z x t)) =
      k * (x - ν * t - ζ * k * t ^ 2) * N x t - ν * (∫ z, Ix z) + ζ * (∫ z, Ixx z) := by
    rw [show (fun z ↦ (k * z) * (Real.exp (k * t * z) * f₀ z * diffDiracSol k ν ζ z x t) +
          Real.exp (k * t * z) * f₀ z * (diracDt k ν ζ z x t * diffDiracSol k ν ζ z x t)) =
        fun z ↦ k * (x - ν * t - ζ * k * t ^ 2) * (Real.exp (k * t * z) * f₀ z *
          diffDiracSol k ν ζ z x t) - ν * Ix z + ζ * Ixx z from funext fun _ ↦ by
      dsimp [Ix, Ixx, diracDt]; ring, integral_add hsub (hIxx.const_mul ζ),
      integral_sub hi0 (hIx.const_mul ν)]
    simp_rw [integral_const_mul]; dsimp only [N, Ix, Ixx]
  have hZd : HasDerivAt Z (k * ∫ z : ℝ, z * Real.exp (k * t * z) * f₀ z) t := by
    have hz0 := hasDerivAt_integral_pow_mul_exp_real f₀ hf_exp 0 (k * t)
    simp only [pow_zero, one_mul, zero_add, pow_one] at hz0
    exact (hz0.comp t (by simpa using (hasDerivAt_id' t).const_mul k)).congr_deriv (by ring)
  have hZp : 0 < Z t := integral_exp_mul_pos hf_nn hf_int1 hf_exp (k * t)
  have hfy : (fun y : ℝ ↦ diffRealSol k ν ζ f₀ y t) = fun y ↦ (Z t)⁻¹ * N y t :=
    funext fun y ↦ by rw [diffRealSol_eq_div_Z, div_eq_inv_mul]
  have hft : (fun τ : ℝ ↦ diffRealSol k ν ζ f₀ x τ) =ᶠ[𝓝 t] fun τ ↦ N x τ / Z τ :=
    eventually_of_mem (Ioi_mem_nhds ht) fun τ _ ↦ diffRealSol_eq_div_Z k ν ζ f₀ x τ
  have hdx : HasDerivAt (fun y ↦ diffRealSol k ν ζ f₀ y t) ((Z t)⁻¹ * ∫ z, Ix z) x := by
    rw [hfy]; exact (hNx x).const_mul _
  have hdxx : HasDerivAt (fun y ↦ deriv (fun y' ↦ diffRealSol k ν ζ f₀ y' t) y)
      ((Z t)⁻¹ * ∫ z, Ixx z) x := by
    rw [show (fun y ↦ deriv (fun y' ↦ diffRealSol k ν ζ f₀ y' t) y) = fun y ↦ (Z t)⁻¹ *
        deriv (fun y' ↦ N y' t) y from funext fun y ↦ by
      rw [hfy, deriv_const_mul _ (hNx y).differentiableAt]]; exact hNxx.const_mul _
  have hdt := (hNt.div hZd hZp.ne').congr_of_eventuallyEq hft
  refine ⟨hdt.differentiableAt, hdx.differentiableAt, hdxx.differentiableAt, ?_⟩
  have htilt : ∫ z : ℝ, z * Real.exp (k * t * z) * f₀ z = tiltedMoment f₀ 1 (k * t) * Z t := by
    rw [tiltedMoment_def]; simp only [pow_one]; exact (div_mul_cancel₀ _ hZp.ne').symm
  rw [show ∫ z : ℝ, z * diffRealSol k ν ζ f₀ z t = tiltedMoment f₀ 1 (k * t) + (ν * t +
      ζ * k * t ^ 2) by rw [← meanProductivity_def, meanProductivity_diffRealSol k ν hζ hf_nn
      hf_int1 hf_exp ht, diffMeanFormula_def],
    hdt.deriv, hdx.deriv, iteratedDeriv_succ, iteratedDeriv_one, hdxx.deriv, hNt_val, htilt,
    diffRealSol_eq_div_Z]; dsimp only [N, Z]; field_simp [hZp.ne']; ring

end ExactRealSpaceSolution

end Papers.arxiv_2501_01795
