module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Akshay Kumar, Jarvis Haupt, "Towards
   Understanding Gradient Flow Dynamics of Homogeneous Neural Networks Beyond the Origin",
   arXiv:2502.15952 (v1), https://arxiv.org/abs/2502.15952. Original paper copyright (c) 2026
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2502_15952.Flows

public import PaperLib.Analysis.ODE.LocalDependence
import PaperLib.Analysis.ODE.LyapunovComparison
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-!
# Loss Residual Estimates, Flow Lipschitz Stability, and Auxiliary Grönwall Lemmas

Formalization of the smooth loss residual estimates, gradient-flow continuous dependence, and
scalar auxiliary inequalities from Kumar & Haupt, `arXiv:2502.15952v3`.

## Main declarations

* `lossResidual`, `neg_trainingLossGrad_eq_grad_ncf_sub_lossResidual`,
  `inner_lossResidual_self_eq`, `inner_lossResidual_self_nonneg`, `norm_lossResidual_le`,
  `norm_lossResidual_le_two`, `norm_lossResidual_sub_le`, `norm_lossResidual_sub_le_two`:
  residual $f(w)$ and global homogeneous norm and Lipschitz estimates.
* `gradFlow_lipschitz_on_Icc`, `gfSol_lipschitz_on_shift`: continuous dependence of gradient flow
  on any common two-sided existence interval where trajectories remain bounded (`err_bd_gf`).
* `antitoneOn_one_sub_div_one_sub`, `monotoneOn_inv_one_sub`, `exp_neg_integral_div_one_sub`,
  `exp_neg_integral_div_sub`, `gronwall_linear_inhomog`: scalar ratio monotonicity, integrating
  factor, and inhomogeneous Grönwall inequality (`inc_dec`, `int_factor`, `gronwall_ineq`).

## Source correspondence

* `sample.tex`:
  - Residual bounds: `lossResidual`, `norm_lossResidual_le`, `norm_lossResidual_sub_le`.
  - Lem. `\label{err_bd_gf}`: `gradFlow_lipschitz_on_Icc`.
  - Lem. `\label{inc_dec}`, `\label{gronwall_ineq}`:
    `antitoneOn_one_sub_div_one_sub`, `monotoneOn_inv_one_sub`, `exp_neg_integral_div_one_sub`,
    `gronwall_linear_inhomog`.

## Formalization Notes

* Lemma `\label{err_bd_gf}` omits backward-time existence hypotheses (gradient flow can blow up in
  finite negative time even for `L = 2`, and in finite positive time for `L > 2` with unbounded
  losses); `gradFlow_lipschitz_on_Icc` states the bound on any common bounded existence interval.
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

/-! ### 1. Smooth Loss Residual and Global Homogeneous Lipschitz Estimates -/

section LossResidual

variable {d k n : ℕ}

/-- Residual difference `f(w) := ∇ N(w) + ∇ L(w)` between the NCF gradient flow and training-loss
gradient flow: `∑ i, (ℓ'(H(x_i; w), y_i) - ℓ'(0, y_i)) • ∇ H(x_i; w)`. -/
noncomputable def lossResidual
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin k)) : EuclideanSpace ℝ (Fin k) :=
  ∑ i : Fin n,
    (deriv (fun p ↦ ℓ p (y i)) (H (x i) w) - deriv (fun p ↦ ℓ p (y i)) 0) • ∇ (H (x i)) w

theorem lossResidual_def
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ) :
    lossResidual H x y ℓ = fun w ↦ ∑ i : Fin n,
      (deriv (fun p ↦ ℓ p (y i)) (H (x i) w) - deriv (fun p ↦ ℓ p (y i)) 0) •
        ∇ (H (x i)) w := rfl

@[simp, grind =]
theorem lossResidual_apply
    (H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ)
    (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ) (ℓ : ℝ → ℝ → ℝ)
    (w : EuclideanSpace ℝ (Fin k)) :
    lossResidual H x y ℓ w = ∑ i : Fin n,
      (deriv (fun p ↦ ℓ p (y i)) (H (x i) w) - deriv (fun p ↦ ℓ p (y i)) 0) •
        ∇ (H (x i)) w := rfl

/-- Exact vector-field decomposition `-∇ L(w) = ∇ N(w) - lossResidual H x y ℓ w`. -/
theorem neg_trainingLossGrad_eq_grad_ncf_sub_lossResidual
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    -trainingLossGrad H x y ℓ w =
      ∇ (neuralCorrelation H x y ℓ) w - lossResidual H x y ℓ w := by
  rw [trainingLossGrad_apply, neuralCorrelation_gradient_eq hH x y ℓ w, lossResidual_apply,
    ← Finset.sum_neg_distrib, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ ↦ ?_
  rw [← neg_smul, ← sub_smul]
  congr 1; ring

/-- Radial dissipation identity for `lossResidual`. -/
theorem inner_lossResidual_self_eq
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) (x : Fin n → EuclideanSpace ℝ (Fin d)) (y : Fin n → ℝ)
    (ℓ : ℝ → ℝ → ℝ) (w : EuclideanSpace ℝ (Fin k)) :
    ⟪w, lossResidual H x y ℓ w⟫_ℝ =
      L * ∑ i : Fin n, (deriv (fun p ↦ ℓ p (y i)) (H (x i) w) -
        deriv (fun p ↦ ℓ p (y i)) 0) * H (x i) w := by
  rw [lossResidual_apply, inner_sum]
  have hterm : ∀ i : Fin n,
      ⟪w, (deriv (fun p ↦ ℓ p (y i)) (H (x i) w) - deriv (fun p ↦ ℓ p (y i)) 0) •
          ∇ (H (x i)) w⟫_ℝ =
        L * ((deriv (fun p ↦ ℓ p (y i)) (H (x i) w) - deriv (fun p ↦ ℓ p (y i)) 0) *
          H (x i) w) := fun i ↦ by
    rw [real_inner_smul_right,
      euler_inner_gradient_self (hH.posHomog (x i)) (hH.differentiable (x i) w)]
    ring
  simp_rw [hterm, ← Finset.mul_sum]

/-- Nonnegativity of `⟪w, lossResidual H x y ℓ w⟫_ℝ` under `IsSmoothConvexLoss`. -/
theorem inner_lossResidual_self_nonneg
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    (w : EuclideanSpace ℝ (Fin k)) :
    0 ≤ ⟪w, lossResidual H x y ℓ w⟫_ℝ := by
  rw [inner_lossResidual_self_eq hH x y ℓ w]
  refine mul_nonneg (by linarith [hH.deg_ge_two]) (Finset.sum_nonneg fun i _ ↦ ?_)
  simpa only [sub_zero] using hℓ.monotone_deriv i (H (x i) w) 0

/-- **Eq. `lips_res_Lhm`**: global homogeneous bound `‖lossResidual w‖ ≤ β * ‖w‖ ^ (2 * L - 1)`.
-/
theorem norm_lossResidual_le
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ β > (0 : ℝ), ∀ w : EuclideanSpace ℝ (Fin k),
      ‖lossResidual H x y ℓ w‖ ≤ β * ‖w‖ ^ (2 * L - 1) := by
  obtain ⟨K_ℓ, hK_ℓ, hK_ℓ_lip⟩ := hℓ.smooth_lip
  have hH_ex : ∀ i : Fin n, ∃ μ ≥ (0 : ℝ), ∀ w, |H (x i) w| ≤ μ * ‖w‖ ^ L :=
    fun i ↦ hH.abs_le_mul_rpow (x i)
  have hG_ex : ∀ i : Fin n, ∃ μ ≥ (0 : ℝ), ∀ w, ‖∇ (H (x i)) w‖ ≤ μ * ‖w‖ ^ (L - 1) :=
    fun i ↦ hH.norm_grad_le_mul_rpow (x i)
  choose μH hμH_nn hμH using hH_ex
  choose μG hμG_nn hμG using hG_ex
  have hsum_nn : 0 ≤ ∑ i : Fin n, μH i * μG i :=
    Finset.sum_nonneg fun i _ ↦ mul_nonneg (hμH_nn i) (hμG_nn i)
  let β : ℝ := K_ℓ * (∑ i : Fin n, μH i * μG i) + 1
  have hβ_pos : 0 < β := by positivity
  refine ⟨β, hβ_pos, fun w ↦ ?_⟩
  have hL_nn : 0 ≤ 2 * L - 1 := by linarith [hH.deg_ge_two]
  have hterm : ∀ i : Fin n,
      ‖(deriv (fun p ↦ ℓ p (y i)) (H (x i) w) - deriv (fun p ↦ ℓ p (y i)) 0) •
          ∇ (H (x i)) w‖ ≤ K_ℓ * (μH i * μG i) * ‖w‖ ^ (2 * L - 1) := fun i ↦ by
    rw [norm_smul, Real.norm_eq_abs]
    have hlip := hK_ℓ_lip i (H (x i) w) 0
    rw [sub_zero] at hlip
    have h1 : |deriv (fun p ↦ ℓ p (y i)) (H (x i) w) - deriv (fun p ↦ ℓ p (y i)) 0| ≤
        K_ℓ * (μH i * ‖w‖ ^ L) := hlip.trans (mul_le_mul_of_nonneg_left (hμH i w) hK_ℓ.le)
    have hpow : ‖w‖ ^ L * ‖w‖ ^ (L - 1) = ‖w‖ ^ (2 * L - 1) := by
      rcases eq_or_lt_of_le (norm_nonneg w) with h0 | hpos
      · rw [← h0, Real.zero_rpow (by linarith [hH.deg_ge_two]),
          Real.zero_rpow (by linarith [hH.deg_ge_two]),
          Real.zero_rpow (by linarith [hH.deg_ge_two]), zero_mul]
      · rw [← Real.rpow_add hpos]; congr 1; ring
    calc |deriv (fun p ↦ ℓ p (y i)) (H (x i) w) - deriv (fun p ↦ ℓ p (y i)) 0| *
          ‖∇ (H (x i)) w‖
        ≤ (K_ℓ * (μH i * ‖w‖ ^ L)) * (μG i * ‖w‖ ^ (L - 1)) :=
          mul_le_mul h1 (hμG i w) (norm_nonneg _)
            (mul_nonneg hK_ℓ.le (mul_nonneg (hμH_nn i) (Real.rpow_nonneg (norm_nonneg _) _)))
      _ = K_ℓ * (μH i * μG i) * (‖w‖ ^ L * ‖w‖ ^ (L - 1)) := by ring
      _ = K_ℓ * (μH i * μG i) * ‖w‖ ^ (2 * L - 1) := by rw [hpow]
  calc ‖lossResidual H x y ℓ w‖
      ≤ ∑ i : Fin n, ‖(deriv (fun p ↦ ℓ p (y i)) (H (x i) w) -
          deriv (fun p ↦ ℓ p (y i)) 0) • ∇ (H (x i)) w‖ := norm_sum_le _ _
    _ ≤ ∑ i : Fin n, K_ℓ * (μH i * μG i) * ‖w‖ ^ (2 * L - 1) :=
        Finset.sum_le_sum fun i _ ↦ hterm i
    _ = K_ℓ * (∑ i : Fin n, μH i * μG i) * ‖w‖ ^ (2 * L - 1) := by
        rw [← Finset.sum_mul, ← Finset.mul_sum]
    _ ≤ β * ‖w‖ ^ (2 * L - 1) := by
        gcongr; dsimp [β]; linarith

/-- **Eq. `lips_res_2hm`**: 2-homogeneous residual norm bound `‖lossResidual w‖ ≤ β * ‖w‖ ^ 3`. -/
theorem norm_lossResidual_le_two
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsPosHomogNetwork H 2) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ β > (0 : ℝ), ∀ w : EuclideanSpace ℝ (Fin k), ‖lossResidual H x y ℓ w‖ ≤ β * ‖w‖ ^ 3 := by
  obtain ⟨β, hβ, hbd⟩ := norm_lossResidual_le hH hℓ x
  refine ⟨β, hβ, fun w ↦ ?_⟩
  simpa only [show (2 * (2 : ℝ) - 1) = (3 : ℕ) by norm_num, Real.rpow_natCast] using hbd w

/-- **Eq. `lips_f_Lhm` (global)**: homogeneous Lipschitz estimate for `lossResidual` holding
globally across all `w₁, w₂` without requiring second derivatives of `H`. -/
theorem norm_lossResidual_sub_le
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ ζ > (0 : ℝ), ∀ w₁ w₂ : EuclideanSpace ℝ (Fin k),
      ‖lossResidual H x y ℓ w₁ - lossResidual H x y ℓ w₂‖ ≤
        ζ * (max ‖w₁‖ ‖w₂‖) ^ (2 * L - 2) * ‖w₁ - w₂‖ := by
  obtain ⟨K_ℓ, hK_ℓ, hK_ℓ_lip⟩ := hℓ.smooth_lip
  have hH_ex : ∀ i : Fin n, ∃ μ ≥ (0 : ℝ), ∀ w, |H (x i) w| ≤ μ * ‖w‖ ^ L :=
    fun i ↦ hH.abs_le_mul_rpow (x i)
  have hG_ex : ∀ i : Fin n, ∃ μ ≥ (0 : ℝ), ∀ w, ‖∇ (H (x i)) w‖ ≤ μ * ‖w‖ ^ (L - 1) :=
    fun i ↦ hH.norm_grad_le_mul_rpow (x i)
  choose μH hμH_nn hμH using hH_ex
  choose μG hμG_nn hμG using hG_ex
  have hLH_ex : ∀ i : Fin n, ∃ LH : ℝ≥0,
      LipschitzOnWith LH (H (x i)) (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    fun i ↦ (hH.locallyLipschitz (x i)).locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall 0 1)
  have hLG_ex : ∀ i : Fin n, ∃ LG : ℝ≥0,
      LipschitzOnWith LG (fun w ↦ ∇ (H (x i)) w)
        (closedBall (0 : EuclideanSpace ℝ (Fin k)) 1) :=
    fun i ↦ (hH.locallyLipschitz_grad (x i)).locallyLipschitzOn.exists_lipschitzOnWith_of_compact
      (isCompact_closedBall 0 1)
  choose LH hLH using hLH_ex
  choose LG hLG using hLG_ex
  have hsum_nn : 0 ≤ ∑ i : Fin n, (μH i * (LG i : ℝ) + (LH i : ℝ) * μG i) :=
    Finset.sum_nonneg fun i _ ↦ add_nonneg
      (mul_nonneg (hμH_nn i) (LG i).coe_nonneg)
      (mul_nonneg (LH i).coe_nonneg (hμG_nn i))
  let ζ : ℝ := K_ℓ * (∑ i : Fin n, (μH i * (LG i : ℝ) + (LH i : ℝ) * μG i)) + 1
  have hζ_pos : 0 < ζ := by positivity
  refine ⟨ζ, hζ_pos, fun w₁ w₂ ↦ ?_⟩
  let R : ℝ := max ‖w₁‖ ‖w₂‖
  rcases eq_or_lt_of_le (le_trans (norm_nonneg w₁) (le_max_left ‖w₁‖ ‖w₂‖)) with hR0 | hRpos
  · have hw1 : w₁ = 0 := norm_eq_zero.mp (le_antisymm (hR0 ▸ le_max_left _ _) (norm_nonneg _))
    have hw2 : w₂ = 0 := norm_eq_zero.mp (le_antisymm (hR0 ▸ le_max_right _ _) (norm_nonneg _))
    simp [hw1, hw2]
  · let u₁ : EuclideanSpace ℝ (Fin k) := R⁻¹ • w₁
    let u₂ : EuclideanSpace ℝ (Fin k) := R⁻¹ • w₂
    have hu1 : u₁ ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le),
        inv_mul_eq_div]
      exact (div_le_one hRpos).mpr (le_max_left _ _)
    have hu2 : u₂ ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) 1 := by
      rw [mem_closedBall_zero_iff, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le),
        inv_mul_eq_div]
      exact (div_le_one hRpos).mpr (le_max_right _ _)
    have hw1_eq : w₁ = R • u₁ := by
      dsimp [u₁]; rw [smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul]
    have hw2_eq : w₂ = R • u₂ := by
      dsimp [u₂]; rw [smul_smul, mul_inv_cancel₀ hRpos.ne', one_smul]
    have hdiff_u : ‖u₁ - u₂‖ = R⁻¹ * ‖w₁ - w₂‖ := by
      dsimp [u₁, u₂]
      rw [← smul_sub, norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr hRpos.le)]
    have hpow_RL : R ^ L * R⁻¹ = R ^ (L - 1) := by
      rw [← Real.rpow_neg_one R, ← Real.rpow_add hRpos, sub_eq_add_neg]
    have hpow_RL1 : R ^ (L - 1) * R⁻¹ = R ^ (L - 2) := by
      rw [← Real.rpow_neg_one R, ← Real.rpow_add hRpos]; congr 1; ring
    have hpow_sum1 : R ^ L * R ^ (L - 2) = R ^ (2 * L - 2) := by
      rw [← Real.rpow_add hRpos]; congr 1; ring
    have hpow_sum2 : R ^ (L - 1) * R ^ (L - 1) = R ^ (2 * L - 2) := by
      rw [← Real.rpow_add hRpos]; congr 1; ring
    have hL_nn : 0 ≤ L := by linarith [hH.deg_ge_two]
    have hL1_nn : 0 ≤ L - 1 := by linarith [hH.deg_ge_two]
    have hsum_eq : lossResidual H x y ℓ w₁ - lossResidual H x y ℓ w₂ =
        ∑ i : Fin n, ((deriv (fun p ↦ ℓ p (y i)) (H (x i) w₁) - deriv (fun p ↦ ℓ p (y i)) 0) •
            ∇ (H (x i)) w₁ -
          (deriv (fun p ↦ ℓ p (y i)) (H (x i) w₂) - deriv (fun p ↦ ℓ p (y i)) 0) •
            ∇ (H (x i)) w₂) := by
      simp only [lossResidual_apply, Finset.sum_sub_distrib]
    rw [hsum_eq]
    have hterm : ∀ i : Fin n,
        ‖(deriv (fun p ↦ ℓ p (y i)) (H (x i) w₁) - deriv (fun p ↦ ℓ p (y i)) 0) •
            ∇ (H (x i)) w₁ -
          (deriv (fun p ↦ ℓ p (y i)) (H (x i) w₂) - deriv (fun p ↦ ℓ p (y i)) 0) •
            ∇ (H (x i)) w₂‖ ≤
          K_ℓ * (μH i * (LG i : ℝ) + (LH i : ℝ) * μG i) * R ^ (2 * L - 2) * ‖w₁ - w₂‖ :=
      fun i ↦ by
      have hμH_i := hμH_nn i
      let a₁ : ℝ := deriv (fun p ↦ ℓ p (y i)) (H (x i) w₁) - deriv (fun p ↦ ℓ p (y i)) 0
      let a₂ : ℝ := deriv (fun p ↦ ℓ p (y i)) (H (x i) w₂) - deriv (fun p ↦ ℓ p (y i)) 0
      let g₁ := ∇ (H (x i)) w₁
      let g₂ := ∇ (H (x i)) w₂
      have hsplit : a₁ • g₁ - a₂ • g₂ = a₁ • (g₁ - g₂) + (a₁ - a₂) • g₂ := by
        rw [smul_sub, sub_smul]; module
      have ha1_le : |a₁| ≤ K_ℓ * (μH i * R ^ L) := by
        have h1 := hK_ℓ_lip i (H (x i) w₁) 0
        rw [sub_zero] at h1
        have h2 := hμH i w₁
        have h3 : ‖w₁‖ ^ L ≤ R ^ L := Real.rpow_le_rpow (norm_nonneg _) (le_max_left _ _) hL_nn
        calc |a₁| ≤ K_ℓ * |H (x i) w₁| := h1
          _ ≤ K_ℓ * (μH i * ‖w₁‖ ^ L) := by gcongr
          _ ≤ K_ℓ * (μH i * R ^ L) := by gcongr
      have hg2_le : ‖g₂‖ ≤ μG i * R ^ (L - 1) := by
        have h2 := hμG i w₂
        have h3 : ‖w₂‖ ^ (L - 1) ≤ R ^ (L - 1) :=
          Real.rpow_le_rpow (norm_nonneg _) (le_max_right _ _) hL1_nn
        exact h2.trans (mul_le_mul_of_nonneg_left h3 (hμG_nn i))
      have hH_lip : |H (x i) w₁ - H (x i) w₂| ≤ (LH i : ℝ) * R ^ (L - 1) * ‖w₁ - w₂‖ := by
        have h1 := (hLH i).dist_le_mul u₁ hu1 u₂ hu2
        rw [Real.dist_eq, dist_eq_norm] at h1
        have hid : H (x i) w₁ - H (x i) w₂ = R ^ L * (H (x i) u₁ - H (x i) u₂) := by
          conv_lhs => rw [hw1_eq, hw2_eq, hH.posHomog (x i) hRpos u₁, hH.posHomog (x i) hRpos u₂]
          ring
        rw [hid, abs_mul, abs_of_pos (Real.rpow_pos_of_pos hRpos L)]
        calc R ^ L * |H (x i) u₁ - H (x i) u₂|
            ≤ R ^ L * ((LH i : ℝ) * ‖u₁ - u₂‖) := by gcongr
          _ = (LH i : ℝ) * (R ^ L * R⁻¹) * ‖w₁ - w₂‖ := by rw [hdiff_u]; ring
          _ = (LH i : ℝ) * R ^ (L - 1) * ‖w₁ - w₂‖ := by rw [hpow_RL]
      have ha12_le : |a₁ - a₂| ≤ K_ℓ * (LH i : ℝ) * R ^ (L - 1) * ‖w₁ - w₂‖ := by
        have hid : a₁ - a₂ =
            deriv (fun p ↦ ℓ p (y i)) (H (x i) w₁) -
              deriv (fun p ↦ ℓ p (y i)) (H (x i) w₂) := by
          dsimp [a₁, a₂]; ring
        rw [hid]
        calc |deriv (fun p ↦ ℓ p (y i)) (H (x i) w₁) -
              deriv (fun p ↦ ℓ p (y i)) (H (x i) w₂)|
            ≤ K_ℓ * |H (x i) w₁ - H (x i) w₂| := hK_ℓ_lip i _ _
          _ ≤ K_ℓ * ((LH i : ℝ) * R ^ (L - 1) * ‖w₁ - w₂‖) := by gcongr
          _ = K_ℓ * (LH i : ℝ) * R ^ (L - 1) * ‖w₁ - w₂‖ := by ring
      have hg12_le : ‖g₁ - g₂‖ ≤ (LG i : ℝ) * R ^ (L - 2) * ‖w₁ - w₂‖ := by
        have h1 := (hLG i).dist_le_mul u₁ hu1 u₂ hu2
        rw [dist_eq_norm, dist_eq_norm] at h1
        have hid : g₁ - g₂ = R ^ (L - 1) • (∇ (H (x i)) u₁ - ∇ (H (x i)) u₂) := by
          dsimp [g₁, g₂]
          conv_lhs =>
            rw [hw1_eq, hw2_eq, euler_gradient_smul (hH.posHomog (x i)) hRpos u₁,
              euler_gradient_smul (hH.posHomog (x i)) hRpos u₂]
          rw [smul_sub]
        rw [hid, norm_smul, Real.norm_of_nonneg (Real.rpow_nonneg hRpos.le _)]
        calc R ^ (L - 1) * ‖∇ (H (x i)) u₁ - ∇ (H (x i)) u₂‖
            ≤ R ^ (L - 1) * ((LG i : ℝ) * ‖u₁ - u₂‖) := by gcongr
          _ = (LG i : ℝ) * (R ^ (L - 1) * R⁻¹) * ‖w₁ - w₂‖ := by rw [hdiff_u]; ring
          _ = (LG i : ℝ) * R ^ (L - 2) * ‖w₁ - w₂‖ := by rw [hpow_RL1]
      calc ‖a₁ • g₁ - a₂ • g₂‖
          ≤ ‖a₁ • (g₁ - g₂)‖ + ‖(a₁ - a₂) • g₂‖ := hsplit ▸ norm_add_le _ _
        _ = |a₁| * ‖g₁ - g₂‖ + |a₁ - a₂| * ‖g₂‖ := by simp [norm_smul]
        _ ≤ (K_ℓ * (μH i * R ^ L)) * ((LG i : ℝ) * R ^ (L - 2) * ‖w₁ - w₂‖) +
              (K_ℓ * (LH i : ℝ) * R ^ (L - 1) * ‖w₁ - w₂‖) * (μG i * R ^ (L - 1)) := by
            gcongr
        _ = K_ℓ * (μH i * (LG i : ℝ)) * (R ^ L * R ^ (L - 2)) * ‖w₁ - w₂‖ +
              K_ℓ * ((LH i : ℝ) * μG i) * (R ^ (L - 1) * R ^ (L - 1)) * ‖w₁ - w₂‖ := by ring
        _ = K_ℓ * (μH i * (LG i : ℝ) + (LH i : ℝ) * μG i) * R ^ (2 * L - 2) * ‖w₁ - w₂‖ := by
            rw [hpow_sum1, hpow_sum2]; ring
    calc ‖∑ i : Fin n, ((deriv (fun p ↦ ℓ p (y i)) (H (x i) w₁) -
            deriv (fun p ↦ ℓ p (y i)) 0) • ∇ (H (x i)) w₁ -
            (deriv (fun p ↦ ℓ p (y i)) (H (x i) w₂) -
            deriv (fun p ↦ ℓ p (y i)) 0) • ∇ (H (x i)) w₂)‖
        ≤ ∑ i : Fin n, ‖(deriv (fun p ↦ ℓ p (y i)) (H (x i) w₁) -
            deriv (fun p ↦ ℓ p (y i)) 0) • ∇ (H (x i)) w₁ -
            (deriv (fun p ↦ ℓ p (y i)) (H (x i) w₂) -
            deriv (fun p ↦ ℓ p (y i)) 0) • ∇ (H (x i)) w₂‖ := norm_sum_le _ _
      _ ≤ ∑ i : Fin n,
            K_ℓ * (μH i * (LG i : ℝ) + (LH i : ℝ) * μG i) * R ^ (2 * L - 2) * ‖w₁ - w₂‖ :=
          Finset.sum_le_sum fun i _ ↦ hterm i
      _ = (K_ℓ * ∑ i : Fin n, (μH i * (LG i : ℝ) + (LH i : ℝ) * μG i)) *
            R ^ (2 * L - 2) * ‖w₁ - w₂‖ := by
          rw [← Finset.sum_mul, ← Finset.sum_mul, ← Finset.mul_sum]
      _ ≤ ζ * R ^ (2 * L - 2) * ‖w₁ - w₂‖ := by
          have hR_nn : 0 ≤ R ^ (2 * L - 2) := Real.rpow_nonneg hRpos.le _
          gcongr; dsimp [ζ]; linarith

/-- **Eq. `lips_f_2hm` (global)**: 2-homogeneous Lipschitz bound for `lossResidual`. -/
theorem norm_lossResidual_sub_le_two
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ}
    (hH : IsPosHomogNetwork H 2) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d)) :
    ∃ ζ > (0 : ℝ), ∀ w₁ w₂ : EuclideanSpace ℝ (Fin k),
      ‖lossResidual H x y ℓ w₁ - lossResidual H x y ℓ w₂‖ ≤
        ζ * (max ‖w₁‖ ‖w₂‖) ^ 2 * ‖w₁ - w₂‖ := by
  obtain ⟨ζ, hζ, hbd⟩ := norm_lossResidual_sub_le hH hℓ x
  refine ⟨ζ, hζ, fun w₁ w₂ ↦ ?_⟩
  simpa only [show (2 * (2 : ℝ) - 2) = (2 : ℕ) by norm_num, Real.rpow_natCast] using hbd w₁ w₂

end LossResidual

/-! ### 2. Gradient Flow Lipschitz Stability on Compact Intervals (`err_bd_gf`) -/

section FlowLipschitz

variable {d k n : ℕ}

/-- **Lemma `err_bd_gf` (repaired on common bounded intervals)**: for any compact interval
`[a, b]`, `t₀ ∈ [a, b]`, and norm radius `R ≥ 0`, there exists `C ≥ 1` (depending only on
`H, x, y, ℓ, a, b, R`) such that any two two-sided local solutions `u₁, u₂` of
`-trainingLossGrad H x y ℓ` remaining inside `closedBall 0 R` on `[a, b]` satisfy
`‖u₁ t - u₂ t‖ ≤ C * ‖u₁ t₀ - u₂ t₀‖` for all `t ∈ [a, b]`. -/
theorem gradFlow_lipschitz_on_Icc
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {a t₀ b R : ℝ} (ha : a ≤ t₀) (hb : t₀ ≤ b) :
    ∃ C ≥ (1 : ℝ), ∀ u₁ u₂ : ℝ → EuclideanSpace ℝ (Fin k),
      ODE.IsLocalODESolIcc (fun w ↦ -trainingLossGrad H x y ℓ w) univ a b u₁ →
      ODE.IsLocalODESolIcc (fun w ↦ -trainingLossGrad H x y ℓ w) univ a b u₂ →
      (∀ t ∈ Icc a b, ‖u₁ t‖ ≤ R ∧ ‖u₂ t‖ ≤ R) →
      ∀ t ∈ Icc a b, ‖u₁ t - u₂ t‖ ≤ C * ‖u₁ t₀ - u₂ t₀‖ := by
  let v := fun w : EuclideanSpace ℝ (Fin k) ↦ -trainingLossGrad H x y ℓ w
  have hv_lip := (trainingLossGrad_locallyLipschitz hH hℓ x).neg
  obtain ⟨K, hK⟩ :=
    (hv_lip.locallyLipschitzOn (s := closedBall 0 R)).exists_lipschitzOnWith_of_compact
      (isCompact_closedBall 0 R)
  let C : ℝ := Real.exp ((K : ℝ) * (b - a))
  have hC_ge1 : 1 ≤ C := Real.one_le_exp (mul_nonneg K.coe_nonneg (by linarith))
  refine ⟨C, hC_ge1, fun u₁ u₂ hu₁ hu₂ hbdd t ht ↦ ?_⟩
  have h_fwd_gron : ∀ (w₀ : ℝ) (y₁ y₂ : ℝ → EuclideanSpace ℝ (Fin k))
      {c e : ℝ} (hce : c ≤ e) (vfield : EuclideanSpace ℝ (Fin k) → EuclideanSpace ℝ (Fin k)),
      LipschitzOnWith K vfield (closedBall 0 R) →
      ODE.IsLocalODESolIcc vfield univ c e y₁ →
      ODE.IsLocalODESolIcc vfield univ c e y₂ →
      (∀ s ∈ Icc c e, ‖y₁ s‖ ≤ R ∧ ‖y₂ s‖ ≤ R) →
      ∀ s ∈ Icc c e, ‖y₁ s - y₂ s‖ ≤ ‖y₁ c - y₂ c‖ * Real.exp ((K : ℝ) * (s - c)) := by
    intro _ y₁ y₂ c e hce vfield hKvf hy₁ hy₂ hy_bdd s hs
    let V : ℝ → ℝ := fun τ ↦ ‖y₁ τ - y₂ τ‖
    have hV_cont : ContinuousOn V (Icc c e) := (hy₁.continuousOn.sub hy₂.continuousOn).norm
    have hV_d : ∀ τ ∈ Ico c e, HasDerivWithinAt V
        (NormedSpace.normTangentPos (y₁ τ - y₂ τ) (vfield (y₁ τ) - vfield (y₂ τ))) (Ici τ) τ :=
      fun τ hτ ↦ ODE.hasDerivWithinAt_norm
        ((hy₁.hasDerivWithinAt_Ici hτ).sub (hy₂.hasDerivWithinAt_Ici hτ))
    have hV_le : ∀ τ ∈ Ico c e,
        NormedSpace.normTangentPos (y₁ τ - y₂ τ) (vfield (y₁ τ) - vfield (y₂ τ)) ≤
          -(-(K : ℝ)) * V τ := fun τ hτ ↦ by
      have hnt := NormedSpace.normTangentPos_le_norm (y₁ τ - y₂ τ) (vfield (y₁ τ) - vfield (y₂ τ))
      have hy1_mem : y₁ τ ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) R := by
        rw [mem_closedBall_zero_iff]; exact (hy_bdd τ (Ico_subset_Icc_self hτ)).1
      have hy2_mem : y₂ τ ∈ closedBall (0 : EuclideanSpace ℝ (Fin k)) R := by
        rw [mem_closedBall_zero_iff]; exact (hy_bdd τ (Ico_subset_Icc_self hτ)).2
      have hdl : ‖vfield (y₁ τ) - vfield (y₂ τ)‖ ≤ (K : ℝ) * ‖y₁ τ - y₂ τ‖ := by
        simpa only [dist_eq_norm] using hKvf.dist_le_mul (y₁ τ) hy1_mem (y₂ τ) hy2_mem
      rw [neg_neg]
      exact hnt.trans hdl
    have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_d hV_le hs
    simpa only [V, neg_mul, neg_neg] using hgron
  rcases le_or_gt t₀ t with ht_ge | ht_lt
  · have hu1' := hu₁.restrict_Icc ha hb le_rfl
    have hu2' := hu₂.restrict_Icc ha hb le_rfl
    have hgron := h_fwd_gron t₀ u₁ u₂ hb v hK hu1' hu2'
      (fun s hs ↦ hbdd s ⟨ha.trans hs.1, hs.2⟩) t ⟨ht_ge, ht.2⟩
    have hexp : Real.exp ((K : ℝ) * (t - t₀)) ≤ C := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (by linarith [ht.2]) K.coe_nonneg
    calc ‖u₁ t - u₂ t‖ ≤ ‖u₁ t₀ - u₂ t₀‖ * Real.exp ((K : ℝ) * (t - t₀)) := hgron
      _ ≤ ‖u₁ t₀ - u₂ t₀‖ * C := mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
      _ = C * ‖u₁ t₀ - u₂ t₀‖ := mul_comm _ _
  · have hu1' := (hu₁.restrict_Icc le_rfl ha hb).timeReverse
    have hu2' := (hu₂.restrict_Icc le_rfl ha hb).timeReverse
    have hK_neg : LipschitzOnWith K (-v) (closedBall 0 R) := by
      refine LipschitzOnWith.of_dist_le_mul fun w₁ hw₁ w₂ hw₂ ↦ ?_
      rw [Pi.neg_apply, Pi.neg_apply, dist_neg_neg]
      exact hK.dist_le_mul w₁ hw₁ w₂ hw₂
    have hgron := h_fwd_gron (-t₀) (fun s ↦ u₁ (-s)) (fun s ↦ u₂ (-s)) (neg_le_neg ha)
      (-v) hK_neg hu1' hu2' (fun s hs ↦ by
        have hns : -s ∈ Icc a b := ⟨by linarith [hs.2], by linarith [hs.1, hb]⟩
        exact hbdd (-s) hns)
      (-t) ⟨neg_le_neg ht_lt.le, neg_le_neg ht.1⟩
    simp only [neg_neg, sub_neg_eq_add] at hgron
    have hexp : Real.exp ((K : ℝ) * (-t + t₀)) ≤ C := by
      apply Real.exp_le_exp.mpr
      exact mul_le_mul_of_nonneg_left (by linarith [ht.1, hb]) K.coe_nonneg
    calc ‖u₁ t - u₂ t‖ ≤ ‖u₁ t₀ - u₂ t₀‖ * Real.exp ((K : ℝ) * (-t + t₀)) := hgron
      _ ≤ ‖u₁ t₀ - u₂ t₀‖ * C := mul_le_mul_of_nonneg_left hexp (norm_nonneg _)
      _ = C * ‖u₁ t₀ - u₂ t₀‖ := mul_comm _ _

/-- **Shifted `gfSol` stability corollary**: uniform Lipschitz stability of `gfSol` around an
arbitrary shifting horizon `Tbase` on `[a, b]` (`a ≤ t₀ ≤ b`) whenever both trajectories exist on
`[0, Tbase + b]` with `0 ≤ Tbase + a` and stay inside `closedBall 0 R`. -/
theorem gfSol_lipschitz_on_shift
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {a t₀ b R : ℝ} (ha : a ≤ t₀) (hb : t₀ ≤ b) :
    ∃ C ≥ (1 : ℝ), ∀ (p q : EuclideanSpace ℝ (Fin k)) (Tbase : ℝ),
      0 ≤ Tbase + a →
      ((Tbase + b : ℝ) : WithTop ℝ) < gfMaxTime H x y ℓ p →
      ((Tbase + b : ℝ) : WithTop ℝ) < gfMaxTime H x y ℓ q →
      (∀ t ∈ Icc a b, ‖gfSol H x y ℓ p (Tbase + t)‖ ≤ R ∧
        ‖gfSol H x y ℓ q (Tbase + t)‖ ≤ R) →
      ∀ t ∈ Icc a b, ‖gfSol H x y ℓ p (Tbase + t) - gfSol H x y ℓ q (Tbase + t)‖ ≤
        C * ‖gfSol H x y ℓ p (Tbase + t₀) - gfSol H x y ℓ q (Tbase + t₀)‖ := by
  obtain ⟨C, hC, hgf⟩ := gradFlow_lipschitz_on_Icc hH hℓ x ha hb
  refine ⟨C, hC, fun p q Tbase hTa hTp hTq hbdd t ht ↦ ?_⟩
  have hmaps : MapsTo (fun s : ℝ ↦ Tbase + s) (Icc a b) (Icc 0 (Tbase + b)) :=
    fun s hs ↦ ⟨by linarith [hs.1], by linarith [hs.2]⟩
  have hTb_nn : 0 ≤ Tbase + b := by linarith
  have hp_sol : ODE.IsLocalODESolIcc (fun w ↦ -trainingLossGrad H x y ℓ w) univ a b
      (fun s ↦ gfSol H x y ℓ p (Tbase + s)) := by
    have hloc := gfSol_isLocalForwardODESol hH hℓ x p hTb_nn hTp
    refine ⟨ha.trans hb, fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
    have hd := (hloc.hasDerivWithinAt (hmaps hs)).scomp s
      (((hasDerivAt_const s Tbase).add (hasDerivAt_id' s)).hasDerivWithinAt) hmaps
    simpa only [zero_add, one_smul, Function.comp_def] using hd
  have hq_sol : ODE.IsLocalODESolIcc (fun w ↦ -trainingLossGrad H x y ℓ w) univ a b
      (fun s ↦ gfSol H x y ℓ q (Tbase + s)) := by
    have hloc := gfSol_isLocalForwardODESol hH hℓ x q hTb_nn hTq
    refine ⟨ha.trans hb, fun _ _ ↦ mem_univ _, fun s hs ↦ ?_⟩
    have hd := (hloc.hasDerivWithinAt (hmaps hs)).scomp s
      (((hasDerivAt_const s Tbase).add (hasDerivAt_id' s)).hasDerivWithinAt) hmaps
    simpa only [zero_add, one_smul, Function.comp_def] using hd
  exact hgf _ _ hp_sol hq_sol hbdd t ht

end FlowLipschitz

/-! ### 3. Auxiliary Monotonicity, Integrating Factor, and Grönwall Lemmas (`inc_dec`,
`int_factor`, `gronwall_ineq`) -/

section AuxiliaryLemmas

/-- **Lemma `inc_dec`, Part 1**: for `0 < η₂ < η₁`, `(1 - η₁ * t) / (1 - η₂ * t)` is antitone on
`[0, 1 / η₁)`. -/
theorem antitoneOn_one_sub_div_one_sub {η₁ η₂ : ℝ} (hη₂ : 0 < η₂) (hη : η₂ < η₁) :
    AntitoneOn (fun t : ℝ ↦ (1 - η₁ * t) / (1 - η₂ * t)) (Ico 0 (1 / η₁)) := by
  have hη₁ : 0 < η₁ := hη₂.trans hη
  intro s hs t ht hst
  have hs_pos : 0 < 1 - η₂ * s := by
    rcases eq_or_lt_of_le hs.1 with rfl | hs0
    · norm_num
    · have h1 : η₂ * s < η₁ * s := mul_lt_mul_of_pos_right hη hs0
      have h2 : η₁ * s < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hη₁).mp hs.2
      linarith
  have ht_pos : 0 < 1 - η₂ * t := by
    rcases eq_or_lt_of_le ht.1 with rfl | ht0
    · norm_num
    · have h1 : η₂ * t < η₁ * t := mul_lt_mul_of_pos_right hη ht0
      have h2 : η₁ * t < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hη₁).mp ht.2
      linarith
  rw [div_le_div_iff₀ ht_pos hs_pos]
  nlinarith

/-- **Lemma `inc_dec`, Part 2**: for `0 < η`, `(1 - η * t)⁻¹` is monotone on `[0, 1 / η)`. -/
theorem monotoneOn_inv_one_sub {η : ℝ} (hη : 0 < η) :
    MonotoneOn (fun t : ℝ ↦ (1 - η * t)⁻¹) (Ico 0 (1 / η)) := fun s _ t ht hst ↦ by
  have ht_pos : 0 < 1 - η * t := by
    have : η * t < 1 := by rw [mul_comm]; exact (lt_div_iff₀ hη).mp ht.2
    linarith
  exact inv_anti₀ ht_pos (by nlinarith)

/-- **Lemma `int_factor`**: for `a > 0`, `b : ℝ`, and `t ∈ [0, 1 / a)`,
`Real.exp (-∫ s in 0..t, b / (1 - a * s)) = (1 - a * t) ^ (b / a)`. -/
theorem exp_neg_integral_div_one_sub {a : ℝ} (ha : 0 < a) (b : ℝ) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) (1 / a)) :
    Real.exp (-∫ s in (0 : ℝ)..t, b / (1 - a * s)) = (1 - a * t) ^ (b / a) := by
  let F : ℝ → ℝ := fun s ↦ -(b / a) * Real.log (1 - a * s)
  have h1mat : 0 < 1 - a * t := by
    have : a * t < 1 := by rw [mul_comm]; exact (lt_div_iff₀ ha).mp ht.2
    linarith
  have hderiv : ∀ s ∈ uIcc (0 : ℝ) t, HasDerivAt F (b / (1 - a * s)) s := fun s hs ↦ by
    rw [uIcc_of_le ht.1] at hs
    have h1mas : 0 < 1 - a * s := by linarith [mul_le_mul_of_nonneg_left hs.2 ha.le]
    have hlin : HasDerivAt (fun u : ℝ ↦ 1 - a * u) (-a) s := by
      have := ((hasDerivAt_id' s).const_mul a).const_sub (1 : ℝ)
      simpa only [mul_one] using this
    have hlog := hlin.log h1mas.ne'
    have hF := hlog.const_mul (-(b / a))
    refine hF.congr_deriv ?_
    field_simp [ha.ne', h1mas.ne']
  have hcont : ContinuousOn (fun s : ℝ ↦ b / (1 - a * s)) (Icc 0 t) := by
    refine continuousOn_const.div (continuousOn_const.sub (continuousOn_const.mul continuousOn_id))
      fun s hs ↦ ?_
    have h1mas : 0 < 1 - a * s := by linarith [mul_le_mul_of_nonneg_left hs.2 ha.le]
    exact h1mas.ne'
  have hint := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv
    (hcont.intervalIntegrable_of_Icc ht.1)
  have hF0 : F 0 = 0 := by simp [F]
  rw [hint, hF0, sub_zero]
  have hneg : -(-(b / a) * Real.log (1 - a * t)) = Real.log (1 - a * t) * (b / a) := by ring
  rw [hneg, ← Real.rpow_def_of_pos h1mat]

/-- Shifted integrating-factor evaluation: for `T > 0`, `c : ℝ`, and `t ∈ [0, T)`,
`Real.exp (-∫ s in 0..t, c / (T - s)) = (1 - t / T) ^ c`. -/
theorem exp_neg_integral_div_sub {T : ℝ} (hT : 0 < T) (c : ℝ) {t : ℝ}
    (ht : t ∈ Ico (0 : ℝ) T) :
    Real.exp (-∫ s in (0 : ℝ)..t, c / (T - s)) = (1 - t / T) ^ c := by
  have ht' : t ∈ Ico (0 : ℝ) (1 / T⁻¹) := ⟨ht.1, by simpa using ht.2⟩
  have hif := exp_neg_integral_div_one_sub (inv_pos.mpr hT) (c / T) ht'
  have heq : (fun s : ℝ ↦ c / (T - s)) = fun s : ℝ ↦ (c / T) / (1 - T⁻¹ * s) := by
    funext s
    by_cases hs : s = T
    · simp [hs, inv_mul_cancel₀ hT.ne']
    · field_simp [hT.ne']
  have hpow : c / T / T⁻¹ = c := by field_simp [hT.ne']
  have hbase : 1 - T⁻¹ * t = 1 - t / T := by ring
  rw [heq, hif, hpow, hbase]

/-- **Lemma `gronwall_ineq` (one-sided differential form)**: if `x` is continuous on `[a, b]` with
right-derivative `x'(t) ≤ g(t) x(t) + h(t)` on `[a, b)` for continuous `g, h`, then for all
`t ∈ [a, b]`, `x(t) ≤ (P t)⁻¹ * (x(a) + ∫ s in a..t, P s * h s)` where
`P(t) = Real.exp (-∫ s in a..t, g s)`. -/
theorem gronwall_linear_inhomog {x x' g h : ℝ → ℝ} {a b : ℝ} (hab : a ≤ b)
    (hx_cont : ContinuousOn x (Icc a b))
    (hx_deriv : ∀ t ∈ Ico a b, HasDerivWithinAt x (x' t) (Ici t) t)
    (hg_cont : ContinuousOn g (Icc a b))
    (hh_cont : ContinuousOn h (Icc a b))
    (hineq : ∀ t ∈ Ico a b, x' t ≤ g t * x t + h t) :
    let P : ℝ → ℝ := fun t ↦ Real.exp (-∫ s in a..t, g s)
    ∀ t ∈ Icc a b, x t ≤ (P t)⁻¹ * (x a + ∫ s in a..t, P s * h s) := by
  intro P t ht
  have hprim_g_cont : ContinuousOn (fun r ↦ ∫ s in a..r, g s) (Icc a b) :=
    uIcc_of_le hab ▸
      intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hab ▸ hg_cont.integrableOn_Icc)
  have hP_cont : ContinuousOn P (Icc a b) :=
    Real.continuous_exp.comp_continuousOn hprim_g_cont.neg
  have hPh_cont : ContinuousOn (fun s ↦ P s * h s) (Icc a b) := hP_cont.mul hh_cont
  have hprim_Ph_cont : ContinuousOn (fun r ↦ ∫ s in a..r, P s * h s) (Icc a b) :=
    uIcc_of_le hab ▸
      intervalIntegral.continuousOn_primitive_interval (uIcc_of_le hab ▸ hPh_cont.integrableOn_Icc)
  let F : ℝ → ℝ := fun r ↦ P r * x r - ∫ s in a..r, P s * h s
  have hF_cont : ContinuousOn F (Icc a b) := (hP_cont.mul hx_cont).sub hprim_Ph_cont
  have hprim_Ici : ∀ {φ : ℝ → ℝ} {r : ℝ}, ContinuousOn φ (Icc a b) → r ∈ Ico a b →
      HasDerivWithinAt (fun u ↦ ∫ s in a..u, φ s) (φ r) (Ici r) r := fun {φ r} hφ hr ↦ by
    have hmem : Icc a b ∈ 𝓝[>] r := Icc_mem_nhdsGT_of_mem hr
    have hsub : uIcc a r ⊆ Icc a b := by rw [uIcc_of_le hr.1]; exact Icc_subset_Icc_right hr.2.le
    exact intervalIntegral.integral_hasDerivWithinAt_right
      (hφ.integrableOn_Icc.mono_set hsub).intervalIntegrable
      ((hφ.stronglyMeasurableAtFilter_nhdsWithin measurableSet_Icc r).filter_mono
        (nhdsWithin_le_of_mem hmem))
      ((hφ r (Ico_subset_Icc_self hr)).mono_of_mem_nhdsWithin hmem)
  have hP_deriv : ∀ r ∈ Ico a b, HasDerivWithinAt P (-g r * P r) (Ici r) r := fun r hr ↦ by
    have hd := (hprim_Ici hg_cont hr).neg
    have hexp := (Real.hasDerivAt_exp (-∫ s in a..r, g s)).comp_hasDerivWithinAt r hd
    refine hexp.congr_deriv ?_
    dsimp [P]; ring
  have hF_deriv : ∀ r ∈ Ico a b,
      HasDerivWithinAt F (P r * (x' r - (g r * x r + h r))) (Ici r) r := fun r hr ↦ by
    have h1 := (hP_deriv r hr).mul (hx_deriv r hr)
    have h2 := hprim_Ici hPh_cont hr
    refine (h1.sub h2).congr_deriv ?_
    ring
  have hF_le : ∀ r ∈ Ico a b, P r * (x' r - (g r * x r + h r)) ≤ -0 * F r := fun r hr ↦ by
    rw [neg_zero, zero_mul]
    exact mul_nonpos_of_nonneg_of_nonpos (Real.exp_pos _).le (sub_nonpos.mpr (hineq r hr))
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hF_cont hF_deriv hF_le ht
  have hFa : F a = x a := by
    simp [F, P]
  rw [hFa, zero_mul, neg_zero, Real.exp_zero, mul_one] at hgron
  have hPt_pos : 0 < P t := Real.exp_pos _
  have hmul : P t * x t ≤ x a + ∫ s in a..t, P s * h s := by dsimp [F] at hgron; linarith
  calc x t = (P t)⁻¹ * (P t * x t) := by rw [← mul_assoc, inv_mul_cancel₀ hPt_pos.ne', one_mul]
    _ ≤ (P t)⁻¹ * (x a + ∫ s in a..t, P s * h s) :=
        mul_le_mul_of_nonneg_left hmul (inv_pos.mpr hPt_pos).le

end AuxiliaryLemmas

end Papers.arxiv_2502_15952
