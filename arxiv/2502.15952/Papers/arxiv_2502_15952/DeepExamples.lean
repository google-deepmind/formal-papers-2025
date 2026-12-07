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

public import Papers.arxiv_2502_15952.DeepHomogeneous
public import Papers.arxiv_2502_15952.Examples

import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecialFunctions.Sqrt
import TauCeti.Analysis.Calculus.Gradient

/-!
# Perturbation Remark (`remark_diff`) and Deep Homogeneous Non-Vacuity Example

Formalization of Remark `\label{remark_diff}` and the Appendix `\label{additonal_results}`
perturbation/escape-time analysis, together with a joint intended-domain
non-vacuity example for `main_thm_deepHomog` from Kumar & Haupt,
`arXiv:2502.15952v3`.

## Main declarations

* `remark_diff_gronwall`, `remark_diff_escape_time_gt_two`: global Grönwall bound
  `\label{bd_psi_diff}` showing exponential divergence `exp(κ t) * δ * ε * ‖b‖` and asymptotic
  dominance of deep escape time `(1 / δ^(L-2)) / (L(L-2)N(w_*))` over `log(1/(δε)) / κ`
  (`Remark \label{remark_diff}`, Appendix lines 2598–2611).
* `ex3H`, `ex3H_isPosHomogNetwork`, `ex3DataY`, `ex3_kkt`, `ex3_ncfSol_and_stableSet`,
  `main_thm_deepHomog_nonvacuous`: genuine 2D cubic 3-homogeneous network example
  (`w₀ = (1/√2, 1/√2) ≠ w_* = (1, 0)`) exhibiting finite-time NCF blowup at `√2 / 12` and
  jointly inhabiting `main_thm_deepHomog`.

## Source correspondence

* `sample.tex`:
  - Rem. `\label{remark_diff}` (lines 424–427) and Appendix `\label{bd_psi_diff}`
    (lines 2598–2611): `remark_diff_gronwall`, `remark_diff_escape_time_gt_two`.
  - Thm. `\label{main_thm_Lhm}` non-vacuity: `main_thm_deepHomog_nonvacuous`.

## Formalization Notes

* Line 2611 in Appendix `\label{additonal_results}` prints `L(L-2\mathcal{N}(w_*))` in place of
  `L(L-2)\mathcal{N}(w_*)`; `remark_diff_escape_time_gt_two` formalizes the intended factor
  `L * (L - 2) * Nbar`.
-/

@[expose] public section

namespace Papers.arxiv_2502_15952

open Filter MeasureTheory Metric Set
open scoped BigOperators ContDiff Gradient InnerProductSpace NNReal Topology

/-! ### 1. Remark `remark_diff` and Appendix Divergence Bound (`bd_psi_diff`) -/

section RemarkDiff

/-- **Remark `remark_diff` / Eq. `bd_psi_diff`** (`sample.tex` lines 424–427 and 2600–2610):
if `trainingLossGrad H x y ℓ` is globally `κ`-Lipschitz, then gradient flow trajectories starting
from `δ • (w_* + ε • b)` and `δ • w_*` satisfy `‖ψ(t, δ(w_* + ε b)) - ψ(t, δ w_*)‖ ≤
exp(κ t) * (δ * ε * ‖b‖)` on any common forward existence interval `[0, t]`. -/
theorem remark_diff_gronwall {d k n : ℕ}
    {H : EuclideanSpace ℝ (Fin d) → EuclideanSpace ℝ (Fin k) → ℝ} {L : ℝ}
    (hH : IsPosHomogNetwork H L) {ℓ : ℝ → ℝ → ℝ} {y : Fin n → ℝ}
    (hℓ : IsSmoothConvexLoss ℓ y) (x : Fin n → EuclideanSpace ℝ (Fin d))
    {κ : ℝ} (hκ : 0 < κ) (hlip : LipschitzWith ⟨κ, hκ.le⟩ (trainingLossGrad H x y ℓ))
    (wstar b : EuclideanSpace ℝ (Fin k)) {δ ε t : ℝ} (hδ : 0 ≤ δ) (hε : 0 ≤ ε) (ht : 0 ≤ t)
    (ht1 : (t : WithTop ℝ) < gfMaxTime H x y ℓ (δ • (wstar + ε • b)))
    (ht2 : (t : WithTop ℝ) < gfMaxTime H x y ℓ (δ • wstar)) :
    ‖gfSol H x y ℓ (δ • (wstar + ε • b)) t - gfSol H x y ℓ (δ • wstar) t‖ ≤
      Real.exp (κ * t) * (δ * ε * ‖b‖) := by
  let u₁ := gfSol H x y ℓ (δ • (wstar + ε • b))
  let u₂ := gfSol H x y ℓ (δ • wstar)
  have hloc1 := gfSol_isLocalForwardODESol hH hℓ x (δ • (wstar + ε • b)) ht ht1
  have hloc2 := gfSol_isLocalForwardODESol hH hℓ x (δ • wstar) ht ht2
  let V : ℝ → ℝ := fun s ↦ ‖u₁ s - u₂ s‖ ^ 2
  have hV_cont : ContinuousOn V (Icc 0 t) :=
    (hloc1.continuousOn.sub hloc2.continuousOn).norm.pow 2
  have hV_d : ∀ s ∈ Ico 0 t, HasDerivWithinAt V
      (2 * ⟪u₁ s - u₂ s, (-trainingLossGrad H x y ℓ (u₁ s)) -
        (-trainingLossGrad H x y ℓ (u₂ s))⟫_ℝ) (Ici s) s := fun s hs ↦
    ODE.hasDerivWithinAt_norm_sq
      ((hloc1.hasDerivWithinAt_Ici hs).sub (hloc2.hasDerivWithinAt_Ici hs))
  have hV_le : ∀ s ∈ Ico 0 t,
      2 * ⟪u₁ s - u₂ s, (-trainingLossGrad H x y ℓ (u₁ s)) -
        (-trainingLossGrad H x y ℓ (u₂ s))⟫_ℝ ≤ -(-(2 * κ)) * V s := fun s _ ↦ by
    have hinner : ⟪u₁ s - u₂ s, (-trainingLossGrad H x y ℓ (u₁ s)) -
        (-trainingLossGrad H x y ℓ (u₂ s))⟫_ℝ ≤
        ‖u₁ s - u₂ s‖ * ‖trainingLossGrad H x y ℓ (u₁ s) - trainingLossGrad H x y ℓ (u₂ s)‖ := by
      have hid : (-trainingLossGrad H x y ℓ (u₁ s)) - (-trainingLossGrad H x y ℓ (u₂ s)) =
          -(trainingLossGrad H x y ℓ (u₁ s) - trainingLossGrad H x y ℓ (u₂ s)) := by abel
      rw [hid, inner_neg_right]
      exact (neg_le_abs _).trans (by
        simpa only [abs_neg] using abs_real_inner_le_norm (u₁ s - u₂ s)
          (trainingLossGrad H x y ℓ (u₁ s) - trainingLossGrad H x y ℓ (u₂ s)))
    have hkl : ‖trainingLossGrad H x y ℓ (u₁ s) - trainingLossGrad H x y ℓ (u₂ s)‖ ≤
        κ * ‖u₁ s - u₂ s‖ := by
      have hdist := hlip.dist_le_mul (u₁ s) (u₂ s)
      rw [dist_eq_norm, dist_eq_norm] at hdist
      exact hdist
    have hmul :
        ‖u₁ s - u₂ s‖ *
          ‖trainingLossGrad H x y ℓ (u₁ s) - trainingLossGrad H x y ℓ (u₂ s)‖ ≤
        κ * ‖u₁ s - u₂ s‖ ^ 2 := by
      calc ‖u₁ s - u₂ s‖ * ‖trainingLossGrad H x y ℓ (u₁ s) - trainingLossGrad H x y ℓ (u₂ s)‖
          ≤ ‖u₁ s - u₂ s‖ * (κ * ‖u₁ s - u₂ s‖) :=
            mul_le_mul_of_nonneg_left hkl (norm_nonneg _)
        _ = κ * ‖u₁ s - u₂ s‖ ^ 2 := by ring
    calc 2 * ⟪u₁ s - u₂ s, (-trainingLossGrad H x y ℓ (u₁ s)) -
          (-trainingLossGrad H x y ℓ (u₂ s))⟫_ℝ
        ≤ 2 * (‖u₁ s - u₂ s‖ *
            ‖trainingLossGrad H x y ℓ (u₁ s) - trainingLossGrad H x y ℓ (u₂ s)‖) := by gcongr
      _ ≤ 2 * (κ * ‖u₁ s - u₂ s‖ ^ 2) := by gcongr
      _ = -(-(2 * κ)) * V s := by dsimp [V]; ring
  have hgron := ODE.le_mul_exp_of_hasDerivWithinAt_le_neg_mul_Icc hV_cont hV_d hV_le ⟨ht, le_rfl⟩
  have hV0 : V 0 = (δ * ε * ‖b‖) ^ 2 := by
    dsimp [V, u₁, u₂]
    rw [gfSol_zero, gfSol_zero, smul_add, add_sub_cancel_left, smul_smul, norm_smul,
      Real.norm_of_nonneg (mul_nonneg hδ hε)]
  rw [hV0, sub_zero, show -(-(2 * κ) * t) = ((2 : ℕ) : ℝ) * (κ * t) by ring,
    Real.exp_nat_mul] at hgron
  have hsq : ‖u₁ t - u₂ t‖ ^ 2 ≤ (Real.exp (κ * t) * (δ * ε * ‖b‖)) ^ 2 := by
    nlinarith [hgron]
  exact le_of_pow_le_pow_left₀ two_ne_zero (by positivity) hsq

/-- **Remark `remark_diff` / Escape-Time Dominance (`L > 2`)** (`sample.tex` line 2611): for any
`L > 2`, `κ > 0`, `Nbar > 0`, and `ε > 0`, for all sufficiently small `δ > 0`, the deep escape
time `(1 / δ^(L - 2)) / (L * (L - 2) * Nbar)` strictly exceeds the Grönwall validity horizon
`log(1 / (δ * ε)) / κ`. -/
theorem remark_diff_escape_time_gt_two {L κ Nbar ε : ℝ}
    (hL : 2 < L) (hκ : 0 < κ) (hN : 0 < Nbar) (hε : 0 < ε) :
    ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) δ₀,
      Real.log (1 / (δ * ε)) / κ < (1 / δ ^ (L - 2)) / (L * (L - 2) * Nbar) := by
  have hLm2 : 0 < L - 2 := sub_pos.mpr hL
  let r : ℝ := (L - 2) / 2
  have hr : 0 < r := by positivity
  let C : ℝ := 1 / (L * (L - 2) * Nbar)
  have hC : 0 < C := by positivity
  let A : ℝ := 1 / (r * κ * ε ^ r)
  have hA : 0 < A := by positivity
  let δ₀ : ℝ := min (1 / ε) ((C / (2 * A)) ^ r⁻¹)
  have hδ₀ : 0 < δ₀ := lt_min (one_div_pos.mpr hε) (Real.rpow_pos_of_pos (by positivity) _)
  refine ⟨δ₀, hδ₀, fun δ hδ ↦ ?_⟩
  have hδε_lt : δ * ε < 1 := by
    have h1 : δ < 1 / ε := hδ.2.trans_le (min_le_left _ _)
    exact (lt_div_iff₀ hε).mp h1
  have hlog_le : Real.log (1 / (δ * ε)) ≤ (1 / r) * (δ * ε) ^ (-r) := by
    have hu_pos : 0 < (1 / (δ * ε)) ^ r :=
      Real.rpow_pos_of_pos (one_div_pos.mpr (mul_pos hδ.1 hε)) r
    have hlog := Real.log_le_sub_one_of_pos hu_pos
    have h1 : r * Real.log (1 / (δ * ε)) = Real.log ((1 / (δ * ε)) ^ r) := by
      rw [Real.log_rpow (one_div_pos.mpr (mul_pos hδ.1 hε))]
    have h2 : (1 / (δ * ε)) ^ r = (δ * ε) ^ (-r) := by
      rw [one_div, Real.inv_rpow (mul_pos hδ.1 hε).le, Real.rpow_neg (mul_pos hδ.1 hε).le]
    have h3 : r * Real.log (1 / (δ * ε)) ≤ (δ * ε) ^ (-r) := by linarith
    calc Real.log (1 / (δ * ε)) = (1 / r) * (r * Real.log (1 / (δ * ε))) := by
          field_simp [hr.ne']
      _ ≤ (1 / r) * (δ * ε) ^ (-r) := mul_le_mul_of_nonneg_left h3 (by positivity)
  have hlhs : Real.log (1 / (δ * ε)) / κ ≤ A * δ ^ (-r) := by
    have hpow : (δ * ε) ^ (-r) = δ ^ (-r) * ε ^ (-r) := Real.mul_rpow hδ.1.le hε.le
    calc Real.log (1 / (δ * ε)) / κ ≤ ((1 / r) * (δ * ε) ^ (-r)) / κ := by gcongr
      _ = ((1 / r) * (δ ^ (-r) * ε ^ (-r))) / κ := by rw [hpow]
      _ = (1 / (r * κ * ε ^ r)) * δ ^ (-r) := by
          rw [Real.rpow_neg hε.le]; field_simp [hr.ne', hκ.ne', (Real.rpow_pos_of_pos hε r).ne']
  have hr_lt : A * δ ^ r < C / 2 := by
    have hlt : δ < (C / (2 * A)) ^ r⁻¹ := hδ.2.trans_le (min_le_right _ _)
    have hpow := Real.rpow_lt_rpow hδ.1.le hlt hr
    rw [← Real.rpow_mul (by positivity : 0 ≤ C / (2 * A)), inv_mul_cancel₀ hr.ne',
      Real.rpow_one] at hpow
    calc A * δ ^ r < A * (C / (2 * A)) := mul_lt_mul_of_pos_left hpow hA
      _ = C / 2 := by field_simp [hA.ne']
  have hmul : A * δ ^ (-r) < (C / 2) * δ ^ (-(L - 2)) := by
    have hpow_neg : δ ^ (-(L - 2)) = δ ^ (-r) * δ ^ (-r) := by
      rw [← Real.rpow_add hδ.1]; congr 1; dsimp [r]; ring
    have h1 : A < (C / 2) * δ ^ (-r) := by
      rw [Real.rpow_neg hδ.1.le]
      exact (lt_div_iff₀ (Real.rpow_pos_of_pos hδ.1 r)).mpr hr_lt
    rw [hpow_neg]
    calc A * δ ^ (-r) < ((C / 2) * δ ^ (-r)) * δ ^ (-r) :=
          mul_lt_mul_of_pos_right h1 (Real.rpow_pos_of_pos hδ.1 (-r))
      _ = (C / 2) * (δ ^ (-r) * δ ^ (-r)) := by ring
  have hrhs : (C / 2) * δ ^ (-(L - 2)) < (1 / δ ^ (L - 2)) / (L * (L - 2) * Nbar) := by
    have heq : (1 / δ ^ (L - 2)) / (L * (L - 2) * Nbar) = C * δ ^ (-(L - 2)) := by
      rw [Real.rpow_neg hδ.1.le]; dsimp [C]; ring
    rw [heq]
    exact mul_lt_mul_of_pos_right (half_lt_self hC) (Real.rpow_pos_of_pos hδ.1 _)
  exact hlhs.trans_lt (hmul.trans hrhs)

end RemarkDiff

/-! ### 2. Deep Homogeneous Non-Vacuity Example (`L = 3`, `main_thm_deepHomog`) -/

section DeepExample

private lemma tendsto_eucl2_deep {α : Type*} {F : Filter α}
    {f : α → EuclideanSpace ℝ (Fin 2)} {v : EuclideanSpace ℝ (Fin 2)}
    (h0 : Tendsto (fun s ↦ f s 0) F (𝓝 (v 0)))
    (h1 : Tendsto (fun s ↦ f s 1) F (𝓝 (v 1))) : Tendsto f F (𝓝 v) := by
  let e0 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![1, 0]
  let e1 : EuclideanSpace ℝ (Fin 2) := WithLp.toLp 2 ![0, 1]
  have heq : ∀ u : EuclideanSpace ℝ (Fin 2), u = (u 0) • e0 + (u 1) • e1 := fun u ↦ by
    ext i; fin_cases i <;> simp [e0, e1]
  rw [show f = fun s ↦ (f s 0) • e0 + (f s 1) • e1 from funext fun s ↦ heq (f s), heq v]
  exact (h0.smul_const e0).add (h1.smul_const e1)

/-- Three-homogeneous network $\mathcal{H}(z; w) = w_0^3 z_0 + w_1^3 z_1$ (`L = 3`). -/
def ex3H (z w : EuclideanSpace ℝ (Fin 2)) : ℝ :=
  (w 0) ^ 3 * z 0 + (w 1) ^ 3 * z 1

theorem ex3H_def (z w : EuclideanSpace ℝ (Fin 2)) :
    ex3H z w = (w 0) ^ 3 * z 0 + (w 1) ^ 3 * z 1 := rfl

@[simp, grind =]
theorem ex3H_apply (z w : EuclideanSpace ℝ (Fin 2)) :
    ex3H z w = (w 0) ^ 3 * z 0 + (w 1) ^ 3 * z 1 := rfl

private lemma hasGradientAt_ex3H (z w : EuclideanSpace ℝ (Fin 2)) :
    HasGradientAt (ex3H z) (WithLp.toLp 2 ![3 * (w 0) ^ 2 * z 0, 3 * (w 1) ^ 2 * z 1]) w := by
  rw [hasGradientAt_iff_hasFDerivAt]
  have hp0 := (EuclideanSpace.proj (0 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := w)
  have hp1 := (EuclideanSpace.proj (1 : Fin 2) :
    EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := w)
  have hsum := ((hp0.pow 3).mul_const (z 0)).add ((hp1.pow 3).mul_const (z 1))
  refine hsum.congr_fderiv ?_
  ext v
  rw [InnerProductSpace.toDual_apply_apply, PiLp.inner_apply, Fin.sum_univ_two]
  simp only [add_apply, smul_apply, PiLp.proj_apply, RCLike.inner_apply, conj_trivial,
    Matrix.cons_val_zero, Matrix.cons_val_one, smul_eq_mul, nsmul_eq_mul, Nat.cast_ofNat,
    Nat.reduceSub]
  ring

theorem ex3H_gradient_eq (z w : EuclideanSpace ℝ (Fin 2)) :
    ∇ (ex3H z) w = WithLp.toLp 2 ![3 * (w 0) ^ 2 * z 0, 3 * (w 1) ^ 2 * z 1] :=
  (hasGradientAt_ex3H z w).gradient

theorem ex3H_isPosHomogNetwork : IsPosHomogNetwork ex3H 3 where
  deg_ge_two := by norm_num
  posHomog z c _ w := by
    simp only [ex3H_apply, PiLp.smul_apply, smul_eq_mul, show (3 : ℝ) = ((3 : ℕ) : ℝ) by norm_num,
      Real.rpow_natCast]
    ring
  differentiable z w := (hasGradientAt_ex3H z w).differentiableAt
  locallyLipschitz_grad z := by
    have heq : (fun w ↦ ∇ (ex3H z) w) =
        fun w ↦ WithLp.toLp 2 ![3 * (w 0) ^ 2 * z 0, 3 * (w 1) ^ 2 * z 1] :=
      funext (ex3H_gradient_eq z)
    rw [heq]
    have hcd : ContDiff ℝ 1
        (fun w : EuclideanSpace ℝ (Fin 2) ↦
          WithLp.toLp 2 ![3 * (w 0) ^ 2 * z 0, 3 * (w 1) ^ 2 * z 1]) := by
      have hp0 : ContDiff ℝ 1 (fun w : EuclideanSpace ℝ (Fin 2) ↦ 3 * (w 0) ^ 2 * z 0) :=
        (contDiff_const.mul ((EuclideanSpace.proj (0 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.pow 2)).mul contDiff_const
      have hp1 : ContDiff ℝ 1 (fun w : EuclideanSpace ℝ (Fin 2) ↦ 3 * (w 1) ^ 2 * z 1) :=
        (contDiff_const.mul ((EuclideanSpace.proj (1 : Fin 2) :
          EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff.pow 2)).mul contDiff_const
      have hvec : (fun w : EuclideanSpace ℝ (Fin 2) ↦
          WithLp.toLp 2 ![3 * (w 0) ^ 2 * z 0, 3 * (w 1) ^ 2 * z 1]) =
          fun w ↦ (3 * (w 0) ^ 2 * z 0) • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) +
            (3 * (w 1) ^ 2 * z 1) • (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) := by
        funext w; ext i; fin_cases i <;> simp
      rw [hvec]
      exact (hp0.smul contDiff_const).add (hp1.smul contDiff_const)
    exact hcd.locallyLipschitz

/-- Training targets `![2, 1]` for the `L = 3` non-vacuity example (`N(w) = 4 w₀³ + 2 w₁³`). -/
def ex3DataY : Fin 2 → ℝ := ![2, 1]

theorem ex3_ncf (w : EuclideanSpace ℝ (Fin 2)) :
    neuralCorrelation ex3H ex2DataX ex3DataY sqLoss w = 4 * w 0 ^ 3 + 2 * w 1 ^ 3 := by
  rw [neuralCorrelation_apply, Fin.sum_univ_two]
  simp_rw [deriv_sqLoss]
  simp only [ex3H_apply, ex2DataX_apply, ex3DataY, Matrix.cons_val_zero, Matrix.cons_val_one,
    Fin.isValue]
  ring

theorem ex3_ncf_grad (w : EuclideanSpace ℝ (Fin 2)) :
    ∇ (neuralCorrelation ex3H ex2DataX ex3DataY sqLoss) w =
      WithLp.toLp 2 ![12 * w 0 ^ 2, 6 * w 1 ^ 2] := by
  rw [neuralCorrelation_gradient_eq ex3H_isPosHomogNetwork ex2DataX ex3DataY sqLoss w,
    Fin.sum_univ_two]
  ext i
  fin_cases i
  · change ((-deriv (fun p ↦ sqLoss p (ex3DataY 0)) 0) • ∇ (ex3H (ex2DataX 0)) w +
      (-deriv (fun p ↦ sqLoss p (ex3DataY 1)) 0) • ∇ (ex3H (ex2DataX 1)) w) 0 = 12 * w 0 ^ 2
    simp_rw [deriv_sqLoss]
    simp only [ex3H_gradient_eq, ex2DataX_apply, ex3DataY, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    ring
  · change ((-deriv (fun p ↦ sqLoss p (ex3DataY 0)) 0) • ∇ (ex3H (ex2DataX 0)) w +
      (-deriv (fun p ↦ sqLoss p (ex3DataY 1)) 0) • ∇ (ex3H (ex2DataX 1)) w) 1 = 6 * w 1 ^ 2
    simp_rw [deriv_sqLoss]
    simp only [ex3H_gradient_eq, ex2DataX_apply, ex3DataY, PiLp.add_apply, PiLp.smul_apply,
      smul_eq_mul, Matrix.cons_val_zero, Matrix.cons_val_one, Fin.isValue]
    ring

theorem ex3_ncf_wstar :
    neuralCorrelation ex3H ex2DataX ex3DataY sqLoss ex2WStar = 4 := by
  rw [ex3_ncf]; simp [ex2WStar_apply]

theorem ex3_kkt :
    IsSecondOrderKKT (neuralCorrelation ex3H ex2DataX ex3DataY sqLoss) 12 ex2WStar := by
  let N := neuralCorrelation ex3H ex2DataX ex3DataY sqLoss
  have hNfun : N = fun w : EuclideanSpace ℝ (Fin 2) ↦ 4 * (w 0) ^ 3 + 2 * (w 1) ^ 3 :=
    funext ex3_ncf
  have hcd : ContDiff ℝ 2 N := by
    rw [hNfun]
    have hp0 : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 0) :=
      (EuclideanSpace.proj (0 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    have hp1 : ContDiff ℝ 2 (fun w : EuclideanSpace ℝ (Fin 2) ↦ w 1) :=
      (EuclideanSpace.proj (1 : Fin 2) : EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).contDiff
    exact (contDiff_const.mul (hp0.pow 3)).add (contDiff_const.mul (hp1.pow 3))
  have hwstar : ‖ex2WStar‖ = 1 := by
    rw [EuclideanSpace.norm_eq]; simp [ex2WStar_apply]
  have hgrad : ∇ N ex2WStar = (2 * (6 : ℝ)) • ex2WStar := by
    ext i; fin_cases i <;> simp [N, ex3_ncf_grad, ex2WStar_apply]; norm_num
  let dN0 : EuclideanSpace ℝ (Fin 2) →L[ℝ] EuclideanSpace ℝ (Fin 2) :=
    LinearMap.toContinuousLinearMap
      { toFun := fun v ↦ WithLp.toLp 2 ![24 * ex2WStar 0 * v 0, 12 * ex2WStar 1 * v 1]
        map_add' := fun u v ↦ by
          ext i; fin_cases i
          · simp; ring
          · simp
        map_smul' := fun c u ↦ by
          ext i; fin_cases i
          · simp; ring
          · simp }
  have hd_grad : HasFDerivAt (∇ N) dN0 ex2WStar := by
    have hfun : (∇ N) = fun w ↦
        (12 * w 0 ^ 2) • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) +
        (6 * w 1 ^ 2) • (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) := by
      funext w; ext i; fin_cases i <;> simp [N, ex3_ncf_grad]
    rw [hfun]
    have hp0 := (EuclideanSpace.proj (0 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := ex2WStar)
    have hp1 := (EuclideanSpace.proj (1 : Fin 2) :
      EuclideanSpace ℝ (Fin 2) →L[ℝ] ℝ).hasFDerivAt (x := ex2WStar)
    have hd0 := ((hp0.pow 2).const_mul (12 : ℝ)).smul_const
      (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))
    have hd1 := ((hp1.pow 2).const_mul (6 : ℝ)).smul_const
      (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2))
    refine (hd0.add hd1).congr_fderiv ?_
    ext v i
    fin_cases i <;> simp [dN0, pow_one]; ring
  refine ⟨hcd.contDiffAt, by norm_num, 6, hwstar, hgrad, fun b hb hbo ↦ ?_⟩
  have hb0 : b 0 = 0 := by simpa [ex2WStar_apply, PiLp.inner_apply, Fin.sum_univ_two] using hbo
  rw [fderiv_two_eq_inner_fderiv_gradient hd_grad.differentiableAt, hd_grad.fderiv]
  simp [dN0, ex2WStar_apply, PiLp.inner_apply, Fin.sum_univ_two, hb0]
  norm_num

theorem ex3_ncfSol_and_stableSet :
    ncfMaxTime ex3H ex2DataX ex3DataY sqLoss ex2W0 = ((Real.sqrt 2 / 12 : ℝ) : WithTop ℝ) ∧
      ex2W0 ∈ stableSet ex3H ex2DataX ex3DataY sqLoss ex2WStar := by
  have hv := neuralCorrelation_locallyLipschitz_grad ex3H_isPosHomogNetwork ex2DataX ex3DataY sqLoss
  let Tb : ℝ := Real.sqrt 2 / 12
  have hTb : 0 < Tb := by positivity
  let y : ℝ → EuclideanSpace ℝ (Fin 2) :=
    fun s ↦ WithLp.toLp 2 ![1 / (Real.sqrt 2 - 12 * s), 1 / (Real.sqrt 2 - 6 * s)]
  have hy0 : y 0 = ex2W0 := by
    ext i; fin_cases i <;> simp [y, ex2W0_apply]
  have hy_d : ∀ s ∈ Ico 0 Tb, HasDerivAt y
      (∇ (neuralCorrelation ex3H ex2DataX ex3DataY sqLoss) (y s)) s := fun s hs ↦ by
    have h1ne : Real.sqrt 2 - 12 * s ≠ 0 := by dsimp [Tb] at hs; linarith [hs.2]
    have h2ne : Real.sqrt 2 - 6 * s ≠ 0 := by
      dsimp [Tb] at hs; have := Real.sqrt_pos.mpr zero_lt_two; linarith [hs.2]
    have hd0 : HasDerivAt (fun τ : ℝ ↦ 1 / (Real.sqrt 2 - 12 * τ))
        (12 * (1 / (Real.sqrt 2 - 12 * s)) ^ 2) s := by
      have hden : HasDerivAt (fun τ : ℝ ↦ Real.sqrt 2 - 12 * τ) (-12) s := by
        simpa using ((hasDerivAt_id' s).const_mul 12).const_sub (Real.sqrt 2)
      refine ((hasDerivAt_const s (1 : ℝ)).div hden h1ne).congr_deriv ?_
      field_simp [h1ne]; ring
    have hd1 : HasDerivAt (fun τ : ℝ ↦ 1 / (Real.sqrt 2 - 6 * τ))
        (6 * (1 / (Real.sqrt 2 - 6 * s)) ^ 2) s := by
      have hden : HasDerivAt (fun τ : ℝ ↦ Real.sqrt 2 - 6 * τ) (-6) s := by
        simpa using ((hasDerivAt_id' s).const_mul 6).const_sub (Real.sqrt 2)
      refine ((hasDerivAt_const s (1 : ℝ)).div hden h2ne).congr_deriv ?_
      field_simp [h2ne]; ring
    have hy_split : y = fun τ ↦
        (1 / (Real.sqrt 2 - 12 * τ)) • (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2)) +
        (1 / (Real.sqrt 2 - 6 * τ)) • (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)) := by
      funext τ; ext i; fin_cases i <;> simp [y]
    have hsum := (hd0.smul_const (WithLp.toLp 2 ![1, 0] : EuclideanSpace ℝ (Fin 2))).add
      (hd1.smul_const (WithLp.toLp 2 ![0, 1] : EuclideanSpace ℝ (Fin 2)))
    refine (hsum.congr_of_eventuallyEq (Eventually.of_forall fun τ ↦ ?_)).congr_deriv ?_
    · rw [hy_split, Pi.add_apply]
    · rw [ex3_ncf_grad]
      ext i; fin_cases i <;> simp [y]
  have hy_eq : ∀ s ∈ Ico 0 Tb, ncfSol ex3H ex2DataX ex3DataY sqLoss ex2W0 s = y s := fun s hs ↦ by
    have hloc : ODE.IsLocalForwardODESol
        (fun u ↦ ∇ (neuralCorrelation ex3H ex2DataX ex3DataY sqLoss) u) univ ex2W0 s y :=
      ⟨hs.1, hy0, fun _ _ ↦ mem_univ _, fun τ hτ ↦
        (hy_d τ ⟨hτ.1, hτ.2.trans_lt hs.2⟩).hasDerivWithinAt⟩
    exact (maximalForwardSol_eqOn_of_isLocalForwardODESol hv hloc).2 ⟨hs.1, le_rfl⟩ |>.symm
  have hge : (Tb : WithTop ℝ) ≤ ncfMaxTime ex3H ex2DataX ex3DataY sqLoss ex2W0 := by
    by_contra hlt
    rw [not_le] at hlt
    cases hmax : ncfMaxTime ex3H ex2DataX ex3DataY sqLoss ex2W0 with
    | top => rw [hmax] at hlt; exact not_top_lt hlt
    | coe Tm =>
      rw [hmax, WithTop.coe_lt_coe] at hlt
      have hTm_pos := (maximalForwardSol_isIco hv ex2W0 hmax).1
      have hblow := (maximalForwardSol_isIco hv ex2W0 hmax).2.2.2
      have hnot : ∀ s ∈ Ioo 0 Tm, ‖ncfSol ex3H ex2DataX ex3DataY sqLoss ex2W0 s‖ ≤ ‖y Tm‖ :=
        fun s hs ↦ by
        rw [hy_eq s ⟨hs.1.le, hs.2.trans hlt⟩]
        have h1pos : 0 < Real.sqrt 2 - 12 * s := by dsimp [Tb] at hlt; linarith [hs.2]
        have h2pos : 0 < Real.sqrt 2 - 6 * s := by
          have := Real.sqrt_pos.mpr zero_lt_two; dsimp [Tb] at hlt; linarith [hs.2]
        have h1T : 0 < Real.sqrt 2 - 12 * Tm := by dsimp [Tb] at hlt; linarith
        have h2T : 0 < Real.sqrt 2 - 6 * Tm := by
          have := Real.sqrt_pos.mpr zero_lt_two; dsimp [Tb] at hlt; linarith
        have ha : y s 0 ≤ y Tm 0 :=
          one_div_le_one_div_of_le h1T (by linarith [hs.2])
        have hb : y s 1 ≤ y Tm 1 :=
          one_div_le_one_div_of_le h2T (by linarith [hs.2])
        have ha_nn : 0 ≤ y s 0 := (one_div_pos.mpr h1pos).le
        have hb_nn : 0 ≤ y s 1 := (one_div_pos.mpr h2pos).le
        rw [EuclideanSpace.norm_eq, EuclideanSpace.norm_eq]
        refine Real.sqrt_le_sqrt ?_
        simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
        gcongr
      have hmem : ∀ᶠ s in 𝓝[<] Tm, ‖ncfSol ex3H ex2DataX ex3DataY sqLoss ex2W0 s‖ ≤ ‖y Tm‖ :=
        mem_of_superset (Ioo_mem_nhdsLT hTm_pos) hnot
      obtain ⟨s, hs1, hs2⟩ := (hmem.and (hblow.eventually (eventually_gt_atTop ‖y Tm‖))).exists
      change ‖y Tm‖ < ‖ncfSol ex3H ex2DataX ex3DataY sqLoss ex2W0 s‖ at hs2
      linarith
  have hle : ncfMaxTime ex3H ex2DataX ex3DataY sqLoss ex2W0 ≤ (Tb : WithTop ℝ) := by
    by_contra hgt
    rw [not_le] at hgt
    have hcont := (maximalForwardSol_continuousOn hv ex2W0 hTb.le hgt).continuousWithinAt
      (⟨hTb.le, le_rfl⟩ : Tb ∈ Icc 0 Tb)
    obtain ⟨B, hB⟩ := (isCompact_Icc.image_of_continuousOn
      (maximalForwardSol_continuousOn hv ex2W0 hTb.le hgt).norm).bddAbove
    have hlt_b : (1 / (max B 0 + 1) : ℝ) > 0 := by positivity
    let s : ℝ := max 0 (Tb - (1 / (max B 0 + 1)) / 12)
    have hs_lt : s < Tb := by
      have hsub : Tb - (1 / (max B 0 + 1)) / 12 < Tb := by linarith
      exact max_lt hTb hsub
    have hs_mem : s ∈ Icc 0 Tb := ⟨le_max_left _ _, hs_lt.le⟩
    have hns := hB ⟨s, hs_mem, rfl⟩
    change ‖ncfSol ex3H ex2DataX ex3DataY sqLoss ex2W0 s‖ ≤ B at hns
    have hcomp := (PiLp.norm_apply_le (ncfSol ex3H ex2DataX ex3DataY sqLoss ex2W0 s) 0).trans hns
    rw [hy_eq s ⟨le_max_left _ _, hs_lt⟩] at hcomp
    have h1pos : 0 < Real.sqrt 2 - 12 * s := by dsimp [Tb] at hs_lt; linarith
    have hdiff_le : Real.sqrt 2 - 12 * s ≤ 1 / (max B 0 + 1) := by
      have h1 : Tb - (1 / (max B 0 + 1)) / 12 ≤ s := le_max_right _ _
      dsimp [Tb] at h1; linarith
    have hnorm0 : max B 0 + 1 ≤ ‖y s 0‖ := by
      simp only [y, Matrix.cons_val_zero, Real.norm_of_nonneg (one_div_pos.mpr h1pos).le]
      rw [le_one_div (by positivity) h1pos]
      exact hdiff_le
    linarith [hcomp, le_max_left B 0]
  have hmax_eq : ncfMaxTime ex3H ex2DataX ex3DataY sqLoss ex2W0 = (Tb : WithTop ℝ) :=
    le_antisymm hle hge
  refine ⟨hmax_eq, ?_⟩
  rw [mem_stableSet_iff, hmax_eq, ncfApproachFilter_coe]
  refine ⟨?_, ?_⟩
  · rw [EuclideanSpace.norm_eq]
    simp only [ex2W0_apply, Fin.sum_univ_two, Matrix.cons_val_zero, Matrix.cons_val_one,
      Real.norm_eq_abs, sq_abs, div_pow, one_pow, Real.sq_sqrt zero_le_two]
    norm_num
  · have hy2_lim : Tendsto (fun s : ℝ ↦ y s 1) (𝓝[<] Tb) (𝓝 (Real.sqrt 2)) := by
      have hc : ContinuousAt (fun s : ℝ ↦ 1 / (Real.sqrt 2 - 6 * s)) Tb :=
        continuousAt_const.div (continuousAt_const.sub (continuousAt_const.mul continuousAt_id))
          (by dsimp [Tb]; have := Real.sqrt_pos.mpr zero_lt_two; linarith)
      have hval : 1 / (Real.sqrt 2 - 6 * Tb) = Real.sqrt 2 := by
        dsimp [Tb]
        rw [show Real.sqrt 2 - 6 * (Real.sqrt 2 / 12) = Real.sqrt 2 / 2 by ring, one_div_div]
        field_simp [(Real.sqrt_pos.mpr zero_lt_two).ne']
        exact (Real.sq_sqrt zero_le_two).symm
      have hlim := hc.tendsto.mono_left (nhdsWithin_le_nhds (a := Tb) (s := Iio Tb))
      rw [hval] at hlim
      exact hlim
    have h0_inv : Tendsto (fun s : ℝ ↦ (y s 0)⁻¹) (𝓝[<] Tb) (𝓝 0) := by
      have hc : ContinuousAt (fun s : ℝ ↦ Real.sqrt 2 - 12 * s) Tb :=
        continuousAt_const.sub (continuousAt_const.mul continuousAt_id)
      have hval : Real.sqrt 2 - 12 * Tb = 0 := by dsimp [Tb]; ring
      have hlim : Tendsto (fun s : ℝ ↦ Real.sqrt 2 - 12 * s) (𝓝[<] Tb) (𝓝 0) := by
        simpa only [hval] using hc.tendsto.mono_left nhdsWithin_le_nhds
      refine hlim.congr fun s ↦ ?_
      simp [y]
    have hratio_zero : Tendsto (fun s : ℝ ↦ (y s 1) / (y s 0)) (𝓝[<] Tb) (𝓝 0) := by
      have hdiv : Tendsto (fun s : ℝ ↦ y s 1 * (y s 0)⁻¹) (𝓝[<] Tb) (𝓝 (Real.sqrt 2 * 0)) :=
        hy2_lim.mul h0_inv
      rw [mul_zero] at hdiv
      simpa only [div_eq_mul_inv] using hdiv
    have hnorm_y : ∀ s ∈ Ioo (0 : ℝ) Tb,
        ‖y s‖ = y s 0 * Real.sqrt (1 + ((y s 1) / (y s 0)) ^ 2) := fun s hs ↦ by
      have h1pos : 0 < Real.sqrt 2 - 12 * s := by dsimp [Tb] at hs; linarith [hs.2]
      have hy0_pos : 0 < y s 0 := one_div_pos.mpr h1pos
      rw [EuclideanSpace.norm_eq]
      simp only [Fin.sum_univ_two, Real.norm_eq_abs, sq_abs]
      have hsq : (y s 0) ^ 2 + (y s 1) ^ 2 = (y s 0) ^ 2 * (1 + ((y s 1) / (y s 0)) ^ 2) := by
        field_simp [hy0_pos.ne']
      rw [hsq, Real.sqrt_mul (sq_nonneg _), Real.sqrt_sq hy0_pos.le]
    have hcoord0 : Tendsto (fun s : ℝ ↦
        (‖ncfSol ex3H ex2DataX ex3DataY sqLoss ex2W0 s‖⁻¹ •
          ncfSol ex3H ex2DataX ex3DataY sqLoss ex2W0 s) 0) (𝓝[<] Tb) (𝓝 1) := by
      have hcont : ContinuousAt (fun r : ℝ ↦ 1 / Real.sqrt (1 + r ^ 2)) 0 :=
        continuousAt_const.div (ContinuousAt.sqrt
          (continuousAt_const.add (continuousAt_id.pow 2))) (by positivity)
      have hlim : Tendsto (fun s : ℝ ↦ 1 / Real.sqrt (1 + ((y s 1) / (y s 0)) ^ 2))
          (𝓝[<] Tb) (𝓝 1) := by
        have hval : 1 / Real.sqrt (1 + (0 : ℝ) ^ 2) = 1 := by simp
        simpa only [Function.comp_def, hval] using (hcont.tendsto.comp hratio_zero)
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hTb] with s hs
      have h1pos : 0 < Real.sqrt 2 - 12 * s := by dsimp [Tb] at hs; linarith [hs.2]
      have hy0_pos : 0 < y s 0 := one_div_pos.mpr h1pos
      have hy0_ne : y s 0 ≠ 0 := hy0_pos.ne'
      have hsq_ne : Real.sqrt (1 + ((y s 1) / (y s 0)) ^ 2) ≠ 0 := by positivity
      rw [hy_eq s ⟨hs.1.le, hs.2⟩]
      simp only [PiLp.smul_apply, smul_eq_mul, hnorm_y s hs]
      field_simp [hy0_ne, hsq_ne]
    have hcoord1 : Tendsto (fun s : ℝ ↦
        (‖ncfSol ex3H ex2DataX ex3DataY sqLoss ex2W0 s‖⁻¹ •
          ncfSol ex3H ex2DataX ex3DataY sqLoss ex2W0 s) 1) (𝓝[<] Tb) (𝓝 0) := by
      have hcont : ContinuousAt (fun r : ℝ ↦ r / Real.sqrt (1 + r ^ 2)) 0 :=
        continuousAt_id.div (ContinuousAt.sqrt
          (continuousAt_const.add (continuousAt_id.pow 2))) (by positivity)
      have hlim : Tendsto (fun s : ℝ ↦ ((y s 1) / (y s 0)) /
          Real.sqrt (1 + ((y s 1) / (y s 0)) ^ 2)) (𝓝[<] Tb) (𝓝 0) := by
        have hval : (0 : ℝ) / Real.sqrt (1 + (0 : ℝ) ^ 2) = 0 := by simp
        simpa only [Function.comp_def, hval] using (hcont.tendsto.comp hratio_zero)
      refine hlim.congr' ?_
      filter_upwards [Ioo_mem_nhdsLT hTb] with s hs
      have h1pos : 0 < Real.sqrt 2 - 12 * s := by dsimp [Tb] at hs; linarith [hs.2]
      have hy0_pos : 0 < y s 0 := one_div_pos.mpr h1pos
      have hy0_ne : y s 0 ≠ 0 := hy0_pos.ne'
      have hsq_ne : Real.sqrt (1 + ((y s 1) / (y s 0)) ^ 2) ≠ 0 := by positivity
      rw [hy_eq s ⟨hs.1.le, hs.2⟩]
      simp only [PiLp.smul_apply, smul_eq_mul, hnorm_y s hs]
      field_simp [hy0_ne, hsq_ne]
    refine tendsto_eucl2_deep ?_ ?_
    · simpa [ex2WStar_apply] using hcoord0
    · simpa [ex2WStar_apply] using hcoord1

/-- Joint intended-domain non-vacuity example for **Theorem `main_thm_Lhm`** (`main_thm_deepHomog`)
using `ex3H`, `(ex2DataX, ex3DataY)`, `sqLoss`, `ex2WStar`, and `ex2W0 ∈ stableSet`. -/
theorem main_thm_deepHomog_nonvacuous :
    ∃ T₁ > (0 : ℝ), ∃ A₁ > (0 : ℝ), ∃ A₂ > (0 : ℝ), ∃ T : ℝ,
      ∃ η > (0 : ℝ), ∃ δtilde b : ℝ → ℝ,
        1 / ((3 : ℝ) * (3 - 2) * 4) ≤ T ∧
        (∀ t : ℝ, Tendsto (fun δ : ℝ ↦
          gfSol ex3H ex2DataX ex3DataY sqLoss (δ • ex2WStar)
            (t + (1 / δ ^ ((3 : ℝ) - 2)) / ((3 : ℝ) * (3 - 2) * 4)))
          (𝓝[>] (0 : ℝ)) (𝓝 (escapeLimitDeepHomog ex3H 3 ex2DataX ex3DataY sqLoss ex2WStar t))) ∧
        trainingLoss ex3H ex2DataX ex3DataY sqLoss
            (escapeLimitDeepHomog ex3H 3 ex2DataX ex3DataY sqLoss ex2WStar 0) ≤
          trainingLoss ex3H ex2DataX ex3DataY sqLoss 0 - η ∧
        (∀ Ttilde : ℝ, ∃ Ctilde > (0 : ℝ), ∃ δ₀ > (0 : ℝ), ∀ δ ∈ Ioo (0 : ℝ) δ₀,
          0 < b δ ∧
          b δ ^ ((3 : ℝ) - 2) ∈ Icc (1 / (T * (3 : ℝ) * (3 - 2) * 4)) 1 ∧
          ∀ t ∈ Icc (-Ttilde) Ttilde,
            ‖gfSol ex3H ex2DataX ex3DataY sqLoss (δ • ex2W0)
                (t + T₁ / δ ^ ((3 : ℝ) - 2) +
                  ((1 / b δ ^ ((3 : ℝ) - 2)) / ((3 : ℝ) * (3 - 2) * 4) - T) *
                    δtilde δ ^ (-(((3 : ℝ) - 2) * 12) / (2 * (3 : ℝ) ^ 2 * 4 + 12)) +
                  T / δtilde δ ^ ((3 : ℝ) - 2)) -
              escapeLimitDeepHomog ex3H 3 ex2DataX ex3DataY sqLoss ex2WStar t‖ ≤
              Ctilde * δ ^ (12 / (2 * (3 : ℝ) ^ 2 * 4 + 12) : ℝ)) := by
  have hNpos : 0 < neuralCorrelation ex3H ex2DataX ex3DataY sqLoss ex2WStar := by
    rw [ex3_ncf_wstar]; norm_num
  obtain ⟨T₁, hT₁, A₁, hA₁, A₂, hA₂, T, η, hη, δtilde, b,
    hT_ge, htend, _, _, _, hloss, hmain⟩ :=
    main_thm_deepHomog ex3H_isPosHomogNetwork (by norm_num : (2 : ℝ) < 3)
      (isSmoothConvexLoss_sqLoss ex3DataY) (fun _ ↦ sqLoss_bddBelow _) ex2DataX
      ex3_kkt hNpos ex3_ncfSol_and_stableSet.2
  rw [ex3_ncf_wstar] at hT_ge htend
  refine ⟨T₁, hT₁, A₁, hA₁, A₂, hA₂, T, η, hη, δtilde, b,
    hT_ge, htend, hloss, fun Ttilde ↦ ?_⟩
  obtain ⟨Ctilde, hCtilde, δ₀, hδ₀, hbd⟩ := hmain Ttilde
  refine ⟨Ctilde, hCtilde, δ₀, hδ₀, fun δ hδ ↦ ?_⟩
  obtain ⟨_, _, _, hb_pos, hbp_mem, hbd_t⟩ := hbd δ hδ
  rw [ex3_ncf_wstar] at hbp_mem
  refine ⟨hb_pos, hbp_mem, fun t ht ↦ ?_⟩
  have h1 := hbd_t t ht
  rwa [ex3_ncf_wstar] at h1

end DeepExample

end Papers.arxiv_2502_15952
