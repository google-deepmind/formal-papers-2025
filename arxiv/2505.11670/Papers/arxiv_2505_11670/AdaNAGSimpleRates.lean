module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jaewook J. Suh, Shiqian Ma, "An Adaptive
   and Parameter-Free Nesterov's Accelerated Gradient Method for Convex Optimization",
   arXiv:2505.11670, https://arxiv.org/abs/2505.11670v1. Original paper copyright (c) 2025 the
   author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided
   without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2505_11670.AdaNAGSimple
public import Mathlib.Analysis.Asymptotics.Defs

import Mathlib.Analysis.Asymptotics.Lemmas
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-!
# Simple AdaNAG Convergence Rates and Counterexamples

Formalizes the repaired `thm:main_simple` convergence rates (both `28.5` / `2407` with the
paper's exact `R`, conditional `24` under `s₂ ≥ (5 / 59 / α₂) S₂`, and `O(L / k^2)` /
`O(L^2 / k^3)` asymptotics), the `k = 150` counterexample showing that the unrelaxed `24`
constant does not hold unconditionally, and genuine-carrier disproofs of the literal
`alg:AdaNAG-S` line 41 (`60 / 127`) and line 55 (`k ↦ k - 2` rational step sizes) displays.
All results use standard Lean axioms.
-/

public section

noncomputable section

open Asymptotics Filter Finset Metric Set
open scoped InnerProductSpace RealInnerProductSpace

namespace Papers.arxiv_2505_11670

section EnergyConstants

variable {E : Type*} [NormedAddCommGroup E]

/-- Net initial energy constant incorporating the `k = 0` Lyapunov slack:
`R_net = 2 * (V_{-1} - (s₀ α₀ θ₂ / (2 L)) ‖g x₀‖² - (15 / 1016) s₀² ‖g x₀‖²)`
at `s₀ = (635 / 1888) / L₀`. -/
def adaNAGSimpleRNet (g : E → E) (x₀ : E) (L₀ L : ℝ) (xStar : E) : ℝ :=
  2 * (adaNAGSimpleVM1 g x₀ (adaNAGSimpleR0 / L₀) xStar -
    ((adaNAGSimpleR0 / L₀) * alphaSimple 0 * thetaSimple 2 / (2 * L)) * ‖g x₀‖ ^ 2 -
    (1 / 2) * (15 / 508) * (adaNAGSimpleR0 / L₀) ^ 2 * ‖g x₀‖ ^ 2)

/-- Definitional unfolding of `adaNAGSimpleRNet`. -/
theorem adaNAGSimpleRNet_def (g : E → E) (x₀ : E) (L₀ L : ℝ) (xStar : E) :
    adaNAGSimpleRNet g x₀ L₀ L xStar =
      2 * (adaNAGSimpleVM1 g x₀ (adaNAGSimpleR0 / L₀) xStar -
        ((adaNAGSimpleR0 / L₀) * alphaSimple 0 * thetaSimple 2 / (2 * L)) * ‖g x₀‖ ^ 2 -
        (1 / 2) * (15 / 508) * (adaNAGSimpleR0 / L₀) ^ 2 * ‖g x₀‖ ^ 2) := by rfl

/-- Exact rational expansion of `adaNAGSimpleRNet`. -/
theorem adaNAGSimpleRNet_eq (g : E → E) (x₀ : E) (L₀ L : ℝ) (xStar : E) :
    adaNAGSimpleRNet g x₀ L₀ L xStar =
      ‖x₀ - xStar‖ ^ 2 +
        ((2154375 / 14258176 : ℝ) / L₀ ^ 2 - (75 / 236 : ℝ) / (L₀ * L)) * ‖g x₀‖ ^ 2 := by
  rw [adaNAGSimpleRNet_def, adaNAGSimpleVM1_def, adaNAGSimpleR0_def, alphaSimpleTilde0_def,
    alphaSimple_zero, thetaSimple_eq]; norm_num; ring

/-- Initial energy constant `R = ‖x₀ - x_*‖² + 0.15 (1 / L₀) (1 / L₀ - 2 / L) ‖g x₀‖²`
from Proposition B.1 (`thm:main_simple`). -/
def adaNAGSimpleR (g : E → E) (x₀ : E) (L₀ L : ℝ) (xStar : E) : ℝ :=
  ‖x₀ - xStar‖ ^ 2 + (3 / 20) * (1 / L₀) * (1 / L₀ - 2 / L) * ‖g x₀‖ ^ 2

/-- Definitional unfolding of `adaNAGSimpleR`. -/
theorem adaNAGSimpleR_def (g : E → E) (x₀ : E) (L₀ L : ℝ) (xStar : E) :
    adaNAGSimpleR g x₀ L₀ L xStar =
      ‖x₀ - xStar‖ ^ 2 + (3 / 20) * (1 / L₀) * (1 / L₀ - 2 / L) * ‖g x₀‖ ^ 2 := by rfl

/-- Exact comparison `(118 / 5) * R_net ≤ 24 * R` when `0 < L₀` and `0 < L`. -/
theorem adaNAGSimpleRNet_mul_le_24 (g : E → E) (x₀ : E) {L₀ L : ℝ} (hL₀ : 0 < L₀) (hL : 0 < L)
    (xStar : E) :
    (118 / 5 : ℝ) * adaNAGSimpleRNet g x₀ L₀ L xStar ≤ 24 * adaNAGSimpleR g x₀ L₀ L xStar := by
  rw [adaNAGSimpleRNet_eq, adaNAGSimpleR_def]
  have h1 : (0 : ℝ) ≤ 1 / L₀ ^ 2 := by positivity
  have h2 : (0 : ℝ) ≤ 1 / (L₀ * L) := by positivity
  have hrew : 24 * (‖x₀ - xStar‖ ^ 2 + (3 / 20) * (1 / L₀) * (1 / L₀ - 2 / L) * ‖g x₀‖ ^ 2) -
      (118 / 5) * (‖x₀ - xStar‖ ^ 2 +
        ((2154375 / 14258176) / L₀ ^ 2 - (75 / 236) / (L₀ * L)) * ‖g x₀‖ ^ 2) =
      (2 / 5) * ‖x₀ - xStar‖ ^ 2 +
        ((20601 / 604160) * (1 / L₀ ^ 2) + (3 / 10) * (1 / (L₀ * L))) * ‖g x₀‖ ^ 2 := by ring
  nlinarith [sq_nonneg ‖x₀ - xStar‖, sq_nonneg ‖g x₀‖]

/-- Repaired suboptimality comparison `(254 / 9) * R_net ≤ (57 / 2) * R` (`28.5 * R`). -/
theorem adaNAGSimpleRNet_mul_le_28_5 (g : E → E) (x₀ : E) {L₀ L : ℝ} (hL₀ : 0 < L₀) (hL : 0 < L)
    (xStar : E) :
    (254 / 9 : ℝ) * adaNAGSimpleRNet g x₀ L₀ L xStar ≤
      (57 / 2 : ℝ) * adaNAGSimpleR g x₀ L₀ L xStar := by
  rw [adaNAGSimpleRNet_eq, adaNAGSimpleR_def]
  have h1 : (0 : ℝ) ≤ 1 / L₀ ^ 2 := by positivity
  have h2 : (0 : ℝ) ≤ 1 / (L₀ * L) := by positivity
  have hrew : (57 / 2 : ℝ) *
        (‖x₀ - xStar‖ ^ 2 + (3 / 20) * (1 / L₀) * (1 / L₀ - 2 / L) * ‖g x₀‖ ^ 2) -
      (254 / 9) * (‖x₀ - xStar‖ ^ 2 +
        ((2154375 / 14258176) / L₀ ^ 2 - (75 / 236) / (L₀ * L)) * ‖g x₀‖ ^ 2) =
      (5 / 18) * ‖x₀ - xStar‖ ^ 2 +
        ((381131 / 35645440) * (1 / L₀ ^ 2) + (1483 / 3540) * (1 / (L₀ * L))) * ‖g x₀‖ ^ 2 := by
    ring
  nlinarith [sq_nonneg ‖x₀ - xStar‖, sq_nonneg ‖g x₀‖]

/-- Repaired gradient-norm comparison `(64516 / 27) * R_net ≤ 2407 * R`. -/
theorem adaNAGSimpleRNet_mul_le_2407 (g : E → E) (x₀ : E) {L₀ L : ℝ} (hL₀ : 0 < L₀) (hL : 0 < L)
    (xStar : E) :
    (64516 / 27 : ℝ) * adaNAGSimpleRNet g x₀ L₀ L xStar ≤
      2407 * adaNAGSimpleR g x₀ L₀ L xStar := by
  rw [adaNAGSimpleRNet_eq, adaNAGSimpleR_def]
  have h1 : (0 : ℝ) ≤ 1 / L₀ ^ 2 := by positivity
  have h2 : (0 : ℝ) ≤ 1 / (L₀ * L) := by positivity
  have hrew : 2407 * (‖x₀ - xStar‖ ^ 2 + (3 / 20) * (1 / L₀) * (1 / L₀ - 2 / L) * ‖g x₀‖ ^ 2) -
      (64516 / 27) * (‖x₀ - xStar‖ ^ 2 +
        ((2154375 / 14258176) / L₀ ^ 2 - (75 / 236) / (L₀ * L)) * ‖g x₀‖ ^ 2) =
      (473 / 27) * ‖x₀ - xStar‖ ^ 2 +
        ((282293 / 53468160) * (1 / L₀ ^ 2) + (197899 / 5310) * (1 / (L₀ * L))) * ‖g x₀‖ ^ 2 := by
    ring
  nlinarith [sq_nonneg ‖x₀ - xStar‖, sq_nonneg ‖g x₀‖]

/-- Guarded minimum squared gradient norm `min_{i ∈ {1, ..., k}} ‖g (x i)‖²` (`0` at `k = 0`). -/
def adaNAGSimpleMinGradSq (g : E → E) (x : ℕ → E) (k : ℕ) : ℝ :=
  if hk : 0 < k then (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) (fun i ↦ ‖g (x i)‖ ^ 2)
  else 0

/-- At `0 < k`, `adaNAGSimpleMinGradSq` equals `(Finset.Icc 1 k).inf' ...`. -/
@[simp] theorem adaNAGSimpleMinGradSq_of_pos (g : E → E) (x : ℕ → E) {k : ℕ} (hk : 0 < k) :
    adaNAGSimpleMinGradSq g x k =
      (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk) (fun i ↦ ‖g (x i)‖ ^ 2) := by
  rw [adaNAGSimpleMinGradSq]; split_ifs; rfl

end EnergyConstants

section ConvergenceRates

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Lower bound `0.85 * ‖x₀ - x_*‖² ≤ adaNAGSimpleR` for any `L`-smooth function minimized at
`x_*`. -/
theorem adaNAGSimpleR_ge_of_hasLipschitzGrad {f : E → ℝ} {g : E → E} {L : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L) (x₀ : E) {xStar : E}
    (hmin : IsMinOn f univ xStar) (L₀ : ℝ) :
    (17 / 20 : ℝ) * ‖x₀ - xStar‖ ^ 2 ≤ adaNAGSimpleR g x₀ L₀ L xStar := by
  rw [adaNAGSimpleR_def]
  have hg0 : ‖g x₀‖ ≤ L * ‖x₀ - xStar‖ := by
    simpa [hsmooth.grad_eq_zero_of_isMin hmin] using hsmooth.lipschitz x₀ xStar
  have hgsq : ‖g x₀‖ ^ 2 ≤ L ^ 2 * ‖x₀ - xStar‖ ^ 2 := by nlinarith [norm_nonneg (g x₀)]
  have hquad : -(1 / L ^ 2) ≤ (1 / L₀) * (1 / L₀ - 2 / L) := by
    have : (1 / L₀) * (1 / L₀ - 2 / L) + 1 / L ^ 2 = (1 / L₀ - 1 / L) ^ 2 := by ring
    nlinarith [sq_nonneg (1 / L₀ - 1 / L)]
  have hmul : -(1 / L ^ 2) * ‖g x₀‖ ^ 2 ≤ (1 / L₀) * (1 / L₀ - 2 / L) * ‖g x₀‖ ^ 2 :=
    mul_le_mul_of_nonneg_right hquad (sq_nonneg ‖g x₀‖)
  have hbound : -‖x₀ - xStar‖ ^ 2 ≤ -(1 / L ^ 2) * ‖g x₀‖ ^ 2 := by
    have hid : (1 / L ^ 2) * (L ^ 2 * ‖x₀ - xStar‖ ^ 2) = ‖x₀ - xStar‖ ^ 2 := by
      field_simp [hL.ne']
    nlinarith [mul_le_mul_of_nonneg_left hgsq (by positivity : (0 : ℝ) ≤ 1 / L ^ 2)]
  nlinarith

/-- Nonnegativity `0 ≤ adaNAGSimpleRNet`. -/
theorem adaNAGSimpleRNet_nonneg {f : E → ℝ} {g : E → E} {L : ℝ} (hconv : ConvexOn ℝ univ f)
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L) (x₀ : E) {xStar : E}
    (hmin : IsMinOn f univ xStar) {L₀ : ℝ} (hL₀ : 0 < L₀) :
    0 ≤ adaNAGSimpleRNet g x₀ L₀ L xStar := by
  have hs₀ : 0 < adaNAGSimpleR0 / L₀ := div_pos (by rw [adaNAGSimpleR0_def]; norm_num) hL₀
  have hV1_nn := adaNAGSimpleV_nonneg hconv (IsLocallySmooth.of_hasLipschitzGrad hsmooth)
    x₀ hmin hs₀ 1
  have hV1_le := adaNAGSimple_lyapunov_one_le hconv (IsLocallySmooth.of_hasLipschitzGrad hsmooth)
    hmin hs₀ hL (x₀ := x₀) fun u _ v _ ↦ hsmooth.lipschitz u v
  rw [adaNAGSimpleRNet_def]; linarith

private theorem adaNAGSimple_subopt_from_lyap_step {f : E → ℝ} {g : E → E} {L C : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L)
    (hC : 0 < C) {x₀ xStar : E} (hmin : IsMinOn f univ xStar) {L₀ : ℝ} (hL₀ : 0 < L₀)
    {k : ℕ} (hk : 1 ≤ k)
    (hs_lb : (C / alphaSimple (k + 1)) * (1 / L) ≤
      adaNAGSimpleS f g x₀ (adaNAGSimpleR0 / L₀) (k + 1)) :
    f (adaNAGSimpleX f g x₀ (adaNAGSimpleR0 / L₀) k) - f xStar ≤
      (2 / C) * L / (((k : ℝ) + 3) * ((k : ℝ) + 5)) * adaNAGSimpleRNet g x₀ L₀ L xStar := by
  set s₀ := adaNAGSimpleR0 / L₀
  have hf := IsLocallySmooth.of_hasLipschitzGrad hsmooth
  have hs₀ : 0 < s₀ := div_pos (by rw [adaNAGSimpleR0_def]; norm_num) hL₀
  have hVk_le : adaNAGSimpleV f g x₀ s₀ xStar k ≤ (1 / 2) * adaNAGSimpleRNet g x₀ L₀ L xStar := by
    have h1 := adaNAGSimple_lyapunov_antitone hconv hf x₀ hmin hs₀ hk
    have h2 := adaNAGSimple_lyapunov_one_le hconv hf hmin hs₀ hL (x₀ := x₀)
      fun u _ v _ ↦ hsmooth.lipschitz u v
    rw [adaNAGSimpleRNet_def]; linarith
  have hVk_lb : adaNAGSimpleS f g x₀ s₀ (k + 1) * adaNAGSimpleA k *
      (f (adaNAGSimpleX f g x₀ s₀ k) - f xStar) ≤ adaNAGSimpleV f g x₀ s₀ xStar k := by
    rw [adaNAGSimpleV_def]
    have := adaNAGSimpleS_pos hconv hf x₀ hs₀ k; have := adaNAGSimpleB_pos k
    linarith [show 0 ≤ (1 / 2 : ℝ) * adaNAGSimpleS f g x₀ s₀ k ^ 2 * adaNAGSimpleB k *
        ‖g (adaNAGSimpleX f g x₀ s₀ k)‖ ^ 2 by positivity,
      show 0 ≤ (1 / 2 : ℝ) * ‖adaNAGSimpleZ f g x₀ s₀ (k + 1) - xStar‖ ^ 2 by positivity]
  have hcoeff_lb : C / L * (((k : ℝ) + 3) * ((k : ℝ) + 5) / 4) ≤
      adaNAGSimpleS f g x₀ s₀ (k + 1) * adaNAGSimpleA k := by
    have hmul := mul_le_mul_of_nonneg_right hs_lb (adaNAGSimpleA_pos k).le
    have hid : (C / alphaSimple (k + 1)) * (1 / L) * adaNAGSimpleA k =
        C / L * (((k : ℝ) + 3) * ((k : ℝ) + 5) / 4) := by
      rw [adaNAGSimpleA_def, mul_assoc (alphaSimple (k + 1)), thetaSimple_mul_sub_one_succ]
      have ha : alphaSimple (k + 1) ≠ 0 := (alphaSimple_pos (k + 1)).ne'
      calc
        (C / alphaSimple (k + 1)) * (1 / L) *
            (alphaSimple (k + 1) * (((k : ℝ) + 3) * ((k : ℝ) + 5) / 4))
            = (alphaSimple (k + 1) / alphaSimple (k + 1)) *
                (C / L * (((k : ℝ) + 3) * ((k : ℝ) + 5) / 4)) := by ring
        _ = C / L * (((k : ℝ) + 3) * ((k : ℝ) + 5) / 4) := by rw [div_self ha, one_mul]
    linarith
  have hf_nn : 0 ≤ f (adaNAGSimpleX f g x₀ s₀ k) - f xStar := sub_nonneg.mpr (hmin (mem_univ _))
  have hprod : C / L * (((k : ℝ) + 3) * ((k : ℝ) + 5) / 4) *
      (f (adaNAGSimpleX f g x₀ s₀ k) - f xStar) ≤ (1 / 2) * adaNAGSimpleRNet g x₀ L₀ L xStar :=
    (mul_le_mul_of_nonneg_right hcoeff_lb hf_nn).trans (hVk_lb.trans hVk_le)
  have hpos : (0 : ℝ) < C / L * (((k : ℝ) + 3) * ((k : ℝ) + 5) / 4) := by positivity
  refine ((le_div_iff₀' hpos).mpr hprod).trans_eq ?_
  have h35 : ((k : ℝ) + 3) * ((k : ℝ) + 5) ≠ 0 := by positivity
  field_simp [hC.ne', hL.ne', h35]; ring

/-- Exact `k = 0` suboptimality bound with the paper's constant `24` and `adaNAGSimpleR`. -/
theorem adaNAGSimple_subopt_zero {f : E → ℝ} {g : E → E} {L : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L) (x₀ : E) {xStar : E}
    (hmin : IsMinOn f univ xStar) (L₀ : ℝ) :
    f (adaNAGSimpleX f g x₀ (adaNAGSimpleR0 / L₀) 0) - f xStar ≤
      (24 * L / ((((0 : ℕ) : ℝ) + 3) * (((0 : ℕ) : ℝ) + 5))) *
        adaNAGSimpleR g x₀ L₀ L xStar := by
  rw [adaNAGSimpleX_zero]
  have hf0 := hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hmin x₀
  have hR := adaNAGSimpleR_ge_of_hasLipschitzGrad hsmooth hL x₀ hmin L₀
  have hnn : 0 ≤ ‖x₀ - xStar‖ ^ 2 := sq_nonneg _
  push_cast; nlinarith

/-- Exact `k = 1` suboptimality bound with the paper's constant `24` and `adaNAGSimpleR`. -/
theorem adaNAGSimple_subopt_one {f : E → ℝ} {g : E → E} {L : ℝ}
    (hsmooth : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L) (x₀ : E) {xStar : E}
    (hmin : IsMinOn f univ xStar) {L₀ : ℝ} (hL₀ : 0 < L₀) :
    f (adaNAGSimpleX f g x₀ (adaNAGSimpleR0 / L₀) 1) - f xStar ≤
      (24 * L / ((((1 : ℕ) : ℝ) + 3) * (((1 : ℕ) : ℝ) + 5))) *
        adaNAGSimpleR g x₀ L₀ L xStar := by
  set s₀ := adaNAGSimpleR0 / L₀
  have hx1_sub : adaNAGSimpleX f g x₀ s₀ 1 - x₀ = -((621 / 1888 : ℝ) / L₀) • g x₀ := by
    rw [adaNAGSimpleX_succ, adaNAGSimpleY_def, adaNAGSimpleZ_succ, adaNAGSimpleX_zero,
      adaNAGSimpleZ_zero, adaNAGSimpleS_zero]
    have hcoeff : -((1 - 1 / thetaSimple 3) * s₀ +
        (1 / thetaSimple 3) * (s₀ * alphaSimple 0 * thetaSimple 2)) =
        -((621 / 1888 : ℝ) / L₀) := by
      rw [mul_assoc s₀, alphaSimple_zero_mul_thetaSimple_two]
      dsimp [s₀]; rw [adaNAGSimpleR0_def, thetaSimple_eq]; norm_num; ring
    rw [← hcoeff]; module
  have hsm := hsmooth.apply_le_add_inner_add_div_norm_sq x₀ (adaNAGSimpleX f g x₀ s₀ 1)
  rw [hx1_sub, inner_smul_right, real_inner_self_eq_norm_sq, norm_smul, Real.norm_eq_abs,
    abs_neg, mul_pow, sq_abs] at hsm
  have hf0 := hsmooth.sub_le_half_mul_norm_sub_sq_of_isMin hmin x₀
  rw [adaNAGSimpleR_def]
  have hrew : (24 * L / ((((1 : ℕ) : ℝ) + 3) * (((1 : ℕ) : ℝ) + 5))) *
        (‖x₀ - xStar‖ ^ 2 + (3 / 20) * (1 / L₀) * (1 / L₀ - 2 / L) * ‖g x₀‖ ^ 2) -
      (L / 2 * ‖x₀ - xStar‖ ^ 2 + (-((621 / 1888 : ℝ) / L₀) * ‖g x₀‖ ^ 2 +
        L / 2 * (((621 / 1888 : ℝ) / L₀) ^ 2 * ‖g x₀‖ ^ 2))) =
      L / 2 * ‖x₀ - xStar‖ ^ 2 +
        ((3418611 / 35645440 : ℝ) * (L / L₀ ^ 2) + (273 / 9440 : ℝ) * (1 / L₀)) * ‖g x₀‖ ^ 2 := by
    push_cast; field_simp [hL₀.ne', hL.ne']; ring
  have hnn : 0 ≤ L / 2 * ‖x₀ - xStar‖ ^ 2 +
      ((3418611 / 35645440 : ℝ) * (L / L₀ ^ 2) + (273 / 9440 : ℝ) * (1 / L₀)) * ‖g x₀‖ ^ 2 := by
    positivity
  linarith

/-- Exact suboptimality bound on `adaNAGSimpleRNet` for all `k ≥ 1` with constant `254 / 9`. -/
theorem adaNAGSimple_subopt_net_pos {f : E → ℝ} {g : E → E} {L : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L)
    {x₀ x₀Tilde xStar : E} (hmin : IsMinOn f univ xStar)
    (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde) {k : ℕ} (hk : 1 ≤ k) :
    let L₀ := initialGuessL0 g x₀ x₀Tilde
    f (adaNAGSimpleX f g x₀ (adaNAGSimpleR0 / L₀) k) - f xStar ≤
      (254 / 9 : ℝ) * L / (((k : ℝ) + 3) * ((k : ℝ) + 5)) *
        adaNAGSimpleRNet g x₀ L₀ L xStar := by
  intro L₀
  have h := adaNAGSimple_subopt_from_lyap_step hconv hsmooth hL
    (by rw [adaNAGSimpleConstTight_def]; norm_num) hmin hL₀ hk
    (adaNAGSimple_stepsize_lowerbound_L_smooth hconv hsmooth hL hL₀ le_rfl (by omega))
  simpa [adaNAGSimpleConstTight_def, (by norm_num : (2 : ℝ) / (9 / 127) = 254 / 9)] using h

/-- **Repaired Proposition B.1 (`thm:main_simple`, suboptimality)**:
For every `L`-smooth convex `f` on any real inner product space, Simple AdaNAG with
`s₀ = (635 / 1888) / L₀` satisfies `f (x k) - f xStar ≤ 28.5 * L / ((k + 3) * (k + 5)) * R`
for all `k : ℕ`, with the paper's exact `R`. -/
theorem adaNAGSimple_subopt_bound {f : E → ℝ} {g : E → E} {L : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L)
    {x₀ x₀Tilde xStar : E} (hmin : IsMinOn f univ xStar)
    (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde) (k : ℕ) :
    let L₀ := initialGuessL0 g x₀ x₀Tilde
    f (adaNAGSimpleX f g x₀ (adaNAGSimpleR0 / L₀) k) - f xStar ≤
      (57 / 2 : ℝ) * L / (((k : ℝ) + 3) * ((k : ℝ) + 5)) * adaNAGSimpleR g x₀ L₀ L xStar := by
  intro L₀
  cases k with
  | zero =>
    have h0 := adaNAGSimple_subopt_zero hsmooth hL x₀ hmin L₀
    have hR_nn : 0 ≤ adaNAGSimpleR g x₀ L₀ L xStar :=
      (by positivity : (0 : ℝ) ≤ (17 / 20) * ‖x₀ - xStar‖ ^ 2).trans
        (adaNAGSimpleR_ge_of_hasLipschitzGrad hsmooth hL x₀ hmin L₀)
    have hdiv : (24 * L / ((((0 : ℕ) : ℝ) + 3) * (((0 : ℕ) : ℝ) + 5))) ≤
        (57 / 2 : ℝ) * L / ((((0 : ℕ) : ℝ) + 3) * (((0 : ℕ) : ℝ) + 5)) := by push_cast; linarith
    exact h0.trans (mul_le_mul_of_nonneg_right hdiv hR_nn)
  | succ m =>
    have hnet := adaNAGSimple_subopt_net_pos hconv hsmooth hL hmin hL₀ (show 1 ≤ m + 1 by omega)
    have hcmp := adaNAGSimpleRNet_mul_le_28_5 g x₀ hL₀ hL xStar
    have hfac : (0 : ℝ) ≤ L / ((((m + 1 : ℕ) : ℝ) + 3) * (((m + 1 : ℕ) : ℝ) + 5)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcmp hfac
    linarith [show (254 / 9 : ℝ) * L / ((((m + 1 : ℕ) : ℝ) + 3) * (((m + 1 : ℕ) : ℝ) + 5)) *
        adaNAGSimpleRNet g x₀ L₀ L xStar =
        L / ((((m + 1 : ℕ) : ℝ) + 3) * (((m + 1 : ℕ) : ℝ) + 5)) *
          ((254 / 9) * adaNAGSimpleRNet g x₀ L₀ L xStar) by ring,
      show (57 / 2 : ℝ) * L / ((((m + 1 : ℕ) : ℝ) + 3) * (((m + 1 : ℕ) : ℝ) + 5)) *
        adaNAGSimpleR g x₀ L₀ L xStar =
        L / ((((m + 1 : ℕ) : ℝ) + 3) * (((m + 1 : ℕ) : ℝ) + 5)) *
          ((57 / 2) * adaNAGSimpleR g x₀ L₀ L xStar) by ring]

/-- **Conditional exact-24 Proposition B.1 (`thm:main_simple`, suboptimality)**:
Whenever `s₂ ≥ (5 / 59 / α₂) * S₂` holds, the paper's exact constant `24` holds for all `k : ℕ`.
-/
theorem adaNAGSimple_subopt_bound_exact_24_of_step2 {f : E → ℝ} {g : E → E} {L : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L)
    {x₀ x₀Tilde xStar : E} (hmin : IsMinOn f univ xStar)
    (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde)
    (hstep2 : (adaNAGSimpleConst / alphaSimple 2) *
      adaNAGSimpleBigS f g x₀ (adaNAGSimpleR0 / initialGuessL0 g x₀ x₀Tilde)
        (initialGuessL0 g x₀ x₀Tilde) 2 ≤
      adaNAGSimpleS f g x₀ (adaNAGSimpleR0 / initialGuessL0 g x₀ x₀Tilde) 2) (k : ℕ) :
    let L₀ := initialGuessL0 g x₀ x₀Tilde
    f (adaNAGSimpleX f g x₀ (adaNAGSimpleR0 / L₀) k) - f xStar ≤
      24 * L / (((k : ℝ) + 3) * ((k : ℝ) + 5)) * adaNAGSimpleR g x₀ L₀ L xStar := by
  intro L₀
  match k with
  | 0 => exact adaNAGSimple_subopt_zero hsmooth hL x₀ hmin L₀
  | 1 => exact adaNAGSimple_subopt_one hsmooth hL x₀ hmin hL₀
  | m + 2 =>
    set s₀ := adaNAGSimpleR0 / L₀
    have hf := IsLocallySmooth.of_hasLipschitzGrad hsmooth
    have hs_lb : (adaNAGSimpleConst / alphaSimple (m + 3)) * (1 / L) ≤
        adaNAGSimpleS f g x₀ s₀ (m + 3) :=
      (mul_le_mul_of_nonneg_left
        (one_div_le_adaNAGSimpleBigS_of_hasLipschitzGrad hconv hsmooth hL x₀ s₀ hL₀
          (initialGuessL0_le_of_hasLipschitzGrad hsmooth x₀ x₀Tilde) (m + 3))
        (div_nonneg (by rw [adaNAGSimpleConst_def]; norm_num) (alphaSimple_pos (m + 3)).le)).trans
        (adaNAGSimple_stepsize_lowerbound_ge_two hconv hf x₀ hstep2 (by omega))
    have hnet := adaNAGSimple_subopt_from_lyap_step hconv hsmooth hL
      (by rw [adaNAGSimpleConst_def]; norm_num) hmin hL₀ (show 1 ≤ m + 2 by omega) hs_lb
    rw [adaNAGSimpleConst_def, show (2 : ℝ) / (5 / 59) = 118 / 5 by norm_num] at hnet
    have hcmp := adaNAGSimpleRNet_mul_le_24 g x₀ hL₀ hL xStar
    have hfac : (0 : ℝ) ≤ L / ((((m + 2 : ℕ) : ℝ) + 3) * (((m + 2 : ℕ) : ℝ) + 5)) := by positivity
    have hmul := mul_le_mul_of_nonneg_left hcmp hfac
    linarith [show (118 / 5 : ℝ) * L / ((((m + 2 : ℕ) : ℝ) + 3) * (((m + 2 : ℕ) : ℝ) + 5)) *
        adaNAGSimpleRNet g x₀ L₀ L xStar =
        L / ((((m + 2 : ℕ) : ℝ) + 3) * (((m + 2 : ℕ) : ℝ) + 5)) *
          ((118 / 5) * adaNAGSimpleRNet g x₀ L₀ L xStar) by ring,
      show 24 * L / ((((m + 2 : ℕ) : ℝ) + 3) * (((m + 2 : ℕ) : ℝ) + 5)) *
        adaNAGSimpleR g x₀ L₀ L xStar =
        L / ((((m + 2 : ℕ) : ℝ) + 3) * (((m + 2 : ℕ) : ℝ) + 5)) *
          (24 * adaNAGSimpleR g x₀ L₀ L xStar) by ring]

/-- Asymptotic `O(L / k²)` suboptimality rate for Simple AdaNAG (`thm:main_simple`). -/
theorem adaNAGSimple_subopt_isBigO {f : E → ℝ} {g : E → E} {L : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L)
    {x₀ x₀Tilde xStar : E} (hmin : IsMinOn f univ xStar)
    (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde) :
    let L₀ := initialGuessL0 g x₀ x₀Tilde
    (fun k : ℕ ↦ f (adaNAGSimpleX f g x₀ (adaNAGSimpleR0 / L₀) k) - f xStar) =O[atTop]
      (fun k : ℕ ↦ L / (k : ℝ) ^ 2) := by
  intro L₀
  have hR_nn : 0 ≤ adaNAGSimpleR g x₀ L₀ L xStar :=
    (by positivity : (0 : ℝ) ≤ (17 / 20) * ‖x₀ - xStar‖ ^ 2).trans
      (adaNAGSimpleR_ge_of_hasLipschitzGrad hsmooth hL x₀ hmin L₀)
  refine Asymptotics.IsBigO.of_bound ((57 / 2 : ℝ) * adaNAGSimpleR g x₀ L₀ L xStar)
    (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hbd := adaNAGSimple_subopt_bound hconv hsmooth hL hmin hL₀ k
  have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ (57 / 2) * L)
    (by positivity : (0 : ℝ) < (k : ℝ) ^ 2)
    (by nlinarith : (k : ℝ) ^ 2 ≤ ((k : ℝ) + 3) * ((k : ℝ) + 5))
  rw [Real.norm_of_nonneg (sub_nonneg.mpr (hmin (mem_univ _))),
    Real.norm_of_nonneg (by positivity : 0 ≤ L / (k : ℝ) ^ 2)]
  exact hbd.trans ((mul_le_mul_of_nonneg_right hdiv hR_nn).trans_eq (by ring))

/-- Weighted gradient-norm sum bound on `adaNAGSimpleRNet` (`C₁ = 9 / 127`). -/
theorem adaNAGSimple_grad_norm_sum_net {f : E → ℝ} {g : E → E} {L : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L)
    {x₀ x₀Tilde xStar : E} (hmin : IsMinOn f univ xStar)
    (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde) (k : ℕ) :
    let L₀ := initialGuessL0 g x₀ x₀Tilde
    ∑ i ∈ Finset.Icc 1 k, thetaSimple (i + 3) * (thetaSimple (i + 3) - 1) *
        ‖g (adaNAGSimpleX f g x₀ (adaNAGSimpleR0 / L₀) i)‖ ^ 2 ≤
      (16129 / 81 : ℝ) * L ^ 2 * adaNAGSimpleRNet g x₀ L₀ L xStar := by
  intro L₀
  set s₀ := adaNAGSimpleR0 / L₀
  have hf := IsLocallySmooth.of_hasLipschitzGrad hsmooth
  have hs₀ : 0 < s₀ := div_pos (by rw [adaNAGSimpleR0_def]; norm_num) hL₀
  have hsa : ∀ j, 1 ≤ j → (9 / 127 : ℝ) / L ≤ adaNAGSimpleS f g x₀ s₀ j * alphaSimple j := by
    intro j hj
    have h := mul_le_mul_of_nonneg_right
      (adaNAGSimple_stepsize_lowerbound_L_smooth hconv hsmooth hL hL₀ le_rfl hj)
      (alphaSimple_pos j).le
    rw [adaNAGSimpleConstTight_def, div_mul_eq_mul_div,
      div_mul_cancel₀ _ (alphaSimple_pos j).ne', mul_one_div] at h
    exact h
  have hstep : ∀ i, 1 ≤ i →
      (1 / 2 : ℝ) * ((9 / 127 : ℝ) ^ 2 / L ^ 2) *
          (thetaSimple (i + 3) * (thetaSimple (i + 3) - 1)) *
          ‖g (adaNAGSimpleX f g x₀ s₀ i)‖ ^ 2 ≤
        adaNAGSimpleV f g x₀ s₀ xStar i - adaNAGSimpleV f g x₀ s₀ xStar (i + 1) := by
    intro i hi
    obtain ⟨m, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : i ≠ 0)
    have hV := adaNAGSimple_lyapunov_analysis hconv hf x₀ hmin hs₀ (m + 1)
    have hsa_i := hsa (m + 1) (by omega); have hsa_ip1 := hsa (m + 2) (by omega)
    have hth_nn : 0 ≤ thetaSimple (m + 4) * (thetaSimple (m + 4) - 1) := by
      rw [thetaSimple_mul_sub_one_succ (m + 1)]; positivity
    have hbranch1 : ((9 / 127 : ℝ) ^ 2 / L ^ 2) *
        (thetaSimple (m + 4) * (thetaSimple (m + 4) - 1)) ≤
        adaNAGSimpleS f g x₀ s₀ (m + 1) ^ 2 * adaNAGSimpleB (m + 1) := by
      have hsq : ((9 / 127 : ℝ) / L) ^ 2 ≤
          (adaNAGSimpleS f g x₀ s₀ (m + 1) * alphaSimple (m + 1)) ^ 2 := by
        nlinarith [div_nonneg (by norm_num : (0 : ℝ) ≤ 9 / 127) hL.le]
      have hth_le := thetaSimple_mul_sub_one_le (m + 3)
      rw [adaNAGSimpleB_succ]
      have h1 := mul_le_mul hsq hth_le hth_nn (sq_nonneg _)
      exact (h1.trans_eq (by ring)).trans_eq' (by ring)
    have hcoeff_le : ((9 / 127 : ℝ) ^ 2 / L ^ 2) *
        (thetaSimple (m + 4) * (thetaSimple (m + 4) - 1)) ≤
        if adaNAGSimpleL f g x₀ s₀ (m + 1) = 0 then
          adaNAGSimpleS f g x₀ s₀ (m + 1) ^ 2 * adaNAGSimpleB (m + 1)
        else min (adaNAGSimpleS f g x₀ s₀ (m + 1) ^ 2 * adaNAGSimpleB (m + 1))
          ((adaNAGSimpleS f g x₀ s₀ (m + 2) / adaNAGSimpleL f g x₀ s₀ (m + 1)) *
            adaNAGSimpleA (m + 1)) := by
      split_ifs with hL0
      · exact hbranch1
      · refine le_min hbranch1 ?_
        have hL_pos := lt_of_le_of_ne (adaNAGSimpleL_nonneg hconv hf x₀ s₀ (m + 1)) (Ne.symm hL0)
        have hdiv_ge := div_le_div₀
          (mul_nonneg (adaNAGSimpleS_pos hconv hf x₀ hs₀ (m + 2)).le (alphaSimple_pos (m + 2)).le)
          hsa_ip1 hL_pos ((adaNAGSimpleL_def ..).trans_le
            (stepLipEst_le_of_hasLipschitzGrad hL hconv hsmooth _ _))
        have hC_sq : (9 / 127 : ℝ) ^ 2 / L ^ 2 ≤ ((9 / 127 : ℝ) / L) / L := by
          rw [div_div, ← sq]; exact div_le_div_of_nonneg_right (by norm_num) (sq_nonneg L)
        rw [adaNAGSimpleA_def, mul_assoc (alphaSimple (m + 2))]
        exact (mul_le_mul_of_nonneg_right (hC_sq.trans hdiv_ge) hth_nn).trans_eq (by ring)
    nlinarith [mul_le_mul_of_nonneg_right hcoeff_le
      (sq_nonneg ‖g (adaNAGSimpleX f g x₀ s₀ (m + 1))‖)]
  have hsum_le : (1 / 2 : ℝ) * ((9 / 127 : ℝ) ^ 2 / L ^ 2) *
      ∑ i ∈ Finset.Icc 1 k, thetaSimple (i + 3) * (thetaSimple (i + 3) - 1) *
        ‖g (adaNAGSimpleX f g x₀ s₀ i)‖ ^ 2 ≤
      adaNAGSimpleV f g x₀ s₀ xStar 1 - adaNAGSimpleV f g x₀ s₀ xStar (k + 1) := by
    rw [Finset.mul_sum]
    have hbd : ∑ i ∈ Finset.Icc 1 k, (1 / 2 : ℝ) * ((9 / 127 : ℝ) ^ 2 / L ^ 2) *
        (thetaSimple (i + 3) * (thetaSimple (i + 3) - 1) *
          ‖g (adaNAGSimpleX f g x₀ s₀ i)‖ ^ 2) ≤
        ∑ i ∈ Finset.Icc 1 k,
          (adaNAGSimpleV f g x₀ s₀ xStar i - adaNAGSimpleV f g x₀ s₀ xStar (i + 1)) :=
      Finset.sum_le_sum fun i hi ↦ by linarith [hstep i (Finset.mem_Icc.mp hi).1]
    refine hbd.trans_eq ?_
    clear hbd
    induction k with
    | zero => simp
    | succ m ihm =>
      rw [Finset.sum_Icc_succ_top (by omega : 1 ≤ m + 1)]
      cases m with | zero => simp | succ r => linarith [ihm]
  have hV1_le := adaNAGSimple_lyapunov_one_le hconv hf hmin hs₀ hL (x₀ := x₀)
    fun u _ v _ ↦ hsmooth.lipschitz u v
  have hVk_nn := adaNAGSimpleV_nonneg hconv hf x₀ hmin hs₀ (k + 1)
  have hden : (0 : ℝ) < (1 / 2 : ℝ) * ((9 / 127 : ℝ) ^ 2 / L ^ 2) := by positivity
  rw [adaNAGSimpleRNet_def]
  have hres : ∑ i ∈ Finset.Icc 1 k, thetaSimple (i + 3) * (thetaSimple (i + 3) - 1) *
      ‖g (adaNAGSimpleX f g x₀ s₀ i)‖ ^ 2 ≤
      (adaNAGSimpleVM1 g x₀ s₀ xStar -
        (s₀ * alphaSimple 0 * thetaSimple 2 / (2 * L)) * ‖g x₀‖ ^ 2 -
        (1 / 2) * (15 / 508) * s₀ ^ 2 * ‖g x₀‖ ^ 2) /
        ((1 / 2 : ℝ) * ((9 / 127 : ℝ) ^ 2 / L ^ 2)) :=
    (le_div_iff₀' hden).mpr (by linarith)
  refine hres.trans_eq ?_; field_simp [hL.ne']; ring

/-- **Repaired Proposition B.1 (`thm:main_simple`, gradient norm on `adaNAGSimpleRNet`)**:
For `0 < k`,
`min_{i ∈ {1, ..., k}} ‖g (x i)‖² ≤ (64516 / 27) * L² / (k * (k² + 10*k + 33)) * R_net`. -/
theorem adaNAGSimple_grad_norm_net {f : E → ℝ} {g : E → E} {L : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L)
    {x₀ x₀Tilde xStar : E} (hmin : IsMinOn f univ xStar)
    (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde) {k : ℕ} (hk : 0 < k) :
    let L₀ := initialGuessL0 g x₀ x₀Tilde
    (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
        (fun i ↦ ‖g (adaNAGSimpleX f g x₀ (adaNAGSimpleR0 / L₀) i)‖ ^ 2) ≤
      (64516 / 27 : ℝ) * L ^ 2 / ((k : ℝ) * ((k : ℝ) ^ 2 + 10 * (k : ℝ) + 33)) *
        adaNAGSimpleRNet g x₀ L₀ L xStar := by
  intro L₀
  have hsum := adaNAGSimple_grad_norm_sum_net hconv hsmooth hL hmin hL₀ k
  have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hpoly_pos : 0 < (k : ℝ) * ((k : ℝ) ^ 2 + 10 * (k : ℝ) + 33) / 12 := by positivity
  have hsum_lb := poly_le_sum_Icc_thetaSimple_mul_sub_one k
  have hm_sum : (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
        (fun i ↦ ‖g (adaNAGSimpleX f g x₀ (adaNAGSimpleR0 / L₀) i)‖ ^ 2) *
        ((k : ℝ) * ((k : ℝ) ^ 2 + 10 * (k : ℝ) + 33) / 12) ≤
      ∑ i ∈ Finset.Icc 1 k, thetaSimple (i + 3) * (thetaSimple (i + 3) - 1) *
        ‖g (adaNAGSimpleX f g x₀ (adaNAGSimpleR0 / L₀) i)‖ ^ 2 := by
    have hinf_nn : 0 ≤ (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
        (fun i ↦ ‖g (adaNAGSimpleX f g x₀ (adaNAGSimpleR0 / L₀) i)‖ ^ 2) :=
      Finset.le_inf' _ _ fun _ _ ↦ sq_nonneg _
    refine (mul_le_mul_of_nonneg_left hsum_lb hinf_nn).trans ?_
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun i hi ↦ ?_
    have hth_nn : 0 ≤ thetaSimple (i + 3) * (thetaSimple (i + 3) - 1) := by
      rw [thetaSimple_mul_sub_one_succ]; positivity
    rw [mul_comm]; exact mul_le_mul_of_nonneg_left (Finset.inf'_le _ hi) hth_nn
  refine ((le_div_iff₀ hpoly_pos).mpr (hm_sum.trans hsum)).trans_eq ?_
  have hden : (k : ℝ) * ((k : ℝ) ^ 2 + 10 * (k : ℝ) + 33) ≠ 0 := by positivity
  field_simp [hden]; ring

/-- **Repaired Proposition B.1 (`thm:main_simple`, gradient norm on `adaNAGSimpleR`)**:
For `0 < k`,
`min_{i ∈ {1, ..., k}} ‖g (x i)‖² ≤ 2407 * L² / (k * (k² + 10*k + 33)) * R`. -/
theorem adaNAGSimple_grad_norm_rounded {f : E → ℝ} {g : E → E} {L : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L)
    {x₀ x₀Tilde xStar : E} (hmin : IsMinOn f univ xStar)
    (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde) {k : ℕ} (hk : 0 < k) :
    let L₀ := initialGuessL0 g x₀ x₀Tilde
    (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
        (fun i ↦ ‖g (adaNAGSimpleX f g x₀ (adaNAGSimpleR0 / L₀) i)‖ ^ 2) ≤
      2407 * L ^ 2 / ((k : ℝ) * ((k : ℝ) ^ 2 + 10 * (k : ℝ) + 33)) *
        adaNAGSimpleR g x₀ L₀ L xStar := by
  intro L₀
  have hnet := adaNAGSimple_grad_norm_net hconv hsmooth hL hmin hL₀ hk
  have hcmp := adaNAGSimpleRNet_mul_le_2407 g x₀ hL₀ hL xStar
  have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hfac : 0 ≤ L ^ 2 / ((k : ℝ) * ((k : ℝ) ^ 2 + 10 * (k : ℝ) + 33)) := by positivity
  have hmul := mul_le_mul_of_nonneg_left hcmp hfac
  linarith [show (64516 / 27 : ℝ) * L ^ 2 / ((k : ℝ) * ((k : ℝ) ^ 2 + 10 * (k : ℝ) + 33)) *
      adaNAGSimpleRNet g x₀ L₀ L xStar =
      L ^ 2 / ((k : ℝ) * ((k : ℝ) ^ 2 + 10 * (k : ℝ) + 33)) *
        ((64516 / 27) * adaNAGSimpleRNet g x₀ L₀ L xStar) by ring,
    show 2407 * L ^ 2 / ((k : ℝ) * ((k : ℝ) ^ 2 + 10 * (k : ℝ) + 33)) *
      adaNAGSimpleR g x₀ L₀ L xStar =
      L ^ 2 / ((k : ℝ) * ((k : ℝ) ^ 2 + 10 * (k : ℝ) + 33)) *
        (2407 * adaNAGSimpleR g x₀ L₀ L xStar) by ring]

/-- Asymptotic `O(L² / k³)` gradient-norm rate for Simple AdaNAG (`thm:main_simple`). -/
theorem adaNAGSimple_grad_norm_isBigO {f : E → ℝ} {g : E → E} {L : ℝ}
    (hconv : ConvexOn ℝ univ f) (hsmooth : TauCeti.HasLipschitzGrad L f g) (hL : 0 < L)
    {x₀ x₀Tilde xStar : E} (hmin : IsMinOn f univ xStar)
    (hL₀ : 0 < initialGuessL0 g x₀ x₀Tilde) :
    let L₀ := initialGuessL0 g x₀ x₀Tilde
    (fun k : ℕ ↦ adaNAGSimpleMinGradSq g (adaNAGSimpleX f g x₀ (adaNAGSimpleR0 / L₀)) k) =O[atTop]
      (fun k : ℕ ↦ L ^ 2 / (k : ℝ) ^ 3) := by
  intro L₀
  have hR_nn : 0 ≤ adaNAGSimpleR g x₀ L₀ L xStar :=
    (by positivity : (0 : ℝ) ≤ (17 / 20) * ‖x₀ - xStar‖ ^ 2).trans
      (adaNAGSimpleR_ge_of_hasLipschitzGrad hsmooth hL x₀ hmin L₀)
  refine Asymptotics.IsBigO.of_bound (2407 * adaNAGSimpleR g x₀ L₀ L xStar)
    (Filter.eventually_atTop.mpr ⟨1, fun k hk ↦ ?_⟩)
  rw [adaNAGSimpleMinGradSq_of_pos _ _ hk]
  have hmin_nn : 0 ≤ (Finset.Icc 1 k).inf' (Finset.nonempty_Icc.mpr hk)
      (fun i ↦ ‖g (adaNAGSimpleX f g x₀ (adaNAGSimpleR0 / L₀) i)‖ ^ 2) :=
    Finset.le_inf' _ _ fun _ _ ↦ sq_nonneg _
  have hbd := adaNAGSimple_grad_norm_rounded hconv hsmooth hL hmin hL₀ hk
  have hk_real : (1 : ℝ) ≤ k := by exact_mod_cast hk
  have hdiv := div_le_div_of_nonneg_left (by positivity : (0 : ℝ) ≤ 2407 * L ^ 2)
    (by positivity : (0 : ℝ) < (k : ℝ) ^ 3)
    (by nlinarith : (k : ℝ) ^ 3 ≤ (k : ℝ) * ((k : ℝ) ^ 2 + 10 * (k : ℝ) + 33))
  rw [Real.norm_of_nonneg hmin_nn, Real.norm_of_nonneg (by positivity : 0 ≤ L ^ 2 / (k : ℝ) ^ 3)]
  exact hbd.trans ((mul_le_mul_of_nonneg_right hdiv hR_nn).trans_eq (by ring))

end ConvergenceRates

section LiteralAlgAdaNAGS

/-- Literal step-size ratio `k(k+3)/((k+1)(k+2))` from `alg:AdaNAG-S` line 55. -/
def adaNAGSimpleLitRatioS (k : ℕ) : ℝ :=
  ((k : ℝ) * ((k : ℝ) + 3)) / (((k : ℝ) + 1) * ((k : ℝ) + 2))

/-- Definitional unfolding of `adaNAGSimpleLitRatioS`. -/
theorem adaNAGSimpleLitRatioS_def (k : ℕ) :
    adaNAGSimpleLitRatioS k = ((k : ℝ) * ((k : ℝ) + 3)) / (((k : ℝ) + 1) * ((k : ℝ) + 2)) := by rfl

/-- Literal curvature step-size coefficient `k²(k+3)/(3k³+13k²+16k+8)` from `alg:AdaNAG-S`
line 55. -/
def adaNAGSimpleLitRatioL (k : ℕ) : ℝ :=
  ((k : ℝ) ^ 2 * ((k : ℝ) + 3)) /
    (3 * (k : ℝ) ^ 3 + 13 * (k : ℝ) ^ 2 + 16 * (k : ℝ) + 8)

/-- Definitional unfolding of `adaNAGSimpleLitRatioL`. -/
theorem adaNAGSimpleLitRatioL_def (k : ℕ) :
    adaNAGSimpleLitRatioL k =
      ((k : ℝ) ^ 2 * ((k : ℝ) + 3)) /
        (3 * (k : ℝ) ^ 3 + 13 * (k : ℝ) ^ 2 + 16 * (k : ℝ) + 8) := by rfl

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Single step of the literal `alg:AdaNAG-S` listing (`appendix_sec4_adanag_additional.tex:38-57`,
interpreting line 40's unbound `x_k` as `x_0`): setting `z1Factor = 60 / 127` reproduces literal
line 41, while `z1Factor = 120 / 127` fixes line 41 and isolates literal line 55. -/
def adaNAGSimpleLitStep (z1Factor : ℝ) (f : E → ℝ) (g : E → E) (k : ℕ)
    (st : AdaNAGSimpleState E) : AdaNAGSimpleState E :=
  match k with
  | 0 =>
    let y := st.x - st.s • g st.x
    let zNext := st.z - (st.s * z1Factor) • g st.x
    let xNext := (3 / 5 : ℝ) • y + (2 / 5 : ℝ) • zNext
    let LNext := stepLipEst f g st.x xNext
    let sNext := adaMinInv ((320 / 381 : ℝ) * st.s) (50 / 177) LNext
    ⟨xNext, zNext, sNext⟩
  | m + 1 =>
    let kp : ℕ := m + 1
    let y := st.x - st.s • g st.x
    let zNext := st.z - ((((kp : ℝ) + 2) / 4) * st.s) • g st.x
    let xNext := (((kp : ℝ) + 3) / ((kp : ℝ) + 5)) • y + (2 / ((kp : ℝ) + 5)) • zNext
    let LNext := stepLipEst f g st.x xNext
    let sNext := adaMinInv (adaNAGSimpleLitRatioS kp * st.s) (adaNAGSimpleLitRatioL kp) LNext
    ⟨xNext, zNext, sNext⟩

/-- Iterate sequence `k ↦ (x_k, z_k, s_k)` generated by literal `alg:AdaNAG-S`. -/
def adaNAGSimpleLitIter (z1Factor : ℝ) (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) :
    ℕ → AdaNAGSimpleState E
  | 0 => ⟨x₀, x₀, s₀⟩
  | k + 1 => adaNAGSimpleLitStep z1Factor f g k (adaNAGSimpleLitIter z1Factor f g x₀ s₀ k)

/-- Primary iterate `x_k` of literal `alg:AdaNAG-S`. -/
def adaNAGSimpleLitX (z1Factor : ℝ) (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) (k : ℕ) : E :=
  (adaNAGSimpleLitIter z1Factor f g x₀ s₀ k).x

/-- Auxiliary iterate `z_k` of literal `alg:AdaNAG-S`. -/
def adaNAGSimpleLitZ (z1Factor : ℝ) (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) (k : ℕ) : E :=
  (adaNAGSimpleLitIter z1Factor f g x₀ s₀ k).z

/-- Adaptive step size `s_k` of literal `alg:AdaNAG-S`. -/
def adaNAGSimpleLitS (z1Factor : ℝ) (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) (k : ℕ) : ℝ :=
  (adaNAGSimpleLitIter z1Factor f g x₀ s₀ k).s

/-- Step-0 Lyapunov value `V_0` along the literal `alg:AdaNAG-S` trajectory. -/
def adaNAGSimpleLitV0 (z1Factor : ℝ) (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) (xStar : E) :
    ℝ :=
  adaNAGSimpleLitS z1Factor f g x₀ s₀ 1 * adaNAGSimpleA 0 * (f x₀ - f xStar) +
    (1 / 2) * s₀ ^ 2 * adaNAGSimpleB 0 * ‖g x₀‖ ^ 2 +
    (1 / 2) * ‖adaNAGSimpleLitZ z1Factor f g x₀ s₀ 1 - xStar‖ ^ 2

/-- Initial primary iterate `adaNAGSimpleLitX ... 0 = x₀`. -/
@[simp] theorem adaNAGSimpleLitX_zero (z1Factor : ℝ) (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) :
    adaNAGSimpleLitX z1Factor f g x₀ s₀ 0 = x₀ := by rfl

/-- Initial auxiliary iterate `adaNAGSimpleLitZ ... 0 = x₀`. -/
@[simp] theorem adaNAGSimpleLitZ_zero (z1Factor : ℝ) (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) :
    adaNAGSimpleLitZ z1Factor f g x₀ s₀ 0 = x₀ := by rfl

/-- Initial step size `adaNAGSimpleLitS ... 0 = s₀`. -/
@[simp] theorem adaNAGSimpleLitS_zero (z1Factor : ℝ) (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) :
    adaNAGSimpleLitS z1Factor f g x₀ s₀ 0 = s₀ := by rfl

/-- Step `k = 0` auxiliary iterate `z_1` of literal `alg:AdaNAG-S`. -/
theorem adaNAGSimpleLitZ_one (z1Factor : ℝ) (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) :
    adaNAGSimpleLitZ z1Factor f g x₀ s₀ 1 = x₀ - (s₀ * z1Factor) • g x₀ := by rfl

/-- Step `k = 0` primary iterate `x_1` of literal `alg:AdaNAG-S`. -/
theorem adaNAGSimpleLitX_one (z1Factor : ℝ) (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) :
    adaNAGSimpleLitX z1Factor f g x₀ s₀ 1 =
      (3 / 5 : ℝ) • (x₀ - s₀ • g x₀) +
        (2 / 5 : ℝ) • adaNAGSimpleLitZ z1Factor f g x₀ s₀ 1 := by rfl

/-- Step `k = 0` step size `s_1` of literal `alg:AdaNAG-S`. -/
theorem adaNAGSimpleLitS_one (z1Factor : ℝ) (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ) :
    adaNAGSimpleLitS z1Factor f g x₀ s₀ 1 =
      adaMinInv ((320 / 381 : ℝ) * s₀) (50 / 177)
        (stepLipEst f g x₀ (adaNAGSimpleLitX z1Factor f g x₀ s₀ 1)) := by rfl

/-- Auxiliary iterate update `z_{m+2}` for literal `alg:AdaNAG-S` (`m + 1 ≥ 1`). -/
theorem adaNAGSimpleLitZ_succ_succ (z1Factor : ℝ) (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ)
    (m : ℕ) :
    adaNAGSimpleLitZ z1Factor f g x₀ s₀ (m + 2) =
      adaNAGSimpleLitZ z1Factor f g x₀ s₀ (m + 1) -
        (((((m + 1 : ℕ) : ℝ) + 2) / 4) * adaNAGSimpleLitS z1Factor f g x₀ s₀ (m + 1)) •
          g (adaNAGSimpleLitX z1Factor f g x₀ s₀ (m + 1)) := by rfl

/-- Primary iterate update `x_{m+2}` for literal `alg:AdaNAG-S` (`m + 1 ≥ 1`). -/
theorem adaNAGSimpleLitX_succ_succ (z1Factor : ℝ) (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ)
    (m : ℕ) :
    adaNAGSimpleLitX z1Factor f g x₀ s₀ (m + 2) =
      (((((m + 1 : ℕ) : ℝ) + 3) / (((m + 1 : ℕ) : ℝ) + 5)) •
        (adaNAGSimpleLitX z1Factor f g x₀ s₀ (m + 1) -
          adaNAGSimpleLitS z1Factor f g x₀ s₀ (m + 1) •
            g (adaNAGSimpleLitX z1Factor f g x₀ s₀ (m + 1)))) +
        (2 / (((m + 1 : ℕ) : ℝ) + 5)) • adaNAGSimpleLitZ z1Factor f g x₀ s₀ (m + 2) := by rfl

/-- Step-size update `s_{m+2}` for literal `alg:AdaNAG-S` (`m + 1 ≥ 1`). -/
theorem adaNAGSimpleLitS_succ_succ (z1Factor : ℝ) (f : E → ℝ) (g : E → E) (x₀ : E) (s₀ : ℝ)
    (m : ℕ) :
    adaNAGSimpleLitS z1Factor f g x₀ s₀ (m + 2) =
      adaMinInv (adaNAGSimpleLitRatioS (m + 1) * adaNAGSimpleLitS z1Factor f g x₀ s₀ (m + 1))
        (adaNAGSimpleLitRatioL (m + 1))
        (stepLipEst f g (adaNAGSimpleLitX z1Factor f g x₀ s₀ (m + 1))
          (adaNAGSimpleLitX z1Factor f g x₀ s₀ (m + 2))) := by rfl

end LiteralAlgAdaNAGS

section Counterexample

private def cePhi (d x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ d then x ^ 2 / 2 else d * x - d ^ 2 / 2

private def cePhiG (d x : ℝ) : ℝ :=
  if x ≤ 0 then 0 else if x ≤ d then x else d

private def cePsi (x : ℝ) : ℝ := if x ≤ 1 then 0 else (x - 1) ^ 2 / 2

private def cePsiG (x : ℝ) : ℝ := if x ≤ 1 then 0 else x - 1

private def ceFun (d x : ℝ) : ℝ := cePhi d x + cePsi x

private def ceGrad (d x : ℝ) : ℝ := cePhiG d x + cePsiG x

private theorem cePhi_sandwich {d : ℝ} (hd : 0 < d) (x y : ℝ) :
    0 ≤ cePhi d y - cePhi d x - cePhiG d x * (y - x) ∧
      cePhi d y - cePhi d x - cePhiG d x * (y - x) ≤ (y - x) ^ 2 / 2 := by
  dsimp [cePhi, cePhiG]
  split_ifs <;> constructor <;>
    nlinarith [sq_nonneg (x - y), sq_nonneg y, sq_nonneg (y - d), sq_nonneg (x - d)]

private theorem cePsi_sandwich (x y : ℝ) :
    0 ≤ cePsi y - cePsi x - cePsiG x * (y - x) ∧
      cePsi y - cePsi x - cePsiG x * (y - x) ≤ (y - x) ^ 2 / 2 := by
  dsimp [cePsi, cePsiG]; split_ifs <;> constructor <;>
    nlinarith [sq_nonneg (x - y), sq_nonneg (y - 1), sq_nonneg (x - 1)]

private theorem ceFun_props {d : ℝ} (hd : 0 < d) (hd1 : d ≤ 1) :
    ConvexOn ℝ univ (ceFun d) ∧ TauCeti.HasLipschitzGrad 1 (ceFun d) (ceGrad d) ∧
      IsMinOn (ceFun d) univ 0 := by
  have hsand : ∀ x y : ℝ, 0 ≤ ceFun d y - ceFun d x - ceGrad d x * (y - x) ∧
      ceFun d y - ceFun d x - ceGrad d x * (y - x) ≤ (y - x) ^ 2 := fun x y ↦ by
    obtain ⟨h1, h2⟩ := cePhi_sandwich hd x y; obtain ⟨h3, h4⟩ := cePsi_sandwich x y
    constructor <;> dsimp [ceFun, ceGrad] <;> linarith
  have hconv : ConvexOn ℝ univ (ceFun d) :=
    TauCeti.convexOn_univ_of_forall_add_inner_le (g := ceGrad d) fun x y ↦ by
      have h := (hsand x y).1; rw [RCLike.inner_apply, conj_trivial]; linarith
  have hderiv : ∀ x : ℝ, HasFDerivAt (ceFun d) (innerSL ℝ (ceGrad d x)) x := fun x ↦ by
    rw [hasFDerivAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds x hc] with y hy
    have hlo := (hsand x y).1; have hhi := (hsand x y).2
    have hdist : |y - x| < c := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    have hinner : (innerSL ℝ (ceGrad d x)) (y - x) = ceGrad d x * (y - x) := by simp [mul_comm]
    rw [hinner, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlo]
    have hsq : (y - x) ^ 2 = |y - x| * |y - x| := by rw [← sq, sq_abs]
    nlinarith [abs_nonneg (y - x)]
  have hlip : ∀ x y : ℝ, ‖ceGrad d x - ceGrad d y‖ ≤ 1 * ‖x - y‖ := fun x y ↦ by
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp [ceGrad, cePhiG, cePsiG]
    split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  have hmin : IsMinOn (ceFun d) univ 0 := fun x _ ↦ by
    have h0 : ceFun d 0 = 0 := by simp [ceFun, cePhi, cePsi]
    have hnn : 0 ≤ ceFun d x := by dsimp [ceFun, cePhi, cePsi]; split_ifs <;> nlinarith
    simpa [h0] using hnn
  exact ⟨hconv, TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num, hderiv, hlip⟩, hmin⟩

private theorem ceStepLip_ge_one {d a b : ℝ} (hd : 0 < d) (hd1 : d ≤ 1)
    (ha : 1 ≤ a) (hb : 1 ≤ b) (hab : a ≠ b) :
    stepLipEst (ceFun d) (ceGrad d) a b = 1 := by
  have hga : ceGrad d a = d + (a - 1) := by dsimp [ceGrad, cePhiG, cePsiG]; split_ifs <;> linarith
  have hgb : ceGrad d b = d + (b - 1) := by dsimp [ceGrad, cePhiG, cePsiG]; split_ifs <;> linarith
  have hfa : ceFun d a = d * a - d ^ 2 / 2 + (a - 1) ^ 2 / 2 := by
    dsimp [ceFun, cePhi, cePsi]; split_ifs <;> nlinarith
  have hfb : ceFun d b = d * b - d ^ 2 / 2 + (b - 1) ^ 2 / 2 := by
    dsimp [ceFun, cePhi, cePsi]; split_ifs <;> nlinarith
  rw [stepLipEst_def, hga, hgb, hfa, hfb, RCLike.inner_apply, conj_trivial, Real.norm_eq_abs,
    sq_abs]
  have hden : (d * b - d ^ 2 / 2 + (b - 1) ^ 2 / 2) - (d * a - d ^ 2 / 2 + (a - 1) ^ 2 / 2) +
      (a - b) * (d + (b - 1)) = -(a - b) ^ 2 / 2 := by ring
  have hnum : -((d + (b - 1) - (d + (a - 1))) ^ 2 / 2) = -(a - b) ^ 2 / 2 := by ring
  have hne0 : -(a - b) ^ 2 / 2 ≠ 0 := by
    rw [neg_div]; exact neg_ne_zero.mpr (by have := sub_ne_zero.mpr hab; positivity)
  rw [hden, hnum]; exact div_self hne0

private theorem ceGrad_bounds {d : ℝ} (hd : 0 < d) {x : ℝ} (hx : x ≤ 1) :
    0 ≤ ceGrad d x ∧ ceGrad d x ≤ d := by
  dsimp [ceGrad, cePhiG, cePsiG]; split_ifs <;> constructor <;> linarith

private theorem ceFun_ge_linear {d x : ℝ} (hd : 0 < d) (hdx : d ≤ x) (hx1 : x ≤ 1) :
    d * x - d ^ 2 / 2 ≤ ceFun d x := by
  dsimp [ceFun, cePhi, cePsi]; split_ifs <;> nlinarith

private theorem ce_init_and_steps :
    let d : ℝ := 1 / 500
    let f := ceFun d; let g := ceGrad d
    let x₀ : ℝ := 1 + 2 * d; let x₀Tilde : ℝ := 1; let s₀ := adaNAGSimpleR0
    initialGuessL0 g x₀ x₀Tilde = 1 ∧
      adaNAGSimpleS f g x₀ s₀ 2 = 27 / 127 ∧
      adaNAGSimpleX f g x₀ s₀ 4 = 17965742757537 / 17966415680000 ∧
      adaNAGSimpleZ f g x₀ s₀ 4 = 179663686873 / 179664156800 := by
  intro d f g x₀ x₀Tilde s₀
  have hd : 0 < d := by norm_num [d]
  have hd1 : d ≤ 1 := by norm_num [d]
  have hg_ge1 : ∀ x : ℝ, 1 ≤ x → g x = d + (x - 1) := fun x hx ↦ by
    dsimp [g, ceGrad, cePhiG, cePsiG]; split_ifs <;> linarith
  have hL₀ : initialGuessL0 g x₀ x₀Tilde = 1 := by
    rw [initialGuessL0_def, hg_ge1 x₀ (by norm_num [x₀, d]), hg_ge1 x₀Tilde le_rfl]
    dsimp [x₀, x₀Tilde, d]; norm_num
  have hx1 : adaNAGSimpleX f g x₀ s₀ 1 = 945913 / 944000 := by
    rw [adaNAGSimpleX_succ, adaNAGSimpleY_def, adaNAGSimpleZ_succ, adaNAGSimpleX_zero,
      adaNAGSimpleZ_zero, adaNAGSimpleS_zero, hg_ge1 x₀ (by norm_num [x₀, d])]
    dsimp [s₀, x₀, d]; norm_num [adaNAGSimpleR0_def, alphaSimple_zero, thetaSimple_eq]
  have hz1 : adaNAGSimpleZ f g x₀ s₀ 1 = 118247 / 118000 := by
    rw [adaNAGSimpleZ_succ, adaNAGSimpleX_zero, adaNAGSimpleZ_zero, adaNAGSimpleS_zero,
      hg_ge1 x₀ (by norm_num [x₀, d])]
    dsimp [s₀, x₀, d]; norm_num [adaNAGSimpleR0_def, alphaSimple_zero, thetaSimple_eq]
  have hL1 : adaNAGSimpleL f g x₀ s₀ 0 = 1 := by
    rw [adaNAGSimpleL_def, adaNAGSimpleX_zero, hx1]
    exact ceStepLip_ge_one hd hd1 (by norm_num [x₀, d]) (by norm_num) (by norm_num [x₀, d])
  have hs1 : adaNAGSimpleS f g x₀ s₀ 1 = 50 / 177 := by
    rw [adaNAGSimpleS_one, hL1, adaMinInv_of_ne_zero one_ne_zero, div_one]
    dsimp [s₀]; rw [adaNAGSimpleR0_def]; norm_num
  have hx2 : adaNAGSimpleX f g x₀ s₀ 2 = 334512211 / 334176000 := by
    rw [adaNAGSimpleX_succ, adaNAGSimpleY_def, adaNAGSimpleZ_succ, hx1, hz1, hs1,
      hg_ge1 _ (by norm_num)]
    dsimp [d]; norm_num [alphaSimple_succ, thetaSimple_eq]
  have hz2 : adaNAGSimpleZ f g x₀ s₀ 2 = 111530143 / 111392000 := by
    rw [adaNAGSimpleZ_succ, hx1, hz1, hs1, hg_ge1 _ (by norm_num)]
    dsimp [d]; norm_num [alphaSimple_succ, thetaSimple_eq]
  have hL2 : adaNAGSimpleL f g x₀ s₀ 1 = 1 := by
    rw [adaNAGSimpleL_def, hx1, hx2]
    exact ceStepLip_ge_one hd hd1 (by norm_num) (by norm_num) (by norm_num)
  have hs2 : adaNAGSimpleS f g x₀ s₀ 2 = 27 / 127 := by
    rw [adaNAGSimpleS_succ_succ, hs1, hL2, adaMinInv_of_ne_zero one_ne_zero, div_one]
    norm_num [alphaSimple_succ]
  have hs3 : adaNAGSimpleS f g x₀ s₀ 3 = 126 / 635 := by
    have hL3_le : adaNAGSimpleL f g x₀ s₀ 2 ≤ 1 := by
      rw [adaNAGSimpleL_def]
      exact stepLipEst_le_of_hasLipschitzGrad zero_lt_one (ceFun_props hd hd1).1
        (ceFun_props hd hd1).2.1 _ _
    have hs3_lb : 126 / 635 ≤ adaNAGSimpleS f g x₀ s₀ 3 := by
      have := adaNAGSimple_stepsize_lowerbound_L_smooth (ceFun_props hd hd1).1
        (ceFun_props hd hd1).2.1 zero_lt_one (x₀ := x₀) (x₀Tilde := x₀Tilde)
        (by rw [hL₀]; norm_num) (by rw [hL₀, div_one]) (by omega : 1 ≤ 3)
      rw [adaNAGSimpleConstTight_def, alphaSimple_succ] at this
      norm_num at this
      rw [show (251 / 250 : ℝ) = 1 + 2 * (1 / 500) by norm_num] at this
      dsimp only [f, g, x₀, s₀, d] at this ⊢
      exact this
    have hs3_ub : adaNAGSimpleS f g x₀ s₀ 3 ≤ 126 / 635 := by
      rw [adaNAGSimpleS_succ_succ, hs2]
      exact (adaMinInv_le_left _ _ _).trans_eq (by norm_num [alphaSimple_succ])
    exact le_antisymm hs3_ub hs3_lb
  have hx3 : adaNAGSimpleX f g x₀ s₀ 3 = 1326836431 / 1326261000 := by
    rw [adaNAGSimpleX_succ, adaNAGSimpleY_def, adaNAGSimpleZ_succ, hx2, hz2, hs2,
      hg_ge1 _ (by norm_num)]
    dsimp [d]; norm_num [alphaSimple_succ, thetaSimple_eq]
  have hz3 : adaNAGSimpleZ f g x₀ s₀ 3 = 7077643547 / 7073392000 := by
    rw [adaNAGSimpleZ_succ, hx2, hz2, hs2, hg_ge1 _ (by norm_num)]
    dsimp [d]; norm_num [alphaSimple_succ, thetaSimple_eq]
  have hx4 : adaNAGSimpleX f g x₀ s₀ 4 = 17965742757537 / 17966415680000 := by
    rw [adaNAGSimpleX_succ, adaNAGSimpleY_def, adaNAGSimpleZ_succ, hx3, hz3, hs3,
      hg_ge1 _ (by norm_num)]
    dsimp [d]; norm_num [alphaSimple_succ, thetaSimple_eq]
  have hz4 : adaNAGSimpleZ f g x₀ s₀ 4 = 179663686873 / 179664156800 := by
    rw [adaNAGSimpleZ_succ, hx3, hz3, hs3, hg_ge1 _ (by norm_num)]
    dsimp [d]; norm_num [alphaSimple_succ, thetaSimple_eq]
  exact ⟨hL₀, hs2, hx4, hz4⟩

private theorem ce_stepsize_eq {k : ℕ} (hk : 2 ≤ k) :
    let d : ℝ := 1 / 500
    adaNAGSimpleS (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 k =
      (9 / 127 : ℝ) / alphaSimple k := by
  intro d
  have hd : 0 < d := by norm_num [d]
  have hd1 : d ≤ 1 := by norm_num [d]
  obtain ⟨hconv, hsmooth, _⟩ := ceFun_props hd hd1
  obtain ⟨hL₀, hs2, _, _⟩ := ce_init_and_steps
  have hlb : (9 / 127 : ℝ) / alphaSimple k ≤
      adaNAGSimpleS (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 k := by
    simpa [adaNAGSimpleConstTight_def, hL₀] using
      adaNAGSimple_stepsize_lowerbound_L_smooth hconv hsmooth zero_lt_one (x₀ := 1 + 2 * d)
        (x₀Tilde := 1) (by rw [hL₀]; norm_num) (by rw [hL₀, div_one]) (by omega : 1 ≤ k)
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  have hub : ∀ m : ℕ, adaNAGSimpleS (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (m + 2) ≤
      (9 / 127 : ℝ) / alphaSimple (m + 2) := fun m ↦ by
    induction m with
    | zero => rw [hs2, alphaSimple_succ]; norm_num
    | succ m ih =>
      rw [show m + 1 + 2 = (m + 1) + 2 by omega, adaNAGSimpleS_succ_succ]
      refine (adaMinInv_le_left _ _ _).trans ?_
      have ha2 : alphaSimple (m + 2) ≠ 0 := (alphaSimple_pos (m + 2)).ne'
      have hmul := mul_le_mul_of_nonneg_left ih
        (div_nonneg (alphaSimple_pos (m + 2)).le (alphaSimple_pos (m + 3)).le)
      refine hmul.trans_eq ?_
      rw [show m + 1 + 2 = m + 3 by omega]
      calc
        alphaSimple (m + 2) / alphaSimple (m + 3) * ((9 / 127 : ℝ) / alphaSimple (m + 2))
            = (alphaSimple (m + 2) / alphaSimple (m + 2)) *
                ((9 / 127 : ℝ) / alphaSimple (m + 3)) := by ring
        _ = (9 / 127 : ℝ) / alphaSimple (m + 3) := by rw [div_self ha2, one_mul]
  exact le_antisymm (hub n) hlb

private theorem ce_le_one (n : ℕ) :
    let d : ℝ := 1 / 500
    adaNAGSimpleX (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (n + 4) ≤ 1 ∧
      adaNAGSimpleZ (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (n + 4) ≤ 1 := by
  intro d
  obtain ⟨_, _, hx4, hz4⟩ := ce_init_and_steps
  induction n with
  | zero => rw [hx4, hz4]; constructor <;> norm_num
  | succ n ih =>
    have hg_nn : 0 ≤ ceGrad d (adaNAGSimpleX (ceFun d) (ceGrad d) (1 + 2 * d)
        adaNAGSimpleR0 (n + 4)) := (ceGrad_bounds (by norm_num [d]) ih.1).1
    have hs_pos : 0 < adaNAGSimpleS (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (n + 4) := by
      rw [ce_stepsize_eq (by omega)]; exact div_pos (by norm_num) (alphaSimple_pos (n + 4))
    have ha_pos := alphaSimple_pos (n + 4); have hth2 := thetaSimple_pos (n + 4 + 2)
    have hz_le : adaNAGSimpleZ (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (n + 5) ≤ 1 := by
      rw [show n + 5 = (n + 4) + 1 by omega, adaNAGSimpleZ_succ]; simp only [smul_eq_mul]
      nlinarith [ih.2, mul_nonneg (mul_pos (mul_pos hs_pos ha_pos) hth2).le hg_nn]
    have hy_le : adaNAGSimpleY (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (n + 4) ≤ 1 := by
      rw [adaNAGSimpleY_def]; simp only [smul_eq_mul]
      nlinarith [ih.1, mul_nonneg hs_pos.le hg_nn]
    have hinv_pos : 0 < 1 / thetaSimple (n + 4 + 3) :=
      one_div_pos.mpr (thetaSimple_pos (n + 4 + 3))
    have hinv_lt : 1 / thetaSimple (n + 4 + 3) < 1 :=
      (div_lt_one (thetaSimple_pos (n + 4 + 3))).mpr (one_lt_thetaSimple_of_pos (by omega))
    refine ⟨?_, hz_le⟩
    rw [show n + 5 = (n + 4) + 1 by omega, adaNAGSimpleX_succ]; simp only [smul_eq_mul]
    have h1 := mul_le_mul_of_nonneg_left hy_le (by linarith : 0 ≤ 1 - 1 / thetaSimple (n + 4 + 3))
    have h2 := mul_le_mul_of_nonneg_left hz_le hinv_pos.le
    linarith

private theorem ce_lb_ind (n : ℕ) :
    let d : ℝ := 1 / 500
    1 - ((9 / 1016 : ℝ) * ((n : ℝ) + 4) ^ 2 + (1 / 5 : ℝ) * ((n : ℝ) + 4) + 1) * d ≤
        adaNAGSimpleX (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (n + 4) ∧
      1 - (9 / 508 : ℝ) * ((n : ℝ) + 8) ^ 2 * d ≤
        adaNAGSimpleZ (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (n + 4) := by
  intro d
  obtain ⟨_, _, hx4, hz4⟩ := ce_init_and_steps
  induction n with
  | zero => rw [hx4, hz4]; dsimp [d]; norm_num
  | succ n ih =>
    have hg_le : ceGrad d (adaNAGSimpleX (ceFun d) (ceGrad d) (1 + 2 * d)
        adaNAGSimpleR0 (n + 4)) ≤ d := (ceGrad_bounds (by norm_num [d]) (ce_le_one n).1).2
    have hs_m : adaNAGSimpleS (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (n + 4) =
        (9 / 127 : ℝ) / alphaSimple (n + 4) := ce_stepsize_eq (by omega)
    have hsm_pos : 0 < adaNAGSimpleS (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (n + 4) := by
      rw [hs_m]; exact div_pos (by norm_num) (alphaSimple_pos (n + 4))
    have hsat : adaNAGSimpleS (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (n + 4) *
        alphaSimple (n + 4) * thetaSimple (n + 4 + 2) = (9 / 254 : ℝ) * ((n : ℝ) + 8) := by
      rw [hs_m, div_mul_cancel₀ _ (alphaSimple_pos (n + 4)).ne', thetaSimple_eq]; push_cast; ring
    have hz_next : 1 - (9 / 508 : ℝ) * (((n : ℝ) + 1) + 8) ^ 2 * d ≤
        adaNAGSimpleZ (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (n + 5) := by
      rw [show n + 5 = (n + 4) + 1 by omega, adaNAGSimpleZ_succ, hsat]
      simp only [smul_eq_mul]
      have hn_nn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      have hstep_g := mul_le_mul_of_nonneg_left hg_le
        (by positivity : (0 : ℝ) ≤ (9 / 254 : ℝ) * ((n : ℝ) + 8))
      have hpoly : (9 / 508 : ℝ) * ((n : ℝ) + 8) ^ 2 * d + (9 / 254 : ℝ) * ((n : ℝ) + 8) * d ≤
          (9 / 508 : ℝ) * (((n : ℝ) + 1) + 8) ^ 2 * d := by
        dsimp [d]; nlinarith
      linarith only [ih.2, hstep_g, hpoly]
    refine ⟨?_, by push_cast; exact hz_next⟩
    rw [show n + 5 = (n + 4) + 1 by omega, adaNAGSimpleX_succ, adaNAGSimpleY_def]
    have hs_r : adaNAGSimpleS (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (n + 4) =
        (18 / 127 : ℝ) * ((n : ℝ) + 8) / ((n : ℝ) + 6) := by
      rw [hs_m, show n + 4 = (n + 3) + 1 by omega, alphaSimple_succ]; push_cast
      have h3 : (n : ℝ) + 3 + 3 ≠ 0 := by positivity
      field_simp [h3]; ring
    have hth3 : thetaSimple (n + 4 + 3) = ((n : ℝ) + 9) / 2 := by
      rw [thetaSimple_eq]; push_cast; ring
    simp only [smul_eq_mul]
    have hth3_pos : 0 < ((n : ℝ) + 9) / 2 := by positivity
    have hth3_ge : (1 : ℝ) ≤ ((n : ℝ) + 9) / 2 := by
      linarith [(Nat.cast_nonneg n : (0 : ℝ) ≤ n)]
    have hcoef1 : 0 ≤ 1 - 1 / thetaSimple (n + 4 + 3) := by
      rw [hth3]; exact sub_nonneg.mpr ((div_le_one hth3_pos).mpr hth3_ge)
    have hcoef2 : 0 ≤ 1 / thetaSimple (n + 4 + 3) := by rw [hth3]; positivity
    have hmul_g := mul_le_mul_of_nonneg_left hg_le hsm_pos.le
    have hy_lb : 1 - ((9 / 1016 : ℝ) * ((n : ℝ) + 4) ^ 2 +
        (1 / 5 : ℝ) * ((n : ℝ) + 4) + 1) * d -
        adaNAGSimpleS (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (n + 4) * d ≤
        adaNAGSimpleX (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (n + 4) -
          adaNAGSimpleS (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (n + 4) *
            ceGrad d (adaNAGSimpleX (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (n + 4)) := by
      exact sub_le_sub ih.1 hmul_g
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hy_lb hcoef1)
      (mul_le_mul_of_nonneg_left hz_next hcoef2)
    refine le_trans ?_ hcomb
    rw [hs_r, hth3]; push_cast
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hden1 : (n : ℝ) + 6 ≠ 0 := by positivity
    have hden2 : (n : ℝ) + 9 ≠ 0 := by positivity
    have hdiff : ((1 - 1 / (((n : ℝ) + 9) / 2)) *
        (1 - ((9 / 1016) * ((n : ℝ) + 4) ^ 2 + (1 / 5) * ((n : ℝ) + 4) + 1) * d -
          (18 / 127) * ((n : ℝ) + 8) / ((n : ℝ) + 6) * d) +
        (1 / (((n : ℝ) + 9) / 2)) * (1 - (9 / 508) * (((n : ℝ) + 1) + 8) ^ 2 * d)) -
      (1 - ((9 / 1016) * ((n : ℝ) + 1 + 4) ^ 2 + (1 / 5) * ((n : ℝ) + 1 + 4) + 1) * d) =
      d * (3 * (341 * (n : ℝ) ^ 2 + 5865 * (n : ℝ) + 22434)) /
        (5080 * ((n : ℝ) + 6) * ((n : ℝ) + 9)) := by field_simp [hden1, hden2]; ring
    have hpos_diff : 0 ≤ d * (3 * (341 * (n : ℝ) ^ 2 + 5865 * (n : ℝ) + 22434)) /
        (5080 * ((n : ℝ) + 6) * ((n : ℝ) + 9)) := by dsimp [d]; positivity
    linarith only [hdiff, hpos_diff]

/-- **Counterexample to the unrelaxed constant `24` in Proposition B.1 (`thm:main_simple`)**:
On the `1`-smooth convex function `f(x) = cePhi (1 / 500) x + cePsi x` over `ℝ` (minimized at
`x_* = 0` with `f(0) = 0`), initialized at `x₀ = 251 / 250` and `x₀Tilde = 1` (`L₀ = 1`,
`s₀ = 635 / 1888`), Simple AdaNAG hits the `k = 1 → k = 2` step-size bottleneck
`s₂ = 27 / 127 < 15 / 59` and violates `f(x_150) - f(0) ≤ 24 * 1 / ((150 + 3) * (150 + 5)) * R`.
-/
theorem adaNAGSimple_main_simple_counterexample_subopt :
    ∃ (f g : ℝ → ℝ) (x₀ x₀Tilde xStar : ℝ),
      ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 f g ∧ IsMinOn f univ xStar ∧
        initialGuessL0 g x₀ x₀Tilde = 1 ∧
        24 * (1 : ℝ) / ((((150 : ℕ) : ℝ) + 3) * (((150 : ℕ) : ℝ) + 5)) *
          adaNAGSimpleR g x₀ (initialGuessL0 g x₀ x₀Tilde) 1 xStar <
        f (adaNAGSimpleX f g x₀ (adaNAGSimpleR0 / initialGuessL0 g x₀ x₀Tilde) 150) -
          f xStar := by
  let d : ℝ := 1 / 500
  obtain ⟨hconv, hsmooth, hmin⟩ := ceFun_props (by norm_num [d] : 0 < d) (by norm_num [d])
  obtain ⟨hL₀, _, _, _⟩ := ce_init_and_steps
  refine ⟨ceFun d, ceGrad d, 1 + 2 * d, 1, 0, hconv, hsmooth, hmin, hL₀, ?_⟩
  rw [hL₀, div_one]
  have hx150_lb := (ce_lb_ind 146).1
  norm_num [d] at hx150_lb
  have hf150_lb : d * adaNAGSimpleX (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 150 -
      d ^ 2 / 2 ≤ ceFun d (adaNAGSimpleX (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 150) :=
    ceFun_ge_linear (by norm_num [d]) (by dsimp [d]; linarith only [hx150_lb]) (ce_le_one 146).1
  have hf0 : ceFun d 0 = 0 := by simp [ceFun, cePhi, cePsi]
  have hR_val : adaNAGSimpleR (ceGrad d) (1 + 2 * d) 1 1 0 =
      (1 + 2 * d) ^ 2 - (3 / 20) * (3 * d) ^ 2 := by
    rw [adaNAGSimpleR_def]
    have hg0 : ceGrad d (1 + 2 * d) = 3 * d := by dsimp [ceGrad, cePhiG, cePsiG, d]; norm_num
    rw [hg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring
  rw [hR_val, hf0, sub_zero]; dsimp [d] at *; linarith only [hx150_lb, hf150_lb]

private def huberLit (x : ℝ) : ℝ :=
  if x ≤ -1 then -x - 1 / 2 else if x ≤ 1 then x ^ 2 / 2 else x - 1 / 2

private def huberLitG (x : ℝ) : ℝ :=
  if x ≤ -1 then -1 else if x ≤ 1 then x else 1

private theorem huberLit_sandwich (x y : ℝ) :
    0 ≤ huberLit y - huberLit x - huberLitG x * (y - x) ∧
      huberLit y - huberLit x - huberLitG x * (y - x) ≤ (y - x) ^ 2 / 2 := by
  dsimp [huberLit, huberLitG]
  split_ifs <;> constructor <;>
    nlinarith [sq_nonneg (x - y), sq_nonneg (x + 1), sq_nonneg (y + 1),
      sq_nonneg (x - 1), sq_nonneg (y - 1)]

private theorem huberLit_props :
    ConvexOn ℝ univ huberLit ∧ TauCeti.HasLipschitzGrad 1 huberLit huberLitG ∧
      IsMinOn huberLit univ 0 := by
  have hconv : ConvexOn ℝ univ huberLit :=
    TauCeti.convexOn_univ_of_forall_add_inner_le (g := huberLitG) fun x y ↦ by
      have h := (huberLit_sandwich x y).1; rw [RCLike.inner_apply, conj_trivial]; linarith
  have hderiv : ∀ x : ℝ, HasFDerivAt huberLit (innerSL ℝ (huberLitG x)) x := fun x ↦ by
    rw [hasFDerivAt_iff_isLittleO]
    refine Asymptotics.isLittleO_iff.mpr fun c hc ↦ ?_
    filter_upwards [Metric.ball_mem_nhds x hc] with y hy
    have hlo := (huberLit_sandwich x y).1; have hhi := (huberLit_sandwich x y).2
    have hdist : |y - x| < c := by simpa [Metric.mem_ball, Real.dist_eq] using hy
    have hinner : (innerSL ℝ (huberLitG x)) (y - x) = huberLitG x * (y - x) := by simp [mul_comm]
    rw [hinner, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hlo]
    have hsq : (y - x) ^ 2 = |y - x| * |y - x| := by rw [← sq, sq_abs]
    nlinarith [abs_nonneg (y - x)]
  have hlip : ∀ x y : ℝ, ‖huberLitG x - huberLitG y‖ ≤ 1 * ‖x - y‖ := fun x y ↦ by
    rw [one_mul, Real.norm_eq_abs, Real.norm_eq_abs]
    dsimp [huberLitG]
    split_ifs <;> rw [abs_le] <;> constructor <;>
      linarith [le_abs_self (x - y), neg_le_abs (x - y)]
  have hmin : IsMinOn huberLit univ 0 := fun x _ ↦ by
    have h0 : huberLit 0 = 0 := by simp [huberLit]
    have hnn : 0 ≤ huberLit x := by dsimp [huberLit]; split_ifs <;> nlinarith
    simpa [h0] using hnn
  exact ⟨hconv, TauCeti.hasLipschitzGrad_iff.mpr ⟨by norm_num, hderiv, hlip⟩, hmin⟩

/-- **Counterexample to literal `alg:AdaNAG-S` line 41 (`60 / 127` in `z₁`)**:
on the `1`-smooth convex Huber function `huberLit` over `ℝ` (`x₀ = -100`, `x₀Tilde = 1`,
`x_* = 0`, `L₀ = 2 / 101`, `s₀ = adaNAGSimpleR0 / L₀`), using the literal `60 / 127` coefficient
in `z₁` causes `V₀` to strictly exceed `V_{-1}` (refuting both Lyapunov non-increase and the
`k = -1` descent bound). -/
theorem adaNAGSimple_lit41_counterexample :
    ∃ (f g : ℝ → ℝ) (x₀ x₀Tilde xStar : ℝ),
      ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 f g ∧ IsMinOn f univ xStar ∧
        initialGuessL0 g x₀ x₀Tilde = 2 / 101 ∧
        let s₀ := adaNAGSimpleR0 / initialGuessL0 g x₀ x₀Tilde
        adaNAGSimpleVM1 g x₀ s₀ xStar < adaNAGSimpleLitV0 (60 / 127) f g x₀ s₀ xStar ∧
        adaNAGSimpleVM1 g x₀ s₀ xStar -
            (s₀ * alphaSimple 0 * thetaSimple 2 / (2 * 1)) * ‖g x₀‖ ^ 2 <
          adaNAGSimpleLitV0 (60 / 127) f g x₀ s₀ xStar := by
  obtain ⟨hconv, hsmooth, hmin⟩ := huberLit_props
  refine ⟨huberLit, huberLitG, -100, 1, 0, hconv, hsmooth, hmin, ?_, ?_⟩
  · rw [initialGuessL0_def]
    have hg1 : huberLitG (-100) = -1 := by simp [huberLitG]
    have hg2 : huberLitG 1 = 1 := by simp [huberLitG]
    rw [hg1, hg2]; norm_num
  · have hL₀ : initialGuessL0 huberLitG (-100) 1 = 2 / 101 := by
      rw [initialGuessL0_def]
      have hg1 : huberLitG (-100) = -1 := by simp [huberLitG]
      have hg2 : huberLitG 1 = 1 := by simp [huberLitG]
      rw [hg1, hg2]; norm_num
    set s₀ : ℝ := adaNAGSimpleR0 / initialGuessL0 huberLitG (-100) 1
    have hs₀_eq : s₀ = (635 / 1888 : ℝ) / (2 / 101) := by
      rw [show s₀ = adaNAGSimpleR0 / initialGuessL0 huberLitG (-100) 1 from rfl, hL₀,
        adaNAGSimpleR0_def]
    have hg_m100 : huberLitG (-100) = -1 := by simp [huberLitG]
    have hx1_lt : adaNAGSimpleLitX (60 / 127) huberLit huberLitG (-100) s₀ 1 ≤ -1 := by
      rw [adaNAGSimpleLitX_one, adaNAGSimpleLitZ_one, hg_m100, hs₀_eq]
      simp only [smul_eq_mul]; norm_num
    have hg_x1 :
        huberLitG (adaNAGSimpleLitX (60 / 127) huberLit huberLitG (-100) s₀ 1) = -1 := by
      dsimp [huberLitG]; split_ifs; rfl
    have hL1 : stepLipEst huberLit huberLitG (-100)
        (adaNAGSimpleLitX (60 / 127) huberLit huberLitG (-100) s₀ 1) = 0 :=
      stepLipEst_of_grad_eq (by rw [hg_m100, hg_x1])
    have hs1 :
        adaNAGSimpleLitS (60 / 127) huberLit huberLitG (-100) s₀ 1 = (320 / 381 : ℝ) * s₀ := by
      rw [adaNAGSimpleLitS_one, hL1, adaMinInv_zero]
    have hf0 : huberLit (-100) - huberLit 0 = 199 / 2 := by simp [huberLit]; norm_num
    have hz1 : adaNAGSimpleLitZ (60 / 127) huberLit huberLitG (-100) s₀ 1 - 0 =
        -100 + s₀ * (60 / 127) := by
      rw [adaNAGSimpleLitZ_one, hg_m100, smul_eq_mul]; ring
    have hVM1 : adaNAGSimpleVM1 huberLitG (-100) s₀ 0 <
        adaNAGSimpleLitV0 (60 / 127) huberLit huberLitG (-100) s₀ 0 := by
      rw [adaNAGSimpleVM1_def, adaNAGSimpleLitV0, hs1, hz1, hf0, hg_m100, adaNAGSimpleA_eq,
        adaNAGSimpleB_zero_eq, alphaSimpleTilde0_def, alphaSimple_zero, thetaSimple_eq, hs₀_eq]
      norm_num
    have hsub : 0 ≤ (s₀ * alphaSimple 0 * thetaSimple 2 / (2 * 1)) * ‖huberLitG (-100)‖ ^ 2 := by
      have ha0 := alphaSimple_pos 0; have hth2 := thetaSimple_pos 2
      have hs0_nn : 0 ≤ s₀ := by rw [hs₀_eq]; positivity
      positivity
    exact ⟨hVM1, by linarith⟩

private theorem ceFun_ge_linear_of_ge {d x : ℝ} (hd : 0 < d) (hdx : d ≤ x) :
    d * x - d ^ 2 / 2 ≤ ceFun d x := by
  dsimp [ceFun, cePhi, cePsi]; split_ifs <;> nlinarith

private theorem ce_lit55_init_steps :
    let d : ℝ := 1 / 500
    let f := ceFun d; let g := ceGrad d
    let x₀ : ℝ := 1 + 2 * d; let x₀Tilde : ℝ := 1; let s₀ := adaNAGSimpleR0
    initialGuessL0 g x₀ x₀Tilde = 1 ∧
      adaNAGSimpleLitX (120 / 127) f g x₀ s₀ 1 = 945913 / 944000 ∧
      adaNAGSimpleLitZ (120 / 127) f g x₀ s₀ 1 = 118247 / 118000 ∧
      adaNAGSimpleLitS (120 / 127) f g x₀ s₀ 1 = 50 / 177 ∧
      adaNAGSimpleLitX (120 / 127) f g x₀ s₀ 2 = 334512211 / 334176000 ∧
      adaNAGSimpleLitZ (120 / 127) f g x₀ s₀ 2 = 111530143 / 111392000 ∧
      adaNAGSimpleLitS (120 / 127) f g x₀ s₀ 2 = 1 / 10 := by
  intro d f g x₀ x₀Tilde s₀
  have hd : 0 < d := by norm_num [d]
  have hd1 : d ≤ 1 := by norm_num [d]
  have hg_ge1 : ∀ x : ℝ, 1 ≤ x → g x = d + (x - 1) := fun x hx ↦ by
    dsimp [g, ceGrad, cePhiG, cePsiG, d]; split_ifs <;> linarith
  have hL₀ : initialGuessL0 g x₀ x₀Tilde = 1 := by
    rw [initialGuessL0_def, hg_ge1 x₀ (by norm_num [x₀, d]), hg_ge1 x₀Tilde le_rfl]
    dsimp [x₀, x₀Tilde, d]; norm_num
  have hz1 : adaNAGSimpleLitZ (120 / 127) f g x₀ s₀ 1 = 118247 / 118000 := by
    rw [adaNAGSimpleLitZ_one, hg_ge1 x₀ (by norm_num [x₀, d])]
    dsimp [s₀, x₀, d]; norm_num [adaNAGSimpleR0_def]
  have hx1 : adaNAGSimpleLitX (120 / 127) f g x₀ s₀ 1 = 945913 / 944000 := by
    rw [adaNAGSimpleLitX_one, hz1, hg_ge1 x₀ (by norm_num [x₀, d])]
    dsimp [s₀, x₀, d]; norm_num [adaNAGSimpleR0_def]
  have hL1 : stepLipEst f g x₀ (adaNAGSimpleLitX (120 / 127) f g x₀ s₀ 1) = 1 := by
    rw [hx1]
    exact ceStepLip_ge_one hd hd1 (by norm_num [x₀, d]) (by norm_num) (by norm_num [x₀, d])
  have hs1 : adaNAGSimpleLitS (120 / 127) f g x₀ s₀ 1 = 50 / 177 := by
    rw [adaNAGSimpleLitS_one, hL1, adaMinInv_of_ne_zero one_ne_zero, div_one]
    dsimp [s₀]; rw [adaNAGSimpleR0_def]; norm_num
  have hz2 : adaNAGSimpleLitZ (120 / 127) f g x₀ s₀ 2 = 111530143 / 111392000 := by
    rw [adaNAGSimpleLitZ_succ_succ _ _ _ _ _ 0, hz1, hx1, hs1, hg_ge1 _ (by norm_num)]
    dsimp [d]; norm_num
  have hx2 : adaNAGSimpleLitX (120 / 127) f g x₀ s₀ 2 = 334512211 / 334176000 := by
    rw [adaNAGSimpleLitX_succ_succ _ _ _ _ _ 0, hx1, hs1, hz2, hg_ge1 _ (by norm_num)]
    dsimp [d]; norm_num
  have hL2 : stepLipEst f g (adaNAGSimpleLitX (120 / 127) f g x₀ s₀ 1)
      (adaNAGSimpleLitX (120 / 127) f g x₀ s₀ 2) = 1 := by
    rw [hx1, hx2]; exact ceStepLip_ge_one hd hd1 (by norm_num) (by norm_num) (by norm_num)
  have hs2 : adaNAGSimpleLitS (120 / 127) f g x₀ s₀ 2 = 1 / 10 := by
    rw [adaNAGSimpleLitS_succ_succ _ _ _ _ _ 0, hs1, hL2, adaMinInv_of_ne_zero one_ne_zero,
      div_one, adaNAGSimpleLitRatioS_def, adaNAGSimpleLitRatioL_def]
    norm_num
  exact ⟨hL₀, hx1, hz1, hs1, hx2, hz2, hs2⟩

private theorem ce_lit55_stepsize_eq {k : ℕ} (hk : 2 ≤ k) :
    let d : ℝ := 1 / 500
    adaNAGSimpleLitS (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 k =
      ((k : ℝ) + 2) / (20 * (k : ℝ)) := by
  intro d
  have hd : 0 < d := by norm_num [d]
  have hd1 : d ≤ 1 := by norm_num [d]
  obtain ⟨hconv, hsmooth, _⟩ := ceFun_props hd hd1
  obtain ⟨_, _, _, _, _, _, hs2⟩ := ce_lit55_init_steps
  obtain ⟨n, rfl⟩ := Nat.exists_eq_add_of_le' hk
  induction n with
  | zero => rw [hs2]; norm_num
  | succ m ih =>
    have hm : 2 ≤ m + 2 := by omega
    have ihm := ih hm
    rw [show m + 1 + 2 = (m + 1) + 2 by omega, adaNAGSimpleLitS_succ_succ]
    have hsm : adaNAGSimpleLitS (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0
        (m + 2) = ((m : ℝ) + 4) / (20 * ((m : ℝ) + 2)) := by
      rw [ihm]; push_cast; ring
    have hmul_eq : adaNAGSimpleLitRatioS (m + 2) *
        adaNAGSimpleLitS (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (m + 2) =
        ((m : ℝ) + 5) / (20 * ((m : ℝ) + 3)) := by
      rw [hsm, adaNAGSimpleLitRatioS_def]; push_cast
      have h1 : (m : ℝ) + 2 ≠ 0 := by positivity
      have h2 : (m : ℝ) + 4 ≠ 0 := by positivity
      field_simp [h1, h2]; ring
    have hcmp : ((m : ℝ) + 5) / (20 * ((m : ℝ) + 3)) ≤ adaNAGSimpleLitRatioL (m + 2) := by
      rw [adaNAGSimpleLitRatioL_def]; push_cast
      have hm_nn : (0 : ℝ) ≤ m := Nat.cast_nonneg m
      have hden1 : 0 < 20 * ((m : ℝ) + 3) := by positivity
      have hden2 : 0 < 3 * ((m : ℝ) + 2) ^ 3 + 13 * ((m : ℝ) + 2) ^ 2 +
          16 * ((m : ℝ) + 2) + 8 := by positivity
      rw [div_le_div_iff₀ hden1 hden2]
      nlinarith [sq_nonneg (m : ℝ)]
    have hL_nn : 0 ≤ stepLipEst (ceFun d) (ceGrad d)
        (adaNAGSimpleLitX (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (m + 2))
        (adaNAGSimpleLitX (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (m + 3)) :=
      stepLipEst_nonneg hconv hsmooth.hasFDerivAt _ _
    have hL_le : stepLipEst (ceFun d) (ceGrad d)
        (adaNAGSimpleLitX (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (m + 2))
        (adaNAGSimpleLitX (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d)
          adaNAGSimpleR0 (m + 3)) ≤ 1 :=
      stepLipEst_le_of_hasLipschitzGrad zero_lt_one hconv hsmooth _ _
    have htarget : adaMinInv (adaNAGSimpleLitRatioS (m + 2) *
          adaNAGSimpleLitS (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (m + 2))
        (adaNAGSimpleLitRatioL (m + 2))
        (stepLipEst (ceFun d) (ceGrad d)
          (adaNAGSimpleLitX (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (m + 2))
          (adaNAGSimpleLitX (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0
            (m + 3))) = ((m : ℝ) + 5) / (20 * ((m : ℝ) + 3)) := by
      set Lval := stepLipEst (ceFun d) (ceGrad d)
        (adaNAGSimpleLitX (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (m + 2))
        (adaNAGSimpleLitX (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (m + 3))
      by_cases hL0 : Lval = 0
      · rw [hL0, adaMinInv_zero, hmul_eq]
      · have hL_pos : 0 < Lval := lt_of_le_of_ne hL_nn (Ne.symm hL0)
        rw [adaMinInv_of_ne_zero hL0, hmul_eq]
        have hrl_nn : 0 ≤ adaNAGSimpleLitRatioL (m + 2) := by
          rw [adaNAGSimpleLitRatioL_def]; positivity
        have hdiv : adaNAGSimpleLitRatioL (m + 2) ≤ adaNAGSimpleLitRatioL (m + 2) / Lval :=
          le_div_self hrl_nn hL_pos hL_le
        exact min_eq_left (hcmp.trans hdiv)
    refine htarget.trans ?_
    push_cast; ring

private theorem ce_lit55_step7 :
    let d : ℝ := 1 / 500
    adaNAGSimpleLitX (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 7 =
        1604025825607913 / 1604044800000000 ∧
      adaNAGSimpleLitZ (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 7 =
        25659083021629517 / 25664716800000000 := by
  intro d
  let f := ceFun d; let g := ceGrad d; let x₀ : ℝ := 1 + 2 * d; let s₀ := adaNAGSimpleR0
  have hg_ge1 : ∀ x : ℝ, 1 ≤ x → g x = d + (x - 1) := fun x hx ↦ by
    dsimp [g, ceGrad, cePhiG, cePsiG, d]; split_ifs <;> linarith
  obtain ⟨_, _, _, _, hx2, hz2, hs2⟩ := ce_lit55_init_steps
  have hs3 : adaNAGSimpleLitS (120 / 127) f g x₀ s₀ 3 = 1 / 12 := by
    rw [ce_lit55_stepsize_eq (by omega)]; norm_num
  have hs4 : adaNAGSimpleLitS (120 / 127) f g x₀ s₀ 4 = 3 / 40 := by
    rw [ce_lit55_stepsize_eq (by omega)]; norm_num
  have hs5 : adaNAGSimpleLitS (120 / 127) f g x₀ s₀ 5 = 7 / 100 := by
    rw [ce_lit55_stepsize_eq (by omega)]; norm_num
  have hs6 : adaNAGSimpleLitS (120 / 127) f g x₀ s₀ 6 = 1 / 15 := by
    rw [ce_lit55_stepsize_eq (by omega)]; norm_num
  have hz3 : adaNAGSimpleLitZ (120 / 127) f g x₀ s₀ 3 = 3344899727 / 3341760000 := by
    rw [adaNAGSimpleLitZ_succ_succ _ _ _ _ _ 1, hz2, hx2, hs2, hg_ge1 _ (by norm_num)]
    dsimp [d]; norm_num
  have hx3 : adaNAGSimpleLitX (120 / 127) f g x₀ s₀ 3 = 3344341027 / 3341760000 := by
    rw [adaNAGSimpleLitX_succ_succ _ _ _ _ _ 1, hx2, hs2, hz3, hg_ge1 _ (by norm_num)]
    dsimp [d]; norm_num
  have hz4 : adaNAGSimpleLitZ (120 / 127) f g x₀ s₀ 4 = 160508864161 / 160404480000 := by
    rw [adaNAGSimpleLitZ_succ_succ _ _ _ _ _ 2, hz3, hx3, hs3, hg_ge1 _ (by norm_num)]
    dsimp [d]; norm_num
  have hx4 : adaNAGSimpleLitX (120 / 127) f g x₀ s₀ 4 = 128396559497 / 128323584000 := by
    rw [adaNAGSimpleLitX_succ_succ _ _ _ _ _ 2, hx3, hs3, hz4, hg_ge1 _ (by norm_num)]
    dsimp [d]; norm_num
  have hz5 : adaNAGSimpleLitZ (120 / 127) f g x₀ s₀ 5 = 10269600702319 / 10265886720000 := by
    rw [adaNAGSimpleLitZ_succ_succ _ _ _ _ _ 3, hz4, hx4, hs4, hg_ge1 _ (by norm_num)]
    dsimp [d]; norm_num
  have hx5 : adaNAGSimpleLitX (120 / 127) f g x₀ s₀ 5 = 2567428626973 / 2566471680000 := by
    rw [adaNAGSimpleLitX_succ_succ _ _ _ _ _ 3, hx4, hs4, hz5, hg_ge1 _ (by norm_num)]
    dsimp [d]; norm_num
  have hz6 : adaNAGSimpleLitZ (120 / 127) f g x₀ s₀ 6 = 342220555201861 / 342196224000000 := by
    rw [adaNAGSimpleLitZ_succ_succ _ _ _ _ _ 4, hz5, hx5, hs5, hg_ge1 _ (by norm_num)]
    dsimp [d]; norm_num
  have hx6 : adaNAGSimpleLitX (120 / 127) f g x₀ s₀ 6 = 1711288467015029 / 1710981120000000 := by
    rw [adaNAGSimpleLitX_succ_succ _ _ _ _ _ 4, hx5, hs5, hz6, hg_ge1 _ (by norm_num)]
    dsimp [d]; norm_num
  have hz7 : adaNAGSimpleLitZ (120 / 127) f g x₀ s₀ 7 =
      25659083021629517 / 25664716800000000 := by
    rw [adaNAGSimpleLitZ_succ_succ _ _ _ _ _ 5, hz6, hx6, hs6, hg_ge1 _ (by norm_num)]
    dsimp [d]; norm_num
  have hx7 : adaNAGSimpleLitX (120 / 127) f g x₀ s₀ 7 =
      1604025825607913 / 1604044800000000 := by
    rw [adaNAGSimpleLitX_succ_succ _ _ _ _ _ 5, hx6, hs6, hz7, hg_ge1 _ (by norm_num)]
    dsimp [d]; norm_num
  exact ⟨hx7, hz7⟩

private theorem ce_lit55_le_one (n : ℕ) :
    let d : ℝ := 1 / 500
    adaNAGSimpleLitX (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (n + 7) ≤ 1 ∧
      adaNAGSimpleLitZ (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (n + 7) ≤ 1 := by
  intro d
  obtain ⟨hx7, hz7⟩ := ce_lit55_step7
  induction n with
  | zero => rw [hx7, hz7]; constructor <;> norm_num
  | succ n ih =>
    have hg_nn : 0 ≤ ceGrad d (adaNAGSimpleLitX (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d)
        adaNAGSimpleR0 (n + 7)) := (ceGrad_bounds (by norm_num [d]) ih.1).1
    have hs_eq : adaNAGSimpleLitS (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d)
        adaNAGSimpleR0 (n + 7) = ((n + 7 : ℝ) + 2) / (20 * (n + 7 : ℝ)) := by
      have h := ce_lit55_stepsize_eq (by omega : 2 ≤ n + 7)
      push_cast at h; exact h
    have hs_pos : 0 < adaNAGSimpleLitS (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d)
        adaNAGSimpleR0 (n + 7) := by
      rw [hs_eq]; positivity
    have hz_le : adaNAGSimpleLitZ (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d)
        adaNAGSimpleR0 (n + 8) ≤ 1 := by
      rw [show n + 8 = (n + 6) + 2 by omega, adaNAGSimpleLitZ_succ_succ]
      simp only [smul_eq_mul]
      have hfac : 0 ≤ (((((n + 6) + 1 : ℕ) : ℝ) + 2) / 4) *
          adaNAGSimpleLitS (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (n + 7) :=
        mul_nonneg (by positivity) hs_pos.le
      nlinarith [ih.2, mul_nonneg hfac hg_nn]
    have hy_le : adaNAGSimpleLitX (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d)
        adaNAGSimpleR0 (n + 7) -
        adaNAGSimpleLitS (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (n + 7) *
          ceGrad d (adaNAGSimpleLitX (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d)
            adaNAGSimpleR0 (n + 7)) ≤ 1 := by
      nlinarith [ih.1, mul_nonneg hs_pos.le hg_nn]
    refine ⟨?_, hz_le⟩
    rw [show n + 1 + 7 = (n + 6) + 2 by omega, adaNAGSimpleLitX_succ_succ]
    simp only [smul_eq_mul]
    have hw1 : 0 ≤ ((((n + 6) + 1 : ℕ) : ℝ) + 3) / ((((n + 6) + 1 : ℕ) : ℝ) + 5) := by
      positivity
    have hw2 : 0 ≤ (2 : ℝ) / ((((n + 6) + 1 : ℕ) : ℝ) + 5) := by positivity
    have hsum : ((((n + 6) + 1 : ℕ) : ℝ) + 3) / ((((n + 6) + 1 : ℕ) : ℝ) + 5) +
        2 / ((((n + 6) + 1 : ℕ) : ℝ) + 5) = 1 := by
      have hden : ((((n + 6) + 1 : ℕ) : ℝ) + 5) ≠ 0 := by positivity
      field_simp [hden]; ring
    have h1 := mul_le_mul_of_nonneg_left hy_le hw1
    have h2 := mul_le_mul_of_nonneg_left hz_le hw2
    linarith

private theorem ce_lit55_lb_ind (n : ℕ) :
    let d : ℝ := 1 / 500
    1 - ((1 / 320 : ℝ) * ((n : ℝ) + 7) ^ 2 + (1 / 5 : ℝ) * ((n : ℝ) + 7) + 1) * d ≤
        adaNAGSimpleLitX (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (n + 7) ∧
      1 - (1 / 160 : ℝ) * ((n : ℝ) + 12) ^ 2 * d ≤
        adaNAGSimpleLitZ (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (n + 7) := by
  intro d
  obtain ⟨hx7, hz7⟩ := ce_lit55_step7
  induction n with
  | zero => rw [hx7, hz7]; dsimp [d]; norm_num
  | succ n ih =>
    have hg_le : ceGrad d (adaNAGSimpleLitX (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d)
        adaNAGSimpleR0 (n + 7)) ≤ d :=
      (ceGrad_bounds (by norm_num [d]) (ce_lit55_le_one n).1).2
    have hs_eq : adaNAGSimpleLitS (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d)
        adaNAGSimpleR0 (n + 7) = ((n : ℝ) + 9) / (20 * ((n : ℝ) + 7)) := by
      have h := ce_lit55_stepsize_eq (by omega : 2 ≤ n + 7)
      push_cast at h; refine h.trans (by ring)
    have hs_pos : 0 < adaNAGSimpleLitS (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d)
        adaNAGSimpleR0 (n + 7) := by
      rw [hs_eq]; positivity
    have hz_coef : (((((n + 6) + 1 : ℕ) : ℝ) + 2) / 4) *
        adaNAGSimpleLitS (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (n + 7) =
        ((n : ℝ) + 9) ^ 2 / (80 * ((n : ℝ) + 7)) := by
      rw [hs_eq]; push_cast
      have h7 : (n : ℝ) + 7 ≠ 0 := by positivity
      field_simp [h7]; ring
    have hz_coef_le : ((n : ℝ) + 9) ^ 2 / (80 * ((n : ℝ) + 7)) ≤ ((n : ℝ) + 12) / 80 := by
      rw [div_le_div_iff₀ (by positivity) (by positivity)]
      have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
      nlinarith
    have hz_next : 1 - (1 / 160 : ℝ) * (((n : ℝ) + 1) + 12) ^ 2 * d ≤
        adaNAGSimpleLitZ (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (n + 8) := by
      rw [show n + 8 = (n + 6) + 2 by omega, adaNAGSimpleLitZ_succ_succ]
      simp only [smul_eq_mul]; rw [hz_coef]
      have hstep_g := mul_le_mul_of_nonneg_left hg_le
        (by positivity : 0 ≤ ((n : ℝ) + 9) ^ 2 / (80 * ((n : ℝ) + 7)))
      have hstep_c := mul_le_mul_of_nonneg_right hz_coef_le (by norm_num [d] : 0 ≤ d)
      have hpoly : (1 / 160 : ℝ) * ((n : ℝ) + 12) ^ 2 * d + (((n : ℝ) + 12) / 80) * d ≤
          (1 / 160 : ℝ) * (((n : ℝ) + 1) + 12) ^ 2 * d := by
        have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
        dsimp [d]; nlinarith
      linarith only [ih.2, hstep_g, hstep_c, hpoly]
    refine ⟨?_, by push_cast; exact hz_next⟩
    rw [show n + 1 + 7 = (n + 6) + 2 by omega, adaNAGSimpleLitX_succ_succ]
    simp only [smul_eq_mul]
    have hmul_g := mul_le_mul_of_nonneg_left hg_le hs_pos.le
    have hy_lb : 1 - ((1 / 320 : ℝ) * ((n : ℝ) + 7) ^ 2 + (1 / 5 : ℝ) * ((n : ℝ) + 7) + 1) * d -
        (((n : ℝ) + 9) / (20 * ((n : ℝ) + 7))) * d ≤
        adaNAGSimpleLitX (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (n + 7) -
          adaNAGSimpleLitS (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d) adaNAGSimpleR0 (n + 7) *
            ceGrad d (adaNAGSimpleLitX (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d)
              adaNAGSimpleR0 (n + 7)) := by
      rw [← hs_eq]; exact sub_le_sub ih.1 hmul_g
    have hw1 : ((((n + 6) + 1 : ℕ) : ℝ) + 3) / ((((n + 6) + 1 : ℕ) : ℝ) + 5) =
        ((n : ℝ) + 10) / ((n : ℝ) + 12) := by push_cast; ring
    have hw2 : (2 : ℝ) / ((((n + 6) + 1 : ℕ) : ℝ) + 5) = 2 / ((n : ℝ) + 12) := by
      push_cast; ring
    rw [hw1, hw2]
    have hcoef1 : 0 ≤ ((n : ℝ) + 10) / ((n : ℝ) + 12) := by positivity
    have hcoef2 : 0 ≤ (2 : ℝ) / ((n : ℝ) + 12) := by positivity
    have hcomb := add_le_add (mul_le_mul_of_nonneg_left hy_lb hcoef1)
      (mul_le_mul_of_nonneg_left hz_next hcoef2)
    refine le_trans ?_ hcomb
    push_cast
    have hn : (0 : ℝ) ≤ n := Nat.cast_nonneg n
    have hden1 : (n : ℝ) + 7 ≠ 0 := by positivity
    have hden2 : (n : ℝ) + 12 ≠ 0 := by positivity
    have hdiff : ((n + 10) / (n + 12) *
          (1 - ((1 / 320 : ℝ) * (n + 7) ^ 2 + (1 / 5) * (n + 7) + 1) * d -
            (n + 9) / (20 * (n + 7)) * d) +
        2 / (n + 12) * (1 - (1 / 160 : ℝ) * (n + 1 + 12) ^ 2 * d)) -
      (1 - ((1 / 320 : ℝ) * (n + 1 + 7) ^ 2 + (1 / 5) * (n + 1 + 7) + 1) * d) =
      d * (139 * (n : ℝ) ^ 2 + 2687 * (n : ℝ) + 11902) /
        (320 * ((n : ℝ) + 7) * ((n : ℝ) + 12)) := by
      field_simp [hden1, hden2]; ring
    have hpos_diff : 0 ≤ d * (139 * (n : ℝ) ^ 2 + 2687 * (n : ℝ) + 11902) /
        (320 * ((n : ℝ) + 7) * ((n : ℝ) + 12)) := by dsimp [d]; positivity
    linarith only [hdiff, hpos_diff]

/-- **Counterexample to literal `alg:AdaNAG-S` line 55 (`k ↦ k - 2` rational step sizes)**:
even with lines 40–41 fixed (`z1Factor = 120 / 127`), on `ceFun (1 / 500)` over `ℝ`
(`x₀ = 251 / 250`, `x₀Tilde = 1`, `x_* = 0`, `L₀ = L = 1`, `s₀ = 635 / 1888`), the literal
line 55 step-size rule violates `thm:main_simple` at `k = 150` under **both** the literal
constant `24` and the repaired constant `57 / 2` (`28.5`). -/
theorem adaNAGSimple_lit55_counterexample :
    ∃ (f g : ℝ → ℝ) (x₀ x₀Tilde xStar : ℝ),
      ConvexOn ℝ univ f ∧ TauCeti.HasLipschitzGrad 1 f g ∧ IsMinOn f univ xStar ∧
        initialGuessL0 g x₀ x₀Tilde = 1 ∧
        let s₀ := adaNAGSimpleR0 / initialGuessL0 g x₀ x₀Tilde
        let x150 := adaNAGSimpleLitX (120 / 127) f g x₀ s₀ 150
        let R := adaNAGSimpleR g x₀ (initialGuessL0 g x₀ x₀Tilde) 1 xStar
        24 * (1 : ℝ) / ((((150 : ℕ) : ℝ) + 3) * (((150 : ℕ) : ℝ) + 5)) * R < f x150 - f xStar ∧
        (57 / 2 : ℝ) * (1 : ℝ) / ((((150 : ℕ) : ℝ) + 3) * (((150 : ℕ) : ℝ) + 5)) * R <
          f x150 - f xStar := by
  let d : ℝ := 1 / 500
  obtain ⟨hconv, hsmooth, hmin⟩ := ceFun_props (by norm_num [d] : 0 < d) (by norm_num [d])
  obtain ⟨hL₀, _, _, _, _, _, _⟩ := ce_lit55_init_steps
  refine ⟨ceFun d, ceGrad d, 1 + 2 * d, 1, 0, hconv, hsmooth, hmin, hL₀, ?_⟩
  dsimp only
  rw [hL₀, div_one]
  have hx150_lb := (ce_lit55_lb_ind 143).1
  norm_num [d] at hx150_lb
  have hf150_lb : d * adaNAGSimpleLitX (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d)
        adaNAGSimpleR0 150 - d ^ 2 / 2 ≤
      ceFun d (adaNAGSimpleLitX (120 / 127) (ceFun d) (ceGrad d) (1 + 2 * d)
        adaNAGSimpleR0 150) :=
    ceFun_ge_linear_of_ge (by norm_num [d]) (by dsimp [d]; linarith only [hx150_lb])
  have hf0 : ceFun d 0 = 0 := by simp [ceFun, cePhi, cePsi]
  have hR_val : adaNAGSimpleR (ceGrad d) (1 + 2 * d) 1 1 0 =
      (1 + 2 * d) ^ 2 - (3 / 20) * (3 * d) ^ 2 := by
    rw [adaNAGSimpleR_def]
    have hg0 : ceGrad d (1 + 2 * d) = 3 * d := by dsimp [ceGrad, cePhiG, cePsiG, d]; norm_num
    rw [hg0, sub_zero, Real.norm_eq_abs, Real.norm_eq_abs, sq_abs, sq_abs]; ring
  rw [hR_val, hf0, sub_zero]; dsimp [d] at *
  constructor <;> linarith only [hx150_lb, hf150_lb]

end Counterexample

end Papers.arxiv_2505_11670
