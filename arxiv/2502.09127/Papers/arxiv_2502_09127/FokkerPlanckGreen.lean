module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Suvam Pal, Leonardo Dagdug, Dibakar Ghosh,
   Denis Boyer, Arnab Pal, "Universal criterion for selective outcomes under stochastic
   resetting", arXiv:2502.09127 (v2), https://arxiv.org/abs/2502.09127, DOI:
   https://doi.org/10.1103/p3yc-kmt1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Calculus.Deriv.Basic
public import Mathlib.Analysis.SpecialFunctions.Sqrt
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
public import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
public import Mathlib.Data.Fintype.Card
public import Mathlib.MeasureTheory.Integral.Bochner.Set
public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic

import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Analysis.Calculus.Deriv.MeanValue
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Calculus.TangentCone.Real
import Mathlib.Analysis.PSeries
import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.ExpDecay
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring


/-!
# Fokker-Planck Exit Boundary Problem and Laplace-Space Green's Function

This module formalizes `ExitSide`, the eigenfunction series density `p₀(x, t)` (`Eq. (C1)`),
the Laplace-space Green's function `\widetilde{p}₀(x, s)` and derivative jump, and the boundary
flux Laplace transforms `Eq. (C2)` of Pal, Dagdug, Ghosh, Boyer, and Pal (`arXiv:2502.09127v2`).

All proofs use standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
-/

public section

noncomputable section

open MeasureTheory Set Filter
open scoped Topology

namespace Papers.arxiv_2502_09127


/-! ## 1. Exit Side Carrier -/

/-- Absorbing boundary side of one-dimensional diffusion on `[0, l]`: `left` at `x = 0` and
`right` at `x = l`. -/
inductive ExitSide : Type
  | left
  | right
  deriving DecidableEq

instance instFintypeExitSide : Fintype ExitSide where
  elems := {.left, .right}
  complete x := by cases x <;> simp

@[simp]
theorem card_exitSide : Fintype.card ExitSide = 2 := by
  change ({ExitSide.left, ExitSide.right} : Finset ExitSide).card = 2
  exact Finset.card_pair (by decide)

@[simp]
theorem exitSide_eq_left_or_right (σ : ExitSide) : σ = .left ∨ σ = .right := by
  cases σ <;> simp

/-! ## 2. Fokker-Planck Density and PDE Eq. (C1) -/

/-- Eigenfunction series for the Fokker-Planck probability density `p₀(x, t)` on `[0, l]` with
absorbing boundaries at `x = 0` and `x = l` and initial position `x₀`. -/
def fpDensity (D l x₀ x t : ℝ) : ℝ :=
  (2 / l) * ∑' n : ℕ, Real.sin ((n + 1 : ℝ) * Real.pi * x / l) *
    Real.sin ((n + 1 : ℝ) * Real.pi * x₀ / l) *
    Real.exp (-D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 * t)

theorem fpDensity_def :
    fpDensity = fun D l x₀ x t ↦ (2 / l) * ∑' n : ℕ, Real.sin ((n + 1 : ℝ) * Real.pi * x / l) *
      Real.sin ((n + 1 : ℝ) * Real.pi * x₀ / l) *
      Real.exp (-D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 * t) := by
  funext D l x₀ x t; rw [fpDensity]

@[simp]
theorem fpDensity_apply (D l x₀ x t : ℝ) :
    fpDensity D l x₀ x t = (2 / l) * ∑' n : ℕ, Real.sin ((n + 1 : ℝ) * Real.pi * x / l) *
      Real.sin ((n + 1 : ℝ) * Real.pi * x₀ / l) *
      Real.exp (-D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 * t) := by
  rw [fpDensity]

/-- Left absorbing boundary condition `p₀(0, t) = 0`. -/
theorem fpDensity_zero_left (D l x₀ t : ℝ) : fpDensity D l x₀ 0 t = 0 := by
  simp [fpDensity_apply]

/-- Right absorbing boundary condition `p₀(l, t) = 0` for `l ≠ 0`. -/
theorem fpDensity_zero_right (D : ℝ) {l : ℝ} (hl : l ≠ 0) (x₀ t : ℝ) :
    fpDensity D l x₀ l t = 0 := by
  have hsin : ∀ n : ℕ, Real.sin ((n + 1 : ℝ) * Real.pi * l / l) = 0 := fun n ↦ by
    rw [show (n + 1 : ℝ) * Real.pi * l / l = ((n + 1 : ℕ) : ℝ) * Real.pi by
      field_simp [hl]; push_cast; ring, Real.sin_nat_mul_pi]
  simp [fpDensity_apply, hsin]

private theorem summable_nat_add_one_pow_mul_exp (k : ℕ) {c : ℝ} (hc : 0 < c) :
    Summable (fun n : ℕ ↦ (n + 1 : ℝ) ^ k * Real.exp (-c * (n + 1 : ℝ) ^ 2)) := by
  have hbase : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
    simpa [Nat.cast_add, Nat.cast_one] using
      (summable_nat_add_iff 1).2 ((Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num))
  refine Summable.of_nonneg_of_le (fun _ ↦ by positivity) (fun n ↦ ?_)
    (hbase.mul_left (((k + 1).factorial : ℝ) / c ^ (k + 1)))
  have hN : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith [Nat.cast_nonneg (α := ℝ) n]
  have hy : 0 < c * ((n : ℝ) + 1) ^ 2 := by positivity
  have hexp_neg : Real.exp (-c * ((n : ℝ) + 1) ^ 2) ≤
      ((k + 1).factorial : ℝ) / (c * ((n : ℝ) + 1) ^ 2) ^ (k + 1) := by
    rw [show -c * ((n : ℝ) + 1) ^ 2 = -(c * ((n : ℝ) + 1) ^ 2) by ring, Real.exp_neg,
      inv_le_iff_one_le_mul₀ (Real.exp_pos _)]
    have hfac : (0 : ℝ) < ((k + 1).factorial : ℝ) := by positivity
    have hexp := Real.pow_div_factorial_le_exp (c * ((n : ℝ) + 1) ^ 2) hy.le (k + 1)
    calc (1 : ℝ) = (((k + 1).factorial : ℝ) / (c * ((n : ℝ) + 1) ^ 2) ^ (k + 1)) *
          ((c * ((n : ℝ) + 1) ^ 2) ^ (k + 1) / ((k + 1).factorial : ℝ)) := by
            field_simp [hy.ne', hfac.ne']
      _ ≤ (((k + 1).factorial : ℝ) / (c * ((n : ℝ) + 1) ^ 2) ^ (k + 1)) *
          Real.exp (c * ((n : ℝ) + 1) ^ 2) := by gcongr
  have hpow : ((n : ℝ) + 1) ^ 2 ≤ ((n : ℝ) + 1) ^ (k + 2) := pow_le_pow_right₀ hN (by omega)
  calc (n + 1 : ℝ) ^ k * Real.exp (-c * (n + 1 : ℝ) ^ 2)
      ≤ ((n : ℝ) + 1) ^ k * (((k + 1).factorial : ℝ) / (c * ((n : ℝ) + 1) ^ 2) ^ (k + 1)) := by
        gcongr
    _ = ((k + 1).factorial : ℝ) / c ^ (k + 1) * (1 / ((n : ℝ) + 1) ^ (k + 2)) := by
        rw [mul_pow, ← pow_mul, show 2 * (k + 1) = k + (k + 2) by omega, pow_add]
        field_simp [hc.ne', show (n : ℝ) + 1 ≠ 0 by linarith]; ring
    _ ≤ ((k + 1).factorial : ℝ) / c ^ (k + 1) * (1 / ((n : ℝ) + 1) ^ 2) := by gcongr

/-- Summability of the eigenfunction expansion of `fpDensity` for `D > 0`, `l > 0`, `t > 0`. -/
theorem fpDensity_summable {D l t : ℝ} (hD : 0 < D) (hl : 0 < l) (ht : 0 < t) (x₀ x : ℝ) :
    Summable (fun n : ℕ ↦ Real.sin ((n + 1 : ℝ) * Real.pi * x / l) *
      Real.sin ((n + 1 : ℝ) * Real.pi * x₀ / l) *
      Real.exp (-D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 * t)) := by
  have hc : 0 < D * (Real.pi / l) ^ 2 * t := by positivity
  refine (summable_nat_add_one_pow_mul_exp 0 hc).of_norm_bounded fun n ↦ ?_
  rw [Real.norm_eq_abs, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), pow_zero, one_mul,
    show -D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 * t =
      -(D * (Real.pi / l) ^ 2 * t) * (n + 1 : ℝ) ^ 2 by ring]
  calc |Real.sin ((n + 1 : ℝ) * Real.pi * x / l)| * |Real.sin ((n + 1 : ℝ) * Real.pi * x₀ / l)| *
        Real.exp (-(D * (Real.pi / l) ^ 2 * t) * (n + 1 : ℝ) ^ 2)
      ≤ 1 * 1 * Real.exp (-(D * (Real.pi / l) ^ 2 * t) * (n + 1 : ℝ) ^ 2) := by
        gcongr; exacts [Real.abs_sin_le_one _, Real.abs_sin_le_one _]
    _ = Real.exp (-(D * (Real.pi / l) ^ 2 * t) * (n + 1 : ℝ) ^ 2) := by ring

private lemma hasDerivAt_fpArg (l : ℝ) (n : ℕ) (y : ℝ) :
    HasDerivAt (fun z : ℝ ↦ (n + 1 : ℝ) * Real.pi * z / l) ((n + 1 : ℝ) * Real.pi / l) y := by
  convert ((hasDerivAt_id' y).const_mul ((n + 1 : ℝ) * Real.pi)).div_const l using 1; ring

/-- Time derivative of `fpDensity` via termwise differentiation. -/
theorem hasDerivAt_fpDensity_time {D l t : ℝ} (hD : 0 < D) (hl : 0 < l) (ht : 0 < t)
    (x₀ x : ℝ) :
    HasDerivAt (fpDensity D l x₀ x) ((2 / l) * ∑' n : ℕ, -D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 *
      (Real.sin ((n + 1 : ℝ) * Real.pi * x / l) * Real.sin ((n + 1 : ℝ) * Real.pi * x₀ / l) *
        Real.exp (-D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 * t))) t := by
  let g : ℕ → ℝ → ℝ := fun n s ↦ Real.sin ((n + 1 : ℝ) * Real.pi * x / l) *
    Real.sin ((n + 1 : ℝ) * Real.pi * x₀ / l) *
    Real.exp (-D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 * s)
  let c : ℝ := D * (Real.pi / l) ^ 2 * (t / 2)
  let u : ℕ → ℝ := fun n ↦
    (D * (Real.pi / l) ^ 2) * ((n + 1 : ℝ) ^ 2 * Real.exp (-c * (n + 1 : ℝ) ^ 2))
  have hu : Summable u := (summable_nat_add_one_pow_mul_exp 2 (by positivity)).mul_left _
  have hsum := hasDerivAt_tsum_of_isPreconnected hu isOpen_Ioi isPreconnected_Ioi
    (g := g) (g' := fun n s ↦ -D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 * g n s)
    (fun n τ _ ↦ by
      have hlin : HasDerivAt (fun s : ℝ ↦ -D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 * s)
          (-D * ((n + 1 : ℝ) * Real.pi / l) ^ 2) τ := by
        convert (hasDerivAt_id' τ).const_mul (-D * ((n + 1 : ℝ) * Real.pi / l) ^ 2) using 1; ring
      convert hlin.exp.const_mul (Real.sin ((n + 1 : ℝ) * Real.pi * x / l) *
        Real.sin ((n + 1 : ℝ) * Real.pi * x₀ / l)) using 1
      dsimp [g]; ring)
    (fun n τ hτ ↦ by
      rw [Real.norm_eq_abs, abs_mul, show |-D * ((n + 1 : ℝ) * Real.pi / l) ^ 2| =
        D * (Real.pi / l) ^ 2 * (n + 1 : ℝ) ^ 2 by
          rw [show -D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 = -(D * (Real.pi / l) ^ 2 *
            (n + 1 : ℝ) ^ 2) by ring, abs_neg, abs_of_nonneg (by positivity)]]
      have hexp : Real.exp (-D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 * τ) ≤
          Real.exp (-c * (n + 1 : ℝ) ^ 2) := by
        refine Real.exp_le_exp.mpr ?_
        have hτ' : t / 2 ≤ τ := le_of_lt (mem_Ioi.mp hτ)
        have hnn : 0 ≤ D * (Real.pi / l) ^ 2 * (n + 1 : ℝ) ^ 2 := by positivity
        nlinarith [show -D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 * τ =
          -(D * (Real.pi / l) ^ 2 * (n + 1 : ℝ) ^ 2) * τ by ring, show -c * (n + 1 : ℝ) ^ 2 =
            -(D * (Real.pi / l) ^ 2 * (n + 1 : ℝ) ^ 2) * (t / 2) by dsimp [c]; ring]
      dsimp [g]; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc D * (Real.pi / l) ^ 2 * (n + 1 : ℝ) ^ 2 * (|Real.sin ((n + 1 : ℝ) * Real.pi * x / l)| *
            |Real.sin ((n + 1 : ℝ) * Real.pi * x₀ / l)| *
            Real.exp (-D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 * τ))
          ≤ D * (Real.pi / l) ^ 2 * (n + 1 : ℝ) ^ 2 *
              (1 * 1 * Real.exp (-c * (n + 1 : ℝ) ^ 2)) := by
            gcongr; exacts [Real.abs_sin_le_one _, Real.abs_sin_le_one _]
        _ = u n := by dsimp [u]; ring)
    (mem_Ioi.mpr (half_lt_self ht)) (fpDensity_summable hD hl ht x₀ x)
    (mem_Ioi.mpr (half_lt_self ht))
  simpa [fpDensity_def, g] using hsum.const_mul (2 / l)

/-- First spatial derivative of `fpDensity` at fixed `t > 0`. -/
theorem hasDerivAt_fpDensity_space {D l t : ℝ} (hD : 0 < D) (hl : 0 < l) (ht : 0 < t)
    (x₀ x : ℝ) :
    HasDerivAt (fun y ↦ fpDensity D l x₀ y t) ((2 / l) * ∑' n : ℕ, ((n + 1 : ℝ) * Real.pi / l) *
      Real.cos ((n + 1 : ℝ) * Real.pi * x / l) * Real.sin ((n + 1 : ℝ) * Real.pi * x₀ / l) *
      Real.exp (-D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 * t)) x := by
  let g : ℕ → ℝ → ℝ := fun n y ↦ Real.sin ((n + 1 : ℝ) * Real.pi * y / l) *
    Real.sin ((n + 1 : ℝ) * Real.pi * x₀ / l) *
    Real.exp (-D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 * t)
  let g' : ℕ → ℝ → ℝ := fun n y ↦ ((n + 1 : ℝ) * Real.pi / l) *
    Real.cos ((n + 1 : ℝ) * Real.pi * y / l) * Real.sin ((n + 1 : ℝ) * Real.pi * x₀ / l) *
    Real.exp (-D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 * t)
  let c : ℝ := D * (Real.pi / l) ^ 2 * t
  let u : ℕ → ℝ := fun n ↦ (Real.pi / l) * ((n + 1 : ℝ) ^ 1 * Real.exp (-c * (n + 1 : ℝ) ^ 2))
  have hu : Summable u := (summable_nat_add_one_pow_mul_exp 1 (by positivity)).mul_left _
  have hsum := hasDerivAt_tsum (u := u) (g := g) (g' := g') hu
    (fun n y ↦ by
      convert (hasDerivAt_fpArg l n y).sin.mul_const (Real.sin ((n + 1 : ℝ) * Real.pi * x₀ / l) *
        Real.exp (-D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 * t)) using 1
      · funext z; dsimp [g]; ring
      · dsimp [g']; ring)
    (fun n y ↦ by
      rw [Real.norm_eq_abs]; dsimp [g']
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
        abs_of_nonneg (by positivity : 0 ≤ (n + 1 : ℝ) * Real.pi / l),
        show -D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 * t = -c * (n + 1 : ℝ) ^ 2 by dsimp [c]; ring]
      calc (n + 1 : ℝ) * Real.pi / l * |Real.cos ((n + 1 : ℝ) * Real.pi * y / l)| *
            |Real.sin ((n + 1 : ℝ) * Real.pi * x₀ / l)| * Real.exp (-c * (n + 1 : ℝ) ^ 2)
          ≤ (n + 1 : ℝ) * Real.pi / l * 1 * 1 * Real.exp (-c * (n + 1 : ℝ) ^ 2) := by
            gcongr; exacts [Real.abs_cos_le_one _, Real.abs_sin_le_one _]
        _ = u n := by dsimp [u]; ring)
    (fpDensity_summable hD hl ht x₀ x) x
  simpa [fpDensity_def, g, g'] using hsum.const_mul (2 / l)

/-- Second spatial derivative of `fpDensity` at fixed `t > 0`. -/
theorem hasDerivAt_deriv_fpDensity_space {D l t : ℝ} (hD : 0 < D) (hl : 0 < l) (ht : 0 < t)
    (x₀ x : ℝ) :
    HasDerivAt (deriv (fun y ↦ fpDensity D l x₀ y t))
      ((2 / l) * ∑' n : ℕ, -((n + 1 : ℝ) * Real.pi / l) ^ 2 *
        Real.sin ((n + 1 : ℝ) * Real.pi * x / l) * Real.sin ((n + 1 : ℝ) * Real.pi * x₀ / l) *
        Real.exp (-D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 * t)) x := by
  let h : ℕ → ℝ → ℝ := fun n y ↦ ((n + 1 : ℝ) * Real.pi / l) *
    Real.cos ((n + 1 : ℝ) * Real.pi * y / l) * Real.sin ((n + 1 : ℝ) * Real.pi * x₀ / l) *
    Real.exp (-D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 * t)
  let h' : ℕ → ℝ → ℝ := fun n y ↦ -((n + 1 : ℝ) * Real.pi / l) ^ 2 *
    Real.sin ((n + 1 : ℝ) * Real.pi * y / l) * Real.sin ((n + 1 : ℝ) * Real.pi * x₀ / l) *
    Real.exp (-D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 * t)
  let c : ℝ := D * (Real.pi / l) ^ 2 * t
  let u : ℕ → ℝ := fun n ↦
    (Real.pi / l) ^ 2 * ((n + 1 : ℝ) ^ 2 * Real.exp (-c * (n + 1 : ℝ) ^ 2))
  have hu : Summable u := (summable_nat_add_one_pow_mul_exp 2 (by positivity)).mul_left _
  have hsum0 : Summable (fun n : ℕ ↦ h n x) := by
    refine ((summable_nat_add_one_pow_mul_exp 1 (by positivity : 0 < c)).mul_left
      (Real.pi / l)).of_norm_bounded fun n ↦ ?_
    rw [Real.norm_eq_abs]; dsimp [h]
    rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _),
      abs_of_nonneg (by positivity : 0 ≤ (n + 1 : ℝ) * Real.pi / l),
      show -D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 * t = -c * (n + 1 : ℝ) ^ 2 by dsimp [c]; ring]
    calc (n + 1 : ℝ) * Real.pi / l * |Real.cos ((n + 1 : ℝ) * Real.pi * x / l)| *
          |Real.sin ((n + 1 : ℝ) * Real.pi * x₀ / l)| * Real.exp (-c * (n + 1 : ℝ) ^ 2)
        ≤ (n + 1 : ℝ) * Real.pi / l * 1 * 1 * Real.exp (-c * (n + 1 : ℝ) ^ 2) := by
          gcongr; exacts [Real.abs_cos_le_one _, Real.abs_sin_le_one _]
      _ = (Real.pi / l) * ((n + 1 : ℝ) ^ 1 * Real.exp (-c * (n + 1 : ℝ) ^ 2)) := by ring
  have hsum := hasDerivAt_tsum (u := u) (g := h) (g' := h') hu
    (fun n y ↦ by
      convert ((hasDerivAt_fpArg l n y).cos.const_mul ((n + 1 : ℝ) * Real.pi / l)).mul_const
        (Real.sin ((n + 1 : ℝ) * Real.pi * x₀ / l) *
          Real.exp (-D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 * t)) using 1
      · funext z; dsimp [h]; ring
      · dsimp [h']; ring)
    (fun n y ↦ by
      rw [Real.norm_eq_abs]; dsimp [h']
      rw [abs_mul, abs_mul, abs_mul, abs_of_pos (Real.exp_pos _), abs_neg,
        abs_of_nonneg (sq_nonneg _),
        show -D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 * t = -c * (n + 1 : ℝ) ^ 2 by dsimp [c]; ring]
      calc ((n + 1 : ℝ) * Real.pi / l) ^ 2 * |Real.sin ((n + 1 : ℝ) * Real.pi * y / l)| *
            |Real.sin ((n + 1 : ℝ) * Real.pi * x₀ / l)| * Real.exp (-c * (n + 1 : ℝ) ^ 2)
          ≤ ((n + 1 : ℝ) * Real.pi / l) ^ 2 * 1 * 1 * Real.exp (-c * (n + 1 : ℝ) ^ 2) := by
            gcongr; exacts [Real.abs_sin_le_one _, Real.abs_sin_le_one _]
        _ = u n := by dsimp [u]; ring)
    hsum0 x
  have hfun : deriv (fun y ↦ fpDensity D l x₀ y t) = fun y ↦ (2 / l) * ∑' n : ℕ, h n y :=
    funext fun y ↦ (hasDerivAt_fpDensity_space hD hl ht x₀ y).deriv
  rw [hfun]
  exact hsum.const_mul (2 / l)

/-- Exact Fokker-Planck PDE Eq. `(C1)` in `HasDerivAt` form:
`∂_t p₀(x, t) = D ∂_x^2 p₀(x, t)`. -/
theorem hasDerivAt_fpDensity_pde {D l t : ℝ} (hD : 0 < D) (hl : 0 < l) (ht : 0 < t)
    (x₀ x : ℝ) :
    HasDerivAt (fpDensity D l x₀ x) (D * deriv (deriv (fun y ↦ fpDensity D l x₀ y t)) x) t := by
  have hx2 := (hasDerivAt_deriv_fpDensity_space hD hl ht x₀ x).deriv
  have hrhs : D * deriv (deriv (fun y ↦ fpDensity D l x₀ y t)) x =
      (2 / l) * ∑' n : ℕ, -D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 *
        (Real.sin ((n + 1 : ℝ) * Real.pi * x / l) * Real.sin ((n + 1 : ℝ) * Real.pi * x₀ / l) *
          Real.exp (-D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 * t)) := by
    rw [hx2, mul_left_comm, ← tsum_mul_left]
    exact congrArg ((2 / l) * ·) (tsum_congr fun n ↦ by ring)
  rw [hrhs]
  exact hasDerivAt_fpDensity_time hD hl ht x₀ x

/-- Exact Fokker-Planck PDE Eq. `(C1)` in `deriv` form. -/
theorem fpDensity_pde {D l t : ℝ} (hD : 0 < D) (hl : 0 < l) (ht : 0 < t) (x₀ x : ℝ) :
    deriv (fpDensity D l x₀ x) t = D * deriv (deriv (fun y ↦ fpDensity D l x₀ y t)) x :=
  (hasDerivAt_fpDensity_pde hD hl ht x₀ x).deriv

/-- Termwise Laplace transform of `fpDensity` in time `t > 0`. -/
theorem fpDensity_laplace_tsum {D l s : ℝ} (hD : 0 < D) (hl : 0 < l) (hs : 0 < s) (x₀ x : ℝ) :
    (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * fpDensity D l x₀ x t) =
      (2 / l) * ∑' n : ℕ, Real.sin ((n + 1 : ℝ) * Real.pi * x / l) *
        Real.sin ((n + 1 : ℝ) * Real.pi * x₀ / l) /
        (s + D * ((n + 1 : ℝ) * Real.pi / l) ^ 2) := by
  let lam : ℕ → ℝ := fun n ↦ D * ((n + 1 : ℝ) * Real.pi / l) ^ 2
  let f : ℕ → ℝ → ℝ := fun n t ↦ Real.sin ((n + 1 : ℝ) * Real.pi * x / l) *
    Real.sin ((n + 1 : ℝ) * Real.pi * x₀ / l) * Real.exp (-(s + lam n) * t)
  have hlam_pos : ∀ n : ℕ, 0 < s + lam n := fun n ↦ by dsimp [lam]; positivity
  have hint_exp : ∀ n : ℕ, (∫ t in Ioi (0 : ℝ), Real.exp (-(s + lam n) * t)) = (s + lam n)⁻¹ :=
    fun n ↦ by
      rw [integral_exp_mul_Ioi (neg_lt_zero.mpr (hlam_pos n)), mul_zero, Real.exp_zero,
        neg_div_neg_eq, one_div]
  have hf_int : ∀ n : ℕ, IntegrableOn (f n) (Ioi 0) :=
    fun n ↦ (exp_neg_integrableOn_Ioi (0 : ℝ) (hlam_pos n)).const_mul _
  have hf_norm_sum : Summable (fun n : ℕ ↦ ∫ t in Ioi (0 : ℝ), ‖f n t‖) := by
    have hp : Summable (fun n : ℕ ↦ 1 / ((n : ℝ) + 1) ^ 2) := by
      simpa [Nat.cast_add, Nat.cast_one] using
        (summable_nat_add_iff 1).2 ((Real.summable_one_div_nat_pow (p := 2)).2 (by norm_num))
    refine Summable.of_nonneg_of_le (fun n ↦ setIntegral_nonneg measurableSet_Ioi fun _ _ ↦
      norm_nonneg _) (fun n ↦ ?_) (hp.mul_left (1 / (D * (Real.pi / l) ^ 2)))
    have hle : ∫ t in Ioi (0 : ℝ), ‖f n t‖ ≤ ∫ t in Ioi (0 : ℝ), Real.exp (-(s + lam n) * t) := by
      refine setIntegral_mono (hf_int n).norm (exp_neg_integrableOn_Ioi 0 (hlam_pos n)) fun t ↦ ?_
      rw [Real.norm_eq_abs]; dsimp [f]; rw [abs_mul, abs_mul, abs_of_pos (Real.exp_pos _)]
      calc |Real.sin ((n + 1 : ℝ) * Real.pi * x / l)| *
            |Real.sin ((n + 1 : ℝ) * Real.pi * x₀ / l)| * Real.exp (-(s + lam n) * t)
          ≤ 1 * 1 * Real.exp (-(s + lam n) * t) := by
            gcongr; exacts [Real.abs_sin_le_one _, Real.abs_sin_le_one _]
        _ = Real.exp (-(s + lam n) * t) := by ring
    rw [hint_exp n] at hle
    have hden_pos : 0 < D * (Real.pi / l) ^ 2 * ((n : ℝ) + 1) ^ 2 := by positivity
    calc ∫ t in Ioi (0 : ℝ), ‖f n t‖ ≤ (s + lam n)⁻¹ := hle
      _ ≤ (D * (Real.pi / l) ^ 2 * ((n : ℝ) + 1) ^ 2)⁻¹ :=
          inv_anti₀ hden_pos (by dsimp [lam]; linarith [show D * ((n + 1 : ℝ) * Real.pi / l) ^ 2 =
            D * (Real.pi / l) ^ 2 * ((n : ℝ) + 1) ^ 2 by ring])
      _ = 1 / (D * (Real.pi / l) ^ 2) * (1 / ((n : ℝ) + 1) ^ 2) := by
          rw [one_div, one_div, ← mul_inv]
  have htsum_eq : ∀ t : ℝ, Real.exp (-s * t) * fpDensity D l x₀ x t =
      (2 / l) * ∑' n : ℕ, f n t := fun t ↦ by
    rw [fpDensity_apply, ← mul_assoc, mul_comm (Real.exp (-s * t)) (2 / l), mul_assoc,
      ← tsum_mul_left]
    refine congrArg ((2 / l) * ·) (tsum_congr fun n ↦ ?_)
    dsimp [f, lam]; rw [mul_left_comm, ← Real.exp_add]; congr 2; ring
  calc (∫ t in Ioi (0 : ℝ), Real.exp (-s * t) * fpDensity D l x₀ x t)
      = (2 / l) * ∫ t in Ioi (0 : ℝ), ∑' n : ℕ, f n t := by
        rw [setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ htsum_eq t, integral_const_mul]
    _ = (2 / l) * ∑' n : ℕ, ∫ t in Ioi (0 : ℝ), f n t := by
        rw [← integral_tsum_of_summable_integral_norm hf_int hf_norm_sum]
    _ = (2 / l) * ∑' n : ℕ, Real.sin ((n + 1 : ℝ) * Real.pi * x / l) *
          Real.sin ((n + 1 : ℝ) * Real.pi * x₀ / l) /
          (s + D * ((n + 1 : ℝ) * Real.pi / l) ^ 2) := by
        refine congrArg ((2 / l) * ·) (tsum_congr fun n ↦ ?_)
        dsimp [f, lam]; rw [integral_const_mul, hint_exp n, ← div_eq_mul_inv]

/-! ## 3. Laplace-Space Green's Function and Boundary Fluxes Eq. (C2) -/

/-- Laplace-space Green's function `\widetilde{p}₀(x, s)` for 1D diffusion in `[0, l]`
starting at `x₀` (Appendix C). -/
def fpGreenLaplace (D l x₀ x s : ℝ) : ℝ :=
  let α := Real.sqrt (s / D)
  if x ≤ x₀ then
    Real.sinh (x * α) * Real.sinh ((l - x₀) * α) / (Real.sqrt (s * D) * Real.sinh (l * α))
  else
    Real.sinh ((l - x) * α) * Real.sinh (x₀ * α) / (Real.sqrt (s * D) * Real.sinh (l * α))

theorem fpGreenLaplace_def :
    fpGreenLaplace = fun D l x₀ x s ↦ let α := Real.sqrt (s / D)
      if x ≤ x₀ then
        Real.sinh (x * α) * Real.sinh ((l - x₀) * α) / (Real.sqrt (s * D) * Real.sinh (l * α))
      else
        Real.sinh ((l - x) * α) * Real.sinh (x₀ * α) /
          (Real.sqrt (s * D) * Real.sinh (l * α)) := by
  funext D l x₀ x s; rw [fpGreenLaplace]

@[simp]
theorem fpGreenLaplace_apply (D l x₀ x s : ℝ) :
    fpGreenLaplace D l x₀ x s = let α := Real.sqrt (s / D)
      if x ≤ x₀ then
        Real.sinh (x * α) * Real.sinh ((l - x₀) * α) / (Real.sqrt (s * D) * Real.sinh (l * α))
      else
        Real.sinh ((l - x) * α) * Real.sinh (x₀ * α) /
          (Real.sqrt (s * D) * Real.sinh (l * α)) := by
  rw [fpGreenLaplace]

theorem fpGreenLaplace_of_le {D l x₀ x s : ℝ} (hx : x ≤ x₀) :
    fpGreenLaplace D l x₀ x s = Real.sinh (x * Real.sqrt (s / D)) *
      Real.sinh ((l - x₀) * Real.sqrt (s / D)) /
      (Real.sqrt (s * D) * Real.sinh (l * Real.sqrt (s / D))) := by
  simp [fpGreenLaplace_apply, hx]

theorem fpGreenLaplace_of_ge {D l x₀ x s : ℝ} (hx : x₀ ≤ x) :
    fpGreenLaplace D l x₀ x s = Real.sinh ((l - x) * Real.sqrt (s / D)) *
      Real.sinh (x₀ * Real.sqrt (s / D)) /
      (Real.sqrt (s * D) * Real.sinh (l * Real.sqrt (s / D))) := by
  rcases eq_or_lt_of_le hx with rfl | hlt
  · simp [fpGreenLaplace_apply, mul_comm]
  · simp [fpGreenLaplace_apply, not_le.mpr hlt]

/-- Left absorbing boundary condition for the Green's function `\widetilde{p}₀(0, s) = 0`. -/
theorem fpGreenLaplace_zero_left {D l x₀ s : ℝ} (hx₀ : 0 ≤ x₀) :
    fpGreenLaplace D l x₀ 0 s = 0 := by rw [fpGreenLaplace_of_le hx₀]; simp

/-- Right absorbing boundary condition for the Green's function `\widetilde{p}₀(l, s) = 0`. -/
theorem fpGreenLaplace_zero_right {D l x₀ s : ℝ} (hx₀ : x₀ < l) :
    fpGreenLaplace D l x₀ l s = 0 := by rw [fpGreenLaplace_of_ge hx₀.le]; simp

theorem continuous_fpGreenLaplace (D l x₀ s : ℝ) :
    Continuous (fun x ↦ fpGreenLaplace D l x₀ x s) := by
  simp only [fpGreenLaplace_def]
  refine Continuous.if_le (by fun_prop) (by fun_prop) continuous_id continuous_const fun x hx ↦ ?_
  rw [hx, mul_comm (Real.sinh (x₀ * Real.sqrt (s / D)))]

theorem continuousAt_fpGreenLaplace (D l x₀ x s : ℝ) :
    ContinuousAt (fun y ↦ fpGreenLaplace D l x₀ y s) x :=
  (continuous_fpGreenLaplace D l x₀ s).continuousAt

private lemma hasDerivAt_fpGreenLeft_branch (D l x₀ x s : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sinh (y * Real.sqrt (s / D)) *
      Real.sinh ((l - x₀) * Real.sqrt (s / D)) /
      (Real.sqrt (s * D) * Real.sinh (l * Real.sqrt (s / D))))
      (Real.sqrt (s / D) * Real.cosh (x * Real.sqrt (s / D)) *
        Real.sinh ((l - x₀) * Real.sqrt (s / D)) /
        (Real.sqrt (s * D) * Real.sinh (l * Real.sqrt (s / D)))) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ y * Real.sqrt (s / D)) (Real.sqrt (s / D)) x := by
    simpa using (hasDerivAt_id' x).mul_const (Real.sqrt (s / D))
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    (hlin.sinh.mul_const (Real.sinh ((l - x₀) * Real.sqrt (s / D)))).div_const
      (Real.sqrt (s * D) * Real.sinh (l * Real.sqrt (s / D)))

private lemma hasDerivAt_fpGreenRight_branch (D l x₀ x s : ℝ) :
    HasDerivAt (fun y : ℝ ↦ Real.sinh ((l - y) * Real.sqrt (s / D)) *
      Real.sinh (x₀ * Real.sqrt (s / D)) /
      (Real.sqrt (s * D) * Real.sinh (l * Real.sqrt (s / D))))
      (-Real.sqrt (s / D) * Real.cosh ((l - x) * Real.sqrt (s / D)) *
        Real.sinh (x₀ * Real.sqrt (s / D)) /
        (Real.sqrt (s * D) * Real.sinh (l * Real.sqrt (s / D)))) x := by
  have hlin : HasDerivAt (fun y : ℝ ↦ (l - y) * Real.sqrt (s / D)) (-Real.sqrt (s / D)) x := by
    simpa using ((hasDerivAt_const x l).sub (hasDerivAt_id' x)).mul_const (Real.sqrt (s / D))
  simpa [mul_comm, mul_left_comm, mul_assoc] using
    (hlin.sinh.mul_const (Real.sinh (x₀ * Real.sqrt (s / D)))).div_const
      (Real.sqrt (s * D) * Real.sinh (l * Real.sqrt (s / D)))

theorem hasDerivAt_fpGreenLaplace_lt {D l x₀ x s : ℝ} (hx : x < x₀) :
    HasDerivAt (fun y ↦ fpGreenLaplace D l x₀ y s)
      (Real.sqrt (s / D) * Real.cosh (x * Real.sqrt (s / D)) *
        Real.sinh ((l - x₀) * Real.sqrt (s / D)) /
        (Real.sqrt (s * D) * Real.sinh (l * Real.sqrt (s / D)))) x :=
  (hasDerivAt_fpGreenLeft_branch D l x₀ x s).congr_of_eventuallyEq <| by
    filter_upwards [Iio_mem_nhds hx] with y hy; exact fpGreenLaplace_of_le (le_of_lt hy)

theorem hasDerivAt_fpGreenLaplace_gt {D l x₀ x s : ℝ} (hx : x₀ < x) :
    HasDerivAt (fun y ↦ fpGreenLaplace D l x₀ y s)
      (-Real.sqrt (s / D) * Real.cosh ((l - x) * Real.sqrt (s / D)) *
        Real.sinh (x₀ * Real.sqrt (s / D)) /
        (Real.sqrt (s * D) * Real.sinh (l * Real.sqrt (s / D)))) x :=
  (hasDerivAt_fpGreenRight_branch D l x₀ x s).congr_of_eventuallyEq <| by
    filter_upwards [Ioi_mem_nhds hx] with y hy; exact fpGreenLaplace_of_ge (le_of_lt hy)

/-- Left-interval ODE `D ∂_x^2 \widetilde{p}₀(x, s) = s \widetilde{p}₀(x, s)` for `x < x₀`. -/
theorem fpGreenLaplace_ode_left {D l x₀ x s : ℝ} (hD : 0 < D) (hs : 0 < s) (hx : x < x₀) :
    D * deriv (deriv (fun y ↦ fpGreenLaplace D l x₀ y s)) x = s * fpGreenLaplace D l x₀ x s := by
  let gL' : ℝ → ℝ := fun y ↦ Real.sqrt (s / D) * Real.cosh (y * Real.sqrt (s / D)) *
    Real.sinh ((l - x₀) * Real.sqrt (s / D)) /
    (Real.sqrt (s * D) * Real.sinh (l * Real.sqrt (s / D)))
  have hderiv_ev : deriv (fun y ↦ fpGreenLaplace D l x₀ y s) =ᶠ[𝓝 x] gL' := by
    filter_upwards [Iio_mem_nhds hx] with y hy; exact (hasDerivAt_fpGreenLaplace_lt hy).deriv
  have hlin : HasDerivAt (fun y : ℝ ↦ y * Real.sqrt (s / D)) (Real.sqrt (s / D)) x := by
    simpa using (hasDerivAt_id' x).mul_const (Real.sqrt (s / D))
  have hgL' : HasDerivAt gL' (Real.sqrt (s / D) ^ 2 * Real.sinh (x * Real.sqrt (s / D)) *
      Real.sinh ((l - x₀) * Real.sqrt (s / D)) /
      (Real.sqrt (s * D) * Real.sinh (l * Real.sqrt (s / D)))) x := by
    simpa [gL', pow_two, mul_comm, mul_left_comm, mul_assoc] using
      ((hlin.cosh.const_mul (Real.sqrt (s / D))).mul_const
        (Real.sinh ((l - x₀) * Real.sqrt (s / D)))).div_const
        (Real.sqrt (s * D) * Real.sinh (l * Real.sqrt (s / D)))
  rw [hderiv_ev.deriv_eq, hgL'.deriv, fpGreenLaplace_of_le hx.le, mul_div_assoc',
    Real.sq_sqrt (by positivity)]
  field_simp [hD.ne', hs.ne']

/-- Right-interval ODE `D ∂_x^2 \widetilde{p}₀(x, s) = s \widetilde{p}₀(x, s)` for `x₀ < x`. -/
theorem fpGreenLaplace_ode_right {D l x₀ x s : ℝ} (hD : 0 < D) (hs : 0 < s) (hx : x₀ < x) :
    D * deriv (deriv (fun y ↦ fpGreenLaplace D l x₀ y s)) x = s * fpGreenLaplace D l x₀ x s := by
  let gR' : ℝ → ℝ := fun y ↦ -Real.sqrt (s / D) * Real.cosh ((l - y) * Real.sqrt (s / D)) *
    Real.sinh (x₀ * Real.sqrt (s / D)) /
    (Real.sqrt (s * D) * Real.sinh (l * Real.sqrt (s / D)))
  have hderiv_ev : deriv (fun y ↦ fpGreenLaplace D l x₀ y s) =ᶠ[𝓝 x] gR' := by
    filter_upwards [Ioi_mem_nhds hx] with y hy; exact (hasDerivAt_fpGreenLaplace_gt hy).deriv
  have hlin : HasDerivAt (fun y : ℝ ↦ (l - y) * Real.sqrt (s / D)) (-Real.sqrt (s / D)) x := by
    simpa using ((hasDerivAt_const x l).sub (hasDerivAt_id' x)).mul_const (Real.sqrt (s / D))
  have hgR' : HasDerivAt gR' (Real.sqrt (s / D) ^ 2 * Real.sinh ((l - x) * Real.sqrt (s / D)) *
      Real.sinh (x₀ * Real.sqrt (s / D)) /
      (Real.sqrt (s * D) * Real.sinh (l * Real.sqrt (s / D)))) x := by
    simpa [gR', pow_two, mul_comm, mul_left_comm, mul_assoc] using
      ((hlin.cosh.const_mul (-Real.sqrt (s / D))).mul_const
        (Real.sinh (x₀ * Real.sqrt (s / D)))).div_const
        (Real.sqrt (s * D) * Real.sinh (l * Real.sqrt (s / D)))
  rw [hderiv_ev.deriv_eq, hgR'.deriv, fpGreenLaplace_of_ge hx.le, mul_div_assoc',
    Real.sq_sqrt (by positivity)]
  field_simp [hD.ne', hs.ne']

theorem hasDerivWithinAt_fpGreenLaplace_Ioi (D l x₀ s : ℝ) :
    HasDerivWithinAt (fun x ↦ fpGreenLaplace D l x₀ x s)
      (-Real.sqrt (s / D) * Real.cosh ((l - x₀) * Real.sqrt (s / D)) *
        Real.sinh (x₀ * Real.sqrt (s / D)) /
        (Real.sqrt (s * D) * Real.sinh (l * Real.sqrt (s / D)))) (Ioi x₀) x₀ :=
  (hasDerivAt_fpGreenRight_branch D l x₀ x₀ s).hasDerivWithinAt.congr
    (fun _ hy ↦ fpGreenLaplace_of_ge (le_of_lt hy)) (fpGreenLaplace_of_ge le_rfl)

theorem hasDerivWithinAt_fpGreenLaplace_Iio (D l x₀ s : ℝ) :
    HasDerivWithinAt (fun x ↦ fpGreenLaplace D l x₀ x s)
      (Real.sqrt (s / D) * Real.cosh (x₀ * Real.sqrt (s / D)) *
        Real.sinh ((l - x₀) * Real.sqrt (s / D)) /
        (Real.sqrt (s * D) * Real.sinh (l * Real.sqrt (s / D)))) (Iio x₀) x₀ :=
  (hasDerivAt_fpGreenLeft_branch D l x₀ x₀ s).hasDerivWithinAt.congr
    (fun _ hy ↦ fpGreenLaplace_of_le (le_of_lt hy)) (fpGreenLaplace_of_le le_rfl)

private lemma sqrt_div_div_sqrt_mul {s D : ℝ} (hD : 0 < D) (hs : 0 < s) :
    Real.sqrt (s / D) / Real.sqrt (s * D) = 1 / D := by
  have h : Real.sqrt (s / D) = Real.sqrt (s * D) / D := by
    rw [show s / D = s * D / D ^ 2 by field_simp [hD.ne'], Real.sqrt_div (by positivity),
      Real.sqrt_sq hD.le]
  have hsd : Real.sqrt (s * D) ≠ 0 := (Real.sqrt_pos.mpr (mul_pos hs hD)).ne'
  rw [h]; field_simp [hD.ne', hsd]

/-- Dirac-delta derivative jump condition at `x = x₀`:
`∂_x \widetilde{p}₀(x₀⁺, s) - ∂_x \widetilde{p}₀(x₀⁻, s) = -1 / D`. -/
theorem fpGreenLaplace_deriv_jump {D l s : ℝ} (hD : 0 < D) (hl : 0 < l) (hs : 0 < s) (x₀ : ℝ) :
    derivWithin (fun x ↦ fpGreenLaplace D l x₀ x s) (Ioi x₀) x₀ -
      derivWithin (fun x ↦ fpGreenLaplace D l x₀ x s) (Iio x₀) x₀ = -(1 / D) := by
  rw [(hasDerivWithinAt_fpGreenLaplace_Ioi D l x₀ s).derivWithin (uniqueDiffWithinAt_Ioi x₀),
    (hasDerivWithinAt_fpGreenLaplace_Iio D l x₀ s).derivWithin (uniqueDiffWithinAt_Iio x₀)]
  let α := Real.sqrt (s / D)
  have hα_pos : 0 < α := Real.sqrt_pos.mpr (by positivity)
  have hsinh_ne : Real.sinh (l * α) ≠ 0 := Real.sinh_ne_zero.mpr (by positivity)
  have hsd_ne : Real.sqrt (s * D) ≠ 0 := (Real.sqrt_pos.mpr (by positivity)).ne'
  have hadd : Real.sinh (x₀ * α) * Real.cosh ((l - x₀) * α) +
      Real.cosh (x₀ * α) * Real.sinh ((l - x₀) * α) = Real.sinh (l * α) := by
    rw [← Real.sinh_add]; congr 1; ring
  calc -α * Real.cosh ((l - x₀) * α) * Real.sinh (x₀ * α) /
        (Real.sqrt (s * D) * Real.sinh (l * α)) -
        α * Real.cosh (x₀ * α) * Real.sinh ((l - x₀) * α) /
        (Real.sqrt (s * D) * Real.sinh (l * α))
      = -(α * (Real.sinh (x₀ * α) * Real.cosh ((l - x₀) * α) +
          Real.cosh (x₀ * α) * Real.sinh ((l - x₀) * α))) /
          (Real.sqrt (s * D) * Real.sinh (l * α)) := by ring
    _ = -(α * Real.sinh (l * α)) / (Real.sqrt (s * D) * Real.sinh (l * α)) := by rw [hadd]
    _ = -(α / Real.sqrt (s * D)) := by field_simp [hsinh_ne, hsd_ne]
    _ = -(1 / D) := by rw [sqrt_div_div_sqrt_mul hD hs]

/-- Laplace-space right boundary probability current `\widetilde{J}₀⁺(x₀, s)` (Eq. `(C2)`). -/
def fpRightCurrentLaplace (D l x₀ s : ℝ) : ℝ :=
  Real.sinh (x₀ * Real.sqrt (s / D)) / Real.sinh (l * Real.sqrt (s / D))

theorem fpRightCurrentLaplace_def :
    fpRightCurrentLaplace = fun D l x₀ s ↦
      Real.sinh (x₀ * Real.sqrt (s / D)) / Real.sinh (l * Real.sqrt (s / D)) := by
  funext D l x₀ s; rw [fpRightCurrentLaplace]

@[simp]
theorem fpRightCurrentLaplace_apply (D l x₀ s : ℝ) :
    fpRightCurrentLaplace D l x₀ s =
      Real.sinh (x₀ * Real.sqrt (s / D)) / Real.sinh (l * Real.sqrt (s / D)) := by
  rw [fpRightCurrentLaplace]

/-- Laplace-space left boundary probability current `\widetilde{J}₀⁻(x₀, s)` (Eq. `(C2)`). -/
def fpLeftCurrentLaplace (D l x₀ s : ℝ) : ℝ :=
  Real.sinh ((l - x₀) * Real.sqrt (s / D)) / Real.sinh (l * Real.sqrt (s / D))

theorem fpLeftCurrentLaplace_def :
    fpLeftCurrentLaplace = fun D l x₀ s ↦
      Real.sinh ((l - x₀) * Real.sqrt (s / D)) / Real.sinh (l * Real.sqrt (s / D)) := by
  funext D l x₀ s; rw [fpLeftCurrentLaplace]

@[simp]
theorem fpLeftCurrentLaplace_apply (D l x₀ s : ℝ) :
    fpLeftCurrentLaplace D l x₀ s =
      Real.sinh ((l - x₀) * Real.sqrt (s / D)) / Real.sinh (l * Real.sqrt (s / D)) := by
  rw [fpLeftCurrentLaplace]

theorem fpRightCurrentLaplace_pos {D l x₀ s : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Ioo 0 l)
    (hs : 0 < s) : 0 < fpRightCurrentLaplace D l x₀ s := by
  rw [fpRightCurrentLaplace_apply]
  have hα : 0 < Real.sqrt (s / D) := Real.sqrt_pos.mpr (by positivity)
  have hl : 0 < l := hx₀.1.trans hx₀.2
  exact div_pos (Real.sinh_pos_iff.mpr (mul_pos hx₀.1 hα)) (Real.sinh_pos_iff.mpr (by positivity))

theorem fpLeftCurrentLaplace_pos {D l x₀ s : ℝ} (hD : 0 < D) (hx₀ : x₀ ∈ Ioo 0 l)
    (hs : 0 < s) : 0 < fpLeftCurrentLaplace D l x₀ s := by
  rw [fpLeftCurrentLaplace_apply]
  have hα : 0 < Real.sqrt (s / D) := Real.sqrt_pos.mpr (by positivity)
  have hl : 0 < l := hx₀.1.trans hx₀.2
  exact div_pos (Real.sinh_pos_iff.mpr (mul_pos (sub_pos.mpr hx₀.2) hα))
    (Real.sinh_pos_iff.mpr (by positivity))

/-- Right boundary flux Eq. `(C2)`:
`-D ∂_x \widetilde{p}₀(x, s)|_{x = l} = \widetilde{J}₀⁺(x₀, s)`. -/
theorem fpGreenLaplace_right_flux {D l x₀ s : ℝ} (hD : 0 < D) (hx₀ : x₀ < l) (hs : 0 < s) :
    -D * deriv (fun x ↦ fpGreenLaplace D l x₀ x s) l = fpRightCurrentLaplace D l x₀ s := by
  rw [(hasDerivAt_fpGreenLaplace_gt hx₀).deriv, fpRightCurrentLaplace_apply]
  simp only [sub_self, zero_mul, Real.cosh_zero, mul_one]
  calc -D * (-Real.sqrt (s / D) * Real.sinh (x₀ * Real.sqrt (s / D)) /
        (Real.sqrt (s * D) * Real.sinh (l * Real.sqrt (s / D))))
      = D * (Real.sqrt (s / D) / Real.sqrt (s * D)) *
          (Real.sinh (x₀ * Real.sqrt (s / D)) / Real.sinh (l * Real.sqrt (s / D))) := by ring
    _ = Real.sinh (x₀ * Real.sqrt (s / D)) / Real.sinh (l * Real.sqrt (s / D)) := by
        rw [sqrt_div_div_sqrt_mul hD hs, mul_one_div_cancel hD.ne', one_mul]

/-- Left boundary flux Eq. `(C2)`:
`D ∂_x \widetilde{p}₀(x, s)|_{x = 0} = \widetilde{J}₀⁻(x₀, s)`. -/
theorem fpGreenLaplace_left_flux {D l x₀ s : ℝ} (hD : 0 < D) (hx₀ : 0 < x₀) (hs : 0 < s) :
    D * deriv (fun x ↦ fpGreenLaplace D l x₀ x s) 0 = fpLeftCurrentLaplace D l x₀ s := by
  rw [(hasDerivAt_fpGreenLaplace_lt hx₀).deriv, fpLeftCurrentLaplace_apply]
  simp only [zero_mul, Real.cosh_zero, mul_one]
  calc D * (Real.sqrt (s / D) * Real.sinh ((l - x₀) * Real.sqrt (s / D)) /
        (Real.sqrt (s * D) * Real.sinh (l * Real.sqrt (s / D))))
      = D * (Real.sqrt (s / D) / Real.sqrt (s * D)) *
          (Real.sinh ((l - x₀) * Real.sqrt (s / D)) / Real.sinh (l * Real.sqrt (s / D))) := by ring
    _ = Real.sinh ((l - x₀) * Real.sqrt (s / D)) / Real.sinh (l * Real.sqrt (s / D)) := by
        rw [sqrt_div_div_sqrt_mul hD hs, mul_one_div_cancel hD.ne', one_mul]


end Papers.arxiv_2502_09127
