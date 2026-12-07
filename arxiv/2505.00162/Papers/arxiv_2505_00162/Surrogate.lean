module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Nuojin Cheng, Alireza Doostan, Stephen
   Becker, "Stochastic Subspace Descent Accelerated via Bi-fidelity Line Search",
   arXiv:2505.00162 (v2), https://arxiv.org/abs/2505.00162. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import PaperLib.Optimization.FirstOrder.Smoothness
public import Mathlib.Algebra.Order.Floor.Ring
public import Mathlib.Analysis.Calculus.ContDiff.Defs
public import Mathlib.Analysis.InnerProductSpace.PiL2

import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# 1D Bi-Fidelity Surrogate Construction and Residual Interpolation Bounds

Formalization under standard Lean axioms of the one-dimensional bi-fidelity line-search surrogate,
equispaced piecewise-linear residual interpolation, worst-case Lipschitz interpolation error bounds,
canonical high-fidelity sample-count selection, and surrogate accuracy guarantees on
`EuclideanSpace ℝ (Fin D)`.

## Main declarations

* `Papers.arxiv_2505_00162.iterativeDescentStep`, `Papers.arxiv_2505_00162.hfLineObj`,
  `Papers.arxiv_2505_00162.bfResidual`, `Papers.arxiv_2505_00162.bfLineResidual`:
  iterative descent update `x - α • v`, high-fidelity 1D line objective `φ_k(α) = f^HF(x - α • v)`,
  bi-fidelity residual `d(x) = f^HF(x) - ρ f^LF(x)`, and 1D residual slice `ψ_k(α)`.
* `Papers.arxiv_2505_00162.pwlInterpolant`, `Papers.arxiv_2505_00162.pwlInterpolant_node`,
  `Papers.arxiv_2505_00162.pwlInterpolant_eq_on_subinterval`,
  `Papers.arxiv_2505_00162.abs_pwlInterpolant_sub_le`,
  `Papers.arxiv_2505_00162.bfSurrogate`, `Papers.arxiv_2505_00162.bfSurrogate_sub_hfLineObj`:
  equispaced piecewise-linear interpolant on `[0, αMax]`, exact node interpolation, explicit
  subinterval affine representation, worst-case `W * αMax / (2 * n)` Lipschitz interpolation error
  bound, and 1D bi-fidelity surrogate `φ̃_k(α; n_k)`.
* `Papers.arxiv_2505_00162.HasBiFidelityLipschitz`,
  `Papers.arxiv_2505_00162.BiFidelitySampleBoundPaper`,
  `Papers.arxiv_2505_00162.BiFidelitySampleBound`,
  `Papers.arxiv_2505_00162.canonicalSampleCount`,
  `Papers.arxiv_2505_00162.biFidelitySampleBound_canonicalSampleCount`,
  `Papers.arxiv_2505_00162.surrogateBoundMin`,
  `Papers.arxiv_2505_00162.abs_bfSurrogate_sub_hfLineObj_le_of_biFidelitySampleBound`,
  `Papers.arxiv_2505_00162.exists_counterexample_surrogate_bound_paper_of_norm_gt_one`:
  bi-fidelity Lipschitz residual condition, sample-count lower bounds (norm-consistent and literal
  display exponent, guarded at `v = 0`), canonical ceiling sample-count choice, surrogate accuracy
  bound, and a `C^∞` counterexample on `EuclideanSpace ℝ (Fin 1)` when `‖v_k‖ > 1` under the
  literal display exponent.

## Source correspondence

Read against `main.tex` (arXiv:2505.00162v2):

* `\label{eq:iterative_scheme}`,
  `\label{eq:linear-inter}`:
  `iterativeDescentStep`, `hfLineObj`, `bfResidual`, `bfLineResidual`, `pwlInterpolant`,
  `pwlInterpolant_node`, `pwlInterpolant_eq_on_subinterval`, `pwlInterpolant_one`,
  `abs_pwlInterpolant_sub_le`, `bfSurrogate`, `bfSurrogate_sub_hfLineObj`.
* `\label{asp:lambda-smooth}`, `\label{eq:surrogate-bound}`:
  `TauCeti.HasLipschitzGrad`, `HasBiFidelityLipschitz`, `BiFidelitySampleBoundPaper`,
  `BiFidelitySampleBound`, `canonicalSampleCount`, `biFidelitySampleBound_canonicalSampleCount`,
  `surrogateBoundMin`, `surrogateBoundMin_eq`,
  `abs_bfSurrogate_sub_hfLineObj_le_of_biFidelitySampleBound`,
  `abs_bfSurrogate_sub_hfLineObj_le_of_biFidelitySampleBoundPaper_of_norm_le_one`.

## Formalization Notes

In `main.tex` (arXiv:2505.00162v2), `\label{asp:nk-bound}`
(Equation `\label{eq:nk-bound}`, line 308) states the sample-count lower bound with denominator
`c * β * ‖v_k‖ ^ 2`, whereas its proof in Appendix `\label{apdx:lmm-pf}` (line 1077) assumes
`‖v_k‖ = 1` (matching Algorithm `\label{alg:bf-ssd}`, line 613) so that the 1D residual slice
`α ↦ d(x_k - α • v_k)` has Lipschitz constant `W` rather than `W * ‖v_k‖`. For unnormalized
`v_k = ∇ f^HF(x_k)` with `‖v_k‖ > 1` (used in `\label{thm:convergence}`, line 314), bounding
`W * ‖v_k‖ * αMax / (2 * n_k)` requires `n_k ≥ W * L * (1 + c) * αMax / (c * β * ‖v_k‖)` for
`v_k ≠ 0` (`BiFidelitySampleBound`). Declaration
`exists_counterexample_surrogate_bound_paper_of_norm_gt_one` exhibits `C^∞` functions `fHF` and
`fLF` on `EuclideanSpace ℝ (Fin 1)` with `‖v_k‖ = 2` where `BiFidelitySampleBoundPaper` holds at
`n_k = 1` while the surrogate error at `α = 1 / 2` is `4 / (3 * π) > 1 / 3`.
-/

@[expose] public section

noncomputable section

open Set

namespace Papers.arxiv_2505_00162

/-! ### Iterative descent scheme and 1D bi-fidelity residual slice -/

section BasicDefs

variable {D : ℕ}

/-- Iterative descent step `x_{k+1} = x_k - α_k • v_k` in `EuclideanSpace ℝ (Fin D)`. -/
def iterativeDescentStep (x v : EuclideanSpace ℝ (Fin D)) (α : ℝ) : EuclideanSpace ℝ (Fin D) :=
  x - α • v

/-- Defining formula for `iterativeDescentStep`. -/
theorem iterativeDescentStep_def (x v : EuclideanSpace ℝ (Fin D)) (α : ℝ) :
    iterativeDescentStep x v α = x - α • v := rfl

/-- At zero step size `α = 0`, `iterativeDescentStep x v 0 = x`. -/
@[simp, grind =] theorem iterativeDescentStep_zero (x v : EuclideanSpace ℝ (Fin D)) :
    iterativeDescentStep x v 0 = x := by simp [iterativeDescentStep_def]

/-- Along the zero direction `v = 0`, `iterativeDescentStep x 0 α = x`. -/
@[simp, grind =] theorem iterativeDescentStep_zero_dir (x : EuclideanSpace ℝ (Fin D)) (α : ℝ) :
    iterativeDescentStep x 0 α = x := by simp [iterativeDescentStep_def]

/-- Distance between two points along the search ray `α ↦ x - α • v`. -/
theorem norm_iterativeDescentStep_sub_iterativeDescentStep
    (x v : EuclideanSpace ℝ (Fin D)) (a b : ℝ) :
    ‖iterativeDescentStep x v a - iterativeDescentStep x v b‖ = |a - b| * ‖v‖ := by
  have hsub : (x - a • v) - (x - b • v) = (b - a) • v := by module
  rw [iterativeDescentStep_def, iterativeDescentStep_def, hsub, norm_smul, Real.norm_eq_abs,
    abs_sub_comm]

/-- High-fidelity 1D line-search objective `φ_k(α) = f^HF(x - α • v)`. -/
def hfLineObj (fHF : EuclideanSpace ℝ (Fin D) → ℝ) (x v : EuclideanSpace ℝ (Fin D)) (α : ℝ) : ℝ :=
  fHF (x - α • v)

/-- Defining formula for `hfLineObj`. -/
theorem hfLineObj_def (fHF : EuclideanSpace ℝ (Fin D) → ℝ)
    (x v : EuclideanSpace ℝ (Fin D)) (α : ℝ) : hfLineObj fHF x v α = fHF (x - α • v) := rfl

/-- At `α = 0`, the 1D high-fidelity line objective equals `fHF x`. -/
@[simp, grind =]
theorem hfLineObj_zero (fHF : EuclideanSpace ℝ (Fin D) → ℝ) (x v : EuclideanSpace ℝ (Fin D)) :
    hfLineObj fHF x v 0 = fHF x := by simp [hfLineObj_def]

/-- Along the zero direction `v = 0`, `hfLineObj fHF x 0 α` is constantly `fHF x`. -/
@[simp, grind =]
theorem hfLineObj_zero_dir (fHF : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (α : ℝ) :
    hfLineObj fHF x 0 α = fHF x := by simp [hfLineObj_def]

/-- Bi-fidelity discrepancy function `d(x) = f^HF(x) - ρ * f^LF(x)`. -/
def bfResidual (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : ℝ := fHF x - ρ * fLF x

/-- Defining formula for `bfResidual`. -/
theorem bfResidual_def (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : bfResidual fHF fLF ρ x = fHF x - ρ * fLF x := rfl

/-- When `ρ = 0`, `bfResidual` reduces to `fHF`. -/
@[simp, grind =] theorem bfResidual_zero_scale (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ)
    (x : EuclideanSpace ℝ (Fin D)) : bfResidual fHF fLF 0 x = fHF x := by simp [bfResidual_def]

/-- 1D bi-fidelity residual slice `ψ_k(α) = f^HF(x - α • v) - ρ * f^LF(x - α • v)`. -/
def bfLineResidual (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ) (ρ : ℝ)
    (x v : EuclideanSpace ℝ (Fin D)) (α : ℝ) : ℝ := bfResidual fHF fLF ρ (x - α • v)

/-- Defining formula for `bfLineResidual`. -/
theorem bfLineResidual_def (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ) (ρ : ℝ)
    (x v : EuclideanSpace ℝ (Fin D)) (α : ℝ) :
    bfLineResidual fHF fLF ρ x v α = bfResidual fHF fLF ρ (x - α • v) := rfl

/-- At `α = 0`, `bfLineResidual` evaluates to `bfResidual fHF fLF ρ x`. -/
@[simp, grind =] theorem bfLineResidual_zero (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ) (ρ : ℝ)
    (x v : EuclideanSpace ℝ (Fin D)) :
    bfLineResidual fHF fLF ρ x v 0 = bfResidual fHF fLF ρ x := by simp [bfLineResidual_def]

/-- Along the zero direction `v = 0`, `bfLineResidual` is constantly `bfResidual fHF fLF ρ x`. -/
@[simp, grind =] theorem bfLineResidual_zero_dir (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (α : ℝ) :
    bfLineResidual fHF fLF ρ x 0 α = bfResidual fHF fLF ρ x := by simp [bfLineResidual_def]

/-- Expansion of `bfLineResidual` in terms of `hfLineObj` and `fLF`. -/
theorem bfLineResidual_eq_sub (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ) (ρ : ℝ)
    (x v : EuclideanSpace ℝ (Fin D)) (α : ℝ) :
    bfLineResidual fHF fLF ρ x v α = hfLineObj fHF x v α - ρ * fLF (x - α • v) := rfl

end BasicDefs

/-! ### Piecewise-linear 1D interpolation and Lipschitz approximation bound -/

section PiecewiseLinear

/-- Piecewise-linear interpolant of `ψ : ℝ → ℝ` on `[0, αMax]` using `n` equispaced subintervals
of width `h = αMax / n`. -/
def pwlInterpolant (ψ : ℝ → ℝ) (αMax : ℝ) (n : ℕ) (α : ℝ) : ℝ :=
  let h := αMax / (n : ℝ)
  let j := min ⌊α / h⌋.toNat (n - 1)
  let t := (α - (j : ℝ) * h) / h
  (1 - t) * ψ ((j : ℝ) * h) + t * ψ (((j + 1 : ℕ) : ℝ) * h)

/-- Defining formula for `pwlInterpolant`. -/
theorem pwlInterpolant_def (ψ : ℝ → ℝ) (αMax : ℝ) (n : ℕ) (α : ℝ) :
    pwlInterpolant ψ αMax n α =
      let h := αMax / (n : ℝ)
      let j := min ⌊α / h⌋.toNat (n - 1)
      let t := (α - (j : ℝ) * h) / h
      (1 - t) * ψ ((j : ℝ) * h) + t * ψ (((j + 1 : ℕ) : ℝ) * h) := rfl

/-- At the left endpoint `α = 0`, `pwlInterpolant ψ αMax n 0 = ψ 0`. -/
@[simp, grind =] theorem pwlInterpolant_zero (ψ : ℝ → ℝ) (αMax : ℝ) (n : ℕ) :
    pwlInterpolant ψ αMax n 0 = ψ 0 := by simp [pwlInterpolant_def]

/-- Piecewise-linear interpolation reproduces constant functions identically. -/
@[simp] theorem pwlInterpolant_const (c αMax : ℝ) (n : ℕ) (α : ℝ) :
    pwlInterpolant (fun _ ↦ c) αMax n α = c := by
  dsimp only [pwlInterpolant]; ring

/-- At the right endpoint `α = αMax` (`0 < αMax`, `1 ≤ n`),
`pwlInterpolant ψ αMax n αMax = ψ αMax`. -/
@[simp] theorem pwlInterpolant_self (ψ : ℝ → ℝ) {αMax : ℝ} {n : ℕ}
    (hαMax : 0 < αMax) (hn : 1 ≤ n) :
    pwlInterpolant ψ αMax n αMax = ψ αMax := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  have hh_pos : 0 < αMax / (n : ℝ) := div_pos hαMax hn_pos
  have hdiv : αMax / (αMax / (n : ℝ)) = ((n : ℤ) : ℝ) := by
    rw [Int.cast_natCast, div_div_cancel₀ hαMax.ne']
  have hfloor : ⌊αMax / (αMax / (n : ℝ))⌋.toNat = n := by
    rw [hdiv, Int.floor_intCast, Int.toNat_natCast]
  have hmin : min ⌊αMax / (αMax / (n : ℝ))⌋.toNat (n - 1) = n - 1 := by
    rw [hfloor]; exact Nat.min_eq_right (Nat.sub_le n 1)
  have hj1 : ((n - 1 + 1 : ℕ) : ℝ) * (αMax / (n : ℝ)) = αMax := by
    rw [Nat.sub_add_cancel hn, mul_div_cancel₀ _ hn_pos.ne']
  have ht : (αMax - ((n - 1 : ℕ) : ℝ) * (αMax / (n : ℝ))) / (αMax / (n : ℝ)) = 1 := by
    have hnum : αMax - ((n - 1 : ℕ) : ℝ) * (αMax / (n : ℝ)) = αMax / (n : ℝ) := by
      rw [Nat.cast_sub hn, Nat.cast_one]
      calc
        αMax - ((n : ℝ) - 1) * (αMax / (n : ℝ))
            = (n : ℝ) * (αMax / (n : ℝ)) - ((n : ℝ) - 1) * (αMax / (n : ℝ)) := by
              rw [mul_div_cancel₀ _ hn_pos.ne']
        _ = αMax / (n : ℝ) := by ring
    rw [hnum, div_self hh_pos.ne']
  dsimp only [pwlInterpolant]; rw [hmin, ht, hj1]; ring

/-- At every equispaced grid node `j * (αMax / n)` (`0 < αMax`, `1 ≤ n`, `j ≤ n`),
`pwlInterpolant` agrees with `ψ`. -/
@[simp] theorem pwlInterpolant_node (ψ : ℝ → ℝ) {αMax : ℝ} {n j : ℕ}
    (hαMax : 0 < αMax) (hn : 1 ≤ n) (hj : j ≤ n) :
    pwlInterpolant ψ αMax n ((j : ℝ) * (αMax / (n : ℝ))) = ψ ((j : ℝ) * (αMax / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  rcases hj.eq_or_lt with rfl | hj_lt
  · rw [mul_div_cancel₀ _ hn_pos.ne']
    exact pwlInterpolant_self ψ hαMax hn
  · have hh_pos : 0 < αMax / (n : ℝ) := div_pos hαMax hn_pos
    have hj_le_sub : j ≤ n - 1 := Nat.le_sub_one_of_lt hj_lt
    have hdiv : ((j : ℝ) * (αMax / (n : ℝ))) / (αMax / (n : ℝ)) = ((j : ℤ) : ℝ) := by
      rw [Int.cast_natCast, mul_div_cancel_right₀ _ hh_pos.ne']
    have hfloor : ⌊((j : ℝ) * (αMax / (n : ℝ))) / (αMax / (n : ℝ))⌋.toNat = j := by
      rw [hdiv, Int.floor_intCast, Int.toNat_natCast]
    have hmin : min ⌊((j : ℝ) * (αMax / (n : ℝ))) / (αMax / (n : ℝ))⌋.toNat (n - 1) = j := by
      rw [hfloor]; exact Nat.min_eq_left hj_le_sub
    dsimp only [pwlInterpolant]
    rw [hmin, sub_self, zero_div, sub_zero, one_mul, zero_mul, add_zero]

/-- On the `j`-th closed subinterval `[j * h, (j + 1) * h]` (`0 < αMax`, `1 ≤ n`, `j < n`,
`h = αMax / n`), `pwlInterpolant` equals the affine combination of the endpoint values `ψ (j * h)`
and `ψ ((j + 1) * h)`. -/
theorem pwlInterpolant_eq_on_subinterval (ψ : ℝ → ℝ) {αMax α : ℝ} {n j : ℕ}
    (hαMax : 0 < αMax) (hn : 1 ≤ n) (hj : j < n)
    (hα : α ∈ Icc ((j : ℝ) * (αMax / (n : ℝ))) (((j + 1 : ℕ) : ℝ) * (αMax / (n : ℝ)))) :
    pwlInterpolant ψ αMax n α =
      ((((j + 1 : ℕ) : ℝ) * (αMax / (n : ℝ)) - α) / (αMax / (n : ℝ))) *
          ψ ((j : ℝ) * (αMax / (n : ℝ))) +
        ((α - (j : ℝ) * (αMax / (n : ℝ))) / (αMax / (n : ℝ))) *
          ψ (((j + 1 : ℕ) : ℝ) * (αMax / (n : ℝ))) := by
  have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
  set h := αMax / (n : ℝ)
  have hh_pos : 0 < h := div_pos hαMax hn_pos
  rcases hα.2.eq_or_lt with rfl | hα_lt
  · rw [pwlInterpolant_node ψ hαMax hn (Nat.succ_le_of_lt hj), sub_self, zero_div, zero_mul,
      zero_add]
    have hstep : (((j + 1 : ℕ) : ℝ) * h - (j : ℝ) * h) / h = 1 := by
      have hnum : ((j + 1 : ℕ) : ℝ) * h - (j : ℝ) * h = h := by push_cast; ring
      rw [hnum, div_self hh_pos.ne']
    rw [hstep, one_mul]
  · have hj_le_sub : j ≤ n - 1 := Nat.le_sub_one_of_lt hj
    have hlow : ((j : ℤ) : ℝ) ≤ α / h := by
      rw [Int.cast_natCast, le_div_iff₀ hh_pos]
      exact hα.1
    have hupp : α / h < ((j : ℤ) : ℝ) + 1 := by
      rw [Int.cast_natCast, div_lt_iff₀ hh_pos]
      exact hα_lt.trans_eq (by push_cast; ring)
    have hfloor : ⌊α / h⌋.toNat = j := by
      rw [Int.floor_eq_iff.2 ⟨hlow, hupp⟩, Int.toNat_natCast]
    have hmin : min ⌊α / h⌋.toNat (n - 1) = j := by
      rw [hfloor]; exact Nat.min_eq_left hj_le_sub
    dsimp only [pwlInterpolant]
    change (let j' := min ⌊α / h⌋.toNat (n - 1)
      let t := (α - (j' : ℝ) * h) / h
      (1 - t) * ψ ((j' : ℝ) * h) + t * ψ (((j' + 1 : ℕ) : ℝ) * h)) = _
    dsimp only
    rw [hmin]
    have h1t : 1 - (α - (j : ℝ) * h) / h = (((j + 1 : ℕ) : ℝ) * h - α) / h := by
      have hh_ne : h ≠ 0 := hh_pos.ne'
      push_cast; field_simp; ring
    rw [h1t]

/-- Single-interval (`n = 1`) linear interpolation formula on `[0, αMax]`:
`pwlInterpolant ψ αMax 1 α = (αMax - α) / αMax * ψ 0 + α / αMax * ψ αMax`. -/
theorem pwlInterpolant_one (ψ : ℝ → ℝ) {αMax : ℝ} (hαMax : 0 < αMax) (α : ℝ) :
    pwlInterpolant ψ αMax 1 α = (αMax - α) / αMax * ψ 0 + α / αMax * ψ αMax := by
  dsimp only [pwlInterpolant]
  simp only [Nat.cast_one, div_one, tsub_self, min_eq_right (Nat.zero_le _), Nat.cast_zero,
    zero_mul, sub_zero, zero_add, one_mul]
  rw [show 1 - α / αMax = (αMax - α) / αMax by rw [sub_div, div_self hαMax.ne']]

/-- **1D piecewise-linear Lipschitz interpolation error bound.** If `ψ` is `W`-Lipschitz on
`[0, αMax]` (`0 ≤ W`, `0 ≤ αMax`, `1 ≤ n`), then for every `α ∈ Set.Icc 0 αMax`,
`|pwlInterpolant ψ αMax n α - ψ α| ≤ W * αMax / (2 * n)`. -/
theorem abs_pwlInterpolant_sub_le {ψ : ℝ → ℝ} {W αMax : ℝ} {n : ℕ} {α : ℝ}
    (hW : 0 ≤ W) (hαMax : 0 ≤ αMax) (hn : 1 ≤ n)
    (hLip : ∀ a ∈ Icc 0 αMax, ∀ b ∈ Icc 0 αMax, |ψ a - ψ b| ≤ W * |a - b|)
    (hα : α ∈ Icc 0 αMax) :
    |pwlInterpolant ψ αMax n α - ψ α| ≤ W * αMax / (2 * (n : ℝ)) := by
  rcases hαMax.eq_or_lt with rfl | hαMax_pos
  · have hα0 : α = 0 := le_antisymm hα.2 hα.1
    subst hα0; simp
  · have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hn)
    set h := αMax / (n : ℝ)
    have hh_pos : 0 < h := div_pos hαMax_pos hn_pos
    set j := min ⌊α / h⌋.toNat (n - 1)
    set t := (α - (j : ℝ) * h) / h
    have hj_le : j ≤ n - 1 := Nat.min_le_right _ _
    have hj1_le : j + 1 ≤ n := Nat.add_le_of_le_sub hn hj_le
    have hnh : (n : ℝ) * h = αMax := mul_div_cancel₀ αMax hn_pos.ne'
    have haj_nonneg : 0 ≤ (j : ℝ) * h := mul_nonneg (Nat.cast_nonneg j) hh_pos.le
    have haj1_le : ((j + 1 : ℕ) : ℝ) * h ≤ αMax :=
      (mul_le_mul_of_nonneg_right (Nat.cast_le.2 hj1_le) hh_pos.le).trans_eq hnh
    have haj_le_aj1 : (j : ℝ) * h ≤ ((j + 1 : ℕ) : ℝ) * h :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.2 (Nat.le_succ j)) hh_pos.le
    have haj_mem : (j : ℝ) * h ∈ Icc 0 αMax := ⟨haj_nonneg, haj_le_aj1.trans haj1_le⟩
    have haj1_mem : ((j + 1 : ℕ) : ℝ) * h ∈ Icc 0 αMax :=
      ⟨haj_nonneg.trans haj_le_aj1, haj1_le⟩
    have hfloor_nonneg : 0 ≤ ⌊α / h⌋ := Int.floor_nonneg.2 (div_nonneg hα.1 hh_pos.le)
    have htoNat_cast : ((⌊α / h⌋.toNat : ℕ) : ℝ) = (⌊α / h⌋ : ℝ) := by
      rw [← Int.cast_natCast, Int.toNat_of_nonneg hfloor_nonneg]
    have haj_le_α : (j : ℝ) * h ≤ α := by
      have hj_le_fl : (j : ℝ) ≤ ((⌊α / h⌋.toNat : ℕ) : ℝ) := Nat.cast_le.2 (Nat.min_le_left _ _)
      exact (le_div_iff₀ hh_pos).1 (hj_le_fl.trans (htoNat_cast.trans_le (Int.floor_le (α / h))))
    have hα_le_aj1 : α ≤ ((j + 1 : ℕ) : ℝ) * h := by
      by_cases hlt : ⌊α / h⌋.toNat ≤ n - 1
      · have hj_eq : j = ⌊α / h⌋.toNat := Nat.min_eq_left hlt
        have hlt1 : α / h < ((j + 1 : ℕ) : ℝ) := by
          rw [hj_eq, Nat.cast_add, Nat.cast_one, htoNat_cast]; exact Int.lt_floor_add_one (α / h)
        exact ((div_lt_iff₀ hh_pos).1 hlt1).le
      · have hj_eq : j = n - 1 := Nat.min_eq_right (Nat.le_of_not_le hlt)
        have hj1_eq : j + 1 = n := by rw [hj_eq, Nat.sub_add_cancel hn]
        rw [hj1_eq, hnh]; exact hα.2
    have ht_nonneg : 0 ≤ t := div_nonneg (sub_nonneg.2 haj_le_α) hh_pos.le
    have ht_le_one : t ≤ 1 := by
      rw [div_le_iff₀ hh_pos, one_mul, sub_le_iff_le_add]
      exact hα_le_aj1.trans_eq (by push_cast; ring)
    have h1t_nonneg : 0 ≤ 1 - t := sub_nonneg.2 ht_le_one
    have hdiff1 : α - (j : ℝ) * h = t * h := (div_mul_cancel₀ _ hh_pos.ne').symm
    have hdiff2 : ((j + 1 : ℕ) : ℝ) * h - α = (1 - t) * h := by push_cast; linarith
    have hdecomp : pwlInterpolant ψ αMax n α - ψ α =
        (1 - t) * (ψ ((j : ℝ) * h) - ψ α) + t * (ψ (((j + 1 : ℕ) : ℝ) * h) - ψ α) := by
      change (1 - t) * ψ ((j : ℝ) * h) + t * ψ (((j + 1 : ℕ) : ℝ) * h) - ψ α = _; ring
    have hlip1 : |ψ ((j : ℝ) * h) - ψ α| ≤ W * (t * h) := by
      have h1 := hLip ((j : ℝ) * h) haj_mem α hα
      rwa [abs_sub_comm ((j : ℝ) * h) α, abs_of_nonneg (sub_nonneg.2 haj_le_α), hdiff1] at h1
    have hlip2 : |ψ (((j + 1 : ℕ) : ℝ) * h) - ψ α| ≤ W * ((1 - t) * h) := by
      have h2 := hLip (((j + 1 : ℕ) : ℝ) * h) haj1_mem α hα
      rwa [abs_of_nonneg (sub_nonneg.2 hα_le_aj1), hdiff2] at h2
    have hquad : 2 * t * (1 - t) ≤ 1 / 2 := by linarith [sq_nonneg (2 * t - 1)]
    calc
      |pwlInterpolant ψ αMax n α - ψ α|
          = |(1 - t) * (ψ ((j : ℝ) * h) - ψ α) + t * (ψ (((j + 1 : ℕ) : ℝ) * h) - ψ α)| := by
            rw [hdecomp]
      _ ≤ |(1 - t) * (ψ ((j : ℝ) * h) - ψ α)| + |t * (ψ (((j + 1 : ℕ) : ℝ) * h) - ψ α)| :=
            abs_add_le _ _
      _ = (1 - t) * |ψ ((j : ℝ) * h) - ψ α| + t * |ψ (((j + 1 : ℕ) : ℝ) * h) - ψ α| := by
            rw [abs_mul, abs_mul, abs_of_nonneg h1t_nonneg, abs_of_nonneg ht_nonneg]
      _ ≤ (1 - t) * (W * (t * h)) + t * (W * ((1 - t) * h)) :=
            add_le_add (mul_le_mul_of_nonneg_left hlip1 h1t_nonneg)
              (mul_le_mul_of_nonneg_left hlip2 ht_nonneg)
      _ = W * h * (2 * t * (1 - t)) := by ring
      _ ≤ W * h * (1 / 2) := mul_le_mul_of_nonneg_left hquad (mul_nonneg hW hh_pos.le)
      _ = W * αMax / (2 * (n : ℝ)) := by dsimp only [h]; ring

end PiecewiseLinear

/-! ### 1D bi-fidelity surrogate and Lipschitz accuracy bounds -/

section BiFidelitySurrogate

variable {D : ℕ}

/-- Local 1D bi-fidelity surrogate
`φ̃_k(α; n) = ρ * f^LF(x - α • v) + pwlInterpolant (bfLineResidual f^HF f^LF ρ x v) αMax n α`. -/
def bfSurrogate (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ) (ρ : ℝ)
    (x v : EuclideanSpace ℝ (Fin D)) (αMax : ℝ) (n : ℕ) (α : ℝ) : ℝ :=
  ρ * fLF (x - α • v) + pwlInterpolant (bfLineResidual fHF fLF ρ x v) αMax n α

/-- Defining formula for `bfSurrogate`. -/
theorem bfSurrogate_def (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ) (ρ : ℝ)
    (x v : EuclideanSpace ℝ (Fin D)) (αMax : ℝ) (n : ℕ) (α : ℝ) :
    bfSurrogate fHF fLF ρ x v αMax n α =
      ρ * fLF (x - α • v) + pwlInterpolant (bfLineResidual fHF fLF ρ x v) αMax n α := rfl

/-- At `α = 0`, the bi-fidelity surrogate coincides with the high-fidelity value `fHF x`. -/
@[simp, grind =] theorem bfSurrogate_zero (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ) (ρ : ℝ)
    (x v : EuclideanSpace ℝ (Fin D)) (αMax : ℝ) (n : ℕ) :
    bfSurrogate fHF fLF ρ x v αMax n 0 = fHF x := by simp [bfSurrogate_def, bfResidual_def]

/-- Along the zero direction `v = 0`, `bfSurrogate` is constantly equal to `fHF x`. -/
@[simp, grind =] theorem bfSurrogate_zero_dir (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ) (ρ : ℝ)
    (x : EuclideanSpace ℝ (Fin D)) (αMax : ℝ) (n : ℕ) (α : ℝ) :
    bfSurrogate fHF fLF ρ x 0 αMax n α = fHF x := by
  have hconst : bfLineResidual fHF fLF ρ x 0 = fun _ ↦ bfResidual fHF fLF ρ x := by
    ext t; exact bfLineResidual_zero_dir fHF fLF ρ x t
  rw [bfSurrogate_def, hconst, pwlInterpolant_const, smul_zero, sub_zero, bfResidual_def]
  ring

/-- Exact cancellation of the low-fidelity term in the surrogate error:
`bfSurrogate fHF fLF ρ x v αMax n α - hfLineObj fHF x v α =
  pwlInterpolant (bfLineResidual fHF fLF ρ x v) αMax n α - bfLineResidual fHF fLF ρ x v α`. -/
theorem bfSurrogate_sub_hfLineObj (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ) (ρ : ℝ)
    (x v : EuclideanSpace ℝ (Fin D)) (αMax : ℝ) (n : ℕ) (α : ℝ) :
    bfSurrogate fHF fLF ρ x v αMax n α - hfLineObj fHF x v α =
      pwlInterpolant (bfLineResidual fHF fLF ρ x v) αMax n α - bfLineResidual fHF fLF ρ x v α := by
  rw [bfSurrogate_def, bfLineResidual_eq_sub]; ring

/-- Global `W`-Lipschitz condition on the bi-fidelity discrepancy
`d(x) = f^HF(x) - ρ * f^LF(x)` on `EuclideanSpace ℝ (Fin D)`. -/
def HasBiFidelityLipschitz (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ) (ρ W : ℝ) : Prop :=
  0 ≤ W ∧ ∀ x y : EuclideanSpace ℝ (Fin D),
    |bfResidual fHF fLF ρ x - bfResidual fHF fLF ρ y| ≤ W * ‖x - y‖

/-- Defining formula for `HasBiFidelityLipschitz`. -/
theorem hasBiFidelityLipschitz_def (fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ) (ρ W : ℝ) :
    HasBiFidelityLipschitz fHF fLF ρ W =
      (0 ≤ W ∧ ∀ x y : EuclideanSpace ℝ (Fin D),
        |bfResidual fHF fLF ρ x - bfResidual fHF fLF ρ y| ≤ W * ‖x - y‖) := rfl

/-- Unfolding equivalence for `HasBiFidelityLipschitz`. -/
@[simp, grind =] theorem hasBiFidelityLipschitz_iff
    {fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ} {ρ W : ℝ} :
    HasBiFidelityLipschitz fHF fLF ρ W ↔
      0 ≤ W ∧ ∀ x y : EuclideanSpace ℝ (Fin D),
        |bfResidual fHF fLF ρ x - bfResidual fHF fLF ρ y| ≤ W * ‖x - y‖ := Iff.rfl

/-- Under `HasBiFidelityLipschitz fHF fLF ρ W`, the 1D residual slice `bfLineResidual` along
direction `v` is `(W * ‖v‖)`-Lipschitz. -/
theorem abs_bfLineResidual_sub_le {fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ} {ρ W : ℝ}
    (h : HasBiFidelityLipschitz fHF fLF ρ W) (x v : EuclideanSpace ℝ (Fin D)) (a b : ℝ) :
    |bfLineResidual fHF fLF ρ x v a - bfLineResidual fHF fLF ρ x v b| ≤ W * ‖v‖ * |a - b| := by
  have h1 := h.2 (x - a • v) (x - b • v)
  have hnorm : ‖(x - a • v) - (x - b • v)‖ = |a - b| * ‖v‖ :=
    norm_iterativeDescentStep_sub_iterativeDescentStep x v a b
  rw [bfLineResidual_def, bfLineResidual_def]
  exact h1.trans_eq (by rw [hnorm]; ring)

/-- Alias for `abs_bfLineResidual_sub_le` in dot-notation namespace `HasBiFidelityLipschitz`. -/
theorem HasBiFidelityLipschitz.abs_bfLineResidual_sub_le
    {fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ} {ρ W : ℝ}
    (h : HasBiFidelityLipschitz fHF fLF ρ W) (x v : EuclideanSpace ℝ (Fin D)) (a b : ℝ) :
    |bfLineResidual fHF fLF ρ x v a - bfLineResidual fHF fLF ρ x v b| ≤ W * ‖v‖ * |a - b| :=
  Papers.arxiv_2505_00162.abs_bfLineResidual_sub_le h x v a b

/-- **Surrogate uniform error bound in terms of sample count `n`.** Under
`HasBiFidelityLipschitz fHF fLF ρ W`, for `0 ≤ αMax`, `1 ≤ n`, and `α ∈ Set.Icc 0 αMax`,
`|bfSurrogate fHF fLF ρ x v αMax n α - hfLineObj fHF x v α| ≤ W * ‖v‖ * αMax / (2 * n)`. -/
theorem abs_bfSurrogate_sub_hfLineObj_le
    {fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ} {ρ W αMax : ℝ} {n : ℕ} {α : ℝ}
    (hLip : HasBiFidelityLipschitz fHF fLF ρ W)
    (x v : EuclideanSpace ℝ (Fin D)) (hαMax : 0 ≤ αMax) (hn : 1 ≤ n) (hα : α ∈ Icc 0 αMax) :
    |bfSurrogate fHF fLF ρ x v αMax n α - hfLineObj fHF x v α| ≤
      W * ‖v‖ * αMax / (2 * (n : ℝ)) := by
  rw [bfSurrogate_sub_hfLineObj]
  exact abs_pwlInterpolant_sub_le (mul_nonneg hLip.1 (norm_nonneg v)) hαMax hn
    (fun a _ b _ ↦ hLip.abs_bfLineResidual_sub_le x v a b) hα

/-- Literal sample-count lower bound displayed in the source paper (guarded at `v = 0`):
`1 ≤ n ∧ (v ≠ 0 → W * L * (1 + c) * αMax / (c * β * ‖v‖ ^ 2) ≤ n)`. -/
def BiFidelitySampleBoundPaper (W L c β αMax : ℝ) (v : EuclideanSpace ℝ (Fin D)) (n : ℕ) : Prop :=
  1 ≤ n ∧ (v ≠ 0 → W * L * (1 + c) * αMax / (c * β * ‖v‖ ^ 2) ≤ (n : ℝ))

/-- Defining formula for `BiFidelitySampleBoundPaper`. -/
theorem biFidelitySampleBoundPaper_def (W L c β αMax : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) (n : ℕ) :
    BiFidelitySampleBoundPaper W L c β αMax v n =
      (1 ≤ n ∧ (v ≠ 0 → W * L * (1 + c) * αMax / (c * β * ‖v‖ ^ 2) ≤ (n : ℝ))) := rfl

/-- Unfolding equivalence for `BiFidelitySampleBoundPaper`. -/
@[simp, grind =] theorem biFidelitySampleBoundPaper_iff {W L c β αMax : ℝ}
    {v : EuclideanSpace ℝ (Fin D)} {n : ℕ} :
    BiFidelitySampleBoundPaper W L c β αMax v n ↔
      1 ≤ n ∧ (v ≠ 0 → W * L * (1 + c) * αMax / (c * β * ‖v‖ ^ 2) ≤ (n : ℝ)) := Iff.rfl

/-- Division-free characterization of `BiFidelitySampleBoundPaper` when `0 < c` and `0 < β`. -/
theorem biFidelitySampleBoundPaper_iff_mul {W L c β αMax : ℝ}
    {v : EuclideanSpace ℝ (Fin D)} {n : ℕ} (hc : 0 < c) (hβ : 0 < β) :
    BiFidelitySampleBoundPaper W L c β αMax v n ↔
      1 ≤ n ∧ (v ≠ 0 → W * L * (1 + c) * αMax ≤ (n : ℝ) * (c * β * ‖v‖ ^ 2)) := by
  rw [biFidelitySampleBoundPaper_iff]
  refine and_congr_right' (forall_congr' fun hv ↦ ?_)
  exact div_le_iff₀ (mul_pos (mul_pos hc hβ) (sq_pos_of_pos (norm_pos_iff.2 hv)))

/-- Norm-consistent sample-count lower bound for general unnormalized search directions `v`
(guarded at `v = 0`): `1 ≤ n ∧ (v ≠ 0 → W * L * (1 + c) * αMax / (c * β * ‖v‖) ≤ n)`. -/
def BiFidelitySampleBound (W L c β αMax : ℝ) (v : EuclideanSpace ℝ (Fin D)) (n : ℕ) : Prop :=
  1 ≤ n ∧ (v ≠ 0 → W * L * (1 + c) * αMax / (c * β * ‖v‖) ≤ (n : ℝ))

/-- Defining formula for `BiFidelitySampleBound`. -/
theorem biFidelitySampleBound_def (W L c β αMax : ℝ) (v : EuclideanSpace ℝ (Fin D)) (n : ℕ) :
    BiFidelitySampleBound W L c β αMax v n =
      (1 ≤ n ∧ (v ≠ 0 → W * L * (1 + c) * αMax / (c * β * ‖v‖) ≤ (n : ℝ))) := rfl

/-- Unfolding equivalence for `BiFidelitySampleBound`. -/
@[simp, grind =] theorem biFidelitySampleBound_iff {W L c β αMax : ℝ}
    {v : EuclideanSpace ℝ (Fin D)} {n : ℕ} :
    BiFidelitySampleBound W L c β αMax v n ↔
      1 ≤ n ∧ (v ≠ 0 → W * L * (1 + c) * αMax / (c * β * ‖v‖) ≤ (n : ℝ)) := Iff.rfl

/-- Division-free characterization of `BiFidelitySampleBound` when `0 < c` and `0 < β`. -/
theorem biFidelitySampleBound_iff_mul {W L c β αMax : ℝ}
    {v : EuclideanSpace ℝ (Fin D)} {n : ℕ} (hc : 0 < c) (hβ : 0 < β) :
    BiFidelitySampleBound W L c β αMax v n ↔
      1 ≤ n ∧ (v ≠ 0 → W * L * (1 + c) * αMax ≤ (n : ℝ) * (c * β * ‖v‖)) := by
  rw [biFidelitySampleBound_iff]
  refine and_congr_right' (forall_congr' fun hv ↦ ?_)
  exact div_le_iff₀ (mul_pos (mul_pos hc hβ) (norm_pos_iff.2 hv))

/-- For unit search directions `‖v‖ = 1`, `BiFidelitySampleBound` and `BiFidelitySampleBoundPaper`
are equivalent. -/
theorem biFidelitySampleBound_iff_paper_of_norm_eq_one {W L c β αMax : ℝ}
    {v : EuclideanSpace ℝ (Fin D)} {n : ℕ} (hv : ‖v‖ = 1) :
    BiFidelitySampleBound W L c β αMax v n ↔ BiFidelitySampleBoundPaper W L c β αMax v n := by
  simp [BiFidelitySampleBound, BiFidelitySampleBoundPaper, hv]

/-- When `‖v‖ ≤ 1` (and parameters are nonnegative), `BiFidelitySampleBoundPaper` implies
`BiFidelitySampleBound`. -/
theorem BiFidelitySampleBoundPaper.to_biFidelitySampleBound_of_norm_le_one
    {W L c β αMax : ℝ} {v : EuclideanSpace ℝ (Fin D)} {n : ℕ}
    (h : BiFidelitySampleBoundPaper W L c β αMax v n)
    (hW : 0 ≤ W) (hL : 0 ≤ L) (hc : 0 < c) (hβ : 0 < β) (hαMax : 0 ≤ αMax) (hv : ‖v‖ ≤ 1) :
    BiFidelitySampleBound W L c β αMax v n := by
  refine ⟨h.1, fun hv0 ↦ ?_⟩
  have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv0
  have hnum : 0 ≤ W * L * (1 + c) * αMax := by positivity
  have hden_le : c * β * ‖v‖ ^ 2 ≤ c * β * ‖v‖ := by
    rw [sq]
    have h1 : ‖v‖ * ‖v‖ ≤ 1 * ‖v‖ := mul_le_mul_of_nonneg_right hv hv_pos.le
    rw [one_mul] at h1; exact mul_le_mul_of_nonneg_left h1 (mul_pos hc hβ).le
  have hden_pos : 0 < c * β * ‖v‖ ^ 2 := mul_pos (mul_pos hc hβ) (sq_pos_of_pos hv_pos)
  exact (div_le_div_of_nonneg_left hnum hden_pos hden_le).trans (h.2 hv0)

/-- Canonical integer sample count `max 1 ⌈W * L * (1 + c) * αMax / (c * β * ‖v‖)⌉₊` satisfying
`BiFidelitySampleBound`. -/
def canonicalSampleCount (W L c β αMax : ℝ) (v : EuclideanSpace ℝ (Fin D)) : ℕ :=
  max 1 ⌈W * L * (1 + c) * αMax / (c * β * ‖v‖)⌉₊

/-- Defining formula for `canonicalSampleCount`. -/
theorem canonicalSampleCount_def (W L c β αMax : ℝ) (v : EuclideanSpace ℝ (Fin D)) :
    canonicalSampleCount W L c β αMax v =
      max 1 ⌈W * L * (1 + c) * αMax / (c * β * ‖v‖)⌉₊ := rfl

/-- Along the zero direction `v = 0`, `canonicalSampleCount` equals `1`. -/
@[simp, grind =] theorem canonicalSampleCount_zero_dir (W L c β αMax : ℝ) :
    canonicalSampleCount W L c β αMax (0 : EuclideanSpace ℝ (Fin D)) = 1 := by
  simp [canonicalSampleCount_def]

/-- `canonicalSampleCount W L c β αMax v` unconditionally satisfies `BiFidelitySampleBound`. -/
theorem biFidelitySampleBound_canonicalSampleCount (W L c β αMax : ℝ)
    (v : EuclideanSpace ℝ (Fin D)) :
    BiFidelitySampleBound W L c β αMax v (canonicalSampleCount W L c β αMax v) :=
  ⟨le_max_left _ _, imp_intro ((Nat.le_ceil _).trans (Nat.cast_le.2 (le_max_right _ _)))⟩

/-- Three-term minimum `min (c / ((1 + c)^2 * L)) (min (c * β / ((1 + c) * L)) (β * αMax))`
appearing in the bi-fidelity surrogate accuracy bound. -/
def surrogateBoundMin (L c β αMax : ℝ) : ℝ :=
  min (c / ((1 + c) ^ 2 * L)) (min (c * β / ((1 + c) * L)) (β * αMax))

/-- Defining formula for `surrogateBoundMin`. -/
theorem surrogateBoundMin_def (L c β αMax : ℝ) :
    surrogateBoundMin L c β αMax =
      min (c / ((1 + c) ^ 2 * L)) (min (c * β / ((1 + c) * L)) (β * αMax)) := rfl

/-- Under the line-search parameter conditions `0 < L`, `0 < c < 1`, `0 ≤ β ≤ 1 / 2`, and
`c / ((1 + c) * L) ≤ αMax`, the three-term minimum `surrogateBoundMin L c β αMax` equals its middle
term `c * β / ((1 + c) * L)`. -/
theorem surrogateBoundMin_eq {L c β αMax : ℝ}
    (hL : 0 < L) (hc : 0 < c) (hc1 : c < 1) (hβ0 : 0 ≤ β) (hβ : β ≤ 1 / 2)
    (hαMax : c / ((1 + c) * L) ≤ αMax) :
    surrogateBoundMin L c β αMax = c * β / ((1 + c) * L) := by
  rw [surrogateBoundMin_def]
  have h1c : 0 < 1 + c := by linarith
  have hmin2 : min (c * β / ((1 + c) * L)) (β * αMax) = c * β / ((1 + c) * L) := by
    refine min_eq_left ?_
    have hmul := mul_le_mul_of_nonneg_left hαMax hβ0
    exact (by ring : c * β / ((1 + c) * L) = β * (c / ((1 + c) * L))).trans_le hmul
  rw [hmin2]; refine min_eq_right ?_
  have hβ1c : β * (1 + c) ≤ 1 := by nlinarith
  have hdiv : c * β / ((1 + c) * L) = c * (β * (1 + c)) / ((1 + c) ^ 2 * L) := by
    have h1c_ne : 1 + c ≠ 0 := h1c.ne'; field_simp
  rw [hdiv]
  have hden2 : 0 < (1 + c) ^ 2 * L := mul_pos (sq_pos_of_pos h1c) hL
  exact div_le_div_of_nonneg_right ((mul_le_mul_of_nonneg_left hβ1c hc.le).trans_eq (mul_one c))
    hden2.le

/-- **Bi-fidelity 1D surrogate accuracy bound.** Under `HasBiFidelityLipschitz fHF fLF ρ W` and
`BiFidelitySampleBound W L c β αMax v n`, for every `α ∈ Set.Icc 0 αMax`,
`|bfSurrogate fHF fLF ρ x v αMax n α - hfLineObj fHF x v α| ≤ c * β * ‖v‖ ^ 2 / (2 * (1 + c) * L)`
and is at most `‖v‖ ^ 2 / 2 * surrogateBoundMin L c β αMax`. -/
theorem abs_bfSurrogate_sub_hfLineObj_le_of_biFidelitySampleBound
    {fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ} {ρ W L c β αMax : ℝ}
    {x v : EuclideanSpace ℝ (Fin D)} {n : ℕ} {α : ℝ}
    (hLip : HasBiFidelityLipschitz fHF fLF ρ W) (hn : BiFidelitySampleBound W L c β αMax v n)
    (hL : 0 < L) (hc : 0 < c) (hc1 : c < 1) (hβ : 0 < β) (hβ_half : β ≤ 1 / 2)
    (hαMax : c / ((1 + c) * L) ≤ αMax) (hα : α ∈ Icc 0 αMax) :
    |bfSurrogate fHF fLF ρ x v αMax n α - hfLineObj fHF x v α| ≤
        ‖v‖ ^ 2 / 2 * surrogateBoundMin L c β αMax ∧
      |bfSurrogate fHF fLF ρ x v αMax n α - hfLineObj fHF x v α| ≤
        c * β * ‖v‖ ^ 2 / (2 * (1 + c) * L) := by
  have h1c : 0 < 1 + c := by linarith
  have hαMax_pos : 0 < αMax := (div_pos hc (mul_pos h1c hL)).trans_le hαMax
  have hmain : |bfSurrogate fHF fLF ρ x v αMax n α - hfLineObj fHF x v α| ≤
      c * β * ‖v‖ ^ 2 / (2 * (1 + c) * L) := by
    by_cases hv : v = 0
    · subst hv; simp
    · have hv_pos : 0 < ‖v‖ := norm_pos_iff.2 hv
      have hbase := abs_bfSurrogate_sub_hfLineObj_le hLip x v hαMax_pos.le hn.1 hα
      have hn_pos : (0 : ℝ) < (n : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hn.1)
      have hmul : W * L * (1 + c) * αMax ≤ (n : ℝ) * (c * β * ‖v‖) :=
        ((biFidelitySampleBound_iff_mul hc hβ).1 hn).2 hv
      have hmul2 : (W * ‖v‖ * αMax) * (2 * (1 + c) * L) ≤ (c * β * ‖v‖ ^ 2) * (2 * (n : ℝ)) := by
        have h := mul_le_mul_of_nonneg_right hmul (mul_nonneg zero_le_two hv_pos.le); linarith
      have hdiv : W * ‖v‖ * αMax / (2 * (n : ℝ)) ≤ c * β * ‖v‖ ^ 2 / (2 * (1 + c) * L) :=
        (div_le_div_iff₀ (mul_pos two_pos hn_pos) (mul_pos (mul_pos two_pos h1c) hL)).2 hmul2
      exact hbase.trans hdiv
  refine ⟨?_, hmain⟩
  rw [surrogateBoundMin_eq hL hc hc1 hβ.le hβ_half hαMax]
  have h1c_ne : 1 + c ≠ 0 := h1c.ne'
  have hL_ne : L ≠ 0 := hL.ne'
  exact hmain.trans_eq (by field_simp)

/-- **Bi-fidelity 1D surrogate accuracy under `BiFidelitySampleBoundPaper` when `‖v‖ ≤ 1`**
(in particular for normalized unit search directions `‖v‖ = 1`). -/
theorem abs_bfSurrogate_sub_hfLineObj_le_of_biFidelitySampleBoundPaper_of_norm_le_one
    {fHF fLF : EuclideanSpace ℝ (Fin D) → ℝ} {ρ W L c β αMax : ℝ}
    {x v : EuclideanSpace ℝ (Fin D)} {n : ℕ} {α : ℝ}
    (hLip : HasBiFidelityLipschitz fHF fLF ρ W)
    (hn : BiFidelitySampleBoundPaper W L c β αMax v n) (hv : ‖v‖ ≤ 1)
    (hL : 0 < L) (hc : 0 < c) (hc1 : c < 1) (hβ : 0 < β) (hβ_half : β ≤ 1 / 2)
    (hαMax : c / ((1 + c) * L) ≤ αMax) (hα : α ∈ Icc 0 αMax) :
    |bfSurrogate fHF fLF ρ x v αMax n α - hfLineObj fHF x v α| ≤
        ‖v‖ ^ 2 / 2 * surrogateBoundMin L c β αMax ∧
      |bfSurrogate fHF fLF ρ x v αMax n α - hfLineObj fHF x v α| ≤
        c * β * ‖v‖ ^ 2 / (2 * (1 + c) * L) := by
  have h1c : 0 < 1 + c := by linarith
  have hαMax_pos : 0 < αMax := (div_pos hc (mul_pos h1c hL)).trans_le hαMax
  exact abs_bfSurrogate_sub_hfLineObj_le_of_biFidelitySampleBound hLip
    (hn.to_biFidelitySampleBound_of_norm_le_one hLip.1 hL.le hc hβ hαMax_pos.le hv)
    hL hc hc1 hβ hβ_half hαMax hα

/-- **Smooth counterexample when `‖v_k‖ > 1` under the literal exponent in
`BiFidelitySampleBoundPaper`.** On `EuclideanSpace ℝ (Fin 1)`, the `C^∞` quadratic high-fidelity
objective `fHF y = ‖y‖ ^ 2 / 2` (`TauCeti.HasLipschitzGrad 1 fHF id`, attaining its global minimum
at `0`) and `C^∞` low-fidelity objective
`fLF y = ‖y‖ ^ 2 / 2 - (4 / (3 * π)) * sin ((π / 2) * y_0)` satisfy
`HasBiFidelityLipschitz fHF fLF 1 (2 / 3)` and
`BiFidelitySampleBoundPaper (2 / 3) 1 (1 / 2) (1 / 2) 1 x 1` at `x = (2)` (`‖x‖ = 2`), yet at
`α = 1 / 2 ∈ Set.Icc 0 1` the surrogate error exceeds
`c * β * ‖x‖ ^ 2 / (2 * (1 + c) * L) = 1 / 3`. -/
theorem exists_counterexample_surrogate_bound_paper_of_norm_gt_one :
    ∃ (fHF fLF : EuclideanSpace ℝ (Fin 1) → ℝ) (x : EuclideanSpace ℝ (Fin 1)),
      ContDiff ℝ ⊤ fHF ∧ ContDiff ℝ ⊤ fLF ∧
      TauCeti.HasLipschitzGrad 1 fHF id ∧ IsMinOn fHF univ 0 ∧
      HasBiFidelityLipschitz fHF fLF 1 (2 / 3) ∧
      BiFidelitySampleBoundPaper (2 / 3) 1 (1 / 2) (1 / 2) 1 x 1 ∧ ‖x‖ = 2 ∧
      (1 / 2 : ℝ) * (1 / 2) * ‖x‖ ^ 2 / (2 * (1 + 1 / 2) * 1) <
        |bfSurrogate fHF fLF 1 x x 1 1 (1 / 2) - hfLineObj fHF x x (1 / 2)| := by
  let fHF : EuclideanSpace ℝ (Fin 1) → ℝ := fun y ↦ ‖y‖ ^ 2 / 2
  let fLF : EuclideanSpace ℝ (Fin 1) → ℝ :=
    fun y ↦ ‖y‖ ^ 2 / 2 - (4 / (3 * Real.pi)) * Real.sin ((Real.pi / 2) * y.ofLp 0)
  let x : EuclideanSpace ℝ (Fin 1) := WithLp.toLp 2 (fun _ : Fin 1 ↦ (2 : ℝ))
  have hfHF_smooth : ContDiff ℝ ⊤ fHF := (contDiff_norm_sq ℝ).div_const 2
  have hcoord_smooth : ContDiff ℝ ⊤ (fun y : EuclideanSpace ℝ (Fin 1) ↦ y.ofLp 0) :=
    (EuclideanSpace.proj (0 : Fin 1) : EuclideanSpace ℝ (Fin 1) →L[ℝ] ℝ).contDiff
  have hfLF_smooth : ContDiff ℝ ⊤ fLF :=
    hfHF_smooth.sub
      (contDiff_const.mul (Real.contDiff_sin.comp (contDiff_const.mul hcoord_smooth)))
  have hres : ∀ y : EuclideanSpace ℝ (Fin 1),
      bfResidual fHF fLF 1 y = (4 / (3 * Real.pi)) * Real.sin ((Real.pi / 2) * y.ofLp 0) :=
    fun y ↦ by dsimp only [bfResidual, fHF, fLF]; ring
  have hx0 : x.ofLp 0 = 2 := rfl
  have hx_norm : ‖x‖ = 2 := by
    have hsq : ‖x‖ ^ 2 = 4 := by rw [PiLp.norm_sq_eq_of_L2]; simp [hx0]; norm_num
    nlinarith [norm_nonneg x]
  have hcoeff_pos : 0 < 4 / (3 * Real.pi) :=
    div_pos (by norm_num) (mul_pos (by norm_num) Real.pi_pos)
  have herr :
      |bfSurrogate fHF fLF 1 x x 1 1 (1 / 2) - hfLineObj fHF x x (1 / 2)| =
        4 / (3 * Real.pi) := by
    have hval :
        bfSurrogate fHF fLF 1 x x 1 1 (1 / 2) - hfLineObj fHF x x (1 / 2) =
          -(4 / (3 * Real.pi)) := by
      rw [bfSurrogate_sub_hfLineObj, pwlInterpolant_one _ zero_lt_one]
      simp only [bfLineResidual_def, hres, zero_smul, sub_zero, one_smul, sub_self,
        PiLp.zero_apply, hx0]
      have hhalf : (x - (1 / 2 : ℝ) • x).ofLp 0 = 1 := by
        change x.ofLp 0 - (1 / 2 : ℝ) * x.ofLp 0 = 1; rw [hx0]; ring
      have hpi2 : (Real.pi / 2) * (2 : ℝ) = Real.pi := by ring
      rw [hhalf, hpi2, mul_zero, mul_one, Real.sin_pi, Real.sin_zero, Real.sin_pi_div_two]
      ring
    rw [hval, abs_neg, abs_of_pos hcoeff_pos]
  refine ⟨fHF, fLF, x, hfHF_smooth, hfLF_smooth, TauCeti.hasLipschitzGrad_half_norm_sq,
    ?_, ?_, ?_, hx_norm, ?_⟩
  · intro y _; change ‖(0 : EuclideanSpace ℝ (Fin 1))‖ ^ 2 / 2 ≤ ‖y‖ ^ 2 / 2
    rw [norm_zero, zero_pow two_ne_zero]
    exact div_le_div_of_nonneg_right (sq_nonneg ‖y‖) zero_le_two
  · refine ⟨by norm_num, fun y z ↦ ?_⟩
    rw [hres y, hres z, ← mul_sub, abs_mul, abs_of_pos hcoeff_pos]
    have hsin := Real.abs_sin_sub_sin_le ((Real.pi / 2) * y.ofLp 0) ((Real.pi / 2) * z.ofLp 0)
    have hpi_half_pos : 0 < Real.pi / 2 := div_pos Real.pi_pos zero_lt_two
    rw [← mul_sub, abs_mul, abs_of_pos hpi_half_pos] at hsin
    have hcoord : |y.ofLp 0 - z.ofLp 0| ≤ ‖y - z‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - z) 0
    have hpi_ne : Real.pi ≠ 0 := Real.pi_pos.ne'
    calc
      4 / (3 * Real.pi) * |Real.sin (Real.pi / 2 * y.ofLp 0) - Real.sin (Real.pi / 2 * z.ofLp 0)|
          ≤ 4 / (3 * Real.pi) * (Real.pi / 2 * |y.ofLp 0 - z.ofLp 0|) :=
            mul_le_mul_of_nonneg_left hsin hcoeff_pos.le
      _ = (2 / 3 : ℝ) * |y.ofLp 0 - z.ofLp 0| := by field_simp; ring
      _ ≤ (2 / 3 : ℝ) * ‖y - z‖ := mul_le_mul_of_nonneg_left hcoord (by norm_num)
  · refine ⟨le_rfl, imp_intro ?_⟩
    rw [hx_norm]; norm_num
  · rw [herr, hx_norm]
    have hlt : (1 / 2 : ℝ) * (1 / 2) * 2 ^ 2 / (2 * (1 + 1 / 2) * 1) = 1 / 3 := by norm_num
    rw [hlt, lt_div_iff₀ (mul_pos (by norm_num) Real.pi_pos)]
    linarith [Real.pi_lt_four]

end BiFidelitySurrogate

end Papers.arxiv_2505_00162

end
