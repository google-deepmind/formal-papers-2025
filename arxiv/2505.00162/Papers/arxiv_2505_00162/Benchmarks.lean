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

public import PaperLib.LinearAlgebra.Matrix.CrossApproximation
public import PaperLib.Optimization.SteepestDescent.Quadratic
public import Mathlib.Algebra.Order.Star.Real
public import Mathlib.LinearAlgebra.Matrix.Rank
public import Papers.arxiv_2505_00162.BiFidelityConvergence

import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Analysis.Calculus.FDeriv.Linear
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse

/-!
# Benchmark Optimization Problems: Nesterov's Function and Kernel Ridge Regression

Formalization under standard Lean axioms of the two structured benchmark optimization problems
analyzed in the numerical experiments on `EuclideanSpace ℝ (Fin D)`: Nesterov's convex "worst
function in the world" with intrinsic dimension `r` (sum-of-squares and quadratic-core
representations, global minimizer and active-block coordinate uniqueness, convexity, `L`-smoothness,
closed-ball bi-fidelity residual Lipschitz bound for intrinsic-dimension pairs `(r_H, r_L)`, and an
end-to-end bi-fidelity line-search convergence witness with strictly positive residual Lipschitz
constant `W = 1 / 10 > 0` on `bfLineSearchTrajectory`) and the dual formulation of kernel ridge
regression with Nyström low-rank kernel surrogates (global optimality and uniqueness, operator-norm
smoothness, equivalence with `Matrix.nystromApprox`, exact recovery when landmark submatrix rank
matches full rank, symmetry, positive semidefiniteness, landmark-row exactness, rank-`l` upper
bounds, bi-fidelity residual cancellation, and closed-ball residual Lipschitz bounds).

## Main declarations

* `nesterovQuadCore`, `nesterovSumSqCore`, `nesterovSumSqCore_eq_div_four`,
  `nesterovWorstFunPaper`, `nesterovWorstFun`, `nesterovMinimizer`,
  `nesterovWorstFun_eq_sumSq_sub_minimizer`, `isMinOn_nesterovWorstFun_minimizer`,
  `nesterovWorstFun_eq_zero_iff`, `nesterovWorstFunPaper_minimizer_lt_zero`,
  `convexOn_nesterovWorstFun`, `nesterovGrad`, `hasLipschitzGrad_nesterovWorstFun`,
  `abs_nesterovWorstFun_sub_on_closedBall_le`:
  Nesterov's benchmark objective, exact sum-of-squares factorization around `nesterovMinimizer`,
  active-block coordinate uniqueness of global minimizers, sign-discrepancy witness, convexity,
  `L`-smoothness, and closed-ball residual Lipschitz bound for `(r_H, r_L)` bi-fidelity pairs.
* `exists_biFidelity_nesterov_convergence_witness`: end-to-end bi-fidelity convergence witness on
  `EuclideanSpace ℝ (Fin 2)` with smooth non-affine low-fidelity model, strictly positive residual
  Lipschitz constant `W = 1 / 10 > 0`, `canonicalSampleCount`, and `O(1 / (K + 1))` gradient-norm
  decay along `bfLineSearchTrajectory`.
* `kernelPredict`, `kernelRidgeDualObj`, `kernelRidgeDualMinimizer`,
  `isMinOn_kernelRidgeDualObj_minimizer`, `kernelRidgeDualGrad`,
  `hasLipschitzGrad_kernelRidgeDualObj`, `nystromKernelSurrogate`,
  `nystromKernelSurrogate_eq_nystromApprox`, `nystromKernelSurrogate_eq_self_of_rank_eq`,
  `isSymm_nystromKernelSurrogate`, `posSemidef_nystromKernelSurrogate`,
  `rank_nystromKernelSurrogate_le`, `kernelRidgeDualObj_sub_eq`,
  `abs_kernelRidgeDualObj_sub_on_closedBall_le`:
  dual kernel ridge regression objective, unique closed-form minimizer, gradient smoothness, Nyström
  low-rank kernel surrogate equivalence with `Matrix.nystromApprox` and structural properties, and
  closed-ball bi-fidelity residual Lipschitz bound.

## Source correspondence

Read against `main.tex` (arXiv:2505.00162v2):

* `\label{ssec:worst-function}`, `\label{eq:worst-function-def}`:
  `euclidCoord`, `euclidBasis`, `nesterovQuadCore`, `nesterovSumSqCore`,
  `nesterovSumSqCore_nonneg`, `nesterovSumSqCore_eq_div_four`, `nesterovSumSqCore_eq_zero_iff`,
  `nesterovWorstFunPaper`, `nesterovWorstFun`, `nesterovMinimizer`,
  `nesterovWorstFun_eq_sumSq_sub_minimizer`, `nesterovWorstFun_minimizer`,
  `nesterovWorstFun_nonneg`, `isMinOn_nesterovWorstFun_minimizer`, `nesterovWorstFun_eq_zero_iff`,
  `isMinOn_nesterovWorstFun_iff`, `nesterovWorstFunPaper_minimizer_lt_zero`,
  `convexOn_nesterovWorstFun`, `nesterovGrad`, `hasLipschitzGrad_nesterovWorstFun`,
  `abs_nesterovWorstFun_sub_on_closedBall_le`, `exists_biFidelity_nesterov_convergence_witness`.
* `\label{ssec:zo-for-ml}`,
  `\label{eq:kernel-ridge-opt}`:
  `kernelPredict`, `kernelRidgeDualObj`, `kernelRidgeDualMinimizer`,
  `posDef_add_smul_one_of_posSemidef`, `kernelRidgeDualObj_eq_quadSteepestObj`,
  `isMinOn_kernelRidgeDualObj_minimizer`, `kernelRidgeDualGrad`, `hasFDerivAt_kernelRidgeDualObj`,
  `hasLipschitzGrad_kernelRidgeDualObj`, `kernelRidgeDualGrad_minimizer`, `nystromKernelSurrogate`,
  `nystromKernelSurrogate_eq_nystromApprox`, `nystromKernelSurrogate_eq_self_of_rank_eq`,
  `isSymm_nystromKernelSurrogate`, `posSemidef_nystromKernelSurrogate`,
  `nystromKernelSurrogate_submatrix_rows`, `rank_nystromKernelSurrogate_le`,
  `rank_nystromKernelSurrogate_le_rank`, `kernelRidgeDualObj_sub_eq`,
  `norm_kernelRidgeDualGrad_sub_le`, `abs_kernelRidgeDualObj_sub_on_closedBall_le`.

## Formalization Notes

In `main.tex` (arXiv:2505.00162v2), Equation
`\label{eq:worst-function-def}` (line 652) prints `- L * r / (8 * (r + 1))` while stating on line
654 that the global minimum value is `0`. With the literal minus sign (`nesterovWorstFunPaper`),
the value at `0` is `- L * r / (8 * (r + 1)) < 0` and the global minimum is
`- L * r / (4 * (r + 1)) < 0` for `0 < L` and `1 ≤ r ≤ D`
(`nesterovWorstFunPaper_minimizer_lt_zero`), whereas `+ L * r / (8 * (r + 1))` (`nesterovWorstFun`)
attains global minimum `0` at `nesterovMinimizer D r`.
-/

@[expose] public section

noncomputable section

open Filter Set Topology
open scoped Matrix RealInnerProductSpace

namespace Papers.arxiv_2505_00162

/-! ### Nesterov's "worst function in the world" benchmark and bi-fidelity convergence witness -/

section NesterovWorstFunction

variable {D : ℕ}

/-- Zero-extended `0`-indexed coordinate `x_k` of `x : EuclideanSpace ℝ (Fin D)`. -/
def euclidCoord (x : EuclideanSpace ℝ (Fin D)) (k : ℕ) : ℝ :=
  if h : k < D then x.ofLp ⟨k, h⟩ else 0

/-- Defining formula for `euclidCoord`. -/
theorem euclidCoord_def (x : EuclideanSpace ℝ (Fin D)) (k : ℕ) :
    euclidCoord x k = if h : k < D then x.ofLp ⟨k, h⟩ else 0 := rfl

@[simp, grind =] theorem euclidCoord_coe (x : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    euclidCoord x i.val = x.ofLp i := by
  rw [euclidCoord_def]; split_ifs with h <;> [rfl; exact absurd i.isLt h]

@[simp, grind =] theorem euclidCoord_zero (k : ℕ) :
    euclidCoord (0 : EuclideanSpace ℝ (Fin D)) k = 0 := by simp [euclidCoord_def]

/-- Coordinate lookup distributes over vector subtraction. -/
theorem euclidCoord_sub (x y : EuclideanSpace ℝ (Fin D)) (k : ℕ) :
    euclidCoord (x - y) k = euclidCoord x k - euclidCoord y k := by
  dsimp only [euclidCoord]; split_ifs <;> [rfl; ring]

/-- Coordinate lookup distributes over affine combinations `a • x + b • y`. -/
theorem euclidCoord_smul_add_smul (a b : ℝ) (x y : EuclideanSpace ℝ (Fin D)) (k : ℕ) :
    euclidCoord (a • x + b • y) k = a * euclidCoord x k + b * euclidCoord y k := by
  dsimp only [euclidCoord]; split_ifs <;> [rfl; ring]

/-- Quadratic core `∑_{i < r} x_i^2 - ∑_{i + 1 < r} x_i x_{i+1}` of Nesterov's function. -/
def nesterovQuadCore (r : ℕ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin D ↦ i.val < r), (x.ofLp i) ^ 2 -
    ∑ i ∈ Finset.univ.filter (fun i : Fin D ↦ i.val + 1 < r), x.ofLp i * euclidCoord x (i.val + 1)

/-- Defining formula for `nesterovQuadCore`. -/
theorem nesterovQuadCore_def (r : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    nesterovQuadCore r x = ∑ i ∈ Finset.univ.filter (fun i : Fin D ↦ i.val < r), (x.ofLp i) ^ 2 -
      ∑ i ∈ Finset.univ.filter (fun i : Fin D ↦ i.val + 1 < r),
        x.ofLp i * euclidCoord x (i.val + 1) := rfl

@[simp, grind =] theorem nesterovQuadCore_zero (r : ℕ) :
    nesterovQuadCore r (0 : EuclideanSpace ℝ (Fin D)) = 0 := by simp [nesterovQuadCore_def]

/-- Sum-of-squares core `(x_0^2 + ∑_{i + 1 < r} (x_i - x_{i+1})^2 + x_{r-1}^2) / 8`. -/
def nesterovSumSqCore (r : ℕ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ((euclidCoord x 0) ^ 2 + (∑ i ∈ Finset.univ.filter (fun i : Fin D ↦ i.val + 1 < r),
      (x.ofLp i - euclidCoord x (i.val + 1)) ^ 2) + (euclidCoord x (r - 1)) ^ 2) / 8

/-- Defining formula for `nesterovSumSqCore`. -/
theorem nesterovSumSqCore_def (r : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    nesterovSumSqCore r x = ((euclidCoord x 0) ^ 2 +
      (∑ i ∈ Finset.univ.filter (fun i : Fin D ↦ i.val + 1 < r),
        (x.ofLp i - euclidCoord x (i.val + 1)) ^ 2) + (euclidCoord x (r - 1)) ^ 2) / 8 := rfl

@[simp, grind =] theorem nesterovSumSqCore_zero (r : ℕ) :
    nesterovSumSqCore r (0 : EuclideanSpace ℝ (Fin D)) = 0 := by simp [nesterovSumSqCore_def]

/-- `nesterovSumSqCore r x` is always nonnegative. -/
theorem nesterovSumSqCore_nonneg (r : ℕ) (x : EuclideanSpace ℝ (Fin D)) :
    0 ≤ nesterovSumSqCore r x := by
  rw [nesterovSumSqCore_def]
  have hsum : 0 ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin D ↦ i.val + 1 < r),
      (x.ofLp i - euclidCoord x (i.val + 1)) ^ 2 := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  positivity

private theorem sum_filter_lt_eq_sum_range {m : ℕ} (hm : m ≤ D) (g : ℕ → ℝ) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin D ↦ i.val < m), g i.val = ∑ k ∈ Finset.range m, g k :=
  Finset.sum_bij (fun (i : Fin D) _ ↦ i.val)
    (fun _ hi ↦ Finset.mem_range.2 (Finset.mem_filter.1 hi).2) (fun _ _ _ _ h ↦ Fin.ext h)
    (fun k hk ↦ ⟨⟨k, (Finset.mem_range.1 hk).trans_le hm⟩,
      Finset.mem_filter.2 ⟨Finset.mem_univ _, Finset.mem_range.1 hk⟩, rfl⟩) (fun _ _ ↦ rfl)

private theorem sum_filter_adj_sq_eq_range {r : ℕ} (hr : r ≤ D) (x : EuclideanSpace ℝ (Fin D)) :
    ∑ i ∈ Finset.univ.filter (fun i : Fin D ↦ i.val + 1 < r),
        (x.ofLp i - euclidCoord x (i.val + 1)) ^ 2 =
      ∑ k ∈ Finset.range (r - 1), (euclidCoord x k - euclidCoord x (k + 1)) ^ 2 := by
  have hflt : Finset.univ.filter (fun i : Fin D ↦ i.val + 1 < r) =
      Finset.univ.filter (fun i : Fin D ↦ i.val < r - 1) := by ext i; simp; omega
  rw [hflt, ← sum_filter_lt_eq_sum_range ((Nat.sub_le r 1).trans hr)
    (fun k ↦ (euclidCoord x k - euclidCoord x (k + 1)) ^ 2)]
  exact Finset.sum_congr rfl fun i _ ↦ by rw [euclidCoord_coe]

private theorem sum_sq_adj_eq_two_mul_quad (u : ℕ → ℝ) :
    ∀ r : ℕ, 1 ≤ r →
      (u 0) ^ 2 + (∑ k ∈ Finset.range (r - 1), (u k - u (k + 1)) ^ 2) + (u (r - 1)) ^ 2 =
        2 * (∑ k ∈ Finset.range r, (u k) ^ 2 - ∑ k ∈ Finset.range (r - 1), u k * u (k + 1))
  | 0, hr => absurd hr (Nat.not_succ_le_zero 0)
  | 1, _ => by simp; ring
  | m + 2, _ => by
      have ih := sum_sq_adj_eq_two_mul_quad u (m + 1) (Nat.le_add_left 1 m)
      change (u 0) ^ 2 + (∑ k ∈ Finset.range m, (u k - u (k + 1)) ^ 2) + (u m) ^ 2 =
        2 * (∑ k ∈ Finset.range (m + 1), (u k) ^ 2 - ∑ k ∈ Finset.range m, u k * u (k + 1)) at ih
      change (u 0) ^ 2 + (∑ k ∈ Finset.range (m + 1), (u k - u (k + 1)) ^ 2) + (u (m + 1)) ^ 2 =
        2 * (∑ k ∈ Finset.range (m + 1 + 1), (u k) ^ 2 -
          ∑ k ∈ Finset.range (m + 1), u k * u (k + 1))
      rw [Finset.sum_range_succ (fun k ↦ (u k - u (k + 1)) ^ 2) m,
        Finset.sum_range_succ (fun k ↦ (u k) ^ 2) (m + 1),
        Finset.sum_range_succ (fun k ↦ u k * u (k + 1)) m]
      linarith [ih]

/-- **Equivalence of the sum-of-squares and quadratic-core forms of Nesterov's function.** For
`1 ≤ r` and `r ≤ D`, `nesterovSumSqCore r x = nesterovQuadCore r x / 4`. -/
theorem nesterovSumSqCore_eq_div_four {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ D)
    (x : EuclideanSpace ℝ (Fin D)) : nesterovSumSqCore r x = nesterovQuadCore r x / 4 := by
  have hflt : Finset.univ.filter (fun i : Fin D ↦ i.val + 1 < r) =
      Finset.univ.filter (fun i : Fin D ↦ i.val < r - 1) := by ext i; simp; omega
  have h1 : ∑ i ∈ Finset.univ.filter (fun i : Fin D ↦ i.val < r), (x.ofLp i) ^ 2 =
      ∑ k ∈ Finset.range r, (euclidCoord x k) ^ 2 := by
    rw [← sum_filter_lt_eq_sum_range hr (fun k ↦ (euclidCoord x k) ^ 2)]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [euclidCoord_coe]
  have h2 : ∑ i ∈ Finset.univ.filter (fun i : Fin D ↦ i.val + 1 < r),
        x.ofLp i * euclidCoord x (i.val + 1) =
      ∑ k ∈ Finset.range (r - 1), euclidCoord x k * euclidCoord x (k + 1) := by
    rw [hflt, ← sum_filter_lt_eq_sum_range ((Nat.sub_le r 1).trans hr)
      (fun k ↦ euclidCoord x k * euclidCoord x (k + 1))]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [euclidCoord_coe]
  rw [nesterovSumSqCore_def, nesterovQuadCore_def, h1, h2, sum_filter_adj_sq_eq_range hr x,
    sum_sq_adj_eq_two_mul_quad (euclidCoord x) r hr1]; ring

/-- **Zero-locus characterization of `nesterovSumSqCore`.** For `1 ≤ r` and `r ≤ D`,
`nesterovSumSqCore r y = 0` holds iff `y.ofLp i = 0` for all `i : Fin D` with `i.val < r`. -/
theorem nesterovSumSqCore_eq_zero_iff {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ D)
    (y : EuclideanSpace ℝ (Fin D)) :
    nesterovSumSqCore r y = 0 ↔ ∀ i : Fin D, i.val < r → y.ofLp i = 0 := by
  rw [nesterovSumSqCore_def, sum_filter_adj_sq_eq_range hr y]
  refine ⟨fun h0 ↦ ?_, fun hy ↦ ?_⟩
  · have hsum_nn : 0 ≤ ∑ k ∈ Finset.range (r - 1), (euclidCoord y k - euclidCoord y (k + 1)) ^ 2 :=
      Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
    have hy0 : euclidCoord y 0 = 0 := pow_eq_zero_iff two_ne_zero |>.1
      (by nlinarith [sq_nonneg (euclidCoord y 0), sq_nonneg (euclidCoord y (r - 1))])
    have hsum0 : ∑ k ∈ Finset.range (r - 1), (euclidCoord y k - euclidCoord y (k + 1)) ^ 2 = 0 :=
      by nlinarith [sq_nonneg (euclidCoord y 0), sq_nonneg (euclidCoord y (r - 1))]
    have hadj : ∀ k < r - 1, euclidCoord y k = euclidCoord y (k + 1) := fun k hk ↦
      sub_eq_zero.1 <| pow_eq_zero_iff two_ne_zero |>.1 <|
        (Finset.sum_eq_zero_iff_of_nonneg fun _ _ ↦ sq_nonneg _).1 hsum0 k (Finset.mem_range.2 hk)
    have hcoord : ∀ k < r, euclidCoord y k = 0 := fun k ↦ by
      induction k with
      | zero => exact fun _ ↦ hy0
      | succ k ih => exact fun hk1 ↦ (hadj k (by omega)).symm.trans (ih (by omega))
    exact fun i hi ↦ (euclidCoord_coe y i).symm.trans (hcoord i.val hi)
  · have hcoord : ∀ k < r, euclidCoord y k = 0 := fun k hk ↦ by
      have hkD : k < D := hk.trans_le hr
      change euclidCoord y (⟨k, hkD⟩ : Fin D).val = 0
      rw [euclidCoord_coe]; exact hy ⟨k, hkD⟩ hk
    have hy0 : euclidCoord y 0 = 0 := hcoord 0 (Nat.lt_of_lt_of_le Nat.zero_lt_one hr1)
    have hyr : euclidCoord y (r - 1) = 0 :=
      hcoord (r - 1) (Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hr1) Nat.zero_lt_one)
    have hsum : ∑ k ∈ Finset.range (r - 1), (euclidCoord y k - euclidCoord y (k + 1)) ^ 2 = 0 :=
      Finset.sum_eq_zero fun k hk ↦ by
        rw [Finset.mem_range] at hk
        rw [hcoord k (by omega), hcoord (k + 1) (by omega), sub_self, zero_pow two_ne_zero]
    rw [hy0, hyr, hsum]; norm_num

/-- Nesterov's "worst function in the world" with the literal minus sign printed in the paper:
`L * (nesterovQuadCore r x / 4 - x_0 / 4) - L * r / (8 * (r + 1))`. -/
def nesterovWorstFunPaper (r : ℕ) (L : ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  L * (nesterovQuadCore r x / 4 - euclidCoord x 0 / 4) - L * (r : ℝ) / (8 * ((r : ℝ) + 1))

/-- Defining formula for `nesterovWorstFunPaper`. -/
theorem nesterovWorstFunPaper_def (r : ℕ) (L : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    nesterovWorstFunPaper r L x =
      L * (nesterovQuadCore r x / 4 - euclidCoord x 0 / 4) -
        L * (r : ℝ) / (8 * ((r : ℝ) + 1)) := rfl

/-- Nesterov's "worst function in the world" with the standard positive constant shift so that the
global minimum value is `0` and the initial value at `x = 0` is `L * r / (8 * (r + 1))`:
`L * (nesterovQuadCore r x / 4 - x_0 / 4) + L * r / (8 * (r + 1))`. -/
def nesterovWorstFun (r : ℕ) (L : ℝ) (x : EuclideanSpace ℝ (Fin D)) : ℝ :=
  L * (nesterovQuadCore r x / 4 - euclidCoord x 0 / 4) + L * (r : ℝ) / (8 * ((r : ℝ) + 1))

/-- Defining formula for `nesterovWorstFun`. -/
theorem nesterovWorstFun_def (r : ℕ) (L : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    nesterovWorstFun r L x =
      L * (nesterovQuadCore r x / 4 - euclidCoord x 0 / 4) +
        L * (r : ℝ) / (8 * ((r : ℝ) + 1)) := rfl

/-- Sum-of-squares representation of `nesterovWorstFun` for `1 ≤ r ≤ D`. -/
theorem nesterovWorstFun_eq_sumSq {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ D)
    (L : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    nesterovWorstFun r L x =
      L * (nesterovSumSqCore r x - euclidCoord x 0 / 4) + L * (r : ℝ) / (8 * ((r : ℝ) + 1)) := by
  rw [nesterovWorstFun_def, nesterovSumSqCore_eq_div_four hr1 hr]

@[simp, grind =] theorem nesterovWorstFun_zero (r : ℕ) (L : ℝ) :
    nesterovWorstFun r L (0 : EuclideanSpace ℝ (Fin D)) =
      L * (r : ℝ) / (8 * ((r : ℝ) + 1)) := by simp [nesterovWorstFun_def]

@[simp, grind =] theorem nesterovWorstFunPaper_zero (r : ℕ) (L : ℝ) :
    nesterovWorstFunPaper r L (0 : EuclideanSpace ℝ (Fin D)) =
      -L * (r : ℝ) / (8 * ((r : ℝ) + 1)) := by rw [nesterovWorstFunPaper_def]; simp; ring

/-- Explicit global minimizer `x^*` of Nesterov's function on `EuclideanSpace ℝ (Fin D)`, with
coordinates `1 - (i + 1) / (r + 1)` for `i < r` and `0` for `i ≥ r`. -/
def nesterovMinimizer (D r : ℕ) : EuclideanSpace ℝ (Fin D) :=
  WithLp.toLp 2 fun i : Fin D ↦
    if i.val < r then 1 - ((i.val + 1 : ℕ) : ℝ) / ((r : ℝ) + 1) else 0

/-- Defining formula for `nesterovMinimizer`. -/
theorem nesterovMinimizer_def (D r : ℕ) :
    nesterovMinimizer D r =
      WithLp.toLp 2 fun i : Fin D ↦
        if i.val < r then 1 - ((i.val + 1 : ℕ) : ℝ) / ((r : ℝ) + 1) else 0 := rfl

private theorem euclidCoord_nesterovMinimizer_of_lt {r k : ℕ} (hr : r ≤ D) (hk : k < r) :
    euclidCoord (nesterovMinimizer D r) k = 1 - ((k + 1 : ℕ) : ℝ) / ((r : ℝ) + 1) := by
  have hkD : k < D := hk.trans_le hr; rw [euclidCoord_def]; split_ifs
  change (if k < r then 1 - ((k + 1 : ℕ) : ℝ) / ((r : ℝ) + 1) else 0) = _; split_ifs; rfl

/-- **Exact sum-of-squares decomposition of `nesterovWorstFun` around `nesterovMinimizer`.**
For `1 ≤ r ≤ D`, `nesterovWorstFun r L x = L * nesterovSumSqCore r (x - nesterovMinimizer D r)`. -/
theorem nesterovWorstFun_eq_sumSq_sub_minimizer {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ D)
    (L : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    nesterovWorstFun r L x = L * nesterovSumSqCore r (x - nesterovMinimizer D r) := by
  set xStar := nesterovMinimizer D r
  set y := x - xStar
  have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
  have hx0 : euclidCoord x 0 = euclidCoord y 0 + (r : ℝ) / ((r : ℝ) + 1) := by
    have h0 := euclidCoord_sub x xStar 0
    have hs0 : euclidCoord xStar 0 = (r : ℝ) / ((r : ℝ) + 1) := by
      rw [euclidCoord_nesterovMinimizer_of_lt hr (Nat.lt_of_lt_of_le Nat.zero_lt_one hr1)]
      push_cast; field_simp; ring
    linarith
  have hxr : euclidCoord x (r - 1) = euclidCoord y (r - 1) + 1 / ((r : ℝ) + 1) := by
    have hr_sub : r - 1 < r := Nat.sub_lt (Nat.lt_of_lt_of_le Nat.zero_lt_one hr1) Nat.zero_lt_one
    have h1 := euclidCoord_sub x xStar (r - 1)
    have hsr : euclidCoord xStar (r - 1) = 1 / ((r : ℝ) + 1) := by
      rw [euclidCoord_nesterovMinimizer_of_lt hr hr_sub, Nat.sub_add_cancel hr1]; field_simp; ring
    linarith
  have hdiff_k : ∀ k ∈ Finset.range (r - 1),
      (euclidCoord x k - euclidCoord x (k + 1)) ^ 2 =
        (euclidCoord y k - euclidCoord y (k + 1)) ^ 2 +
          2 / ((r : ℝ) + 1) * (euclidCoord y k - euclidCoord y (k + 1)) +
          1 / ((r : ℝ) + 1) ^ 2 := fun k hk ↦ by
    rw [Finset.mem_range] at hk
    have hyk := euclidCoord_sub x xStar k; have hyk1 := euclidCoord_sub x xStar (k + 1)
    have hsk : euclidCoord xStar k - euclidCoord xStar (k + 1) = 1 / ((r : ℝ) + 1) := by
      rw [euclidCoord_nesterovMinimizer_of_lt hr (hk.trans_le (Nat.sub_le r 1)),
        euclidCoord_nesterovMinimizer_of_lt hr (Nat.add_lt_of_lt_sub hk)]
      push_cast; field_simp; ring
    have hstep : euclidCoord x k - euclidCoord x (k + 1) =
        (euclidCoord y k - euclidCoord y (k + 1)) + 1 / ((r : ℝ) + 1) := by linarith
    rw [hstep]; field_simp; ring
  have hsum_expand : ∑ k ∈ Finset.range (r - 1), (euclidCoord x k - euclidCoord x (k + 1)) ^ 2 =
      (∑ k ∈ Finset.range (r - 1), (euclidCoord y k - euclidCoord y (k + 1)) ^ 2) +
        2 / ((r : ℝ) + 1) * (euclidCoord y 0 - euclidCoord y (r - 1)) +
        ((r : ℝ) - 1) * (1 / ((r : ℝ) + 1) ^ 2) := by
    rw [Finset.sum_congr rfl hdiff_k, Finset.sum_add_distrib, Finset.sum_add_distrib,
      ← Finset.mul_sum, Finset.sum_range_sub' (euclidCoord y) (r - 1), Finset.sum_const,
      Finset.card_range, nsmul_eq_mul, Nat.cast_sub hr1, Nat.cast_one]
  rw [nesterovWorstFun_eq_sumSq hr1 hr, nesterovSumSqCore_def, nesterovSumSqCore_def,
    sum_filter_adj_sq_eq_range hr x, sum_filter_adj_sq_eq_range hr y, hsum_expand, hx0, hxr]
  field_simp; ring

/-- **Global minimum value `0` of `nesterovWorstFun` at `nesterovMinimizer` (`1 ≤ r ≤ D`).** -/
@[simp] theorem nesterovWorstFun_minimizer {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ D) (L : ℝ) :
    nesterovWorstFun r L (nesterovMinimizer D r) = 0 := by
  rw [nesterovWorstFun_eq_sumSq_sub_minimizer hr1 hr, sub_self, nesterovSumSqCore_zero, mul_zero]

/-- **Global nonnegativity of `nesterovWorstFun` (`1 ≤ r ≤ D`, `0 ≤ L`).** -/
theorem nesterovWorstFun_nonneg {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ D) {L : ℝ} (hL : 0 ≤ L)
    (x : EuclideanSpace ℝ (Fin D)) : 0 ≤ nesterovWorstFun r L x := by
  rw [nesterovWorstFun_eq_sumSq_sub_minimizer hr1 hr]
  exact mul_nonneg hL (nesterovSumSqCore_nonneg r _)

/-- **`nesterovMinimizer` globally minimizes `nesterovWorstFun` on `Set.univ` (`1 ≤ r ≤ D`,
`0 ≤ L`).** -/
theorem isMinOn_nesterovWorstFun_minimizer {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ D)
    {L : ℝ} (hL : 0 ≤ L) : IsMinOn (nesterovWorstFun r L) Set.univ (nesterovMinimizer D r) := by
  intro x _; change nesterovWorstFun r L (nesterovMinimizer D r) ≤ nesterovWorstFun r L x
  rw [nesterovWorstFun_minimizer hr1 hr]; exact nesterovWorstFun_nonneg hr1 hr hL x

/-- **Active-block coordinate uniqueness of the zero-value locus of `nesterovWorstFun`.** For
`0 < L`, `1 ≤ r`, and `r ≤ D`, `nesterovWorstFun r L x = 0` holds iff `x` agrees with
`nesterovMinimizer D r` on every active coordinate `i : Fin D` with `i.val < r`. -/
theorem nesterovWorstFun_eq_zero_iff {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ D) {L : ℝ} (hL : 0 < L)
    (x : EuclideanSpace ℝ (Fin D)) :
    nesterovWorstFun r L x = 0 ↔
      ∀ i : Fin D, i.val < r → x.ofLp i = (nesterovMinimizer D r).ofLp i := by
  rw [nesterovWorstFun_eq_sumSq_sub_minimizer hr1 hr, mul_eq_zero,
    nesterovSumSqCore_eq_zero_iff hr1 hr]
  refine ⟨fun h i hi ↦ ?_, fun h ↦ Or.inr fun i hi ↦ by simp [h i hi]⟩
  exact h.elim (fun hL0 ↦ absurd hL0 hL.ne')
    (fun hy ↦ sub_eq_zero.1 (by simpa only [PiLp.sub_apply] using hy i hi))

/-- **Characterization of global minimizers of `nesterovWorstFun`.** For `0 < L`, `1 ≤ r`, and
`r ≤ D`, `x` minimizes `nesterovWorstFun r L` on `Set.univ` iff `x` agrees with
`nesterovMinimizer D r` on every active coordinate `i : Fin D` with `i.val < r`. -/
theorem isMinOn_nesterovWorstFun_iff {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ D) {L : ℝ} (hL : 0 < L)
    (x : EuclideanSpace ℝ (Fin D)) :
    IsMinOn (nesterovWorstFun r L) Set.univ x ↔
      ∀ i : Fin D, i.val < r → x.ofLp i = (nesterovMinimizer D r).ofLp i := by
  rw [← nesterovWorstFun_eq_zero_iff hr1 hr hL x]
  refine ⟨fun hmin ↦ ?_, fun hx0 y _ ↦ ?_⟩
  · have hle : nesterovWorstFun r L x ≤ nesterovWorstFun r L (nesterovMinimizer D r) :=
      hmin (mem_univ _)
    rw [nesterovWorstFun_minimizer hr1 hr] at hle
    exact le_antisymm hle (nesterovWorstFun_nonneg hr1 hr hL.le x)
  · change nesterovWorstFun r L x ≤ nesterovWorstFun r L y
    rw [hx0]; exact nesterovWorstFun_nonneg hr1 hr hL.le y

/-- **Counterexample for the literal minus sign on the constant term in `nesterovWorstFunPaper`.**
For `0 < L` and `1 ≤ r ≤ D`, `nesterovWorstFunPaper` takes negative value
`-L * r / (8 * (r + 1)) < 0` at `x = 0` and attains global minimum value
`-L * r / (4 * (r + 1)) < 0` at `nesterovMinimizer D r`, rather than `0`. -/
theorem nesterovWorstFunPaper_minimizer_lt_zero {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ D)
    {L : ℝ} (hL : 0 < L) :
    nesterovWorstFunPaper r L (0 : EuclideanSpace ℝ (Fin D)) =
        -L * (r : ℝ) / (8 * ((r : ℝ) + 1)) ∧
      nesterovWorstFunPaper r L (0 : EuclideanSpace ℝ (Fin D)) < 0 ∧
      nesterovWorstFunPaper r L (nesterovMinimizer D r) = -L * (r : ℝ) / (4 * ((r : ℝ) + 1)) ∧
      nesterovWorstFunPaper r L (nesterovMinimizer D r) < 0 := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.2 (Nat.lt_of_lt_of_le Nat.zero_lt_one hr1)
  have hdiff : ∀ x : EuclideanSpace ℝ (Fin D), nesterovWorstFunPaper r L x =
      nesterovWorstFun r L x - L * (r : ℝ) / (4 * ((r : ℝ) + 1)) := fun x ↦ by
    have hr1_ne : (r : ℝ) + 1 ≠ 0 := by positivity
    rw [nesterovWorstFunPaper_def, nesterovWorstFun_def]; field_simp; ring
  have hmin_val : nesterovWorstFunPaper r L (nesterovMinimizer D r) =
      -L * (r : ℝ) / (4 * ((r : ℝ) + 1)) := by
    rw [hdiff, nesterovWorstFun_minimizer hr1 hr, zero_sub, neg_mul, neg_div]
  refine ⟨nesterovWorstFunPaper_zero r L, ?_, hmin_val, ?_⟩
  · rw [nesterovWorstFunPaper_zero, neg_mul, neg_div]
    exact neg_lt_zero.2 (div_pos (mul_pos hL hr_pos) (by positivity))
  · rw [hmin_val, neg_mul, neg_div]
    exact neg_lt_zero.2 (div_pos (mul_pos hL hr_pos) (by positivity))

private theorem sq_smul_add_smul_le {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1)
    (u v : ℝ) : (a * u + b * v) ^ 2 ≤ a * u ^ 2 + b * v ^ 2 := by
  have hfac : a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2 = a * b * (u - v) ^ 2 := by
    calc a * u ^ 2 + b * v ^ 2 - (a * u + b * v) ^ 2
        = (a + b) * (a * u ^ 2 + b * v ^ 2) - (a * u + b * v) ^ 2 := by rw [hab, one_mul]
      _ = a * b * (u - v) ^ 2 := by ring
  linarith [mul_nonneg (mul_nonneg ha hb) (sq_nonneg (u - v))]

private theorem nesterovSumSqCore_smul_add_smul_le (r : ℕ) {a b : ℝ}
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a + b = 1) (u v : EuclideanSpace ℝ (Fin D)) :
    nesterovSumSqCore r (a • u + b • v) ≤
      a * nesterovSumSqCore r u + b * nesterovSumSqCore r v := by
  rw [nesterovSumSqCore_def, nesterovSumSqCore_def, nesterovSumSqCore_def]
  have h0 := sq_smul_add_smul_le ha hb hab (euclidCoord u 0) (euclidCoord v 0)
  have h1 := sq_smul_add_smul_le ha hb hab (euclidCoord u (r - 1)) (euclidCoord v (r - 1))
  rw [← euclidCoord_smul_add_smul] at h0 h1
  have hsum : ∑ i ∈ Finset.univ.filter (fun i : Fin D ↦ i.val + 1 < r),
        ((a • u + b • v).ofLp i - euclidCoord (a • u + b • v) (i.val + 1)) ^ 2 ≤
      a * (∑ i ∈ Finset.univ.filter (fun i : Fin D ↦ i.val + 1 < r),
        (u.ofLp i - euclidCoord u (i.val + 1)) ^ 2) +
      b * (∑ i ∈ Finset.univ.filter (fun i : Fin D ↦ i.val + 1 < r),
        (v.ofLp i - euclidCoord v (i.val + 1)) ^ 2) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun i _ ↦ ?_
    have hi := sq_smul_add_smul_le ha hb hab
      (u.ofLp i - euclidCoord u (i.val + 1)) (v.ofLp i - euclidCoord v (i.val + 1))
    have hlin : (a • u + b • v).ofLp i - euclidCoord (a • u + b • v) (i.val + 1) =
        a * (u.ofLp i - euclidCoord u (i.val + 1)) +
          b * (v.ofLp i - euclidCoord v (i.val + 1)) := by
      rw [euclidCoord_smul_add_smul, PiLp.add_apply, PiLp.smul_apply, PiLp.smul_apply,
        smul_eq_mul, smul_eq_mul]; ring
    rwa [← hlin] at hi
  linarith

/-- **Convexity of `nesterovWorstFun` on `Set.univ`.** For `0 ≤ L` and `1 ≤ r ≤ D`,
`ConvexOn ℝ Set.univ (nesterovWorstFun r L)`. -/
theorem convexOn_nesterovWorstFun {r : ℕ} (hr1 : 1 ≤ r) (hr : r ≤ D) {L : ℝ} (hL : 0 ≤ L) :
    ConvexOn ℝ (Set.univ : Set (EuclideanSpace ℝ (Fin D))) (nesterovWorstFun r L) := by
  refine ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩; dsimp only [smul_eq_mul]
  rw [nesterovWorstFun_eq_sumSq_sub_minimizer hr1 hr L (a • x + b • y),
    nesterovWorstFun_eq_sumSq_sub_minimizer hr1 hr L x,
    nesterovWorstFun_eq_sumSq_sub_minimizer hr1 hr L y]
  set xStar := nesterovMinimizer D r
  have hshift : (a • x + b • y) - xStar = a • (x - xStar) + b • (y - xStar) := by
    calc (a • x + b • y) - xStar = (a • x + b • y) - (a + b) • xStar := by rw [hab, one_smul]
      _ = a • (x - xStar) + b • (y - xStar) := by module
  rw [hshift]
  linarith [mul_le_mul_of_nonneg_left
    (nesterovSumSqCore_smul_add_smul_le r ha hb hab (x - xStar) (y - xStar)) hL]

/-- Zero-extended `0`-indexed standard basis vector `e_k` in `EuclideanSpace ℝ (Fin D)`. -/
def euclidBasis (D k : ℕ) : EuclideanSpace ℝ (Fin D) :=
  if h : k < D then EuclideanSpace.single ⟨k, h⟩ 1 else 0

/-- Defining formula for `euclidBasis`. -/
theorem euclidBasis_def (D k : ℕ) :
    euclidBasis D k = if h : k < D then EuclideanSpace.single ⟨k, h⟩ 1 else 0 := rfl

private theorem inner_euclidBasis (x : EuclideanSpace ℝ (Fin D)) (k : ℕ) :
    ⟪euclidBasis D k, x⟫ = euclidCoord x k := by
  dsimp only [euclidBasis, euclidCoord]; split_ifs with h <;> simp [PiLp.inner_apply]

private theorem hasFDerivAt_euclidCoord (x : EuclideanSpace ℝ (Fin D)) (k : ℕ) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin D) ↦ euclidCoord z k)
      (innerSL ℝ (euclidBasis D k)) x := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin D) ↦ euclidCoord z k) =
      ⇑(innerSL ℝ (euclidBasis D k)) := by ext z; exact (inner_euclidBasis z k).symm
  rw [hfun]; exact (innerSL ℝ (euclidBasis D k)).hasFDerivAt

private theorem hasFDerivAt_ofLp (x : EuclideanSpace ℝ (Fin D)) (i : Fin D) :
    HasFDerivAt (fun z : EuclideanSpace ℝ (Fin D) ↦ z.ofLp i)
      (innerSL ℝ (euclidBasis D i.val)) x := by
  have hfun : (fun z : EuclideanSpace ℝ (Fin D) ↦ z.ofLp i) = (fun z ↦ euclidCoord z i.val) := by
    ext z; exact (euclidCoord_coe z i).symm
  rw [hfun]; exact hasFDerivAt_euclidCoord x i.val

/-- Gradient `∇ f(x; r, L)` of `nesterovWorstFun r L` on `EuclideanSpace ℝ (Fin D)`. -/
def nesterovGrad (r : ℕ) (L : ℝ) (x : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  (L / 4) • ((∑ i ∈ Finset.univ.filter (fun i : Fin D ↦ i.val < r),
      (2 * x.ofLp i) • euclidBasis D i.val) -
    (∑ i ∈ Finset.univ.filter (fun i : Fin D ↦ i.val + 1 < r),
      (euclidCoord x (i.val + 1) • euclidBasis D i.val + x.ofLp i • euclidBasis D (i.val + 1))) -
    euclidBasis D 0)

/-- Defining formula for `nesterovGrad`. -/
theorem nesterovGrad_def (r : ℕ) (L : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    nesterovGrad r L x = (L / 4) • ((∑ i ∈ Finset.univ.filter (fun i : Fin D ↦ i.val < r),
        (2 * x.ofLp i) • euclidBasis D i.val) -
      (∑ i ∈ Finset.univ.filter (fun i : Fin D ↦ i.val + 1 < r),
        (euclidCoord x (i.val + 1) • euclidBasis D i.val + x.ofLp i • euclidBasis D (i.val + 1))) -
      euclidBasis D 0) := rfl

private theorem hasFDerivAt_nesterovWorstFun (r : ℕ) (L : ℝ) (x : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt (nesterovWorstFun r L) (innerSL ℝ (nesterovGrad r L x)) x := by
  set S₁ := Finset.univ.filter (fun i : Fin D ↦ i.val < r)
  set S₂ := Finset.univ.filter (fun i : Fin D ↦ i.val + 1 < r)
  have hd1_term : ∀ i : Fin D, HasFDerivAt (fun z : EuclideanSpace ℝ (Fin D) ↦ (z.ofLp i) ^ 2)
      (innerSL ℝ ((2 * x.ofLp i) • euclidBasis D i.val)) x := fun i ↦ by
    have hmul := (hasFDerivAt_ofLp x i).mul (hasFDerivAt_ofLp x i)
    have heq : ((fun z : EuclideanSpace ℝ (Fin D) ↦ z.ofLp i) * fun z ↦ z.ofLp i) =
        fun z ↦ (z.ofLp i) ^ 2 := by ext z; exact (sq (z.ofLp i)).symm
    rw [heq] at hmul; exact hmul.congr_fderiv (by ext v; simp; ring)
  have hd1 : HasFDerivAt (fun z : EuclideanSpace ℝ (Fin D) ↦ ∑ i ∈ S₁, (z.ofLp i) ^ 2)
      (∑ i ∈ S₁, innerSL ℝ ((2 * x.ofLp i) • euclidBasis D i.val)) x := by
    have h1 := HasFDerivAt.sum (u := S₁) (fun i _ ↦ hd1_term i)
    rwa [show (∑ i ∈ S₁, fun z : EuclideanSpace ℝ (Fin D) ↦ (z.ofLp i) ^ 2) =
      (fun z ↦ ∑ i ∈ S₁, (z.ofLp i) ^ 2) by ext z; simp] at h1
  have hd2_term : ∀ i : Fin D,
      HasFDerivAt (fun z : EuclideanSpace ℝ (Fin D) ↦ z.ofLp i * euclidCoord z (i.val + 1))
        (innerSL ℝ (euclidCoord x (i.val + 1) • euclidBasis D i.val +
          x.ofLp i • euclidBasis D (i.val + 1))) x := fun i ↦
    ((hasFDerivAt_ofLp x i).mul (hasFDerivAt_euclidCoord x (i.val + 1))).congr_fderiv
      (by ext v; simp; ring)
  have hd2 : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin D) ↦ ∑ i ∈ S₂, z.ofLp i * euclidCoord z (i.val + 1))
      (∑ i ∈ S₂, innerSL ℝ (euclidCoord x (i.val + 1) • euclidBasis D i.val +
        x.ofLp i • euclidBasis D (i.val + 1))) x := by
    have h2 := HasFDerivAt.sum (u := S₂) (fun i _ ↦ hd2_term i)
    rwa [show (∑ i ∈ S₂, fun z : EuclideanSpace ℝ (Fin D) ↦ z.ofLp i * euclidCoord z (i.val + 1)) =
      (fun z ↦ ∑ i ∈ S₂, z.ofLp i * euclidCoord z (i.val + 1)) by ext z; simp] at h2
  have hd_sub : HasFDerivAt
      (fun z : EuclideanSpace ℝ (Fin D) ↦
        (1 / 4 : ℝ) * nesterovQuadCore r z - (1 / 4 : ℝ) * euclidCoord z 0)
      ((1 / 4 : ℝ) • ((∑ i ∈ S₁, innerSL ℝ ((2 * x.ofLp i) • euclidBasis D i.val)) -
          ∑ i ∈ S₂, innerSL ℝ (euclidCoord x (i.val + 1) • euclidBasis D i.val +
            x.ofLp i • euclidBasis D (i.val + 1))) -
        (1 / 4 : ℝ) • innerSL ℝ (euclidBasis D 0)) x :=
    ((hd1.sub hd2).const_mul (1 / 4 : ℝ)).sub ((hasFDerivAt_euclidCoord x 0).const_mul (1 / 4 : ℝ))
  have hd_fun := ((hd_sub.const_mul L).add_const
    (L * (r : ℝ) / (8 * ((r : ℝ) + 1)))).congr_of_eventuallyEq (Eventually.of_forall fun z ↦ by
      change nesterovWorstFun r L z =
        L * ((1 / 4 : ℝ) * nesterovQuadCore r z - (1 / 4 : ℝ) * euclidCoord z 0) +
          L * (r : ℝ) / (8 * ((r : ℝ) + 1))
      rw [nesterovWorstFun_def]; ring)
  exact hd_fun.congr_fderiv (by
    ext v
    simp only [nesterovGrad_def, S₁, S₂, map_smul, map_sub, map_sum, map_add,
      sub_apply, smul_apply, sum_apply, add_apply, smul_eq_mul]
    ring)

private theorem sum_euclidCoord_coe_sq_le (S : Finset (Fin D)) (u : EuclideanSpace ℝ (Fin D)) :
    ∑ i ∈ S, (euclidCoord u i.val) ^ 2 ≤ ‖u‖ ^ 2 := by
  rw [PiLp.norm_sq_eq_of_L2]; simp_rw [euclidCoord_coe, Real.norm_eq_abs, sq_abs]
  exact Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg (u.ofLp i)

private theorem sum_euclidCoord_succ_sq_le (S : Finset (Fin D)) (u : EuclideanSpace ℝ (Fin D)) :
    ∑ i ∈ S, (euclidCoord u (i.val + 1)) ^ 2 ≤ ‖u‖ ^ 2 := by
  have hle_univ : ∑ i ∈ S, (euclidCoord u (i.val + 1)) ^ 2 ≤
      ∑ i ∈ Finset.univ.filter (fun i : Fin D ↦ i.val + 1 < D),
        (euclidCoord u (i.val + 1)) ^ 2 := by
    refine (Finset.sum_le_univ_sum_of_nonneg fun i ↦ sq_nonneg _).trans_eq ?_
    rw [Finset.sum_filter]; refine Finset.sum_congr rfl fun i _ ↦ ?_
    by_cases hi : i.val + 1 < D <;> simp [hi, euclidCoord_def]
  have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin D ↦ i.val + 1 < D),
        (euclidCoord u (i.val + 1)) ^ 2 =
      ∑ j ∈ Finset.univ.filter (fun j : Fin D ↦ 0 < j.val), (u.ofLp j) ^ 2 :=
    Finset.sum_bij (fun i hi ↦ ⟨i.val + 1, (Finset.mem_filter.1 hi).2⟩)
      (fun _ _ ↦ Finset.mem_filter.2 ⟨Finset.mem_univ _, Nat.succ_pos _⟩)
      (fun _ _ _ _ h ↦ Fin.ext (Nat.add_right_cancel (congr_arg Fin.val h)))
      (fun j hj ↦ ⟨⟨j.val - 1, (Nat.sub_le j.val 1).trans_lt j.isLt⟩,
        Finset.mem_filter.2 ⟨Finset.mem_univ _,
          by rw [Nat.sub_add_cancel (Finset.mem_filter.1 hj).2]; exact j.isLt⟩,
        Fin.ext (Nat.sub_add_cancel (Finset.mem_filter.1 hj).2)⟩)
      (fun i hi ↦ by
        change (euclidCoord u (⟨i.val + 1, (Finset.mem_filter.1 hi).2⟩ : Fin D).val) ^ 2 = _
        rw [euclidCoord_coe])
  rw [hbij] at hle_univ; rw [PiLp.norm_sq_eq_of_L2]; simp_rw [Real.norm_eq_abs, sq_abs]
  exact hle_univ.trans (Finset.sum_le_univ_sum_of_nonneg fun j ↦ sq_nonneg (u.ofLp j))

private theorem norm_sum_euclidBasis_le (S : Finset (Fin D)) (c : Fin D → ℝ) (f : Fin D → ℕ)
    (z : EuclideanSpace ℝ (Fin D)) (hc : ∑ i ∈ S, (c i) ^ 2 ≤ ‖z‖ ^ 2)
    (hf : ∀ u : EuclideanSpace ℝ (Fin D), ∑ i ∈ S, (euclidCoord u (f i)) ^ 2 ≤ ‖u‖ ^ 2) :
    ‖∑ i ∈ S, c i • euclidBasis D (f i)‖ ≤ ‖z‖ := by
  set w := ∑ i ∈ S, c i • euclidBasis D (f i)
  have hinner : ‖w‖ ^ 2 = ∑ i ∈ S, c i * euclidCoord w (f i) := by
    rw [← real_inner_self_eq_norm_sq, sum_inner]
    exact Finset.sum_congr rfl fun i _ ↦ by rw [real_inner_smul_left, inner_euclidBasis]
  have h2 : 2 * ‖w‖ ^ 2 ≤ (∑ i ∈ S, (c i) ^ 2) + ∑ i ∈ S, (euclidCoord w (f i)) ^ 2 := by
    rw [hinner, Finset.mul_sum, ← Finset.sum_add_distrib]
    exact Finset.sum_le_sum fun i _ ↦ by linarith [sq_nonneg (c i - euclidCoord w (f i))]
  nlinarith [hc, hf w, norm_nonneg w, norm_nonneg z]

/-- **`L`-smoothness of `nesterovWorstFun`.** For `0 ≤ L`,
`TauCeti.HasLipschitzGrad L (nesterovWorstFun r L) (nesterovGrad r L)`. -/
theorem hasLipschitzGrad_nesterovWorstFun (r : ℕ) {L : ℝ} (hL : 0 ≤ L) :
    TauCeti.HasLipschitzGrad L (nesterovWorstFun (D := D) r L) (nesterovGrad (D := D) r L) := by
  set S₁ := Finset.univ.filter (fun i : Fin D ↦ i.val < r)
  set S₂ := Finset.univ.filter (fun i : Fin D ↦ i.val + 1 < r)
  refine ⟨hL, hasFDerivAt_nesterovWorstFun r L, fun x y ↦ ?_⟩
  set z := x - y
  set w₁ := ∑ i ∈ S₁, z.ofLp i • euclidBasis D i.val
  set w₂ := ∑ i ∈ S₂, euclidCoord z (i.val + 1) • euclidBasis D i.val
  set w₃ := ∑ i ∈ S₂, z.ofLp i • euclidBasis D (i.val + 1)
  have hdiff : nesterovGrad r L x - nesterovGrad r L y =
      (L / 2) • w₁ - (L / 4) • w₂ - (L / 4) • w₃ := by
    dsimp only [nesterovGrad, S₁, S₂, w₁, w₂, w₃, z]; rw [← smul_sub]
    have hs1 : (∑ i ∈ S₁, (2 * x.ofLp i) • euclidBasis D i.val) -
          (∑ i ∈ S₁, (2 * y.ofLp i) • euclidBasis D i.val) =
        (2 : ℝ) • ∑ i ∈ S₁, (x - y).ofLp i • euclidBasis D i.val := by
      rw [← Finset.sum_sub_distrib, Finset.smul_sum]; refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [PiLp.sub_apply, ← sub_smul, smul_smul]; congr 1; ring
    have hs2 : (∑ i ∈ S₂, (euclidCoord x (i.val + 1) • euclidBasis D i.val +
            x.ofLp i • euclidBasis D (i.val + 1))) -
          (∑ i ∈ S₂, (euclidCoord y (i.val + 1) • euclidBasis D i.val +
            y.ofLp i • euclidBasis D (i.val + 1))) =
        (∑ i ∈ S₂, euclidCoord (x - y) (i.val + 1) • euclidBasis D i.val) +
          ∑ i ∈ S₂, (x - y).ofLp i • euclidBasis D (i.val + 1) := by
      rw [← Finset.sum_sub_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ ↦ ?_
      rw [euclidCoord_sub, PiLp.sub_apply, sub_smul, sub_smul]; abel
    rw [show (∑ i ∈ S₁, (2 * x.ofLp i) • euclidBasis D i.val -
          ∑ i ∈ S₂, (euclidCoord x (i.val + 1) • euclidBasis D i.val +
            x.ofLp i • euclidBasis D (i.val + 1)) - euclidBasis D 0) -
        (∑ i ∈ S₁, (2 * y.ofLp i) • euclidBasis D i.val -
          ∑ i ∈ S₂, (euclidCoord y (i.val + 1) • euclidBasis D i.val +
            y.ofLp i • euclidBasis D (i.val + 1)) - euclidBasis D 0) =
        ((∑ i ∈ S₁, (2 * x.ofLp i) • euclidBasis D i.val) -
          ∑ i ∈ S₁, (2 * y.ofLp i) • euclidBasis D i.val) -
        ((∑ i ∈ S₂, (euclidCoord x (i.val + 1) • euclidBasis D i.val +
            x.ofLp i • euclidBasis D (i.val + 1))) -
          ∑ i ∈ S₂, (euclidCoord y (i.val + 1) • euclidBasis D i.val +
            y.ofLp i • euclidBasis D (i.val + 1))) by abel, hs1, hs2]; module
  have hz_coe : ∀ S : Finset (Fin D), ∑ i ∈ S, (z.ofLp i) ^ 2 ≤ ‖z‖ ^ 2 := fun S ↦ by
    simpa only [euclidCoord_coe] using sum_euclidCoord_coe_sq_le S z
  have hw₁ : ‖w₁‖ ≤ ‖z‖ :=
    norm_sum_euclidBasis_le S₁ (fun i ↦ z.ofLp i) Fin.val z (hz_coe S₁)
      (sum_euclidCoord_coe_sq_le S₁)
  have hw₂ : ‖w₂‖ ≤ ‖z‖ :=
    norm_sum_euclidBasis_le S₂ (fun i ↦ euclidCoord z (i.val + 1)) Fin.val z
      (sum_euclidCoord_succ_sq_le S₂ z) (sum_euclidCoord_coe_sq_le S₂)
  have hw₃ : ‖w₃‖ ≤ ‖z‖ :=
    norm_sum_euclidBasis_le S₂ (fun i ↦ z.ofLp i) (fun i ↦ i.val + 1) z (hz_coe S₂)
      (sum_euclidCoord_succ_sq_le S₂)
  have hL2 : 0 ≤ L / 2 := div_nonneg hL zero_le_two
  have hL4 : 0 ≤ L / 4 := div_nonneg hL (by norm_num : (0 : ℝ) ≤ 4)
  rw [hdiff]
  calc
    ‖(L / 2) • w₁ - (L / 4) • w₂ - (L / 4) • w₃‖
        ≤ (‖(L / 2) • w₁‖ + ‖(L / 4) • w₂‖) + ‖(L / 4) • w₃‖ :=
          (norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)
    _ = (L / 2) * ‖w₁‖ + (L / 4) * ‖w₂‖ + (L / 4) * ‖w₃‖ := by
          rw [norm_smul, norm_smul, norm_smul, Real.norm_of_nonneg hL2, Real.norm_of_nonneg hL4]
    _ ≤ (L / 2) * ‖z‖ + (L / 4) * ‖z‖ + (L / 4) * ‖z‖ := by
          linarith [mul_le_mul_of_nonneg_left hw₁ hL2,
            mul_le_mul_of_nonneg_left hw₂ hL4, mul_le_mul_of_nonneg_left hw₃ hL4]
    _ = L * ‖z‖ := by ring

/-- **Closed-ball bi-fidelity residual Lipschitz bound for Nesterov's `(r_H, r_L)` pair
(Section 4.1).** Because `nesterovGrad rH L 0 = -(L / 4) • euclidBasis D 0 = nesterovGrad rL L 0`,
for any `0 ≤ L` and `x, y ∈ Metric.closedBall 0 R`, the bi-fidelity residual
`bfResidual (nesterovWorstFun rH L) (nesterovWorstFun rL L) 1` satisfies
`|d x - d y| ≤ 2 * L * R * ‖x - y‖`. -/
theorem abs_nesterovWorstFun_sub_on_closedBall_le (rH rL : ℕ) {L R : ℝ} (hL : 0 ≤ L)
    {x y : EuclideanSpace ℝ (Fin D)}
    (hx : x ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) R)
    (hy : y ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) R) :
    |bfResidual (nesterovWorstFun rH L) (nesterovWorstFun rL L) 1 x -
        bfResidual (nesterovWorstFun rH L) (nesterovWorstFun rL L) 1 y| ≤
      2 * L * R * ‖x - y‖ := by
  let d : EuclideanSpace ℝ (Fin D) → ℝ :=
    bfResidual (nesterovWorstFun rH L) (nesterovWorstFun rL L) 1
  let gd : EuclideanSpace ℝ (Fin D) → EuclideanSpace ℝ (Fin D) :=
    fun z ↦ nesterovGrad rH L z - nesterovGrad rL L z
  have hd_eq : ∀ z, d z = nesterovWorstFun rH L z - nesterovWorstFun rL L z := fun z ↦ by
    simp only [d, bfResidual_def, one_mul]
  have hd_fderiv : ∀ z, HasFDerivAt d (innerSL ℝ (gd z)) z := fun z ↦ by
    have hsub := (hasFDerivAt_nesterovWorstFun (D := D) rH L z).sub
      (hasFDerivAt_nesterovWorstFun (D := D) rL L z)
    rw [show nesterovWorstFun rH L - nesterovWorstFun rL L = d from (funext hd_eq).symm] at hsub
    exact hsub.congr_fderiv (by ext v; simp [gd])
  have hgd0 : gd 0 = 0 := by
    simp only [gd, nesterovGrad_def, PiLp.zero_apply, euclidCoord_zero, mul_zero, zero_smul,
      add_zero, Finset.sum_const_zero, sub_self]
  have hgd_bound : ∀ z ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) R,
      ‖innerSL ℝ (gd z)‖ ≤ 2 * L * R := fun z hz ↦ by
    rw [Metric.mem_closedBall, dist_zero_right] at hz
    have hnorm_inner : ‖innerSL ℝ (gd z)‖ ≤ ‖gd z‖ :=
      ContinuousLinearMap.opNorm_le_bound _ (norm_nonneg _) fun v ↦ by
        simpa only [innerSL_apply_apply, Real.norm_eq_abs] using abs_real_inner_le_norm (gd z) v
    refine hnorm_inner.trans ?_
    have hH := (hasLipschitzGrad_nesterovWorstFun (D := D) rH hL).2.2 z 0
    have hL' := (hasLipschitzGrad_nesterovWorstFun (D := D) rL hL).2.2 z 0
    rw [sub_zero] at hH hL'
    have hdiff : gd z =
        (nesterovGrad rH L z - nesterovGrad rH L 0) -
          (nesterovGrad rL L z - nesterovGrad rL L 0) := by
      have h0 : nesterovGrad rH L 0 = nesterovGrad rL L 0 := sub_eq_zero.1 hgd0
      dsimp only [gd]; rw [h0]; abel
    rw [hdiff]
    calc
      ‖(nesterovGrad rH L z - nesterovGrad rH L 0) -
          (nesterovGrad rL L z - nesterovGrad rL L 0)‖
          ≤ ‖nesterovGrad rH L z - nesterovGrad rH L 0‖ +
            ‖nesterovGrad rL L z - nesterovGrad rL L 0‖ := norm_sub_le _ _
      _ ≤ L * ‖z‖ + L * ‖z‖ := add_le_add hH hL'
      _ ≤ L * R + L * R := add_le_add (mul_le_mul_of_nonneg_left hz hL)
            (mul_le_mul_of_nonneg_left hz hL)
      _ = 2 * L * R := by ring
  have hcb := convex_closedBall (0 : EuclideanSpace ℝ (Fin D)) R
  have hmvt := hcb.norm_image_sub_le_of_norm_hasFDerivWithin_le
    (fun z _ ↦ (hd_fderiv z).hasFDerivWithinAt) hgd_bound hy hx
  simpa only [Real.norm_eq_abs] using hmvt

/-- **Intended-domain bi-fidelity convergence witness on Nesterov's function with strictly positive
residual Lipschitz constant `W = 1 / 10 > 0`.** On `EuclideanSpace ℝ (Fin 2)` with `r_HF = 2` and
`L = 1`, Nesterov's high-fidelity objective `fHF = nesterovWorstFun 2 1` paired with the smooth
non-affine low-fidelity objective `fLF z = nesterovWorstFun 2 1 z - (1 / 10) * sin (z_0)` satisfies
`HasBiFidelityLipschitz fHF fLF 1 (1 / 10)` with genuinely non-constant discrepancy `bfResidual`,
non-stationary initial point `0`, and global minimum `0` at `nesterovMinimizer 2 2`. Using adaptive
sample counts `canonicalSampleCount`, `bfLineSearchTrajectory` achieves the `2 / (K + 1)` minimum
squared gradient norm bound for every horizon `K : ℕ`. -/
theorem exists_biFidelity_nesterov_convergence_witness :
    ∃ (fHF fLF : EuclideanSpace ℝ (Fin 2) → ℝ)
      (gHF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2)) (n : ℕ → ℕ),
      TauCeti.HasLipschitzGrad 1 fHF gHF ∧ ConvexOn ℝ Set.univ fHF ∧
      IsMinOn fHF Set.univ (nesterovMinimizer 2 2) ∧ fHF (nesterovMinimizer 2 2) = 0 ∧
      fHF 0 = 1 / 12 ∧ gHF 0 ≠ 0 ∧ HasBiFidelityLipschitz fHF fLF 1 (1 / 10) ∧
      (∃ z : EuclideanSpace ℝ (Fin 2), bfResidual fHF fLF 1 z ≠ bfResidual fHF fLF 1 0) ∧
      (∀ k : ℕ, BiFidelitySampleBound (1 / 10) 1 (1 / 2) (1 / 4) 1
        (gHF (bfLineSearchTrajectory fHF fLF gHF 1 (1 / 4) (1 / 2) 1 n 0 k)) (n k)) ∧
      (∀ K : ℕ,
        ((Finset.Iic K).inf' Finset.nonempty_Iic fun k ↦
            ‖gHF (bfLineSearchTrajectory fHF fLF gHF 1 (1 / 4) (1 / 2) 1 n 0 k)‖ ^ 2) ≤
          2 / ((K : ℝ) + 1) ∧
        ∃ k ≤ K,
          ‖gHF (bfLineSearchTrajectory fHF fLF gHF 1 (1 / 4) (1 / 2) 1 n 0 k)‖ ^ 2 ≤
            2 / ((K : ℝ) + 1)) := by
  let fHF : EuclideanSpace ℝ (Fin 2) → ℝ := nesterovWorstFun 2 1
  let fLF : EuclideanSpace ℝ (Fin 2) → ℝ :=
    fun z ↦ nesterovWorstFun 2 1 z - (1 / 10 : ℝ) * Real.sin (z.ofLp 0)
  let gHF : EuclideanSpace ℝ (Fin 2) → EuclideanSpace ℝ (Fin 2) := nesterovGrad 2 1
  let xSeq : ℕ → EuclideanSpace ℝ (Fin 2) := fun k ↦
    Nat.rec (0 : EuclideanSpace ℝ (Fin 2)) (fun _ xk ↦
      let nk := canonicalSampleCount (1 / 10) 1 (1 / 2) (1 / 4) 1 (gHF xk)
      let φTilde := bfSurrogate fHF fLF 1 xk (gHF xk) 1 nk
      xk - bfBacktrackingStep φTilde (fHF xk) (1 / 4) (1 / 2) 1 (gHF xk) • gHF xk) k
  let n : ℕ → ℕ := fun k ↦ canonicalSampleCount (1 / 10) 1 (1 / 2) (1 / 4) 1 (gHF (xSeq k))
  have htraj : ∀ k : ℕ, bfLineSearchTrajectory fHF fLF gHF 1 (1 / 4) (1 / 2) 1 n 0 k = xSeq k := by
    intro k; induction k with
    | zero => rfl
    | succ k ih => rw [bfLineSearchTrajectory_succ, ih]
  have hsmooth : TauCeti.HasLipschitzGrad 1 fHF gHF :=
    hasLipschitzGrad_nesterovWorstFun (D := 2) 2 zero_le_one
  have hconv : ConvexOn ℝ Set.univ fHF :=
    convexOn_nesterovWorstFun (D := 2) (r := 2) (by decide) le_rfl zero_le_one
  have hmin : IsMinOn fHF Set.univ (nesterovMinimizer 2 2) :=
    isMinOn_nesterovWorstFun_minimizer (D := 2) (r := 2) (by decide) le_rfl zero_le_one
  have hmin_val : fHF (nesterovMinimizer 2 2) = 0 :=
    nesterovWorstFun_minimizer (D := 2) (r := 2) (by decide) le_rfl 1
  have hx0 : fHF 0 = 1 / 12 := by
    change nesterovWorstFun 2 1 (0 : EuclideanSpace ℝ (Fin 2)) = 1 / 12
    rw [nesterovWorstFun_zero]; norm_num
  have hg0_ne : gHF 0 ≠ 0 := fun hg0 ↦ by
    have h := hconv.add_inner_le_of_hasFDerivAt (hsmooth.hasFDerivAt 0) (nesterovMinimizer 2 2)
    rw [hg0, inner_zero_left, add_zero, hx0, hmin_val] at h; norm_num at h
  have hres : ∀ z : EuclideanSpace ℝ (Fin 2),
      bfResidual fHF fLF 1 z = (1 / 10 : ℝ) * Real.sin (z.ofLp 0) :=
    fun z ↦ by rw [bfResidual_def]; dsimp only [fHF, fLF]; ring
  have hLip : HasBiFidelityLipschitz fHF fLF 1 (1 / 10) := by
    refine ⟨by norm_num, fun y z ↦ ?_⟩
    rw [hres y, hres z, ← mul_sub, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 1 / 10)]
    have hcoord : |y.ofLp 0 - z.ofLp 0| ≤ ‖y - z‖ := by
      simpa only [Real.norm_eq_abs, PiLp.sub_apply] using PiLp.norm_apply_le (y - z) 0
    exact mul_le_mul_of_nonneg_left ((Real.abs_sin_sub_sin_le _ _).trans hcoord) (by norm_num)
  have hnonconst : ∃ z : EuclideanSpace ℝ (Fin 2),
      bfResidual fHF fLF 1 z ≠ bfResidual fHF fLF 1 0 := by
    refine ⟨WithLp.toLp 2 (fun i : Fin 2 ↦ if i.val = 0 then Real.pi / 2 else 0), ?_⟩
    rw [hres, hres]
    have hz0 : (WithLp.toLp 2 (fun i : Fin 2 ↦ if i.val = 0 then Real.pi / 2 else 0)).ofLp 0 =
        Real.pi / 2 := rfl
    rw [hz0, PiLp.zero_apply, Real.sin_pi_div_two, Real.sin_zero]; norm_num
  have hn : ∀ k : ℕ, BiFidelitySampleBound (1 / 10) 1 (1 / 2) (1 / 4) 1
      (gHF (bfLineSearchTrajectory fHF fLF gHF 1 (1 / 4) (1 / 2) 1 n 0 k)) (n k) := fun k ↦ by
    rw [htraj k]
    exact biFidelitySampleBound_canonicalSampleCount (1 / 10) 1 (1 / 2) (1 / 4) 1 (gHF (xSeq k))
  refine ⟨fHF, fLF, gHF, n, hsmooth, hconv, hmin, hmin_val, hx0, hg0_ne, hLip, hnonconst, hn,
    fun K ↦ ?_⟩
  obtain ⟨hinf, k, hkK, hk_le⟩ := thm_convergence (0 : EuclideanSpace ℝ (Fin 2)) hsmooth hmin hLip
    zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2) (by norm_num : (1 / 2 : ℝ) < 1)
    (by norm_num : (0 : ℝ) < 1 / 4) (by norm_num : (1 / 4 : ℝ) ≤ 1 / 2)
    (by norm_num : (1 / 2 : ℝ) / ((1 + 1 / 2) * 1) ≤ 1) hn K
  have hrate : 2 * (1 : ℝ) * (1 + 1 / 2) * (fHF 0 - fHF (nesterovMinimizer 2 2)) /
      (((K : ℝ) + 1) * (1 / 2) * (1 / 4)) = 2 / ((K : ℝ) + 1) := by
    rw [hx0, hmin_val, sub_zero]
    have hK1_ne : (K : ℝ) + 1 ≠ 0 := by positivity
    field_simp; ring
  exact ⟨hinf.trans_eq hrate, k, hkK, hk_le.trans_eq hrate⟩

end NesterovWorstFunction

/-! ### Dual form of kernel ridge regression and Nyström low-rank kernel surrogate -/

section KernelRidgeRegression

variable {D : ℕ}

/-- Kernel ridge regression prediction function `f_predict(x) = ∑_{i=1}^D α_i κ(x, x_i)`. -/
def kernelPredict {E : Type*} (κ : E → E → ℝ) (xData : Fin D → E)
    (α : EuclideanSpace ℝ (Fin D)) (x : E) : ℝ := ∑ i : Fin D, α.ofLp i * κ x (xData i)

/-- Defining formula for `kernelPredict`. -/
theorem kernelPredict_def {E : Type*} (κ : E → E → ℝ) (xData : Fin D → E)
    (α : EuclideanSpace ℝ (Fin D)) (x : E) :
    kernelPredict κ xData α x = ∑ i : Fin D, α.ofLp i * κ x (xData i) := rfl

@[simp, grind =] theorem kernelPredict_zero {E : Type*} (κ : E → E → ℝ) (xData : Fin D → E)
    (x : E) : kernelPredict κ xData 0 x = 0 := by simp [kernelPredict_def]

/-- Dual objective of kernel ridge regression: `J(α) = ⟪α, K α⟫ - 2 * ⟪α, y⟫ + lam * ‖α‖ ^ 2`. -/
def kernelRidgeDualObj (K : Matrix (Fin D) (Fin D) ℝ) (y : EuclideanSpace ℝ (Fin D)) (lam : ℝ)
    (α : EuclideanSpace ℝ (Fin D)) : ℝ :=
  ⟪α, Optimization.euclideanLin K α⟫ - 2 * ⟪α, y⟫ + lam * ‖α‖ ^ 2

/-- Defining formula for `kernelRidgeDualObj`. -/
theorem kernelRidgeDualObj_def (K : Matrix (Fin D) (Fin D) ℝ) (y : EuclideanSpace ℝ (Fin D))
    (lam : ℝ) (α : EuclideanSpace ℝ (Fin D)) :
    kernelRidgeDualObj K y lam α =
      ⟪α, Optimization.euclideanLin K α⟫ - 2 * ⟪α, y⟫ + lam * ‖α‖ ^ 2 := rfl

@[simp, grind =] theorem kernelRidgeDualObj_zero (K : Matrix (Fin D) (Fin D) ℝ)
    (y : EuclideanSpace ℝ (Fin D)) (lam : ℝ) : kernelRidgeDualObj K y lam 0 = 0 := by
  simp [kernelRidgeDualObj_def]

/-- Closed-form dual minimizer `α^* = (K + lam • 1)⁻¹ y` of kernel ridge regression. -/
def kernelRidgeDualMinimizer (K : Matrix (Fin D) (Fin D) ℝ) (y : EuclideanSpace ℝ (Fin D))
    (lam : ℝ) : EuclideanSpace ℝ (Fin D) :=
  Optimization.euclideanLin (K + lam • (1 : Matrix (Fin D) (Fin D) ℝ))⁻¹ y

/-- Defining formula for `kernelRidgeDualMinimizer`. -/
theorem kernelRidgeDualMinimizer_def (K : Matrix (Fin D) (Fin D) ℝ) (y : EuclideanSpace ℝ (Fin D))
    (lam : ℝ) : kernelRidgeDualMinimizer K y lam =
      Optimization.euclideanLin (K + lam • (1 : Matrix (Fin D) (Fin D) ℝ))⁻¹ y := rfl

@[simp, grind =] theorem kernelRidgeDualMinimizer_zero_rhs (K : Matrix (Fin D) (Fin D) ℝ)
    (lam : ℝ) : kernelRidgeDualMinimizer K 0 lam = 0 := by simp [kernelRidgeDualMinimizer_def]

/-- Connection between `kernelRidgeDualMinimizer` and `Optimization.quadMinimizer`. -/
theorem kernelRidgeDualMinimizer_eq_quadMinimizer (K : Matrix (Fin D) (Fin D) ℝ)
    (y : EuclideanSpace ℝ (Fin D)) (lam : ℝ) : kernelRidgeDualMinimizer K y lam =
      Optimization.quadMinimizer (K + lam • (1 : Matrix (Fin D) (Fin D) ℝ)) y := rfl

/-- **Positive definiteness of `K + lam • 1` when `K.PosSemidef` and `0 < lam`.** -/
theorem posDef_add_smul_one_of_posSemidef {K : Matrix (Fin D) (Fin D) ℝ} (hK : K.PosSemidef)
    {lam : ℝ} (hlam : 0 < lam) : (K + lam • (1 : Matrix (Fin D) (Fin D) ℝ)).PosDef := by
  refine Matrix.PosDef.posSemidef_add hK (Matrix.PosDef.of_dotProduct_mulVec_pos ?_ fun x hx ↦ ?_)
  · ext i j; simp [Matrix.conjTranspose_apply, Matrix.one_apply, eq_comm]
  · obtain ⟨i, hxi⟩ := Function.ne_iff.1 hx
    have hdot : 0 < x ⬝ᵥ x :=
      Finset.sum_pos' (fun j _ ↦ mul_self_nonneg (x j)) ⟨i, Finset.mem_univ i, mul_self_pos.2 hxi⟩
    simpa [Matrix.smul_mulVec, Matrix.one_mulVec, dotProduct_smul, smul_eq_mul] using
      mul_pos hlam hdot

/-- **Exact relation between `kernelRidgeDualObj` and `Optimization.quadSteepestObj`.** -/
theorem kernelRidgeDualObj_eq_quadSteepestObj (K : Matrix (Fin D) (Fin D) ℝ)
    (y : EuclideanSpace ℝ (Fin D)) (lam : ℝ) (α : EuclideanSpace ℝ (Fin D)) :
    kernelRidgeDualObj K y lam α =
      2 * Optimization.quadSteepestObj (K + lam • (1 : Matrix (Fin D) (Fin D) ℝ)) y α := by
  rw [kernelRidgeDualObj_def, Optimization.quadSteepestObj_def, Optimization.euclideanLin_add,
    Optimization.euclideanLin_smul, Optimization.euclideanLin_one, LinearMap.add_apply,
    LinearMap.smul_apply, LinearMap.id_apply, inner_add_right, real_inner_smul_right,
    real_inner_self_eq_norm_sq, real_inner_comm y α]; ring

/-- **Global optimality and uniqueness of `kernelRidgeDualMinimizer`.** If `K.PosSemidef` and
`0 < lam`, `kernelRidgeDualMinimizer K y lam` uniquely minimizes `kernelRidgeDualObj` on `univ`. -/
theorem isMinOn_kernelRidgeDualObj_minimizer {K : Matrix (Fin D) (Fin D) ℝ} (hK : K.PosSemidef)
    (y : EuclideanSpace ℝ (Fin D)) {lam : ℝ} (hlam : 0 < lam) :
    IsMinOn (kernelRidgeDualObj K y lam) Set.univ (kernelRidgeDualMinimizer K y lam) ∧
      ∀ α : EuclideanSpace ℝ (Fin D),
        IsMinOn (kernelRidgeDualObj K y lam) Set.univ α ↔ α = kernelRidgeDualMinimizer K y lam := by
  have hpd := posDef_add_smul_one_of_posSemidef hK hlam
  have hmin_quad := Optimization.isMinOn_quadSteepestObj_quadMinimizer hpd y
  have hmin : IsMinOn (kernelRidgeDualObj K y lam) Set.univ (kernelRidgeDualMinimizer K y lam) := by
    intro α hα; change kernelRidgeDualObj K y lam (kernelRidgeDualMinimizer K y lam) ≤
      kernelRidgeDualObj K y lam α
    rw [kernelRidgeDualObj_eq_quadSteepestObj, kernelRidgeDualObj_eq_quadSteepestObj,
      kernelRidgeDualMinimizer_eq_quadMinimizer]
    exact mul_le_mul_of_nonneg_left (hmin_quad hα) zero_le_two
  refine ⟨hmin, fun α ↦ ⟨fun hα ↦ ?_, fun hα ↦ hα ▸ hmin⟩⟩
  have hle : kernelRidgeDualObj K y lam α ≤
      kernelRidgeDualObj K y lam (kernelRidgeDualMinimizer K y lam) := hα (Set.mem_univ _)
  rw [kernelRidgeDualObj_eq_quadSteepestObj, kernelRidgeDualObj_eq_quadSteepestObj,
    kernelRidgeDualMinimizer_eq_quadMinimizer] at hle
  exact (Optimization.quadSteepestObj_le_quadMinimizer_iff hpd).1
    (le_of_mul_le_mul_left hle two_pos)

/-- Gradient `∇ J(α) = 2 • ((K + lam • 1) α - y)` of `kernelRidgeDualObj K y lam`. -/
def kernelRidgeDualGrad (K : Matrix (Fin D) (Fin D) ℝ) (y : EuclideanSpace ℝ (Fin D))
    (lam : ℝ) (α : EuclideanSpace ℝ (Fin D)) : EuclideanSpace ℝ (Fin D) :=
  (2 : ℝ) • (Optimization.euclideanLin (K + lam • (1 : Matrix (Fin D) (Fin D) ℝ)) α - y)

/-- Defining formula for `kernelRidgeDualGrad`. -/
theorem kernelRidgeDualGrad_def (K : Matrix (Fin D) (Fin D) ℝ) (y : EuclideanSpace ℝ (Fin D))
    (lam : ℝ) (α : EuclideanSpace ℝ (Fin D)) : kernelRidgeDualGrad K y lam α =
      (2 : ℝ) • (Optimization.euclideanLin (K + lam • (1 : Matrix (Fin D) (Fin D) ℝ)) α - y) := rfl

@[simp, grind =] theorem kernelRidgeDualGrad_zero (K : Matrix (Fin D) (Fin D) ℝ)
    (y : EuclideanSpace ℝ (Fin D)) (lam : ℝ) : kernelRidgeDualGrad K y lam 0 = -(2 : ℝ) • y := by
  rw [kernelRidgeDualGrad_def, map_zero, zero_sub, smul_neg, neg_smul]

/-- Connection between `kernelRidgeDualGrad` and `Optimization.quadGrad`. -/
theorem kernelRidgeDualGrad_eq_two_smul_quadGrad (K : Matrix (Fin D) (Fin D) ℝ)
    (y : EuclideanSpace ℝ (Fin D)) (lam : ℝ) (α : EuclideanSpace ℝ (Fin D)) :
    kernelRidgeDualGrad K y lam α =
      (2 : ℝ) • Optimization.quadGrad (K + lam • (1 : Matrix (Fin D) (Fin D) ℝ)) y α := rfl

/-- Fréchet derivative of `kernelRidgeDualObj K y lam` at `α` when `K.IsSymm`. -/
theorem hasFDerivAt_kernelRidgeDualObj {K : Matrix (Fin D) (Fin D) ℝ} (hK : K.IsSymm)
    (y : EuclideanSpace ℝ (Fin D)) (lam : ℝ) (α : EuclideanSpace ℝ (Fin D)) :
    HasFDerivAt (kernelRidgeDualObj K y lam) (innerSL ℝ (kernelRidgeDualGrad K y lam α)) α := by
  have hsymm : (K + lam • (1 : Matrix (Fin D) (Fin D) ℝ)).IsSymm := by
    ext i j; simp [Matrix.add_apply, hK.apply, Matrix.one_apply, eq_comm]
  have hgrad := (hasGradientAt_iff_hasFDerivAt.1
    (Optimization.hasGradientAt_quadSteepestObj hsymm y α)).const_mul (2 : ℝ)
  rw [show (fun z ↦ (2 : ℝ) * Optimization.quadSteepestObj
      (K + lam • (1 : Matrix (Fin D) (Fin D) ℝ)) y z) = kernelRidgeDualObj K y lam by
    ext z; exact (kernelRidgeDualObj_eq_quadSteepestObj K y lam z).symm] at hgrad
  exact hgrad.congr_fderiv (by ext v; rw [kernelRidgeDualGrad_eq_two_smul_quadGrad, map_smul]; rfl)

/-- **Operator-norm smoothness of `kernelRidgeDualObj` when `K.IsSymm`.** -/
theorem hasLipschitzGrad_kernelRidgeDualObj {K : Matrix (Fin D) (Fin D) ℝ} (hK : K.IsSymm)
    (y : EuclideanSpace ℝ (Fin D)) (lam : ℝ) :
    TauCeti.HasLipschitzGrad
      (2 * ‖(Optimization.euclideanLin
        (K + lam • (1 : Matrix (Fin D) (Fin D) ℝ))).toContinuousLinearMap‖)
      (kernelRidgeDualObj K y lam) (kernelRidgeDualGrad K y lam) := by
  set T :=
    (Optimization.euclideanLin (K + lam • (1 : Matrix (Fin D) (Fin D) ℝ))).toContinuousLinearMap
  refine ⟨mul_nonneg zero_le_two (norm_nonneg T),
    fun α ↦ hasFDerivAt_kernelRidgeDualObj hK y lam α, fun α β ↦ ?_⟩
  have hsub : kernelRidgeDualGrad K y lam α - kernelRidgeDualGrad K y lam β =
      (2 : ℝ) • T (α - β) := by
    rw [kernelRidgeDualGrad_def, kernelRidgeDualGrad_def, ← smul_sub, sub_sub_sub_cancel_right,
      ← map_sub]; rfl
  rw [hsub, norm_smul, Real.norm_of_nonneg zero_le_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm T (α - β)) zero_le_two

/-- First-order stationarity at `kernelRidgeDualMinimizer` when `K.PosSemidef` and `0 < lam`. -/
theorem kernelRidgeDualGrad_minimizer {K : Matrix (Fin D) (Fin D) ℝ} (hK : K.PosSemidef)
    (y : EuclideanSpace ℝ (Fin D)) {lam : ℝ} (hlam : 0 < lam) :
    kernelRidgeDualGrad K y lam (kernelRidgeDualMinimizer K y lam) = 0 := by
  rw [kernelRidgeDualGrad_eq_two_smul_quadGrad, kernelRidgeDualMinimizer_eq_quadMinimizer,
    Optimization.quadGrad_quadMinimizer_of_posDef (posDef_add_smul_one_of_posSemidef hK hlam),
    smul_zero]

/-- Nyström low-rank kernel surrogate matrix `K̃ = K[:, S] (K[S, S])⁻¹ K[S, :]`. -/
def nystromKernelSurrogate (K : Matrix (Fin D) (Fin D) ℝ) {l : ℕ} (S : Fin l → Fin D) :
    Matrix (Fin D) (Fin D) ℝ := K.submatrix id S * (K.submatrix S S)⁻¹ * K.submatrix S id

/-- Defining formula for `nystromKernelSurrogate`. -/
theorem nystromKernelSurrogate_def (K : Matrix (Fin D) (Fin D) ℝ) {l : ℕ} (S : Fin l → Fin D) :
    nystromKernelSurrogate K S = K.submatrix id S * (K.submatrix S S)⁻¹ * K.submatrix S id := rfl

/-- **Equivalence with canonical `Matrix.nystromApprox`.** Whenever `K` is symmetric and the
landmark submatrix `K.submatrix S S` has unit determinant, `nystromKernelSurrogate K S` coincides
with `Matrix.nystromApprox K S`. -/
theorem nystromKernelSurrogate_eq_nystromApprox {K : Matrix (Fin D) (Fin D) ℝ} (hK : K.IsSymm)
    {l : ℕ} (S : Fin l → Fin D) (hdet : IsUnit (K.submatrix S S).det) :
    nystromKernelSurrogate K S = K.nystromApprox S := by
  have hunit : IsUnit (K.submatrix S S) := (Matrix.isUnit_iff_isUnit_det _).2 hdet
  have htrans : (K.submatrix id S)ᵀ = K.submatrix S id := by
    rw [Matrix.transpose_submatrix, hK.eq]
  rw [nystromKernelSurrogate_def, Matrix.nystromApprox_eq_transpose,
    Matrix.IsUnit.pinv_eq_inv hunit, htrans]

/-- **Exact Nyström kernel recovery.** Whenever `K` is symmetric, `IsUnit (K.submatrix S S).det`,
and `(K.submatrix S S).rank = K.rank`, `nystromKernelSurrogate K S = K`. -/
theorem nystromKernelSurrogate_eq_self_of_rank_eq {K : Matrix (Fin D) (Fin D) ℝ} (hK : K.IsSymm)
    {l : ℕ} (S : Fin l → Fin D) (hdet : IsUnit (K.submatrix S S).det)
    (hrank : (K.submatrix S S).rank = K.rank) :
    nystromKernelSurrogate K S = K := by
  rw [nystromKernelSurrogate_eq_nystromApprox hK S hdet]
  exact Matrix.nystromApprox_eq_self_of_rank_eq (Matrix.isHermitian_iff_isSymm.2 hK) S hrank

/-- **Symmetry of `nystromKernelSurrogate K S` when `K.IsSymm`.** -/
theorem isSymm_nystromKernelSurrogate {K : Matrix (Fin D) (Fin D) ℝ} (hK : K.IsSymm) {l : ℕ}
    (S : Fin l → Fin D) : (nystromKernelSurrogate K S).IsSymm := by
  change (nystromKernelSurrogate K S)ᵀ = nystromKernelSurrogate K S
  rw [nystromKernelSurrogate_def, Matrix.transpose_mul, Matrix.transpose_mul,
    Matrix.transpose_nonsing_inv, Matrix.transpose_submatrix, Matrix.transpose_submatrix,
    Matrix.transpose_submatrix, hK.eq, Matrix.mul_assoc]

/-- **Positive semidefiniteness of `nystromKernelSurrogate K S` when `K.PosSemidef`.** -/
theorem posSemidef_nystromKernelSurrogate {K : Matrix (Fin D) (Fin D) ℝ} (hK : K.PosSemidef)
    {l : ℕ} (S : Fin l → Fin D) : (nystromKernelSurrogate K S).PosSemidef := by
  have hconj : (K.submatrix id S)ᴴ = K.submatrix S id := by
    rw [Matrix.conjTranspose_eq_transpose_of_trivial, Matrix.transpose_submatrix,
      hK.isHermitian.isSymm.eq]
  rw [nystromKernelSurrogate_def, ← hconj]
  exact ((hK.submatrix S).inv).mul_mul_conjTranspose_same (K.submatrix id S)

/-- **Exact landmark-row interpolation of `nystromKernelSurrogate K S` when
`IsUnit (K.submatrix S S).det`.** -/
theorem nystromKernelSurrogate_submatrix_rows (K : Matrix (Fin D) (Fin D) ℝ) {l : ℕ}
    (S : Fin l → Fin D) (hdet : IsUnit (K.submatrix S S).det) :
    (nystromKernelSurrogate K S).submatrix S id = K.submatrix S id := by
  have hmul_sub : ∀ {m n p : ℕ} (A : Matrix (Fin D) (Fin m) ℝ) (B : Matrix (Fin m) (Fin n) ℝ)
      (r : Fin p → Fin D), (A * B).submatrix r id = A.submatrix r id * B := fun A B r ↦ by
    ext i j; simp [Matrix.mul_apply]
  have hid : (K.submatrix id S).submatrix S id = K.submatrix S S := by ext i j; rfl
  rw [nystromKernelSurrogate_def, hmul_sub, hmul_sub, hid, Matrix.mul_nonsing_inv _ hdet,
    Matrix.one_mul]

/-- **Rank bound `(nystromKernelSurrogate K S).rank ≤ l`.** -/
theorem rank_nystromKernelSurrogate_le (K : Matrix (Fin D) (Fin D) ℝ) {l : ℕ}
    (S : Fin l → Fin D) : (nystromKernelSurrogate K S).rank ≤ l := by
  rw [nystromKernelSurrogate_def]
  exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)).trans
    (Matrix.rank_le_width (K.submatrix id S))

/-- **Rank monotonicity `(nystromKernelSurrogate K S).rank ≤ K.rank`.** -/
theorem rank_nystromKernelSurrogate_le_rank (K : Matrix (Fin D) (Fin D) ℝ) {l : ℕ}
    (S : Fin l → Fin D) : (nystromKernelSurrogate K S).rank ≤ K.rank := by
  rw [nystromKernelSurrogate_def]
  exact ((Matrix.rank_mul_le_left _ _).trans (Matrix.rank_mul_le_left _ _)).trans
    (Matrix.rank_submatrix_le K id S)

/-- **Bi-fidelity residual identity for kernel ridge regression (`ρ = 1`).** -/
theorem kernelRidgeDualObj_sub_eq (K KTilde : Matrix (Fin D) (Fin D) ℝ)
    (y : EuclideanSpace ℝ (Fin D)) (lam : ℝ) (α : EuclideanSpace ℝ (Fin D)) :
    kernelRidgeDualObj K y lam α - kernelRidgeDualObj KTilde y lam α =
      ⟪α, Optimization.euclideanLin (K - KTilde) α⟫ := by
  rw [kernelRidgeDualObj_def, kernelRidgeDualObj_def, Optimization.euclideanLin_sub,
    LinearMap.sub_apply, inner_sub_right]; ring

/-- **Gradient discrepancy bound for kernel ridge regression surrogates.** -/
theorem norm_kernelRidgeDualGrad_sub_le (K KTilde : Matrix (Fin D) (Fin D) ℝ)
    (y : EuclideanSpace ℝ (Fin D)) (lam : ℝ) (α : EuclideanSpace ℝ (Fin D)) :
    ‖kernelRidgeDualGrad K y lam α - kernelRidgeDualGrad KTilde y lam α‖ ≤
      2 * ‖(Optimization.euclideanLin (K - KTilde)).toContinuousLinearMap‖ * ‖α‖ := by
  set T := (Optimization.euclideanLin (K - KTilde)).toContinuousLinearMap
  have hsub : kernelRidgeDualGrad K y lam α - kernelRidgeDualGrad KTilde y lam α =
      (2 : ℝ) • T α := by
    rw [kernelRidgeDualGrad_def, kernelRidgeDualGrad_def, ← smul_sub, sub_sub_sub_cancel_right,
      Optimization.euclideanLin_add, Optimization.euclideanLin_add, LinearMap.add_apply,
      LinearMap.add_apply, add_sub_add_right_eq_sub, ← LinearMap.sub_apply,
      ← Optimization.euclideanLin_sub]; rfl
  rw [hsub, norm_smul, Real.norm_of_nonneg zero_le_two, mul_assoc]
  exact mul_le_mul_of_nonneg_left (ContinuousLinearMap.le_opNorm T α) zero_le_two

/-- **Closed-ball bi-fidelity residual Lipschitz bound for symmetric `K` and `KTilde` on
`Metric.closedBall 0 R`.** -/
theorem abs_kernelRidgeDualObj_sub_on_closedBall_le {K KTilde : Matrix (Fin D) (Fin D) ℝ}
    (hK : K.IsSymm) (hKTilde : KTilde.IsSymm) (y : EuclideanSpace ℝ (Fin D)) (lam : ℝ)
    {R : ℝ} {α β : EuclideanSpace ℝ (Fin D)}
    (hα : α ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) R)
    (hβ : β ∈ Metric.closedBall (0 : EuclideanSpace ℝ (Fin D)) R) :
    |(kernelRidgeDualObj K y lam α - kernelRidgeDualObj KTilde y lam α) -
        (kernelRidgeDualObj K y lam β - kernelRidgeDualObj KTilde y lam β)| ≤
      2 * ‖(Optimization.euclideanLin (K - KTilde)).toContinuousLinearMap‖ * R * ‖α - β‖ := by
  rw [Metric.mem_closedBall, dist_zero_right] at hα hβ
  set B := K - KTilde
  have hsym : ⟪α, Optimization.euclideanLin B β⟫ = ⟪β, Optimization.euclideanLin B α⟫ := by
    rw [Optimization.inner_euclideanLin_symm (hK.sub hKTilde) α β, real_inner_comm]
  have hpol : (kernelRidgeDualObj K y lam α - kernelRidgeDualObj KTilde y lam α) -
      (kernelRidgeDualObj K y lam β - kernelRidgeDualObj KTilde y lam β) =
      ⟪α + β, Optimization.euclideanLin B (α - β)⟫ := by
    rw [kernelRidgeDualObj_sub_eq, kernelRidgeDualObj_sub_eq, map_sub, inner_add_left,
      inner_sub_right, inner_sub_right]; linarith
  have hαβ_norm : ‖α + β‖ ≤ 2 * R :=
    (norm_add_le α β).trans ((add_le_add hα hβ).trans_eq (by ring))
  have hB_norm : ‖Optimization.euclideanLin B (α - β)‖ ≤
      ‖(Optimization.euclideanLin B).toContinuousLinearMap‖ * ‖α - β‖ :=
    ContinuousLinearMap.le_opNorm (Optimization.euclideanLin B).toContinuousLinearMap (α - β)
  rw [hpol]
  calc
    |⟪α + β, Optimization.euclideanLin B (α - β)⟫|
        ≤ ‖α + β‖ * ‖Optimization.euclideanLin B (α - β)‖ := abs_real_inner_le_norm _ _
    _ ≤ (2 * R) * (‖(Optimization.euclideanLin B).toContinuousLinearMap‖ * ‖α - β‖) :=
          mul_le_mul hαβ_norm hB_norm (norm_nonneg _) (by linarith [norm_nonneg α])
    _ = 2 * ‖(Optimization.euclideanLin B).toContinuousLinearMap‖ * R * ‖α - β‖ := by ring

end KernelRidgeRegression

end Papers.arxiv_2505_00162

end
