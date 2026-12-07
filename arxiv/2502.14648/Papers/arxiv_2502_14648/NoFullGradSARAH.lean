module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Daniil Medyakov, Gleb Molodtsov, Savelii
   Chezhegov, Alexey Rebrikov, Aleksandr Beznosikov, "Variance Reduction Methods Do Not Need to
   Compute Full Gradients: Improved Efficiency through Shuffling", arXiv:2502.14648 (v2),
   https://arxiv.org/abs/2502.14648. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2502_14648.Preliminaries

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

/-!
# No Full Grad SARAH: Shuffling Convergence for Smooth Non-Convex and Strongly Convex Finite Sums

Formalization of Section 5.3 (`\ref{subsection:sarahalgorithm}`) and Appendix D
(`\ref{nfgsarah_appendix}`) of Medyakov, Molodtsov, Chezhegov, Rebrikov, and Beznosikov
(`arXiv:2502.14648v2`), defining **No Full Grad SARAH** (`Alg. 2`) and proving its
epoch descent lemma, variance-error bounds, non-convex stationarity rate, strongly convex linear
rate, oracle complexity bounds, and non-degenerate quadratic witness under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2502_14648.NFGSarahInnerState`, `Papers.arxiv_2502_14648.nfgSarahInnerStep`,
  `Papers.arxiv_2502_14648.nfgSarahInnerIter`, `Papers.arxiv_2502_14648.nfgSarahEpoch`,
  `Papers.arxiv_2502_14648.nfgSarahEpochX`, `Papers.arxiv_2502_14648.nfgSarahEpochV`,
  `Papers.arxiv_2502_14648.nfgSarahInnerV`, `Papers.arxiv_2502_14648.nfgSarahInnerTildeV`,
  `Papers.arxiv_2502_14648.nfgSarahInnerX`:
  algorithm state, inner/outer recursions, and accessors for `x_s^0`, `v_s`, `v_s^t`,
  `\widetilde{v}`, and `x_s^t`.
* `Papers.arxiv_2502_14648.nfgSarahInnerV_succ`,
  `Papers.arxiv_2502_14648.nfgSarahInnerX_succ_of_le`,
  `Papers.arxiv_2502_14648.nfgSarahInnerX_sub_epochX`,
  `Papers.arxiv_2502_14648.nfgSarahEpochX_succ_sub`,
  `Papers.arxiv_2502_14648.nfgSarahEpochV_succ`,
  `Papers.arxiv_2502_14648.nfgSarahInnerV_zero_epoch`,
  `Papers.arxiv_2502_14648.nfgSarahInnerX_zero_epoch`,
  `Papers.arxiv_2502_14648.nfgSarahEpochX_one`, `Papers.arxiv_2502_14648.nfgSarahEpochV_one`:
  step recurrences, telescoping sums, empirical-mean equality, and epoch-0 initialization.
* `Papers.arxiv_2502_14648.nfgSarah_epoch_descent_le`,
  `Papers.arxiv_2502_14648.nfgSarah_avg_grad_diff_sum_eq`,
  `Papers.arxiv_2502_14648.nfgSarah_avg_grad_err_le_step`,
  `Papers.arxiv_2502_14648.nfgSarah_avg_grad_err_le`:
  one-epoch descent inequality (`0 < γ ≤ 1 / (L * (n + 1))`), inner-epoch averaging identity,
  and two-epoch variance-error bound (`0 < γ ≤ 1 / (3 * L)`).
* `Papers.arxiv_2502_14648.nfgSarah_nonconvex_avg_grad_sq_le`,
  `Papers.arxiv_2502_14648.nfgSarah_nonconvex_complexity`,
  `Papers.arxiv_2502_14648.nfgSarah_stronglyConvex_subopt_le`,
  `Papers.arxiv_2502_14648.nfgSarah_stronglyConvex_complexity`:
  non-convex `O(n L / ε^2)` stationarity rate, strongly convex linear rate
  `(1 - γ μ (n + 1) / 2)^S` for all `n ≥ 1` and `S : ℕ`, and `O((n L / μ) log(1 / ε))` complexity.
* `Papers.arxiv_2502_14648.nfgSarah_nondegenerate_witness`,
  `Papers.arxiv_2502_14648.nfgSarah_lemma5_step_i_counterexample`,
  `Papers.arxiv_2502_14648.nfgSarah_lemma6_ineq12_counterexample`,
  `Papers.arxiv_2502_14648.nfgSarah_theorem4_succ_exponent_counterexample`:
  concrete non-degenerate `n = 2` witness and verified counterexamples to source-proof steps.

## Source correspondence

From `aistats2026.tex` (`arXiv:2502.14648v2`):
* Section `\ref{subsection:sarahalgorithm}`, Algorithm `\ref{alg:sarah}`:
  `NFGSarahInnerState`, `nfgSarahInnerStep`, `nfgSarahInnerIter`, `nfgSarahEpoch`,
  `nfgSarahEpochX`, `nfgSarahEpochV`, `nfgSarahInnerV`, `nfgSarahInnerTildeV`, `nfgSarahInnerX`.
* Appendix Lemma `\ref{lemma4}`: `nfgSarah_epoch_descent_le`.
* Section `\ref{subsection:sarahnonconvex}` / Appendix Lemma `\ref{l1:sarahmain}` / `\ref{lemma5}`:
  `nfgSarah_avg_grad_diff_sum_eq`, `nfgSarah_avg_grad_err_le_step`.
* Section `\ref{subsection:sarahnonconvex}` / Appendix Lemma `\ref{l2:sarahmain}` / `\ref{lemma6}`:
  `nfgSarah_avg_grad_err_le`.
* Section `\ref{subsection:sarahnonconvex}` / Appendix Theorem `\ref{th1:sarahmain}` /
  `\ref{theorem3}`: `nfgSarah_nonconvex_avg_grad_sq_le`, `nfgSarah_nonconvex_complexity`.
* Section `\ref{subsection:sarahstringlyconvex}` / Appendix Theorem `\ref{th2:sarahmain}` /
  `\ref{theorem4}`: `nfgSarah_stronglyConvex_subopt_le`, `nfgSarah_stronglyConvex_complexity`.

## Formalization Notes

Four compiled-source discrepancies appear in Section `\ref{nfgsarah_appendix}` of
`arXiv:2502.14648v2`:
1. Equation `\eqref{sarah:update}` writes `\nabla f_{\pi_s^t}(\omega_s)` instead of
   `\nabla f_{\pi_s^t}(x_s^{t-1})`; Algorithm `\ref{alg:sarah}` line `\ref{algsarah:line9}` and
   Lemmas `\ref{lemma5}`–`\ref{lemma6}` use the intended `x_s^{t-1}`.
2. In the proof of Lemma `\ref{lemma5}`, step `(i)` claiming
   `‖n⁻¹ ∑_{t=1}^n (n - t + 1) a_t‖^2 ≤ ‖∑_{t=1}^n a_t‖^2` is false in general
   (`nfgSarah_lemma5_step_i_counterexample`); the lemma holds via discrete Cauchy–Schwarz.
3. In the proof of Lemma `\ref{lemma6}`, inequality `\eqref{l6:ineq12}` sums `n` steps instead of
   `n + 1` steps and fails at `n = 1` (`nfgSarah_lemma6_ineq12_counterexample`); the lemma holds
   by bounding `‖v_{s-1}^n‖^2` separately and splitting `n ∈ {1, 2, 3}` and `n ≥ 4`.
4. In Theorem `\ref{theorem4}`, `n ≥ 2` is unnecessary (`n ≥ 1` suffices) and the exponent is `S`
   rather than `S + 1` since epoch `0` has `v_0 = 0`, `x_1^0 = x_0`
   (`nfgSarah_theorem4_succ_exponent_counterexample`).
-/

@[expose] public section

noncomputable section

open Finset Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2502_14648

/-! ### Algorithm `No Full Grad SARAH` definitions and exact identities -/

section AlgorithmDefs

variable {H : Type*} [AddCommGroup H] [Module ℝ H]

/-- Inner-epoch algorithmic state of `No Full Grad SARAH`, storing previous iterate `xPrev`,
current iterate `xCurr`, recursive variance-reduced direction `vCurr`, and online moving average
`tildeV` used to initialize the next epoch's gradient approximation. -/
@[ext]
structure NFGSarahInnerState (H : Type*) where
  /-- Previous inner iterate `x_s^t`. -/
  xPrev : H
  /-- Current inner iterate `x_s^{t+1}`. -/
  xCurr : H
  /-- Current recursive SARAH gradient estimator `v_s^t`. -/
  vCurr : H
  /-- Online moving average `\widetilde{v}_s^t` of stochastic gradients seen so far. -/
  tildeV : H

/-- Single inner-epoch transition step at zero-based index `t` (`0 ≤ t < n`). -/
def nfgSarahInnerStep {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (perm : Equiv.Perm (Fin n))
    (t : ℕ) (st : NFGSarahInnerState H) : NFGSarahInnerState H :=
  if ht : t < n then
    let idx : Fin n := perm ⟨t, ht⟩
    let gCurr := g idx st.xCurr
    let tildeV' := movingAvgStep t st.tildeV gCurr
    let vNext := st.vCurr + (n : ℝ)⁻¹ • (gCurr - g idx st.xPrev)
    let xNext := st.xCurr - γ • vNext
    ⟨st.xCurr, xNext, vNext, tildeV'⟩
  else st

/-- Defining formula for `nfgSarahInnerStep`. -/
theorem nfgSarahInnerStep_def {n : ℕ} (g : Fin n → H → H) (γ : ℝ)
    (perm : Equiv.Perm (Fin n)) (t : ℕ) (st : NFGSarahInnerState H) :
    nfgSarahInnerStep g γ perm t st =
      if ht : t < n then
        let idx : Fin n := perm ⟨t, ht⟩
        let gCurr := g idx st.xCurr
        let tildeV' := movingAvgStep t st.tildeV gCurr
        let vNext := st.vCurr + (n : ℝ)⁻¹ • (gCurr - g idx st.xPrev)
        let xNext := st.xCurr - γ • vNext
        ⟨st.xCurr, xNext, vNext, tildeV'⟩
      else st := rfl

/-- Inner-loop state after `t` inner updates starting from `(xStart, vStart)`. -/
def nfgSarahInnerIter {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (perm : Equiv.Perm (Fin n))
    (xStart vStart : H) : ℕ → NFGSarahInnerState H
  | 0 => ⟨xStart, xStart - γ • vStart, vStart, 0⟩
  | t + 1 => nfgSarahInnerStep g γ perm t (nfgSarahInnerIter g γ perm xStart vStart t)

/-- Base value of `nfgSarahInnerIter` at `t = 0`. -/
@[simp, grind =] theorem nfgSarahInnerIter_zero {n : ℕ} (g : Fin n → H → H) (γ : ℝ)
    (perm : Equiv.Perm (Fin n)) (xStart vStart : H) :
    nfgSarahInnerIter g γ perm xStart vStart 0 = ⟨xStart, xStart - γ • vStart, vStart, 0⟩ := rfl

/-- Recursive step of `nfgSarahInnerIter`. -/
@[simp, grind =] theorem nfgSarahInnerIter_succ {n : ℕ} (g : Fin n → H → H) (γ : ℝ)
    (perm : Equiv.Perm (Fin n)) (xStart vStart : H) (t : ℕ) :
    nfgSarahInnerIter g γ perm xStart vStart (t + 1) =
      nfgSarahInnerStep g γ perm t (nfgSarahInnerIter g γ perm xStart vStart t) := rfl

/-- Outer-epoch pair `(x_s^0, v_s)` initialized at `(x₀, 0)`. -/
def nfgSarahEpoch {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (π : ℕ → Equiv.Perm (Fin n))
    (x₀ : H) : ℕ → H × H
  | 0 => (x₀, 0)
  | s + 1 =>
    let pair := nfgSarahEpoch g γ π x₀ s
    let st := nfgSarahInnerIter g γ (π s) pair.1 pair.2 n
    (st.xCurr, st.tildeV)

/-- Initial outer-epoch pair `(x₀, 0)` at `s = 0`. -/
@[simp, grind =] theorem nfgSarahEpoch_zero {n : ℕ} (g : Fin n → H → H) (γ : ℝ)
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) : nfgSarahEpoch g γ π x₀ 0 = (x₀, 0) := rfl

/-- Outer-epoch transition from `s` to `s + 1`. -/
@[simp, grind =] theorem nfgSarahEpoch_succ {n : ℕ} (g : Fin n → H → H) (γ : ℝ)
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (s : ℕ) :
    nfgSarahEpoch g γ π x₀ (s + 1) =
      let pair := nfgSarahEpoch g γ π x₀ s
      let st := nfgSarahInnerIter g γ (π s) pair.1 pair.2 n
      (st.xCurr, st.tildeV) := rfl

/-- Epoch starting point `x_s^0`. -/
def nfgSarahEpochX {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (π : ℕ → Equiv.Perm (Fin n))
    (x₀ : H) (s : ℕ) : H := (nfgSarahEpoch g γ π x₀ s).1

/-- Defining formula for `nfgSarahEpochX`. -/
theorem nfgSarahEpochX_def {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (π : ℕ → Equiv.Perm (Fin n))
    (x₀ : H) (s : ℕ) : nfgSarahEpochX g γ π x₀ s = (nfgSarahEpoch g γ π x₀ s).1 := rfl

/-- Epoch initial gradient approximation `v_s`. -/
def nfgSarahEpochV {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (π : ℕ → Equiv.Perm (Fin n))
    (x₀ : H) (s : ℕ) : H := (nfgSarahEpoch g γ π x₀ s).2

/-- Defining formula for `nfgSarahEpochV`. -/
theorem nfgSarahEpochV_def {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (π : ℕ → Equiv.Perm (Fin n))
    (x₀ : H) (s : ℕ) : nfgSarahEpochV g γ π x₀ s = (nfgSarahEpoch g γ π x₀ s).2 := rfl

/-- Initial epoch point `x_0^0 = x₀`. -/
@[simp, grind =] theorem nfgSarahEpochX_zero {n : ℕ} (g : Fin n → H → H) (γ : ℝ)
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) : nfgSarahEpochX g γ π x₀ 0 = x₀ := rfl

/-- Initial epoch gradient approximation `v_0 = 0`. -/
@[simp, grind =] theorem nfgSarahEpochV_zero {n : ℕ} (g : Fin n → H → H) (γ : ℝ)
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) : nfgSarahEpochV g γ π x₀ 0 = 0 := rfl

/-- Inner-epoch recursive gradient estimator `v_s^t` (`0 ≤ t ≤ n`). -/
def nfgSarahInnerV {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (π : ℕ → Equiv.Perm (Fin n))
    (x₀ : H) (s t : ℕ) : H :=
  (nfgSarahInnerIter g γ (π s) (nfgSarahEpochX g γ π x₀ s) (nfgSarahEpochV g γ π x₀ s) t).vCurr

/-- Defining formula for `nfgSarahInnerV`. -/
theorem nfgSarahInnerV_def {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (π : ℕ → Equiv.Perm (Fin n))
    (x₀ : H) (s t : ℕ) : nfgSarahInnerV g γ π x₀ s t = (nfgSarahInnerIter g γ (π s)
      (nfgSarahEpochX g γ π x₀ s) (nfgSarahEpochV g γ π x₀ s) t).vCurr := rfl

/-- Inner-epoch moving-average state after `t` inner updates (`0 ≤ t ≤ n`). -/
def nfgSarahInnerTildeV {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (π : ℕ → Equiv.Perm (Fin n))
    (x₀ : H) (s t : ℕ) : H :=
  (nfgSarahInnerIter g γ (π s) (nfgSarahEpochX g γ π x₀ s) (nfgSarahEpochV g γ π x₀ s) t).tildeV

/-- Defining formula for `nfgSarahInnerTildeV`. -/
theorem nfgSarahInnerTildeV_def {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (π : ℕ → Equiv.Perm (Fin n))
    (x₀ : H) (s t : ℕ) : nfgSarahInnerTildeV g γ π x₀ s t = (nfgSarahInnerIter g γ (π s)
      (nfgSarahEpochX g γ π x₀ s) (nfgSarahEpochV g γ π x₀ s) t).tildeV := rfl

/-- Inner-epoch iterate `x_s^t` (`0 ≤ t ≤ n + 1`). -/
def nfgSarahInnerX {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (π : ℕ → Equiv.Perm (Fin n))
    (x₀ : H) (s : ℕ) : ℕ → H
  | 0 => nfgSarahEpochX g γ π x₀ s
  | t + 1 =>
    (nfgSarahInnerIter g γ (π s) (nfgSarahEpochX g γ π x₀ s) (nfgSarahEpochV g γ π x₀ s) t).xCurr

/-- Initial inner iterate `x_s^0 = nfgSarahEpochX g γ π x₀ s`. -/
@[simp, grind =]
theorem nfgSarahInnerX_zero {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (π : ℕ → Equiv.Perm (Fin n))
    (x₀ : H) (s : ℕ) : nfgSarahInnerX g γ π x₀ s 0 = nfgSarahEpochX g γ π x₀ s := rfl

/-- Successor inner iterate `x_s^{t+1}` equals `.xCurr` after `t` inner updates. -/
@[simp, grind =]
theorem nfgSarahInnerX_succ {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (π : ℕ → Equiv.Perm (Fin n))
    (x₀ : H) (s t : ℕ) : nfgSarahInnerX g γ π x₀ s (t + 1) = (nfgSarahInnerIter g γ (π s)
      (nfgSarahEpochX g γ π x₀ s) (nfgSarahEpochV g γ π x₀ s) t).xCurr := rfl

/-- Initial inner gradient estimator `v_s^0 = v_s`. -/
@[simp, grind =]
theorem nfgSarahInnerV_zero {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (π : ℕ → Equiv.Perm (Fin n))
    (x₀ : H) (s : ℕ) : nfgSarahInnerV g γ π x₀ s 0 = nfgSarahEpochV g γ π x₀ s := rfl

/-- Initial inner moving average equals `0`. -/
@[simp, grind =] theorem nfgSarahInnerTildeV_zero {n : ℕ} (g : Fin n → H → H) (γ : ℝ)
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (s : ℕ) : nfgSarahInnerTildeV g γ π x₀ s 0 = 0 := rfl

/-- Restart inner step `x_s^1 = x_s^0 - γ • v_s^0`. -/
theorem nfgSarahInnerX_one {n : ℕ} (g : Fin n → H → H) (γ : ℝ)
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (s : ℕ) :
    nfgSarahInnerX g γ π x₀ s 1 = nfgSarahEpochX g γ π x₀ s - γ • nfgSarahEpochV g γ π x₀ s := rfl

/-- Next epoch starting point `x_{s+1}^0` coincides with `x_s^{n+1}`. -/
theorem nfgSarahEpochX_succ {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (π : ℕ → Equiv.Perm (Fin n))
    (x₀ : H) (s : ℕ) : nfgSarahEpochX g γ π x₀ (s + 1) = nfgSarahInnerX g γ π x₀ s (n + 1) := rfl

/-- Next epoch gradient approximation `v_{s+1}` coincides with `nfgSarahInnerTildeV ... s n`. -/
theorem nfgSarahEpochV_succ_eq_tildeV {n : ℕ} (g : Fin n → H → H) (γ : ℝ)
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (s : ℕ) :
    nfgSarahEpochV g γ π x₀ (s + 1) = nfgSarahInnerTildeV g γ π x₀ s n := rfl

private lemma nfgSarahInnerIter_xPrev_eq {n : ℕ} (g : Fin n → H → H) (γ : ℝ)
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (s t : ℕ) (ht : t ≤ n) :
    (nfgSarahInnerIter g γ (π s) (nfgSarahEpochX g γ π x₀ s)
      (nfgSarahEpochV g γ π x₀ s) t).xPrev = nfgSarahInnerX g γ π x₀ s t := by
  cases t with | zero => rfl | succ k =>
    rw [nfgSarahInnerIter_succ, nfgSarahInnerStep_def, dite_eq_left (by omega), nfgSarahInnerX_succ]

/-- Inner-loop gradient estimator recurrence for `t < n`. -/
theorem nfgSarahInnerV_succ {n : ℕ} (g : Fin n → H → H) (γ : ℝ)
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (s t : ℕ) (ht : t < n) :
    nfgSarahInnerV g γ π x₀ s (t + 1) =
      nfgSarahInnerV g γ π x₀ s t +
        (n : ℝ)⁻¹ • (g (π s ⟨t, ht⟩) (nfgSarahInnerX g γ π x₀ s (t + 1)) -
          g (π s ⟨t, ht⟩) (nfgSarahInnerX g γ π x₀ s t)) := by
  rw [nfgSarahInnerV_def, nfgSarahInnerIter_succ, nfgSarahInnerStep_def, dite_eq_left ht]
  dsimp only; rw [nfgSarahInnerIter_xPrev_eq g γ π x₀ s t ht.le, nfgSarahInnerX_succ,
    nfgSarahInnerV_def]

/-- Inner-loop iterate update `x_s^{t+1} = x_s^t - γ • v_s^t` for every `0 ≤ t ≤ n`. -/
theorem nfgSarahInnerX_succ_of_le {n : ℕ} (g : Fin n → H → H) (γ : ℝ)
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (s t : ℕ) (ht : t ≤ n) :
    nfgSarahInnerX g γ π x₀ s (t + 1) =
      nfgSarahInnerX g γ π x₀ s t - γ • nfgSarahInnerV g γ π x₀ s t := by
  cases t with | zero => simp | succ k =>
    have hk : k < n := by omega
    rw [nfgSarahInnerX_succ, nfgSarahInnerIter_succ, nfgSarahInnerStep_def, dite_eq_left hk]
    dsimp only; rw [nfgSarahInnerX_succ, nfgSarahInnerV_def, nfgSarahInnerIter_succ,
      nfgSarahInnerStep_def, dite_eq_left hk]

/-- Telescoping inner-epoch displacement `x_s^m - x_s^0 = -γ • ∑ t ∈ range m, v_s^t` for all
`m ≤ n + 1`. -/
theorem nfgSarahInnerX_sub_epochX {n : ℕ} (g : Fin n → H → H) (γ : ℝ)
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (s m : ℕ) (hm : m ≤ n + 1) :
    nfgSarahInnerX g γ π x₀ s m - nfgSarahEpochX g γ π x₀ s =
      -γ • ∑ t ∈ Finset.range m, nfgSarahInnerV g γ π x₀ s t := by
  induction m with | zero => simp | succ k ih =>
    rw [Finset.sum_range_succ, smul_add, ← ih (by omega),
      nfgSarahInnerX_succ_of_le g γ π x₀ s k (by omega), neg_smul]; abel

/-- Net outer-epoch displacement `x_{s+1}^0 - x_s^0 = -γ • ∑ t : Fin (n + 1), v_s^t`. -/
theorem nfgSarahEpochX_succ_sub {n : ℕ} (g : Fin n → H → H) (γ : ℝ)
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (s : ℕ) :
    nfgSarahEpochX g γ π x₀ (s + 1) - nfgSarahEpochX g γ π x₀ s =
      -γ • ∑ t : Fin (n + 1), nfgSarahInnerV g γ π x₀ s t := by
  rw [nfgSarahEpochX_succ, nfgSarahInnerX_sub_epochX g γ π x₀ s (n + 1) le_rfl,
    Fin.sum_univ_eq_sum_range]

private lemma nfgSarahInnerTildeV_eq_movingAvg {n : ℕ} (g : Fin n → H → H) (γ : ℝ)
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (s t : ℕ) (ht : t ≤ n) :
    nfgSarahInnerTildeV g γ π x₀ s t =
      movingAvg (fun k ↦ if hk : k < n then
        g (π s ⟨k, hk⟩) (nfgSarahInnerX g γ π x₀ s (k + 1)) else 0) t := by
  induction t with | zero => simp | succ k ih =>
    have hk : k < n := by omega
    rw [nfgSarahInnerTildeV_def, nfgSarahInnerIter_succ, nfgSarahInnerStep_def, dite_eq_left hk]
    dsimp only; rw [← nfgSarahInnerTildeV_def, ih hk.le, movingAvg_succ, dite_eq_left hk,
      nfgSarahInnerX_succ]

/-- Next epoch gradient approximation equals the empirical mean of epoch `s` stochastic gradients
(`0 < n`). -/
theorem nfgSarahEpochV_succ {n : ℕ} (hn : 0 < n) (g : Fin n → H → H) (γ : ℝ)
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (s : ℕ) :
    nfgSarahEpochV g γ π x₀ (s + 1) =
      (n : ℝ)⁻¹ • ∑ j : Fin n, g (π s j) (nfgSarahInnerX g γ π x₀ s (j.1 + 1)) := by
  rw [nfgSarahEpochV_succ_eq_tildeV, nfgSarahInnerTildeV_eq_movingAvg g γ π x₀ s n le_rfl,
    movingAvg_fin_eq_inv_smul_sum hn]
  exact congrArg ((n : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun j _ ↦ by simp [j.isLt])

/-- In epoch `0`, every inner gradient estimator vanishes: `v_0^t = 0` for `t ≤ n`. -/
theorem nfgSarahInnerV_zero_epoch {n : ℕ} (g : Fin n → H → H) (γ : ℝ)
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) :
    ∀ t ≤ n, nfgSarahInnerV g γ π x₀ 0 t = 0 ∧
      nfgSarahInnerX g γ π x₀ 0 t = x₀ ∧ nfgSarahInnerX g γ π x₀ 0 (t + 1) = x₀ := by
  intro t ht; induction t with | zero => simp | succ k ih =>
    obtain ⟨hv, hx0, hx1⟩ := ih (by omega)
    have hvn := nfgSarahInnerV_succ g γ π x₀ 0 k (by omega)
    rw [hv, hx0, hx1, sub_self, smul_zero, add_zero] at hvn
    have hx2 := nfgSarahInnerX_succ_of_le g γ π x₀ 0 (k + 1) ht
    rw [hx1, hvn, smul_zero, sub_zero] at hx2
    exact ⟨hvn, hx1, hx2⟩

/-- In epoch `0`, every inner iterate remains at `x₀` for `t ≤ n + 1`. -/
theorem nfgSarahInnerX_zero_epoch {n : ℕ} (g : Fin n → H → H) (γ : ℝ)
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) {t : ℕ} (ht : t ≤ n + 1) :
    nfgSarahInnerX g γ π x₀ 0 t = x₀ := by
  cases t with | zero => simp | succ k =>
    exact (nfgSarahInnerV_zero_epoch g γ π x₀ k (by omega)).2.2

/-- After epoch `0`, the starting iterate of epoch `1` is still `x_1^0 = x₀`. -/
theorem nfgSarahEpochX_one {n : ℕ} (g : Fin n → H → H) (γ : ℝ)
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) : nfgSarahEpochX g γ π x₀ 1 = x₀ :=
  nfgSarahInnerX_zero_epoch g γ π x₀ le_rfl

/-- After epoch `0`, `v_1 = TauCeti.finiteSumGrad g x₀` whenever `0 < n`. -/
theorem nfgSarahEpochV_one {n : ℕ} (hn : 0 < n) (g : Fin n → H → H) (γ : ℝ)
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) :
    nfgSarahEpochV g γ π x₀ 1 = TauCeti.finiteSumGrad g x₀ := by
  rw [nfgSarahEpochV_succ hn, TauCeti.finiteSumGrad_def]; refine congrArg ((n : ℝ)⁻¹ • ·) ?_
  have hterm : ∑ j : Fin n, g (π 0 j) (nfgSarahInnerX g γ π x₀ 0 (j.1 + 1)) =
      ∑ j : Fin n, g (π 0 j) x₀ :=
    Finset.sum_congr rfl fun j _ ↦ by rw [nfgSarahInnerX_zero_epoch g γ π x₀ (by omega)]
  rw [hterm]; exact Equiv.sum_comp (π 0) fun i ↦ g i x₀

end AlgorithmDefs

/-! ### One-epoch descent and variance-error lemmas -/

section EpochLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **One-epoch smoothness descent** for `No Full Grad SARAH`: when `0 < n`, `0 < L`, each `f i`
has `L`-Lipschitz gradient `g i`, and `0 < γ ≤ 1 / (L * (n + 1))`, every epoch `s` satisfies
`F (x_{s+1}^0) ≤ F (x_s^0) - (γ * (n + 1) / 2) * ‖G (x_s^0)‖^2 +
  (γ * (n + 1) / 2) * ‖G (x_s^0) - (n + 1)⁻¹ • ∑ t : Fin (n + 1), v_s^t‖^2`. -/
theorem nfgSarah_epoch_descent_le {n : ℕ} (hn : 0 < n) {L γ : ℝ} (hL : 0 < L)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / (L * ((n : ℝ) + 1)))
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (s : ℕ) :
    TauCeti.finiteSumObj f (nfgSarahEpochX g γ π x₀ (s + 1)) ≤
      TauCeti.finiteSumObj f (nfgSarahEpochX g γ π x₀ s) -
        (γ * ((n : ℝ) + 1) / 2) * ‖TauCeti.finiteSumGrad g (nfgSarahEpochX g γ π x₀ s)‖ ^ 2 +
        (γ * ((n : ℝ) + 1) / 2) *
          ‖TauCeti.finiteSumGrad g (nfgSarahEpochX g γ π x₀ s) -
            ((n : ℝ) + 1)⁻¹ • ∑ t : Fin (n + 1), nfgSarahInnerV g γ π x₀ s t‖ ^ 2 := by
  set F := TauCeti.finiteSumObj f; set G := TauCeti.finiteSumGrad g
  set xs := nfgSarahEpochX g γ π x₀ s; set xsNext := nfgSarahEpochX g γ π x₀ (s + 1)
  set vbar : H := ((n : ℝ) + 1)⁻¹ • ∑ t : Fin (n + 1), nfgSarahInnerV g γ π x₀ s t
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdiff : xsNext - xs = -(γ * ((n : ℝ) + 1)) • vbar := by
    change nfgSarahEpochX g γ π x₀ (s + 1) - nfgSarahEpochX g γ π x₀ s = _
    rw [nfgSarahEpochX_succ_sub, neg_smul, neg_smul, smul_smul]; congr 1; field_simp [hn1_pos.ne']
  have hF := TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth
  have hdesc := hF.apply_le_add_inner_add_div_norm_sq xs xsNext
  change F xsNext ≤ F xs + ⟪G xs, xsNext - xs⟫ + L / 2 * ‖xsNext - xs‖ ^ 2 at hdesc
  rw [hdiff, neg_smul, inner_neg_right, real_inner_smul_right, norm_neg, norm_smul,
    Real.norm_of_nonneg (mul_nonneg hγ_pos.le hn1_pos.le), mul_pow] at hdesc
  have hpol : 2 * ⟪G xs, vbar⟫ = ‖G xs‖ ^ 2 + ‖vbar‖ ^ 2 - ‖G xs - vbar‖ ^ 2 := by
    linarith [norm_sub_sq_real (G xs) vbar]
  have hγL : γ * ((n : ℝ) + 1) * L ≤ 1 := by
    have h := mul_le_mul_of_nonneg_right hγ_le (mul_pos hL hn1_pos).le
    rw [one_div_mul_cancel (mul_pos hL hn1_pos).ne'] at h; linarith
  have hdrop : 0 ≤ (γ * ((n : ℝ) + 1) / 2) * (1 - γ * ((n : ℝ) + 1) * L) * ‖vbar‖ ^ 2 :=
    mul_nonneg (mul_nonneg (by positivity) (sub_nonneg.2 hγL)) (sq_nonneg _)
  have hinner : γ * ((n : ℝ) + 1) * ⟪G xs, vbar⟫ =
      (γ * ((n : ℝ) + 1) / 2) * (‖G xs‖ ^ 2 + ‖vbar‖ ^ 2 - ‖G xs - vbar‖ ^ 2) := by
    rw [show γ * ((n : ℝ) + 1) * ⟪G xs, vbar⟫ = (γ * ((n : ℝ) + 1) / 2) * (2 * ⟪G xs, vbar⟫) by
      ring, hpol]
  linarith

private lemma sum_range_sum_range_eq {E : Type*} [AddCommMonoid E] [Module ℝ E]
    (u : ℕ → E) (r : ℕ) :
    ∑ k ∈ Finset.range (r + 1), ∑ j ∈ Finset.range k, u j =
      ∑ j ∈ Finset.range r, ((r - j : ℕ) : ℝ) • u j := by
  induction r with | zero => simp | succ r ih =>
    rw [Finset.sum_range_succ, ih, Finset.sum_range_succ, Finset.sum_range_succ]
    have hcast : ∀ j ∈ Finset.range r,
        (((r + 1 - j : ℕ) : ℝ)) • u j = ((r - j : ℕ) : ℝ) • u j + u j := fun j hj ↦ by
      have hjr : j < r := Finset.mem_range.1 hj
      rw [show r + 1 - j = (r - j) + 1 by omega, Nat.cast_succ, add_smul, one_smul]
    rw [Finset.sum_congr rfl hcast, Finset.sum_add_distrib, show r + 1 - r = 1 by omega,
      Nat.cast_one, one_smul]; abel

/-- Exact weighted-difference representation for the sum of inner SARAH estimators `v_s^t` over
`t = 0, ..., n`. -/
theorem nfgSarah_avg_grad_diff_sum_eq {n : ℕ} (g : Fin n → H → H) (γ : ℝ)
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (s : ℕ) :
    ∑ t : Fin (n + 1), nfgSarahInnerV g γ π x₀ s t =
      ((n : ℝ) + 1) • nfgSarahEpochV g γ π x₀ s +
        ∑ t : Fin n, (((n : ℝ) - (t.1 : ℝ)) / (n : ℝ)) •
          (g (π s t) (nfgSarahInnerX g γ π x₀ s (t.1 + 1)) -
            g (π s t) (nfgSarahInnerX g γ π x₀ s t.1)) := by
  let a : ℕ → H := fun j ↦ if hj : j < n then (n : ℝ)⁻¹ •
    (g (π s ⟨j, hj⟩) (nfgSarahInnerX g γ π x₀ s (j + 1)) -
      g (π s ⟨j, hj⟩) (nfgSarahInnerX g γ π x₀ s j)) else 0
  have hv_eq : ∀ k ≤ n, nfgSarahInnerV g γ π x₀ s k =
      nfgSarahEpochV g γ π x₀ s + ∑ j ∈ Finset.range k, a j := by
    intro k hk; induction k with | zero => simp | succ k ih =>
      have hk_lt : k < n := by omega
      rw [nfgSarahInnerV_succ g γ π x₀ s k hk_lt, ih hk_lt.le, Finset.sum_range_succ, add_assoc]
      simp [a, hk_lt]
  rw [Fin.sum_univ_eq_sum_range]
  have hsum_congr : ∑ t ∈ Finset.range (n + 1), nfgSarahInnerV g γ π x₀ s t =
      ∑ t ∈ Finset.range (n + 1), (nfgSarahEpochV g γ π x₀ s + ∑ j ∈ Finset.range t, a j) :=
    Finset.sum_congr rfl fun t ht ↦ hv_eq t (Nat.lt_succ_iff.1 (Finset.mem_range.1 ht))
  rw [hsum_congr, Finset.sum_add_distrib, Finset.sum_const, Finset.card_range,
    ← Nat.cast_smul_eq_nsmul ℝ (n + 1), Nat.cast_succ, sum_range_sum_range_eq a n,
    ← Fin.sum_univ_eq_sum_range]
  congr 1; refine Finset.sum_congr rfl fun t _ ↦ ?_
  dsimp only [a]; rw [dite_eq_left t.isLt, smul_smul, Nat.cast_sub t.isLt.le, div_eq_mul_inv]

/-- First-stage smoothness bound for the epoch-averaged SARAH gradient discrepancy (`0 < n`),
obtained via discrete Cauchy–Schwarz. -/
theorem nfgSarah_avg_grad_err_le_step {n : ℕ} (hn : 0 < n) {L : ℝ}
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (γ : ℝ) (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (s : ℕ) :
    ‖TauCeti.finiteSumGrad g (nfgSarahEpochX g γ π x₀ s) -
        ((n : ℝ) + 1)⁻¹ • ∑ t : Fin (n + 1), nfgSarahInnerV g γ π x₀ s t‖ ^ 2 ≤
      2 * ‖TauCeti.finiteSumGrad g (nfgSarahEpochX g γ π x₀ s) -
          nfgSarahEpochV g γ π x₀ s‖ ^ 2 +
        (2 * L ^ 2 / ((n : ℝ) + 1)) *
          ∑ t : Fin n, ‖nfgSarahInnerX g γ π x₀ s (t.1 + 1) -
            nfgSarahInnerX g γ π x₀ s t.1‖ ^ 2 := by
  set G := TauCeti.finiteSumGrad g; set xs := nfgSarahEpochX g γ π x₀ s
  set vs := nfgSarahEpochV g γ π x₀ s
  set w : Fin n → H := fun t ↦ (((n : ℝ) - (t.1 : ℝ)) / (n : ℝ)) •
    (g (π s t) (nfgSarahInnerX g γ π x₀ s (t.1 + 1)) -
      g (π s t) (nfgSarahInnerX g γ π x₀ s t.1))
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hdiff : G xs - ((n : ℝ) + 1)⁻¹ • ∑ t : Fin (n + 1), nfgSarahInnerV g γ π x₀ s t =
      (G xs - vs) - ((n : ℝ) + 1)⁻¹ • ∑ t : Fin n, w t := by
    rw [nfgSarah_avg_grad_diff_sum_eq g γ π x₀ s, smul_add, smul_smul,
      inv_mul_cancel₀ hn1_pos.ne', one_smul]; abel
  rw [hdiff]; have h2 := norm_sub_sq_le_two_mul (G xs - vs) (((n : ℝ) + 1)⁻¹ • ∑ t : Fin n, w t)
  have hnorm_sum : 2 * ‖((n : ℝ) + 1)⁻¹ • ∑ t : Fin n, w t‖ ^ 2 ≤
      (2 * L ^ 2 / ((n : ℝ) + 1)) * ∑ t : Fin n,
        ‖nfgSarahInnerX g γ π x₀ s (t.1 + 1) - nfgSarahInnerX g γ π x₀ s t.1‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn1_pos.le), mul_pow]
    have hcs := norm_sum_fin_sq_le_mul_sum w
    have hterm : ∀ t : Fin n, ‖w t‖ ^ 2 ≤ L ^ 2 *
        ‖nfgSarahInnerX g γ π x₀ s (t.1 + 1) - nfgSarahInnerX g γ π x₀ s t.1‖ ^ 2 := fun t ↦ by
      have ht0 : 0 ≤ ((n : ℝ) - (t.1 : ℝ)) / (n : ℝ) :=
        div_nonneg (sub_nonneg.2 (Nat.cast_le.2 t.isLt.le)) hn_pos.le
      have ht1 : ((n : ℝ) - (t.1 : ℝ)) / (n : ℝ) ≤ 1 := by
        rw [div_le_one hn_pos]; linarith [show (0 : ℝ) ≤ t.1 from Nat.cast_nonneg _]
      have hsq_le : (((n : ℝ) - (t.1 : ℝ)) / (n : ℝ)) ^ 2 ≤ 1 := by nlinarith
      have hlip := (hsmooth (π s t)).lipschitz
        (nfgSarahInnerX g γ π x₀ s (t.1 + 1)) (nfgSarahInnerX g γ π x₀ s t.1)
      have hlip_sq : ‖g (π s t) (nfgSarahInnerX g γ π x₀ s (t.1 + 1)) -
          g (π s t) (nfgSarahInnerX g γ π x₀ s t.1)‖ ^ 2 ≤ L ^ 2 *
          ‖nfgSarahInnerX g γ π x₀ s (t.1 + 1) - nfgSarahInnerX g γ π x₀ s t.1‖ ^ 2 := by
        nlinarith [norm_nonneg (g (π s t) (nfgSarahInnerX g γ π x₀ s (t.1 + 1)) -
          g (π s t) (nfgSarahInnerX g γ π x₀ s t.1)),
          mul_nonneg (hsmooth (π s t)).nonneg (norm_nonneg
            (nfgSarahInnerX g γ π x₀ s (t.1 + 1) - nfgSarahInnerX g γ π x₀ s t.1))]
      dsimp only [w]; rw [norm_smul, Real.norm_of_nonneg ht0, mul_pow]
      nlinarith [sq_nonneg (((n : ℝ) - t.1) / n), sq_nonneg L]
    have hsum_w : ∑ t : Fin n, ‖w t‖ ^ 2 ≤ L ^ 2 * ∑ t : Fin n,
        ‖nfgSarahInnerX g γ π x₀ s (t.1 + 1) - nfgSarahInnerX g γ π x₀ s t.1‖ ^ 2 := by
      rw [Finset.mul_sum]; exact Finset.sum_le_sum fun t _ ↦ hterm t
    have hcoeff : 2 * (((n : ℝ) + 1)⁻¹ ^ 2 * (n : ℝ)) ≤ 2 / ((n : ℝ) + 1) := by
      rw [show 2 * (((n : ℝ) + 1)⁻¹ ^ 2 * (n : ℝ)) = 2 * (n : ℝ) / ((n : ℝ) + 1) ^ 2 by
        simp only [inv_pow]; ring, div_le_div_iff₀ (sq_pos_of_pos hn1_pos) hn1_pos]; nlinarith
    have ha := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs
      (by positivity : 0 ≤ ((n : ℝ) + 1)⁻¹ ^ 2)) two_pos.le
    have hb := mul_le_mul hcoeff hsum_w (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)
    exact ((ha.trans_eq (by ring)).trans hb).trans_eq (by ring)
  linarith

private lemma L_mul_gamma_le_third {L γ : ℝ} (hL : 0 < L) (hγ_le : γ ≤ 1 / (3 * L)) :
    L * γ ≤ 1 / 3 := (mul_le_mul_of_nonneg_left hγ_le hL.le).trans_eq (by field_simp [hL.ne'])

private lemma L_sq_mul_gamma_sq_le_ninth {L γ : ℝ} (hL : 0 < L) (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ 1 / (3 * L)) : L ^ 2 * γ ^ 2 ≤ 1 / 9 := by
  have h1 := L_mul_gamma_le_third hL hγ_le; nlinarith [mul_pos hL hγ_pos]

private lemma nfgSarah_innerX_step_sum_sq {n : ℕ} (g : Fin n → H → H) (γ : ℝ)
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (r m : ℕ) (hm : m ≤ n) :
    ∑ j ∈ Finset.range m, ‖nfgSarahInnerX g γ π x₀ r (j + 1) -
        nfgSarahInnerX g γ π x₀ r j‖ ^ 2 =
      γ ^ 2 * ∑ j ∈ Finset.range m, ‖nfgSarahInnerV g γ π x₀ r j‖ ^ 2 := by
  rw [Finset.mul_sum]; refine Finset.sum_congr rfl fun j hj ↦ ?_
  rw [nfgSarahInnerX_succ_of_le g γ π x₀ r j (by have := Finset.mem_range.1 hj; omega),
    sub_sub_cancel_left, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]

private lemma nfgSarah_innerV_succ_norm_le {n : ℕ} (hn : 0 < n) {L γ : ℝ} (hL : 0 < L)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / (3 * L))
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (r k : ℕ) (hk : k < n) :
    ‖nfgSarahInnerV g γ π x₀ r (k + 1)‖ ≤
      (1 + 1 / (3 * (n : ℝ))) * ‖nfgSarahInnerV g γ π x₀ r k‖ := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn; rw [nfgSarahInnerV_succ g γ π x₀ r k hk]
  set dg := g (π r ⟨k, hk⟩) (nfgSarahInnerX g γ π x₀ r (k + 1)) -
    g (π r ⟨k, hk⟩) (nfgSarahInnerX g γ π x₀ r k)
  have htri : ‖nfgSarahInnerV g γ π x₀ r k + (n : ℝ)⁻¹ • dg‖ ≤
      ‖nfgSarahInnerV g γ π x₀ r k‖ + (n : ℝ)⁻¹ * ‖dg‖ :=
    (norm_add_le _ _).trans_eq (by rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le)])
  have hlip := (hsmooth (π r ⟨k, hk⟩)).lipschitz
    (nfgSarahInnerX g γ π x₀ r (k + 1)) (nfgSarahInnerX g γ π x₀ r k)
  have hdx : ‖nfgSarahInnerX g γ π x₀ r (k + 1) - nfgSarahInnerX g γ π x₀ r k‖ =
      γ * ‖nfgSarahInnerV g γ π x₀ r k‖ := by
    rw [nfgSarahInnerX_succ_of_le g γ π x₀ r k hk.le, sub_sub_cancel_left, norm_neg, norm_smul,
      Real.norm_of_nonneg hγ_pos.le]
  rw [hdx] at hlip
  have hcoeff : (n : ℝ)⁻¹ * (L * γ) ≤ 1 / (3 * (n : ℝ)) :=
    (mul_le_mul_of_nonneg_left (L_mul_gamma_le_third hL hγ_le)
      (inv_nonneg.2 hn_pos.le)).trans_eq (by ring)
  have h1 : (n : ℝ)⁻¹ * ‖dg‖ ≤ (1 / (3 * (n : ℝ))) * ‖nfgSarahInnerV g γ π x₀ r k‖ :=
    ((mul_le_mul_of_nonneg_left hlip (inv_nonneg.2 hn_pos.le)).trans_eq (by ring)).trans
      (mul_le_mul_of_nonneg_right hcoeff (norm_nonneg _))
  exact (htri.trans (add_le_add le_rfl h1)).trans_eq (by ring)

private lemma nfgSarah_innerV_norm_sq_exp_le {n : ℕ} (hn : 0 < n) {L : ℝ}
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (γ : ℝ) (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (r t : ℕ) (ht_pos : 1 ≤ t) (ht_le : t ≤ n) :
    ‖nfgSarahInnerV g γ π x₀ r t‖ ^ 2 ≤
      Real.exp 1 * (‖nfgSarahEpochV g γ π x₀ r‖ ^ 2 +
        (((t : ℝ) + 1) * L ^ 2 / (n : ℝ) ^ 2) * ∑ j ∈ Finset.range t,
          ‖nfgSarahInnerX g γ π x₀ r (j + 1) - nfgSarahInnerX g γ π x₀ r j‖ ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have ht_rpos : (0 : ℝ) < t := Nat.cast_pos.2 (by omega)
  have hbeta_pos : (0 : ℝ) < 1 / (t : ℝ) := one_div_pos.2 ht_rpos
  have hind : ∀ m ≤ t, ‖nfgSarahInnerV g γ π x₀ r m‖ ^ 2 ≤
      (1 + 1 / (t : ℝ)) ^ m * (‖nfgSarahEpochV g γ π x₀ r‖ ^ 2 +
        (((t : ℝ) + 1) * L ^ 2 / (n : ℝ) ^ 2) * ∑ j ∈ Finset.range m,
          ‖nfgSarahInnerX g γ π x₀ r (j + 1) - nfgSarahInnerX g γ π x₀ r j‖ ^ 2) := by
    intro m hm; induction m with | zero => simp | succ m ih =>
      have hm_lt_n : m < n := by omega
      have hih := ih (by omega); rw [nfgSarahInnerV_succ g γ π x₀ r m hm_lt_n]
      set dg := g (π r ⟨m, hm_lt_n⟩) (nfgSarahInnerX g γ π x₀ r (m + 1)) -
        g (π r ⟨m, hm_lt_n⟩) (nfgSarahInnerX g γ π x₀ r m)
      set dx := nfgSarahInnerX g γ π x₀ r (m + 1) - nfgSarahInnerX g γ π x₀ r m
      have hq := norm_add_sq_le_quad hbeta_pos (nfgSarahInnerV g γ π x₀ r m) ((n : ℝ)⁻¹ • dg)
      rw [one_div_one_div] at hq
      have hlip := (hsmooth (π r ⟨m, hm_lt_n⟩)).lipschitz
        (nfgSarahInnerX g γ π x₀ r (m + 1)) (nfgSarahInnerX g γ π x₀ r m)
      have hsq : ‖dg‖ ^ 2 ≤ L ^ 2 * ‖dx‖ ^ 2 := by
        nlinarith [norm_nonneg dg, mul_nonneg (hsmooth (π r ⟨m, hm_lt_n⟩)).nonneg (norm_nonneg dx)]
      have hsm_sq : ‖(n : ℝ)⁻¹ • dg‖ ^ 2 ≤ (L ^ 2 / (n : ℝ) ^ 2) * ‖dx‖ ^ 2 := by
        rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le), mul_pow]
        exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans_eq (by ring)
      have hpow_ge : 1 ≤ (1 + 1 / (t : ℝ)) ^ (m + 1) :=
        one_le_pow₀ (le_add_of_nonneg_right (by positivity) : (1 : ℝ) ≤ 1 + 1 / (t : ℝ))
      have hterm2 : (1 + (t : ℝ)) * ‖(n : ℝ)⁻¹ • dg‖ ^ 2 ≤
          (1 + 1 / (t : ℝ)) ^ (m + 1) * ((((t : ℝ) + 1) * L ^ 2 / (n : ℝ) ^ 2) * ‖dx‖ ^ 2) :=
        ((mul_le_mul_of_nonneg_left hsm_sq (by positivity)).trans_eq (by ring)).trans
          (le_mul_of_one_le_left (by positivity) hpow_ge)
      have hterm1 : (1 + 1 / (t : ℝ)) * ‖nfgSarahInnerV g γ π x₀ r m‖ ^ 2 ≤
          (1 + 1 / (t : ℝ)) ^ (m + 1) * (‖nfgSarahEpochV g γ π x₀ r‖ ^ 2 +
            (((t : ℝ) + 1) * L ^ 2 / (n : ℝ) ^ 2) * ∑ j ∈ Finset.range m,
              ‖nfgSarahInnerX g γ π x₀ r (j + 1) - nfgSarahInnerX g γ π x₀ r j‖ ^ 2) :=
        (mul_le_mul_of_nonneg_left hih (by positivity)).trans_eq (by ring)
      rw [Finset.sum_range_succ, mul_add, mul_add]; linarith
  have hadd : 1 + 1 / (t : ℝ) ≤ Real.exp (1 / (t : ℝ)) := by
    linarith [Real.add_one_le_exp (1 / (t : ℝ))]
  have hexp : (1 + 1 / (t : ℝ)) ^ t ≤ Real.exp 1 := (pow_le_pow_left₀ (by positivity)
    hadd t).trans_eq (by rw [← Real.exp_nat_mul, mul_one_div_cancel ht_rpos.ne'])
  exact (hind t le_rfl).trans (mul_le_mul_of_nonneg_right hexp (by positivity))

private lemma nfgSarah_sum_innerV_sq_le {n : ℕ} (hn : 0 < n) {L γ : ℝ} (hL : 0 < L)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / (3 * L))
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (r : ℕ) :
    ∑ t : Fin n, ‖nfgSarahInnerV g γ π x₀ r t.1‖ ^ 2 ≤
      (39 / 10 : ℝ) * (n : ℝ) * ‖nfgSarahEpochV g γ π x₀ r‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn; set v₀ := nfgSarahEpochV g γ π x₀ r
  set Sv : ℝ := ∑ t ∈ Finset.range n, ‖nfgSarahInnerV g γ π x₀ r t‖ ^ 2
  have hSv_nn : 0 ≤ Sv := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have he : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have hLγ_sq := L_sq_mul_gamma_sq_le_ninth hL hγ_pos hγ_le
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero hn.ne'
  rw [Fin.sum_univ_eq_sum_range (fun t ↦ ‖nfgSarahInnerV g γ π x₀ r t‖ ^ 2) n]
  change Sv ≤ (39 / 10 : ℝ) * (n : ℝ) * ‖v₀‖ ^ 2
  have hsplit : Sv = (∑ t ∈ Finset.range m, ‖nfgSarahInnerV g γ π x₀ r (t + 1)‖ ^ 2) +
      ‖v₀‖ ^ 2 := by
    dsimp only [Sv]; rw [show Finset.range n = Finset.range (m + 1) from congrArg Finset.range hm,
      Finset.sum_range_succ', nfgSarahInnerV_zero]
  have hterm : ∀ t ∈ Finset.range m, ‖nfgSarahInnerV g γ π x₀ r (t + 1)‖ ^ 2 ≤
      (272 / 100 : ℝ) * ‖v₀‖ ^ 2 + (272 / 900 : ℝ) / (n : ℝ) * Sv := by
    intro t ht; have ht_lt : t < m := Finset.mem_range.1 ht; have ht1_le : t + 1 ≤ n := by omega
    have hbd := nfgSarah_innerV_norm_sq_exp_le hn hsmooth γ π x₀ r (t + 1) (by omega) ht1_le
    have hdx_sum : ∑ j ∈ Finset.range (t + 1),
        ‖nfgSarahInnerX g γ π x₀ r (j + 1) - nfgSarahInnerX g γ π x₀ r j‖ ^ 2 ≤ γ ^ 2 * Sv := by
      rw [nfgSarah_innerX_step_sum_sq g γ π x₀ r (t + 1) ht1_le]
      exact mul_le_mul_of_nonneg_left (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono ht1_le) (fun _ _ _ ↦ sq_nonneg _)) (sq_nonneg γ)
    have ht2_le_n : ((t + 1 : ℕ) : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast (show t + 2 ≤ n by omega)
    have hcoeff_le : ((((t + 1 : ℕ) : ℝ) + 1) * L ^ 2 / (n : ℝ) ^ 2) * γ ^ 2 ≤
        1 / (9 * (n : ℝ)) := by
      have h1 := div_le_div_of_nonneg_right (mul_le_mul ht2_le_n hLγ_sq (by positivity)
        (by positivity)) (sq_nonneg (n : ℝ))
      exact (h1.trans_eq' (by ring)).trans_eq (by field_simp [hn_pos.ne'])
    have hinner : ‖v₀‖ ^ 2 + ((((t + 1 : ℕ) : ℝ) + 1) * L ^ 2 / (n : ℝ) ^ 2) *
          ∑ j ∈ Finset.range (t + 1),
            ‖nfgSarahInnerX g γ π x₀ r (j + 1) - nfgSarahInnerX g γ π x₀ r j‖ ^ 2 ≤
        ‖v₀‖ ^ 2 + (1 / (9 * (n : ℝ))) * Sv := by
      have h1 := mul_le_mul_of_nonneg_left hdx_sum (by positivity :
        0 ≤ (((t + 1 : ℕ) : ℝ) + 1) * L ^ 2 / (n : ℝ) ^ 2)
      have h2 := mul_le_mul_of_nonneg_right hcoeff_le hSv_nn; linarith
    have ha := hbd.trans (mul_le_mul_of_nonneg_left hinner (Real.exp_pos 1).le)
    exact (ha.trans (mul_le_mul_of_nonneg_right he (by positivity))).trans_eq (by ring)
  have hsum_tail : ∑ t ∈ Finset.range m, ‖nfgSarahInnerV g γ π x₀ r (t + 1)‖ ^ 2 ≤
      (m : ℝ) * ((272 / 100 : ℝ) * ‖v₀‖ ^ 2 + (272 / 900 : ℝ) / (n : ℝ) * Sv) :=
    (Finset.sum_le_sum hterm).trans_eq (by simp [Finset.sum_const, nsmul_eq_mul]; ring)
  have hm_term : (m : ℝ) * ((272 / 900 : ℝ) / (n : ℝ) * Sv) ≤ (272 / 900 : ℝ) * Sv := by
    rw [show (m : ℝ) * ((272 / 900 : ℝ) / (n : ℝ) * Sv) =
      ((m : ℝ) / (n : ℝ)) * ((272 / 900 : ℝ) * Sv) by ring]
    exact mul_le_of_le_one_left (by positivity)
      ((div_le_one hn_pos).2 (by exact_mod_cast (show m ≤ n by omega)))
  have hSv_ineq : (628 / 900 : ℝ) * Sv ≤ (1 + (m : ℝ) * (272 / 100 : ℝ)) * ‖v₀‖ ^ 2 := by
    linarith [hsplit, hsum_tail, hm_term]
  have hcoeff_n : 1 + (m : ℝ) * (272 / 100 : ℝ) ≤
      (628 / 900 : ℝ) * ((39 / 10 : ℝ) * (n : ℝ)) := by
    rw [show (n : ℝ) = (m : ℝ) + 1 by exact_mod_cast hm]
    nlinarith [show (0 : ℝ) ≤ m from Nat.cast_nonneg m]
  exact le_of_mul_le_mul_left (hSv_ineq.trans ((mul_le_mul_of_nonneg_right hcoeff_n
    (sq_nonneg _)).trans_eq (by ring))) (by norm_num)

private lemma nfgSarah_innerV_last_sq_le {n : ℕ} (hn4 : 4 ≤ n) {L γ : ℝ} (hL : 0 < L)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / (3 * L))
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (r : ℕ) :
    ‖nfgSarahInnerV g γ π x₀ r n‖ ^ 2 ≤ (42 / 10 : ℝ) * ‖nfgSarahEpochV g γ π x₀ r‖ ^ 2 := by
  have hn : 0 < n := by omega
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hbd := nfgSarah_innerV_norm_sq_exp_le hn hsmooth γ π x₀ r n hn le_rfl
  have he : Real.exp 1 ≤ 272 / 100 := by linarith [Real.exp_one_lt_d9]
  have hdx_sum : ∑ j ∈ Finset.range n,
      ‖nfgSarahInnerX g γ π x₀ r (j + 1) - nfgSarahInnerX g γ π x₀ r j‖ ^ 2 ≤
      γ ^ 2 * ((39 / 10 : ℝ) * (n : ℝ) * ‖nfgSarahEpochV g γ π x₀ r‖ ^ 2) := by
    rw [nfgSarah_innerX_step_sum_sq g γ π x₀ r n le_rfl,
      ← Fin.sum_univ_eq_sum_range (fun t ↦ ‖nfgSarahInnerV g γ π x₀ r t‖ ^ 2) n]
    exact mul_le_mul_of_nonneg_left
      (nfgSarah_sum_innerV_sq_le hn hL hsmooth hγ_pos hγ_le π x₀ r) (sq_nonneg γ)
  have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
  have hn1_le : (n : ℝ) + 1 ≤ (5 / 4 : ℝ) * (n : ℝ) := by linarith
  have hcoeff : (((n : ℝ) + 1) * L ^ 2 / (n : ℝ) ^ 2) * (γ ^ 2 * ((39 / 10 : ℝ) * (n : ℝ))) ≤
      (5 / 4 : ℝ) * (1 / 9 : ℝ) * (39 / 10 : ℝ) := by
    have hnum := mul_le_mul hn1_le (L_sq_mul_gamma_sq_le_ninth hL hγ_pos hγ_le)
      (by positivity) (by positivity)
    have hd := div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_right hnum
      (by positivity : 0 ≤ (39 / 10 : ℝ) * (n : ℝ))) (sq_nonneg (n : ℝ))
    exact (hd.trans_eq' (by ring)).trans_eq (by field_simp [hn_pos.ne'])
  have hinner : ‖nfgSarahEpochV g γ π x₀ r‖ ^ 2 +
      (((n : ℝ) + 1) * L ^ 2 / (n : ℝ) ^ 2) * ∑ j ∈ Finset.range n,
        ‖nfgSarahInnerX g γ π x₀ r (j + 1) - nfgSarahInnerX g γ π x₀ r j‖ ^ 2 ≤
      (1 + (5 / 4 : ℝ) * (1 / 9 : ℝ) * (39 / 10 : ℝ)) * ‖nfgSarahEpochV g γ π x₀ r‖ ^ 2 := by
    have h1 := mul_le_mul_of_nonneg_left hdx_sum (by positivity :
      0 ≤ ((n : ℝ) + 1) * L ^ 2 / (n : ℝ) ^ 2)
    have h2 := mul_le_mul_of_nonneg_right hcoeff (sq_nonneg ‖nfgSarahEpochV g γ π x₀ r‖); linarith
  have h1 := hbd.trans (mul_le_mul_of_nonneg_left hinner (Real.exp_pos 1).le)
  have h2 := h1.trans (mul_le_mul_of_nonneg_right he (by positivity))
  nlinarith [sq_nonneg ‖nfgSarahEpochV g γ π x₀ r‖]

private lemma nfgSarah_innerV_norm_le_pow {n : ℕ} (hn : 0 < n) {L γ : ℝ} (hL : 0 < L)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / (3 * L))
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (r k : ℕ) (hk : k ≤ n) :
    ‖nfgSarahInnerV g γ π x₀ r k‖ ≤
      (1 + 1 / (3 * (n : ℝ))) ^ k * ‖nfgSarahEpochV g γ π x₀ r‖ := by
  induction k with | zero => simp | succ k ih =>
    have h1 := nfgSarah_innerV_succ_norm_le hn hL hsmooth hγ_pos hγ_le π x₀ r k (by omega)
    exact (h1.trans (mul_le_mul_of_nonneg_left (ih (by omega)) (by positivity))).trans_eq (by ring)

private lemma nfgSarah_prev_epoch_split {n : ℕ} (hn : 0 < n) {L : ℝ}
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (γ : ℝ) (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (r : ℕ) :
    2 * ‖TauCeti.finiteSumGrad g (nfgSarahEpochX g γ π x₀ (r + 1)) -
        nfgSarahEpochV g γ π x₀ (r + 1)‖ ^ 2 ≤
      (4 * L ^ 2 / (n : ℝ)) * ∑ j : Fin n, ‖nfgSarahInnerX g γ π x₀ r (j.1 + 1) -
          nfgSarahEpochX g γ π x₀ r‖ ^ 2 +
        4 * L ^ 2 * ‖nfgSarahEpochX g γ π x₀ (r + 1) - nfgSarahEpochX g γ π x₀ r‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set G := TauCeti.finiteSumGrad g; set xs := nfgSarahEpochX g γ π x₀ (r + 1)
  set xr0 := nfgSarahEpochX g γ π x₀ r; set vs := nfgSarahEpochV g γ π x₀ (r + 1)
  have hG_eq : G xs = (n : ℝ)⁻¹ • ∑ j : Fin n, g (π r j) xs := by
    dsimp only [G]; rw [TauCeti.finiteSumGrad_def, ← Equiv.sum_comp (π r) fun i ↦ g i xs]
  have hdiff_eq : G xs - vs = (n : ℝ)⁻¹ • ∑ j : Fin n,
      (g (π r j) xs - g (π r j) (nfgSarahInnerX g γ π x₀ r (j.1 + 1))) := by
    change G xs - nfgSarahEpochV g γ π x₀ (r + 1) = _
    rw [hG_eq, nfgSarahEpochV_succ hn, ← smul_sub, ← Finset.sum_sub_distrib]
  rw [hdiff_eq, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le), mul_pow]
  have hcs := norm_sum_fin_sq_le_mul_sum fun j : Fin n ↦
    g (π r j) xs - g (π r j) (nfgSarahInnerX g γ π x₀ r (j.1 + 1))
  have hterm : ∀ j : Fin n,
      ‖g (π r j) xs - g (π r j) (nfgSarahInnerX g γ π x₀ r (j.1 + 1))‖ ^ 2 ≤
      2 * L ^ 2 * ‖nfgSarahInnerX g γ π x₀ r (j.1 + 1) - xr0‖ ^ 2 +
        2 * L ^ 2 * ‖xs - xr0‖ ^ 2 := fun j ↦ by
    have hlip := (hsmooth (π r j)).lipschitz xs (nfgSarahInnerX g γ π x₀ r (j.1 + 1))
    have hlip_sq : ‖g (π r j) xs - g (π r j) (nfgSarahInnerX g γ π x₀ r (j.1 + 1))‖ ^ 2 ≤
        L ^ 2 * ‖xs - nfgSarahInnerX g γ π x₀ r (j.1 + 1)‖ ^ 2 := by
      nlinarith [norm_nonneg (g (π r j) xs - g (π r j) (nfgSarahInnerX g γ π x₀ r (j.1 + 1))),
        mul_nonneg (hsmooth (π r j)).nonneg
          (norm_nonneg (xs - nfgSarahInnerX g γ π x₀ r (j.1 + 1)))]
    have htri : ‖xs - nfgSarahInnerX g γ π x₀ r (j.1 + 1)‖ ^ 2 ≤
        2 * ‖xs - xr0‖ ^ 2 + 2 * ‖nfgSarahInnerX g γ π x₀ r (j.1 + 1) - xr0‖ ^ 2 := by
      simpa [sub_sub_sub_cancel_right] using
        norm_sub_sq_le_two_mul (xs - xr0) (nfgSarahInnerX g γ π x₀ r (j.1 + 1) - xr0)
    nlinarith [sq_nonneg L]
  have hsum : ∑ j : Fin n,
      ‖g (π r j) xs - g (π r j) (nfgSarahInnerX g γ π x₀ r (j.1 + 1))‖ ^ 2 ≤
      2 * L ^ 2 * ∑ j : Fin n, ‖nfgSarahInnerX g γ π x₀ r (j.1 + 1) - xr0‖ ^ 2 +
        (n : ℝ) * (2 * L ^ 2 * ‖xs - xr0‖ ^ 2) :=
    (Finset.sum_le_sum fun j _ ↦ hterm j).trans_eq (by
      rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_univ,
        Fintype.card_fin, nsmul_eq_mul])
  have ha := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hcs
    (by positivity : 0 ≤ (n : ℝ)⁻¹ ^ 2)) two_pos.le
  have hb := mul_le_mul_of_nonneg_left hsum (by positivity : 0 ≤ 2 / (n : ℝ))
  exact ((ha.trans_eq (by field_simp [hn_pos.ne'])).trans hb).trans_eq
    (by field_simp [hn_pos.ne']; ring)

private lemma nfgSarah_prev_epoch_err_le {n : ℕ} (hn : 0 < n) {L γ : ℝ} (hL : 0 < L)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / (3 * L))
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (r : ℕ) :
    2 * ‖TauCeti.finiteSumGrad g (nfgSarahEpochX g γ π x₀ (r + 1)) -
        nfgSarahEpochV g γ π x₀ (r + 1)‖ ^ 2 ≤
      36 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 * ‖nfgSarahEpochV g γ π x₀ r‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn; set vr := nfgSarahEpochV g γ π x₀ r
  set G := TauCeti.finiteSumGrad g; set xs := nfgSarahEpochX g γ π x₀ (r + 1)
  set xr0 := nfgSarahEpochX g γ π x₀ r; set vs := nfgSarahEpochV g γ π x₀ (r + 1)
  have hsplit := nfgSarah_prev_epoch_split hn hsmooth γ π x₀ r
  have hdisp_le : ∀ m ≤ n + 1, ‖nfgSarahInnerX g γ π x₀ r m - xr0‖ ^ 2 ≤
      γ ^ 2 * (m : ℝ) * ∑ k ∈ Finset.range m, ‖nfgSarahInnerV g γ π x₀ r k‖ ^ 2 := fun m hm ↦ by
    change ‖nfgSarahInnerX g γ π x₀ r m - nfgSarahEpochX g γ π x₀ r‖ ^ 2 ≤ _
    rw [nfgSarahInnerX_sub_epochX g γ π x₀ r m hm, neg_smul, norm_neg, norm_smul,
      Real.norm_of_nonneg hγ_pos.le, mul_pow]
    exact (mul_le_mul_of_nonneg_left (norm_sum_range_sq_le_mul_sum m _)
      (sq_nonneg γ)).trans_eq (by ring)
  by_cases hn4 : 4 ≤ n
  · set M := γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 * ‖vr‖ ^ 2
    have hSv := nfgSarah_sum_innerV_sq_le hn hL hsmooth hγ_pos hγ_le π x₀ r
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ ‖nfgSarahInnerV g γ π x₀ r t‖ ^ 2) n] at hSv
    have hlast := nfgSarah_innerV_last_sq_le hn4 hL hsmooth hγ_pos hγ_le π x₀ r
    have hsum_id : ∑ j : Fin n, ((j.1 : ℝ) + 1) = (n : ℝ) * ((n : ℝ) + 1) / 2 := by
      have h2 : 2 * ∑ j : Fin n, j.1 = n * (n - 1) := by
        rw [Fin.sum_univ_eq_sum_range (fun i : ℕ ↦ i) n, mul_comm, Finset.sum_range_id_mul_two n]
      have h2r : ((2 * ∑ j : Fin n, j.1 : ℕ) : ℝ) = ((n * (n - 1) : ℕ) : ℝ) := congrArg Nat.cast h2
      push_cast [Nat.cast_sub hn] at h2r
      rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
        nsmul_eq_mul, mul_one]; linarith
    have hsum_j : ∑ j : Fin n, ‖nfgSarahInnerX g γ π x₀ r (j.1 + 1) - xr0‖ ^ 2 ≤
        γ ^ 2 * ((39 / 10 : ℝ) * (n : ℝ) * ‖vr‖ ^ 2) * ((n : ℝ) * ((n : ℝ) + 1) / 2) := by
      rw [← hsum_id, Finset.mul_sum]; refine Finset.sum_le_sum fun j _ ↦ ?_
      have hdj := hdisp_le (j.1 + 1) (by omega)
      have hsub := (Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.range_mono (show j.1 + 1 ≤ n by omega)) (fun _ _ _ ↦ sq_nonneg _)).trans hSv
      have hmul := mul_le_mul_of_nonneg_left hsub (by positivity : 0 ≤ γ ^ 2 * ((j.1 : ℝ) + 1))
      rw [Nat.cast_succ] at hdj; linarith
    have hn4r : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn4
    have hn1_le : (n : ℝ) + 1 ≤ (5 / 4 : ℝ) * (n : ℝ) := by linarith
    have hterm1 : (4 * L ^ 2 / (n : ℝ)) *
        ∑ j : Fin n, ‖nfgSarahInnerX g γ π x₀ r (j.1 + 1) - xr0‖ ^ 2 ≤ (975 / 100 : ℝ) * M := by
      have ha := mul_le_mul_of_nonneg_left hsum_j (by positivity : 0 ≤ 4 * L ^ 2 / (n : ℝ))
      have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hn1_le
        (by positivity : 0 ≤ (78 / 10 : ℝ) * γ ^ 2 * L ^ 2 * (n : ℝ))) (sq_nonneg ‖vr‖)
      rw [show (4 * L ^ 2 / (n : ℝ)) * (γ ^ 2 * ((39 / 10 : ℝ) * (n : ℝ) * ‖vr‖ ^ 2) *
            ((n : ℝ) * ((n : ℝ) + 1) / 2)) =
          (78 / 10 : ℝ) * γ ^ 2 * L ^ 2 * (n : ℝ) * ((n : ℝ) + 1) * ‖vr‖ ^ 2 by
          field_simp [hn_pos.ne']; ring] at ha
      rw [show (78 / 10 : ℝ) * γ ^ 2 * L ^ 2 * (n : ℝ) * ((5 / 4 : ℝ) * (n : ℝ)) * ‖vr‖ ^ 2 =
        (975 / 100 : ℝ) * M by dsimp only [M]; ring] at hb
      exact ha.trans hb
    have hterm2 : 4 * L ^ 2 * ‖xs - xr0‖ ^ 2 ≤ (2475 / 100 : ℝ) * M := by
      have hdx := hdisp_le (n + 1) le_rfl
      have hsum_n1 : ∑ k ∈ Finset.range (n + 1), ‖nfgSarahInnerV g γ π x₀ r k‖ ^ 2 ≤
          (495 / 100 : ℝ) * (n : ℝ) * ‖vr‖ ^ 2 := by
        have h1 : ∑ k ∈ Finset.range (n + 1), ‖nfgSarahInnerV g γ π x₀ r k‖ ^ 2 ≤
            ((39 / 10 : ℝ) * (n : ℝ) + 42 / 10) * ‖vr‖ ^ 2 := by
          rw [Finset.sum_range_succ]; linarith [hSv, hlast]
        linarith [mul_le_mul_of_nonneg_right
          (by linarith : (39 / 10 : ℝ) * (n : ℝ) + 42 / 10 ≤ (495 / 100 : ℝ) * (n : ℝ))
          (sq_nonneg ‖vr‖)]
      have hnp1 : γ ^ 2 * ((n + 1 : ℕ) : ℝ) ≤ γ ^ 2 * ((5 / 4 : ℝ) * (n : ℝ)) := by
        rw [Nat.cast_succ]; exact mul_le_mul_of_nonneg_left hn1_le (sq_nonneg γ)
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul hnp1 hsum_n1
        (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _) (by positivity)) (by positivity : 0 ≤ 4 * L ^ 2)
      have hdx' := mul_le_mul_of_nonneg_left hdx (by positivity : 0 ≤ 4 * L ^ 2)
      exact (hdx'.trans hmul).trans_eq (by dsimp only [M]; ring)
    have hM_nn : 0 ≤ M := by positivity
    exact (by linarith : 2 * ‖G xs - vs‖ ^ 2 ≤ 36 * M).trans_eq (by dsimp only [M]; ring)
  · have hdisp_sq : ∀ (m : ℕ) (C : ℝ), m ≤ n + 1 →
        ∑ k ∈ Finset.range m, (1 + 1 / (3 * (n : ℝ))) ^ k ≤ C →
        ‖nfgSarahInnerX g γ π x₀ r m - xr0‖ ^ 2 ≤ C ^ 2 * (γ ^ 2 * ‖vr‖ ^ 2) := fun m C hm hC ↦ by
      have hsum_tri : ‖∑ k ∈ Finset.range m, nfgSarahInnerV g γ π x₀ r k‖ ≤
          (∑ k ∈ Finset.range m, (1 + 1 / (3 * (n : ℝ))) ^ k) * ‖vr‖ := by
        rw [Finset.sum_mul]; refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun k hk ↦ ?_)
        exact nfgSarah_innerV_norm_le_pow hn hL hsmooth hγ_pos hγ_le π x₀ r k
          (by have := Finset.mem_range.1 hk; omega)
      have htri : ‖nfgSarahInnerX g γ π x₀ r m - xr0‖ ≤ C * (γ * ‖vr‖) := by
        change ‖nfgSarahInnerX g γ π x₀ r m - nfgSarahEpochX g γ π x₀ r‖ ≤ _
        rw [nfgSarahInnerX_sub_epochX g γ π x₀ r m hm, neg_smul, norm_neg, norm_smul,
          Real.norm_of_nonneg hγ_pos.le]
        have hmul := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hC hγ_pos.le)
          (norm_nonneg vr)
        have h1 := mul_le_mul_of_nonneg_left hsum_tri hγ_pos.le; linarith
      have hC_nn : 0 ≤ C := (Finset.sum_nonneg fun _ _ ↦ pow_nonneg (by positivity) _).trans hC
      nlinarith [norm_nonneg (nfgSarahInnerX g γ π x₀ r m - xr0),
        mul_nonneg hC_nn (mul_nonneg hγ_pos.le (norm_nonneg vr))]
    set M := γ ^ 2 * L ^ 2 * ‖vr‖ ^ 2; have hM_nn : 0 ≤ M := by positivity
    rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3) with rfl | rfl | rfl
    · have hd1 := hdisp_sq 1 1 (by omega) (by norm_num)
      have hd2 := hdisp_sq 2 (7 / 3) (by omega) (by norm_num [Finset.sum_range_succ])
      have h1 : (4 * L ^ 2 / ((1 : ℕ) : ℝ)) *
          ∑ j : Fin 1, ‖nfgSarahInnerX g γ π x₀ r (j.1 + 1) - xr0‖ ^ 2 ≤ 4 * M := by
        rw [Fin.sum_univ_one]
        exact (mul_le_mul_of_nonneg_left hd1 (by positivity)).trans_eq (by dsimp [M]; ring)
      have h2 : 4 * L ^ 2 * ‖xs - xr0‖ ^ 2 ≤ (196 / 9 : ℝ) * M :=
        (mul_le_mul_of_nonneg_left hd2 (by positivity)).trans_eq (by dsimp only [M]; ring)
      exact (by linarith : 2 * ‖G xs - vs‖ ^ 2 ≤ 36 * M).trans_eq (by dsimp [M]; ring)
    · have hd1 := hdisp_sq 1 1 (by omega) (by norm_num)
      have hd2 := hdisp_sq 2 3 (by omega) (by norm_num [Finset.sum_range_succ])
      have hd3 := hdisp_sq 3 4 (by omega) (by norm_num [Finset.sum_range_succ])
      have hsum2 : ∑ j : Fin 2, ‖nfgSarahInnerX g γ π x₀ r (j.1 + 1) - xr0‖ ^ 2 ≤
          10 * (γ ^ 2 * ‖vr‖ ^ 2) := by
        rw [Fin.sum_univ_two]; change ‖nfgSarahInnerX g γ π x₀ r 1 - xr0‖ ^ 2 +
          ‖nfgSarahInnerX g γ π x₀ r 2 - xr0‖ ^ 2 ≤ _; linarith
      have h1 : (4 * L ^ 2 / ((2 : ℕ) : ℝ)) *
          ∑ j : Fin 2, ‖nfgSarahInnerX g γ π x₀ r (j.1 + 1) - xr0‖ ^ 2 ≤ 20 * M :=
        (mul_le_mul_of_nonneg_left hsum2 (by positivity)).trans_eq (by dsimp [M]; ring)
      have h2 : 4 * L ^ 2 * ‖xs - xr0‖ ^ 2 ≤ 64 * M :=
        (mul_le_mul_of_nonneg_left hd3 (by positivity)).trans_eq (by dsimp only [M]; ring)
      exact (by linarith : 2 * ‖G xs - vs‖ ^ 2 ≤ 144 * M).trans_eq (by dsimp [M]; ring)
    · have hd1 := hdisp_sq 1 1 (by omega) (by norm_num)
      have hd2 := hdisp_sq 2 3 (by omega) (by norm_num [Finset.sum_range_succ])
      have hd3 := hdisp_sq 3 4 (by omega) (by norm_num [Finset.sum_range_succ])
      have hd4 := hdisp_sq 4 5 (by omega) (by norm_num [Finset.sum_range_succ])
      have hsum3 : ∑ j : Fin 3, ‖nfgSarahInnerX g γ π x₀ r (j.1 + 1) - xr0‖ ^ 2 ≤
          26 * (γ ^ 2 * ‖vr‖ ^ 2) := by
        rw [Fin.sum_univ_three]; change ‖nfgSarahInnerX g γ π x₀ r 1 - xr0‖ ^ 2 +
          ‖nfgSarahInnerX g γ π x₀ r 2 - xr0‖ ^ 2 +
          ‖nfgSarahInnerX g γ π x₀ r 3 - xr0‖ ^ 2 ≤ _; linarith
      have h1 : (4 * L ^ 2 / ((3 : ℕ) : ℝ)) *
          ∑ j : Fin 3, ‖nfgSarahInnerX g γ π x₀ r (j.1 + 1) - xr0‖ ^ 2 ≤ (104 / 3 : ℝ) * M :=
        (mul_le_mul_of_nonneg_left hsum3 (by positivity)).trans_eq (by dsimp [M]; ring)
      have h2 : 4 * L ^ 2 * ‖xs - xr0‖ ^ 2 ≤ 100 * M :=
        (mul_le_mul_of_nonneg_left hd4 (by positivity)).trans_eq (by dsimp only [M]; ring)
      exact (by linarith : 2 * ‖G xs - vs‖ ^ 2 ≤ 324 * M).trans_eq (by dsimp [M]; ring)

/-- **Two-epoch SARAH gradient-error bound**: for `0 < n`, `0 < L`, `1 ≤ s`, and
`0 < γ ≤ 1 / (3 * L)`,
`‖G (x_s^0) - (n + 1)⁻¹ • ∑ t : Fin (n + 1), v_s^t‖^2 ≤
  9 * γ^2 * L^2 * ‖v_s‖^2 + 36 * γ^2 * L^2 * n^2 * ‖v_{s-1}‖^2`. -/
theorem nfgSarah_avg_grad_err_le {n : ℕ} (hn : 0 < n) {L γ : ℝ} (hL : 0 < L)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / (3 * L))
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) {s : ℕ} (hs : 1 ≤ s) :
    ‖TauCeti.finiteSumGrad g (nfgSarahEpochX g γ π x₀ s) -
        ((n : ℝ) + 1)⁻¹ • ∑ t : Fin (n + 1), nfgSarahInnerV g γ π x₀ s t‖ ^ 2 ≤
      9 * γ ^ 2 * L ^ 2 * ‖nfgSarahEpochV g γ π x₀ s‖ ^ 2 +
        36 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 * ‖nfgSarahEpochV g γ π x₀ (s - 1)‖ ^ 2 := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hstep1 := nfgSarah_avg_grad_err_le_step hn hsmooth γ π x₀ s
  have hprev : 2 * ‖TauCeti.finiteSumGrad g (nfgSarahEpochX g γ π x₀ s) -
      nfgSarahEpochV g γ π x₀ s‖ ^ 2 ≤
      36 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 * ‖nfgSarahEpochV g γ π x₀ (s - 1)‖ ^ 2 := by
    conv_lhs => rw [show s = (s - 1) + 1 by omega]
    exact nfgSarah_prev_epoch_err_le hn hL hsmooth hγ_pos hγ_le π x₀ (s - 1)
  have hSv := nfgSarah_sum_innerV_sq_le hn hL hsmooth hγ_pos hγ_le π x₀ s
  have hdx_sum : ∑ t : Fin n, ‖nfgSarahInnerX g γ π x₀ s (t.1 + 1) -
      nfgSarahInnerX g γ π x₀ s t.1‖ ^ 2 ≤
      (39 / 10 : ℝ) * γ ^ 2 * (n : ℝ) * ‖nfgSarahEpochV g γ π x₀ s‖ ^ 2 := by
    rw [Fin.sum_univ_eq_sum_range (fun t ↦ ‖nfgSarahInnerX g γ π x₀ s (t + 1) -
        nfgSarahInnerX g γ π x₀ s t‖ ^ 2) n, nfgSarah_innerX_step_sum_sq g γ π x₀ s n le_rfl,
      ← Fin.sum_univ_eq_sum_range (fun t ↦ ‖nfgSarahInnerV g γ π x₀ s t‖ ^ 2) n]
    exact (mul_le_mul_of_nonneg_left hSv (sq_nonneg γ)).trans_eq (by ring)
  have hn_le_n1 : (n : ℝ) / ((n : ℝ) + 1) ≤ 1 := (div_le_one hn1_pos).2 (by linarith)
  have hcur : (2 * L ^ 2 / ((n : ℝ) + 1)) * ∑ t : Fin n,
      ‖nfgSarahInnerX g γ π x₀ s (t.1 + 1) - nfgSarahInnerX g γ π x₀ s t.1‖ ^ 2 ≤
      9 * γ ^ 2 * L ^ 2 * ‖nfgSarahEpochV g γ π x₀ s‖ ^ 2 := by
    have ha := mul_le_mul_of_nonneg_left hdx_sum (by positivity : 0 ≤ 2 * L ^ 2 / ((n : ℝ) + 1))
    have hcoeff : (78 / 10 : ℝ) * ((n : ℝ) / ((n : ℝ) + 1)) ≤ 9 := by linarith
    have hb := mul_le_mul_of_nonneg_right hcoeff
      (by positivity : 0 ≤ γ ^ 2 * L ^ 2 * ‖nfgSarahEpochV g γ π x₀ s‖ ^ 2)
    rw [show (2 * L ^ 2 / ((n : ℝ) + 1)) * ((39 / 10 : ℝ) * γ ^ 2 * (n : ℝ) *
          ‖nfgSarahEpochV g γ π x₀ s‖ ^ 2) =
        ((78 / 10 : ℝ) * ((n : ℝ) / ((n : ℝ) + 1))) *
          (γ ^ 2 * L ^ 2 * ‖nfgSarahEpochV g γ π x₀ s‖ ^ 2) by ring] at ha
    exact (ha.trans hb).trans_eq (by ring)
  linarith

end EpochLemmas

/-! ### Non-convex and strongly convex convergence theorems -/

section ConvergenceTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

private lemma nfgSarah_gamma_bounds {n : ℕ} (hn : 0 < n) {L γ : ℝ} (hL : 0 < L) (hγ_pos : 0 < γ)
    (hγ_le : γ ≤ 1 / (20 * L * ((n : ℝ) + 1))) :
    γ * L * ((n : ℝ) + 1) ≤ 1 / 20 ∧ γ * L ≤ 1 / 40 ∧ γ * L * (n : ℝ) ≤ 1 / 20 ∧
      (1 / 10 : ℝ) ≤ (1 / 8 : ℝ) * (1 - 36 * γ ^ 2 * L ^ 2) ∧
      27 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 ≤ (1 / 10 : ℝ) := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hγLn1 : γ * L * ((n : ℝ) + 1) ≤ 1 / 20 := by
    have h1 := mul_le_mul_of_nonneg_right hγ_le (mul_pos hL hn1_pos).le
    rw [show 1 / (20 * L * ((n : ℝ) + 1)) * (L * ((n : ℝ) + 1)) = 1 / 20 by
      field_simp [hL.ne', hn1_pos.ne']] at h1; linarith
  have hn1_ge2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  have hγL : γ * L ≤ 1 / 40 := by nlinarith [mul_pos hγ_pos hL]
  have hn_le : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hγLn : γ * L * (n : ℝ) ≤ 1 / 20 := by nlinarith [mul_pos hγ_pos hL]
  have hsq1 : γ ^ 2 * L ^ 2 ≤ (1 / 40 : ℝ) ^ 2 := by nlinarith [mul_pos hγ_pos hL]
  have hprod : 0 ≤ γ * L * (n : ℝ) := by positivity
  have hsq2 : γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
    rw [show γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 = (γ * L * (n : ℝ)) ^ 2 by ring]; nlinarith
  exact ⟨hγLn1, hγL, hγLn, by linarith, by linarith⟩

private lemma nfgSarah_lyapunov_pre_step {n : ℕ} (hn : 0 < n) {L γ : ℝ} (hL : 0 < L)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / (20 * L * ((n : ℝ) + 1)))
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (FStar : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    TauCeti.finiteSumObj f (nfgSarahEpochX g γ π x₀ (s + 1)) - FStar +
        (γ * ((n : ℝ) + 1) / 4) * ‖TauCeti.finiteSumGrad g (nfgSarahEpochX g γ π x₀ s)‖ ^ 2 ≤
      (TauCeti.finiteSumObj f (nfgSarahEpochX g γ π x₀ s) - FStar) -
        (γ * ((n : ℝ) + 1) / 8) * (1 - 36 * γ ^ 2 * L ^ 2) *
          ‖nfgSarahEpochV g γ π x₀ s‖ ^ 2 +
        γ * ((n : ℝ) + 1) * 27 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 *
          ‖nfgSarahEpochV g γ π x₀ (s - 1)‖ ^ 2 := by
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hn1_ge2 : (2 : ℝ) ≤ (n : ℝ) + 1 := by linarith [show (1 : ℝ) ≤ n by exact_mod_cast hn]
  have hγ_desc : γ ≤ 1 / (L * ((n : ℝ) + 1)) :=
    hγ_le.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have hγ_err : γ ≤ 1 / (3 * L) :=
    hγ_le.trans (one_div_le_one_div_of_le (by positivity) (by nlinarith))
  have hdesc := nfgSarah_epoch_descent_le hn hL hsmooth hγ_pos hγ_desc π x₀ s
  have herr := nfgSarah_avg_grad_err_le hn hL hsmooth hγ_pos hγ_err π x₀ hs
  set G := TauCeti.finiteSumGrad g; set xs := nfgSarahEpochX g γ π x₀ s
  set vs := nfgSarahEpochV g γ π x₀ s; set vsPrev := nfgSarahEpochV g γ π x₀ (s - 1)
  have hprev := nfgSarah_prev_epoch_err_le hn hL hsmooth hγ_pos hγ_err π x₀ (s - 1)
  rw [show s - 1 + 1 = s by omega] at hprev
  have hvs_sq : ‖vs‖ ^ 2 ≤ 2 * ‖G xs‖ ^ 2 + 2 * ‖G xs - vs‖ ^ 2 := by
    simpa [sub_sub_cancel, norm_sub_rev] using norm_add_sq_le_two_mul (G xs) (vs - G xs)
  have hvs_sq' : -(γ * ((n : ℝ) + 1) / 4) * ‖G xs‖ ^ 2 ≤
      -(γ * ((n : ℝ) + 1) / 8) * ‖vs‖ ^ 2 + (γ * ((n : ℝ) + 1) / 4) * ‖G xs - vs‖ ^ 2 := by
    have h1 : -(1 / 2 : ℝ) * ‖G xs‖ ^ 2 ≤ -(1 / 4 : ℝ) * ‖vs‖ ^ 2 +
        (1 / 2 : ℝ) * ‖G xs - vs‖ ^ 2 := by linarith
    linarith [mul_le_mul_of_nonneg_left h1 (by positivity : 0 ≤ γ * ((n : ℝ) + 1) / 2)]
  set X : ℝ := γ * ((n : ℝ) + 1) * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 * ‖vsPrev‖ ^ 2
  have hX_nn : 0 ≤ X := by positivity
  have herr_scaled : (γ * ((n : ℝ) + 1) / 2) * ‖G xs - ((n : ℝ) + 1)⁻¹ •
        ∑ t : Fin (n + 1), nfgSarahInnerV g γ π x₀ s t‖ ^ 2 ≤
      (γ * ((n : ℝ) + 1) / 8) * (36 * γ ^ 2 * L ^ 2) * ‖vs‖ ^ 2 + 18 * X := by
    have h1 := mul_le_mul_of_nonneg_left herr (by positivity : 0 ≤ γ * ((n : ℝ) + 1) / 2)
    rw [show (γ * ((n : ℝ) + 1) / 2) * (9 * γ ^ 2 * L ^ 2 * ‖vs‖ ^ 2 +
        36 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 * ‖vsPrev‖ ^ 2) =
      (γ * ((n : ℝ) + 1) / 8) * (36 * γ ^ 2 * L ^ 2) * ‖vs‖ ^ 2 + 18 * X by
      dsimp only [X]; ring] at h1; exact h1
  have hprev_scaled : (γ * ((n : ℝ) + 1) / 4) * ‖G xs - vs‖ ^ 2 ≤ (9 / 2 : ℝ) * X := by
    have h1 := mul_le_mul_of_nonneg_left hprev (by positivity : 0 ≤ γ * ((n : ℝ) + 1) / 8)
    rw [show (γ * ((n : ℝ) + 1) / 8) * (2 * ‖G xs - vs‖ ^ 2) =
        (γ * ((n : ℝ) + 1) / 4) * ‖G xs - vs‖ ^ 2 by ring,
      show (γ * ((n : ℝ) + 1) / 8) * (36 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 * ‖vsPrev‖ ^ 2) =
        (9 / 2 : ℝ) * X by dsimp only [X]; ring] at h1; exact h1
  have hsplit_norm : (γ * ((n : ℝ) + 1) / 8) * (1 - 36 * γ ^ 2 * L ^ 2) * ‖vs‖ ^ 2 =
      (γ * ((n : ℝ) + 1) / 8) * ‖vs‖ ^ 2 -
        (γ * ((n : ℝ) + 1) / 8) * (36 * γ ^ 2 * L ^ 2) * ‖vs‖ ^ 2 := by ring
  have hsplit_prev : γ * ((n : ℝ) + 1) * 27 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 * ‖vsPrev‖ ^ 2 =
      27 * X := by dsimp only [X]; ring
  change TauCeti.finiteSumObj f (nfgSarahEpochX g γ π x₀ (s + 1)) ≤
    TauCeti.finiteSumObj f xs - (γ * ((n : ℝ) + 1) / 2) * ‖G xs‖ ^ 2 +
      (γ * ((n : ℝ) + 1) / 2) * ‖G xs - ((n : ℝ) + 1)⁻¹ •
        ∑ t : Fin (n + 1), nfgSarahInnerV g γ π x₀ s t‖ ^ 2 at hdesc
  linarith

omit [InnerProductSpace ℝ H] in
private lemma nfgSarah_coeff1_le {n : ℕ} {γ L : ℝ} (hγ : 0 ≤ γ)
    (h1 : (1 / 10 : ℝ) ≤ (1 / 8 : ℝ) * (1 - 36 * γ ^ 2 * L ^ 2)) (v : H) :
    (1 / 10 : ℝ) * γ * ((n : ℝ) + 1) * ‖v‖ ^ 2 ≤
      (γ * ((n : ℝ) + 1) / 8) * (1 - 36 * γ ^ 2 * L ^ 2) * ‖v‖ ^ 2 := by
  have hm := mul_le_mul_of_nonneg_right h1 (by positivity : 0 ≤ γ * ((n : ℝ) + 1) * ‖v‖ ^ 2)
  exact (hm.trans_eq' (by ring)).trans_eq (by ring)

omit [InnerProductSpace ℝ H] in
private lemma nfgSarah_coeff2_le {n : ℕ} {γ L c : ℝ} (hγ : 0 ≤ γ)
    (h2 : 27 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 ≤ (1 / 10 : ℝ) * c) (v : H) :
    γ * ((n : ℝ) + 1) * 27 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 * ‖v‖ ^ 2 ≤
      c * ((1 / 10 : ℝ) * γ * ((n : ℝ) + 1) * ‖v‖ ^ 2) := by
  have hm := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ γ * ((n : ℝ) + 1) * ‖v‖ ^ 2)
  exact (hm.trans_eq' (by ring)).trans_eq (by ring)

/-- **Non-convex average stationarity** for `No Full Grad SARAH`: under `L`-smoothness of each
component `f i` (`0 < n`, `0 < L`), global lower boundedness of `TauCeti.finiteSumObj f`, and
stepsize `0 < γ ≤ 1 / (20 * L * (n + 1))`, for every epoch count `S ≥ 1`:
`(S : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 S, ‖G (x_s^0)‖^2 ≤
  4 * (F x₀ - sInf (Set.range F)) / (γ * (n + 1) * S)`. -/
theorem nfgSarah_nonconvex_avg_grad_sq_le {n : ℕ} (hn : 0 < n) {L γ : ℝ} (hL : 0 < L)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hbdd : BddBelow (Set.range (TauCeti.finiteSumObj f)))
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / (20 * L * ((n : ℝ) + 1)))
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) {S : ℕ} (hS : 1 ≤ S) :
    (S : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 S,
        ‖TauCeti.finiteSumGrad g (nfgSarahEpochX g γ π x₀ s)‖ ^ 2 ≤
      4 * (TauCeti.finiteSumObj f x₀ - sInf (Set.range (TauCeti.finiteSumObj f))) /
        (γ * ((n : ℝ) + 1) * S) := by
  set F := TauCeti.finiteSumObj f; set G := TauCeti.finiteSumGrad g
  set FStar := sInf (Set.range F); set a : ℕ → ℝ := fun s ↦ ‖G (nfgSarahEpochX g γ π x₀ s)‖ ^ 2
  set Δ : ℕ → ℝ := fun s ↦ F (nfgSarahEpochX g γ π x₀ (s + 1)) - FStar +
    (1 / 10 : ℝ) * γ * ((n : ℝ) + 1) * ‖nfgSarahEpochV g γ π x₀ s‖ ^ 2
  have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hc_pos : 0 < γ * ((n : ℝ) + 1) / 4 := by positivity
  obtain ⟨_, _, _, h1, h2⟩ := nfgSarah_gamma_bounds hn hL hγ_pos hγ_le
  have hstep : ∀ s ≥ 1, Δ s + (γ * ((n : ℝ) + 1) / 4) * a s ≤ Δ (s - 1) := fun s hs ↦ by
    have hpre := nfgSarah_lyapunov_pre_step hn hL hsmooth hγ_pos hγ_le π x₀ FStar hs
    have hcoeff1 := nfgSarah_coeff1_le (n := n) hγ_pos.le h1 (nfgSarahEpochV g γ π x₀ s)
    have hcoeff2 := nfgSarah_coeff2_le (n := n) (c := 1) hγ_pos.le
      (by simpa only [mul_one] using h2) (nfgSarahEpochV g γ π x₀ (s - 1))
    rw [one_mul] at hcoeff2; dsimp only [Δ, a]; rw [show s - 1 + 1 = s by omega]; linarith
  have hΔS : 0 ≤ Δ S := by
    have hinf : FStar ≤ F (nfgSarahEpochX g γ π x₀ (S + 1)) := csInf_le hbdd (Set.mem_range_self _)
    dsimp only [Δ]; linarith [show 0 ≤ (1 / 10 : ℝ) * γ * ((n : ℝ) + 1) *
      ‖nfgSarahEpochV g γ π x₀ S‖ ^ 2 by positivity]
  have hΔ0 : Δ 0 = F x₀ - FStar := by
    dsimp only [Δ]; rw [nfgSarahEpochX_one, nfgSarahEpochV_zero, norm_zero, zero_pow two_ne_zero,
      mul_zero, add_zero]
  have havg := avg_sq_le_of_lyapunov_descent hc_pos hstep hS hΔS
  rw [hΔ0] at havg; refine havg.trans_eq ?_
  field_simp [hγ_pos.ne', hn1_pos.ne', (Nat.cast_pos.2 (by omega : 0 < S)).ne']

/-- **Non-convex iteration and oracle complexity** for `No Full Grad SARAH`: under the hypotheses
of `nfgSarah_nonconvex_avg_grad_sq_le`, choosing `γ = (20 * L * (n + 1))⁻¹` and
`S = max 1 (Nat.ceil (80 * L * (F x₀ - sInf (Set.range F)) / ε ^ 2))` ensures
`(S : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 S, ‖G (x_s^0)‖^2 ≤ ε^2`, with `2 * n * S` oracle evaluations and
`(n + 1) * S` inner iterations bounded by `O(n * L / ε^2)`. -/
theorem nfgSarah_nonconvex_complexity {n : ℕ} (hn : 0 < n) {L ε : ℝ} (hL : 0 < L) (hε : 0 < ε)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hbdd : BddBelow (Set.range (TauCeti.finiteSumObj f)))
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) :
    let γ : ℝ := 1 / (20 * L * ((n : ℝ) + 1))
    let Δ₀ : ℝ := TauCeti.finiteSumObj f x₀ - sInf (Set.range (TauCeti.finiteSumObj f))
    let S : ℕ := max 1 (Nat.ceil (80 * L * Δ₀ / ε ^ 2))
    (S : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 S,
        ‖TauCeti.finiteSumGrad g (nfgSarahEpochX g γ π x₀ s)‖ ^ 2 ≤ ε ^ 2 ∧
      (2 * (n : ℝ) * S ≤ 160 * (n : ℝ) * L * Δ₀ / ε ^ 2 + 2 * (n : ℝ) ∧
        ((n : ℝ) + 1) * S ≤ 80 * ((n : ℝ) + 1) * L * Δ₀ / ε ^ 2 + ((n : ℝ) + 1)) := by
  intro γ Δ₀ S; have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
  have hS1 : 1 ≤ S := le_max_left _ _; have hS_pos : (0 : ℝ) < S := Nat.cast_pos.2 (by omega)
  have havg := nfgSarah_nonconvex_avg_grad_sq_le hn hL hsmooth hbdd hγ_pos le_rfl π x₀ hS1
  have hΔ₀_nn : 0 ≤ Δ₀ := sub_nonneg.2 (csInf_le hbdd (Set.mem_range_self x₀))
  have hc_pos : 0 < γ * ((n : ℝ) + 1) / 4 := by positivity
  have hceil_eq : Δ₀ / (γ * ((n : ℝ) + 1) / 4 * ε ^ 2) = 80 * L * Δ₀ / ε ^ 2 := by
    dsimp only [γ]; field_simp [hL.ne', hn1_pos.ne', hε.ne']; ring
  have hdiv : 4 * Δ₀ / (γ * ((n : ℝ) + 1) * S) ≤ ε ^ 2 := by
    have hdiv' := div_le_sq_of_ceil_le (Δ₀ := Δ₀) (c := γ * ((n : ℝ) + 1) / 4) hc_pos hε hS1
      (by rw [hceil_eq]; exact le_max_right _ _)
    refine hdiv'.trans_eq' ?_; field_simp [hγ_pos.ne', hn1_pos.ne', hS_pos.ne']
  have hS_ub : (S : ℝ) ≤ 80 * L * Δ₀ / ε ^ 2 + 1 := by
    rcases le_total 1 (Nat.ceil (80 * L * Δ₀ / ε ^ 2)) with hge | hlt
    · rw [show S = Nat.ceil (80 * L * Δ₀ / ε ^ 2) from max_eq_right hge]
      exact (Nat.ceil_lt_add_one (by positivity)).le
    · rw [show S = 1 from max_eq_left hlt, Nat.cast_one]
      linarith [show 0 ≤ 80 * L * Δ₀ / ε ^ 2 by positivity]
  refine ⟨havg.trans hdiv, ?_, ?_⟩
  · exact (mul_le_mul_of_nonneg_left hS_ub (by positivity : 0 ≤ 2 * (n : ℝ))).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left hS_ub (by positivity : 0 ≤ (n : ℝ) + 1)).trans_eq (by ring)

/-- **Strongly convex linear convergence** for `No Full Grad SARAH`: under `0 < n`, `0 < L`,
`0 < μ`, `L`-smoothness and `μ`-strong convexity of each `f i`, global minimizer `xStar` of
`TauCeti.finiteSumObj f`, and `0 < γ ≤ 1 / (20 * L * (n + 1))`, for every `S : ℕ`:
`F (x_{S+1}^0) - F xStar ≤ (1 - γ * μ * (n + 1) / 2) ^ S * (F x₀ - F xStar)`. -/
theorem nfgSarah_stronglyConvex_subopt_le {n : ℕ} (hn : 0 < n) {L μ γ : ℝ} (hL : 0 < L)
    (hμ : 0 < μ) {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hstrong : ∀ i : Fin n, StrongConvexOn Set.univ μ (f i))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) Set.univ xStar)
    (hγ_pos : 0 < γ) (hγ_le : γ ≤ 1 / (20 * L * ((n : ℝ) + 1)))
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (S : ℕ) :
    TauCeti.finiteSumObj f (nfgSarahEpochX g γ π x₀ (S + 1)) -
        TauCeti.finiteSumObj f xStar ≤
      (1 - γ * μ * ((n : ℝ) + 1) / 2) ^ S *
        (TauCeti.finiteSumObj f x₀ - TauCeti.finiteSumObj f xStar) := by
  rcases subsingleton_or_nontrivial H with hsub | hnontriv
  · rw [Subsingleton.elim (nfgSarahEpochX g γ π x₀ (S + 1)) xStar, Subsingleton.elim x₀ xStar]
    simp
  · set F := TauCeti.finiteSumObj f; set G := TauCeti.finiteSumGrad g
    have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
    have hF_smooth := TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth
    have hF_strong := strongConvexOn_finiteSumObj hn hstrong
    have hμL : μ ≤ L := hF_strong.le_of_hasLipschitzGrad hF_smooth
    have hPL := isPolyakLojasiewicz_of_strongConvexOn hμ hF_strong hF_smooth.hasFDerivAt hxStar
    obtain ⟨hγLn1, _, _, h1, _⟩ := nfgSarah_gamma_bounds hn hL hγ_pos hγ_le
    have hγμn1 : γ * μ * ((n : ℝ) + 1) ≤ 1 / 20 := by
      have hmul := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hμL hn1_pos.le) hγ_pos.le
      exact (by linarith : γ * μ * ((n : ℝ) + 1) ≤ γ * L * ((n : ℝ) + 1)).trans hγLn1
    have hc_nn : 0 ≤ 1 - γ * μ * ((n : ℝ) + 1) / 2 := by linarith
    have h2 : 27 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 ≤
        (1 / 10 : ℝ) * (1 - γ * μ * ((n : ℝ) + 1) / 2) := by
      have hprod : 0 ≤ γ * L * (n : ℝ) := by positivity
      have hn_le : (n : ℝ) ≤ (n : ℝ) + 1 := by linarith
      have hγLn : γ * L * (n : ℝ) ≤ 1 / 20 := by nlinarith [mul_pos hγ_pos hL]
      have hsq : γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 := by
        rw [show γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 = (γ * L * (n : ℝ)) ^ 2 by ring]; nlinarith
      linarith
    set Δ : ℕ → ℝ := fun s ↦ F (nfgSarahEpochX g γ π x₀ (s + 1)) - F xStar +
      (1 / 10 : ℝ) * γ * ((n : ℝ) + 1) * ‖nfgSarahEpochV g γ π x₀ s‖ ^ 2
    have hstep : ∀ k : ℕ, Δ (k + 1) ≤ (1 - γ * μ * ((n : ℝ) + 1) / 2) * Δ k := fun k ↦ by
      have hpre := nfgSarah_lyapunov_pre_step hn hL hsmooth hγ_pos hγ_le π x₀ (F xStar)
        (Nat.le_add_left 1 k)
      have hpl_k := hPL.two_mul_sub_le_norm_sq (nfgSarahEpochX g γ π x₀ (k + 1))
      have hpl_scaled : (γ * μ * ((n : ℝ) + 1) / 2) *
            (F (nfgSarahEpochX g γ π x₀ (k + 1)) - F xStar) ≤
          (γ * ((n : ℝ) + 1) / 4) * ‖G (nfgSarahEpochX g γ π x₀ (k + 1))‖ ^ 2 := by
        linarith [mul_le_mul_of_nonneg_left hpl_k (by positivity : 0 ≤ γ * ((n : ℝ) + 1) / 4)]
      have hcoeff1 := nfgSarah_coeff1_le (n := n) hγ_pos.le h1 (nfgSarahEpochV g γ π x₀ (k + 1))
      have hcoeff2 := nfgSarah_coeff2_le (n := n) (c := 1 - γ * μ * ((n : ℝ) + 1) / 2)
        hγ_pos.le h2 (nfgSarahEpochV g γ π x₀ k)
      simp only [Nat.add_sub_cancel] at hpre; dsimp only [Δ]; rw [mul_add]; linarith
    have hΔS : Δ S ≤ (1 - γ * μ * ((n : ℝ) + 1) / 2) ^ S * Δ 0 := by
      induction S with | zero => simp | succ k ih =>
        rw [pow_succ', mul_assoc]; exact (hstep k).trans (mul_le_mul_of_nonneg_left ih hc_nn)
    have hΔ0 : Δ 0 = F x₀ - F xStar := by
      dsimp only [Δ]; rw [nfgSarahEpochX_one, nfgSarahEpochV_zero, norm_zero, zero_pow two_ne_zero,
        mul_zero, add_zero]
    have hdrop : F (nfgSarahEpochX g γ π x₀ (S + 1)) - F xStar ≤ Δ S :=
      le_add_of_nonneg_right (by positivity)
    rw [hΔ0] at hΔS; exact hdrop.trans hΔS

/-- **Strongly convex complexity** for `No Full Grad SARAH`: under the hypotheses of
`nfgSarah_stronglyConvex_subopt_le`, choosing `γ = (20 * L * (n + 1))⁻¹` and
`S = Nat.ceil (40 * (L / μ) * Real.log (max 1 ((F x₀ - F xStar) / ε)))` yields
`F (x_{S+1}^0) - F xStar ≤ ε` with `O((n * L / μ) * log(1 / ε))` oracle evaluations and inner
iterations. -/
theorem nfgSarah_stronglyConvex_complexity {n : ℕ} (hn : 0 < n) {L μ ε : ℝ} (hL : 0 < L)
    (hμ : 0 < μ) (hε : 0 < ε) {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hstrong : ∀ i : Fin n, StrongConvexOn Set.univ μ (f i))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) Set.univ xStar)
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) :
    let γ : ℝ := 1 / (20 * L * ((n : ℝ) + 1))
    let Δ₀ : ℝ := TauCeti.finiteSumObj f x₀ - TauCeti.finiteSumObj f xStar
    let S : ℕ := Nat.ceil (40 * (L / μ) * Real.log (max 1 (Δ₀ / ε)))
    TauCeti.finiteSumObj f (nfgSarahEpochX g γ π x₀ (S + 1)) -
        TauCeti.finiteSumObj f xStar ≤ ε ∧
      (2 * (n : ℝ) * S ≤ 80 * ((n : ℝ) * L / μ) * Real.log (max 1 (Δ₀ / ε)) + 2 * (n : ℝ) ∧
        ((n : ℝ) + 1) * S ≤
          40 * (((n : ℝ) + 1) * L / μ) * Real.log (max 1 (Δ₀ / ε)) + ((n : ℝ) + 1)) := by
  intro γ Δ₀ S; have hn1_pos : (0 : ℝ) < (n : ℝ) + 1 := by positivity
  have hlog_nn : 0 ≤ Real.log (max 1 (Δ₀ / ε)) := Real.log_nonneg (le_max_left _ _)
  have hS_ub : (S : ℝ) ≤ 40 * (L / μ) * Real.log (max 1 (Δ₀ / ε)) + 1 :=
    (Nat.ceil_lt_add_one (by positivity)).le
  refine ⟨?_, ?_, ?_⟩
  · rcases subsingleton_or_nontrivial H with hsub | hnontriv
    · rw [Subsingleton.elim (nfgSarahEpochX g γ π x₀ (S + 1)) xStar, sub_self]; exact hε.le
    · have hγ_pos : 0 < γ := by dsimp only [γ]; positivity
      have hsub := nfgSarah_stronglyConvex_subopt_le hn hL hμ hsmooth hstrong hxStar hγ_pos
        le_rfl π x₀ S
      have hμL : μ ≤ L := (strongConvexOn_finiteSumObj hn hstrong).le_of_hasLipschitzGrad
        (TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth)
      set ρ : ℝ := γ * μ * ((n : ℝ) + 1) / 2
      have hρ_eq : ρ = μ / (40 * L) := by
        dsimp only [ρ, γ]; field_simp [hL.ne', hn1_pos.ne']; ring
      have hρ0 : 0 < ρ := by rw [hρ_eq]; positivity
      have hρ1 : ρ < 1 := by rw [hρ_eq, div_lt_one (by positivity)]; linarith
      have hΔ₀_nn : 0 ≤ Δ₀ := sub_nonneg.2 (hxStar (Set.mem_univ x₀))
      have hceil_eq : Real.log (max 1 (Δ₀ / ε)) / ρ =
          40 * (L / μ) * Real.log (max 1 (Δ₀ / ε)) := by
        rw [hρ_eq]; field_simp [hL.ne', hμ.ne']
      exact hsub.trans (linear_rate_pow_le_eps hρ0 hρ1 hΔ₀_nn hε (by rw [hceil_eq]))
  · exact (mul_le_mul_of_nonneg_left hS_ub (by positivity : 0 ≤ 2 * (n : ℝ))).trans_eq (by ring)
  · exact (mul_le_mul_of_nonneg_left hS_ub (by positivity : 0 ≤ (n : ℝ) + 1)).trans_eq (by ring)

end ConvergenceTheorems

/-! ### Non-degenerate witness and source-proof counterexamples -/

section WitnessesAndCounterexamples

/-- Concrete non-degenerate quadratic witness on `H = ℝ` with `n = 2`,
`f₀(x) = (x - 1)^2 / 2`, `f₁(x) = (x + 1)^2 / 2`, `L = μ = 1`, `γ = 1 / 60`, `x₀ = 1`,
verifying non-trivial iterates (`x_2^0 ≠ x₀`, `v_1 = 1 ≠ 0`), strict objective decrease, and
both the non-convex stationarity and strongly convex contraction bounds. -/
theorem nfgSarah_nondegenerate_witness :
    let f : Fin 2 → ℝ → ℝ := ![fun x ↦ (x - 1) ^ 2 / 2, fun x ↦ (x + 1) ^ 2 / 2]
    let g : Fin 2 → ℝ → ℝ := ![fun x ↦ x - 1, fun x ↦ x + 1]
    let π : ℕ → Equiv.Perm (Fin 2) := fun _ ↦ Equiv.refl (Fin 2)
    let γ : ℝ := 1 / 60
    let x₀ : ℝ := 1
    (∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (f i) (g i)) ∧
      (∀ i : Fin 2, StrongConvexOn Set.univ 1 (f i)) ∧
      IsMinOn (TauCeti.finiteSumObj f) Set.univ 0 ∧
      nfgSarahEpochV g γ π x₀ 1 = 1 ∧
      nfgSarahEpochX g γ π x₀ 2 ≠ x₀ ∧
      TauCeti.finiteSumObj f (nfgSarahEpochX g γ π x₀ 2) < TauCeti.finiteSumObj f x₀ ∧
      (∀ S : ℕ, 1 ≤ S → (S : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 S,
          ‖TauCeti.finiteSumGrad g (nfgSarahEpochX g γ π x₀ s)‖ ^ 2 ≤
        4 * (TauCeti.finiteSumObj f x₀ -
            sInf (Set.range (TauCeti.finiteSumObj f))) / (γ * 3 * S)) ∧
      (∀ S : ℕ, TauCeti.finiteSumObj f (nfgSarahEpochX g γ π x₀ (S + 1)) -
          TauCeti.finiteSumObj f 0 ≤
        (1 - γ * 3 / 2) ^ S * (TauCeti.finiteSumObj f x₀ - TauCeti.finiteSumObj f 0)) := by
  intro f g π γ x₀; have hsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (f i) (g i) := by
    intro i; fin_cases i <;> refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp [g]⟩
    · have h1 := (hasDerivAt_id' x).sub_const (1 : ℝ)
      have hfx : HasDerivAt (f 0) (x - 1) x := ((h1.mul h1).div_const (2 : ℝ)).congr_deriv
        (by ring) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp [f, sq])
      exact hfx.hasFDerivAt.congr_fderiv (by ext; simp [g, smul_eq_mul])
    · have h1 := (hasDerivAt_id' x).add_const (1 : ℝ)
      have hfx : HasDerivAt (f 1) (x + 1) x := ((h1.mul h1).div_const (2 : ℝ)).congr_deriv
        (by ring) |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp [f, sq])
      exact hfx.hasFDerivAt.congr_fderiv (by ext; simp [g, smul_eq_mul])
  have hstrong : ∀ i : Fin 2, StrongConvexOn Set.univ 1 (f i) := by
    intro i; refine ⟨convex_univ, fun x _ y _ a b _ _ hab ↦ ?_⟩
    have hbeq : b = 1 - a := by linarith
    subst hbeq; fin_cases i <;>
      simp only [f, Fin.zero_eta, Fin.mk_one, Fin.isValue, Matrix.cons_val_zero,
        Matrix.cons_val_one, smul_eq_mul, one_div, Real.norm_eq_abs, sq_abs] <;>
      exact le_of_eq (by ring)
  have hF_eq : ∀ x : ℝ, TauCeti.finiteSumObj f x = (x ^ 2 + 1) / 2 := fun x ↦ by
    rw [TauCeti.finiteSumObj_def, Fin.sum_univ_two]; simp [f]; ring
  have hmin : IsMinOn (TauCeti.finiteSumObj f) Set.univ 0 := fun x _ ↦ by
    change TauCeti.finiteSumObj f 0 ≤ TauCeti.finiteSumObj f x
    rw [hF_eq x, hF_eq 0]; nlinarith [sq_nonneg x]
  have hv1 : nfgSarahEpochV g γ π x₀ 1 = 1 := by
    rw [nfgSarahEpochV_one (by decide : 0 < 2), TauCeti.finiteSumGrad_def, Fin.sum_univ_two]
    simp [g, x₀]; norm_num
  have hx10 : nfgSarahEpochX g γ π x₀ 1 = 1 := nfgSarahEpochX_one g γ π x₀
  have hx20 : nfgSarahEpochX g γ π x₀ 2 = 1 - 3 * γ + (3 / 2 : ℝ) * γ ^ 2 - γ ^ 3 / 4 := by
    have hv10 : nfgSarahInnerV g γ π x₀ 1 0 = 1 := by simp [hv1]
    have hx11 : nfgSarahInnerX g γ π x₀ 1 1 = 1 - γ := by rw [nfgSarahInnerX_one, hx10, hv1]; ring
    have hv11 : nfgSarahInnerV g γ π x₀ 1 1 = 1 - γ / 2 := by
      rw [nfgSarahInnerV_succ g γ π x₀ 1 0 (by decide), hv10, hx11, nfgSarahInnerX_zero, hx10]
      simp [g, π]; ring
    have hx12 : nfgSarahInnerX g γ π x₀ 1 2 = 1 - 2 * γ + γ ^ 2 / 2 := by
      rw [nfgSarahInnerX_succ_of_le g γ π x₀ 1 1 (by decide), hx11, hv11]; ring
    have hv12 : nfgSarahInnerV g γ π x₀ 1 2 = 1 - γ + γ ^ 2 / 4 := by
      rw [nfgSarahInnerV_succ g γ π x₀ 1 1 (by decide), hv11, hx12, hx11]; simp [g, π]; ring
    rw [nfgSarahEpochX_succ, nfgSarahInnerX_succ_of_le g γ π x₀ 1 2 (by decide), hx12, hv12]; ring
  have hx2_ne : nfgSarahEpochX g γ π x₀ 2 ≠ x₀ := by rw [hx20]; norm_num [γ, x₀]
  have hdec : TauCeti.finiteSumObj f (nfgSarahEpochX g γ π x₀ 2) < TauCeti.finiteSumObj f x₀ := by
    rw [hF_eq, hF_eq, hx20]; norm_num [γ, x₀]
  have hbdd : BddBelow (Set.range (TauCeti.finiteSumObj f)) :=
    ⟨TauCeti.finiteSumObj f 0, by rintro _ ⟨x, rfl⟩; exact hmin (Set.mem_univ x)⟩
  have hγ_le : γ ≤ 1 / (20 * 1 * ((2 : ℕ) + 1)) := by norm_num [γ]
  refine ⟨hsmooth, hstrong, hmin, hv1, hx2_ne, hdec, ?_, ?_⟩
  · intro S hS
    have h := nfgSarah_nonconvex_avg_grad_sq_le (by decide : 0 < 2) zero_lt_one hsmooth hbdd
      (by norm_num [γ]) hγ_le π x₀ hS
    rwa [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num] at h
  · intro S
    have h := nfgSarah_stronglyConvex_subopt_le (by decide : 0 < 2) zero_lt_one zero_lt_one
      hsmooth hstrong hmin (by norm_num [γ]) hγ_le π x₀ S
    rwa [show ((2 : ℕ) : ℝ) + 1 = 3 by norm_num, mul_one] at h

/-- Counterexample showing that the weighted-sum norm inequality used as an intermediate step in
the variance-error proof fails along a genuine `1`-smooth bounded-below `No Full Grad SARAH`
trajectory (`n = 2`, `f = ![fun x ↦ x ^ 2 / 2, Real.cos]`, `γ = 1 / 60`, `x₀ = 1`, `s = 1`). -/
theorem nfgSarah_lemma5_step_i_counterexample :
    let f : Fin 2 → ℝ → ℝ := ![fun x ↦ x ^ 2 / 2, Real.cos]
    let g : Fin 2 → ℝ → ℝ := ![id, fun x ↦ -Real.sin x]
    let π : ℕ → Equiv.Perm (Fin 2) := fun _ ↦ Equiv.refl (Fin 2)
    let γ : ℝ := 1 / 60
    let x₀ : ℝ := 1
    let a : Fin 2 → ℝ := fun t ↦
      g (π 1 t) (nfgSarahInnerX g γ π x₀ 1 (t.1 + 1)) -
        g (π 1 t) (nfgSarahInnerX g γ π x₀ 1 t.1)
    (∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (f i) (g i)) ∧
      BddBelow (Set.range (TauCeti.finiteSumObj f)) ∧
      0 < γ ∧ γ ≤ 1 / (20 * 1 * ((2 : ℕ) + 1)) ∧
      ‖∑ t : Fin 2, a t‖ ^ 2 <
        ‖(2 : ℝ)⁻¹ • ∑ t : Fin 2, ((2 - (t.1 : ℝ)) • a t)‖ ^ 2 := by
  intro f g π γ x₀ a
  have hsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (f i) (g i) := by
    intro i; fin_cases i
    · refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ by simp [g]⟩
      have hfx : HasDerivAt (f 0) x x := ((hasDerivAt_pow 2 x).div_const 2).congr_deriv (by ring)
        |>.congr_of_eventuallyEq (Filter.Eventually.of_forall fun t ↦ by simp [f])
      exact hfx.hasFDerivAt.congr_fderiv (by ext; simp [g, smul_eq_mul])
    · refine ⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩
      · exact (Real.hasDerivAt_cos x).hasFDerivAt.congr_of_eventuallyEq
          (Filter.Eventually.of_forall fun t ↦ by simp [f])
          |>.congr_fderiv (by ext; simp [g, smul_eq_mul])
      · simp only [g, Fin.mk_one, Fin.isValue, Matrix.cons_val_one, Matrix.cons_val_zero, one_mul,
          Real.norm_eq_abs, neg_sub_neg, abs_sub_comm]
        exact Real.abs_sin_sub_sin_le x y
  have hbdd : BddBelow (Set.range (TauCeti.finiteSumObj f)) := by
    refine ⟨-1, ?_⟩; rintro _ ⟨x, rfl⟩; rw [TauCeti.finiteSumObj_def, Fin.sum_univ_two]
    simp only [f, Matrix.cons_val_zero, Matrix.cons_val_one]
    nlinarith [sq_nonneg x, Real.neg_one_le_cos x]
  refine ⟨hsmooth, hbdd, by norm_num [γ], by norm_num [γ], ?_⟩
  set v₁ := nfgSarahEpochV g γ π x₀ 1
  have hv₁_eq : v₁ = (1 - Real.sin 1) / 2 := by
    dsimp only [v₁]; rw [nfgSarahEpochV_one (by decide : 0 < 2), TauCeti.finiteSumGrad_def,
      Fin.sum_univ_two]; simp [g, x₀, smul_eq_mul]; ring
  have hv₁_pos : 0 < v₁ := by linarith [hv₁_eq, Real.sin_lt zero_lt_one]
  have hv₁_le : v₁ ≤ 1 := by linarith [hv₁_eq, Real.neg_one_le_sin 1]
  have hx₁₀ : nfgSarahEpochX g γ π x₀ 1 = 1 := nfgSarahEpochX_one g γ π x₀
  have hx₁₁ : nfgSarahInnerX g γ π x₀ 1 1 = 1 - v₁ / 60 := by
    rw [nfgSarahInnerX_one, hx₁₀]; dsimp only [v₁, γ, x₀]; simp [smul_eq_mul]; ring
  have ha0 : a 0 = -v₁ / 60 := by
    dsimp only [a]; rw [Fin.val_zero, zero_add, nfgSarahInnerX_zero, hx₁₁, hx₁₀]; simp [g, π]; ring
  have hv₁₁ : nfgSarahInnerV g γ π x₀ 1 1 = (119 / 120 : ℝ) * v₁ := by
    rw [nfgSarahInnerV_succ g γ π x₀ 1 0 (by decide), nfgSarahInnerV_zero, hx₁₁,
      nfgSarahInnerX_zero, hx₁₀]; dsimp only [v₁]; simp [g, π, smul_eq_mul]; ring
  have hx₁₂ : nfgSarahInnerX g γ π x₀ 1 2 = 1 - (239 / 7200 : ℝ) * v₁ := by
    rw [nfgSarahInnerX_succ_of_le g γ π x₀ 1 1 (by decide), hx₁₁, hv₁₁]; simp [γ, smul_eq_mul]; ring
  have ha1 : a 1 = Real.sin (1 - v₁ / 60) - Real.sin (1 - (239 / 7200 : ℝ) * v₁) := by
    dsimp only [a]; rw [show (1 : Fin 2).1 = 1 from rfl, hx₁₂, hx₁₁]; simp [g, π]; ring
  obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos
    (by linarith : 1 - (239 / 7200 : ℝ) * v₁ < 1 - v₁ / 60) Real.continuous_sin.continuousOn
    (fun u _ ↦ Real.hasDerivAt_sin u)
  have ha1_eq : a 1 = Real.cos c * ((119 / 7200 : ℝ) * v₁) := by
    rw [eq_div_iff (by linarith)] at hslope; linarith [ha1, hslope]
  have hs2 : |Real.sin (c / 2)| ≤ c / 2 := by
    simpa [abs_of_pos (by linarith [hc.1] : 0 < c / 2)] using Real.abs_sin_sub_sin_le (c / 2) 0
  have hc2 := Real.cos_two_mul (c / 2); rw [show 2 * (c / 2) = c by ring] at hc2
  have hcos_pos : 0 < Real.cos c := by
    nlinarith [hc.2, Real.sin_sq_add_cos_sq (c / 2), sq_abs (Real.sin (c / 2)),
      abs_nonneg (Real.sin (c / 2))]
  have ha1_pos : 0 < a 1 := by rw [ha1_eq]; positivity
  have ha1_lt : a 1 < v₁ / 60 := by nlinarith [ha1_eq, Real.cos_le_one c]
  rw [Fin.sum_univ_two, Fin.sum_univ_two]
  simp only [Fin.val_zero, Fin.val_one, Nat.cast_zero, Nat.cast_one, smul_eq_mul,
    Real.norm_eq_abs, sq_abs]
  nlinarith

/-- Counterexample showing that the intermediate two-epoch step-sum inequality
`∑ t ∈ Icc 1 n, ‖x_s^0 - x_{s-1}^0‖^2 ≤ (9 / 2) * γ^2 * n^3 * ‖v_{s-1}‖^2` can fail already at
`n = 1` on a `1`-smooth bounded-below objective (`f₀(x) = -cos x`, `γ = 1 / 3`,
`x₀ = 5 * π / 6`, `s = 2`). -/
theorem nfgSarah_lemma6_ineq12_counterexample :
    ∃ (f : Fin 1 → ℝ → ℝ) (g : Fin 1 → ℝ → ℝ) (π : ℕ → Equiv.Perm (Fin 1)) (γ x₀ : ℝ),
      (∀ i, TauCeti.HasLipschitzGrad 1 (f i) (g i)) ∧
      BddBelow (Set.range (TauCeti.finiteSumObj f)) ∧
      0 < γ ∧ γ ≤ 1 / (3 * 1) ∧
      (9 / 2 : ℝ) * γ ^ 2 * ((1 : ℕ) : ℝ) ^ 3 * ‖nfgSarahEpochV g γ π x₀ 1‖ ^ 2 <
        ∑ _t ∈ Finset.Icc 1 1,
          ‖nfgSarahEpochX g γ π x₀ 2 - nfgSarahEpochX g γ π x₀ 1‖ ^ 2 := by
  let f₀ : ℝ → ℝ := fun x ↦ -Real.cos x; let g₀ : ℝ → ℝ := Real.sin
  have hsmooth : ∀ _i : Fin 1, TauCeti.HasLipschitzGrad 1 f₀ g₀ := fun _ ↦
    ⟨zero_le_one, fun x ↦ ((Real.hasDerivAt_cos x).neg.congr_deriv (neg_neg _)).hasFDerivAt
      |>.congr_fderiv (by ext; simp [g₀, smul_eq_mul]), fun x y ↦ by
      simpa [g₀, Real.norm_eq_abs] using Real.abs_sin_sub_sin_le x y⟩
  have hbdd : BddBelow (Set.range (TauCeti.finiteSumObj (fun _ : Fin 1 ↦ f₀))) := by
    refine ⟨-1, ?_⟩; rintro _ ⟨x, rfl⟩; rw [TauCeti.finiteSumObj_def, Fin.sum_univ_one]
    have hc := Real.cos_le_one x; dsimp only [f₀]; linarith
  let x₀ : ℝ := 5 * Real.pi / 6; let π₀ : ℕ → Equiv.Perm (Fin 1) := fun _ ↦ Equiv.refl (Fin 1)
  refine ⟨fun _ ↦ f₀, fun _ ↦ g₀, π₀, 1 / 3, x₀, hsmooth, hbdd, by norm_num, by norm_num, ?_⟩
  have hsin_x₀ : Real.sin x₀ = 1 / 2 := by
    dsimp only [x₀]; rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring,
      Real.sin_pi_sub, Real.sin_pi_div_six]
  have hcos_x₀ : Real.cos x₀ = -(Real.sqrt 3 / 2) := by
    dsimp only [x₀]; rw [show 5 * Real.pi / 6 = Real.pi - Real.pi / 6 by ring,
      Real.cos_pi_sub, Real.cos_pi_div_six]
  have hcos_lb : ∀ t ∈ Set.Icc (0 : ℝ) (1 / 6), (71 / 72 : ℝ) ≤ Real.cos t := by
    intro t ht
    have hsin_le : |Real.sin (t / 2)| ≤ |t / 2| := by simpa using Real.abs_sin_sub_sin_le (t / 2) 0
    have hsq : Real.sin (t / 2) ^ 2 ≤ (1 / 12 : ℝ) ^ 2 := by
      have habs : |Real.sin (t / 2)| ≤ 1 / 12 := hsin_le.trans (by
        rw [abs_of_nonneg (by linarith [ht.1])]; linarith [ht.2])
      rw [← sq_abs (Real.sin (t / 2))]; nlinarith [abs_nonneg (Real.sin (t / 2))]
    have hcos := Real.cos_two_mul (t / 2); rw [show 2 * (t / 2) = t by ring] at hcos
    linarith [Real.sin_sq_add_cos_sq (t / 2)]
  have hcos_16 : (71 / 72 : ℝ) ≤ Real.cos (1 / 6) := hcos_lb (1 / 6) ⟨by norm_num, le_rfl⟩
  have hsin_16 : (71 / 432 : ℝ) ≤ Real.sin (1 / 6) := by
    obtain ⟨c, hc, hslope⟩ := exists_hasDerivAt_eq_slope Real.sin Real.cos
      (by norm_num : (0 : ℝ) < 1 / 6) Real.continuous_sin.continuousOn
      (fun u _ ↦ Real.hasDerivAt_sin u)
    have hcc := hcos_lb c ⟨hc.1.le, hc.2.le⟩
    rw [Real.sin_zero, sub_zero, sub_zero] at hslope; linarith
  have hsqrt3 : (1 : ℝ) ≤ Real.sqrt 3 := by
    nlinarith [Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 3), Real.sqrt_nonneg 3]
  have hv1 : nfgSarahEpochV (fun _ : Fin 1 ↦ g₀) (1 / 3) π₀ x₀ 1 = 1 / 2 := by
    rw [nfgSarahEpochV_one (by decide : 0 < 1), TauCeti.finiteSumGrad_def, Fin.sum_univ_one]
    simp [g₀, hsin_x₀]
  have hx10 : nfgSarahEpochX (fun _ : Fin 1 ↦ g₀) (1 / 3) π₀ x₀ 1 = x₀ :=
    nfgSarahEpochX_one _ _ _ _
  have hx11 : nfgSarahInnerX (fun _ : Fin 1 ↦ g₀) (1 / 3) π₀ x₀ 1 1 = x₀ - 1 / 6 := by
    rw [nfgSarahInnerX_one, hx10, hv1]; norm_num
  have hv11 : nfgSarahInnerV (fun _ : Fin 1 ↦ g₀) (1 / 3) π₀ x₀ 1 1 = Real.sin (x₀ - 1 / 6) := by
    rw [nfgSarahInnerV_succ _ _ _ _ _ 0 (by decide), nfgSarahInnerV_zero, hv1, hx11,
      nfgSarahInnerX_zero, hx10]; simp [g₀, hsin_x₀]
  have hsin_diff : (497 / 864 : ℝ) ≤ Real.sin (x₀ - 1 / 6) := by
    rw [Real.sin_sub, hsin_x₀, hcos_x₀]; nlinarith [hcos_16, hsin_16, hsqrt3]
  have hx20 : nfgSarahEpochX (fun _ : Fin 1 ↦ g₀) (1 / 3) π₀ x₀ 2 -
      nfgSarahEpochX (fun _ : Fin 1 ↦ g₀) (1 / 3) π₀ x₀ 1 =
      -(1 / 3 : ℝ) * (1 / 2 + Real.sin (x₀ - 1 / 6)) := by
    rw [nfgSarahEpochX_succ, nfgSarahInnerX_succ_of_le _ _ _ _ _ 1 le_rfl, hx11, hx10, hv11]
    simp [smul_eq_mul]; ring
  rw [Finset.Icc_self, Finset.sum_singleton, hx20, hv1]
  simp only [Nat.cast_one, one_pow, mul_one, Real.norm_eq_abs, sq_abs]; nlinarith

/-- Counterexample showing why the contraction exponent in the strongly convex convergence theorem
is `S` rather than `S + 1`: at `S = 0` on the non-degenerate `n = 2` quadratic witness,
`x_1^0 = x₀ = 1` gives `F (x_1^0) - F xStar = 1 / 2 > (1 - γ * μ * (n + 1) / 2) ^ (0 + 1) *
(F x₀ - F xStar)`. -/
theorem nfgSarah_theorem4_succ_exponent_counterexample :
    let f : Fin 2 → ℝ → ℝ := ![fun x ↦ (x - 1) ^ 2 / 2, fun x ↦ (x + 1) ^ 2 / 2]
    let g : Fin 2 → ℝ → ℝ := ![fun x ↦ x - 1, fun x ↦ x + 1]
    let π : ℕ → Equiv.Perm (Fin 2) := fun _ ↦ Equiv.refl (Fin 2)
    let γ : ℝ := 1 / 60
    let x₀ : ℝ := 1
    (1 - γ * 1 * ((2 : ℕ) + 1) / 2) ^ (0 + 1) *
        (TauCeti.finiteSumObj f x₀ - TauCeti.finiteSumObj f 0) <
      TauCeti.finiteSumObj f (nfgSarahEpochX g γ π x₀ (0 + 1)) - TauCeti.finiteSumObj f 0 := by
  intro f g π γ x₀; rw [nfgSarahEpochX_one, TauCeti.finiteSumObj_def, TauCeti.finiteSumObj_def,
    Fin.sum_univ_two, Fin.sum_univ_two]; simp [f]; norm_num [γ, x₀]

end WitnessesAndCounterexamples

end Papers.arxiv_2502_14648

end
