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

/-!
# No Full Grad SVRG: Algorithm and Non-Convex / Strongly Convex Convergence

Formalization of Section `\ref{subsection:svrgalgorithm}` (Algorithm `\ref{alg2}`, Non-convex
Section `\ref{subsection:svrgnonconvex}`, Strongly convex Section
`\ref{subsection:svrgstronglyconvex}`) and Appendix Section `\ref{nfgsvrg_appendix}` of
`arXiv:2502.14648v2`.

## Main declarations

* `Papers.arxiv_2502_14648.nfgSvrgStepV`, `Papers.arxiv_2502_14648.nfgSvrgStepV_def`,
  `Papers.arxiv_2502_14648.nfgSvrgInner`, `Papers.arxiv_2502_14648.nfgSvrgInner_zero`,
  `Papers.arxiv_2502_14648.nfgSvrgInner_succ`, `Papers.arxiv_2502_14648.nfgSvrgInner_fst_succ`,
  `Papers.arxiv_2502_14648.nfgSvrgInner_snd_succ`, `Papers.arxiv_2502_14648.nfgSvrgState`,
  `Papers.arxiv_2502_14648.nfgSvrgState_zero`, `Papers.arxiv_2502_14648.nfgSvrgState_succ`:
  No Full Grad SVRG step estimator and inner/outer epoch recursions.
* `Papers.arxiv_2502_14648.nfgSvrgRef`, `Papers.arxiv_2502_14648.nfgSvrgRef_def`,
  `Papers.arxiv_2502_14648.nfgSvrgRef_zero`, `Papers.arxiv_2502_14648.nfgSvrgRef_succ`,
  `Papers.arxiv_2502_14648.nfgSvrgRef_eq_point`,
  `Papers.arxiv_2502_14648.nfgSvrgRef_succ_sub_ref_eq`,
  `Papers.arxiv_2502_14648.nfgSvrgRef_one`,
  `Papers.arxiv_2502_14648.nfgSvrgApprox`, `Papers.arxiv_2502_14648.nfgSvrgApprox_def`,
  `Papers.arxiv_2502_14648.nfgSvrgApprox_zero`,
  `Papers.arxiv_2502_14648.nfgSvrgApprox_succ_eq_avg`,
  `Papers.arxiv_2502_14648.nfgSvrgApprox_one`, `Papers.arxiv_2502_14648.nfgSvrgPoint`,
  `Papers.arxiv_2502_14648.nfgSvrgPoint_def`, `Papers.arxiv_2502_14648.nfgSvrgPoint_zero`,
  `Papers.arxiv_2502_14648.nfgSvrgPoint_succ`,
  `Papers.arxiv_2502_14648.nfgSvrgPoint_sub_ref_eq`,
  `Papers.arxiv_2502_14648.nfgSvrgPoint_zero_eq`, `Papers.arxiv_2502_14648.nfgSvrgGradEst`,
  `Papers.arxiv_2502_14648.nfgSvrgGradEst_def`,
  `Papers.arxiv_2502_14648.nfgSvrgGradEst_zero_eq`,
  `Papers.arxiv_2502_14648.nfgSvrgOracleCalls`,
  `Papers.arxiv_2502_14648.nfgSvrgOracleCalls_def`:
  readable iterate/gradient accessors, oracle call counter, algebraic displacement identities,
  moving-average representation, and epoch-0 initialization identities.
* `Papers.arxiv_2502_14648.nfgSvrg_one_epoch_descent`,
  `Papers.arxiv_2502_14648.nfgSvrg_grad_avg_err_le`,
  `Papers.arxiv_2502_14648.nfgSvrg_epoch_drift_le`,
  `Papers.arxiv_2502_14648.nfgSvrg_approx_err_le`,
  `Papers.arxiv_2502_14648.nfgSvrg_grad_err_le_step`,
  `Papers.arxiv_2502_14648.nfgSvrg_epoch_potential_ineq`,
  `Papers.arxiv_2502_14648.nfgSvrg_lyapunov_nonconvex`:
  one-epoch smoothness descent, gradient-estimator average error bound, within-epoch iterate drift
  bounds, gradient-approximation recursion, and shifted Lyapunov descent inequality.
* `Papers.arxiv_2502_14648.nfgSvrg_nonconvex_avg_grad_sq_le`,
  `Papers.arxiv_2502_14648.nfgSvrg_nonconvex_complexity`:
  non-convex average squared gradient norm bound and `O(n * L / ε^2)` oracle complexity.
* `Papers.arxiv_2502_14648.nfgSvrg_stronglyConvex_subopt_le`,
  `Papers.arxiv_2502_14648.nfgSvrg_stronglyConvex_complexity`:
  strongly convex linear suboptimality contraction `(1 - γ * μ * n / 2) ^ S` and
  `O((n * L / μ) * log(...))` oracle complexity.
* `Papers.arxiv_2502_14648.nfgSvrg_nondegenerate_witness`:
  concrete non-interpolating quadratic witness on `ℝ` (`n = 2`, `L = 1`, `μ = 1`, `xStar = 0`,
  `x₀ = 2`) certifying joint satisfiability of all hypotheses and explicit contraction.

## Source correspondence

From `aistats2026.tex`:
* Algorithm `\ref{alg2}` and Eq. `\eqref{svrg:update}`: `nfgSvrgInner`, `nfgSvrgStepV`,
  `nfgSvrgState`, `nfgSvrgRef`, `nfgSvrgApprox`, `nfgSvrgPoint`, `nfgSvrgGradEst`.
* Lemma `\ref{lemma1}`: `nfgSvrg_one_epoch_descent`.
* Lemma `\ref{ngl2}` / `\ref{lemma2}`: `nfgSvrg_grad_avg_err_le`.
* Eqs. `\eqref{l3:ineq4}`–`\eqref{l3:ineq6}` and Lemma `\ref{ngl3}` / `\ref{lemma3}`:
  `nfgSvrg_epoch_drift_le`, `nfgSvrg_approx_err_le`, `nfgSvrg_grad_err_le_step`.
* Eq. `\eqref{t1:ineq1}` and Theorem `\ref{nfgt1}`: `nfgSvrg_epoch_potential_ineq`,
  `nfgSvrg_lyapunov_nonconvex`, `nfgSvrg_nonconvex_avg_grad_sq_le`,
  `nfgSvrg_nonconvex_complexity`.
* Theorem `\ref{nfgt2}` / `\ref{theorem2}`: `nfgSvrg_stronglyConvex_subopt_le`,
  `nfgSvrg_stronglyConvex_complexity`.

## Formalization Notes

* In Theorem `\ref{theorem2}` (`arXiv:2502.14648v2`), the contraction bound is written with exponent
  `S + 1` as `f(ω_{S+1}) - f(x^*) ≤ (1 - γ μ n / 2) ^ (S + 1) * Δ_0`. Because epoch `0`
  initializes `v_0 = 0` and thus leaves `ω_1 = x_0`, at `S = 0` with `f(x_0) > f(x^*)` and
  `γ, μ, n > 0` we have `f(ω_1) - f(x^*) = f(x_0) - f(x^*) > (1 - γ μ n / 2) * (f(x_0) - f(x^*))`.
  The sharp exponent is `S`, formalized in `nfgSvrg_stronglyConvex_subopt_le`.
* In the proofs of Theorems `\ref{nfgt1}` and `\ref{theorem2}` (`arXiv:2502.14648v2`), isolated
  intermediate displays substitute `n + 1` for `n`; the stated hypothesis `γ ≤ 1 / (20 * L * n)`
  suffices directly for all `n ≥ 1`.
-/

@[expose] public section

noncomputable section

open Finset Set
open scoped RealInnerProductSpace

namespace Papers.arxiv_2502_14648

/-! ### Algorithm: No Full Grad SVRG -/

section AlgorithmDefs

variable {H : Type*} [AddCommGroup H]

/-- Variance-reduced SVRG direction `v_s^t = g (π t) x - g (π t) ω + v`. -/
def nfgSvrgStepV {n : ℕ} (g : Fin n → H → H) (π : Equiv.Perm (Fin n)) (ω v x : H)
    (t : Fin n) : H :=
  g (π t) x - g (π t) ω + v

/-- Defining formula for `nfgSvrgStepV`. -/
theorem nfgSvrgStepV_def {n : ℕ} (g : Fin n → H → H) (π : Equiv.Perm (Fin n)) (ω v x : H)
    (t : Fin n) :
    nfgSvrgStepV g π ω v x t = g (π t) x - g (π t) ω + v := rfl

variable [Module ℝ H]

/-- Inner loop of No Full Grad SVRG over one epoch, returning `(x_s^t, \widetilde{v}_s^t)` at
inner iteration `t : ℕ`. For `t ≥ n`, the state freezes at `(x_s^n, \widetilde{v}_s^n)`. -/
def nfgSvrgInner {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (π : Equiv.Perm (Fin n)) (ω v xStart : H) :
    ℕ → H × H
  | 0 => (xStart, 0)
  | t + 1 =>
    let prev := nfgSvrgInner g γ π ω v xStart t
    if h : t < n then
      let i := π ⟨t, h⟩
      let vt := g i prev.1 - g i ω + v
      (prev.1 - γ • vt, movingAvgStep t prev.2 (g i prev.1))
    else
      prev

/-- Base identity for `nfgSvrgInner` at `t = 0`. -/
@[simp, grind =]
theorem nfgSvrgInner_zero {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (π : Equiv.Perm (Fin n))
    (ω v xStart : H) :
    nfgSvrgInner g γ π ω v xStart 0 = (xStart, 0) := rfl

/-- Defining step recurrence for `nfgSvrgInner`. -/
theorem nfgSvrgInner_succ {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (π : Equiv.Perm (Fin n))
    (ω v xStart : H) (t : ℕ) :
    nfgSvrgInner g γ π ω v xStart (t + 1) =
      let prev := nfgSvrgInner g γ π ω v xStart t
      if h : t < n then
        let i := π ⟨t, h⟩
        let vt := g i prev.1 - g i ω + v
        (prev.1 - γ • vt, movingAvgStep t prev.2 (g i prev.1))
      else
        prev := rfl

/-- First coordinate step of `nfgSvrgInner` for `t < n`. -/
theorem nfgSvrgInner_fst_succ {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (π : Equiv.Perm (Fin n))
    (ω v xStart : H) {t : ℕ} (ht : t < n) :
    (nfgSvrgInner g γ π ω v xStart (t + 1)).1 =
      (nfgSvrgInner g γ π ω v xStart t).1 -
        γ • nfgSvrgStepV g π ω v (nfgSvrgInner g γ π ω v xStart t).1 ⟨t, ht⟩ := by
  rw [nfgSvrgInner_succ]
  split_ifs
  rw [nfgSvrgStepV_def]

/-- Second coordinate step of `nfgSvrgInner` for `t < n`. -/
theorem nfgSvrgInner_snd_succ {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (π : Equiv.Perm (Fin n))
    (ω v xStart : H) {t : ℕ} (ht : t < n) :
    (nfgSvrgInner g γ π ω v xStart (t + 1)).2 =
      movingAvgStep t (nfgSvrgInner g γ π ω v xStart t).2
        (g (π ⟨t, ht⟩) (nfgSvrgInner g γ π ω v xStart t).1) := by
  rw [nfgSvrgInner_succ]
  split_ifs
  rfl

/-- Outer epoch state `(ω_s, v_s) = (x_s^0, v_s)` of No Full Grad SVRG after `s` epochs. -/
def nfgSvrgState {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (x₀ : H) (π : ℕ → Equiv.Perm (Fin n)) :
    ℕ → H × H
  | 0 => (x₀, 0)
  | s + 1 =>
    let prev := nfgSvrgState g γ x₀ π s
    let inner := nfgSvrgInner g γ (π s) prev.1 prev.2 prev.1 n
    (inner.1, inner.2)

/-- Initial outer state `nfgSvrgState g γ x₀ π 0 = (x₀, 0)`. -/
@[simp, grind =]
theorem nfgSvrgState_zero {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (x₀ : H)
    (π : ℕ → Equiv.Perm (Fin n)) :
    nfgSvrgState g γ x₀ π 0 = (x₀, 0) := rfl

/-- Outer epoch transition for `nfgSvrgState`. -/
theorem nfgSvrgState_succ {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (x₀ : H)
    (π : ℕ → Equiv.Perm (Fin n)) (s : ℕ) :
    nfgSvrgState g γ x₀ π (s + 1) =
      let prev := nfgSvrgState g γ x₀ π s
      let inner := nfgSvrgInner g γ (π s) prev.1 prev.2 prev.1 n
      (inner.1, inner.2) := rfl

/-- Epoch reference point `ω_s = x_s^0` at the beginning of epoch `s`. -/
def nfgSvrgRef {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (x₀ : H) (π : ℕ → Equiv.Perm (Fin n))
    (s : ℕ) : H :=
  (nfgSvrgState g γ x₀ π s).1

/-- Defining formula for `nfgSvrgRef`. -/
theorem nfgSvrgRef_def {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (x₀ : H)
    (π : ℕ → Equiv.Perm (Fin n)) (s : ℕ) :
    nfgSvrgRef g γ x₀ π s = (nfgSvrgState g γ x₀ π s).1 := rfl

/-- Full-gradient moving-average approximation `v_s` at the beginning of epoch `s`. -/
def nfgSvrgApprox {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (x₀ : H) (π : ℕ → Equiv.Perm (Fin n))
    (s : ℕ) : H :=
  (nfgSvrgState g γ x₀ π s).2

/-- Defining formula for `nfgSvrgApprox`. -/
theorem nfgSvrgApprox_def {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (x₀ : H)
    (π : ℕ → Equiv.Perm (Fin n)) (s : ℕ) :
    nfgSvrgApprox g γ x₀ π s = (nfgSvrgState g γ x₀ π s).2 := rfl

/-- Inner iterate `x_s^t` during epoch `s` at inner step `t`. -/
def nfgSvrgPoint {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (x₀ : H) (π : ℕ → Equiv.Perm (Fin n))
    (s t : ℕ) : H :=
  (nfgSvrgInner g γ (π s) (nfgSvrgRef g γ x₀ π s) (nfgSvrgApprox g γ x₀ π s)
    (nfgSvrgRef g γ x₀ π s) t).1

/-- Defining formula for `nfgSvrgPoint`. -/
theorem nfgSvrgPoint_def {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (x₀ : H)
    (π : ℕ → Equiv.Perm (Fin n)) (s t : ℕ) :
    nfgSvrgPoint g γ x₀ π s t =
      (nfgSvrgInner g γ (π s) (nfgSvrgRef g γ x₀ π s) (nfgSvrgApprox g γ x₀ π s)
        (nfgSvrgRef g γ x₀ π s) t).1 := rfl

/-- Step gradient estimator `v_s^t = g (π s t) x_s^t - g (π s t) ω_s + v_s` for `t : Fin n`. -/
def nfgSvrgGradEst {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (x₀ : H) (π : ℕ → Equiv.Perm (Fin n))
    (s : ℕ) (t : Fin n) : H :=
  nfgSvrgStepV g (π s) (nfgSvrgRef g γ x₀ π s) (nfgSvrgApprox g γ x₀ π s)
    (nfgSvrgPoint g γ x₀ π s t) t

/-- Defining formula for `nfgSvrgGradEst`. -/
theorem nfgSvrgGradEst_def {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (x₀ : H)
    (π : ℕ → Equiv.Perm (Fin n)) (s : ℕ) (t : Fin n) :
    nfgSvrgGradEst g γ x₀ π s t =
      nfgSvrgStepV g (π s) (nfgSvrgRef g γ x₀ π s) (nfgSvrgApprox g γ x₀ π s)
        (nfgSvrgPoint g γ x₀ π s t) t := rfl

/-- Exact component-gradient oracle evaluations over epochs `0, …, S` (`2 * n * (S + 1)`). -/
def nfgSvrgOracleCalls (n S : ℕ) : ℕ := 2 * n * (S + 1)

/-- Defining formula for `nfgSvrgOracleCalls`. -/
theorem nfgSvrgOracleCalls_def (n S : ℕ) : nfgSvrgOracleCalls n S = 2 * n * (S + 1) := rfl

/-- Initial reference point `ω_0 = x₀`. -/
@[simp, grind =]
theorem nfgSvrgRef_zero {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (x₀ : H)
    (π : ℕ → Equiv.Perm (Fin n)) :
    nfgSvrgRef g γ x₀ π 0 = x₀ := rfl

/-- Initial full-gradient approximation `v_0 = 0`. -/
@[simp, grind =]
theorem nfgSvrgApprox_zero {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (x₀ : H)
    (π : ℕ → Equiv.Perm (Fin n)) :
    nfgSvrgApprox g γ x₀ π 0 = 0 := rfl

/-- At `t = 0`, the inner iterate `x_s^0` equals the epoch reference point `ω_s`. -/
@[simp, grind =]
theorem nfgSvrgPoint_zero {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (x₀ : H)
    (π : ℕ → Equiv.Perm (Fin n)) (s : ℕ) :
    nfgSvrgPoint g γ x₀ π s 0 = nfgSvrgRef g γ x₀ π s := rfl

/-- Equality `ω_s = x_s^0`. -/
theorem nfgSvrgRef_eq_point {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (x₀ : H)
    (π : ℕ → Equiv.Perm (Fin n)) (s : ℕ) :
    nfgSvrgRef g γ x₀ π s = nfgSvrgPoint g γ x₀ π s 0 := rfl

/-- Epoch transition `ω_{s+1} = x_s^n`. -/
@[simp, grind =]
theorem nfgSvrgRef_succ {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (x₀ : H)
    (π : ℕ → Equiv.Perm (Fin n)) (s : ℕ) :
    nfgSvrgRef g γ x₀ π (s + 1) = nfgSvrgPoint g γ x₀ π s n := rfl

/-- Inner step update `x_s^{t+1} = x_s^t - γ • v_s^t` for `t < n`. -/
theorem nfgSvrgPoint_succ {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (x₀ : H)
    (π : ℕ → Equiv.Perm (Fin n)) (s : ℕ) {t : ℕ} (ht : t < n) :
    nfgSvrgPoint g γ x₀ π s (t + 1) =
      nfgSvrgPoint g γ x₀ π s t - γ • nfgSvrgGradEst g γ x₀ π s ⟨t, ht⟩ := by
  rw [nfgSvrgPoint_def, nfgSvrgInner_fst_succ _ _ _ _ _ _ ht, nfgSvrgGradEst_def,
    nfgSvrgPoint_def]

/-- Telescoping inner-loop displacement `x_s^k - ω_s` for `k ≤ n`. -/
theorem nfgSvrgPoint_sub_ref_eq {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (x₀ : H)
    (π : ℕ → Equiv.Perm (Fin n)) (s : ℕ) {k : ℕ} (hk : k ≤ n) :
    nfgSvrgPoint g γ x₀ π s k - nfgSvrgRef g γ x₀ π s =
      -(γ • ∑ j : Fin k, nfgSvrgGradEst g γ x₀ π s (Fin.castLE hk j)) := by
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : m < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hk
    have ihm := ih hm.le
    rw [nfgSvrgPoint_succ _ _ _ _ _ hm, Fin.sum_univ_castSucc, smul_add, neg_add]
    have hprev : nfgSvrgPoint g γ x₀ π s m - γ • nfgSvrgGradEst g γ x₀ π s ⟨m, hm⟩ -
        nfgSvrgRef g γ x₀ π s =
        (nfgSvrgPoint g γ x₀ π s m - nfgSvrgRef g γ x₀ π s) -
          γ • nfgSvrgGradEst g γ x₀ π s ⟨m, hm⟩ := by abel
    rw [hprev, ihm, sub_eq_add_neg]
    rfl

/-- Full-epoch displacement `ω_{s+1} - ω_s = -(γ • ∑ t : Fin n, v_s^t)`. -/
theorem nfgSvrgRef_succ_sub_ref_eq {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (x₀ : H)
    (π : ℕ → Equiv.Perm (Fin n)) (s : ℕ) :
    nfgSvrgRef g γ x₀ π (s + 1) - nfgSvrgRef g γ x₀ π s =
      -(γ • ∑ t : Fin n, nfgSvrgGradEst g γ x₀ π s t) := by
  rw [nfgSvrgRef_succ, nfgSvrgPoint_sub_ref_eq g γ x₀ π s le_rfl]
  simp [Fin.castLE]

private lemma nfgSvrgInner_snd_eq_movingAvg {n : ℕ} (g : Fin n → H → H) (γ : ℝ)
    (π : Equiv.Perm (Fin n)) (ω v xStart : H) :
    ∀ k : ℕ, k ≤ n →
      (nfgSvrgInner g γ π ω v xStart k).2 =
        movingAvg
          (fun t : ℕ ↦
            if ht : t < n then
              g (π ⟨t, ht⟩) (nfgSvrgInner g γ π ω v xStart t).1
            else 0)
          k := by
  intro k hk
  induction k with
  | zero => simp
  | succ m ih =>
    have hm : m < n := Nat.lt_of_lt_of_le (Nat.lt_succ_self m) hk
    rw [nfgSvrgInner_snd_succ _ _ _ _ _ _ hm, ih hm.le, movingAvg_succ]
    split_ifs
    rfl

/-- Exact average representation of the next epoch's full-gradient approximation `v_{s+1}` when
`0 < n`. -/
theorem nfgSvrgApprox_succ_eq_avg {n : ℕ} (hn : 0 < n) (g : Fin n → H → H) (γ : ℝ) (x₀ : H)
    (π : ℕ → Equiv.Perm (Fin n)) (s : ℕ) :
    nfgSvrgApprox g γ x₀ π (s + 1) =
      (n : ℝ)⁻¹ • ∑ t : Fin n, g (π s t) (nfgSvrgPoint g γ x₀ π s t) := by
  rw [nfgSvrgApprox_def, nfgSvrgState_succ]
  dsimp only
  rw [← nfgSvrgRef_def, ← nfgSvrgApprox_def,
    nfgSvrgInner_snd_eq_movingAvg g γ (π s) _ _ _ n le_rfl,
    movingAvg_fin_eq_inv_smul_sum hn]
  refine congrArg ((n : ℝ)⁻¹ • ·) (Finset.sum_congr rfl fun t _ ↦ ?_)
  split_ifs with h
  · rfl
  · exact absurd t.isLt h

/-- In epoch `0`, because `v_0 = 0` and `ω_0 = x₀`, every inner iterate `x_0^t` stays at `x₀`. -/
theorem nfgSvrgPoint_zero_eq {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (x₀ : H)
    (π : ℕ → Equiv.Perm (Fin n)) (t : ℕ) :
    nfgSvrgPoint g γ x₀ π 0 t = x₀ := by
  induction t with
  | zero => simp
  | succ k ih =>
    by_cases hk : k < n
    · rw [nfgSvrgPoint_succ _ _ _ _ _ hk, nfgSvrgGradEst_def, nfgSvrgStepV_def,
        nfgSvrgRef_zero, nfgSvrgApprox_zero, ih, sub_self, zero_add, smul_zero, sub_zero]
    · rw [nfgSvrgPoint_def, nfgSvrgInner_succ]
      split_ifs
      simpa [nfgSvrgPoint_def] using ih

/-- In epoch `0`, every inner step gradient estimator `v_0^t` vanishes. -/
@[simp, grind =]
theorem nfgSvrgGradEst_zero_eq {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (x₀ : H)
    (π : ℕ → Equiv.Perm (Fin n)) (t : Fin n) :
    nfgSvrgGradEst g γ x₀ π 0 t = 0 := by
  rw [nfgSvrgGradEst_def, nfgSvrgStepV_def, nfgSvrgPoint_zero_eq, nfgSvrgRef_zero,
    nfgSvrgApprox_zero, sub_self, zero_add]

/-- After epoch `0`, the reference point remains `ω_1 = x₀`. -/
theorem nfgSvrgRef_one {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (x₀ : H)
    (π : ℕ → Equiv.Perm (Fin n)) :
    nfgSvrgRef g γ x₀ π 1 = x₀ := by
  rw [nfgSvrgRef_succ, nfgSvrgPoint_zero_eq]

/-- After epoch `0`, the full-gradient approximation equals the exact full gradient `∇F(x₀)`. -/
theorem nfgSvrgApprox_one {n : ℕ} (g : Fin n → H → H) (γ : ℝ) (x₀ : H)
    (π : ℕ → Equiv.Perm (Fin n)) :
    nfgSvrgApprox g γ x₀ π 1 = TauCeti.finiteSumGrad g x₀ := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · simp [nfgSvrgApprox_def, nfgSvrgState_succ, TauCeti.finiteSumGrad_def]
  · rw [nfgSvrgApprox_succ_eq_avg hn]
    simp_rw [nfgSvrgPoint_zero_eq]
    rw [Equiv.sum_comp (π 0) (fun i ↦ g i x₀), TauCeti.finiteSumGrad_def]

end AlgorithmDefs

/-! ### One-epoch descent, drift, and gradient-estimation lemmas -/

section ConvergenceLemmas

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **One-epoch smoothness descent:** for `0 < n`, `0 < L`, `L`-smooth components, and stepsize
`0 < γ ≤ 1 / (L * n)`,
`F(ω_{s+1}) ≤ F(ω_s) - (γ n / 2) ‖∇F(ω_s)‖^2 + (γ n / 2) ‖∇F(ω_s) - n⁻¹ ∑_t v_s^t‖^2`. -/
theorem nfgSvrg_one_epoch_descent {n : ℕ} (hn : 0 < n) {L γ : ℝ} (hL : 0 < L)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hγ0 : 0 < γ) (hγL : γ ≤ 1 / (L * n)) (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (s : ℕ) :
    TauCeti.finiteSumObj f (nfgSvrgRef g γ x₀ π (s + 1)) ≤
      TauCeti.finiteSumObj f (nfgSvrgRef g γ x₀ π s) -
        (γ * n / 2) * ‖TauCeti.finiteSumGrad g (nfgSvrgRef g γ x₀ π s)‖ ^ 2 +
        (γ * n / 2) *
          ‖TauCeti.finiteSumGrad g (nfgSvrgRef g γ x₀ π s) -
            (n : ℝ)⁻¹ • ∑ t : Fin n, nfgSvrgGradEst g γ x₀ π s t‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hFsmooth := TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth
  set ωs := nfgSvrgRef g γ x₀ π s
  set ωnext := nfgSvrgRef g γ x₀ π (s + 1)
  set Gω := TauCeti.finiteSumGrad g ωs
  set vbar : H := (n : ℝ)⁻¹ • ∑ t : Fin n, nfgSvrgGradEst g γ x₀ π s t
  have hdisp : ωnext - ωs = -(γ * (n : ℝ)) • vbar := by
    rw [show ωnext - ωs = nfgSvrgRef g γ x₀ π (s + 1) - nfgSvrgRef g γ x₀ π s from rfl,
      nfgSvrgRef_succ_sub_ref_eq]
    simp only [vbar, smul_smul]
    rw [← neg_smul]
    congr 1
    field_simp [hn_pos.ne']
  have hcomm : ⟪Gω, -(γ * (n : ℝ)) • vbar⟫ = -(γ * (n : ℝ) / 2) * (2 * ⟪Gω, vbar⟫) := by
    rw [real_inner_smul_right]
    ring
  have hnorm_disp : ‖-(γ * (n : ℝ)) • vbar‖ ^ 2 = (γ * (n : ℝ)) ^ 2 * ‖vbar‖ ^ 2 := by
    rw [norm_smul, Real.norm_eq_abs, abs_neg, abs_of_pos (mul_pos hγ0 hn_pos), mul_pow]
  have hdesc := hFsmooth.apply_le_add_inner_add_div_norm_sq ωs ωnext
  rw [hdisp, hcomm, hnorm_disp] at hdesc
  have hdesc'' : TauCeti.finiteSumObj f ωnext ≤
      TauCeti.finiteSumObj f ωs - (γ * n / 2) * (2 * ⟪Gω, vbar⟫) +
        L / 2 * ((γ * n) ^ 2 * ‖vbar‖ ^ 2) := by
    simpa [Gω, sub_eq_add_neg] using hdesc
  have hpol : 2 * ⟪Gω, vbar⟫ = ‖Gω‖ ^ 2 + ‖vbar‖ ^ 2 - ‖Gω - vbar‖ ^ 2 := by
    linarith [norm_sub_sq_real Gω vbar]
  have hγnL : γ * n * L ≤ 1 := by
    have hmul := mul_le_mul_of_nonneg_right hγL (mul_pos hL hn_pos).le
    rw [one_div, inv_mul_cancel₀ (mul_pos hL hn_pos).ne'] at hmul
    linarith [hmul]
  have hrem_nn : 0 ≤ (γ * n / 2) * (1 - γ * n * L) * ‖vbar‖ ^ 2 := by
    have h1 : 0 ≤ 1 - γ * n * L := sub_nonneg.2 hγnL
    positivity
  rw [hpol] at hdesc''
  linarith

/-- **Epoch-averaged gradient deviation bound:** upper bound on `‖∇F(ω_s) - n⁻¹ ∑_t v_s^t‖^2`
in terms of the initial gradient-approximation error `‖∇F(ω_s) - v_s‖^2` and within-epoch
iterate drift. -/
theorem nfgSvrg_grad_avg_err_le {n : ℕ} (hn : 0 < n) {L : ℝ}
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (γ : ℝ) (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (s : ℕ) :
    ‖TauCeti.finiteSumGrad g (nfgSvrgRef g γ x₀ π s) -
        (n : ℝ)⁻¹ • ∑ t : Fin n, nfgSvrgGradEst g γ x₀ π s t‖ ^ 2 ≤
      2 * ‖TauCeti.finiteSumGrad g (nfgSvrgRef g γ x₀ π s) - nfgSvrgApprox g γ x₀ π s‖ ^ 2 +
        (2 * L ^ 2 / n) * ∑ t : Fin n, ‖nfgSvrgPoint g γ x₀ π s t - nfgSvrgRef g γ x₀ π s‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hL_nn : 0 ≤ L := (hsmooth ⟨0, hn⟩).nonneg
  set ωs := nfgSvrgRef g γ x₀ π s
  set vs := nfgSvrgApprox g γ x₀ π s
  set Gω := TauCeti.finiteSumGrad g ωs
  set diffSum : H := ∑ t : Fin n, (g (π s t) (nfgSvrgPoint g γ x₀ π s t) - g (π s t) ωs)
  have havg : (n : ℝ)⁻¹ • ∑ t : Fin n, nfgSvrgGradEst g γ x₀ π s t =
      vs + (n : ℝ)⁻¹ • diffSum := by
    have hsum : ∑ t : Fin n, nfgSvrgGradEst g γ x₀ π s t =
        diffSum + (n : ℝ) • vs := by
      simp only [nfgSvrgGradEst_def, nfgSvrgStepV_def, diffSum, Finset.sum_add_distrib,
        Finset.sum_const, Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul]
      rfl
    rw [hsum, smul_add, smul_smul, inv_mul_cancel₀ hn_pos.ne', one_smul, add_comm]
  have hsplit : Gω - (n : ℝ)⁻¹ • ∑ t : Fin n, nfgSvrgGradEst g γ x₀ π s t =
      (Gω - vs) - (n : ℝ)⁻¹ • diffSum := by
    rw [havg]
    abel
  have htri : ‖Gω - (n : ℝ)⁻¹ • ∑ t : Fin n, nfgSvrgGradEst g γ x₀ π s t‖ ^ 2 ≤
      2 * ‖Gω - vs‖ ^ 2 + 2 * ‖(n : ℝ)⁻¹ • diffSum‖ ^ 2 := by
    rw [hsplit]
    exact norm_sub_sq_le_two_mul _ _
  have hcs : ‖diffSum‖ ^ 2 ≤
      (n : ℝ) * ∑ t : Fin n, ‖g (π s t) (nfgSvrgPoint g γ x₀ π s t) - g (π s t) ωs‖ ^ 2 :=
    norm_sum_fin_sq_le_mul_sum _
  have hlip : ∑ t : Fin n, ‖g (π s t) (nfgSvrgPoint g γ x₀ π s t) - g (π s t) ωs‖ ^ 2 ≤
      L ^ 2 * ∑ t : Fin n, ‖nfgSvrgPoint g γ x₀ π s t - ωs‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hl := (hsmooth (π s t)).lipschitz (nfgSvrgPoint g γ x₀ π s t) ωs
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hl 2
    simpa [mul_pow] using hsq
  have hscale : 2 * ‖(n : ℝ)⁻¹ • diffSum‖ ^ 2 = 2 * ((n : ℝ)⁻¹ ^ 2 * ‖diffSum‖ ^ 2) := by
    rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le), mul_pow]
  have hbound : 2 * ‖(n : ℝ)⁻¹ • diffSum‖ ^ 2 ≤
      (2 * L ^ 2 / n) * ∑ t : Fin n, ‖nfgSvrgPoint g γ x₀ π s t - ωs‖ ^ 2 := by
    rw [hscale]
    have h1 : 2 * ((n : ℝ)⁻¹ ^ 2 * ‖diffSum‖ ^ 2) ≤
        2 * ((n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * (L ^ 2 *
          ∑ t : Fin n, ‖nfgSvrgPoint g γ x₀ π s t - ωs‖ ^ 2))) := by
      gcongr
      exact hcs.trans (mul_le_mul_of_nonneg_left hlip hn_pos.le)
    refine h1.trans_eq ?_
    field_simp [hn_pos.ne']
  linarith

private lemma nfgSvrg_sum_castLE_le {n : ℕ} (a : Fin n → ℝ) (ha : ∀ i, 0 ≤ a i)
    {k : ℕ} (hk : k ≤ n) :
    ∑ j : Fin k, a (Fin.castLE hk j) ≤ ∑ i : Fin n, a i := by
  let emb : Fin k ↪ Fin n :=
    ⟨Fin.castLE hk, fun _ _ hxy ↦ Fin.ext (congrArg (Fin.val (n := n)) hxy)⟩
  calc
    ∑ j : Fin k, a (Fin.castLE hk j) = ∑ i ∈ Finset.univ.map emb, a i := by
      rw [Finset.sum_map]
      rfl
    _ ≤ ∑ i : Fin n, a i :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.subset_univ _) fun i _ _ ↦ ha i

private lemma nfgSvrg_partial_step_sq_le {n : ℕ} {L : ℝ} (γ : ℝ)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (s : ℕ) {k : ℕ} (hk : k ≤ n) :
    ‖nfgSvrgPoint g γ x₀ π s k - nfgSvrgRef g γ x₀ π s‖ ^ 2 ≤
      2 * γ ^ 2 * (k : ℝ) ^ 2 * ‖nfgSvrgApprox g γ x₀ π s‖ ^ 2 +
        2 * γ ^ 2 * L ^ 2 * (k : ℝ) *
          ∑ t : Fin n, ‖nfgSvrgPoint g γ x₀ π s t - nfgSvrgRef g γ x₀ π s‖ ^ 2 := by
  set ωs := nfgSvrgRef g γ x₀ π s
  set vs := nfgSvrgApprox g γ x₀ π s
  set d : H := ∑ j : Fin k, (g (π s (Fin.castLE hk j)) (nfgSvrgPoint g γ x₀ π s (j : ℕ)) -
    g (π s (Fin.castLE hk j)) ωs)
  have hdisp : nfgSvrgPoint g γ x₀ π s k - ωs = -(γ • ((k : ℝ) • vs + d)) := by
    rw [show nfgSvrgPoint g γ x₀ π s k - ωs =
        nfgSvrgPoint g γ x₀ π s k - nfgSvrgRef g γ x₀ π s from rfl,
      nfgSvrgPoint_sub_ref_eq g γ x₀ π s hk]
    congr 1
    simp only [nfgSvrgGradEst_def, nfgSvrgStepV_def, Finset.sum_add_distrib, Finset.sum_const,
      Finset.card_univ, Fintype.card_fin, Nat.cast_smul_eq_nsmul, add_comm]
    rfl
  have hnorm_disp : ‖nfgSvrgPoint g γ x₀ π s k - ωs‖ ^ 2 = γ ^ 2 * ‖(k : ℝ) • vs + d‖ ^ 2 := by
    rw [hdisp, norm_neg, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs]
  have htri : ‖(k : ℝ) • vs + d‖ ^ 2 ≤ 2 * ‖(k : ℝ) • vs‖ ^ 2 + 2 * ‖d‖ ^ 2 :=
    norm_add_sq_le_two_mul _ _
  have hvs : ‖(k : ℝ) • vs‖ ^ 2 = (k : ℝ) ^ 2 * ‖vs‖ ^ 2 := by
    rw [norm_smul, Real.norm_of_nonneg (Nat.cast_nonneg k), mul_pow]
  have hd_cs : ‖d‖ ^ 2 ≤ (k : ℝ) * ∑ j : Fin k,
      ‖g (π s (Fin.castLE hk j)) (nfgSvrgPoint g γ x₀ π s (j : ℕ)) -
        g (π s (Fin.castLE hk j)) ωs‖ ^ 2 :=
    norm_sum_fin_sq_le_mul_sum _
  have hd_lip : ∑ j : Fin k,
      ‖g (π s (Fin.castLE hk j)) (nfgSvrgPoint g γ x₀ π s (j : ℕ)) -
        g (π s (Fin.castLE hk j)) ωs‖ ^ 2 ≤
      L ^ 2 * ∑ t : Fin n, ‖nfgSvrgPoint g γ x₀ π s t - ωs‖ ^ 2 := by
    have hstep : ∑ j : Fin k,
        ‖g (π s (Fin.castLE hk j)) (nfgSvrgPoint g γ x₀ π s (j : ℕ)) -
          g (π s (Fin.castLE hk j)) ωs‖ ^ 2 ≤
        ∑ j : Fin k, L ^ 2 * ‖nfgSvrgPoint g γ x₀ π s (Fin.castLE hk j) - ωs‖ ^ 2 := by
      refine Finset.sum_le_sum fun j _ ↦ ?_
      have hl := (hsmooth (π s (Fin.castLE hk j))).lipschitz (nfgSvrgPoint g γ x₀ π s (j : ℕ)) ωs
      have hsq := pow_le_pow_left₀ (norm_nonneg _) hl 2
      simpa [mul_pow] using hsq
    refine hstep.trans ?_
    rw [← Finset.mul_sum]
    refine mul_le_mul_of_nonneg_left ?_ (sq_nonneg L)
    exact nfgSvrg_sum_castLE_le (fun t : Fin n ↦ ‖nfgSvrgPoint g γ x₀ π s t - ωs‖ ^ 2)
      (fun _ ↦ sq_nonneg _) hk
  have hd_bound : ‖d‖ ^ 2 ≤
      L ^ 2 * (k : ℝ) * ∑ t : Fin n, ‖nfgSvrgPoint g γ x₀ π s t - ωs‖ ^ 2 := by
    refine hd_cs.trans ?_
    calc
      (k : ℝ) * ∑ j : Fin k,
          ‖g (π s (Fin.castLE hk j)) (nfgSvrgPoint g γ x₀ π s (j : ℕ)) -
            g (π s (Fin.castLE hk j)) ωs‖ ^ 2 ≤
          (k : ℝ) * (L ^ 2 * ∑ t : Fin n, ‖nfgSvrgPoint g γ x₀ π s t - ωs‖ ^ 2) :=
        mul_le_mul_of_nonneg_left hd_lip (Nat.cast_nonneg k)
      _ = L ^ 2 * (k : ℝ) * ∑ t : Fin n, ‖nfgSvrgPoint g γ x₀ π s t - ωs‖ ^ 2 := by ring
  nlinarith [sq_nonneg γ]

/-- **Within-epoch and cross-epoch drift bounds:** when `0 < n`, `0 < L`, and
`0 < γ ≤ 1 / (2 * L * n)`, both `∑ t : Fin n, ‖x_s^t - ω_s‖^2 ≤ 4 γ^2 n^3 ‖v_s‖^2` and
`∑ t : Fin n, ‖ω_{s+1} - ω_s‖^2 ≤ 4 γ^2 n^3 ‖v_s‖^2`. -/
theorem nfgSvrg_epoch_drift_le {n : ℕ} (hn : 0 < n) {L γ : ℝ} (hL : 0 < L)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hγ0 : 0 < γ) (hγL : γ ≤ 1 / (2 * L * n)) (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) (s : ℕ) :
    (∑ t : Fin n, ‖nfgSvrgPoint g γ x₀ π s t - nfgSvrgRef g γ x₀ π s‖ ^ 2 ≤
        4 * γ ^ 2 * (n : ℝ) ^ 3 * ‖nfgSvrgApprox g γ x₀ π s‖ ^ 2) ∧
      (∑ _t : Fin n, ‖nfgSvrgRef g γ x₀ π (s + 1) - nfgSvrgRef g γ x₀ π s‖ ^ 2 ≤
        4 * γ ^ 2 * (n : ℝ) ^ 3 * ‖nfgSvrgApprox g γ x₀ π s‖ ^ 2) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set S_drift : ℝ := ∑ t : Fin n, ‖nfgSvrgPoint g γ x₀ π s t - nfgSvrgRef g γ x₀ π s‖ ^ 2
  set vs := nfgSvrgApprox g γ x₀ π s
  have hS_nn : 0 ≤ S_drift := Finset.sum_nonneg fun _ _ ↦ sq_nonneg _
  have hγLn : γ * L * n ≤ 1 / 2 := by
    have hmul := mul_le_mul_of_nonneg_right hγL (by positivity : 0 ≤ 2 * L * n)
    rw [one_div, inv_mul_cancel₀ (by positivity : (2 * L * (n : ℝ)) ≠ 0)] at hmul
    linarith [hmul]
  have h2γ2 : 2 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 ≤ 1 / 2 := by
    have hsq : (γ * L * n) ^ 2 ≤ (1 / 2 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hγLn 2
    linarith
  have hsum_step : S_drift ≤
      2 * γ ^ 2 * (n : ℝ) ^ 3 * ‖vs‖ ^ 2 + 2 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 * S_drift := by
    have hpt : ∀ t : Fin n,
        ‖nfgSvrgPoint g γ x₀ π s t - nfgSvrgRef g γ x₀ π s‖ ^ 2 ≤
          2 * γ ^ 2 * (n : ℝ) ^ 2 * ‖vs‖ ^ 2 + 2 * γ ^ 2 * L ^ 2 * (n : ℝ) * S_drift := by
      intro t
      have ht_le : (t : ℝ) ≤ (n : ℝ) := by exact_mod_cast t.isLt.le
      have h1 := nfgSvrg_partial_step_sq_le γ hsmooth π x₀ s (k := (t : ℕ)) t.isLt.le
      have h2 : (t : ℝ) ^ 2 ≤ (n : ℝ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) ht_le 2
      have h3 : 2 * γ ^ 2 * (t : ℝ) ^ 2 * ‖vs‖ ^ 2 ≤ 2 * γ ^ 2 * (n : ℝ) ^ 2 * ‖vs‖ ^ 2 := by
        gcongr
      have h4 : 2 * γ ^ 2 * L ^ 2 * (t : ℝ) * S_drift ≤
          2 * γ ^ 2 * L ^ 2 * (n : ℝ) * S_drift := by
        gcongr
      exact h1.trans (add_le_add h3 h4)
    calc
      S_drift ≤ ∑ _t : Fin n,
          (2 * γ ^ 2 * (n : ℝ) ^ 2 * ‖vs‖ ^ 2 + 2 * γ ^ 2 * L ^ 2 * (n : ℝ) * S_drift) :=
        Finset.sum_le_sum fun t _ ↦ hpt t
      _ = 2 * γ ^ 2 * (n : ℝ) ^ 3 * ‖vs‖ ^ 2 + 2 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 * S_drift := by
        simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
        ring
  have hdrift : S_drift ≤ 4 * γ ^ 2 * (n : ℝ) ^ 3 * ‖vs‖ ^ 2 := by
    have hmul : 2 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 * S_drift ≤ (1 / 2) * S_drift :=
      mul_le_mul_of_nonneg_right h2γ2 hS_nn
    linarith
  have hcross : ∑ _t : Fin n, ‖nfgSvrgRef g γ x₀ π (s + 1) - nfgSvrgRef g γ x₀ π s‖ ^ 2 ≤
      4 * γ ^ 2 * (n : ℝ) ^ 3 * ‖vs‖ ^ 2 := by
    have hfull := nfgSvrg_partial_step_sq_le γ hsmooth π x₀ s (k := n) le_rfl
    have hfull' : ‖nfgSvrgRef g γ x₀ π (s + 1) - nfgSvrgRef g γ x₀ π s‖ ^ 2 ≤
        2 * γ ^ 2 * (n : ℝ) ^ 2 * ‖vs‖ ^ 2 + 2 * γ ^ 2 * L ^ 2 * (n : ℝ) * S_drift := by
      simpa [nfgSvrgRef_succ] using hfull
    have hmul := mul_le_mul_of_nonneg_left hfull' hn_pos.le
    have hsum_eq : ∑ _t : Fin n, ‖nfgSvrgRef g γ x₀ π (s + 1) - nfgSvrgRef g γ x₀ π s‖ ^ 2 =
        (n : ℝ) * ‖nfgSvrgRef g γ x₀ π (s + 1) - nfgSvrgRef g γ x₀ π s‖ ^ 2 := by
      simp [Finset.sum_const, nsmul_eq_mul]
    rw [hsum_eq]
    have hbound : (n : ℝ) * (2 * γ ^ 2 * (n : ℝ) ^ 2 * ‖vs‖ ^ 2 +
          2 * γ ^ 2 * L ^ 2 * (n : ℝ) * S_drift) =
        2 * γ ^ 2 * (n : ℝ) ^ 3 * ‖vs‖ ^ 2 + (2 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2) * S_drift := by
      ring
    have hS2 : (2 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2) * S_drift ≤
        (1 / 2) * (4 * γ ^ 2 * (n : ℝ) ^ 3 * ‖vs‖ ^ 2) :=
      mul_le_mul h2γ2 hdrift hS_nn (by norm_num)
    linarith
  exact ⟨hdrift, hcross⟩

/-- **Full-gradient approximation error bound for `s ≥ 1`:**
`‖∇F(ω_s) - v_s‖^2 ≤ 16 γ^2 L^2 n^2 ‖v_{s-1}‖^2`. -/
theorem nfgSvrg_approx_err_le {n : ℕ} (hn : 0 < n) {L γ : ℝ} (hL : 0 < L)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hγ0 : 0 < γ) (hγL : γ ≤ 1 / (2 * L * n)) (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H)
    {s : ℕ} (hs : 1 ≤ s) :
    ‖TauCeti.finiteSumGrad g (nfgSvrgRef g γ x₀ π s) - nfgSvrgApprox g γ x₀ π s‖ ^ 2 ≤
      16 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 * ‖nfgSvrgApprox g γ x₀ π (s - 1)‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le' hs
  simp only [Nat.add_sub_cancel]
  set ωnext := nfgSvrgRef g γ x₀ π (m + 1)
  set ωm := nfgSvrgRef g γ x₀ π m
  set diff : H := ∑ t : Fin n, (g (π m t) ωnext - g (π m t) (nfgSvrgPoint g γ x₀ π m t))
  have hsub : TauCeti.finiteSumGrad g ωnext - nfgSvrgApprox g γ x₀ π (m + 1) =
      (n : ℝ)⁻¹ • diff := by
    rw [TauCeti.finiteSumGrad_def, nfgSvrgApprox_succ_eq_avg hn, ← Equiv.sum_comp (π m)
      (fun i ↦ g i ωnext), ← smul_sub, ← Finset.sum_sub_distrib]
  have hcs : ‖diff‖ ^ 2 ≤
      (n : ℝ) * ∑ t : Fin n, ‖g (π m t) ωnext - g (π m t) (nfgSvrgPoint g γ x₀ π m t)‖ ^ 2 :=
    norm_sum_fin_sq_le_mul_sum _
  have hlip : ∑ t : Fin n, ‖g (π m t) ωnext - g (π m t) (nfgSvrgPoint g γ x₀ π m t)‖ ^ 2 ≤
      L ^ 2 * ∑ t : Fin n, ‖ωnext - nfgSvrgPoint g γ x₀ π m t‖ ^ 2 := by
    rw [Finset.mul_sum]
    refine Finset.sum_le_sum fun t _ ↦ ?_
    have hl := (hsmooth (π m t)).lipschitz ωnext (nfgSvrgPoint g γ x₀ π m t)
    have hsq := pow_le_pow_left₀ (norm_nonneg _) hl 2
    simpa [mul_pow] using hsq
  have hsplit : ∑ t : Fin n, ‖ωnext - nfgSvrgPoint g γ x₀ π m t‖ ^ 2 ≤
      2 * ∑ _t : Fin n, ‖ωnext - ωm‖ ^ 2 +
        2 * ∑ t : Fin n, ‖nfgSvrgPoint g γ x₀ π m t - ωm‖ ^ 2 := by
    have hpt : ∀ t : Fin n, ‖ωnext - nfgSvrgPoint g γ x₀ π m t‖ ^ 2 ≤
        2 * ‖ωnext - ωm‖ ^ 2 + 2 * ‖nfgSvrgPoint g γ x₀ π m t - ωm‖ ^ 2 := fun t ↦ by
      rw [show ωnext - nfgSvrgPoint g γ x₀ π m t =
          (ωnext - ωm) - (nfgSvrgPoint g γ x₀ π m t - ωm) by abel]
      exact norm_sub_sq_le_two_mul _ _
    calc
      ∑ t : Fin n, ‖ωnext - nfgSvrgPoint g γ x₀ π m t‖ ^ 2 ≤
          ∑ t : Fin n, (2 * ‖ωnext - ωm‖ ^ 2 + 2 * ‖nfgSvrgPoint g γ x₀ π m t - ωm‖ ^ 2) :=
        Finset.sum_le_sum fun t _ ↦ hpt t
      _ = 2 * ∑ _t : Fin n, ‖ωnext - ωm‖ ^ 2 +
          2 * ∑ t : Fin n, ‖nfgSvrgPoint g γ x₀ π m t - ωm‖ ^ 2 := by
        simp only [Finset.sum_add_distrib, ← Finset.mul_sum]
  obtain ⟨hdrift, hcross⟩ := nfgSvrg_epoch_drift_le hn hL hsmooth hγ0 hγL π x₀ m
  have hnorm_sub : ‖TauCeti.finiteSumGrad g ωnext - nfgSvrgApprox g γ x₀ π (m + 1)‖ ^ 2 =
      (n : ℝ)⁻¹ ^ 2 * ‖diff‖ ^ 2 := by
    rw [hsub, norm_smul, Real.norm_of_nonneg (inv_nonneg.2 hn_pos.le), mul_pow]
  have hsum_pts : ∑ t : Fin n, ‖ωnext - nfgSvrgPoint g γ x₀ π m t‖ ^ 2 ≤
      16 * γ ^ 2 * (n : ℝ) ^ 3 * ‖nfgSvrgApprox g γ x₀ π m‖ ^ 2 := by
    linarith
  have h1 : ‖TauCeti.finiteSumGrad g ωnext - nfgSvrgApprox g γ x₀ π (m + 1)‖ ^ 2 ≤
      (n : ℝ)⁻¹ ^ 2 * ((n : ℝ) * (L ^ 2 * (16 * γ ^ 2 * (n : ℝ) ^ 3 *
        ‖nfgSvrgApprox g γ x₀ π m‖ ^ 2))) := by
    rw [hnorm_sub]
    gcongr
    exact hcs.trans (mul_le_mul_of_nonneg_left (hlip.trans (mul_le_mul_of_nonneg_left hsum_pts
      (sq_nonneg L))) hn_pos.le)
  refine h1.trans_eq ?_
  field_simp [hn_pos.ne']

/-- **Two-epoch gradient-estimation error bound:** for `0 < n`, `0 < L`,
`0 < γ ≤ 1 / (2 * L * n)`, and `1 ≤ s`,
`‖∇F(ω_s) - n⁻¹ ∑_t v_s^t‖^2 ≤ 8 γ^2 L^2 n^2 ‖v_s‖^2 + 32 γ^2 L^2 n^2 ‖v_{s-1}‖^2`. -/
theorem nfgSvrg_grad_err_le_step {n : ℕ} (hn : 0 < n) {L γ : ℝ} (hL : 0 < L)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hγ0 : 0 < γ) (hγL : γ ≤ 1 / (2 * L * n)) (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H)
    {s : ℕ} (hs : 1 ≤ s) :
    ‖TauCeti.finiteSumGrad g (nfgSvrgRef g γ x₀ π s) -
        (n : ℝ)⁻¹ • ∑ t : Fin n, nfgSvrgGradEst g γ x₀ π s t‖ ^ 2 ≤
      8 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 * ‖nfgSvrgApprox g γ x₀ π s‖ ^ 2 +
        32 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 * ‖nfgSvrgApprox g γ x₀ π (s - 1)‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have h2 := nfgSvrg_grad_avg_err_le hn hsmooth γ π x₀ s
  have happrox := nfgSvrg_approx_err_le hn hL hsmooth hγ0 hγL π x₀ hs
  obtain ⟨hdrift, _⟩ := nfgSvrg_epoch_drift_le hn hL hsmooth hγ0 hγL π x₀ s
  have hterm2 : (2 * L ^ 2 / n) *
      ∑ t : Fin n, ‖nfgSvrgPoint g γ x₀ π s t - nfgSvrgRef g γ x₀ π s‖ ^ 2 ≤
      8 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 * ‖nfgSvrgApprox g γ x₀ π s‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hdrift (by positivity : 0 ≤ 2 * L ^ 2 / (n : ℝ))
    refine hmul.trans_eq ?_
    field_simp [hn_pos.ne']
    ring
  linarith

/-- **One-epoch potential descent inequality:** for `0 < n`, `0 < L`, `0 < γ ≤ 1 / (2 * L * n)`,
`1 ≤ s`, and any reference scalar `cStar : ℝ`,
`F(ω_{s+1}) - cStar + (γ n / 4) ‖∇F(ω_s)‖^2` is bounded above by
`F(ω_s) - cStar - (γ n / 8)(1 - 32 γ^2 L^2 n^2) ‖v_s‖^2 + γ n (24 γ^2 L^2 n^2) ‖v_{s-1}‖^2`. -/
theorem nfgSvrg_epoch_potential_ineq {n : ℕ} (hn : 0 < n) {L γ : ℝ} (hL : 0 < L)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hγ0 : 0 < γ) (hγL : γ ≤ 1 / (2 * L * n)) (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H)
    (cStar : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    TauCeti.finiteSumObj f (nfgSvrgRef g γ x₀ π (s + 1)) - cStar +
        (γ * n / 4) * ‖TauCeti.finiteSumGrad g (nfgSvrgRef g γ x₀ π s)‖ ^ 2 ≤
      TauCeti.finiteSumObj f (nfgSvrgRef g γ x₀ π s) - cStar -
        (γ * n / 8) * (1 - 32 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2) *
          ‖nfgSvrgApprox g γ x₀ π s‖ ^ 2 +
        γ * n * (24 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2) * ‖nfgSvrgApprox g γ x₀ π (s - 1)‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hγL1 : γ ≤ 1 / (L * n) := hγL.trans (by
    rw [one_div, one_div]
    exact inv_anti₀ (mul_pos hL hn_pos) (by nlinarith [mul_pos hL hn_pos]))
  have h1 := nfgSvrg_one_epoch_descent hn hL hsmooth hγ0 hγL1 π x₀ s
  have h3 := nfgSvrg_grad_err_le_step hn hL hsmooth hγ0 hγL π x₀ hs
  have ha := nfgSvrg_approx_err_le hn hL hsmooth hγ0 hγL π x₀ hs
  set Gω := TauCeti.finiteSumGrad g (nfgSvrgRef g γ x₀ π s)
  set vs := nfgSvrgApprox g γ x₀ π s
  have hvs : ‖vs‖ ^ 2 ≤ 2 * ‖vs - Gω‖ ^ 2 + 2 * ‖Gω‖ ^ 2 := by
    simpa [sub_add_cancel] using norm_add_sq_le_two_mul (vs - Gω) Gω
  rw [norm_sub_rev vs Gω] at hvs
  have hgn_nn : 0 ≤ γ * n / 8 := by positivity
  have hgn_nn2 : 0 ≤ γ * n / 2 := by positivity
  have hgn_nn4 : 0 ≤ γ * n / 4 := by positivity
  have hcomb1 : TauCeti.finiteSumObj f (nfgSvrgRef g γ x₀ π (s + 1)) ≤
      TauCeti.finiteSumObj f (nfgSvrgRef g γ x₀ π s) - (γ * n / 2) * ‖Gω‖ ^ 2 +
        (γ * n / 2) * (8 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 * ‖vs‖ ^ 2 +
          32 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 * ‖nfgSvrgApprox g γ x₀ π (s - 1)‖ ^ 2) := by
    linarith [mul_le_mul_of_nonneg_left h3 hgn_nn2]
  have hcomb2 : (γ * n / 8) * ‖vs‖ ^ 2 ≤
      (γ * n / 4) * (16 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 * ‖nfgSvrgApprox g γ x₀ π (s - 1)‖ ^ 2) +
        (γ * n / 4) * ‖Gω‖ ^ 2 := by
    have hmul := mul_le_mul_of_nonneg_left hvs hgn_nn
    have ha_mul := mul_le_mul_of_nonneg_left ha hgn_nn4
    linarith
  have halg : (γ * n / 2) * (8 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 * ‖vs‖ ^ 2 +
        32 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 * ‖nfgSvrgApprox g γ x₀ π (s - 1)‖ ^ 2) -
      (γ * n / 8) * ‖vs‖ ^ 2 +
      (γ * n / 4) * (16 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 * ‖nfgSvrgApprox g γ x₀ π (s - 1)‖ ^ 2) =
      -((γ * n / 8) * (1 - 32 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2) * ‖vs‖ ^ 2) +
        γ * n * (20 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2) * ‖nfgSvrgApprox g γ x₀ π (s - 1)‖ ^ 2 := by
    ring
  have h20 : γ * n * (20 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2) * ‖nfgSvrgApprox g γ x₀ π (s - 1)‖ ^ 2 ≤
      γ * n * (24 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2) * ‖nfgSvrgApprox g γ x₀ π (s - 1)‖ ^ 2 := by
    gcongr
    norm_num
  linarith

/-- **Shifted non-convex Lyapunov descent:** under `γ ≤ 1 / (20 * L * n)`, for `1 ≤ s` and any
`cStar : ℝ`,
`Δ_s + (γ n / 4) ‖∇F(ω_s)‖^2 ≤ Δ_{s-1}` where
`Δ_s = F(ω_{s+1}) - cStar + (1 / 10) γ n ‖v_s‖^2`. -/
theorem nfgSvrg_lyapunov_nonconvex {n : ℕ} (hn : 0 < n) {L γ : ℝ} (hL : 0 < L)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hγ0 : 0 < γ) (hγL : γ ≤ 1 / (20 * L * n)) (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H)
    (cStar : ℝ) {s : ℕ} (hs : 1 ≤ s) :
    (TauCeti.finiteSumObj f (nfgSvrgRef g γ x₀ π (s + 1)) - cStar +
        (1 / 10) * γ * n * ‖nfgSvrgApprox g γ x₀ π s‖ ^ 2) +
        (γ * n / 4) * ‖TauCeti.finiteSumGrad g (nfgSvrgRef g γ x₀ π s)‖ ^ 2 ≤
      TauCeti.finiteSumObj f (nfgSvrgRef g γ x₀ π s) - cStar +
        (1 / 10) * γ * n * ‖nfgSvrgApprox g γ x₀ π (s - 1)‖ ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hγL2 : γ ≤ 1 / (2 * L * n) := hγL.trans (by
    rw [one_div, one_div]
    exact inv_anti₀ (mul_pos (by positivity : 0 < 2 * L) hn_pos) (by nlinarith [mul_pos hL hn_pos]))
  have hpot := nfgSvrg_epoch_potential_ineq hn hL hsmooth hγ0 hγL2 π x₀ cStar hs
  have hγLn : γ * L * n ≤ 1 / 20 := by
    have hmul := mul_le_mul_of_nonneg_right hγL (by positivity : 0 ≤ 20 * L * n)
    rw [one_div, inv_mul_cancel₀ (by positivity : (20 * L * (n : ℝ)) ≠ 0)] at hmul
    linarith [hmul]
  have hsq : γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 ≤ 1 / 400 := by
    have h1 : (γ * L * n) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 :=
      pow_le_pow_left₀ (by positivity) hγLn 2
    linarith
  have hc1 : (1 / 10 : ℝ) * γ * n ≤ (γ * n / 8) * (1 - 32 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2) := by
    have hlin : (1 / 10 : ℝ) ≤ (1 / 8 : ℝ) * (1 - 32 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2) := by
      linarith
    have hmul := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ γ * (n : ℝ))
    linarith
  have hc2 : γ * n * (24 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2) ≤ (1 / 10 : ℝ) * γ * n := by
    have hlin : 24 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 ≤ (1 / 10 : ℝ) := by linarith
    have hmul := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ γ * (n : ℝ))
    linarith
  have hvs1 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖nfgSvrgApprox g γ x₀ π s‖)
  have hvs0 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg ‖nfgSvrgApprox g γ x₀ π (s - 1)‖)
  linarith

end ConvergenceLemmas

/-! ### Main convergence and oracle complexity theorems -/

section MainTheorems

variable {H : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]

/-- **Non-convex average squared gradient bound:** for `0 < n`, `0 < L`, `L`-smooth components,
lower-bounded finite-sum objective `F`, stepsize `0 < γ ≤ 1 / (20 * L * n)`, and `1 ≤ S`,
`(S : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 S, ‖∇F(ω_s)‖^2 ≤ 4 * (F(x₀) - inf F) / (γ * n * S)`. -/
theorem nfgSvrg_nonconvex_avg_grad_sq_le {n : ℕ} (hn : 0 < n) {L γ : ℝ} (hL : 0 < L)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hbdd : BddBelow (Set.range (TauCeti.finiteSumObj f)))
    (hγ0 : 0 < γ) (hγL : γ ≤ 1 / (20 * L * n)) (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H)
    {S : ℕ} (hS : 1 ≤ S) :
    (S : ℝ)⁻¹ *
        ∑ s ∈ Finset.Icc 1 S, ‖TauCeti.finiteSumGrad g (nfgSvrgRef g γ x₀ π s)‖ ^ 2 ≤
      4 * (TauCeti.finiteSumObj f x₀ - sInf (Set.range (TauCeti.finiteSumObj f))) /
        (γ * n * S) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.2 (by omega)
  set F := TauCeti.finiteSumObj f
  set fStar : ℝ := sInf (Set.range F)
  set Δ : ℕ → ℝ := fun s ↦
    F (nfgSvrgRef g γ x₀ π (s + 1)) - fStar +
      (1 / 10) * γ * n * ‖nfgSvrgApprox g γ x₀ π s‖ ^ 2
  set a : ℕ → ℝ := fun s ↦ ‖TauCeti.finiteSumGrad g (nfgSvrgRef g γ x₀ π s)‖ ^ 2
  have hc : 0 < γ * n / 4 := by positivity
  have hstep : ∀ s ≥ 1, Δ s + (γ * n / 4) * a s ≤ Δ (s - 1) := by
    intro s hs
    have hlyap := nfgSvrg_lyapunov_nonconvex hn hL hsmooth hγ0 hγL π x₀ fStar hs
    have hidx : s - 1 + 1 = s := Nat.sub_add_cancel hs
    simpa only [Δ, a, hidx] using hlyap
  have hΔS : 0 ≤ Δ S := by
    have hinf : fStar ≤ F (nfgSvrgRef g γ x₀ π (S + 1)) :=
      csInf_le hbdd (Set.mem_range_self _)
    have hnorm_nn : 0 ≤ (1 / 10 : ℝ) * γ * n * ‖nfgSvrgApprox g γ x₀ π S‖ ^ 2 := by positivity
    dsimp only [Δ]
    linarith
  have hΔ0 : Δ 0 = F x₀ - fStar := by
    dsimp only [Δ]
    rw [nfgSvrgRef_one, nfgSvrgApprox_zero]
    simp
  have hbound := avg_sq_le_of_lyapunov_descent hc hstep hS hΔS
  rw [hΔ0] at hbound
  refine hbound.trans_eq ?_
  field_simp [hγ0.ne', hn_pos.ne', hS_pos.ne']

/-- **Non-convex oracle complexity:** with stepsize `γ = 1 / (20 * L * n)` and accuracy `0 < ε`,
there exists `1 ≤ S` achieving average squared gradient norm `≤ ε^2` in at most
`4 * n + 160 * n * L * (F(x₀) - inf F) / ε^2` component-gradient oracle calls. -/
theorem nfgSvrg_nonconvex_complexity {n : ℕ} (hn : 0 < n) {L : ℝ} (hL : 0 < L)
    {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hbdd : BddBelow (Set.range (TauCeti.finiteSumObj f)))
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℕ, 1 ≤ S ∧
      (S : ℝ)⁻¹ * ∑ s ∈ Finset.Icc 1 S,
          ‖TauCeti.finiteSumGrad g (nfgSvrgRef g (1 / (20 * L * n)) x₀ π s)‖ ^ 2 ≤ ε ^ 2 ∧
      (nfgSvrgOracleCalls n S : ℝ) ≤
        4 * n + 160 * n * L *
          (TauCeti.finiteSumObj f x₀ - sInf (Set.range (TauCeti.finiteSumObj f))) / ε ^ 2 := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set γ : ℝ := 1 / (20 * L * n)
  set F := TauCeti.finiteSumObj f
  set fStar : ℝ := sInf (Set.range F)
  set Δ₀ : ℝ := F x₀ - fStar
  have hΔ₀_nn : 0 ≤ Δ₀ := sub_nonneg.2 (csInf_le hbdd (Set.mem_range_self x₀))
  have hγ0 : 0 < γ := by positivity
  set X : ℝ := 80 * L * Δ₀ / ε ^ 2
  have hX_nn : 0 ≤ X := by positivity
  set S : ℕ := max 1 (Nat.ceil X)
  have hS1 : 1 ≤ S := le_max_left _ _
  have hS_pos : (0 : ℝ) < S := Nat.cast_pos.2 (by omega)
  have havg0 := nfgSvrg_nonconvex_avg_grad_sq_le hn hL hsmooth hbdd hγ0 le_rfl π x₀ hS1
  set c : ℝ := γ * n / 4
  have hc : 0 < c := by positivity
  have hX_eq : Δ₀ / (c * ε ^ 2) = X := by
    simp only [c, γ, X]
    field_simp [hL.ne', hn_pos.ne', hε.ne']
    ring
  have hceil_le : Nat.ceil (Δ₀ / (c * ε ^ 2)) ≤ S := by
    rw [hX_eq]
    exact le_max_right _ _
  have hdiv : 4 * Δ₀ / (γ * n * S) ≤ ε ^ 2 := by
    have h1 := div_le_sq_of_ceil_le hc hε hS1 hceil_le
    refine h1.trans_eq' ?_
    simp only [c]
    field_simp [hγ0.ne', hn_pos.ne', hS_pos.ne']
  have hS_le : (S : ℝ) ≤ X + 1 := by
    have hceil_lt : (Nat.ceil X : ℝ) < X + 1 := Nat.ceil_lt_add_one hX_nn
    have h1_le : (1 : ℝ) ≤ X + 1 := by linarith
    have hmax : (S : ℝ) = max (1 : ℝ) (Nat.ceil X : ℝ) := by
      simp [S, Nat.cast_max]
    rw [hmax]
    exact max_le h1_le hceil_lt.le
  have horacle : (nfgSvrgOracleCalls n S : ℝ) ≤ 4 * n + 160 * n * L * Δ₀ / ε ^ 2 := by
    rw [nfgSvrgOracleCalls_def]
    push_cast
    have hmul := mul_le_mul_of_nonneg_left (by linarith [hS_le] : (S : ℝ) + 1 ≤ X + 2)
      (by positivity : 0 ≤ 2 * (n : ℝ))
    refine hmul.trans_eq ?_
    simp only [X]
    ring
  exact ⟨S, hS1, havg0.trans hdiv, horacle⟩

/-- **Strongly convex linear convergence:** for `0 < n`, `0 < L`, `0 < μ`, `L`-smooth and
`μ`-strongly convex components, global minimizer `xStar`, and `0 < γ ≤ 1 / (20 * L * n)`, for
every `S : ℕ`:
`F(ω_{S+1}) - F(xStar) ≤ (1 - γ * μ * n / 2) ^ S * (F(x₀) - F(xStar))`. -/
theorem nfgSvrg_stronglyConvex_subopt_le {n : ℕ} (hn : 0 < n) {L μ γ : ℝ} (hL : 0 < L)
    (hμ : 0 < μ) {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hstrong : ∀ i : Fin n, StrongConvexOn Set.univ μ (f i))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) Set.univ xStar)
    (hγ0 : 0 < γ) (hγL : γ ≤ 1 / (20 * L * n)) (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H)
    (S : ℕ) :
    TauCeti.finiteSumObj f (nfgSvrgRef g γ x₀ π (S + 1)) - TauCeti.finiteSumObj f xStar ≤
      (1 - γ * μ * n / 2) ^ S * (TauCeti.finiteSumObj f x₀ - TauCeti.finiteSumObj f xStar) := by
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · have h1 : nfgSvrgRef g γ x₀ π (S + 1) = xStar := Subsingleton.elim _ _
    have h0 : x₀ = xStar := Subsingleton.elim _ _
    rw [h1, h0]
    simp
  · have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
    have hFsmooth := TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth
    have hFstrong := strongConvexOn_finiteSumObj hn hstrong
    have hμL : μ ≤ L := hFstrong.le_of_hasLipschitzGrad hFsmooth
    have hpl := isPolyakLojasiewicz_of_strongConvexOn hμ hFstrong hFsmooth.hasFDerivAt hxStar
    have hγLn : γ * L * n ≤ 1 / 20 := by
      have hmul := mul_le_mul_of_nonneg_right hγL (by positivity : 0 ≤ 20 * L * n)
      rw [one_div, inv_mul_cancel₀ (by positivity : (20 * L * (n : ℝ)) ≠ 0)] at hmul
      linarith [hmul]
    have hγμn : γ * μ * n / 2 ≤ 1 / 40 := by
      have h1 : γ * μ * n ≤ γ * L * n := by gcongr
      linarith
    have h1ρ_nn : 0 ≤ 1 - γ * μ * n / 2 := by linarith
    have hγL2 : γ ≤ 1 / (2 * L * n) := hγL.trans (by
      rw [one_div, one_div]
      exact inv_anti₀ (mul_pos (by positivity : 0 < 2 * L) hn_pos)
        (by nlinarith [mul_pos hL hn_pos]))
    have hsq : γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 ≤ 1 / 400 := by
      have h1 : (γ * L * n) ^ 2 ≤ (1 / 20 : ℝ) ^ 2 :=
        pow_le_pow_left₀ (by positivity) hγLn 2
      linarith
    set F := TauCeti.finiteSumObj f
    set Δ : ℕ → ℝ := fun s ↦
      F (nfgSvrgRef g γ x₀ π (s + 1)) - F xStar +
        (1 / 10) * γ * n * ‖nfgSvrgApprox g γ x₀ π s‖ ^ 2
    have hstep : ∀ k : ℕ, Δ (k + 1) ≤ (1 - γ * μ * n / 2) * Δ k := by
      intro k
      have hpot := nfgSvrg_epoch_potential_ineq hn hL hsmooth hγ0 hγL2 π x₀ (F xStar)
        (s := k + 1) (by omega)
      simp only [Nat.add_sub_cancel] at hpot
      have hpl_k := hpl.two_mul_sub_le_norm_sq (nfgSvrgRef g γ x₀ π (k + 1))
      have hpl_scaled : (γ * μ * n / 2) * (F (nfgSvrgRef g γ x₀ π (k + 1)) - F xStar) ≤
          (γ * n / 4) * ‖TauCeti.finiteSumGrad g (nfgSvrgRef g γ x₀ π (k + 1))‖ ^ 2 := by
        have hmul := mul_le_mul_of_nonneg_left hpl_k (by positivity : 0 ≤ γ * n / 4)
        refine hmul.trans_eq' ?_
        ring
      have hc1 : (1 / 10 : ℝ) * γ * n ≤ (γ * n / 8) * (1 - 32 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2) := by
        have hlin : (1 / 10 : ℝ) ≤ (1 / 8 : ℝ) * (1 - 32 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2) := by
          linarith
        have hmul := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ γ * (n : ℝ))
        linarith
      have hc2 : γ * n * (24 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2) ≤
          (1 - γ * μ * n / 2) * ((1 / 10 : ℝ) * γ * n) := by
        have hlin : 24 * γ ^ 2 * L ^ 2 * (n : ℝ) ^ 2 ≤ (1 - γ * μ * n / 2) * (1 / 10 : ℝ) := by
          linarith
        have hmul := mul_le_mul_of_nonneg_left hlin (by positivity : 0 ≤ γ * (n : ℝ))
        linarith
      have hvs1 := mul_le_mul_of_nonneg_right hc1 (sq_nonneg ‖nfgSvrgApprox g γ x₀ π (k + 1)‖)
      have hvs0 := mul_le_mul_of_nonneg_right hc2 (sq_nonneg ‖nfgSvrgApprox g γ x₀ π k‖)
      have hsub_eq : F (nfgSvrgRef g γ x₀ π (k + 1)) - F xStar -
            (γ * μ * n / 2) * (F (nfgSvrgRef g γ x₀ π (k + 1)) - F xStar) =
          (1 - γ * μ * n / 2) * (F (nfgSvrgRef g γ x₀ π (k + 1)) - F xStar) := by
        ring
      dsimp only [Δ]
      linarith
    have hrec : Δ S ≤ (1 - γ * μ * n / 2) ^ S * Δ 0 := by
      induction S with
      | zero => simp
      | succ m ih =>
        calc
          Δ (m + 1) ≤ (1 - γ * μ * n / 2) * Δ m := hstep m
          _ ≤ (1 - γ * μ * n / 2) * ((1 - γ * μ * n / 2) ^ m * Δ 0) :=
            mul_le_mul_of_nonneg_left ih h1ρ_nn
          _ = (1 - γ * μ * n / 2) ^ (m + 1) * Δ 0 := by ring
    have hΔ0 : Δ 0 = F x₀ - F xStar := by
      dsimp only [Δ]
      rw [nfgSvrgRef_one, nfgSvrgApprox_zero]
      simp
    have hF_le : F (nfgSvrgRef g γ x₀ π (S + 1)) - F xStar ≤ Δ S := by
      have hnn : 0 ≤ (1 / 10 : ℝ) * γ * n * ‖nfgSvrgApprox g γ x₀ π S‖ ^ 2 := by positivity
      dsimp only [Δ]
      linarith
    rw [hΔ0] at hrec
    exact hF_le.trans hrec

/-- **Strongly convex oracle complexity:** with stepsize `γ = 1 / (20 * L * n)` and accuracy
`0 < ε`, there exists `S : ℕ` achieving `F(ω_{S+1}) - F(xStar) ≤ ε` in at most
`4 * n + 80 * (n * L / μ) * log(max 1 ((F(x₀) - F(xStar)) / ε))` oracle calls. -/
theorem nfgSvrg_stronglyConvex_complexity {n : ℕ} (hn : 0 < n) {L μ : ℝ} (hL : 0 < L)
    (hμ : 0 < μ) {f : Fin n → H → ℝ} {g : Fin n → H → H}
    (hsmooth : ∀ i : Fin n, TauCeti.HasLipschitzGrad L (f i) (g i))
    (hstrong : ∀ i : Fin n, StrongConvexOn Set.univ μ (f i))
    {xStar : H} (hxStar : IsMinOn (TauCeti.finiteSumObj f) Set.univ xStar)
    (π : ℕ → Equiv.Perm (Fin n)) (x₀ : H) {ε : ℝ} (hε : 0 < ε) :
    ∃ S : ℕ,
      TauCeti.finiteSumObj f (nfgSvrgRef g (1 / (20 * L * n)) x₀ π (S + 1)) -
          TauCeti.finiteSumObj f xStar ≤ ε ∧
      (nfgSvrgOracleCalls n S : ℝ) ≤
        4 * n + 80 * (n * L / μ) *
          Real.log (max 1 ((TauCeti.finiteSumObj f x₀ - TauCeti.finiteSumObj f xStar) / ε)) := by
  have hn_pos : (0 : ℝ) < n := Nat.cast_pos.2 hn
  set F := TauCeti.finiteSumObj f
  set γ : ℝ := 1 / (20 * L * n)
  set Δ₀ : ℝ := F x₀ - F xStar
  have hΔ₀_nn : 0 ≤ Δ₀ := sub_nonneg.2 (hxStar (mem_univ x₀))
  set B : ℝ := Real.log (max 1 (Δ₀ / ε))
  have hB_nn : 0 ≤ B := Real.log_nonneg (le_max_left _ _)
  set X : ℝ := 40 * (L / μ) * B
  have hX_nn : 0 ≤ X := by positivity
  set S : ℕ := Nat.ceil X
  have horacle : (nfgSvrgOracleCalls n S : ℝ) ≤ 4 * n + 80 * (n * L / μ) * B := by
    rw [nfgSvrgOracleCalls_def]
    push_cast
    have hceil_lt : (S : ℝ) < X + 1 := Nat.ceil_lt_add_one hX_nn
    have hmul := mul_le_mul_of_nonneg_left (by linarith : (S : ℝ) + 1 ≤ X + 2)
      (by positivity : 0 ≤ 2 * (n : ℝ))
    refine hmul.trans_eq ?_
    simp only [X]
    ring
  refine ⟨S, ?_, horacle⟩
  rcases subsingleton_or_nontrivial H with hsub | hnt
  · have h1 : nfgSvrgRef g γ x₀ π (S + 1) = xStar := Subsingleton.elim _ _
    rw [h1, sub_self]
    exact hε.le
  · have hFsmooth := TauCeti.hasLipschitzGrad_finiteSumObj hn hsmooth
    have hFstrong := strongConvexOn_finiteSumObj hn hstrong
    have hμL : μ ≤ L := hFstrong.le_of_hasLipschitzGrad hFsmooth
    set ρ : ℝ := γ * μ * n / 2
    have hρ_eq : ρ = μ / (40 * L) := by
      simp only [ρ, γ]
      field_simp [hL.ne', hn_pos.ne']
      ring
    have hρ0 : 0 < ρ := by rw [hρ_eq]; positivity
    have hρ1 : ρ < 1 := by
      rw [hρ_eq, div_lt_one (by positivity : 0 < 40 * L)]
      linarith
    have hS_ceil : Nat.ceil (B / ρ) ≤ S := by
      have hdiv_eq : B / ρ = X := by
        rw [hρ_eq]
        simp only [X]
        field_simp [hL.ne', hμ.ne']
      rw [hdiv_eq]
    have hrate := linear_rate_pow_le_eps hρ0 hρ1 hΔ₀_nn hε hS_ceil
    have hsubopt := nfgSvrg_stronglyConvex_subopt_le hn hL hμ hsmooth hstrong hxStar
      (by positivity : 0 < γ) le_rfl π x₀ S
    exact hsubopt.trans hrate

end MainTheorems

/-! ### Non-vacuity witness on `ℝ` -/

section NonVacuityWitness

private lemma unitQuad_smooth_strong (c : ℝ) :
    TauCeti.HasLipschitzGrad 1 (fun x : ℝ ↦ (x - c) ^ 2 / 2) (fun x : ℝ ↦ x - c) ∧
      StrongConvexOn Set.univ 1 (fun x : ℝ ↦ (x - c) ^ 2 / 2) := by
  refine ⟨⟨zero_le_one, fun x ↦ ?_, fun x y ↦ ?_⟩, ⟨convex_univ, fun x _ y _ a b ha hb hab ↦ ?_⟩⟩
  · have hd : HasDerivAt (fun u : ℝ ↦ (u - c) ^ 2 / 2) (x - c) x := by
      have h0 : HasDerivAt (fun u : ℝ ↦ u - c) 1 x := (hasDerivAt_id x).sub_const c
      convert (h0.mul h0).div_const 2 using 1
      · ext u; simp [sq]
      · ring
    refine hd.hasFDerivAt.congr_fderiv ?_
    apply ContinuousLinearMap.ext; intro v; simp; ring
  · rw [show (x - c) - (y - c) = x - y by ring, one_mul]
  · simp only [smul_eq_mul, Real.norm_eq_abs, sq_abs]
    have hdiff : a * ((x - c) ^ 2 / 2) + b * ((y - c) ^ 2 / 2) - (a * x + b * y - c) ^ 2 / 2 =
        1 / 2 * a * b * (x - y) ^ 2 := by
      rw [show a = 1 - b by linarith]
      ring
    linarith

/-- **Non-vacuity intended-domain witness:** with `n = 2`, `H = ℝ`, `f₀(x) = (x - 1)^2 / 2`,
`f₁(x) = (x + 1)^2 / 2`, `L = 1`, `μ = 1`, `xStar = 0`, `x₀ = 2`, and `γ = 1 / 40`, all
non-convex and strongly convex assumptions hold simultaneously with `F(x₀) - F(xStar) = 2 > 0`,
explicit linear contraction `(39 / 40) ^ S * 2`, and sharpness of the exponent `S` at `S = 0`. -/
theorem nfgSvrg_nondegenerate_witness (π : ℕ → Equiv.Perm (Fin 2)) :
    ∃ (f : Fin 2 → ℝ → ℝ) (g : Fin 2 → ℝ → ℝ) (x₀ xStar : ℝ),
      (∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (f i) (g i)) ∧
      (∀ i : Fin 2, StrongConvexOn Set.univ 1 (f i)) ∧
      BddBelow (Set.range (TauCeti.finiteSumObj f)) ∧
      IsMinOn (TauCeti.finiteSumObj f) Set.univ xStar ∧
      0 < TauCeti.finiteSumObj f x₀ - TauCeti.finiteSumObj f xStar ∧
      (∀ S : ℕ,
        TauCeti.finiteSumObj f (nfgSvrgRef g (1 / 40) x₀ π (S + 1)) -
            TauCeti.finiteSumObj f xStar ≤
          (39 / 40 : ℝ) ^ S * (TauCeti.finiteSumObj f x₀ - TauCeti.finiteSumObj f xStar)) ∧
      (39 / 40 : ℝ) ^ 1 * (TauCeti.finiteSumObj f x₀ - TauCeti.finiteSumObj f xStar) <
        TauCeti.finiteSumObj f (nfgSvrgRef g (1 / 40) x₀ π 1) - TauCeti.finiteSumObj f xStar := by
  let f : Fin 2 → ℝ → ℝ := fun i x ↦ if i.1 = 0 then (x - 1) ^ 2 / 2 else (x - (-1)) ^ 2 / 2
  let g : Fin 2 → ℝ → ℝ := fun i x ↦ if i.1 = 0 then x - 1 else x - (-1)
  have h0 := unitQuad_smooth_strong 1
  have h1 := unitQuad_smooth_strong (-1)
  have hsmooth : ∀ i : Fin 2, TauCeti.HasLipschitzGrad 1 (f i) (g i) := fun i ↦ by
    fin_cases i
    · simpa [f, g] using h0.1
    · simpa [f, g] using h1.1
  have hstrong : ∀ i : Fin 2, StrongConvexOn Set.univ 1 (f i) := fun i ↦ by
    fin_cases i
    · simpa [f] using h0.2
    · simpa [f] using h1.2
  have hF_val : ∀ x : ℝ, TauCeti.finiteSumObj f x = (x ^ 2 + 1) / 2 := fun x ↦ by
    simp only [TauCeti.finiteSumObj_def, Fin.sum_univ_two, f]
    norm_num
    ring
  have hmin : IsMinOn (TauCeti.finiteSumObj f) Set.univ (0 : ℝ) := fun x _ ↦ by
    change TauCeti.finiteSumObj f 0 ≤ TauCeti.finiteSumObj f x
    rw [hF_val, hF_val]
    linarith [sq_nonneg x]
  have hbdd : BddBelow (Set.range (TauCeti.finiteSumObj f)) :=
    ⟨TauCeti.finiteSumObj f 0, by rintro _ ⟨x, rfl⟩; exact hmin (mem_univ x)⟩
  have hgap : 0 < TauCeti.finiteSumObj f 2 - TauCeti.finiteSumObj f 0 := by
    rw [hF_val, hF_val]
    norm_num
  have hrate : ∀ S : ℕ,
      TauCeti.finiteSumObj f (nfgSvrgRef g (1 / 40) 2 π (S + 1)) -
          TauCeti.finiteSumObj f 0 ≤
        (39 / 40 : ℝ) ^ S * (TauCeti.finiteSumObj f 2 - TauCeti.finiteSumObj f 0) := by
    intro S
    have hsub := nfgSvrg_stronglyConvex_subopt_le (n := 2) (by decide) (L := 1) (μ := 1)
      (γ := 1 / 40) one_pos one_pos hsmooth hstrong hmin (by norm_num) (by norm_num) π 2 S
    refine hsub.trans_eq ?_
    norm_num
  have hsharp :
      (39 / 40 : ℝ) ^ 1 * (TauCeti.finiteSumObj f 2 - TauCeti.finiteSumObj f 0) <
        TauCeti.finiteSumObj f (nfgSvrgRef g (1 / 40) 2 π 1) - TauCeti.finiteSumObj f 0 := by
    rw [nfgSvrgRef_one, hF_val, hF_val]
    norm_num
  exact ⟨f, g, 2, 0, hsmooth, hstrong, hbdd, hmin, hgap, hrate, hsharp⟩

end NonVacuityWitness

end Papers.arxiv_2502_14648

end
