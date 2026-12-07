module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Yuntao Lu, Yunxin Zhang, "Approximation
   Error of the Burst Approximation for a Stochastic Gene Expression Model", arXiv:2509.09122
   (v3), https://arxiv.org/abs/2509.09122. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2509_09122.Model

import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Algebra.Exponential
import Mathlib.Topology.Algebra.InfiniteSum.Basic
import Mathlib.Topology.Algebra.InfiniteSum.Module
import Mathlib.Topology.Algebra.InfiniteSum.Order
import Mathlib.Topology.Algebra.InfiniteSum.Ring

/-!
# Equivalence of the Matrix CME and Generating Function PDE

Formalization of the converse PDE-to-CME reduction in Section 2.2 and Appendix A of Yuntao Lu and
Yunxin Zhang, *Approximation Error of the Burst Approximation for a Stochastic Gene Expression
Model* (`arXiv:2509.09122v3`), proved under standard Lean axioms, together with concrete 2-state
Poisson–Markov witnesses:

1. **Converse PDE → CME and bidirectional equivalence (`genFun_pde_implies_cme`,
   `satisfiesCME_iff_genFun_pde`)**: recovery of the matrix Chemical Master Equation
   (`SatisfiesCME`) from the generating function PDE (`\eqref{partial1}`) via termwise
   differentiation and nested bivariate power-series coefficient uniqueness on `(0, r₀)`.
2. **2-State Poisson–Markov Witnesses (`twoStatePoissonRates`, `twoStatePoissonSol`,
   `twoStatePoissonDeriv`, `twoStatePoissonSol_satisfiesCME`, `twoStatePoissonSol_nontrivial`,
   `twoStatePoissonSol_satisfies_pde_hyp`, `twoStatePoissonSol_satisfies_converse_hyp`)**:
   explicit product-form solution certifying joint non-vacuity of the forward PDE, converse CME,
   and equivalence hypotheses.

## Source correspondence

* `main.tex` (`arXiv:2509.09122v3`):
  - Section 2.2 (`\label{sec3}`, Eq. `\eqref{partial1}`) and Appendix A (Eqs. `\eqref{CME1}`,
    `\eqref{CME2}`, `\eqref{CME_Matrix}`): `genFun_pde_implies_cme`, `satisfiesCME_iff_genFun_pde`.
-/

@[expose] public section

open Filter Finset Topology
open scoped BigOperators Matrix

namespace Papers.arxiv_2509_09122

/-! ### Converse PDE → CME and bidirectional equivalence -/

section Converse

variable {S : Type*} [Fintype S] [DecidableEq S]

open scoped Matrix.Norms.Operator

private lemma weighted_one_le_pow {r₀ z w : ℝ} (hz : |z| ≤ r₀) (hw : |w| ≤ r₀) (m n : ℕ) :
    |z| ^ m * |w| ^ n ≤ (m + 1 : ℝ) * (n + 1 : ℝ) * (r₀ + 1) ^ m * (r₀ + 1) ^ n := by
  have hr₀ : 0 ≤ r₀ := (abs_nonneg z).trans hz
  have hm : (1 : ℝ) ≤ (m : ℝ) + 1 := by linarith
  have hn : (1 : ℝ) ≤ (n : ℝ) + 1 := by linarith
  have hpm : |z| ^ m ≤ (r₀ + 1) ^ m := pow_le_pow_left₀ (abs_nonneg z) (by linarith) m
  have hpn : |w| ^ n ≤ (r₀ + 1) ^ n := pow_le_pow_left₀ (abs_nonneg w) (by linarith) n
  calc |z| ^ m * |w| ^ n = 1 * 1 * |z| ^ m * |w| ^ n := by ring
    _ ≤ (m + 1 : ℝ) * (n + 1 : ℝ) * (r₀ + 1) ^ m * (r₀ + 1) ^ n := by gcongr

private lemma weighted_P_le_of_joint_dom {P dP : ℕ → ℕ → Matrix S S ℝ}
    {M : ℕ × ℕ → ℝ} {r₀ z w : ℝ} (hz : |z| ≤ r₀) (hw : |w| ≤ r₀)
    (hdom : ∀ p : ℕ × ℕ,
      ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (r₀ + 1) ^ p.1 * (r₀ + 1) ^ p.2) *
        (‖P p.1 p.2‖ + ‖dP p.1 p.2‖) ≤ M p)
    (p : ℕ × ℕ) :
    ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (|z| + 1) ^ p.1 * (|w| + 1) ^ p.2) * ‖P p.1 p.2‖ ≤ M p := by
  have hr₀ : 0 ≤ r₀ := (abs_nonneg z).trans hz
  have hpow1 : (|z| + 1) ^ p.1 ≤ (r₀ + 1) ^ p.1 :=
    pow_le_pow_left₀ (by positivity) (by linarith) p.1
  have hpow2 : (|w| + 1) ^ p.2 ≤ (r₀ + 1) ^ p.2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) p.2
  have hnorm : ‖P p.1 p.2‖ ≤ ‖P p.1 p.2‖ + ‖dP p.1 p.2‖ :=
    le_add_of_nonneg_right (norm_nonneg _)
  have hle : ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (|z| + 1) ^ p.1 * (|w| + 1) ^ p.2) * ‖P p.1 p.2‖ ≤
      ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (r₀ + 1) ^ p.1 * (r₀ + 1) ^ p.2) *
        (‖P p.1 p.2‖ + ‖dP p.1 p.2‖) := by gcongr
  exact hle.trans (hdom p)

private lemma norm_smul_le_of_dom {M r₀ z w : ℝ} {A : Matrix S S ℝ} {m n : ℕ}
    (hz : |z| ≤ r₀) (hw : |w| ≤ r₀)
    (hdom : ((m + 1 : ℝ) * (n + 1 : ℝ) * (r₀ + 1) ^ m * (r₀ + 1) ^ n) * ‖A‖ ≤ M) :
    ‖(z ^ m * w ^ n) • A‖ ≤ M := by
  rw [norm_smul, Real.norm_eq_abs, abs_mul, abs_pow, abs_pow]
  exact (mul_le_mul_of_nonneg_right (weighted_one_le_pow hz hw m n) (norm_nonneg A)).trans hdom

private lemma hasDerivAt_matrixGenFun_t_of_deriv {P dP : ℝ → ℕ → ℕ → Matrix S S ℝ}
    {t r r₀ z w : ℝ} (hr : 0 < r) (hz : |z| ≤ r₀) (hw : |w| ≤ r₀)
    (hderiv : ∀ τ ∈ Metric.ball t r, ∀ m n : ℕ, HasDerivAt (fun s ↦ P s m n) (dP τ m n) τ)
    {M : ℕ × ℕ → ℝ} (hM : Summable M)
    (hdom : ∀ τ ∈ Metric.ball t r, ∀ p : ℕ × ℕ,
      ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (r₀ + 1) ^ p.1 * (r₀ + 1) ^ p.2) *
        (‖P τ p.1 p.2‖ + ‖dP τ p.1 p.2‖) ≤ M p) :
    HasDerivAt (fun τ ↦ matrixGenFun P τ z w)
      (∑' p : ℕ × ℕ, (z ^ p.1 * w ^ p.2) • dP t p.1 p.2) t := by
  have hr₀ : 0 ≤ r₀ := (abs_nonneg z).trans hz
  have hP_le : ∀ τ ∈ Metric.ball t r, ∀ p : ℕ × ℕ,
      ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (r₀ + 1) ^ p.1 * (r₀ + 1) ^ p.2) * ‖P τ p.1 p.2‖ ≤ M p :=
    fun τ hτ p ↦ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right (norm_nonneg _))
      (by positivity)).trans (hdom τ hτ p)
  have hdP_le : ∀ τ ∈ Metric.ball t r, ∀ p : ℕ × ℕ,
      ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (r₀ + 1) ^ p.1 * (r₀ + 1) ^ p.2) * ‖dP τ p.1 p.2‖ ≤ M p :=
    fun τ hτ p ↦ (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
      (by positivity)).trans (hdom τ hτ p)
  have hbase : Summable fun p : ℕ × ℕ ↦ (z ^ p.1 * w ^ p.2) • P t p.1 p.2 :=
    Summable.of_norm_bounded hM fun p ↦
      norm_smul_le_of_dom hz hw (hP_le t (Metric.mem_ball_self hr) p)
  simp_rw [matrixGenFun_def]
  exact hasDerivAt_tsum_of_isPreconnected
    (g := fun (p : ℕ × ℕ) (τ : ℝ) ↦ (z ^ p.1 * w ^ p.2) • P τ p.1 p.2)
    (g' := fun (p : ℕ × ℕ) (τ : ℝ) ↦ (z ^ p.1 * w ^ p.2) • dP τ p.1 p.2)
    hM Metric.isOpen_ball (convex_ball t r).isPreconnected
    (fun ⟨m, n⟩ τ hτ ↦ ((hderiv τ hτ m n).const_smul (z ^ m * w ^ n)))
    (fun p τ hτ ↦ norm_smul_le_of_dom hz hw (hdP_le τ hτ p))
    (Metric.mem_ball_self hr) hbase (Metric.mem_ball_self hr)

private lemma norm_diff_cmeRhs_le_uniform (R : GeneExpressionRates S)
    {P dP : ℕ → ℕ → Matrix S S ℝ} {M : ℕ × ℕ → ℝ} {r₀ : ℝ} (hr₀ : 0 < r₀)
    (hM : Summable M)
    (hdom : ∀ p : ℕ × ℕ,
      ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (r₀ + 1) ^ p.1 * (r₀ + 1) ^ p.2) *
        (‖P p.1 p.2‖ + ‖dP p.1 p.2‖) ≤ M p) (m n : ℕ) :
    ‖dP m n - R.cmeRhs P m n‖ ≤
      (1 + ‖R.D₀‖ + ‖R.D₁‖ + 2 * R.v + 2 * R.u + 2 * R.δ) * (∑' p : ℕ × ℕ, M p) := by
  set K : ℝ := ∑' p : ℕ × ℕ, M p
  have hM0 : ∀ p : ℕ × ℕ, 0 ≤ M p := fun p ↦
    (by positivity : 0 ≤ ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (r₀ + 1) ^ p.1 * (r₀ + 1) ^ p.2) *
      (‖P p.1 p.2‖ + ‖dP p.1 p.2‖)).trans (hdom p)
  have hK0 : 0 ≤ K := tsum_nonneg hM0
  have hbound : ∀ (a b : ℕ) (ca cb : ℝ), 0 ≤ ca → ca ≤ (a : ℝ) + 1 →
      0 ≤ cb → cb ≤ (b : ℝ) + 1 → ca * cb * ‖P a b‖ ≤ K := by
    intro a b ca cb hca0 hca hcb0 hcb
    have hpow : (1 : ℝ) ≤ (r₀ + 1) ^ a * (r₀ + 1) ^ b :=
      one_le_mul_of_one_le_of_one_le (one_le_pow₀ (by linarith)) (one_le_pow₀ (by linarith))
    have hnorm : ‖P a b‖ ≤ ‖P a b‖ + ‖dP a b‖ := le_add_of_nonneg_right (norm_nonneg _)
    have h12 : ca * cb ≤ ((a : ℝ) + 1) * ((b : ℝ) + 1) := mul_le_mul hca hcb hcb0 (by positivity)
    have h13 : ca * cb * 1 ≤ ((a : ℝ) + 1) * ((b : ℝ) + 1) * ((r₀ + 1) ^ a * (r₀ + 1) ^ b) :=
      mul_le_mul h12 hpow zero_le_one (by positivity)
    have h1 : ca * cb * ‖P a b‖ ≤
        ((a : ℝ) + 1) * ((b : ℝ) + 1) * (r₀ + 1) ^ a * (r₀ + 1) ^ b *
          (‖P a b‖ + ‖dP a b‖) := by
      have h14 := mul_le_mul h13 hnorm (norm_nonneg _) (by positivity)
      linarith
    exact h1.trans ((hdom (a, b)).trans (hM.le_tsum (a, b) fun q _ ↦ hM0 q))
  have hdP_le : ‖dP m n‖ ≤ K := by
    have hpow : (1 : ℝ) ≤ (m + 1 : ℝ) * (n + 1 : ℝ) * (r₀ + 1) ^ m * (r₀ + 1) ^ n := by
      have hm : (1 : ℝ) ≤ m + 1 := by linarith
      have hn : (1 : ℝ) ≤ n + 1 := by linarith
      have hp1 : (1 : ℝ) ≤ (r₀ + 1) ^ m := one_le_pow₀ (by linarith)
      have hp2 : (1 : ℝ) ≤ (r₀ + 1) ^ n := one_le_pow₀ (by linarith)
      calc (1 : ℝ) = 1 * 1 * 1 * 1 := by norm_num
        _ ≤ (m + 1 : ℝ) * (n + 1 : ℝ) * (r₀ + 1) ^ m * (r₀ + 1) ^ n := by gcongr
    have hle : ‖dP m n‖ ≤ ((m + 1 : ℝ) * (n + 1 : ℝ) * (r₀ + 1) ^ m * (r₀ + 1) ^ n) *
        (‖P m n‖ + ‖dP m n‖) := by
      calc ‖dP m n‖ ≤ 1 * (‖P m n‖ + ‖dP m n‖) := by linarith [norm_nonneg (P m n)]
        _ ≤ _ := mul_le_mul_of_nonneg_right hpow (by positivity)
    exact hle.trans ((hdom (m, n)).trans (hM.le_tsum (m, n) fun q _ ↦ hM0 q))
  have hP : ∀ a b : ℕ, ‖P a b‖ ≤ K := fun a b ↦ by
    simpa only [one_mul] using hbound a b 1 1 zero_le_one (by linarith) zero_le_one (by linarith)
  have hmP : ∀ a b : ℕ, (a : ℝ) * ‖P a b‖ ≤ K := fun a b ↦ by
    simpa only [mul_one] using
      hbound a b a 1 (Nat.cast_nonneg _) (by linarith) zero_le_one (by linarith)
  have hnP : ∀ a b : ℕ, (b : ℝ) * ‖P a b‖ ≤ K := fun a b ↦ by
    simpa only [one_mul] using
      hbound a b 1 b zero_le_one (by linarith) (Nat.cast_nonneg _) (by linarith)
  have hm1P : ((m + 1 : ℕ) : ℝ) * ‖P (m + 1) n‖ ≤ K := by
    simpa only [mul_one] using
      hbound (m + 1) n ((m + 1 : ℕ) : ℝ) 1 (Nat.cast_nonneg _) (by push_cast; linarith)
        zero_le_one (by linarith)
  have hn1P : ((n + 1 : ℕ) : ℝ) * ‖P m (n + 1)‖ ≤ K := by
    simpa only [one_mul] using
      hbound m (n + 1) 1 ((n + 1 : ℕ) : ℝ) zero_le_one (by linarith)
        (Nat.cast_nonneg _) (by push_cast; linarith)
  rw [GeneExpressionRates.cmeRhs_def]
  set T1 := P m n * R.D₀
  set T2 := if 0 < m then P (m - 1) n * R.D₁ else 0
  set T3 := if 0 < n then ((m : ℝ) * R.v) • P m (n - 1) else 0
  set T4 := (((m + 1 : ℕ) : ℝ) * R.u) • P (m + 1) n
  set T5 := (((n + 1 : ℕ) : ℝ) * R.δ) • P m (n + 1)
  set T6 := ((m : ℝ) * R.u + (n : ℝ) * R.δ + (m : ℝ) * R.v) • P m n
  have hb1 : ‖T1‖ ≤ ‖R.D₀‖ * K :=
    ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hP m n) (norm_nonneg _))).trans_eq
      (mul_comm _ _)
  have hb2 : ‖T2‖ ≤ ‖R.D₁‖ * K := by
    dsimp [T2]; split_ifs
    · exact ((norm_mul_le _ _).trans
        (mul_le_mul_of_nonneg_right (hP (m - 1) n) (norm_nonneg _))).trans_eq (mul_comm _ _)
    · rw [norm_zero]; exact mul_nonneg (norm_nonneg _) hK0
  have hb3 : ‖T3‖ ≤ R.v * K := by
    dsimp [T3]; split_ifs
    · rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg m) R.v_nonneg)]
      nlinarith [hmP m (n - 1), R.v_nonneg]
    · rw [norm_zero]; exact mul_nonneg R.v_nonneg hK0
  have hb4 : ‖T4‖ ≤ R.u * K := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) R.u_pos.le)]
    nlinarith [R.u_pos.le]
  have hb5 : ‖T5‖ ≤ R.δ * K := by
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (Nat.cast_nonneg _) R.δ_pos.le)]
    nlinarith [R.δ_pos.le]
  have hb6 : ‖T6‖ ≤ (R.u + R.δ + R.v) * K := by
    have hu := R.u_pos.le; have hδ := R.δ_pos.le; have hv := R.v_nonneg
    rw [norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    nlinarith [hmP m n, hnP m n]
  have htri : ‖dP m n - (T1 + T2 + T3 + T4 + T5 - T6)‖ ≤
      ‖dP m n‖ + ‖T1‖ + ‖T2‖ + ‖T3‖ + ‖T4‖ + ‖T5‖ + ‖T6‖ := by
    linarith [norm_sub_le (dP m n) (T1 + T2 + T3 + T4 + T5 - T6),
      norm_sub_le (T1 + T2 + T3 + T4 + T5) T6, norm_add_le (T1 + T2 + T3 + T4) T5,
      norm_add_le (T1 + T2 + T3) T4, norm_add_le (T1 + T2) T3, norm_add_le T1 T2]
  linarith

/-- **Converse PDE → CME Reduction (Section 2.2 & Appendix A, `\eqref{partial1}` →
`\eqref{CME1}`)**: if `P` has time derivative `dP` on `Metric.ball t r`, `P` and `dP` satisfy a
joint summable polynomial-exponential domination bound on `(-r₀, r₀) × (-r₀, r₀)`, and
`matrixGenFun P` solves the generating function PDE `\eqref{partial1}` at `t` for all
`|z| < r₀`, `|w| < r₀`, then `P` satisfies `SatisfiesCME R P dP t`. -/
theorem genFun_pde_implies_cme (R : GeneExpressionRates S)
    {P dP : ℝ → ℕ → ℕ → Matrix S S ℝ} {t r r₀ : ℝ} (hr : 0 < r) (hr₀ : 0 < r₀)
    (hderiv : ∀ τ ∈ Metric.ball t r, ∀ m n : ℕ, HasDerivAt (fun s ↦ P s m n) (dP τ m n) τ)
    {M : ℕ × ℕ → ℝ} (hM : Summable M)
    (hdom : ∀ τ ∈ Metric.ball t r, ∀ p : ℕ × ℕ,
      ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (r₀ + 1) ^ p.1 * (r₀ + 1) ^ p.2) *
        (‖P τ p.1 p.2‖ + ‖dP τ p.1 p.2‖) ≤ M p)
    (hpde : ∀ z w : ℝ, |z| < r₀ → |w| < r₀ →
      HasDerivAt (fun τ ↦ matrixGenFun P τ z w)
        (matrixGenFun P t z w * R.D₀ + z • (matrixGenFun P t z w * R.D₁) +
          (R.u * (1 - z) + R.v * z * (w - 1)) • deriv (fun ζ ↦ matrixGenFun P t ζ w) z +
          (R.δ * (1 - w)) • deriv (fun ω ↦ matrixGenFun P t z ω) w) t) :
    SatisfiesCME R P dP t := by
  refine ⟨fun m n ↦ hderiv t (Metric.mem_ball_self hr) m n, fun m n ↦ ?_⟩
  let Δ : ℕ → ℕ → Matrix S S ℝ := fun m n ↦ dP t m n - R.cmeRhs (P t) m n
  suffices hzero : Δ m n = 0 from sub_eq_zero.mp hzero
  have htsum_eq : ∀ z w : ℝ, |z| < r₀ → |w| < r₀ →
      Summable (fun p : ℕ × ℕ ↦ (z ^ p.1 * w ^ p.2) • Δ p.1 p.2) ∧
        (∑' p : ℕ × ℕ, (z ^ p.1 * w ^ p.2) • Δ p.1 p.2) = 0 := by
    intro z w hz hw
    have hdom_t := hdom t (Metric.mem_ball_self hr)
    have hsumm_P : Summable fun p : ℕ × ℕ ↦
        ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (|z| + 1) ^ p.1 * (|w| + 1) ^ p.2) * ‖P t p.1 p.2‖ :=
      Summable.of_nonneg_of_le (fun _ ↦ by positivity)
        (fun p ↦ weighted_P_le_of_joint_dom hz.le hw.le hdom_t p) hM
    have hdP_le : ∀ p : ℕ × ℕ,
        ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (r₀ + 1) ^ p.1 * (r₀ + 1) ^ p.2) * ‖dP t p.1 p.2‖ ≤
          M p := fun p ↦
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_left (norm_nonneg _))
        (by positivity)).trans (hdom_t p)
    have hsumm_dP : Summable fun p : ℕ × ℕ ↦ (z ^ p.1 * w ^ p.2) • dP t p.1 p.2 :=
      Summable.of_norm_bounded hM fun p ↦ norm_smul_le_of_dom hz.le hw.le (hdP_le p)
    have hsumm_rhs : Summable fun p : ℕ × ℕ ↦
        (z ^ p.1 * w ^ p.2) • R.cmeRhs (P t) p.1 p.2 :=
      summable_cmeRhs_weighted R hsumm_P
    have ht_dP := hasDerivAt_matrixGenFun_t_of_deriv hr hz.le hw.le hderiv hM hdom
    have hz_P := hasDerivAt_matrixGenFun_z (P := P) (t := t) (z := z) (w := w) hsumm_P
    have hw_P := hasDerivAt_matrixGenFun_w (P := P) (t := t) (z := z) (w := w) hsumm_P
    have hderiv_eq : (∑' p : ℕ × ℕ, (z ^ p.1 * w ^ p.2) • dP t p.1 p.2) =
        ∑' p : ℕ × ℕ, (z ^ p.1 * w ^ p.2) • R.cmeRhs (P t) p.1 p.2 :=
      (ht_dP.unique (hpde z w hz hw)).trans (tsum_cmeRhs_eq R hz_P.deriv hw_P.deriv hsumm_P).symm
    refine ⟨(hsumm_dP.sub hsumm_rhs).congr fun p ↦ (smul_sub _ _ _).symm, ?_⟩
    calc (∑' p : ℕ × ℕ, (z ^ p.1 * w ^ p.2) • Δ p.1 p.2)
        = ∑' p : ℕ × ℕ, ((z ^ p.1 * w ^ p.2) • dP t p.1 p.2 -
            (z ^ p.1 * w ^ p.2) • R.cmeRhs (P t) p.1 p.2) := tsum_congr fun p ↦ smul_sub _ _ _
      _ = (∑' p : ℕ × ℕ, (z ^ p.1 * w ^ p.2) • dP t p.1 p.2) -
            ∑' p : ℕ × ℕ, (z ^ p.1 * w ^ p.2) • R.cmeRhs (P t) p.1 p.2 :=
          hsumm_dP.tsum_sub hsumm_rhs
      _ = 0 := sub_eq_zero.mpr hderiv_eq
  let B : ℝ := (1 + ‖R.D₀‖ + ‖R.D₁‖ + 2 * R.v + 2 * R.u + 2 * R.δ) * (∑' p : ℕ × ℕ, M p)
  have hM0 : ∀ p : ℕ × ℕ, 0 ≤ M p := fun p ↦
    (by positivity : 0 ≤ ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (r₀ + 1) ^ p.1 * (r₀ + 1) ^ p.2) *
      (‖P t p.1 p.2‖ + ‖dP t p.1 p.2‖)).trans (hdom t (Metric.mem_ball_self hr) p)
  have hB0 : 0 ≤ B := by
    have hu := R.u_pos.le; have hv := R.v_nonneg; have hδ := R.δ_pos.le
    exact mul_nonneg (by positivity) (tsum_nonneg hM0)
  have hΔ : ∀ a b : ℕ, ‖Δ a b‖ ≤ B := fun a b ↦
    norm_diff_cmeRhs_le_uniform R hr₀ hM (hdom t (Metric.mem_ball_self hr)) a b
  let ρ : ℝ := min r₀ (1 / 2)
  have hρ : 0 < ρ := lt_min hr₀ (by norm_num)
  have hw_slice : ∀ w : ℝ, 0 < w → w < ρ → ∀ m : ℕ, (∑' n : ℕ, w ^ n • Δ m n) = 0 := by
    intro w hw0 hwρ
    have hw_half : w < 1 / 2 := hwρ.trans_le (min_le_right _ _)
    have hw_r₀ : |w| < r₀ := by rw [abs_of_pos hw0]; exact hwρ.trans_le (min_le_left _ _)
    have hw_geom : Summable fun n : ℕ ↦ B * (1 / 2 : ℝ) ^ n :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num)).mul_left B
    have hle_term : ∀ m n : ℕ, ‖w ^ n • Δ m n‖ ≤ B * (1 / 2 : ℝ) ^ n := fun m n ↦ by
      rw [norm_smul, Real.norm_eq_abs, abs_pow, abs_of_pos hw0, mul_comm]
      exact mul_le_mul (hΔ m n) (pow_le_pow_left₀ hw0.le hw_half.le n) (pow_nonneg hw0.le _) hB0
    have hw_summ : ∀ m : ℕ, Summable fun n : ℕ ↦ w ^ n • Δ m n := fun m ↦
      Summable.of_norm_bounded hw_geom (hle_term m)
    have hrow_bound : ∀ m : ℕ, ‖∑' n : ℕ, w ^ n • Δ m n‖ ≤ 2 * B := fun m ↦ by
      calc ‖∑' n : ℕ, w ^ n • Δ m n‖
          ≤ ∑' n : ℕ, ‖w ^ n • Δ m n‖ := norm_tsum_le_tsum_norm (hw_summ m).norm
        _ ≤ ∑' n : ℕ, B * (1 / 2 : ℝ) ^ n := (hw_summ m).norm.tsum_le_tsum (hle_term m) hw_geom
        _ = 2 * B := by
            rw [tsum_mul_left, tsum_geometric_of_lt_one (by norm_num) (by norm_num)]; ring
    refine eq_zero_of_tsum_pow_smul_eq_zero (by positivity) hρ hrow_bound ?_
    intro z hz0 hzρ
    have hz_r₀ : |z| < r₀ := by rw [abs_of_pos hz0]; exact hzρ.trans_le (min_le_left _ _)
    obtain ⟨hzw_summ, hzw_zero⟩ := htsum_eq z w hz_r₀ hw_r₀
    have hprod := hzw_summ.tsum_prod
    rw [hzw_zero] at hprod
    calc (∑' m : ℕ, z ^ m • ∑' n : ℕ, w ^ n • Δ m n)
        = ∑' m : ℕ, ∑' n : ℕ, z ^ m • (w ^ n • Δ m n) :=
          tsum_congr fun m ↦ ((hw_summ m).tsum_const_smul (z ^ m)).symm
      _ = ∑' m : ℕ, ∑' n : ℕ, (z ^ m * w ^ n) • Δ m n :=
          tsum_congr fun m ↦ tsum_congr fun n ↦ smul_smul _ _ _
      _ = 0 := hprod.symm
  exact eq_zero_of_tsum_pow_smul_eq_zero hB0 hρ (hΔ m) (fun w hw0 hwρ ↦ hw_slice w hw0 hwρ m) n

/-- **Equivalence between Matrix CME and Generating Function PDE (Section 2.2 & Appendix A)**:
on an open time ball `Metric.ball t r`, if `P` has time derivative `dP` and `P, dP` satisfy joint
polynomial-exponential domination on `(-r₀, r₀) × (-r₀, r₀)`, then `P` satisfies `SatisfiesCME`
on `Metric.ball t r` if and only if `matrixGenFun P` solves the generating function PDE
`\eqref{partial1}` on `Metric.ball t r × (-r₀, r₀) × (-r₀, r₀)`. -/
theorem satisfiesCME_iff_genFun_pde (R : GeneExpressionRates S)
    {P dP : ℝ → ℕ → ℕ → Matrix S S ℝ} {t r r₀ : ℝ} (hr₀ : 0 < r₀)
    (hderiv : ∀ τ ∈ Metric.ball t r, ∀ m n : ℕ, HasDerivAt (fun s ↦ P s m n) (dP τ m n) τ)
    {M : ℕ × ℕ → ℝ} (hM : Summable M)
    (hdom : ∀ τ ∈ Metric.ball t r, ∀ p : ℕ × ℕ,
      ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (r₀ + 1) ^ p.1 * (r₀ + 1) ^ p.2) *
        (‖P τ p.1 p.2‖ + ‖dP τ p.1 p.2‖) ≤ M p) :
    (∀ τ ∈ Metric.ball t r, SatisfiesCME R P dP τ) ↔
      (∀ τ ∈ Metric.ball t r, ∀ z w : ℝ, |z| < r₀ → |w| < r₀ →
        HasDerivAt (fun s ↦ matrixGenFun P s z w)
          (matrixGenFun P τ z w * R.D₀ + z • (matrixGenFun P τ z w * R.D₁) +
            (R.u * (1 - z) + R.v * z * (w - 1)) • deriv (fun ζ ↦ matrixGenFun P τ ζ w) z +
            (R.δ * (1 - w)) • deriv (fun ω ↦ matrixGenFun P τ z ω) w) τ) := by
  have hsub : ∀ τ ∈ Metric.ball t r,
      0 < r - dist τ t ∧ Metric.ball τ (r - dist τ t) ⊆ Metric.ball t r := by
    intro τ hτ
    rw [Metric.mem_ball] at hτ
    refine ⟨sub_pos.mpr hτ, fun σ hσ ↦ ?_⟩
    rw [Metric.mem_ball] at hσ ⊢
    exact (dist_triangle σ τ t).trans_lt (by linarith)
  constructor
  · intro hcme τ hτ z w hz hw
    obtain ⟨hr', hball⟩ := hsub τ hτ
    exact cme_implies_genFun_pde R hr' (fun σ hσ ↦ hcme σ (hball hσ)) hM
      (fun σ hσ p ↦ weighted_P_le_of_joint_dom hz.le hw.le (hdom σ (hball hσ)) p)
  · intro hpde τ hτ
    obtain ⟨hr', hball⟩ := hsub τ hτ
    exact genFun_pde_implies_cme R hr' hr₀ (fun σ hσ ↦ hderiv σ (hball hσ)) hM
      (fun σ hσ ↦ hdom σ (hball hσ)) (hpde τ hτ)

end Converse

/-! ### Joint non-vacuity witnesses on a 2-state Poisson–Markov solution -/

section Witness

open scoped Matrix.Norms.Operator

/-- Two-state Poisson–Markov gene expression parameter set with symmetric promoter switching
(`a 0 1 = 1`, `a 1 0 = 1`), constant transcription (`b 0 0 = 2`, `b 1 1 = 2`), `u = 1`,
`v = 0`, and `δ = 1`. -/
def twoStatePoissonRates : GeneExpressionRates (Fin 2) where
  a
    | 0, 1 => 1
    | 1, 0 => 1
    | _, _ => 0
  b
    | 0, 0 => 2
    | 1, 1 => 2
    | _, _ => 0
  u := 1
  v := 0
  δ := 1
  a_diag i := by fin_cases i <;> rfl
  a_nonneg i j hij := by fin_cases i <;> fin_cases j <;> simp_all
  b_nonneg i j := by fin_cases i <;> fin_cases j <;> norm_num
  u_pos := by norm_num
  v_nonneg := by norm_num
  δ_pos := by norm_num

/-- Exact time-dependent product-form solution
`ℙ(m, n; τ) = 1_{n = 0} (e^{-2} 2^m / m!) exp(τ D)` to `twoStatePoissonRates`. -/
noncomputable def twoStatePoissonSol (τ : ℝ) (m n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if n = 0 then
    (Real.exp (-2) * 2 ^ m / (m.factorial : ℝ)) • NormedSpace.exp (τ • twoStatePoissonRates.D)
  else 0

/-- Time derivative family `∂_τ ℙ(m, n; τ)` of `twoStatePoissonSol`. -/
noncomputable def twoStatePoissonDeriv (τ : ℝ) (m n : ℕ) : Matrix (Fin 2) (Fin 2) ℝ :=
  if n = 0 then
    (Real.exp (-2) * 2 ^ m / (m.factorial : ℝ)) •
      (NormedSpace.exp (τ • twoStatePoissonRates.D) * twoStatePoissonRates.D)
  else 0

private lemma twoStatePoissonRates_D₁_eq_two_smul_one :
    twoStatePoissonRates.D₁ = (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
  ext i j; fin_cases i <;> fin_cases j <;> simp [GeneExpressionRates.D₁_apply, twoStatePoissonRates]

private lemma exp_mul_twoStatePoissonRates_D (τ : ℝ) :
    NormedSpace.exp (τ • twoStatePoissonRates.D) * twoStatePoissonRates.D =
      NormedSpace.exp (τ • twoStatePoissonRates.D) * twoStatePoissonRates.D₀ +
        (2 : ℝ) • NormedSpace.exp (τ • twoStatePoissonRates.D) := by
  have hD : twoStatePoissonRates.D =
      twoStatePoissonRates.D₀ + (2 : ℝ) • (1 : Matrix (Fin 2) (Fin 2) ℝ) := by
    rw [← twoStatePoissonRates_D₁_eq_two_smul_one]
    ext i j
    simp only [GeneExpressionRates.D_apply, Matrix.add_apply]
  conv_lhs => rhs; rw [hD]
  rw [Matrix.mul_add, Matrix.mul_smul, Matrix.mul_one]

/-- The explicit 2-state Poisson–Markov family `twoStatePoissonSol` satisfies the matrix-form
Chemical Master Equation `SatisfiesCME` for every `τ : ℝ`. -/
theorem twoStatePoissonSol_satisfiesCME (τ : ℝ) :
    SatisfiesCME twoStatePoissonRates twoStatePoissonSol twoStatePoissonDeriv τ := by
  refine ⟨fun m n ↦ ?_, fun m n ↦ ?_⟩
  · by_cases hn : n = 0
    · subst hn
      simp only [twoStatePoissonSol, twoStatePoissonDeriv, ↓reduceIte]
      exact (Matrix.hasDerivAt_exp_smul twoStatePoissonRates.D τ).const_smul
        (Real.exp (-2) * 2 ^ m / (m.factorial : ℝ))
    · simp only [twoStatePoissonSol, twoStatePoissonDeriv, hn, ↓reduceIte]
      exact hasDerivAt_const τ (0 : Matrix (Fin 2) (Fin 2) ℝ)
  · rw [GeneExpressionRates.cmeRhs_def]
    have hu : twoStatePoissonRates.u = 1 := rfl
    have hv : twoStatePoissonRates.v = 0 := rfl
    have hδ : twoStatePoissonRates.δ = 1 := rfl
    cases n with
    | zero =>
      simp only [twoStatePoissonSol, twoStatePoissonDeriv, ↓reduceIte, hu, hv, hδ,
        lt_self_iff_false, Nat.add_eq_zero_iff, one_ne_zero, and_false, mul_zero, add_zero]
      rw [exp_mul_twoStatePoissonRates_D, smul_add, smul_mul_assoc, smul_smul]
      cases m with
      | zero =>
        simp only [lt_self_iff_false, ↓reduceIte, pow_zero, mul_one, Nat.factorial_zero,
          Nat.cast_one, div_one, zero_add, Nat.factorial_one, pow_one, Nat.cast_zero, add_zero,
          smul_zero, sub_zero, one_smul, zero_smul]
      | succ m' =>
        have hpos : 0 < m' + 1 := Nat.succ_pos m'
        simp only [hpos, ↓reduceIte, Nat.add_sub_cancel]
        rw [twoStatePoissonRates_D₁_eq_two_smul_one, Matrix.mul_smul, Matrix.mul_one, smul_smul,
          smul_smul, smul_smul]
        have hfac1 : ((m' + 1).factorial : ℝ) = ((m' + 1 : ℕ) : ℝ) * (m'.factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ m'
        have hfac2 : ((m' + 2).factorial : ℝ) =
            ((m' + 2 : ℕ) : ℝ) * ((m' + 1).factorial : ℝ) := by
          exact_mod_cast Nat.factorial_succ (m' + 1)
        have hm1_ne : ((m' + 1 : ℕ) : ℝ) ≠ 0 := by positivity
        have hm2_ne : ((m' + 2 : ℕ) : ℝ) ≠ 0 := by positivity
        have hterm1 : 2 * (Real.exp (-2) * 2 ^ m' / (m'.factorial : ℝ)) =
            ((m' + 1 : ℕ) : ℝ) * (Real.exp (-2) * 2 ^ (m' + 1) / ((m' + 1).factorial : ℝ)) := by
          rw [hfac1, pow_succ']; field_simp [hm1_ne]
        have hterm2 : (((m' + 1 + 1 : ℕ) : ℝ) * 1) *
            (Real.exp (-2) * 2 ^ (m' + 1 + 1) / ((m' + 1 + 1).factorial : ℝ)) =
            2 * (Real.exp (-2) * 2 ^ (m' + 1) / ((m' + 1).factorial : ℝ)) := by
          have h2eq : m' + 1 + 1 = m' + 2 := by ring
          rw [h2eq, hfac2, pow_succ']; field_simp [hm2_ne]
        have hterm3 : (((m' + 1 : ℕ) : ℝ) * 1 + (0 : ℕ) * 1) *
            (Real.exp (-2) * 2 ^ (m' + 1) / ((m' + 1).factorial : ℝ)) =
            ((m' + 1 : ℕ) : ℝ) * (Real.exp (-2) * 2 ^ (m' + 1) / ((m' + 1).factorial : ℝ)) := by
          ring
        rw [hterm1, hterm2, hterm3]; module
    | succ n' => simp [twoStatePoissonSol, twoStatePoissonDeriv, hu, hv, hδ]

/-- Non-degeneracy witness: `twoStatePoissonSol τ m 0 ≠ 0` for all `τ : ℝ` and `m : ℕ`
(in particular `twoStatePoissonSol 0 1 0 ≠ 0`), showing nonzero mRNA occupancy. -/
theorem twoStatePoissonSol_nontrivial (τ : ℝ) (m : ℕ) : twoStatePoissonSol τ m 0 ≠ 0 := by
  simp only [twoStatePoissonSol, ↓reduceIte]
  have hscalar : Real.exp (-2) * 2 ^ m / (m.factorial : ℝ) ≠ 0 := by positivity
  have hexp : NormedSpace.exp (τ • twoStatePoissonRates.D) ≠ 0 :=
    (Matrix.isUnit_exp (τ • twoStatePoissonRates.D)).ne_zero
  exact smul_ne_zero hscalar hexp

private lemma exp_twoStatePoissonRates_ball_bound (t : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧
      ∀ τ ∈ Metric.ball t 1, ‖NormedSpace.exp (τ • twoStatePoissonRates.D)‖ ≤ C := by
  have hsplit : ∀ τ : ℝ, NormedSpace.exp (τ • twoStatePoissonRates.D) =
      NormedSpace.exp ((t - 1) • twoStatePoissonRates.D) *
        NormedSpace.exp ((τ - (t - 1)) • twoStatePoissonRates.D) := fun τ ↦ by
    have hcomm : Commute ((t - 1) • twoStatePoissonRates.D)
        ((τ - (t - 1)) • twoStatePoissonRates.D) :=
      (Commute.refl twoStatePoissonRates.D).smul_left _ |>.smul_right _
    rw [← Matrix.exp_add_of_commute _ _ hcomm, ← add_smul, add_sub_cancel]
  refine ⟨‖NormedSpace.exp ((t - 1) • twoStatePoissonRates.D)‖, norm_nonneg _, fun τ hτ ↦ ?_⟩
  rw [hsplit τ]
  have hnonneg : 0 ≤ τ - (t - 1) := by
    rw [Metric.mem_ball, Real.dist_eq, abs_lt] at hτ; linarith
  have h1 : ‖NormedSpace.exp ((τ - (t - 1)) • twoStatePoissonRates.D)‖ ≤ 1 :=
    Matrix.linfty_opNorm_exp_smul_le twoStatePoissonRates.isMarkovGenerator_D hnonneg
  calc ‖NormedSpace.exp ((t - 1) • twoStatePoissonRates.D) *
          NormedSpace.exp ((τ - (t - 1)) • twoStatePoissonRates.D)‖
      ≤ ‖NormedSpace.exp ((t - 1) • twoStatePoissonRates.D)‖ *
          ‖NormedSpace.exp ((τ - (t - 1)) • twoStatePoissonRates.D)‖ := norm_mul_le _ _
    _ ≤ ‖NormedSpace.exp ((t - 1) • twoStatePoissonRates.D)‖ * 1 :=
        mul_le_mul_of_nonneg_left h1 (norm_nonneg _)
    _ = ‖NormedSpace.exp ((t - 1) • twoStatePoissonRates.D)‖ := mul_one _

private lemma summable_succ_mul_pow_div_factorial (r : ℝ) :
    Summable fun m : ℕ ↦ ((m : ℝ) + 1) * r ^ m / (m.factorial : ℝ) := by
  have h0 : Summable fun m : ℕ ↦ r ^ m / (m.factorial : ℝ) := Real.summable_pow_div_factorial r
  have hshift : Summable fun m : ℕ ↦
      ((m + 1 : ℕ) : ℝ) * r ^ (m + 1) / ((m + 1).factorial : ℝ) := by
    refine (h0.const_smul r).congr fun m ↦ ?_
    have hfac : ((m + 1).factorial : ℝ) = ((m + 1 : ℕ) : ℝ) * (m.factorial : ℝ) := by
      exact_mod_cast Nat.factorial_succ m
    have hm_ne : ((m + 1 : ℕ) : ℝ) ≠ 0 := by positivity
    rw [smul_eq_mul, hfac, pow_succ']; field_simp [hm_ne]
  have hm_summ : Summable fun m : ℕ ↦ (m : ℝ) * r ^ m / (m.factorial : ℝ) :=
    (summable_nat_add_iff 1).mp hshift
  exact (hm_summ.add h0).congr fun m ↦ by ring

private lemma summable_poisson_weight (K r : ℝ) (hr : 0 ≤ r) :
    Summable fun p : ℕ × ℕ ↦
      K * (((p.1 : ℝ) + 1) * r ^ p.1 / (p.1.factorial : ℝ) * if p.2 = 0 then 1 else 0) := by
  let f : ℕ → ℝ := fun m ↦ ((m : ℝ) + 1) * r ^ m / (m.factorial : ℝ)
  let g : ℕ → ℝ := fun n ↦ if n = 0 then 1 else 0
  have hg : Summable g := summable_of_ne_finset_zero (s := {0}) fun n hn ↦ by
    have hn0 : n ≠ 0 := by simpa using hn
    simp [g, hn0]
  have hmul : Summable fun p : ℕ × ℕ ↦ f p.1 * g p.2 :=
    (summable_succ_mul_pow_div_factorial r).mul_of_nonneg hg
      (fun _ ↦ by positivity) (fun n ↦ by dsimp [g]; split_ifs <;> norm_num)
  simpa only [f, g, smul_eq_mul] using hmul.const_smul K

/-- Joint non-vacuity witness for `cme_implies_genFun_pde`: for any `(t, z, w)`,
`twoStatePoissonSol` is dominated on `Metric.ball t 1` by a summable weight `M : ℕ × ℕ → ℝ`. -/
theorem twoStatePoissonSol_satisfies_pde_hyp (t z w : ℝ) :
    ∃ M : ℕ × ℕ → ℝ, Summable M ∧
      ∀ τ ∈ Metric.ball t 1, ∀ p : ℕ × ℕ,
        ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * (|z| + 1) ^ p.1 * (|w| + 1) ^ p.2) *
          ‖twoStatePoissonSol τ p.1 p.2‖ ≤ M p := by
  obtain ⟨C, _, hC⟩ := exp_twoStatePoissonRates_ball_bound t
  let M : ℕ × ℕ → ℝ := fun p ↦
    (C * Real.exp (-2)) *
      (((p.1 : ℝ) + 1) * (2 * (|z| + 1)) ^ p.1 / (p.1.factorial : ℝ) * if p.2 = 0 then 1 else 0)
  refine ⟨M, summable_poisson_weight (C * Real.exp (-2)) (2 * (|z| + 1)) (by positivity),
    fun τ hτ ⟨m, n⟩ ↦ ?_⟩
  cases n with
  | zero =>
    simp only [twoStatePoissonSol, ↓reduceIte, norm_smul, Real.norm_eq_abs, M]
    rw [abs_of_nonneg (by positivity : 0 ≤ Real.exp (-2) * 2 ^ m / (m.factorial : ℝ))]
    have hpre : 0 ≤ ((m : ℝ) + 1) * (((0 : ℕ) : ℝ) + 1) * (|z| + 1) ^ m *
        (|w| + 1) ^ 0 * (Real.exp (-2) * 2 ^ m / (m.factorial : ℝ)) := by positivity
    calc _ ≤ (((m : ℝ) + 1) * (((0 : ℕ) : ℝ) + 1) * (|z| + 1) ^ m * (|w| + 1) ^ 0 *
            (Real.exp (-2) * 2 ^ m / (m.factorial : ℝ))) * C := by
          have h1 := mul_le_mul_of_nonneg_left (hC τ hτ) hpre; linarith
      _ = _ := by rw [mul_pow]; ring
  | succ n' => simp [twoStatePoissonSol, M]

/-- Joint non-vacuity witness for `genFun_pde_implies_cme` and `satisfiesCME_iff_genFun_pde`:
for every `t : ℝ`, `twoStatePoissonSol` and `twoStatePoissonDeriv` satisfy the joint domination
hypothesis on `Metric.ball t 1` with radius `r₀ = 1`. -/
theorem twoStatePoissonSol_satisfies_converse_hyp (t : ℝ) :
    ∃ M : ℕ × ℕ → ℝ, Summable M ∧
      ∀ τ ∈ Metric.ball t 1, ∀ p : ℕ × ℕ,
        ((p.1 + 1 : ℝ) * (p.2 + 1 : ℝ) * ((1 : ℝ) + 1) ^ p.1 * ((1 : ℝ) + 1) ^ p.2) *
          (‖twoStatePoissonSol τ p.1 p.2‖ + ‖twoStatePoissonDeriv τ p.1 p.2‖) ≤ M p := by
  obtain ⟨C, _, hC⟩ := exp_twoStatePoissonRates_ball_bound t
  let Dnorm : ℝ := ‖twoStatePoissonRates.D‖
  let M : ℕ × ℕ → ℝ := fun p ↦
    (C * (1 + Dnorm) * Real.exp (-2)) *
      (((p.1 : ℝ) + 1) * (4 : ℝ) ^ p.1 / (p.1.factorial : ℝ) * if p.2 = 0 then 1 else 0)
  refine ⟨M, summable_poisson_weight (C * (1 + Dnorm) * Real.exp (-2)) 4 (by norm_num),
    fun τ hτ ⟨m, n⟩ ↦ ?_⟩
  cases n with
  | zero =>
    simp only [twoStatePoissonSol, twoStatePoissonDeriv, ↓reduceIte, norm_smul,
      Real.norm_eq_abs, M]
    rw [abs_of_nonneg (by positivity : 0 ≤ Real.exp (-2) * 2 ^ m / (m.factorial : ℝ))]
    have hτC : ‖NormedSpace.exp (τ • twoStatePoissonRates.D)‖ ≤ C := hC τ hτ
    have hτCD : ‖NormedSpace.exp (τ • twoStatePoissonRates.D) * twoStatePoissonRates.D‖ ≤
        C * Dnorm := (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hτC (norm_nonneg _))
    have hpre : 0 ≤ ((m : ℝ) + 1) * (((0 : ℕ) : ℝ) + 1) * ((1 : ℝ) + 1) ^ m *
        ((1 : ℝ) + 1) ^ 0 * (Real.exp (-2) * 2 ^ m / (m.factorial : ℝ)) := by positivity
    have h4 : (((1 : ℝ) + 1) ^ m) * (2 : ℝ) ^ m = (4 : ℝ) ^ m := by rw [← mul_pow]; norm_num
    calc _ ≤ (((m : ℝ) + 1) * (((0 : ℕ) : ℝ) + 1) * ((1 : ℝ) + 1) ^ m * ((1 : ℝ) + 1) ^ 0 *
            (Real.exp (-2) * 2 ^ m / (m.factorial : ℝ))) * (C * (1 + Dnorm)) := by
          have h1 := mul_le_mul_of_nonneg_left (by linarith :
            ‖NormedSpace.exp (τ • twoStatePoissonRates.D)‖ +
              ‖NormedSpace.exp (τ • twoStatePoissonRates.D) * twoStatePoissonRates.D‖ ≤
              C * (1 + Dnorm)) hpre
          linarith
      _ = _ := by
          simp only [Nat.cast_zero, zero_add, mul_one, pow_zero]
          rw [← h4]; ring
  | succ n' => simp [twoStatePoissonSol, twoStatePoissonDeriv, M]

end Witness

end Papers.arxiv_2509_09122
