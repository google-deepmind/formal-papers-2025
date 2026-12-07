module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Gaetano Agazzotti, Jean-Philippe Aguilar,
   "Fast and explicit European option pricing under tempered stable processes", arXiv:2510.01211
   (v2), https://arxiv.org/abs/2510.01211. Original paper copyright (c) 2026 the author(s),
   licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications:
   mathematical statements and proofs translated and formalized in Lean 4; no endorsement by the
   original authors is implied. See README.md.
-/

public import Papers.arxiv_2510_01211.OptionPricingCoeffs

import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Analysis.Complex.Convex
import Mathlib.Analysis.Complex.LocallyUniformLimit
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.Analysis.SpecialFunctions.Gamma.Order
import TauCeti.Analysis.SpecialFunctions.Gamma.Reciprocal.Growth
import TauCeti.Analysis.SpecialFunctions.Gamma.Vertical

/-!
# Analyticity of the Double-Sided Option Pricing Fiber in $b \in \mathbb{C}$

Defines the non-integer complex continuation domain
`fiberAnalyticDomain a = {w : ℂ | ∀ m : ℤ, (a : ℂ) + w ≠ m}`, the complexified fiber term
`tsOptionFiber`, and the Laplace–Kummer tail fiber `laplaceTailFiber`, and proves:

1. `isOpen_fiberAnalyticDomain` and `isPreconnected_fiberAnalyticDomain` ($a + w \notin \mathbb{Z}$
   is an open connected subset of $\mathbb{C}$).
2. `tsOptionFiber_ofReal`: agreement of `tsOptionFiber` at $w = (b : \mathbb{C})$ with
   `tsOptionCoeff a b ubarLam n₁ 1 1 (-y) x₂` for $0 < x_2, y, \underline{\lambda}$.
3. `summable_tsOptionFiber_of_mem` and `analyticOnNhd_tsum_tsOptionFiber`: local uniform
   normal convergence and complex analyticity of $\sum_{n_1 = 0}^\infty F_{n_1}(w)$ on
   `fiberAnalyticDomain a` for $0 < x_2 < \underline{\lambda}$ and $y > 0$.
4. `analyticOnNhd_laplaceTailFiber`: complex analyticity of the Laplace–Kummer tail expression
   on `fiberAnalyticDomain a`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_01211

open Filter Function MeasureTheory Set Topology
open scoped Real Topology

/-! ### Part 1: Elementary complex Gamma, sine, power, and lower-incomplete-Gamma bounds -/

private lemma ascPochhammer_eval_ofReal (r : ℝ) (n : ℕ) :
    (ascPochhammer ℂ n).eval (r : ℂ) = (((ascPochhammer ℝ n).eval r : ℝ) : ℂ) := by
  induction n with
  | zero => simp
  | succ n ih =>
    simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
      Polynomial.eval_X, Polynomial.eval_natCast, ih]
    push_cast; rfl

private lemma differentiable_inv_Gamma : Differentiable ℂ (fun s : ℂ ↦ (Complex.Gamma s)⁻¹) := by
  intro s
  by_cases hs : ∃ n : ℕ, s = -(n : ℂ)
  · obtain ⟨n, rfl⟩ := hs
    exact (Complex.hasDerivAt_inv_Gamma_neg_nat n).differentiableAt
  · exact (Complex.differentiableAt_Gamma s fun n h ↦ hs ⟨n, h⟩).inv
      (Complex.Gamma_ne_zero fun n h ↦ hs ⟨n, h⟩)

private lemma norm_inv_Gamma_le_of_norm_le {s : ℂ} {S : ℝ} (hs : ‖s‖ ≤ S) :
    ‖(Complex.Gamma s)⁻¹‖ ≤ Real.exp (22 * (1 + S) * Real.log (2 + S)) := by
  refine (Complex.norm_inv_Gamma_le_exp_mul_log s).trans (Real.exp_le_exp.mpr ?_)
  have hl1 : 0 ≤ Real.log (2 + ‖s‖) :=
    Real.log_nonneg (by linarith [norm_nonneg s])
  have hl2 : Real.log (2 + ‖s‖) ≤ Real.log (2 + S) :=
    Real.log_le_log (by positivity) (by linarith)
  nlinarith [norm_nonneg s]

private lemma norm_Gamma_mul_Gamma_one_sub (z : ℂ) (hz : ∀ m : ℤ, z ≠ m) :
    ‖Complex.Gamma (1 - z)‖ =
      Real.pi / (‖Complex.sin (Real.pi * z)‖ * ‖Complex.Gamma z‖) := by
  have href := Complex.Gamma_mul_Gamma_one_sub z
  have hsin0 : Complex.sin (Real.pi * z) ≠ 0 := by
    intro h0
    obtain ⟨m, hm⟩ := Complex.sin_eq_zero_iff.mp h0
    apply hz m
    have hmul : (Real.pi : ℂ) * z = (Real.pi : ℂ) * m := by rw [hm]; ring
    exact mul_left_cancel₀ (Complex.ofReal_ne_zero.mpr Real.pi_ne_zero) hmul
  have hGz0 : Complex.Gamma z ≠ 0 :=
    Complex.Gamma_ne_zero fun n hn ↦ hz (-n) (by push_cast; exact hn)
  have hdiv : Complex.Gamma (1 - z) = (Real.pi / Complex.sin (Real.pi * z)) / Complex.Gamma z :=
    eq_div_of_mul_eq hGz0 (by rwa [mul_comm])
  rw [hdiv, norm_div, norm_div, Complex.norm_real, Real.norm_eq_abs, abs_of_pos Real.pi_pos,
    div_div]

private lemma norm_sin_pi_mul_ge_of_dist {z : ℂ} {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ m : ℤ, 2 * δ ≤ ‖z - m‖) :
    2 * δ ≤ ‖Complex.sin (Real.pi * z)‖ := by
  let x : ℝ := z.re
  let y : ℝ := z.im
  have hsplit : Complex.sin (Real.pi * z) =
      ((Real.sin (Real.pi * x) * Real.cosh (Real.pi * y) : ℝ) : ℂ) +
        ((Real.cos (Real.pi * x) * Real.sinh (Real.pi * y) : ℝ) : ℂ) * Complex.I := by
    have hz_eq : (Real.pi : ℂ) * z =
        ((Real.pi * x : ℝ) : ℂ) + ((Real.pi * y : ℝ) : ℂ) * Complex.I := by
      rw [← Complex.re_add_im z]; dsimp [x, y]; push_cast; ring
    rw [hz_eq, Complex.sin_add, Complex.sin_mul_I, Complex.cos_mul_I,
      ← Complex.ofReal_sin, ← Complex.ofReal_cos, ← Complex.ofReal_cosh, ← Complex.ofReal_sinh]
    push_cast; ring
  have hnorm_sq : ‖Complex.sin (Real.pi * z)‖ ^ 2 =
      Real.sin (Real.pi * x) ^ 2 + Real.sinh (Real.pi * y) ^ 2 := by
    rw [hsplit, Complex.sq_norm, Complex.normSq_add_mul_I]
    have hc := Real.cosh_sq (Real.pi * y)
    have hsc := Real.sin_sq_add_cos_sq (Real.pi * x)
    nlinarith
  rcases le_or_gt δ |y| with hy | hy
  · have hsinh : 2 * δ ≤ |Real.sinh (Real.pi * y)| := by
      have h1 : Real.pi * |y| ≤ |Real.sinh (Real.pi * y)| := by
        rcases le_or_gt 0 y with hy0 | hy0
        · rw [abs_of_nonneg hy0,
            abs_of_nonneg (Real.sinh_nonneg_iff.mpr (mul_nonneg Real.pi_pos.le hy0))]
          exact Real.self_le_sinh_iff.mpr (mul_nonneg Real.pi_pos.le hy0)
        · rw [abs_of_neg hy0, ← abs_neg (Real.sinh (Real.pi * y)), ← Real.sinh_neg,
            show -(Real.pi * y) = Real.pi * -y by ring,
            abs_of_nonneg (Real.sinh_nonneg_iff.mpr (by nlinarith [Real.pi_pos]))]
          exact Real.self_le_sinh_iff.mpr (by nlinarith [Real.pi_pos])
      nlinarith [Real.two_le_pi]
    rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), hnorm_sq, ← sq_abs (Real.sinh (Real.pi * y))]
    nlinarith [sq_nonneg (Real.sin (Real.pi * x)), pow_le_pow_left₀ (by positivity) hsinh 2]
  · have hdist_x : ∀ m : ℤ, δ ≤ |x - m| := fun m ↦ by
      have hle : ‖z - (m : ℂ)‖ ≤ |x - m| + |y| := by
        have hzm : z - (m : ℂ) = ((x - m : ℝ) : ℂ) + (y : ℂ) * Complex.I := by
          rw [← Complex.re_add_im z]; dsimp [x, y]; push_cast; ring
        rw [hzm]
        calc ‖((x - m : ℝ) : ℂ) + (y : ℂ) * Complex.I‖
            ≤ ‖((x - m : ℝ) : ℂ)‖ + ‖(y : ℂ) * Complex.I‖ := norm_add_le _ _
          _ = |x - m| + |y| := by
              rw [norm_mul, Complex.norm_I, mul_one, Complex.norm_real, Complex.norm_real,
                Real.norm_eq_abs, Real.norm_eq_abs]
      linarith [hdist m]
    let m₀ : ℤ := round x
    let r : ℝ := |x - m₀|
    have hr_le : r ≤ 1 / 2 := abs_sub_round x
    have hjor : 2 * r ≤ Real.sin (Real.pi * r) :=
      (by field_simp [Real.pi_ne_zero] : 2 * r = 2 / Real.pi * (Real.pi * r)) ▸
        Real.mul_le_sin (by positivity) (by nlinarith [Real.pi_pos])
    have hsin_eq : |Real.sin (Real.pi * x)| = Real.sin (Real.pi * r) := by
      have hnn : 0 ≤ Real.sin (Real.pi * r) :=
        Real.sin_nonneg_of_nonneg_of_le_pi (by positivity) (by nlinarith [Real.pi_pos])
      rw [show Real.pi * x = Real.pi * (x - m₀) + (m₀ : ℝ) * Real.pi by ring,
        Real.sin_add_int_mul_pi, abs_mul, abs_zpow, abs_neg, abs_one, one_zpow, one_mul]
      rcases le_or_gt 0 (x - m₀) with hxm | hxm
      · rw [← abs_of_nonneg hxm, abs_of_nonneg hnn]
      · rw [show Real.pi * (x - m₀) = -(Real.pi * r) by
            dsimp [r]; rw [abs_of_neg hxm]; ring,
          Real.sin_neg, abs_neg, abs_of_nonneg hnn]
    have hsin_ge : 2 * δ ≤ |Real.sin (Real.pi * x)| := by linarith [hdist_x m₀]
    rw [← sq_le_sq₀ (by positivity) (norm_nonneg _), hnorm_sq, ← sq_abs (Real.sin (Real.pi * x))]
    nlinarith [sq_nonneg (Real.sinh (Real.pi * y)), pow_le_pow_left₀ (by positivity) hsin_ge 2]

private lemma abs_ascPochhammer_complex_div_factorial_le (w : ℂ) (n : ℕ) :
    ‖(ascPochhammer ℂ n).eval (-w)‖ / (n.factorial : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil ‖w‖ + n) := by
  let M : ℕ := Nat.ceil ‖w‖
  have hwM : ‖w‖ ≤ M := Nat.le_ceil ‖w‖
  have heval : (ascPochhammer ℂ n).eval (-w) = ∏ k ∈ Finset.range n, (-w + (k : ℂ)) := by
    clear hwM; induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast, Finset.prod_range_succ, ih]
  have hprod_nat : ∏ k ∈ Finset.range n, (M + k) ≤ n.factorial * (M + n).choose n := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    refine (Finset.prod_le_prod (fun k _ ↦ by omega) :
      ∏ k ∈ Finset.range n, (M + k) ≤ ∏ k ∈ Finset.range n, (M + k + 1)).trans_eq ?_
    clear heval; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, ← Nat.add_assoc, Nat.succ_descFactorial_succ, mul_comm]
  have hchoose : (M + n).choose n ≤ 2 ^ (M + n) := by
    rw [← Nat.sum_range_choose (M + n)]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_left n M)))
  rw [div_le_iff₀ (Nat.cast_pos.mpr n.factorial_pos), heval, norm_prod]
  calc ∏ k ∈ Finset.range n, ‖-w + (k : ℂ)‖
      ≤ ∏ k ∈ Finset.range n, ((M + k : ℕ) : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ norm_nonneg _) fun k _ ↦
          (norm_add_le (-w) (k : ℂ)).trans (by
            rw [norm_neg, Complex.norm_natCast]; push_cast; linarith)
    _ = ((∏ k ∈ Finset.range n, (M + k) : ℕ) : ℝ) := by rw [Nat.cast_prod]
    _ ≤ ((n.factorial * (M + n).choose n : ℕ) : ℝ) := by exact_mod_cast hprod_nat
    _ ≤ ((n.factorial * 2 ^ (M + n) : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left _ hchoose
    _ = (2 : ℝ) ^ (M + n) * (n.factorial : ℝ) := by push_cast; ring

private lemma rpow_le_max_inv_pow {x t : ℝ} {K : ℕ} (hx : 0 < x) (ht : |t| ≤ K) :
    x ^ t ≤ (max x x⁻¹) ^ K := by
  let M : ℝ := max x x⁻¹
  have hM1 : 1 ≤ M := by
    rcases le_or_gt 1 x with h | h
    · exact h.trans (le_max_left _ _)
    · exact ((one_le_inv₀ hx).mpr h.le).trans (le_max_right _ _)
  rcases le_or_gt 0 t with ht0 | ht0
  · calc x ^ t ≤ M ^ t := Real.rpow_le_rpow hx.le (le_max_left _ _) ht0
      _ ≤ M ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 ((abs_of_nonneg ht0) ▸ ht)
      _ = M ^ K := Real.rpow_natCast M K
  · calc x ^ t = (x⁻¹) ^ (-t) := by rw [Real.inv_rpow hx.le, ← Real.rpow_neg hx.le, neg_neg]
      _ ≤ M ^ (-t) := Real.rpow_le_rpow (by positivity) (le_max_right _ _) (by linarith)
      _ ≤ M ^ (K : ℝ) := Real.rpow_le_rpow_of_exponent_le hM1 ((abs_of_neg ht0) ▸ ht)
      _ = M ^ K := Real.rpow_natCast M K

private def cLowerSeries (s z : ℂ) : ℂ :=
  ∑' k : ℕ, (-z) ^ k / ((k.factorial : ℂ) * (s + k))

private lemma cLowerSeries_ofReal {s x : ℝ} :
    cLowerSeries (s : ℂ) (x : ℂ) = ((Real.analyticLowerGammaSeries s x : ℝ) : ℂ) := by
  have hs := (Real.hasSum_analyticLowerGammaSeries s x).map Complex.ofRealCLM
    Complex.continuous_ofReal
  rw [Complex.ofRealCLM_apply] at hs
  rw [cLowerSeries]
  refine (tsum_congr fun k ↦ ?_).trans hs.tsum_eq
  simp only [Function.comp_apply, Complex.ofRealCLM_apply, Complex.ofReal_div, Complex.ofReal_pow,
    Complex.ofReal_neg, Complex.ofReal_mul, Complex.ofReal_natCast, Complex.ofReal_add]

private lemma cLowerSeries_norm_le_of_re_ge_one {s z : ℂ} (hs : 1 ≤ s.re) :
    ‖cLowerSeries s z‖ ≤ Real.exp ‖z‖ := by
  have hterm : ∀ k : ℕ, ‖(-z) ^ k / ((k.factorial : ℂ) * (s + k))‖ ≤
      ‖z‖ ^ k / (k.factorial : ℝ) := fun k ↦ by
    have hre : 1 ≤ ‖s + k‖ := hs.trans (by
      have h1 : s.re ≤ (s + k).re := by simp
      exact h1.trans (Complex.re_le_norm _))
    have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
    rw [norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_natCast]
    calc ‖z‖ ^ k / ((k.factorial : ℝ) * ‖s + k‖)
        ≤ ‖z‖ ^ k / ((k.factorial : ℝ) * 1) :=
          div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg _) _) (by positivity)
            (mul_le_mul_of_nonneg_left hre hfac.le)
      _ = ‖z‖ ^ k / (k.factorial : ℝ) := by rw [mul_one]
  have hbd : Summable fun k : ℕ ↦ ‖z‖ ^ k / (k.factorial : ℝ) :=
    Real.summable_pow_div_factorial ‖z‖
  have hsum : Summable fun k : ℕ ↦ ‖(-z) ^ k / ((k.factorial : ℂ) * (s + k))‖ :=
    hbd.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm
  refine (norm_tsum_le_tsum_norm hsum).trans ((Summable.tsum_le_tsum hterm hsum hbd).trans_eq ?_)
  rw [Real.exp_eq_exp_ℝ]
  exact (NormedSpace.expSeries_div_hasSum_exp ‖z‖).tsum_eq

private lemma differentiableOn_cLowerSeries_comp (a : ℝ) (n₁ : ℕ) (z : ℂ) {U : Set ℂ}
    (hU : IsOpen U) {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ w ∈ U, ∀ k : ℕ, δ ≤ ‖((n₁ : ℂ) - (a : ℂ) - w) + k‖) :
    DifferentiableOn ℂ (fun w : ℂ ↦ cLowerSeries ((n₁ : ℂ) - (a : ℂ) - w) z) U := by
  refine Complex.differentiableOn_tsum_of_summable_norm
    ((Real.summable_pow_div_factorial ‖z‖).mul_left δ⁻¹) (fun k w hw ↦ ?_) hU fun k w hw ↦ ?_
  · refine (differentiableAt_const _).div ?_ ?_ |>.differentiableWithinAt
    · exact ((differentiableAt_const _).sub differentiableAt_id).add (differentiableAt_const _)
        |>.const_mul _
    · exact mul_ne_zero (Nat.cast_ne_zero.mpr k.factorial_ne_zero)
        (norm_pos_iff.mp (lt_of_lt_of_le hδ (hdist w hw k)))
  · have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
    rw [norm_div, norm_mul, norm_pow, norm_neg, Complex.norm_natCast]
    calc ‖z‖ ^ k / ((k.factorial : ℝ) * ‖(n₁ : ℂ) - (a : ℂ) - w + k‖)
        ≤ ‖z‖ ^ k / ((k.factorial : ℝ) * δ) :=
          div_le_div_of_nonneg_left (pow_nonneg (norm_nonneg _) _) (mul_pos hfac hδ)
            (mul_le_mul_of_nonneg_left (hdist w hw k) hfac.le)
      _ = δ⁻¹ * (‖z‖ ^ k / (k.factorial : ℝ)) := by ring

/-! ### Part 2: Non-integer domain $\Omega_a$, complexified fiber term, and termwise holomorphy -/

/-- Open connected domain $\Omega_a = \{w \in \mathbb{C} \mid \forall m \in \mathbb{Z},\,
a + w \ne m\}$ for analytic continuation in the negative stability index. -/
def fiberAnalyticDomain (a : ℝ) : Set ℂ :=
  {w : ℂ | ∀ m : ℤ, (a : ℂ) + w ≠ m}

theorem fiberAnalyticDomain_def (a : ℝ) :
    fiberAnalyticDomain a = {w : ℂ | ∀ m : ℤ, (a : ℂ) + w ≠ m} := by
  delta fiberAnalyticDomain; rfl

theorem mem_fiberAnalyticDomain {a : ℝ} {w : ℂ} :
    w ∈ fiberAnalyticDomain a ↔ ∀ m : ℤ, (a : ℂ) + w ≠ m := Iff.rfl

private lemma mem_fiberAnalyticDomain_ball {a : ℝ} {w₀ : ℂ}
    (hw₀ : w₀ ∈ fiberAnalyticDomain a) :
    ∃ δ > 0, Metric.ball w₀ δ ⊆ fiberAnalyticDomain a ∧
      ∀ w ∈ Metric.ball w₀ δ, ∀ m : ℤ, 2 * δ ≤ ‖(a : ℂ) + w - m‖ := by
  let x₀ : ℝ := a + w₀.re
  let m₀ : ℤ := round x₀
  let d₀ : ℝ := max |w₀.im| |x₀ - m₀|
  have hd₀_pos : 0 < d₀ := by
    by_cases him : w₀.im = 0
    · refine lt_max_of_lt_right (abs_pos.mpr fun h ↦ hw₀ m₀ ?_)
      rw [← Complex.re_add_im w₀, him, Complex.ofReal_zero, zero_mul, add_zero,
        ← Complex.ofReal_add, ← Complex.ofReal_intCast]
      exact congrArg Complex.ofReal (sub_eq_zero.mp h)
    · exact lt_max_of_lt_left (abs_pos.mpr him)
  let δ : ℝ := min (1 / 4) (d₀ / 3)
  have hδ : 0 < δ := lt_min (by norm_num) (by positivity)
  have hround_le : ∀ m : ℤ, |x₀ - m₀| ≤ |x₀ - m| := fun m ↦ by
    by_cases hm : m = m₀
    · rw [hm]
    · have h1 : (1 : ℝ) ≤ |(m₀ : ℝ) - m| := by
        have hne : m₀ - m ≠ 0 := sub_ne_zero.mpr (Ne.symm hm)
        exact_mod_cast Int.one_le_abs hne
      have h2 : |(m₀ : ℝ) - m| ≤ |x₀ - m| + |x₀ - m₀| := by
        calc |(m₀ : ℝ) - m| = |(x₀ - m) - (x₀ - m₀)| := by ring_nf
          _ ≤ |x₀ - m| + |x₀ - m₀| := abs_sub _ _
      exact (abs_sub_round x₀).trans (by linarith [abs_sub_round x₀])
  have hdist : ∀ w ∈ Metric.ball w₀ δ, ∀ m : ℤ, 2 * δ ≤ ‖(a : ℂ) + w - m‖ := fun w hw m ↦ by
    have h0 : d₀ ≤ ‖(a : ℂ) + w₀ - m‖ := by
      refine max_le ?_ ?_
      · calc |w₀.im| = |((a : ℂ) + w₀ - m).im| := by simp
          _ ≤ ‖(a : ℂ) + w₀ - m‖ := Complex.abs_im_le_norm _
      · calc |x₀ - m₀| ≤ |x₀ - m| := hround_le m
          _ = |((a : ℂ) + w₀ - m).re| := by simp [x₀]
          _ ≤ ‖(a : ℂ) + w₀ - m‖ := Complex.abs_re_le_norm _
    have hsub : ‖w - w₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
    have htri : ‖(a : ℂ) + w₀ - m‖ ≤ ‖(a : ℂ) + w - m‖ + ‖w - w₀‖ := by
      calc ‖(a : ℂ) + w₀ - m‖ = ‖((a : ℂ) + w - m) - (w - w₀)‖ := by congr 1; ring
        _ ≤ ‖(a : ℂ) + w - m‖ + ‖w - w₀‖ := norm_sub_le _ _
    have h3 : 3 * δ ≤ d₀ := by dsimp [δ]; linarith [min_le_right (1 / 4 : ℝ) (d₀ / 3)]
    linarith
  refine ⟨δ, hδ, fun w hw m hm ↦ ?_, hdist⟩
  have := hdist w hw m
  rw [hm, sub_self, norm_zero] at this
  linarith

theorem isOpen_fiberAnalyticDomain (a : ℝ) : IsOpen (fiberAnalyticDomain a) :=
  isOpen_iff_mem_nhds.mpr fun _ hw₀ ↦
    let ⟨δ, hδ, hsub, _⟩ := mem_fiberAnalyticDomain_ball hw₀
    Metric.mem_nhds_iff.mpr ⟨δ, hδ, hsub⟩

theorem isPreconnected_fiberAnalyticDomain (a : ℝ) :
    IsPreconnected (fiberAnalyticDomain a) := by
  let U_pos : Set ℂ := {z : ℂ | 0 < z.im}
  let U_neg : Set ℂ := {z : ℂ | z.im < 0}
  let w_mid : ℂ := ((1 / 2 - a : ℝ) : ℂ)
  let B : Set ℂ := Metric.ball w_mid (1 / 4)
  have hB_sub : B ⊆ fiberAnalyticDomain a := fun w hw m hm ↦ by
    have h1 : ‖w - w_mid‖ < 1 / 4 := by simpa [B, Metric.mem_ball, dist_eq_norm] using hw
    have h2 : ‖(a : ℂ) + w - m‖ = ‖(1 / 2 - (m : ℂ)) + (w - w_mid)‖ := by
      congr 1; dsimp [w_mid]; push_cast; ring
    have hm12 : 1 / 2 ≤ |(1 / 2 : ℝ) - m| := by
      rcases le_or_gt m 0 with hm0 | hm0
      · have hmR : (m : ℝ) ≤ 0 := Int.cast_nonpos.mpr hm0
        exact le_trans (by linarith) (le_abs_self _)
      · have hmR : (1 : ℝ) ≤ m := by exact_mod_cast hm0
        rw [abs_of_neg (by linarith)]; linarith
    have hnorm12 : 1 / 2 ≤ ‖(1 / 2 : ℂ) - m‖ := by
      have hre : ((1 / 2 : ℂ) - m).re = 1 / 2 - m := by simp
      exact hm12.trans (hre ▸ Complex.abs_re_le_norm _)
    have hlow := norm_sub_le_norm_add ((1 / 2 : ℂ) - m) (w - w_mid)
    rw [← h2, hm, sub_self, norm_zero] at hlow
    linarith
  have hUp_sub : U_pos ⊆ fiberAnalyticDomain a := fun w hw m hm ↦ by
    have him := congrArg Complex.im hm
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.intCast_im] at him
    have : 0 < w.im := hw
    linarith
  have hUn_sub : U_neg ⊆ fiberAnalyticDomain a := fun w hw m hm ↦ by
    have him := congrArg Complex.im hm
    simp only [Complex.add_im, Complex.ofReal_im, zero_add, Complex.intCast_im] at him
    have : w.im < 0 := hw
    linarith
  have hUp_pre : IsPreconnected U_pos := (convex_halfSpace_im_gt 0).isPreconnected
  have hUn_pre : IsPreconnected U_neg := (convex_halfSpace_im_lt 0).isPreconnected
  have hB_pre : IsPreconnected B := (convex_ball w_mid (1 / 4)).isPreconnected
  have hpt1 : w_mid + Complex.I / 8 ∈ U_pos ∩ B := by
    refine ⟨?_, ?_⟩
    · simp [U_pos, w_mid]
    · simp only [B, Metric.mem_ball, dist_eq_norm, add_sub_cancel_left, norm_div, Complex.norm_I]
      norm_num
  have hpt2 : w_mid - Complex.I / 8 ∈ (U_pos ∪ B) ∩ U_neg := by
    refine ⟨Or.inr ?_, ?_⟩
    · simp only [B, Metric.mem_ball, dist_eq_norm, sub_sub_cancel_left, norm_neg, norm_div,
        Complex.norm_I]
      norm_num
    · simp [U_neg, w_mid]
  have hCore : IsPreconnected ((U_pos ∪ B) ∪ U_neg) :=
    (hUp_pre.union' ⟨_, hpt1⟩ hB_pre).union' ⟨_, hpt2⟩ hUn_pre
  have hCore_sub : (U_pos ∪ B) ∪ U_neg ⊆ fiberAnalyticDomain a :=
    Set.union_subset (Set.union_subset hUp_sub hB_sub) hUn_sub
  refine hCore.subset_closure hCore_sub fun w hw ↦ ?_
  rcases lt_trichotomy w.im 0 with him | him | him
  · exact subset_closure (Or.inr him)
  · obtain ⟨δ, hδ, _, _⟩ := mem_fiberAnalyticDomain_ball hw
    rw [Metric.mem_closure_iff]
    intro ε hε
    let r : ℝ := min (δ / 2) (ε / 2)
    have hr : 0 < r := lt_min (by positivity) (by positivity)
    refine ⟨w + (r : ℂ) * Complex.I, Or.inl (Or.inl (by simp [U_pos, him, hr])), ?_⟩
    rw [dist_eq_norm, sub_add_cancel_left, norm_neg, norm_mul, Complex.norm_real, Complex.norm_I,
      mul_one, Real.norm_eq_abs, abs_of_pos hr]
    exact lt_of_le_of_lt (min_le_right (δ / 2) (ε / 2)) (half_lt_self hε)
  · exact subset_closure (Or.inl (Or.inl him))

/-- Complexified $n_1$-th option pricing fiber summand extending
`tsOptionCoeff a b ubarLam n₁ 1 1 (-y) x₂` in $w \in \Omega_a$. -/
def tsOptionFiber (a : ℝ) (w : ℂ) (ubarLam : ℝ) (n₁ : ℕ) (y x₂ : ℝ) : ℂ :=
  ((-1 : ℂ) ^ n₁ / (n₁.factorial : ℂ)) *
    ((ascPochhammer ℂ n₁).eval (-w) *
        (Complex.Gamma (1 - (n₁ : ℂ) + a + w) /
          (Complex.Gamma (1 + a) * Complex.Gamma (-a))) *
        (ubarLam : ℂ) ^ n₁ * (y : ℂ) ^ ((n₁ : ℂ) - a - w) *
        cLowerSeries ((n₁ : ℂ) - a - w) ((y * x₂ : ℝ) : ℂ) +
      (ascPochhammer ℂ n₁).eval (1 + (a : ℂ)) *
        (Complex.Gamma (-1 - (n₁ : ℂ) - a - w) *
          (Complex.Gamma (-a))⁻¹ * (Complex.Gamma (-w))⁻¹) *
        (ubarLam : ℂ) ^ (1 + (n₁ : ℂ) + a + w) * (y : ℂ) ^ (1 + n₁) *
        cLowerSeries (1 + (n₁ : ℂ)) ((y * x₂ : ℝ) : ℂ)) +
    (Complex.Gamma ((n₁ : ℂ) - a - w) * (Complex.Gamma (1 + (n₁ : ℂ) - a))⁻¹ *
        (Complex.Gamma (-w))⁻¹) *
      (ubarLam : ℂ) ^ (-(n₁ : ℂ) + a + w) * (x₂ : ℂ) ^ n₁

theorem tsOptionFiber_ofReal {a b ubarLam y x₂ : ℝ} (hubar : 0 < ubarLam)
    (hx₂ : 0 < x₂) (hy : 0 < y) (n₁ : ℕ) :
    tsOptionFiber a (b : ℂ) ubarLam n₁ y x₂ =
      ((tsOptionCoeff a b ubarLam n₁ 1 1 (-y) x₂ : ℝ) : ℂ) := by
  have hyx : 0 < y * x₂ := mul_pos hy hx₂
  have h1 : (x₂ : ℂ) ^ (-(n₁ : ℂ) + (a : ℂ) + (b : ℂ)) *
      ((y * x₂ : ℝ) : ℂ) ^ ((n₁ : ℂ) - (a : ℂ) - (b : ℂ)) =
      (y : ℂ) ^ ((n₁ : ℂ) - (a : ℂ) - (b : ℂ)) := by
    have hsplit : ((y * x₂ : ℝ) : ℂ) ^ ((n₁ : ℂ) - (a : ℂ) - (b : ℂ)) =
        (y : ℂ) ^ ((n₁ : ℂ) - (a : ℂ) - (b : ℂ)) * (x₂ : ℂ) ^ ((n₁ : ℂ) - (a : ℂ) - (b : ℂ)) := by
      rw [Complex.ofReal_mul]
      exact Complex.mul_cpow_ofReal_nonneg hy.le hx₂.le _
    rw [hsplit, mul_left_comm, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx₂.ne'),
      show (-(n₁ : ℂ) + (a : ℂ) + (b : ℂ)) + ((n₁ : ℂ) - (a : ℂ) - (b : ℂ)) = 0 by ring,
      Complex.cpow_zero, mul_one]
  have h2 : (x₂ : ℂ) ^ (-1 - (n₁ : ℂ)) *
      ((y * x₂ : ℝ) : ℂ) ^ (1 + (n₁ : ℂ)) = (y : ℂ) ^ (1 + (n₁ : ℂ)) := by
    have hsplit : ((y * x₂ : ℝ) : ℂ) ^ (1 + (n₁ : ℂ)) =
        (y : ℂ) ^ (1 + (n₁ : ℂ)) * (x₂ : ℂ) ^ (1 + (n₁ : ℂ)) := by
      rw [Complex.ofReal_mul]
      exact Complex.mul_cpow_ofReal_nonneg hy.le hx₂.le _
    rw [hsplit, mul_left_comm, ← Complex.cpow_add _ _ (Complex.ofReal_ne_zero.mpr hx₂.ne'),
      show (-1 - (n₁ : ℂ)) + (1 + (n₁ : ℂ)) = 0 by ring, Complex.cpow_zero, mul_one]
  have hpoch1 : (ascPochhammer ℂ n₁).eval (-(b : ℂ)) =
      (((ascPochhammer ℝ n₁).eval (-b) : ℝ) : ℂ) := by
    rw [← Complex.ofReal_neg]; exact ascPochhammer_eval_ofReal (-b) n₁
  have hpoch2 : (ascPochhammer ℂ n₁).eval (1 + (a : ℂ)) =
      (((ascPochhammer ℝ n₁).eval (1 + a) : ℝ) : ℂ) := by
    rw [show 1 + (a : ℂ) = ((1 + a : ℝ) : ℂ) by push_cast; rfl]
    exact ascPochhammer_eval_ofReal (1 + a) n₁
  rw [tsOptionCoeff_def, tsOptionCoeffOne_def, tsOptionCoeffTwo_def, tsOptionCoeffThree_def]
  simp only [Nat.cast_one, mul_one, one_ne_zero, and_false, ↓reduceIte, neg_neg,
    Real.analyticLowerGamma_of_pos_right _ hyx]
  have hcL1 :
      ((Real.analyticLowerGammaSeries ((n₁ : ℝ) - a - b) (y * x₂) : ℝ) : ℂ) =
        cLowerSeries ((n₁ : ℂ) - a - b) ((y * x₂ : ℝ) : ℂ) := by
    rw [← cLowerSeries_ofReal]; push_cast; rfl
  have hcL2 :
      ((Real.analyticLowerGammaSeries (1 + (n₁ : ℝ)) (y * x₂) : ℝ) : ℂ) =
        cLowerSeries (1 + (n₁ : ℂ)) ((y * x₂ : ℝ) : ℂ) := by
    rw [← cLowerSeries_ofReal]; push_cast; rfl
  have hrpow_y : (y : ℂ) ^ (1 + n₁) = (y : ℂ) ^ (1 + (n₁ : ℂ)) := by
    rw [show (1 + (n₁ : ℂ)) = ((1 + n₁ : ℕ) : ℂ) by push_cast; rfl, Complex.cpow_natCast]
  have h1' : (x₂ : ℂ) ^ (-(n₁ : ℂ) + (a : ℂ) + (b : ℂ)) *
      ((y : ℂ) * (x₂ : ℂ)) ^ ((n₁ : ℂ) - (a : ℂ) - (b : ℂ)) =
      (y : ℂ) ^ ((n₁ : ℂ) - (a : ℂ) - (b : ℂ)) := by
    simpa [Complex.ofReal_mul] using h1
  have h2' : (x₂ : ℂ) ^ (-1 - (n₁ : ℂ)) *
      ((y : ℂ) * (x₂ : ℂ)) ^ (1 + (n₁ : ℂ)) = (y : ℂ) ^ (1 + (n₁ : ℂ)) := by
    simpa [Complex.ofReal_mul] using h2
  have hr1 :
      (ascPochhammer ℂ n₁).eval (-(b : ℂ)) *
          (Complex.Gamma (1 - (n₁ : ℂ) + a + b) /
            (Complex.Gamma (1 + a) * Complex.Gamma (-a))) *
          (ubarLam : ℂ) ^ n₁ * (y : ℂ) ^ ((n₁ : ℂ) - a - b) *
          cLowerSeries ((n₁ : ℂ) - a - b) ((y * x₂ : ℝ) : ℂ) =
        (((ascPochhammer ℝ n₁).eval (-b) *
            (Real.Gamma (1 - (n₁ : ℝ) + a + b) /
              (Real.Gamma (1 + a) * Real.Gamma (-a))) *
            ubarLam ^ n₁ * x₂ ^ (-(n₁ : ℝ) + a + b) *
            ((y * x₂) ^ ((n₁ : ℝ) - a - b) *
              Real.analyticLowerGammaSeries ((n₁ : ℝ) - a - b) (y * x₂)) : ℝ) : ℂ) := by
    rw [← hcL1]
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_cpow hx₂.le, Complex.ofReal_cpow hyx.le, ← hpoch1,
      ← Complex.Gamma_ofReal]
    push_cast
    rw [← h1']
    ring
  have hr2 :
      (ascPochhammer ℂ n₁).eval (1 + (a : ℂ)) *
          (Complex.Gamma (-1 - (n₁ : ℂ) - a - b) *
            (Complex.Gamma (-a))⁻¹ * (Complex.Gamma (-b))⁻¹) *
          (ubarLam : ℂ) ^ (1 + (n₁ : ℂ) + a + b) * (y : ℂ) ^ (1 + n₁) *
          cLowerSeries (1 + (n₁ : ℂ)) ((y * x₂ : ℝ) : ℂ) =
        (((ascPochhammer ℝ n₁).eval (1 + a) *
            (Real.Gamma (-1 - (n₁ : ℝ) - a - b) /
              (Real.Gamma (-a) * Real.Gamma (-b))) *
            ubarLam ^ (1 + (n₁ : ℝ) + a + b) * x₂ ^ (-1 - (n₁ : ℝ)) *
            ((y * x₂) ^ (1 + (n₁ : ℝ)) *
              Real.analyticLowerGammaSeries (1 + (n₁ : ℝ)) (y * x₂)) : ℝ) : ℂ) := by
    rw [← hcL2]
    simp only [Complex.ofReal_mul, Complex.ofReal_div,
      Complex.ofReal_cpow hubar.le, Complex.ofReal_cpow hx₂.le, Complex.ofReal_cpow hyx.le,
      ← hpoch2, ← Complex.Gamma_ofReal]
    push_cast
    rw [hrpow_y, ← h2', div_eq_mul_inv,
      mul_inv (Complex.Gamma (-(a : ℂ))) (Complex.Gamma (-(b : ℂ)))]
    ring
  have hr3 :
      (Complex.Gamma ((n₁ : ℂ) - a - b) * (Complex.Gamma (1 + (n₁ : ℂ) - a))⁻¹ *
            (Complex.Gamma (-b))⁻¹) *
          (ubarLam : ℂ) ^ (-(n₁ : ℂ) + a + b) * (x₂ : ℂ) ^ n₁ =
        (((Real.Gamma ((n₁ : ℝ) - a - b) /
              (Real.Gamma (1 + (n₁ : ℝ) - a) * Real.Gamma (-b))) *
            ubarLam ^ (-(n₁ : ℝ) + a + b) * x₂ ^ n₁ : ℝ) : ℂ) := by
    simp only [Complex.ofReal_mul, Complex.ofReal_div, Complex.ofReal_pow,
      Complex.ofReal_cpow hubar.le, ← Complex.Gamma_ofReal]
    push_cast
    rw [div_eq_mul_inv, mul_inv (Complex.Gamma (1 + (n₁ : ℂ) - a)) (Complex.Gamma (-(b : ℂ)))]
    ring
  rw [tsOptionFiber, hr1, hr2, hr3]
  push_cast; ring

private lemma differentiableOn_tsOptionFiber_term {a ubarLam y x₂ : ℝ}
    (hubar : 0 < ubarLam) (hy : 0 < y) {U : Set ℂ} (hU : IsOpen U) {δ : ℝ} (hδ : 0 < δ)
    (hdist : ∀ w ∈ U, ∀ m : ℤ, 2 * δ ≤ ‖(a : ℂ) + w - m‖) (n₁ : ℕ) :
    DifferentiableOn ℂ (fun w : ℂ ↦ tsOptionFiber a w ubarLam n₁ y x₂) U := by
  have hG1 : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.Gamma (1 - (n₁ : ℂ) + a + w)) U :=
    fun w hw ↦ ((Complex.differentiableAt_Gamma _ fun k hk ↦ by
      have h := hdist w hw (-(1 : ℤ) + n₁ - k)
      have heq : (a : ℂ) + w - ((-(1 : ℤ) + n₁ - k : ℤ) : ℂ) =
          1 - (n₁ : ℂ) + a + w + k := by push_cast; ring
      rw [heq, hk, neg_add_cancel, norm_zero] at h; linarith).comp w
      (by fun_prop)).differentiableWithinAt
  have hG2 : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.Gamma (-1 - (n₁ : ℂ) - a - w)) U :=
    fun w hw ↦ ((Complex.differentiableAt_Gamma _ fun k hk ↦ by
      have h := hdist w hw ((k : ℤ) - 1 - n₁)
      have heq : (a : ℂ) + w - (((k : ℤ) - 1 - n₁ : ℤ) : ℂ) =
          -(-1 - (n₁ : ℂ) - a - w + k) := by push_cast; ring
      rw [heq, hk, neg_add_cancel, neg_zero, norm_zero] at h; linarith).comp w
      (by fun_prop)).differentiableWithinAt
  have hG3 : DifferentiableOn ℂ (fun w : ℂ ↦ Complex.Gamma ((n₁ : ℂ) - a - w)) U :=
    fun w hw ↦ ((Complex.differentiableAt_Gamma _ fun k hk ↦ by
      have h := hdist w hw ((n₁ + k : ℕ) : ℤ)
      have heq : (a : ℂ) + w - (((n₁ + k : ℕ) : ℤ) : ℂ) =
          -((n₁ : ℂ) - a - w + k) := by push_cast; ring
      rw [heq, hk, neg_add_cancel, neg_zero, norm_zero] at h; linarith).comp w
      (by fun_prop)).differentiableWithinAt
  have hGinv : DifferentiableOn ℂ (fun w : ℂ ↦ (Complex.Gamma (-w))⁻¹) U :=
    (differentiable_inv_Gamma.comp differentiable_neg).differentiableOn
  have hL1 : DifferentiableOn ℂ
      (fun w : ℂ ↦ cLowerSeries ((n₁ : ℂ) - a - w) ((y * x₂ : ℝ) : ℂ)) U :=
    differentiableOn_cLowerSeries_comp a n₁ ((y * x₂ : ℝ) : ℂ) hU (by positivity : 0 < 2 * δ)
      fun w hw k ↦ by
        have h := hdist w hw ((n₁ + k : ℕ) : ℤ)
        have heq : (n₁ : ℂ) - (a : ℂ) - w + (k : ℂ) =
            -((a : ℂ) + w - (((n₁ + k : ℕ) : ℤ) : ℂ)) := by push_cast; ring
        rwa [heq, norm_neg]
  have hPoch : DifferentiableOn ℂ (fun w : ℂ ↦ (ascPochhammer ℂ n₁).eval (-w)) U :=
    ((ascPochhammer ℂ n₁).differentiable.comp differentiable_neg).differentiableOn
  have hy_cp : DifferentiableOn ℂ (fun w : ℂ ↦ (y : ℂ) ^ ((n₁ : ℂ) - a - w)) U :=
    Differentiable.differentiableOn (Differentiable.const_cpow (by fun_prop)
      (Or.inl (Complex.ofReal_ne_zero.mpr hy.ne')))
  have hu2_cp : DifferentiableOn ℂ (fun w : ℂ ↦ (ubarLam : ℂ) ^ (1 + (n₁ : ℂ) + a + w)) U :=
    Differentiable.differentiableOn (Differentiable.const_cpow (by fun_prop)
      (Or.inl (Complex.ofReal_ne_zero.mpr hubar.ne')))
  have hu3_cp : DifferentiableOn ℂ (fun w : ℂ ↦ (ubarLam : ℂ) ^ (-(n₁ : ℂ) + a + w)) U :=
    Differentiable.differentiableOn (Differentiable.const_cpow (by fun_prop)
      (Or.inl (Complex.ofReal_ne_zero.mpr hubar.ne')))
  dsimp only [tsOptionFiber]
  exact ((differentiableOn_const _).mul
    ((((((hPoch.mul (hG1.div_const _)).mul_const _).mul hy_cp).mul hL1).add
      ((((((differentiableOn_const _).mul ((hG2.mul_const _).mul hGinv)).mul hu2_cp).mul_const
        _).mul_const _))))).add
    ((((((hG3.mul_const _).mul hGinv).mul hu3_cp).mul_const _)))

/-! ### Part 3: Local uniform convergence and complex analyticity on $\Omega_a$ -/

private lemma exists_summable_bound_tsOptionFiber {a ubarLam y x₂ : ℝ} (ha : 0 < a)
    (hubar : 0 < ubarLam) (hx₂ : 0 < x₂) (hx₂_lt : x₂ < ubarLam) (hy : 0 < y)
    {w₀ : ℂ} (hw₀ : w₀ ∈ fiberAnalyticDomain a) :
    ∃ δ > 0, Metric.ball w₀ δ ⊆ fiberAnalyticDomain a ∧
      (∀ w ∈ Metric.ball w₀ δ, ∀ m : ℤ, 2 * δ ≤ ‖(a : ℂ) + w - m‖) ∧
      ∃ B : ℕ → ℝ, Summable B ∧ ∀ n₁ : ℕ, ∀ w ∈ Metric.ball w₀ δ,
        ‖tsOptionFiber a w ubarLam n₁ y x₂‖ ≤ B n₁ := by
  obtain ⟨δ, hδ, hsub, hdist⟩ := mem_fiberAnalyticDomain_ball hw₀
  let R : ℝ := max 1 (‖w₀‖ + δ)
  have hR_pos : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  let N₀ : ℕ := Nat.ceil (a + R + 2)
  have hN₀ : a + R + 2 ≤ N₀ := Nat.le_ceil _
  let M₁ : ℕ := Nat.ceil R + 1
  have hRM₁ : R ≤ M₁ := (Nat.le_ceil R).trans (by exact_mod_cast Nat.le_succ _)
  let C_invG : ℝ := Real.exp (22 * (1 + R) * Real.log (2 + R))
  let C_z1 : ℝ := Real.exp (22 * (1 + (N₀ + a + R)) * Real.log (2 + (N₀ + a + R)))
  let C_z2 : ℝ := Real.exp (22 * (1 + (N₀ + 2 + a + R)) * Real.log (2 + (N₀ + 2 + a + R)))
  let C_Gamma : ℝ := Real.pi / (2 * δ)
  let Y_pow : ℝ := (max y y⁻¹) ^ (Nat.ceil (a + R))
  let U_pow₂ : ℝ := (max ubarLam ubarLam⁻¹) ^ (Nat.ceil (1 + a + R))
  let U_pow₃ : ℝ := (max ubarLam ubarLam⁻¹) ^ (Nat.ceil (a + R))
  let A₁ : ℝ := 2 ^ (Nat.ceil R + N₀) * (C_Gamma * C_z1) *
    ‖Complex.Gamma (1 + a) * Complex.Gamma (-a)‖⁻¹ * (ubarLam * y) ^ N₀ * Y_pow *
    Real.exp (y * x₂)
  let A₂ : ℝ := 2 ^ (Nat.ceil (1 + a) + N₀) * (C_Gamma * C_z2) *
    ‖(Complex.Gamma (-a))⁻¹‖ * C_invG * (ubarLam * y) ^ N₀ * y * U_pow₂ * Real.exp (y * x₂)
  let A₃ : ℝ := C_invG * U_pow₃ * ((x₂ / ubarLam) ^ N₀) * (2 * (N₀ + 1 + M₁ : ℝ)) ^ M₁
  let B_tail : ℕ → ℝ := fun k ↦
    A₁ * (2 * ubarLam * y) ^ k / (k.factorial : ℝ) +
      A₂ * (2 * ubarLam * y) ^ k / (k.factorial : ℝ) +
      A₃ * (((k : ℝ) ^ M₁ + 1) * (x₂ / ubarLam) ^ k)
  have hB_tail_sum : Summable B_tail := by
    have hs1 : Summable fun k : ℕ ↦ A₁ * (2 * ubarLam * y) ^ k / (k.factorial : ℝ) :=
      ((Real.summable_pow_div_factorial (2 * ubarLam * y)).mul_left A₁).congr fun k ↦ by ring
    have hs2 : Summable fun k : ℕ ↦ A₂ * (2 * ubarLam * y) ^ k / (k.factorial : ℝ) :=
      ((Real.summable_pow_div_factorial (2 * ubarLam * y)).mul_left A₂).congr fun k ↦ by ring
    have hq_norm : ‖x₂ / ubarLam‖ < 1 := by
      rw [Real.norm_of_nonneg (div_pos hx₂ hubar).le, div_lt_one hubar]; exact hx₂_lt
    have hs3 : Summable fun k : ℕ ↦ A₃ * (((k : ℝ) ^ M₁ + 1) * (x₂ / ubarLam) ^ k) :=
      (((summable_pow_mul_geometric_of_norm_lt_one M₁ hq_norm).add
        (summable_pow_mul_geometric_of_norm_lt_one 0 hq_norm)).mul_left A₃).congr fun k ↦ by
        simp only [pow_zero, one_mul]; ring
    exact (hs1.add hs2).add hs3
  have htail_bd : ∀ k : ℕ, ∀ w ∈ Metric.ball w₀ δ,
      ‖tsOptionFiber a w ubarLam (N₀ + k) y x₂‖ ≤ B_tail k := fun k w hw ↦ by
    let n₁ : ℕ := N₀ + k
    have hwR : ‖w‖ ≤ R := by
      have hmem : ‖w - w₀‖ < δ := by simpa [Metric.mem_ball, dist_eq_norm] using hw
      calc ‖w‖ = ‖(w - w₀) + w₀‖ := by ring_nf
        _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
        _ ≤ δ + ‖w₀‖ := by linarith
        _ = ‖w₀‖ + δ := add_comm _ _
        _ ≤ R := le_max_right _ _
    have hreR : |w.re| ≤ R := (Complex.abs_re_le_norm w).trans hwR
    have hw_neg_G : ‖(Complex.Gamma (-w))⁻¹‖ ≤ C_invG :=
      norm_inv_Gamma_le_of_norm_le (by rwa [norm_neg])
    have hyC : (y : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hy.ne'
    have huC : (ubarLam : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hubar.ne'
    let z₁ : ℂ := ((N₀ : ℂ) - a - w) + k
    have hz₁_eq : (1 - (n₁ : ℂ) + a + w) = 1 - z₁ := by dsimp [z₁, n₁]; push_cast; ring
    have hz₁_dist : ∀ m : ℤ, 2 * δ ≤ ‖z₁ - m‖ := fun m ↦ by
      have h := hdist w hw ((n₁ : ℤ) - m)
      have heq : z₁ - m = -((a : ℂ) + w - (((n₁ : ℤ) - m : ℤ) : ℂ)) := by
        dsimp [z₁, n₁]; push_cast; ring
      rwa [heq, norm_neg]
    have hz₁_ne : ∀ m : ℤ, z₁ ≠ m := fun m hm ↦ by
      have h := hz₁_dist m; rw [hm, sub_self, norm_zero] at h; linarith
    have hz₁_re : 1 ≤ ((N₀ : ℂ) - a - w).re := by
      simp only [Complex.sub_re, Complex.natCast_re, Complex.ofReal_re]
      linarith [(abs_le.mp hreR).2]
    have hG1_bd : ‖Complex.Gamma (1 - (n₁ : ℂ) + a + w)‖ ≤ C_Gamma * C_z1 / (k.factorial : ℝ) := by
      rw [hz₁_eq, norm_Gamma_mul_Gamma_one_sub z₁ hz₁_ne]
      have hsin := norm_sin_pi_mul_ge_of_dist hδ hz₁_dist
      have hsin_pos : 0 < ‖Complex.sin (Real.pi * z₁)‖ := lt_of_lt_of_le (by positivity) hsin
      have hGz0 : Complex.Gamma z₁ ≠ 0 :=
        Complex.Gamma_ne_zero fun m hm ↦ hz₁_ne (-m) (by push_cast; exact hm)
      have hGz_norm_pos : 0 < ‖Complex.Gamma z₁‖ := norm_pos_iff.mpr hGz0
      have hinvG : ‖(Complex.Gamma z₁)⁻¹‖ ≤ C_z1 / (k.factorial : ℝ) := by
        dsimp only [z₁]
        refine (Complex.norm_inv_Gamma_add_natCast_le hz₁_re k).trans ?_
        have hnz : ‖(N₀ : ℂ) - a - w‖ ≤ N₀ + a + R := by
          calc ‖(N₀ : ℂ) - a - w‖ ≤ ‖(N₀ : ℂ) - a‖ + ‖w‖ := norm_sub_le _ _
            _ ≤ (‖(N₀ : ℂ)‖ + ‖(a : ℂ)‖) + ‖w‖ := add_le_add (norm_sub_le _ _) le_rfl
            _ = N₀ + a + ‖w‖ := by
                rw [Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg ha.le]
            _ ≤ N₀ + a + R := by linarith
        exact div_le_div_of_nonneg_right (norm_inv_Gamma_le_of_norm_le hnz) (Nat.cast_nonneg _)
      calc Real.pi / (‖Complex.sin (Real.pi * z₁)‖ * ‖Complex.Gamma z₁‖)
          = (Real.pi / ‖Complex.sin (Real.pi * z₁)‖) * ‖(Complex.Gamma z₁)⁻¹‖ := by
              rw [norm_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
        _ ≤ C_Gamma * (C_z1 / (k.factorial : ℝ)) :=
              mul_le_mul (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hsin)
                hinvG (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have ht1_bd : ‖((-1 : ℂ) ^ n₁ / (n₁.factorial : ℂ)) *
        ((ascPochhammer ℂ n₁).eval (-w) *
          (Complex.Gamma (1 - (n₁ : ℂ) + a + w) /
            (Complex.Gamma (1 + a) * Complex.Gamma (-a))) *
          (ubarLam : ℂ) ^ n₁ * (y : ℂ) ^ ((n₁ : ℂ) - a - w) *
          cLowerSeries ((n₁ : ℂ) - a - w) ((y * x₂ : ℝ) : ℂ))‖ ≤
        A₁ * (2 * ubarLam * y) ^ k / (k.factorial : ℝ) := by
      have hpoch := (abs_ascPochhammer_complex_div_factorial_le w n₁).trans
        (pow_le_pow_right₀ (by norm_num) (Nat.add_le_add_right (Nat.ceil_mono hwR) n₁))
      have hy_split : (y : ℂ) ^ ((n₁ : ℂ) - a - w) =
          (y : ℂ) ^ (n₁ : ℂ) * (y : ℂ) ^ (-(a : ℂ) - w) := by
        rw [← Complex.cpow_add _ _ hyC]; congr 1; ring
      have hy_rpow : ‖(y : ℂ) ^ (-(a : ℂ) - w)‖ ≤ Y_pow := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hy]
        exact rpow_le_max_inv_pow hy (by
          simp only [Complex.sub_re, Complex.neg_re, Complex.ofReal_re]
          exact abs_le.mpr ⟨by linarith [(abs_le.mp hreR).2],
            by linarith [(abs_le.mp hreR).1]⟩ |>.trans (Nat.le_ceil _))
      have hcL : ‖cLowerSeries ((n₁ : ℂ) - a - w) ((y * x₂ : ℝ) : ℂ)‖ ≤ Real.exp (y * x₂) := by
        refine (cLowerSeries_norm_le_of_re_ge_one (by
          simp only [Complex.sub_re, Complex.natCast_re, Complex.ofReal_re]
          have : (N₀ : ℝ) ≤ n₁ := by exact_mod_cast Nat.le_add_right N₀ k
          linarith [(abs_le.mp hreR).2])).trans_eq ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (mul_pos hy hx₂).le]
      rw [hy_split, Complex.cpow_natCast]
      simp only [norm_mul, norm_div, norm_pow, norm_neg, norm_one, one_pow, one_div,
        Complex.norm_natCast, Complex.norm_real, Real.norm_of_nonneg hubar.le,
        Real.norm_of_nonneg hy.le]
      have hrew : (n₁.factorial : ℝ)⁻¹ * (‖(ascPochhammer ℂ n₁).eval (-w)‖ *
          (‖Complex.Gamma (1 - (n₁ : ℂ) + a + w)‖ /
            (‖Complex.Gamma (1 + a)‖ * ‖Complex.Gamma (-a)‖)) *
          ubarLam ^ n₁ * (y ^ n₁ * ‖(y : ℂ) ^ (-(a : ℂ) - w)‖) *
          ‖cLowerSeries ((n₁ : ℂ) - a - w) ((y * x₂ : ℝ) : ℂ)‖) =
        (‖(ascPochhammer ℂ n₁).eval (-w)‖ / (n₁.factorial : ℝ)) *
          ‖Complex.Gamma (1 - (n₁ : ℂ) + a + w)‖ *
          ‖Complex.Gamma (1 + a) * Complex.Gamma (-a)‖⁻¹ *
          (ubarLam * y) ^ n₁ * ‖(y : ℂ) ^ (-(a : ℂ) - w)‖ *
          ‖cLowerSeries ((n₁ : ℂ) - a - w) ((y * x₂ : ℝ) : ℂ)‖ := by
        rw [← norm_mul (Complex.Gamma (1 + a)) (Complex.Gamma (-a)), mul_pow]; ring
      rw [hrew]
      calc (‖(ascPochhammer ℂ n₁).eval (-w)‖ / (n₁.factorial : ℝ)) *
            ‖Complex.Gamma (1 - (n₁ : ℂ) + a + w)‖ *
            ‖Complex.Gamma (1 + a) * Complex.Gamma (-a)‖⁻¹ *
            (ubarLam * y) ^ n₁ * ‖(y : ℂ) ^ (-(a : ℂ) - w)‖ *
            ‖cLowerSeries ((n₁ : ℂ) - a - w) ((y * x₂ : ℝ) : ℂ)‖
          ≤ (2 : ℝ) ^ (Nat.ceil R + n₁) * (C_Gamma * C_z1 / (k.factorial : ℝ)) *
              ‖Complex.Gamma (1 + a) * Complex.Gamma (-a)‖⁻¹ *
              (ubarLam * y) ^ n₁ * Y_pow * Real.exp (y * x₂) := by gcongr
        _ = A₁ * (2 * ubarLam * y) ^ k / (k.factorial : ℝ) := by
              dsimp only [A₁, n₁]
              rw [← add_assoc, pow_add, pow_add (ubarLam * y) N₀ k, mul_pow, mul_pow]; ring
    let z₂ : ℂ := ((N₀ + 2 : ℂ) + a + w) + k
    have hz₂_eq : (-1 - (n₁ : ℂ) - a - w) = 1 - z₂ := by dsimp [z₂, n₁]; push_cast; ring
    have hz₂_dist : ∀ m : ℤ, 2 * δ ≤ ‖z₂ - m‖ := fun m ↦ by
      have h := hdist w hw (m - (n₁ : ℤ) - 2)
      have heq : z₂ - m = (a : ℂ) + w - ((m - (n₁ : ℤ) - 2 : ℤ) : ℂ) := by
        dsimp [z₂, n₁]; push_cast; ring
      rwa [heq]
    have hz₂_ne : ∀ m : ℤ, z₂ ≠ m := fun m hm ↦ by
      have h := hz₂_dist m; rw [hm, sub_self, norm_zero] at h; linarith
    have hz₂_re : 1 ≤ ((N₀ + 2 : ℂ) + a + w).re := by
      simp only [Complex.add_re, Complex.natCast_re, Complex.ofReal_re]
      norm_num; linarith [(abs_le.mp hreR).1]
    have hG2_bd : ‖Complex.Gamma (-1 - (n₁ : ℂ) - a - w)‖ ≤
        C_Gamma * C_z2 / (k.factorial : ℝ) := by
      rw [hz₂_eq, norm_Gamma_mul_Gamma_one_sub z₂ hz₂_ne]
      have hsin := norm_sin_pi_mul_ge_of_dist hδ hz₂_dist
      have hinvG : ‖(Complex.Gamma z₂)⁻¹‖ ≤ C_z2 / (k.factorial : ℝ) := by
        dsimp only [z₂]
        refine (Complex.norm_inv_Gamma_add_natCast_le hz₂_re k).trans ?_
        have hnz : ‖(N₀ + 2 : ℂ) + a + w‖ ≤ N₀ + 2 + a + R := by
          calc ‖(N₀ + 2 : ℂ) + a + w‖ ≤ ‖(N₀ : ℂ) + 2‖ + ‖(a : ℂ)‖ + ‖w‖ :=
                (norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)
            _ ≤ N₀ + 2 + a + R := by
                have hN2 : ‖(N₀ : ℂ) + 2‖ ≤ N₀ + 2 :=
                  (norm_add_le (N₀ : ℂ) 2).trans (by rw [Complex.norm_natCast]; norm_num)
                rw [Complex.norm_real, Real.norm_of_nonneg ha.le]; linarith
        exact div_le_div_of_nonneg_right (norm_inv_Gamma_le_of_norm_le hnz) (Nat.cast_nonneg _)
      calc Real.pi / (‖Complex.sin (Real.pi * z₂)‖ * ‖Complex.Gamma z₂‖)
          = (Real.pi / ‖Complex.sin (Real.pi * z₂)‖) * ‖(Complex.Gamma z₂)⁻¹‖ := by
              rw [norm_inv, div_eq_mul_inv, div_eq_mul_inv, mul_inv]; ring
        _ ≤ C_Gamma * (C_z2 / (k.factorial : ℝ)) :=
              mul_le_mul (div_le_div_of_nonneg_left Real.pi_pos.le (by positivity) hsin)
                hinvG (norm_nonneg _) (by positivity)
        _ = _ := by ring
    have ht2_bd : ‖((-1 : ℂ) ^ n₁ / (n₁.factorial : ℂ)) *
        ((ascPochhammer ℂ n₁).eval (1 + (a : ℂ)) *
          (Complex.Gamma (-1 - (n₁ : ℂ) - a - w) *
            (Complex.Gamma (-a))⁻¹ * (Complex.Gamma (-w))⁻¹) *
          (ubarLam : ℂ) ^ (1 + (n₁ : ℂ) + a + w) * (y : ℂ) ^ (1 + n₁) *
          cLowerSeries (1 + (n₁ : ℂ)) ((y * x₂ : ℝ) : ℂ))‖ ≤
        A₂ * (2 * ubarLam * y) ^ k / (k.factorial : ℝ) := by
      have hpoch := abs_ascPochhammer_complex_div_factorial_le (-(1 + (a : ℂ))) n₁
      rw [neg_neg, norm_neg, show ‖1 + (a : ℂ)‖ = 1 + a by
        rw [show (1 : ℂ) + a = ((1 + a : ℝ) : ℂ) by push_cast; rfl, Complex.norm_real,
          Real.norm_of_nonneg (by linarith)]] at hpoch
      have hu_split : (ubarLam : ℂ) ^ (1 + (n₁ : ℂ) + a + w) =
          (ubarLam : ℂ) ^ (n₁ : ℂ) * (ubarLam : ℂ) ^ (1 + (a : ℂ) + w) := by
        rw [← Complex.cpow_add _ _ huC]; congr 1; ring
      have hu_rpow : ‖(ubarLam : ℂ) ^ (1 + (a : ℂ) + w)‖ ≤ U_pow₂ := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hubar]
        exact rpow_le_max_inv_pow hubar (by
          simp only [Complex.add_re, Complex.one_re, Complex.ofReal_re]
          exact abs_le.mpr ⟨by linarith [(abs_le.mp hreR).1],
            by linarith [(abs_le.mp hreR).2]⟩ |>.trans (Nat.le_ceil _))
      have hcL : ‖cLowerSeries (1 + (n₁ : ℂ)) ((y * x₂ : ℝ) : ℂ)‖ ≤ Real.exp (y * x₂) := by
        refine (cLowerSeries_norm_le_of_re_ge_one (by simp)).trans_eq ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (mul_pos hy hx₂).le]
      rw [norm_mul, norm_mul, norm_mul, norm_mul, norm_mul, norm_div, norm_pow, norm_neg,
        norm_one, one_pow, one_div, Complex.norm_natCast, norm_mul, norm_mul,
        hu_split, norm_mul, Complex.cpow_natCast, norm_pow, Complex.norm_real,
        Real.norm_of_nonneg hubar.le, norm_pow, Complex.norm_real, Real.norm_of_nonneg hy.le,
        pow_add y 1 n₁, pow_one]
      have hrew : (n₁.factorial : ℝ)⁻¹ * (‖(ascPochhammer ℂ n₁).eval (1 + (a : ℂ))‖ *
          (‖Complex.Gamma (-1 - (n₁ : ℂ) - a - w)‖ *
            ‖(Complex.Gamma (-a))⁻¹‖ * ‖(Complex.Gamma (-w))⁻¹‖) *
          (ubarLam ^ n₁ * ‖(ubarLam : ℂ) ^ (1 + (a : ℂ) + w)‖) * (y * y ^ n₁) *
          ‖cLowerSeries (1 + (n₁ : ℂ)) ((y * x₂ : ℝ) : ℂ)‖) =
        (‖(ascPochhammer ℂ n₁).eval (1 + (a : ℂ))‖ / (n₁.factorial : ℝ)) *
          ‖Complex.Gamma (-1 - (n₁ : ℂ) - a - w)‖ * ‖(Complex.Gamma (-a))⁻¹‖ *
          ‖(Complex.Gamma (-w))⁻¹‖ * (ubarLam * y) ^ n₁ * y *
          ‖(ubarLam : ℂ) ^ (1 + (a : ℂ) + w)‖ *
          ‖cLowerSeries (1 + (n₁ : ℂ)) ((y * x₂ : ℝ) : ℂ)‖ := by
        rw [mul_pow]; ring
      rw [hrew]
      calc (‖(ascPochhammer ℂ n₁).eval (1 + (a : ℂ))‖ / (n₁.factorial : ℝ)) *
            ‖Complex.Gamma (-1 - (n₁ : ℂ) - a - w)‖ * ‖(Complex.Gamma (-a))⁻¹‖ *
            ‖(Complex.Gamma (-w))⁻¹‖ * (ubarLam * y) ^ n₁ * y *
            ‖(ubarLam : ℂ) ^ (1 + (a : ℂ) + w)‖ *
            ‖cLowerSeries (1 + (n₁ : ℂ)) ((y * x₂ : ℝ) : ℂ)‖
          ≤ (2 : ℝ) ^ (Nat.ceil (1 + a) + n₁) * (C_Gamma * C_z2 / (k.factorial : ℝ)) *
              ‖(Complex.Gamma (-a))⁻¹‖ * C_invG * (ubarLam * y) ^ n₁ * y * U_pow₂ *
              Real.exp (y * x₂) := by gcongr
        _ = A₂ * (2 * ubarLam * y) ^ k / (k.factorial : ℝ) := by
              dsimp only [A₂, n₁]
              rw [← add_assoc, pow_add, pow_add (ubarLam * y) N₀ k, mul_pow, mul_pow]; ring
    have ht3_bd : ‖(Complex.Gamma ((n₁ : ℂ) - a - w) * (Complex.Gamma (1 + (n₁ : ℂ) - a))⁻¹ *
          (Complex.Gamma (-w))⁻¹) *
        (ubarLam : ℂ) ^ (-(n₁ : ℂ) + a + w) * (x₂ : ℂ) ^ n₁‖ ≤
        A₃ * (((k : ℝ) ^ M₁ + 1) * (x₂ / ubarLam) ^ k) := by
      have hu3_re : 2 ≤ ((n₁ : ℂ) - a - w).re := by
        simp only [Complex.sub_re, Complex.natCast_re, Complex.ofReal_re]
        have : (N₀ : ℝ) ≤ n₁ := by exact_mod_cast Nat.le_add_right N₀ k
        linarith [(abs_le.mp hreR).2]
      have hs_ge2 : 2 ≤ 1 + (n₁ : ℝ) - a := by
        have : (N₀ : ℝ) ≤ n₁ := by exact_mod_cast Nat.le_add_right N₀ k
        linarith
      have hG3_le : ‖Complex.Gamma ((n₁ : ℂ) - a - w) * (Complex.Gamma (1 + (n₁ : ℂ) - a))⁻¹‖ ≤
          (2 * (N₀ + 1 + M₁ : ℝ)) ^ M₁ * ((k : ℝ) ^ M₁ + 1) := by
        have hGs_pos : 0 < Real.Gamma (1 + (n₁ : ℝ) - a) := Real.Gamma_pos_of_pos (by linarith)
        have hGs_ge1 : 1 ≤ Real.Gamma (1 + (n₁ : ℝ) - a) :=
          calc (1 : ℝ) = Real.Gamma 2 := Real.Gamma_two.symm
            _ ≤ Real.Gamma (1 + (n₁ : ℝ) - a) :=
                Real.Gamma_strictMonoOn_Ici.monotoneOn Set.self_mem_Ici hs_ge2 hs_ge2
        have hGnum_le : Real.Gamma ((n₁ : ℝ) - a - w.re) ≤
            Real.Gamma (1 + (n₁ : ℝ) - a + M₁) :=
          Real.Gamma_strictMonoOn_Ici.monotoneOn (by simpa using hu3_re)
            (by simp; linarith) (by linarith [(abs_le.mp hreR).1])
        have hprod_eq := Real.prod_range_add_mul_Gamma (by linarith : 0 < 1 + (n₁ : ℝ) - a) M₁
        have hpoly : ∏ j ∈ Finset.range M₁, (1 + (n₁ : ℝ) - a + j) ≤
            ((N₀ + 1 + M₁ : ℝ) * (k + 1 : ℝ)) ^ M₁ := by
          calc ∏ j ∈ Finset.range M₁, (1 + (n₁ : ℝ) - a + j)
              ≤ ∏ _ ∈ Finset.range M₁, ((N₀ + 1 + M₁ : ℝ) * (k + 1 : ℝ)) := by
                refine Finset.prod_le_prod₀ (fun _ _ ↦ by linarith) fun j hj ↦ ?_
                have hj_lt : (j : ℝ) < M₁ := by exact_mod_cast Finset.mem_range.mp hj
                have hn1_eq : (n₁ : ℝ) = N₀ + k := by dsimp [n₁]; push_cast; ring
                have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
                have hN0 : (1 : ℝ) ≤ N₀ := by linarith
                nlinarith
            _ = ((N₀ + 1 + M₁ : ℝ) * (k + 1 : ℝ)) ^ M₁ := by
                rw [Finset.prod_const, Finset.card_range]
        have hk_pow : (k + 1 : ℝ) ^ M₁ ≤ 2 ^ M₁ * ((k : ℝ) ^ M₁ + 1) := by
          have hle : k + 1 ≤ 2 * max (k : ℝ) 1 := by
            have hk0 : (0 : ℝ) ≤ k := Nat.cast_nonneg k
            linarith [le_max_left (k : ℝ) 1, le_max_right (k : ℝ) 1]
          calc (k + 1 : ℝ) ^ M₁ ≤ (2 * max (k : ℝ) 1) ^ M₁ := pow_le_pow_left₀ (by positivity) hle _
            _ = 2 ^ M₁ * (max (k : ℝ) 1) ^ M₁ := mul_pow _ _ _
            _ ≤ 2 ^ M₁ * ((k : ℝ) ^ M₁ + 1) := by
                gcongr
                rcases le_total (k : ℝ) 1 with h | h
                · rw [max_eq_right h, one_pow]
                  linarith [pow_nonneg (Nat.cast_nonneg k : (0 : ℝ) ≤ k) M₁]
                · rw [max_eq_left h]; linarith
        rw [norm_mul, show (1 + (n₁ : ℂ) - a) = ((1 + (n₁ : ℝ) - a : ℝ) : ℂ) by push_cast; ring,
          Complex.Gamma_ofReal, norm_inv, Complex.norm_real, Real.norm_of_nonneg hGs_pos.le]
        calc ‖Complex.Gamma ((n₁ : ℂ) - a - w)‖ * (Real.Gamma (1 + (n₁ : ℝ) - a))⁻¹
            ≤ Real.Gamma ((n₁ : ℂ) - a - w).re * (Real.Gamma (1 + (n₁ : ℝ) - a))⁻¹ := by
              gcongr; exact Complex.norm_Gamma_le_Gamma_re (by linarith)
          _ = Real.Gamma ((n₁ : ℝ) - a - w.re) / Real.Gamma (1 + (n₁ : ℝ) - a) := by
              simp [div_eq_mul_inv]
          _ ≤ Real.Gamma (1 + (n₁ : ℝ) - a + M₁) / Real.Gamma (1 + (n₁ : ℝ) - a) := by
              gcongr
          _ = ∏ j ∈ Finset.range M₁, (1 + (n₁ : ℝ) - a + j) := by
              rw [← hprod_eq, mul_div_cancel_right₀ _ hGs_pos.ne']
          _ ≤ ((N₀ + 1 + M₁ : ℝ) * (k + 1 : ℝ)) ^ M₁ := hpoly
          _ = (N₀ + 1 + M₁ : ℝ) ^ M₁ * (k + 1 : ℝ) ^ M₁ := mul_pow _ _ _
          _ ≤ (N₀ + 1 + M₁ : ℝ) ^ M₁ * (2 ^ M₁ * ((k : ℝ) ^ M₁ + 1)) := by gcongr
          _ = (2 * (N₀ + 1 + M₁ : ℝ)) ^ M₁ * ((k : ℝ) ^ M₁ + 1) := by rw [mul_pow]; ring
      have hu3_split : (ubarLam : ℂ) ^ (-(n₁ : ℂ) + a + w) =
          (ubarLam : ℂ) ^ (-(n₁ : ℂ)) * (ubarLam : ℂ) ^ ((a : ℂ) + w) := by
        rw [← Complex.cpow_add _ _ huC]; congr 1; ring
      have hu3_rpow : ‖(ubarLam : ℂ) ^ ((a : ℂ) + w)‖ ≤ U_pow₃ := by
        rw [Complex.norm_cpow_eq_rpow_re_of_pos hubar]
        exact rpow_le_max_inv_pow hubar (by
          simp only [Complex.add_re, Complex.ofReal_re]
          exact abs_le.mpr ⟨by linarith [(abs_le.mp hreR).1],
            by linarith [(abs_le.mp hreR).2]⟩ |>.trans (Nat.le_ceil _))
      have hun_norm : ‖(ubarLam : ℂ) ^ (-(n₁ : ℂ))‖ = (ubarLam⁻¹) ^ n₁ := by
        rw [Complex.cpow_neg, Complex.cpow_natCast, norm_inv, norm_pow, Complex.norm_real,
          Real.norm_of_nonneg hubar.le, inv_pow]
      rw [norm_mul, norm_mul, norm_mul, hu3_split, norm_mul ((ubarLam : ℂ) ^ (-(n₁ : ℂ))),
        hun_norm, norm_pow, Complex.norm_real, Real.norm_of_nonneg hx₂.le]
      calc ‖Complex.Gamma ((n₁ : ℂ) - a - w) * (Complex.Gamma (1 + (n₁ : ℂ) - a))⁻¹‖ *
            ‖(Complex.Gamma (-w))⁻¹‖ *
            (ubarLam⁻¹ ^ n₁ * ‖(ubarLam : ℂ) ^ ((a : ℂ) + w)‖) * x₂ ^ n₁
          ≤ ((2 * (N₀ + 1 + M₁ : ℝ)) ^ M₁ * ((k : ℝ) ^ M₁ + 1)) * C_invG *
              (ubarLam⁻¹ ^ n₁ * U_pow₃) * x₂ ^ n₁ := by gcongr
        _ = A₃ * (((k : ℝ) ^ M₁ + 1) * (x₂ / ubarLam) ^ k) := by
              dsimp only [A₃, n₁]
              rw [pow_add (ubarLam⁻¹) N₀ k, pow_add x₂ N₀ k, div_pow, div_pow,
                div_eq_mul_inv, div_eq_mul_inv, ← inv_pow, ← inv_pow]
              ring
    dsimp only [tsOptionFiber, B_tail]
    calc ‖_‖ ≤ ‖((-1 : ℂ) ^ n₁ / (n₁.factorial : ℂ)) *
          ((ascPochhammer ℂ n₁).eval (-w) *
              (Complex.Gamma (1 - (n₁ : ℂ) + a + w) /
                (Complex.Gamma (1 + a) * Complex.Gamma (-a))) *
              (ubarLam : ℂ) ^ n₁ * (y : ℂ) ^ ((n₁ : ℂ) - a - w) *
              cLowerSeries ((n₁ : ℂ) - a - w) ((y * x₂ : ℝ) : ℂ) +
            (ascPochhammer ℂ n₁).eval (1 + (a : ℂ)) *
              (Complex.Gamma (-1 - (n₁ : ℂ) - a - w) *
                (Complex.Gamma (-a))⁻¹ * (Complex.Gamma (-w))⁻¹) *
              (ubarLam : ℂ) ^ (1 + (n₁ : ℂ) + a + w) * (y : ℂ) ^ (1 + n₁) *
              cLowerSeries (1 + (n₁ : ℂ)) ((y * x₂ : ℝ) : ℂ))‖ +
          ‖(Complex.Gamma ((n₁ : ℂ) - a - w) * (Complex.Gamma (1 + (n₁ : ℂ) - a))⁻¹ *
              (Complex.Gamma (-w))⁻¹) *
            (ubarLam : ℂ) ^ (-(n₁ : ℂ) + a + w) * (x₂ : ℂ) ^ n₁‖ := norm_add_le _ _
      _ ≤ (‖((-1 : ℂ) ^ n₁ / (n₁.factorial : ℂ)) *
            ((ascPochhammer ℂ n₁).eval (-w) *
              (Complex.Gamma (1 - (n₁ : ℂ) + a + w) /
                (Complex.Gamma (1 + a) * Complex.Gamma (-a))) *
              (ubarLam : ℂ) ^ n₁ * (y : ℂ) ^ ((n₁ : ℂ) - a - w) *
              cLowerSeries ((n₁ : ℂ) - a - w) ((y * x₂ : ℝ) : ℂ))‖ +
          ‖((-1 : ℂ) ^ n₁ / (n₁.factorial : ℂ)) *
            ((ascPochhammer ℂ n₁).eval (1 + (a : ℂ)) *
              (Complex.Gamma (-1 - (n₁ : ℂ) - a - w) *
                (Complex.Gamma (-a))⁻¹ * (Complex.Gamma (-w))⁻¹) *
              (ubarLam : ℂ) ^ (1 + (n₁ : ℂ) + a + w) * (y : ℂ) ^ (1 + n₁) *
              cLowerSeries (1 + (n₁ : ℂ)) ((y * x₂ : ℝ) : ℂ))‖) +
          ‖(Complex.Gamma ((n₁ : ℂ) - a - w) * (Complex.Gamma (1 + (n₁ : ℂ) - a))⁻¹ *
              (Complex.Gamma (-w))⁻¹) *
            (ubarLam : ℂ) ^ (-(n₁ : ℂ) + a + w) * (x₂ : ℂ) ^ n₁‖ := by
              rw [mul_add]; exact add_le_add (norm_add_le _ _) le_rfl
      _ ≤ _ := add_le_add (add_le_add ht1_bd ht2_bd) ht3_bd
  have hhead : ∀ n₁ : ℕ, ∃ C₀ : ℝ, ∀ w ∈ Metric.ball w₀ (δ / 2),
      ‖tsOptionFiber a w ubarLam n₁ y x₂‖ ≤ C₀ := fun n₁ ↦ by
    have hcont := (differentiableOn_tsOptionFiber_term (x₂ := x₂) hubar hy Metric.isOpen_ball
        hδ hdist n₁).continuousOn.mono (Metric.closedBall_subset_ball (half_lt_self hδ))
    obtain ⟨w₁, _, hw₁_max⟩ := (isCompact_closedBall w₀ (δ / 2)).exists_isMaxOn
      ⟨w₀, Metric.mem_closedBall_self (by positivity)⟩ hcont.norm
    exact ⟨‖tsOptionFiber a w₁ ubarLam n₁ y x₂‖, fun w hw ↦
      hw₁_max (Metric.ball_subset_closedBall hw)⟩
  choose B_head hB_head using hhead
  let B : ℕ → ℝ := fun n₁ ↦ if n₁ < N₀ then B_head n₁ else B_tail (n₁ - N₀)
  have hB_sum : Summable B := by
    rw [← summable_nat_add_iff N₀]
    refine hB_tail_sum.congr fun k ↦ ?_
    simp [B, show ¬(k + N₀ < N₀) by omega]
  refine ⟨δ / 2, half_pos hδ, (Metric.ball_subset_ball (half_lt_self hδ).le).trans hsub,
    fun w hw m ↦ (by linarith : 2 * (δ / 2) ≤ 2 * δ).trans
      (hdist w (Metric.ball_subset_ball (half_lt_self hδ).le hw) m),
    B, hB_sum, fun n₁ w hw ↦ ?_⟩
  dsimp only [B]
  split_ifs with hlt
  · exact hB_head n₁ w hw
  · have hn₁_eq : N₀ + (n₁ - N₀) = n₁ := by omega
    conv_lhs => rw [← hn₁_eq]
    exact htail_bd (n₁ - N₀) w (Metric.ball_subset_ball (half_lt_self hδ).le hw)

theorem summable_tsOptionFiber_of_mem {a ubarLam y x₂ : ℝ} (ha : 0 < a)
    (hubar : 0 < ubarLam) (hx₂ : 0 < x₂) (hx₂_lt : x₂ < ubarLam) (hy : 0 < y)
    {w : ℂ} (hw : w ∈ fiberAnalyticDomain a) :
    Summable fun n₁ : ℕ ↦ tsOptionFiber a w ubarLam n₁ y x₂ := by
  obtain ⟨δ, hδ, _, _, B, hB_sum, hbd⟩ :=
    exists_summable_bound_tsOptionFiber ha hubar hx₂ hx₂_lt hy hw
  exact Summable.of_norm_bounded hB_sum fun n₁ ↦ hbd n₁ w (Metric.mem_ball_self hδ)

theorem analyticOnNhd_tsum_tsOptionFiber {a ubarLam y x₂ : ℝ} (ha : 0 < a)
    (hubar : 0 < ubarLam) (hx₂ : 0 < x₂) (hx₂_lt : x₂ < ubarLam) (hy : 0 < y) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦ ∑' n₁ : ℕ, tsOptionFiber a w ubarLam n₁ y x₂)
      (fiberAnalyticDomain a) := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_fiberAnalyticDomain a)
  intro w₀ hw₀
  obtain ⟨δ, hδ, _, hdist_sub, B, hB_sum, hbd⟩ :=
    exists_summable_bound_tsOptionFiber ha hubar hx₂ hx₂_lt hy hw₀
  have hdiff_ball : DifferentiableOn ℂ (fun w : ℂ ↦ ∑' n₁ : ℕ, tsOptionFiber a w ubarLam n₁ y x₂)
      (Metric.ball w₀ δ) :=
    Complex.differentiableOn_tsum_of_summable_norm hB_sum
      (fun n₁ ↦ differentiableOn_tsOptionFiber_term hubar hy Metric.isOpen_ball hδ
        hdist_sub n₁) Metric.isOpen_ball hbd
  exact (hdiff_ball.differentiableAt (Metric.ball_mem_nhds w₀ hδ)).differentiableWithinAt

/-- Complexified Laplace–Kummer tail fiber obtained after integrating $t \in (y, \infty)$:
$(-\Gamma(-a)\Gamma(1+a))^{-1}$ times $\int_0^\infty \frac{e^{-(x_2 + u) y}}{x_2 + u}
u^a (\underline{\lambda} + u)^w\,\mathrm{d}u$. -/
def laplaceTailFiber (a : ℝ) (w : ℂ) (ubarLam y x₂ : ℝ) : ℂ :=
  (Complex.Gamma (-(a : ℂ)) * Complex.Gamma (1 + (a : ℂ)))⁻¹ *
    ∫ u in Set.Ioi (0 : ℝ),
      (((Real.exp (-(x₂ + u) * y) / (x₂ + u)) : ℝ) : ℂ) *
        (u : ℂ) ^ (a : ℂ) * ((ubarLam + u : ℝ) : ℂ) ^ w

theorem laplaceTailFiber_def (a : ℝ) (w : ℂ) (ubarLam y x₂ : ℝ) :
    laplaceTailFiber a w ubarLam y x₂ =
      (Complex.Gamma (-(a : ℂ)) * Complex.Gamma (1 + (a : ℂ)))⁻¹ *
        ∫ u in Set.Ioi (0 : ℝ),
          (((Real.exp (-(x₂ + u) * y) / (x₂ + u)) : ℝ) : ℂ) *
            (u : ℂ) ^ (a : ℂ) * ((ubarLam + u : ℝ) : ℂ) ^ w := by
  delta laplaceTailFiber; rfl

private lemma integrableOn_exp_neg_mul_one_add_pow {y : ℝ} (hy : 0 < y) (P : ℕ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-y * u) * (1 + u) ^ P) (Set.Ioi (0 : ℝ)) := by
  have hhalf : 0 < y / 2 := half_pos hy
  have hdom : IntegrableOn
      (fun u : ℝ ↦ ((P.factorial : ℝ) * (2 / y) ^ P * Real.exp (y / 2)) *
        Real.exp (-(y / 2) * u)) (Set.Ioi (0 : ℝ)) :=
    (integrableOn_exp_mul_Ioi (a := -(y / 2)) (by linarith) 0).const_mul _
  refine hdom.mono' (by fun_prop : Measurable fun u : ℝ ↦
      Real.exp (-y * u) * (1 + u) ^ P).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
  rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_nonneg _) (pow_nonneg (by linarith) P))]
  have hpow_le : (1 + u) ^ P ≤ (P.factorial : ℝ) * (2 / y) ^ P * Real.exp (y / 2 * (1 + u)) := by
    have hexp := Real.pow_div_factorial_le_exp (y / 2 * (1 + u)) (by positivity) P
    rw [mul_pow, div_le_iff₀ (Nat.cast_pos.mpr P.factorial_pos)] at hexp
    have h1 : (1 + u) ^ P = (2 / y) ^ P * ((y / 2) ^ P * (1 + u) ^ P) := by
      rw [← mul_pow, ← mul_pow]; field_simp [hy.ne']
    rw [h1]; nlinarith [pow_nonneg (by positivity : 0 ≤ 2 / y) P]
  calc Real.exp (-y * u) * (1 + u) ^ P
      ≤ Real.exp (-y * u) * ((P.factorial : ℝ) * (2 / y) ^ P * Real.exp (y / 2 * (1 + u))) := by
        gcongr
    _ = ((P.factorial : ℝ) * (2 / y) ^ P * Real.exp (y / 2)) * Real.exp (-(y / 2) * u) := by
        rw [show y / 2 * (1 + u) = y / 2 + y / 2 * u by ring, Real.exp_add]
        have he : Real.exp (-y * u) * Real.exp (y / 2 * u) = Real.exp (-(y / 2) * u) := by
          rw [← Real.exp_add]; congr 1; ring
        calc Real.exp (-y * u) * ((P.factorial : ℝ) * (2 / y) ^ P *
              (Real.exp (y / 2) * Real.exp (y / 2 * u)))
            = ((P.factorial : ℝ) * (2 / y) ^ P * Real.exp (y / 2)) *
                (Real.exp (-y * u) * Real.exp (y / 2 * u)) := by ring
          _ = _ := by rw [he]

theorem analyticOnNhd_laplaceTailFiber {a ubarLam y x₂ : ℝ} (ha : 0 < a) (hubar : 0 < ubarLam)
    (hx₂ : 0 < x₂) (hx₂_lt : x₂ < ubarLam) (hy : 0 < y) :
    AnalyticOnNhd ℂ (fun w : ℂ ↦
        (x₂ : ℂ) ^ (a : ℂ) * ((ubarLam - x₂ : ℝ) : ℂ) ^ w -
          laplaceTailFiber a w ubarLam y x₂) (fiberAnalyticDomain a) := by
  refine DifferentiableOn.analyticOnNhd ?_ (isOpen_fiberAnalyticDomain a)
  intro w₀ _
  refine DifferentiableAt.differentiableWithinAt ?_
  have h1 : DifferentiableAt ℂ
      (fun w : ℂ ↦ (x₂ : ℂ) ^ (a : ℂ) * ((ubarLam - x₂ : ℝ) : ℂ) ^ w) w₀ :=
    (differentiableAt_const _).mul (Differentiable.const_cpow differentiable_id
      (Or.inl (Complex.ofReal_ne_zero.mpr (by linarith))) w₀)
  let μ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℂ → ℝ → ℂ := fun w u ↦
    (((Real.exp (-(x₂ + u) * y) / (x₂ + u)) : ℝ) : ℂ) *
      (u : ℂ) ^ (a : ℂ) * ((ubarLam + u : ℝ) : ℂ) ^ w
  let F' : ℂ → ℝ → ℂ := fun w u ↦
    (((Real.exp (-(x₂ + u) * y) / (x₂ + u)) : ℝ) : ℂ) *
      (u : ℂ) ^ (a : ℂ) * (((ubarLam + u : ℝ) : ℂ) ^ w *
        Complex.log ((ubarLam + u : ℝ) : ℂ))
  let M : ℕ := Nat.ceil (‖w₀‖ + 1) + 1
  let P : ℕ := Nat.ceil a + M + 1
  let C₀ : ℝ := (Real.exp (-x₂ * y) / x₂) *
    ((max ubarLam ubarLam⁻¹) ^ M + (max 1 ubarLam) ^ M) *
    (|Real.log ubarLam| + max 1 ubarLam)
  let bound : ℝ → ℝ := fun u ↦ C₀ * (Real.exp (-y * u) * (1 + u) ^ P)
  have hbound_int : Integrable bound μ := (integrableOn_exp_neg_mul_one_add_pow hy P).const_mul C₀
  have hF_meas : ∀ w : ℂ, AEStronglyMeasurable (F w) μ := fun w ↦ by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u (hu : 0 < u)
    have h1c : ContinuousAt (fun t : ℝ ↦ (((Real.exp (-(x₂ + t) * y) / (x₂ + t)) : ℝ) : ℂ)) u :=
      Complex.continuous_ofReal.continuousAt.comp ((by fun_prop : ContinuousAt _ u).div
        (by fun_prop) (by linarith))
    have h2c : ContinuousAt (fun t : ℝ ↦ (t : ℂ) ^ (a : ℂ)) u :=
      (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hu.ne'))
    have h3c : ContinuousAt (fun t : ℝ ↦ ((ubarLam + t : ℝ) : ℂ) ^ w) u :=
      ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (by linarith))).comp
        (by fun_prop : ContinuousAt (fun t : ℝ ↦ ubarLam + t) u))
    exact ((h1c.mul h2c).mul h3c).continuousWithinAt
  have hF'_meas : AEStronglyMeasurable (F' w₀) μ := by
    refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
    intro u (hu : 0 < u)
    have h1c : ContinuousAt (fun t : ℝ ↦ (((Real.exp (-(x₂ + t) * y) / (x₂ + t)) : ℝ) : ℂ)) u :=
      Complex.continuous_ofReal.continuousAt.comp ((by fun_prop : ContinuousAt _ u).div
        (by fun_prop) (by linarith))
    have h2c : ContinuousAt (fun t : ℝ ↦ (t : ℂ) ^ (a : ℂ)) u :=
      (Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr hu.ne'))
    have h3c : ContinuousAt (fun t : ℝ ↦ ((ubarLam + t : ℝ) : ℂ) ^ w₀) u :=
      ((Complex.continuousAt_ofReal_cpow_const _ _ (Or.inr (by linarith))).comp
        (by fun_prop : ContinuousAt (fun t : ℝ ↦ ubarLam + t) u))
    have h4c : ContinuousAt (fun t : ℝ ↦ Complex.log ((ubarLam + t : ℝ) : ℂ)) u := by
      have hev : ∀ᶠ t in 𝓝 u, ((Real.log (ubarLam + t) : ℝ) : ℂ) =
          Complex.log ((ubarLam + t : ℝ) : ℂ) :=
        ((continuous_const.add continuous_id).continuousAt.eventually
          (Ioi_mem_nhds (by linarith : 0 < ubarLam + u))).mono
          fun _ ht ↦ Complex.ofReal_log ht.le
      exact (Complex.continuous_ofReal.continuousAt.comp
        ((Real.continuousAt_log (by linarith)).comp (by fun_prop))).congr hev
    exact ((h1c.mul h2c).mul (h3c.mul h4c)).continuousWithinAt
  have hpre_bd : ∀ u ∈ Set.Ioi (0 : ℝ),
      ‖(((Real.exp (-(x₂ + u) * y) / (x₂ + u)) : ℝ) : ℂ)‖ ≤
        Real.exp (-x₂ * y) / x₂ * Real.exp (-y * u) := fun u (hu : 0 < u) ↦ by
    rw [Complex.norm_real, Real.norm_of_nonneg (div_nonneg (Real.exp_nonneg _) (by linarith)),
      show -(x₂ + u) * y = -x₂ * y + -y * u by ring, Real.exp_add, mul_div_right_comm]
    exact mul_le_mul_of_nonneg_right
      (div_le_div_of_nonneg_left (Real.exp_nonneg _) hx₂ (by linarith)) (Real.exp_nonneg _)
  have hua_bd : ∀ u ∈ Set.Ioi (0 : ℝ), ‖(u : ℂ) ^ (a : ℂ)‖ ≤ (1 + u) ^ Nat.ceil a :=
    fun u (hu : 0 < u) ↦ by
      rw [Complex.norm_cpow_eq_rpow_re_of_pos hu, Complex.ofReal_re]
      calc u ^ a ≤ (1 + u) ^ a := Real.rpow_le_rpow hu.le (by linarith) ha.le
        _ ≤ (1 + u) ^ (Nat.ceil a : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil a)
        _ = (1 + u) ^ Nat.ceil a := Real.rpow_natCast _ _
  have hpow_bd : ∀ u ∈ Set.Ioi (0 : ℝ), ∀ w ∈ Metric.ball w₀ 1,
      ‖((ubarLam + u : ℝ) : ℂ) ^ w‖ ≤
        ((max ubarLam ubarLam⁻¹) ^ M + (max 1 ubarLam) ^ M) * (1 + u) ^ M :=
    fun u (hu : 0 < u) w hw ↦ by
      have hwM : |w.re| ≤ M := by
        have hmem : ‖w - w₀‖ < 1 := by simpa [Metric.mem_ball, dist_eq_norm] using hw
        have hwn : ‖w‖ ≤ ‖w₀‖ + 1 := by
          calc ‖w‖ = ‖(w - w₀) + w₀‖ := by ring_nf
            _ ≤ ‖w - w₀‖ + ‖w₀‖ := norm_add_le _ _
            _ ≤ 1 + ‖w₀‖ := by linarith
            _ = ‖w₀‖ + 1 := add_comm _ _
        exact (Complex.abs_re_le_norm w).trans
          (hwn.trans ((Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)))
      rw [Complex.norm_cpow_eq_rpow_re_of_pos (by linarith)]
      rcases le_or_gt 0 w.re with hwr | hwr
      · have h1 : (ubarLam + u) ^ w.re ≤ (max 1 ubarLam * (1 + u)) ^ w.re :=
          Real.rpow_le_rpow (by linarith)
            (by nlinarith [le_max_left (1 : ℝ) ubarLam, le_max_right (1 : ℝ) ubarLam]) hwr
        have h2 : (max 1 ubarLam * (1 + u)) ^ w.re ≤ (max 1 ubarLam * (1 + u)) ^ (M : ℝ) :=
          Real.rpow_le_rpow_of_exponent_le (by nlinarith [le_max_left (1 : ℝ) ubarLam])
            ((abs_of_nonneg hwr) ▸ hwM)
        rw [Real.rpow_natCast, mul_pow] at h2
        calc (ubarLam + u) ^ w.re ≤ (max 1 ubarLam) ^ M * (1 + u) ^ M := h1.trans h2
          _ ≤ _ := by
              nlinarith [pow_nonneg (by positivity : 0 ≤ max ubarLam ubarLam⁻¹) M,
                pow_nonneg (by linarith : 0 ≤ 1 + u) M]
      · have h1 : (ubarLam + u) ^ w.re ≤ ubarLam ^ w.re :=
          Real.rpow_le_rpow_of_nonpos hubar (by linarith) hwr.le
        have h2 := rpow_le_max_inv_pow hubar hwM
        have h3 : (max ubarLam ubarLam⁻¹) ^ M ≤ (max ubarLam ubarLam⁻¹) ^ M * (1 + u) ^ M :=
          le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
        nlinarith [pow_nonneg (by positivity : 0 ≤ max 1 ubarLam) M,
          pow_nonneg (by linarith : 0 ≤ 1 + u) M]
  have hF_dom : ∀ᵐ u ∂μ, ∀ w ∈ Metric.ball w₀ 1, ‖F' w u‖ ≤ bound u := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    intro w hw
    have hlog : ‖Complex.log ((ubarLam + u : ℝ) : ℂ)‖ ≤
        (|Real.log ubarLam| + max 1 ubarLam) * (1 + u) := by
      have hl := Complex.ofReal_log (by linarith : 0 ≤ ubarLam + u)
      rw [← hl, Complex.norm_real, Real.norm_eq_abs]
      rcases le_or_gt 1 (ubarLam + u) with hlu | hlu
      · rw [abs_of_nonneg (Real.log_nonneg hlu)]
        have h1 : Real.log (ubarLam + u) ≤ ubarLam + u :=
          (Real.log_le_sub_one_of_pos (by linarith)).trans (by linarith)
        have h2 : ubarLam + u ≤ max 1 ubarLam * (1 + u) := by
          have : 0 ≤ max 1 ubarLam := by positivity
          nlinarith [le_max_left (1 : ℝ) ubarLam, le_max_right (1 : ℝ) ubarLam]
        nlinarith [abs_nonneg (Real.log ubarLam)]
      · rw [abs_of_neg (Real.log_neg (by linarith) hlu)]
        have h1 : -Real.log (ubarLam + u) ≤ -Real.log ubarLam :=
          neg_le_neg (Real.log_le_log hubar (by linarith))
        have h2 : -Real.log ubarLam ≤ |Real.log ubarLam| := neg_le_abs _
        have h3 : |Real.log ubarLam| ≤ |Real.log ubarLam| * (1 + u) :=
          le_mul_of_one_le_right (abs_nonneg _) (by linarith)
        nlinarith [show (0 : ℝ) ≤ max 1 ubarLam * (1 + u) by positivity]
    have hpre := hpre_bd u hu
    have hua := hua_bd u hu
    have hpow := hpow_bd u hu w hw
    dsimp only [F', bound]
    rw [norm_mul, norm_mul, norm_mul]
    calc ‖(((Real.exp (-(x₂ + u) * y) / (x₂ + u)) : ℝ) : ℂ)‖ * ‖(u : ℂ) ^ (a : ℂ)‖ *
          (‖((ubarLam + u : ℝ) : ℂ) ^ w‖ * ‖Complex.log ((ubarLam + u : ℝ) : ℂ)‖)
        ≤ (Real.exp (-x₂ * y) / x₂ * Real.exp (-y * u)) * (1 + u) ^ Nat.ceil a *
            (((max ubarLam ubarLam⁻¹) ^ M + (max 1 ubarLam) ^ M) * (1 + u) ^ M *
              ((|Real.log ubarLam| + max 1 ubarLam) * (1 + u))) := by gcongr
      _ = C₀ * (Real.exp (-y * u) * (1 + u) ^ P) := by
            dsimp only [C₀, P]
            rw [pow_add, pow_add, pow_one]; ring
  have hF_int : Integrable (F w₀) μ := by
    refine hbound_int.mono' (hF_meas w₀) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hpre := hpre_bd u hu
    have hua := hua_bd u hu
    have hpow := hpow_bd u hu w₀ (Metric.mem_ball_self one_pos)
    have h1_le : 1 ≤ (|Real.log ubarLam| + max 1 ubarLam) * (1 + u) := by
      have hmax1 : 1 ≤ |Real.log ubarLam| + max 1 ubarLam :=
        (le_max_left 1 ubarLam).trans (le_add_of_nonneg_left (abs_nonneg _))
      nlinarith [hu]
    dsimp only [F, bound]
    rw [norm_mul, norm_mul]
    calc ‖(((Real.exp (-(x₂ + u) * y) / (x₂ + u)) : ℝ) : ℂ)‖ * ‖(u : ℂ) ^ (a : ℂ)‖ *
          ‖((ubarLam + u : ℝ) : ℂ) ^ w₀‖
        ≤ (Real.exp (-x₂ * y) / x₂ * Real.exp (-y * u)) * (1 + u) ^ Nat.ceil a *
            (((max ubarLam ubarLam⁻¹) ^ M + (max 1 ubarLam) ^ M) * (1 + u) ^ M) *
            ((|Real.log ubarLam| + max 1 ubarLam) * (1 + u)) :=
          le_mul_of_one_le_right (by positivity) h1_le |>.trans' (by gcongr)
      _ = C₀ * (Real.exp (-y * u) * (1 + u) ^ P) := by
            dsimp only [C₀, P]; rw [pow_add, pow_add, pow_one]; ring
  have hF_diff : ∀ᵐ u ∂μ, ∀ w ∈ Metric.ball w₀ 1, HasDerivAt (F · u) (F' w u) w := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    intro w _
    have hcp : HasDerivAt (fun z : ℂ ↦ ((ubarLam + u : ℝ) : ℂ) ^ z)
        (((ubarLam + u : ℝ) : ℂ) ^ w * Complex.log ((ubarLam + u : ℝ) : ℂ)) w :=
      ((HasDerivAt.const_cpow (hasDerivAt_id w)
        (Or.inl (Complex.ofReal_ne_zero.mpr (by linarith)))).congr_deriv (by dsimp; ring))
    exact hcp.const_mul _
  have h_tail : DifferentiableAt ℂ (fun w ↦ laplaceTailFiber a w ubarLam y x₂) w₀ := by
    have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le (Metric.ball_mem_nhds w₀ one_pos)
      (.of_forall hF_meas) hF_int hF'_meas hF_dom hbound_int hF_diff).2
    exact hd.differentiableAt.const_mul _
  exact h1.sub h_tail

end Papers.arxiv_2510_01211
