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

public import Papers.arxiv_2510_01211.OptionPricingFiberHolomorphy

import PaperLib.Analysis.SpecialFunctions.Hypergeometric.ComplexTransform
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Connection
import PaperLib.Analysis.SpecialFunctions.Hypergeometric.Gauss
import Mathlib.Analysis.Analytic.IsolatedZeros
import Mathlib.Analysis.Calculus.SmoothSeries
import Mathlib.Analysis.Normed.Group.Tannery
import Mathlib.Analysis.SpecialFunctions.Gamma.Beta
import Mathlib.MeasureTheory.Function.JacobianOneDim
import Mathlib.MeasureTheory.Integral.Prod
import TauCeti.Analysis.Calculus.MeanValue
import TauCeti.Analysis.SpecialFunctions.Gamma.Basic
import TauCeti.MeasureTheory.Integral.IntegralEqImproper

/-!
# Analytic Continuation Fiber Identity for Tempered Stable Option Pricing

Formalizes the key inner $n_1$-summation identity for double-sided option pricing coefficients:

- `hasSum_tsOptionCoeff_n1_of_pos`: for $a > 0$ with $a \notin \mathbb{Z}$, $b \in \mathbb{R}$
  with $a + b \notin \mathbb{Z}$, $0 < x_2 < \underline{\lambda}$, and $y > 0$,
  $$\sum_{n_1 = 0}^\infty c_{(n_1, 1, 1)}(-y; x_2) = x_2^a (\underline{\lambda} - x_2)^b -
  \frac{1}{\Gamma(-a)\Gamma(1+a)} \int_y^\infty e^{-x_2 t} \left(\int_0^\infty e^{-t u} u^a
  (\underline{\lambda} + u)^b\,\mathrm{d}u\right)\mathrm{d}t.$$
  Proved on a non-integer subinterval of $(-a - 2, -a - 1)$ by termwise $y$-differentiation,
  `hasSum_tsDensityCoeffOne_two_eq_integral`, the $y \to 0^+$ limit via Euler's integral
  representation and Gauss's $z \mapsto 1 - z$ connection formula, and extended to all
  $b \in \mathbb{R}$ with $a + b \notin \mathbb{Z}$ by analytic continuation on
  `fiberAnalyticDomain a`.
- `hasSum_tsOptionCoeff_n1`: unified inner $n_1$-summation identity for all
  $(n_2, n_3) \in \mathbb{N}^2$ under `IsNonResonantBetaPair βPos βNeg`.
-/

public section
noncomputable section

namespace Papers.arxiv_2510_01211

open Filter Function MeasureTheory Set Topology
open scoped Real Topology

/-! ### Part 1: Elementary Pochhammer, Gamma, and Fubini tail helpers -/

private lemma ascPochhammer_eval_ne_zero_of_ne_neg_nat {x : ℝ}
    (hx : ∀ k : ℕ, x ≠ -(k : ℝ)) (n : ℕ) : (ascPochhammer ℝ n).eval x ≠ 0 := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast]
    exact mul_ne_zero ih fun h ↦ hx n (by linarith)

private lemma Gamma_sub_nat_eq (z : ℝ) (hz : ∀ m : ℤ, z ≠ m) (n : ℕ) :
    Real.Gamma (z - n) = (-1 : ℝ) ^ n * Real.Gamma z / (ascPochhammer ℝ n).eval (1 - z) := by
  have h1z : ∀ k : ℕ, 1 - z ≠ -(k : ℝ) := fun k hk ↦ hz (k + 1 : ℤ) (by push_cast; linarith)
  have hpoch := ascPochhammer_eval_ne_zero_of_ne_neg_nat h1z
  induction n with
  | zero => simp
  | succ n ih =>
    have hne : z - ((n + 1 : ℕ) : ℝ) ≠ 0 := fun h ↦
      hz (n + 1 : ℤ) (by push_cast at h ⊢; linarith)
    have hrec : Real.Gamma (z - ((n + 1 : ℕ) : ℝ)) * (z - ((n + 1 : ℕ) : ℝ)) =
        Real.Gamma (z - n) := by
      rw [mul_comm, ← Real.Gamma_add_one hne]; congr 1; push_cast; ring
    rw [eq_div_of_mul_eq hne hrec, ih, ascPochhammer_succ_right, Polynomial.eval_mul,
      Polynomial.eval_add, Polynomial.eval_X, Polynomial.eval_natCast,
      show z - ((n + 1 : ℕ) : ℝ) = -((1 - z) + n) by push_cast; ring, pow_succ]
    have hden2 : (1 - z) + n ≠ 0 := fun h ↦ h1z n (by linarith)
    field_simp [hpoch n, hden2]

private lemma abs_ascPochhammer_div_factorial_le (r : ℝ) (n : ℕ) :
    |(ascPochhammer ℝ n).eval r| / (n.factorial : ℝ) ≤ (2 : ℝ) ^ (Nat.ceil |r| + n) := by
  let M : ℕ := Nat.ceil |r|
  have hrM : |r| ≤ M := Nat.le_ceil |r|
  have heval : (ascPochhammer ℝ n).eval r = ∏ k ∈ Finset.range n, (r + (k : ℝ)) := by
    clear hrM; induction n with
    | zero => simp
    | succ n ih =>
      rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
        Polynomial.eval_natCast, Finset.prod_range_succ, ih]
  have hprod_nat : ∏ k ∈ Finset.range n, (M + k) ≤ n.factorial * (M + n).choose n := by
    rw [← Nat.descFactorial_eq_factorial_mul_choose]
    refine (Finset.prod_le_prod (fun _ _ ↦ by omega) :
      ∏ k ∈ Finset.range n, (M + k) ≤ ∏ k ∈ Finset.range n, (M + k + 1)).trans_eq ?_
    clear heval; induction n with
    | zero => simp
    | succ n ih =>
      rw [Finset.prod_range_succ, ih, ← Nat.add_assoc, Nat.succ_descFactorial_succ, mul_comm]
  have hchoose : (M + n).choose n ≤ 2 ^ (M + n) := by
    rw [← Nat.sum_range_choose (M + n)]
    exact Finset.single_le_sum (fun _ _ ↦ Nat.zero_le _)
      (Finset.mem_range.mpr (Nat.lt_succ_of_le (Nat.le_add_left n M)))
  rw [div_le_iff₀ (Nat.cast_pos.mpr n.factorial_pos), heval, Finset.abs_prod]
  calc ∏ k ∈ Finset.range n, |r + (k : ℝ)|
      ≤ ∏ k ∈ Finset.range n, ((M + k : ℕ) : ℝ) :=
        Finset.prod_le_prod₀ (fun _ _ ↦ abs_nonneg _) fun k _ ↦
          abs_le.mpr ⟨by push_cast; linarith [neg_abs_le r],
            by push_cast; linarith [le_abs_self r]⟩
    _ = ((∏ k ∈ Finset.range n, (M + k) : ℕ) : ℝ) := by rw [Nat.cast_prod]
    _ ≤ ((n.factorial * (M + n).choose n : ℕ) : ℝ) := by exact_mod_cast hprod_nat
    _ ≤ ((n.factorial * 2 ^ (M + n) : ℕ) : ℝ) := by exact_mod_cast Nat.mul_le_mul_left _ hchoose
    _ = (2 : ℝ) ^ (M + n) * (n.factorial : ℝ) := by push_cast; ring

private lemma factorial_le_ascPochhammer_of_one_lt {r : ℝ} (hr : 1 < r) (n : ℕ) :
    (n.factorial : ℝ) ≤ (ascPochhammer ℝ n).eval r := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
      Polynomial.eval_natCast, Nat.factorial_succ, Nat.cast_mul, mul_comm ((n + 1 : ℕ) : ℝ)]
    exact mul_le_mul ih (by push_cast; linarith) (by positivity)
      ((by positivity : (0 : ℝ) ≤ n.factorial).trans ih)

private lemma pred_factorial_mul_le_ascPochhammer_of_pos {r : ℝ} (hr : 0 < r) (n : ℕ) :
    min r 1 * ((n - 1).factorial : ℝ) ≤ (ascPochhammer ℝ n).eval r := by
  rcases n with _ | n
  · simp
  · simp only [Nat.add_sub_cancel, ascPochhammer_succ_left, Polynomial.eval_mul, Polynomial.eval_X]
    have hcomp : ((ascPochhammer ℝ n).comp (Polynomial.X + 1)).eval r =
        (ascPochhammer ℝ n).eval (r + 1) := by
      simp [Polynomial.eval_comp]
    rw [hcomp]
    have hge : (n.factorial : ℝ) ≤ (ascPochhammer ℝ n).eval (r + 1) :=
      factorial_le_ascPochhammer_of_one_lt (by linarith) n
    exact mul_le_mul (min_le_left r 1) hge (by positivity) hr.le

private lemma hasDerivAt_tsOptionCoeff_term {a b ubarLam x₂ : ℝ} (hx₂ : 0 < x₂)
    (ha_int : ∀ m : ℤ, a ≠ m) (hb_int : ∀ m : ℤ, a + b ≠ m) (n₁ : ℕ) {y : ℝ} (hy : 0 < y) :
    HasDerivAt (fun t : ℝ ↦ tsOptionCoeff a b ubarLam n₁ 1 1 (-t) x₂)
      (Real.exp (-x₂ * y) * ((-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ) *
        (tsDensityCoeffOne a b ubarLam n₁ 1 1 y +
          tsDensityCoeffTwo a b ubarLam n₁ 1 1 y))) y := by
  have hyx : 0 < y * x₂ := mul_pos hy hx₂
  have hs1 : ∀ k : ℕ, ((n₁ : ℝ) - a - b) + k ≠ 0 := fun k hk ↦
    hb_int (n₁ + k : ℤ) (by push_cast; linarith)
  have hd_mul : HasDerivAt (fun t : ℝ ↦ t * x₂) x₂ y := by
    simpa [one_mul] using (hasDerivAt_id y).mul_const x₂
  have hd1_raw := (Real.hasDerivAt_analyticLowerGamma hs1 hyx).comp y hd_mul
  have hd2_raw := (Real.hasDerivAt_analyticLowerGamma
    (by intro k; positivity : ∀ k : ℕ, 1 + (n₁ : ℝ) + k ≠ 0) hyx).comp y hd_mul
  let c₁ : ℝ := (ascPochhammer ℝ n₁).eval (-b) *
    (Real.Gamma (1 - (n₁ : ℝ) + a + b) / (Real.Gamma (1 + a) * Real.Gamma (-a))) *
    ubarLam ^ n₁ * x₂ ^ (-(n₁ : ℝ) + a + b)
  let c₂ : ℝ := (ascPochhammer ℝ n₁).eval (1 + a) *
    (Real.Gamma (-1 - (n₁ : ℝ) - a - b) / (Real.Gamma (-a) * Real.Gamma (-b))) *
    ubarLam ^ (1 + (n₁ : ℝ) + a + b) * x₂ ^ (-1 - (n₁ : ℝ))
  have hd1 := hd1_raw.const_mul c₁
  have hd2 := hd2_raw.const_mul c₂
  have hfn : (fun t : ℝ ↦ tsOptionCoeff a b ubarLam n₁ 1 1 (-t) x₂) =
      fun t : ℝ ↦ ((-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ)) *
        (c₁ * Real.analyticLowerGamma ((n₁ : ℝ) - a - b) (t * x₂) +
          c₂ * Real.analyticLowerGamma (1 + (n₁ : ℝ)) (t * x₂)) +
        tsOptionCoeffThree a b ubarLam n₁ 1 1 x₂ := by
    ext t
    simp [tsOptionCoeff_def, tsOptionCoeffOne_def, tsOptionCoeffTwo_def, c₁, c₂]
  rw [hfn]
  have hd_all := ((hd1.add hd2).const_mul ((-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ))).add_const
    (tsOptionCoeffThree a b ubarLam n₁ 1 1 x₂)
  refine hd_all.congr_deriv ?_
  have hpow1 : x₂ ^ (-(n₁ : ℝ) + a + b) * ((y * x₂) ^ ((n₁ : ℝ) - a - b - 1) * x₂) =
      y ^ (-1 + (n₁ : ℝ) - a - b) := by
    rw [Real.mul_rpow hy.le hx₂.le]
    calc x₂ ^ (-(n₁ : ℝ) + a + b) * ((y ^ ((n₁ : ℝ) - a - b - 1) *
            x₂ ^ ((n₁ : ℝ) - a - b - 1)) * x₂)
        = (x₂ ^ (-(n₁ : ℝ) + a + b) * x₂ ^ ((n₁ : ℝ) - a - b - 1) * x₂) *
            y ^ (-1 + (n₁ : ℝ) - a - b) := by
          rw [show -1 + (n₁ : ℝ) - a - b = (n₁ : ℝ) - a - b - 1 by ring]; ring
      _ = y ^ (-1 + (n₁ : ℝ) - a - b) := by
          nth_rw 3 [← Real.rpow_one x₂]
          rw [← Real.rpow_add hx₂, ← Real.rpow_add hx₂,
            show -(n₁ : ℝ) + a + b + ((n₁ : ℝ) - a - b - 1) + 1 = 0 by ring,
            Real.rpow_zero, one_mul]
  have hpow2 : x₂ ^ (-1 - (n₁ : ℝ)) * ((y * x₂) ^ ((1 + (n₁ : ℝ)) - 1) * x₂) = y ^ n₁ := by
    rw [add_sub_cancel_left, Real.mul_rpow hy.le hx₂.le, Real.rpow_natCast, Real.rpow_natCast]
    calc x₂ ^ (-1 - (n₁ : ℝ)) * (y ^ n₁ * x₂ ^ n₁ * x₂)
        = (x₂ ^ (-1 - (n₁ : ℝ)) * x₂ ^ (n₁ + 1 : ℕ)) * y ^ n₁ := by rw [pow_succ]; ring
      _ = y ^ n₁ := by
          rw [← Real.rpow_natCast x₂ (n₁ + 1), ← Real.rpow_add hx₂,
            show -1 - (n₁ : ℝ) + ((n₁ + 1 : ℕ) : ℝ) = 0 by push_cast; ring,
            Real.rpow_zero, one_mul]
  have hpoch_1a : (ascPochhammer ℝ n₁).eval (1 + a) =
      Real.Gamma (1 + (n₁ : ℝ) + a) / Real.Gamma (1 + a) := by
    have hrec := Real.Gamma_add_nat_div_Gamma_eq (n := n₁) (1 + a) fun k hk ↦ by
      have hm := ha_int (-1 - (k : ℤ))
      apply hm; push_cast; linarith
    rw [show 1 + a + n₁ = 1 + (n₁ : ℝ) + a by ring] at hrec
    exact hrec.symm
  have hexp : Real.exp (-(y * x₂)) = Real.exp (-x₂ * y) := by congr 1; ring
  have h1 : c₁ * ((y * x₂) ^ ((n₁ : ℝ) - a - b - 1) * Real.exp (-(y * x₂)) * x₂) =
      Real.exp (-x₂ * y) * tsDensityCoeffOne a b ubarLam n₁ 1 1 y := by
    dsimp only [c₁]
    rw [tsDensityCoeffOne_def, hexp]
    simp only [Nat.cast_one, mul_one]
    calc (ascPochhammer ℝ n₁).eval (-b) *
            (Real.Gamma (1 - (n₁ : ℝ) + a + b) / (Real.Gamma (1 + a) * Real.Gamma (-a))) *
            ubarLam ^ n₁ * x₂ ^ (-(n₁ : ℝ) + a + b) *
            ((y * x₂) ^ ((n₁ : ℝ) - a - b - 1) * Real.exp (-x₂ * y) * x₂)
        = Real.exp (-x₂ * y) * ((ascPochhammer ℝ n₁).eval (-b) *
            (Real.Gamma (1 - (n₁ : ℝ) + a + b) / (Real.Gamma (1 + a) * Real.Gamma (-a))) *
            ubarLam ^ n₁ *
            (x₂ ^ (-(n₁ : ℝ) + a + b) * ((y * x₂) ^ ((n₁ : ℝ) - a - b - 1) * x₂))) := by
          ring
      _ = _ := by rw [hpow1]
  have h2 : c₂ * ((y * x₂) ^ ((1 + (n₁ : ℝ)) - 1) * Real.exp (-(y * x₂)) * x₂) =
      Real.exp (-x₂ * y) * tsDensityCoeffTwo a b ubarLam n₁ 1 1 y := by
    dsimp only [c₂]
    rw [tsDensityCoeffTwo_def, hexp, hpoch_1a]
    simp only [Nat.cast_one, mul_one]
    calc (Real.Gamma (1 + (n₁ : ℝ) + a) / Real.Gamma (1 + a)) *
            (Real.Gamma (-1 - (n₁ : ℝ) - a - b) / (Real.Gamma (-a) * Real.Gamma (-b))) *
            ubarLam ^ (1 + (n₁ : ℝ) + a + b) * x₂ ^ (-1 - (n₁ : ℝ)) *
            ((y * x₂) ^ ((1 + (n₁ : ℝ)) - 1) * Real.exp (-x₂ * y) * x₂)
        = Real.exp (-x₂ * y) *
            ((Real.Gamma (-1 - (n₁ : ℝ) - a - b) * Real.Gamma (1 + (n₁ : ℝ) + a) /
              (Real.Gamma (-a) * Real.Gamma (1 + a) * Real.Gamma (-b))) *
              ubarLam ^ (1 + (n₁ : ℝ) + a + b) *
              (x₂ ^ (-1 - (n₁ : ℝ)) * ((y * x₂) ^ ((1 + (n₁ : ℝ)) - 1) * x₂))) := by ring
      _ = _ := by rw [hpow2]
  rw [h1, h2]; ring

private lemma summable_tsOptionCoeff_of_mem {a b ubarLam y x₂ : ℝ} (ha : 0 < a)
    (hubar : 0 < ubarLam) (hx₂ : 0 < x₂) (hx₂_lt : x₂ < ubarLam) (hy : 0 < y)
    (hab : ∀ m : ℤ, a + b ≠ m) :
    Summable fun n₁ : ℕ ↦ tsOptionCoeff a b ubarLam n₁ 1 1 (-y) x₂ := by
  have hw : (b : ℂ) ∈ fiberAnalyticDomain a := mem_fiberAnalyticDomain.mpr fun m h ↦ by
    apply hab m
    have hre := congrArg Complex.re h
    simpa using hre
  have hs := Complex.reCLM.summable (summable_tsOptionFiber_of_mem ha hubar hx₂ hx₂_lt hy hw)
  refine hs.congr fun n₁ ↦ ?_
  rw [Complex.reCLM_apply, tsOptionFiber_ofReal hubar hx₂ hy n₁, Complex.ofReal_re]

private lemma integrableOn_exp_neg_mul_one_add_pow {y : ℝ} (hy : 0 < y) (P : ℕ) :
    IntegrableOn (fun u : ℝ ↦ Real.exp (-y * u) * (1 + u) ^ P) (Set.Ioi (0 : ℝ)) := by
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

private lemma rpow_add_le_ofReal_bound {ubarLam b : ℝ} (hubar : 0 < ubarLam) :
    ∃ (C : ℝ) (M : ℕ), 0 ≤ C ∧ ∀ u : ℝ, 0 < u →
      (ubarLam + u) ^ b ≤ C * (1 + u) ^ M := by
  let M : ℕ := Nat.ceil |b|
  refine ⟨(max ubarLam ubarLam⁻¹) ^ M + (max 1 ubarLam) ^ M, M, by positivity, fun u hu ↦ ?_⟩
  have hbM : |b| ≤ M := Nat.le_ceil |b|
  rcases le_or_gt 0 b with hb | hb
  · have h1 : (ubarLam + u) ^ b ≤ (max 1 ubarLam * (1 + u)) ^ b :=
      Real.rpow_le_rpow (by linarith)
        (by nlinarith [le_max_left (1 : ℝ) ubarLam, le_max_right (1 : ℝ) ubarLam]) hb
    have h2 : (max 1 ubarLam * (1 + u)) ^ b ≤ (max 1 ubarLam * (1 + u)) ^ (M : ℝ) :=
      Real.rpow_le_rpow_of_exponent_le (by nlinarith [le_max_left (1 : ℝ) ubarLam])
        ((abs_of_nonneg hb) ▸ hbM)
    rw [Real.rpow_natCast, mul_pow] at h2
    calc (ubarLam + u) ^ b ≤ (max 1 ubarLam) ^ M * (1 + u) ^ M := h1.trans h2
      _ ≤ _ := by
          nlinarith [pow_nonneg (by positivity : 0 ≤ max ubarLam ubarLam⁻¹) M,
            pow_nonneg (by linarith : 0 ≤ 1 + u) M]
  · have h1 : (ubarLam + u) ^ b ≤ ubarLam ^ b :=
      Real.rpow_le_rpow_of_nonpos hubar (by linarith) hb.le
    have h2 := rpow_le_max_inv_pow hubar hbM
    have h3 : (max ubarLam ubarLam⁻¹) ^ M ≤ (max ubarLam ubarLam⁻¹) ^ M * (1 + u) ^ M :=
      le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by linarith))
    nlinarith [pow_nonneg (by positivity : 0 ≤ max 1 ubarLam) M,
      pow_nonneg (by linarith : 0 ≤ 1 + u) M]

private lemma laplaceTail_double_eq_single {a b ubarLam y x₂ : ℝ} (ha : 0 < a)
    (hubar : 0 < ubarLam) (hx₂ : 0 < x₂) (hy : 0 < y) :
    (∫ t in Set.Ioi y, Real.exp (-x₂ * t) *
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-t * u) * u ^ a * (ubarLam + u) ^ b) =
      ∫ u in Set.Ioi (0 : ℝ),
        (Real.exp (-(x₂ + u) * y) / (x₂ + u)) * u ^ a * (ubarLam + u) ^ b := by
  let μ₁ : Measure ℝ := volume.restrict (Set.Ioi y)
  let μ₂ : Measure ℝ := volume.restrict (Set.Ioi (0 : ℝ))
  let F : ℝ → ℝ → ℝ := fun t u ↦
    Real.exp (-x₂ * t) * (Real.exp (-t * u) * u ^ a * (ubarLam + u) ^ b)
  obtain ⟨C, M, hC, hbd_u⟩ := rpow_add_le_ofReal_bound (ubarLam := ubarLam) (b := b) hubar
  let P : ℕ := Nat.ceil a + M
  have hdom : Integrable (fun p : ℝ × ℝ ↦
      (C * Real.exp (-x₂ * p.1)) * (Real.exp (-y * p.2) * (1 + p.2) ^ P)) (μ₁.prod μ₂) :=
    ((integrableOn_exp_mul_Ioi (a := -x₂) (neg_lt_zero.mpr hx₂) y).const_mul C).mul_prod
      (integrableOn_exp_neg_mul_one_add_pow hy P)
  have hF_meas : AEStronglyMeasurable (Function.uncurry F) (μ₁.prod μ₂) := by
    have hcont : ContinuousOn (Function.uncurry F) (Set.Ioi y ×ˢ Set.Ioi (0 : ℝ)) := by
      refine ((Real.continuous_exp.comp (by fun_prop)).continuousOn).mul ?_
      refine (((Real.continuous_exp.comp (by fun_prop)).continuousOn).mul ?_).mul ?_
      · intro p hp
        exact ((Real.continuousAt_rpow_const _ a (Or.inl hp.2.ne')).comp
          continuousAt_snd).continuousWithinAt
      · intro p hp
        have hp2 : 0 < p.2 := hp.2
        have hpu : ubarLam + p.2 ≠ 0 := by linarith
        exact ((Real.continuousAt_rpow_const (ubarLam + p.2) b (Or.inl hpu)).comp
          (f := fun q : ℝ × ℝ ↦ ubarLam + q.2)
          (continuousAt_const.add continuousAt_snd)).continuousWithinAt
    rw [show μ₁.prod μ₂ = (volume.prod volume).restrict (Set.Ioi y ×ˢ Set.Ioi 0) from
      Measure.prod_restrict _ _]
    exact hcont.aestronglyMeasurable (measurableSet_Ioi.prod measurableSet_Ioi)
  have hF_int : Integrable (Function.uncurry F) (μ₁.prod μ₂) := by
    refine hdom.mono' hF_meas ?_
    have hae : ∀ᵐ p : ℝ × ℝ ∂(μ₁.prod μ₂), p.1 ∈ Set.Ioi y ∧ p.2 ∈ Set.Ioi (0 : ℝ) := by
      rw [show μ₁.prod μ₂ = (volume.prod volume).restrict (Set.Ioi y ×ˢ Set.Ioi 0) from
        Measure.prod_restrict _ _]
      exact ae_restrict_mem (measurableSet_Ioi.prod measurableSet_Ioi)
    filter_upwards [hae] with p ⟨(ht : y < p.1), (hu : 0 < p.2)⟩
    dsimp only [Function.uncurry, F]
    rw [Real.norm_of_nonneg (by positivity)]
    have hexp_u : Real.exp (-p.1 * p.2) ≤ Real.exp (-y * p.2) :=
      Real.exp_le_exp.mpr (by nlinarith)
    have hua : p.2 ^ a ≤ (1 + p.2) ^ Nat.ceil a := by
      calc p.2 ^ a ≤ (1 + p.2) ^ a := Real.rpow_le_rpow hu.le (by linarith) ha.le
        _ ≤ (1 + p.2) ^ (Nat.ceil a : ℝ) :=
            Real.rpow_le_rpow_of_exponent_le (by linarith) (Nat.le_ceil a)
        _ = (1 + p.2) ^ Nat.ceil a := Real.rpow_natCast _ _
    have hbu := hbd_u p.2 hu
    calc Real.exp (-x₂ * p.1) * (Real.exp (-p.1 * p.2) * p.2 ^ a * (ubarLam + p.2) ^ b)
        ≤ Real.exp (-x₂ * p.1) * (Real.exp (-y * p.2) * (1 + p.2) ^ Nat.ceil a *
            (C * (1 + p.2) ^ M)) := by gcongr
      _ = (C * Real.exp (-x₂ * p.1)) * (Real.exp (-y * p.2) * (1 + p.2) ^ P) := by
          dsimp only [P]; rw [pow_add]; ring
  have hswap := MeasureTheory.integral_integral_swap hF_int
  change (∫ t in Set.Ioi y, ∫ u in Set.Ioi (0 : ℝ), F t u) = _ at hswap
  have hLHS : (∫ t in Set.Ioi y, ∫ u in Set.Ioi (0 : ℝ), F t u) =
      ∫ t in Set.Ioi y, Real.exp (-x₂ * t) *
        ∫ u in Set.Ioi (0 : ℝ), Real.exp (-t * u) * u ^ a * (ubarLam + u) ^ b :=
    setIntegral_congr_fun measurableSet_Ioi fun t _ ↦ integral_const_mul _ _
  have hRHS : (∫ u in Set.Ioi (0 : ℝ), ∫ t in Set.Ioi y, F t u) =
      ∫ u in Set.Ioi (0 : ℝ),
        (Real.exp (-(x₂ + u) * y) / (x₂ + u)) * u ^ a * (ubarLam + u) ^ b := by
    refine setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_
    have hrew : (fun t : ℝ ↦ F t u) =
        fun t : ℝ ↦ Real.exp (-(x₂ + u) * t) * (u ^ a * (ubarLam + u) ^ b) := by
      ext t; dsimp only [F]
      rw [show Real.exp (-x₂ * t) * (Real.exp (-t * u) * u ^ a * (ubarLam + u) ^ b) =
          (Real.exp (-x₂ * t) * Real.exp (-t * u)) * (u ^ a * (ubarLam + u) ^ b) by ring,
        ← Real.exp_add, show -x₂ * t + -t * u = -(x₂ + u) * t by ring]
    rw [hrew, integral_mul_const, integral_exp_mul_Ioi (a := -(x₂ + u)) (by linarith) y]
    have hne : x₂ + u ≠ 0 := by linarith
    field_simp [hne]
  rw [← hLHS, hswap, hRHS]

private lemma laplaceTailFiber_ofReal {a b ubarLam y x₂ : ℝ} (ha : 0 < a) (hubar : 0 < ubarLam)
    (hx₂ : 0 < x₂) (hy : 0 < y) :
    laplaceTailFiber a (b : ℂ) ubarLam y x₂ =
      (((1 / (Real.Gamma (-a) * Real.Gamma (1 + a))) *
          ∫ t in Set.Ioi y, Real.exp (-x₂ * t) *
            ∫ u in Set.Ioi (0 : ℝ), Real.exp (-t * u) * u ^ a * (ubarLam + u) ^ b : ℝ) : ℂ) := by
  rw [laplaceTailFiber_def, laplaceTail_double_eq_single ha hubar hx₂ hy]
  have hofReal : ((∫ u in Set.Ioi (0 : ℝ),
        (Real.exp (-(x₂ + u) * y) / (x₂ + u)) * u ^ a * (ubarLam + u) ^ b : ℝ) : ℂ) =
      ∫ u in Set.Ioi (0 : ℝ),
        (((Real.exp (-(x₂ + u) * y) / (x₂ + u)) : ℝ) : ℂ) *
          (u : ℂ) ^ (a : ℂ) * ((ubarLam + u : ℝ) : ℂ) ^ (b : ℂ) := by
    have h0 : ((∫ u in Set.Ioi (0 : ℝ),
          (Real.exp (-(x₂ + u) * y) / (x₂ + u)) * u ^ a * (ubarLam + u) ^ b : ℝ) : ℂ) =
        ∫ u in Set.Ioi (0 : ℝ),
          (((Real.exp (-(x₂ + u) * y) / (x₂ + u)) * u ^ a * (ubarLam + u) ^ b : ℝ) : ℂ) := by
      simpa using (integral_ofReal (𝕜 := ℂ) (μ := volume.restrict (Set.Ioi (0 : ℝ)))
        (f := fun u : ℝ ↦
          (Real.exp (-(x₂ + u) * y) / (x₂ + u)) * u ^ a * (ubarLam + u) ^ b)).symm
    refine h0.trans (setIntegral_congr_fun measurableSet_Ioi fun u (hu : 0 < u) ↦ ?_)
    rw [Complex.ofReal_mul, Complex.ofReal_mul, Complex.ofReal_cpow hu.le,
      Complex.ofReal_cpow (by linarith)]
  rw [← hofReal]
  simp only [one_div, Complex.ofReal_mul, Complex.ofReal_inv, ← Complex.ofReal_neg,
    ← Complex.ofReal_one, ← Complex.ofReal_add, Complex.Gamma_ofReal]

/-! ### Part 2: Derivative, $y \to 0^+$ limit, and hypergeometric evaluation on $(-a-2, -a-1)$ -/

private lemma exists_nonint_subinterval (a : ℝ) :
    ∃ r₁ r₂ : ℝ, r₁ < r₂ ∧ Set.Ioo r₁ r₂ ⊆ Set.Ioo (-a - 2) (-a - 1) ∧
      ∀ b ∈ Set.Ioo r₁ r₂, ∀ k : ℤ, b ≠ k := by
  let m : ℤ := Int.floor (-a - 1)
  have hm_le : (m : ℝ) ≤ -a - 1 := Int.floor_le (-a - 1)
  have hm_gt : -a - 1 < (m : ℝ) + 1 := Int.lt_floor_add_one (-a - 1)
  by_cases hm : (m : ℝ) ≤ -a - 3 / 2
  · refine ⟨-a - 3 / 2, -a - 1, by linarith, fun b hb ↦ ⟨by linarith [hb.1], hb.2⟩,
      fun b hb k hk ↦ ?_⟩
    have hmk1 : (m : ℝ) < (k : ℝ) := by linarith [hb.1, hk]
    have hmk2 : (k : ℝ) < (m : ℝ) + 1 := by linarith [hb.2, hk]
    have h1 : m < k := by exact_mod_cast hmk1
    have h2 : k < m + 1 := by exact_mod_cast hmk2
    omega
  · push Not at hm
    refine ⟨-a - 2, -a - 3 / 2, by linarith, fun b hb ↦ ⟨hb.1, by linarith [hb.2]⟩,
      fun b hb k hk ↦ ?_⟩
    have hmk1 : (m : ℝ) - 1 < (k : ℝ) := by linarith [hb.1, hk]
    have hmk2 : (k : ℝ) < (m : ℝ) := by linarith [hb.2, hk]
    have h1 : m - 1 < k := by exact_mod_cast hmk1
    have h2 : k < m := by exact_mod_cast hmk2
    omega

private lemma ordinaryHypergeometric_diag_eq_one_sub_rpow {a c z : ℝ}
    (hc : ∀ n : ℕ, c + n ≠ 0) (hz : |z| < 1) :
    ordinaryHypergeometric c (-a) c z = (1 - z) ^ a := by
  have hsum := hasSum_ordinaryHypergeometric c (-a) c (by simpa [Real.norm_eq_abs] using hz)
  have hbinC := Complex.hasSum_one_sub_cpow_neg ((-a : ℝ) : ℂ) (w := (z : ℂ))
    (by simpa [Complex.norm_real, Real.norm_eq_abs] using hz)
  have hbinR := Complex.reCLM.hasSum hbinC
  have hlim : Complex.reCLM ((1 - (z : ℂ)) ^ (-((-a : ℝ) : ℂ))) = (1 - z) ^ a := by
    rw [Complex.reCLM_apply, ← Complex.ofReal_neg, neg_neg,
      show (1 : ℂ) - (z : ℂ) = ((1 - z : ℝ) : ℂ) by push_cast; rfl,
      ← Complex.ofReal_cpow (by linarith [abs_lt.mp hz]), Complex.ofReal_re]
  rw [hlim] at hbinR
  refine hsum.unique (hbinR.congr_fun fun n ↦ ?_)
  rw [Complex.reCLM_apply, ordinaryHypergeometricCoefficient]
  have hpoch : (ascPochhammer ℝ n).eval c ≠ 0 :=
    ascPochhammer_eval_ne_zero_of_ne_neg_nat (fun k hk ↦ hc k (by linarith)) n
  have hpow : Complex.ofReal z ^ n = ((z ^ n : ℝ) : ℂ) := by push_cast; rfl
  have hpochC : (ascPochhammer ℂ n).eval ((-a : ℝ) : ℂ) =
      (((ascPochhammer ℝ n).eval (-a) : ℝ) : ℂ) := by
    clear hsum hbinC hbinR hlim hpoch hpow
    induction n with
    | zero => simp
    | succ n ih =>
      simp only [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add,
        Polynomial.eval_X, Polynomial.eval_natCast, ih]
      push_cast; rfl
  rw [hpochC, hpow]
  simp only [← Complex.ofReal_natCast, ← Complex.ofReal_div, ← Complex.ofReal_mul,
    Complex.ofReal_re]
  field_simp [hpoch]

private lemma hypergeom_tail_euler_change_of_vars {a b ubarLam x₂ : ℝ} (_ha : 0 < a)
    (_hab_lt : a + b < -1) (hubar : 0 < ubarLam) (hx₂ : 0 < x₂) (hx₂_lt : x₂ < ubarLam) :
    ∫ u in Set.Ioi (0 : ℝ), u ^ a * (ubarLam + u) ^ b / (x₂ + u) =
      ubarLam ^ (a + b) * ∫ t in (0 : ℝ)..1,
        t ^ (-a - b - 1) * (1 - t) ^ a * (1 - (1 - x₂ / ubarLam) * t) ^ (-1 : ℝ) := by
  let φ : ℝ → ℝ := fun t ↦ ubarLam * (1 - t) / t
  let φ' : ℝ → ℝ := fun t ↦ -ubarLam / t ^ 2
  have hφ_deriv : ∀ t ∈ Set.Ioo (0 : ℝ) 1, HasDerivWithinAt φ (φ' t) (Set.Ioo 0 1) t := by
    intro t ht
    have ht0 : t ≠ 0 := ht.1.ne'
    have hd : HasDerivAt φ (φ' t) t := by
      have hsub : HasDerivAt (fun s : ℝ ↦ ubarLam * (1 - s)) (-ubarLam) t := by
        simpa [mul_neg, mul_one] using ((hasDerivAt_id t).const_sub 1).const_mul ubarLam
      have hq := hsub.div (hasDerivAt_id t) ht0
      refine hq.congr_deriv ?_
      dsimp [φ']; field_simp [ht0]; ring
    exact hd.hasDerivWithinAt
  have hφ_inj : Set.InjOn φ (Set.Ioo (0 : ℝ) 1) := fun t₁ ht₁ t₂ ht₂ heq ↦ by
    have h1 : t₁ ≠ 0 := ht₁.1.ne'
    have h2 : t₂ ≠ 0 := ht₂.1.ne'
    dsimp [φ] at heq
    have heq1 : (1 - t₁) / t₁ = (1 - t₂) / t₂ :=
      mul_left_cancel₀ hubar.ne' (by simpa only [mul_div_assoc] using heq)
    field_simp [h1, h2] at heq1
    nlinarith
  have hφ_image : φ '' Set.Ioo (0 : ℝ) 1 = Set.Ioi (0 : ℝ) := by
    ext u
    simp only [Set.mem_image, Set.mem_Ioo, Set.mem_Ioi]
    constructor
    · rintro ⟨t, ⟨ht0, ht1⟩, rfl⟩
      dsimp [φ]; positivity
    · intro hu
      refine ⟨ubarLam / (ubarLam + u), ⟨div_pos hubar (by linarith),
        (div_lt_one (by linarith)).mpr (by linarith)⟩, ?_⟩
      dsimp [φ]
      have hden : ubarLam + u ≠ 0 := by linarith
      field_simp [hden, hubar.ne']; ring
  let g : ℝ → ℝ := fun u ↦ u ^ a * (ubarLam + u) ^ b / (x₂ + u)
  have hjac := MeasureTheory.integral_image_eq_integral_abs_deriv_smul
    measurableSet_Ioo hφ_deriv hφ_inj g
  rw [hφ_image] at hjac
  rw [hjac]
  have hIoo_eq : (∫ t in Set.Ioo (0 : ℝ) 1, |φ' t| • g (φ t)) =
      ubarLam ^ (a + b) * ∫ t in Set.Ioo (0 : ℝ) 1,
        t ^ (-a - b - 1) * (1 - t) ^ a * (1 - (1 - x₂ / ubarLam) * t) ^ (-1 : ℝ) := by
    rw [← integral_const_mul]
    refine setIntegral_congr_fun measurableSet_Ioo fun t ⟨ht0, ht1⟩ ↦ ?_
    have h1mt : 0 < 1 - t := sub_pos.mpr ht1
    have hφ_pos : 0 < φ t := by dsimp [φ]; positivity
    have hφ'_abs : |φ' t| = ubarLam / t ^ 2 := by
      dsimp [φ']; rw [abs_div, abs_neg, abs_of_pos hubar, abs_of_pos (sq_pos_of_pos ht0)]
    have hadd_u : ubarLam + φ t = ubarLam / t := by
      dsimp [φ]; field_simp [ht0.ne']; ring
    have hadd_x : x₂ + φ t = ubarLam * (1 - (1 - x₂ / ubarLam) * t) / t := by
      dsimp [φ]; field_simp [ht0.ne', hubar.ne']; ring
    have hden_pos : 0 < 1 - (1 - x₂ / ubarLam) * t := by
      have h1 : 1 - x₂ / ubarLam < 1 := by linarith [div_pos hx₂ hubar]
      have h2 : 0 < 1 - x₂ / ubarLam := sub_pos.mpr ((div_lt_one hubar).mpr hx₂_lt)
      nlinarith
    have hrpow_φ : (φ t) ^ a = ubarLam ^ a * (1 - t) ^ a * t ^ (-a) := by
      dsimp [φ]
      rw [mul_div_assoc, Real.mul_rpow hubar.le (div_nonneg h1mt.le ht0.le),
        Real.div_rpow h1mt.le ht0.le, div_eq_mul_inv, ← Real.rpow_neg ht0.le]
      ring
    have hrpow_u : (ubarLam + φ t) ^ b = ubarLam ^ b * t ^ (-b) := by
      rw [hadd_u, Real.div_rpow hubar.le ht0.le, div_eq_mul_inv, ← Real.rpow_neg ht0.le]
    have htsq : t ^ (-2 : ℝ) = (t ^ 2)⁻¹ := by
      rw [Real.rpow_neg ht0.le, Real.rpow_two]
    have htp : t ^ (-a) * t ^ (-b) * t * (t ^ 2)⁻¹ = t ^ (-a - b - 1) := by
      rw [← htsq]; nth_rw 3 [← Real.rpow_one t]
      rw [← Real.rpow_add ht0, ← Real.rpow_add ht0, ← Real.rpow_add ht0]
      congr 1; ring
    have hup : ubarLam ^ a * ubarLam ^ b * ubarLam⁻¹ * ubarLam = ubarLam ^ (a + b) := by
      rw [mul_assoc (ubarLam ^ a * ubarLam ^ b), inv_mul_cancel₀ hubar.ne', mul_one,
        ← Real.rpow_add hubar]
    simp only [smul_eq_mul, g, hφ'_abs, hadd_x, hrpow_φ, hrpow_u, Real.rpow_neg_one]
    calc (ubarLam / t ^ 2) * (ubarLam ^ a * (1 - t) ^ a * t ^ (-a) * (ubarLam ^ b * t ^ (-b)) /
            (ubarLam * (1 - (1 - x₂ / ubarLam) * t) / t))
        = (ubarLam ^ a * ubarLam ^ b * ubarLam⁻¹ * ubarLam) *
            ((t ^ (-a) * t ^ (-b) * t * (t ^ 2)⁻¹) * (1 - t) ^ a *
              (1 - (1 - x₂ / ubarLam) * t)⁻¹) := by field_simp [ht0.ne', hubar.ne', hden_pos.ne']
      _ = ubarLam ^ (a + b) *
            (t ^ (-a - b - 1) * (1 - t) ^ a * (1 - (1 - x₂ / ubarLam) * t)⁻¹) := by
          rw [hup, htp]
  rw [hIoo_eq, intervalIntegral.integral_of_le zero_le_one,
    MeasureTheory.integral_Ioc_eq_integral_Ioo]

private lemma sum_tsOptionCoeffThree_add_tail_at_zero {a b ubarLam x₂ : ℝ} (ha : 0 < a)
    (ha_int : ∀ m : ℤ, a ≠ m) (_hb_int : ∀ m : ℤ, a + b ≠ m)
    (hb_not_int : ∀ k : ℤ, b ≠ k) (hb_mem : b ∈ Set.Ioo (-a - 2) (-a - 1))
    (hubar : 0 < ubarLam) (hx₂ : 0 < x₂) (hx₂_lt : x₂ < ubarLam) :
    HasSum (fun n₁ : ℕ ↦ tsOptionCoeffThree a b ubarLam n₁ 1 1 x₂)
      (x₂ ^ a * (ubarLam - x₂) ^ b -
        (1 / (Real.Gamma (-a) * Real.Gamma (1 + a))) *
          ∫ u in Set.Ioi (0 : ℝ), u ^ a * (ubarLam + u) ^ b / (x₂ + u)) := by
  have hab_neg1 : a + b < -1 := by linarith [hb_mem.2]
  have hab_gt_neg2 : -2 < a + b := by linarith [hb_mem.1]
  have ha_neg_b_gt1 : 1 < -a - b := by linarith
  have hb_neg : b < 0 := by linarith
  have hc_1ma : ∀ n : ℕ, (1 - a) + n ≠ 0 := fun n h ↦
    ha_int ((n + 1 : ℤ)) (by push_cast; linarith)
  have hz_mem : x₂ / ubarLam ∈ Set.Ioo (0 : ℝ) 1 :=
    ⟨div_pos hx₂ hubar, (div_lt_one hubar).mpr hx₂_lt⟩
  have h1mz_pos : 0 < 1 - x₂ / ubarLam := sub_pos.mpr hz_mem.2
  have h1mz_lt1 : 1 - x₂ / ubarLam < 1 := by linarith [hz_mem.1]
  have hGa_ne : Real.Gamma (-a) ≠ 0 := Real.Gamma_ne_zero fun k hk ↦
    ha_int (k : ℤ) (by push_cast; linarith)
  have hG1ma_ne : Real.Gamma (1 - a) ≠ 0 := Real.Gamma_ne_zero fun k hk ↦
    ha_int ((k + 1 : ℤ)) (by push_cast; linarith)
  have hGb_ne : Real.Gamma (-b) ≠ 0 := Real.Gamma_ne_zero fun k hk ↦
    hb_not_int (k : ℤ) (by push_cast; linarith)
  have hG1pb_ne : Real.Gamma (1 + b) ≠ 0 := Real.Gamma_ne_zero fun k hk ↦
    hb_not_int (-(k + 1 : ℤ)) (by push_cast; linarith)
  have hG1mb_ne : Real.Gamma (1 - b) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
  have hGab_pos : 0 < Real.Gamma (-a - b) := Real.Gamma_pos_of_pos (by linarith)
  have hGa1_pos : 0 < Real.Gamma (1 + a) := Real.Gamma_pos_of_pos (by linarith)
  have h_hyper_sum : HasSum (fun n₁ : ℕ ↦ tsOptionCoeffThree a b ubarLam n₁ 1 1 x₂)
      ((Real.Gamma (-a - b) / (Real.Gamma (1 - a) * Real.Gamma (-b))) * ubarLam ^ (a + b) *
        ordinaryHypergeometric (-a - b) 1 (1 - a) (x₂ / ubarLam)) := by
    have hhs := (hasSum_ordinaryHypergeometric (-a - b) 1 (1 - a)
      (by rw [Real.norm_eq_abs, abs_of_pos hz_mem.1]; exact hz_mem.2)).mul_left
      ((Real.Gamma (-a - b) / (Real.Gamma (1 - a) * Real.Gamma (-b))) * ubarLam ^ (a + b))
    refine hhs.congr_fun fun n₁ ↦ ?_
    rw [tsOptionCoeffThree_def, ite_eq_right_iff.mpr fun h ↦ absurd h (by omega)]
    simp only [Nat.cast_one, mul_one, ordinaryHypergeometricCoefficient]
    have hGn_ab : Real.Gamma ((n₁ : ℝ) - a - b) =
        (ascPochhammer ℝ n₁).eval (-a - b) * Real.Gamma (-a - b) := by
      have h := Real.Gamma_add_nat_div_Gamma_eq (n := n₁) (-a - b) (fun k hk ↦ by
        linarith [Nat.cast_nonneg (α := ℝ) k])
      rw [div_eq_iff hGab_pos.ne'] at h
      rwa [show -a - b + n₁ = (n₁ : ℝ) - a - b by ring] at h
    have hGn_1a : Real.Gamma (1 + (n₁ : ℝ) - a) =
        (ascPochhammer ℝ n₁).eval (1 - a) * Real.Gamma (1 - a) := by
      have h := Real.Gamma_add_nat_div_Gamma_eq (n := n₁) (1 - a)
        (fun k hk ↦ hc_1ma k (by linarith))
      rw [div_eq_iff hG1ma_ne] at h
      rwa [show 1 - a + n₁ = 1 + (n₁ : ℝ) - a by ring] at h
    have hpoch1 : (ascPochhammer ℝ n₁).eval (1 : ℝ) = (n₁.factorial : ℝ) := by
      clear hGn_ab hGn_1a
      induction n₁ with
      | zero => simp
      | succ n ih =>
        rw [ascPochhammer_succ_right, Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_X,
          Polynomial.eval_natCast, ih, Nat.factorial_succ, Nat.cast_mul]; push_cast; ring
    have hpoch_1a_ne : (ascPochhammer ℝ n₁).eval (1 - a) ≠ 0 :=
      ascPochhammer_eval_ne_zero_of_ne_neg_nat (fun k hk ↦ hc_1ma k (by linarith)) n₁
    have hfac_ne : (n₁.factorial : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr n₁.factorial_ne_zero
    have hpow : ubarLam ^ (a + b) * (x₂ / ubarLam) ^ n₁ =
        ubarLam ^ (-(n₁ : ℝ) + a + b) * x₂ ^ n₁ := by
      rw [div_pow]
      conv_rhs =>
        rw [show -(n₁ : ℝ) + a + b = (a + b) - (n₁ : ℝ) by ring,
          Real.rpow_sub hubar, Real.rpow_natCast]
      field_simp [hubar.ne']
    rw [hGn_ab, hGn_1a, hpoch1, mul_assoc _ (ubarLam ^ _) (x₂ ^ n₁), ← hpow]
    simp only [div_pow]
    field_simp [hG1ma_ne, hGb_ne, hpoch_1a_ne, hfac_ne, hubar.ne']
  have hconn := Real.ordinaryHypergeometric_connection_one_sub (a := -a - b) (b := 1) hc_1ma
    (fun k hk ↦ hb_not_int k (by linarith)) hz_mem
  rw [show (-a - b) + 1 - (1 - a) + 1 = 1 - b by ring,
    show (1 - a) - (-a - b) - 1 = b by ring,
    show (-a - b) + 1 - (1 - a) = -b by ring,
    show (1 - a) - (-a - b) = 1 + b by ring,
    show (1 - a) - 1 = -a by ring,
    show b + 1 = 1 + b by ring] at hconn
  have heul := Real.ordinaryHypergeometric_eq_euler_integral (1 : ℝ) (a := -a - b) (c := 1 - b)
    (x := 1 - x₂ / ubarLam) (by linarith) (by linarith)
    (by rw [abs_of_pos h1mz_pos]; exact h1mz_lt1)
  rw [show 1 - b - (-a - b) = 1 + a by ring, show (1 + a - 1 : ℝ) = a by ring] at heul
  have hdiag := ordinaryHypergeometric_diag_eq_one_sub_rpow (a := a) (c := 1 + b)
    (z := 1 - x₂ / ubarLam) (fun n h ↦ hb_not_int (-(n + 1 : ℤ)) (by push_cast; linarith))
    (by rw [abs_of_pos h1mz_pos]; exact h1mz_lt1)
  rw [show 1 - (1 - x₂ / ubarLam) = x₂ / ubarLam by ring] at hdiag
  have hrec_b : Real.Gamma (1 + b) = b * Real.Gamma b := by
    rw [add_comm 1 b]; exact Real.Gamma_add_one (by simpa using hb_not_int 0)
  have hrec_nb : Real.Gamma (1 - b) = -b * Real.Gamma (-b) := by
    have h := Real.Gamma_add_one (neg_ne_zero.mpr (by simpa using hb_not_int 0))
    rwa [show -b + 1 = 1 - b by ring] at h
  have hterm1 :
      (Real.Gamma (-a - b) / (Real.Gamma (1 - a) * Real.Gamma (-b))) * ubarLam ^ (a + b) *
        ((Real.Gamma (1 - a) * Real.Gamma b / (Real.Gamma (1 + b) * Real.Gamma (-a))) *
          ordinaryHypergeometric (-a - b) 1 (1 - b) (1 - x₂ / ubarLam)) =
      -(1 / (Real.Gamma (-a) * Real.Gamma (1 + a))) *
        ∫ u in Set.Ioi (0 : ℝ), u ^ a * (ubarLam + u) ^ b / (x₂ + u) := by
    rw [heul, hypergeom_tail_euler_change_of_vars ha hab_neg1 hubar hx₂ hx₂_lt, hrec_b]
    have hb0 : b ≠ 0 := by simpa using hb_not_int 0
    have hGb0 : Real.Gamma b ≠ 0 := Real.Gamma_ne_zero fun k hk ↦
      hb_not_int (-(k : ℤ)) (by push_cast; linarith)
    have hcoef : (Real.Gamma (-a - b) / (Real.Gamma (1 - a) * Real.Gamma (-b))) *
          (Real.Gamma (1 - a) * Real.Gamma b / ((b * Real.Gamma b) * Real.Gamma (-a))) *
          (Real.Gamma (1 - b) / (Real.Gamma (-a - b) * Real.Gamma (1 + a))) =
        -(1 / (Real.Gamma (-a) * Real.Gamma (1 + a))) := by
      have hnb_eq : Real.Gamma (1 - b) / (b * Real.Gamma (-b)) = -1 := by
        rw [hrec_nb]; field_simp [hb0, hGb_ne]
      calc (Real.Gamma (-a - b) / (Real.Gamma (1 - a) * Real.Gamma (-b))) *
              (Real.Gamma (1 - a) * Real.Gamma b / ((b * Real.Gamma b) * Real.Gamma (-a))) *
              (Real.Gamma (1 - b) / (Real.Gamma (-a - b) * Real.Gamma (1 + a)))
          = (Real.Gamma (-a - b) / Real.Gamma (-a - b)) *
              (Real.Gamma (1 - a) / Real.Gamma (1 - a)) *
              (Real.Gamma b / Real.Gamma b) *
              (Real.Gamma (1 - b) / (b * Real.Gamma (-b))) *
              (1 / (Real.Gamma (-a) * Real.Gamma (1 + a))) := by ring
        _ = 1 * 1 * 1 * (-1) * (1 / (Real.Gamma (-a) * Real.Gamma (1 + a))) := by
            rw [div_self hGab_pos.ne', div_self hG1ma_ne, div_self hGb0, hnb_eq]
        _ = -(1 / (Real.Gamma (-a) * Real.Gamma (1 + a))) := by ring
    calc (Real.Gamma (-a - b) / (Real.Gamma (1 - a) * Real.Gamma (-b))) * ubarLam ^ (a + b) *
            ((Real.Gamma (1 - a) * Real.Gamma b / ((b * Real.Gamma b) * Real.Gamma (-a))) *
              (Real.Gamma (1 - b) / (Real.Gamma (-a - b) * Real.Gamma (1 + a)) *
                ∫ t in (0 : ℝ)..1,
                  t ^ (-a - b - 1) * (1 - t) ^ a * (1 - (1 - x₂ / ubarLam) * t) ^ (-1 : ℝ)))
        = ((Real.Gamma (-a - b) / (Real.Gamma (1 - a) * Real.Gamma (-b))) *
              (Real.Gamma (1 - a) * Real.Gamma b / ((b * Real.Gamma b) * Real.Gamma (-a))) *
              (Real.Gamma (1 - b) / (Real.Gamma (-a - b) * Real.Gamma (1 + a)))) *
            (ubarLam ^ (a + b) * ∫ t in (0 : ℝ)..1,
              t ^ (-a - b - 1) * (1 - t) ^ a * (1 - (1 - x₂ / ubarLam) * t) ^ (-1 : ℝ)) := by ring
      _ = _ := by rw [hcoef]
  have hterm2 :
      (Real.Gamma (-a - b) / (Real.Gamma (1 - a) * Real.Gamma (-b))) * ubarLam ^ (a + b) *
        ((1 - x₂ / ubarLam) ^ b *
          (Real.Gamma (1 - a) * Real.Gamma (-b) / (Real.Gamma (-a - b) * Real.Gamma 1)) *
          ordinaryHypergeometric (1 + b) (-a) (1 + b) (1 - x₂ / ubarLam)) =
      x₂ ^ a * (ubarLam - x₂) ^ b := by
    rw [hdiag, Real.Gamma_one]
    have hpow : ubarLam ^ (a + b) * (1 - x₂ / ubarLam) ^ b * (x₂ / ubarLam) ^ a =
        x₂ ^ a * (ubarLam - x₂) ^ b := by
      rw [Real.rpow_add hubar, Real.div_rpow hx₂.le hubar.le,
        show 1 - x₂ / ubarLam = (ubarLam - x₂) / ubarLam by field_simp [hubar.ne'],
        Real.div_rpow (by linarith) hubar.le]
      field_simp [hubar.ne']
    calc (Real.Gamma (-a - b) / (Real.Gamma (1 - a) * Real.Gamma (-b))) * ubarLam ^ (a + b) *
            ((1 - x₂ / ubarLam) ^ b * (Real.Gamma (1 - a) * Real.Gamma (-b) /
              (Real.Gamma (-a - b) * 1)) * (x₂ / ubarLam) ^ a)
        = (Real.Gamma (-a - b) / Real.Gamma (-a - b)) *
            (Real.Gamma (1 - a) / Real.Gamma (1 - a)) *
            (Real.Gamma (-b) / Real.Gamma (-b)) *
            (ubarLam ^ (a + b) * (1 - x₂ / ubarLam) ^ b * (x₂ / ubarLam) ^ a) := by ring
      _ = 1 * 1 * 1 * (x₂ ^ a * (ubarLam - x₂) ^ b) := by
          rw [div_self hGab_pos.ne', div_self hG1ma_ne, div_self hGb_ne, hpow]
      _ = x₂ ^ a * (ubarLam - x₂) ^ b := by ring
  rw [hconn, mul_add] at h_hyper_sum
  rwa [hterm1, hterm2, neg_mul, ← sub_eq_neg_add] at h_hyper_sum

private lemma hasSum_tsOptionCoeff_n1_of_subinterval {a b ubarLam y x₂ : ℝ} (ha : 0 < a)
    (ha_int : ∀ m : ℤ, a ≠ m) (hb_not_int : ∀ k : ℤ, b ≠ k)
    (hb_mem : b ∈ Set.Ioo (-a - 2) (-a - 1)) (hubar : 0 < ubarLam)
    (hx₂ : 0 < x₂) (hx₂_lt : x₂ < ubarLam) (hy : 0 < y) :
    HasSum (fun n₁ : ℕ ↦ tsOptionCoeff a b ubarLam n₁ 1 1 (-y) x₂)
      (x₂ ^ a * (ubarLam - x₂) ^ b -
        (1 / (Real.Gamma (-a) * Real.Gamma (1 + a))) *
          ∫ t in Set.Ioi y, Real.exp (-x₂ * t) *
            ∫ u in Set.Ioi (0 : ℝ), Real.exp (-t * u) * u ^ a * (ubarLam + u) ^ b) := by
  have hb_int : ∀ m : ℤ, a + b ≠ m := fun m hm ↦ by
    have hm1 : (-2 : ℝ) < (m : ℝ) := by linarith [hb_mem.1]
    have hm2 : (m : ℝ) < (-1 : ℝ) := by linarith [hb_mem.2]
    have h1 : (-2 : ℤ) < m := by exact_mod_cast hm1
    have h2 : m < (-1 : ℤ) := by exact_mod_cast hm2
    omega
  have hab_lt : a + b < -1 := by linarith [hb_mem.2]
  have hab_gt : -2 < a + b := by linarith [hb_mem.1]
  let G : ℝ → ℝ := fun z ↦ ∑' n₁ : ℕ, tsOptionCoeff a b ubarLam n₁ 1 1 (-z) x₂
  let h : ℝ → ℝ := fun t ↦ ∫ u in Set.Ioi (0 : ℝ), Real.exp (-t * u) * u ^ a * (ubarLam + u) ^ b
  let g : ℝ → ℝ := fun t ↦ Real.exp (-x₂ * t) * h t
  let C_pre : ℝ := 1 / (Real.Gamma (-a) * Real.Gamma (1 + a))
  let J : ℝ → ℝ := fun z ↦ C_pre * ∫ t in Set.Ioi z, g t
  have hu_ab_int : IntegrableOn (fun u : ℝ ↦ u ^ a * (ubarLam + u) ^ b) (Set.Ioi (0 : ℝ)) := by
    have hdom1 : IntegrableOn (fun u : ℝ ↦ ubarLam ^ b) (Set.Ioc 0 1) :=
      integrableOn_const (hs := measure_Ioc_lt_top.ne)
    have hdom2 : IntegrableOn (fun u : ℝ ↦ u ^ (a + b)) (Set.Ioi 1) := by
      simpa using integrableOn_Ioi_rpow_of_lt (a := a + b) hab_lt zero_lt_one
    have hmeas : AEStronglyMeasurable (fun u : ℝ ↦ u ^ a * (ubarLam + u) ^ b)
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro u (hu : 0 < u)
      exact ((Real.continuousAt_rpow_const _ a (Or.inl hu.ne')).mul
        ((Real.continuousAt_rpow_const _ b (Or.inl (show ubarLam + u ≠ 0 by linarith))).comp
          (by fun_prop : ContinuousAt (fun t : ℝ ↦ ubarLam + t) u))).continuousWithinAt
    rw [← Set.Ioc_union_Ioi_eq_Ioi (zero_le_one : (0 : ℝ) ≤ 1), integrableOn_union]
    refine ⟨hdom1.mono' (hmeas.mono_set Set.Ioc_subset_Ioi_self) ?_,
      hdom2.mono' (hmeas.mono_set (Set.Ioi_subset_Ioi zero_le_one)) ?_⟩
    · filter_upwards [ae_restrict_mem measurableSet_Ioc] with u ⟨(hu0 : 0 < u), (hu1 : u ≤ 1)⟩
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg hu0.le _)
        (Real.rpow_nonneg (by linarith) _))]
      have h1 : u ^ a ≤ 1 := Real.rpow_le_one hu0.le hu1 ha.le
      have h2 : (ubarLam + u) ^ b ≤ ubarLam ^ b :=
        Real.rpow_le_rpow_of_nonpos hubar (by linarith) (by linarith)
      nlinarith [Real.rpow_nonneg hu0.le a, Real.rpow_nonneg (by linarith : 0 ≤ ubarLam + u) b]
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu1 : 1 < u)
      rw [Real.norm_of_nonneg (mul_nonneg (Real.rpow_nonneg (by linarith) _)
        (Real.rpow_nonneg (by linarith) _))]
      have h2 : (ubarLam + u) ^ b ≤ u ^ b :=
        Real.rpow_le_rpow_of_nonpos (by linarith) (by linarith) (by linarith)
      calc u ^ a * (ubarLam + u) ^ b ≤ u ^ a * u ^ b := by gcongr
        _ = u ^ (a + b) := (Real.rpow_add (by linarith : 0 < u) a b).symm
  have hh_cont : ContinuousOn h (Set.Ioi (0 : ℝ)) := by
    intro t₀ (ht₀ : 0 < t₀)
    refine (MeasureTheory.continuousAt_of_dominated
      (F := fun t u ↦ Real.exp (-t * u) * u ^ a * (ubarLam + u) ^ b)
      (bound := fun u ↦ u ^ a * (ubarLam + u) ^ b) (x₀ := t₀) ?_ ?_ hu_ab_int
      ?_).continuousWithinAt
    · refine Eventually.of_forall fun t ↦ ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro u (hu : 0 < u)
      exact (((Real.continuous_exp.comp (by fun_prop)).continuousAt.mul
        (Real.continuousAt_rpow_const _ a (Or.inl hu.ne'))).mul
        ((Real.continuousAt_rpow_const _ b (Or.inl (show ubarLam + u ≠ 0 by linarith))).comp
          (by fun_prop : ContinuousAt (fun t : ℝ ↦ ubarLam + t) u))).continuousWithinAt
    · filter_upwards [Ioi_mem_nhds ht₀] with t (ht : 0 < t)
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp : Real.exp (-t * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc Real.exp (-t * u) * u ^ a * (ubarLam + u) ^ b
          ≤ 1 * (u ^ a * (ubarLam + u) ^ b) := by rw [mul_assoc]; gcongr
        _ = u ^ a * (ubarLam + u) ^ b := one_mul _
    · exact ae_of_all _ fun u ↦ (by fun_prop : Continuous fun t : ℝ ↦
        Real.exp (-t * u) * u ^ a * (ubarLam + u) ^ b).continuousAt
  let I_ab : ℝ := ∫ u in Set.Ioi (0 : ℝ), u ^ a * (ubarLam + u) ^ b
  have hh_norm_le : ∀ t ∈ Set.Ioi (0 : ℝ), ‖h t‖ ≤ I_ab := fun t (ht : 0 < t) ↦ by
    have hnn : 0 ≤ h t := setIntegral_nonneg measurableSet_Ioi fun u (hu : 0 < u) ↦ by positivity
    rw [Real.norm_of_nonneg hnn]
    have hf_meas : AEStronglyMeasurable
        (fun u : ℝ ↦ Real.exp (-t * u) * u ^ a * (ubarLam + u) ^ b)
        (volume.restrict (Set.Ioi (0 : ℝ))) := by
      refine ContinuousOn.aestronglyMeasurable (fun u (hu : 0 < u) ↦ ?_) measurableSet_Ioi
      exact (((Real.continuous_exp.comp (by fun_prop)).continuousAt.mul
        (Real.continuousAt_rpow_const _ a (Or.inl hu.ne'))).mul
        ((Real.continuousAt_rpow_const _ b (Or.inl (show ubarLam + u ≠ 0 by linarith))).comp
          (by fun_prop : ContinuousAt (fun s : ℝ ↦ ubarLam + s) u))).continuousWithinAt
    have hf_int : IntegrableOn
        (fun u : ℝ ↦ Real.exp (-t * u) * u ^ a * (ubarLam + u) ^ b) (Set.Ioi (0 : ℝ)) := by
      refine hu_ab_int.mono' hf_meas ?_
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp : Real.exp (-t * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      calc Real.exp (-t * u) * u ^ a * (ubarLam + u) ^ b
          ≤ 1 * (u ^ a * (ubarLam + u) ^ b) := by rw [mul_assoc]; gcongr
        _ = u ^ a * (ubarLam + u) ^ b := one_mul _
    refine integral_mono_ae hf_int hu_ab_int ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
    have hexp : Real.exp (-t * u) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
    calc Real.exp (-t * u) * u ^ a * (ubarLam + u) ^ b
        ≤ 1 * (u ^ a * (ubarLam + u) ^ b) := by rw [mul_assoc]; gcongr
      _ = u ^ a * (ubarLam + u) ^ b := one_mul _
  have hg_cont : ContinuousOn g (Set.Ioi (0 : ℝ)) :=
    (Real.continuous_exp.comp (by fun_prop)).continuousOn.mul hh_cont
  have hg_int : IntegrableOn g (Set.Ioi (0 : ℝ)) := by
    refine ((integrableOn_exp_mul_Ioi (a := -x₂) (neg_lt_zero.mpr hx₂) 0).const_mul
        I_ab).mono' (hg_cont.aestronglyMeasurable measurableSet_Ioi) ?_
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t (ht : 0 < t)
    dsimp only [g]
    rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), mul_comm I_ab]
    exact mul_le_mul_of_nonneg_left (hh_norm_le t ht) (Real.exp_nonneg _)
  have hG_add_J_deriv : ∀ z ∈ Set.Ioi (0 : ℝ), HasDerivAt (fun t ↦ G t + J t) 0 z := by
    intro z (hz : 0 < z)
    let M : ℝ := z + 1
    have hM_pos : 0 < M := by linarith
    let K₁ : ℕ := Nat.ceil |-b|
    let K₂ : ℕ := Nat.ceil |1 + a|
    let D₁ : ℝ :=
      (|Real.Gamma (1 + a + b)| / |Real.Gamma (1 + a) * Real.Gamma (-a)|) *
        (2 : ℝ) ^ K₁ * M ^ (-1 - a - b)
    let D₂ : ℝ :=
      (|Real.Gamma (-1 - a - b)| / |Real.Gamma (-a) * Real.Gamma (-b)|) *
        ubarLam ^ (1 + a + b) * (2 : ℝ) ^ K₂ / min (2 + a + b) 1
    let R : ℝ := 2 * ubarLam * M
    let bound : ℕ → ℝ := fun n₁ ↦
      D₁ * (R ^ n₁ / (n₁.factorial : ℝ)) + D₂ * (R ^ n₁ / ((n₁ - 1).factorial : ℝ))
    have hbound_sum : Summable bound := by
      have h1 : Summable fun n₁ : ℕ ↦ D₁ * (R ^ n₁ / (n₁.factorial : ℝ)) :=
        (Real.summable_pow_div_factorial R).mul_left D₁
      have h2 : Summable fun n₁ : ℕ ↦ D₂ * (R ^ n₁ / ((n₁ - 1).factorial : ℝ)) := by
        rw [← summable_nat_add_iff 1]
        refine ((Real.summable_pow_div_factorial R).mul_left (D₂ * R)).congr fun k ↦ ?_
        simp only [Nat.add_sub_cancel, pow_succ']; ring
      exact h1.add h2
    let g' : ℕ → ℝ → ℝ := fun n₁ t ↦
      Real.exp (-x₂ * t) * ((-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ) *
        (tsDensityCoeffOne a b ubarLam n₁ 1 1 t + tsDensityCoeffTwo a b ubarLam n₁ 1 1 t))
    have hg'_bd : ∀ (n₁ : ℕ) (t : ℝ), t ∈ Set.Ioo (0 : ℝ) M → ‖g' n₁ t‖ ≤ bound n₁ := by
      intro n₁ t ⟨ht0, htM⟩
      have hexp : Real.exp (-x₂ * t) ≤ 1 := Real.exp_le_one_iff.mpr (by nlinarith)
      have hG1 : Real.Gamma (1 - (n₁ : ℝ) + a + b) =
          (-1 : ℝ) ^ n₁ * Real.Gamma (1 + a + b) / (ascPochhammer ℝ n₁).eval (-a - b) := by
        have h := Gamma_sub_nat_eq (1 + a + b)
          (fun m hm ↦ hb_int (m - 1) (by push_cast; linarith)) n₁
        rwa [show 1 + a + b - (n₁ : ℝ) = 1 - (n₁ : ℝ) + a + b by ring,
          show 1 - (1 + a + b) = -a - b by ring] at h
      have hpoch_ab : (n₁.factorial : ℝ) ≤ (ascPochhammer ℝ n₁).eval (-a - b) :=
        factorial_le_ascPochhammer_of_one_lt (by linarith) n₁
      have hpoch_b := abs_ascPochhammer_div_factorial_le (-b) n₁
      have h1_le :
          |(-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ) * tsDensityCoeffOne a b ubarLam n₁ 1 1 t| ≤
            D₁ * (R ^ n₁ / (n₁.factorial : ℝ)) := by
        rw [tsDensityCoeffOne_def]
        simp only [Nat.cast_one, mul_one]
        rw [hG1]
        have ht_rpow : t ^ (-1 + (n₁ : ℝ) - a - b) ≤ M ^ (-1 - a - b) * M ^ n₁ := by
          have hexp_pos : 0 ≤ -1 + (n₁ : ℝ) - a - b := by
            linarith [Nat.cast_nonneg (α := ℝ) n₁]
          calc t ^ (-1 + (n₁ : ℝ) - a - b)
              ≤ M ^ (-1 + (n₁ : ℝ) - a - b) :=
                Real.rpow_le_rpow ht0.le htM.le hexp_pos
            _ = M ^ (-1 - a - b) * M ^ n₁ := by
                rw [show -1 + (n₁ : ℝ) - a - b = (-1 - a - b) + (n₁ : ℝ) by ring,
                  Real.rpow_add hM_pos, Real.rpow_natCast]
        have hpoch_ab_pos : (0 : ℝ) < (ascPochhammer ℝ n₁).eval (-a - b) :=
          lt_of_lt_of_le (Nat.cast_pos.mpr n₁.factorial_pos) hpoch_ab
        have hinv_ab : |(ascPochhammer ℝ n₁).eval (-a - b)|⁻¹ ≤ (n₁.factorial : ℝ)⁻¹ := by
          rw [abs_of_pos hpoch_ab_pos]
          exact inv_anti₀ (Nat.cast_pos.mpr n₁.factorial_pos) hpoch_ab
        have hfac_pos : (0 : ℝ) < n₁.factorial := Nat.cast_pos.mpr n₁.factorial_pos
        rw [abs_mul ((-1 : ℝ) ^ n₁ / _), abs_div ((-1 : ℝ) ^ n₁), abs_pow, abs_neg, abs_one,
          one_pow, abs_of_pos hfac_pos, abs_mul _ (t ^ _), abs_mul _ (ubarLam ^ n₁),
          abs_mul ((ascPochhammer ℝ n₁).eval (-b)),
          abs_div _ (Real.Gamma (1 + a) * Real.Gamma (-a)),
          abs_div ((-1 : ℝ) ^ n₁ * Real.Gamma (1 + a + b)), abs_mul ((-1 : ℝ) ^ n₁), abs_pow,
          abs_neg, abs_one, one_pow, one_mul, abs_pow, abs_of_pos hubar,
          abs_of_pos (Real.rpow_pos_of_pos ht0 _)]
        calc 1 / (n₁.factorial : ℝ) *
              (|(ascPochhammer ℝ n₁).eval (-b)| *
                ((|Real.Gamma (1 + a + b)| / |(ascPochhammer ℝ n₁).eval (-a - b)|) /
                  |Real.Gamma (1 + a) * Real.Gamma (-a)|) *
                ubarLam ^ n₁ * t ^ (-1 + (n₁ : ℝ) - a - b))
            = (|(ascPochhammer ℝ n₁).eval (-b)| / (n₁.factorial : ℝ)) *
                (|Real.Gamma (1 + a + b)| / |Real.Gamma (1 + a) * Real.Gamma (-a)|) *
                (ubarLam ^ n₁ * |(ascPochhammer ℝ n₁).eval (-a - b)|⁻¹) *
                t ^ (-1 + (n₁ : ℝ) - a - b) := by ring
          _ ≤ (2 : ℝ) ^ (K₁ + n₁) *
                (|Real.Gamma (1 + a + b)| / |Real.Gamma (1 + a) * Real.Gamma (-a)|) *
                (ubarLam ^ n₁ * (n₁.factorial : ℝ)⁻¹) * (M ^ (-1 - a - b) * M ^ n₁) := by
              gcongr
          _ = D₁ * (R ^ n₁ / (n₁.factorial : ℝ)) := by
              dsimp only [D₁, R]
              rw [pow_add, mul_pow, mul_pow, div_eq_mul_inv]; ring
      have hG2 : Real.Gamma (-1 - (n₁ : ℝ) - a - b) =
          (-1 : ℝ) ^ n₁ * Real.Gamma (-1 - a - b) / (ascPochhammer ℝ n₁).eval (2 + a + b) := by
        have h := Gamma_sub_nat_eq (-1 - a - b)
          (fun m hm ↦ hb_int (-1 - m) (by push_cast; linarith)) n₁
        rwa [show -1 - a - b - (n₁ : ℝ) = -1 - (n₁ : ℝ) - a - b by ring,
          show 1 - (-1 - a - b) = 2 + a + b by ring] at h
      have hpoch_1a_eq : Real.Gamma (1 + (n₁ : ℝ) + a) =
          (ascPochhammer ℝ n₁).eval (1 + a) * Real.Gamma (1 + a) := by
        have hGa : Real.Gamma (1 + a) ≠ 0 := (Real.Gamma_pos_of_pos (by linarith)).ne'
        have hrec := Real.Gamma_add_nat_div_Gamma_eq (n := n₁) (1 + a) fun k hk ↦ by
          have hm := ha_int (-1 - (k : ℤ))
          apply hm; push_cast; linarith
        rw [div_eq_iff hGa, show 1 + a + n₁ = 1 + (n₁ : ℝ) + a by ring] at hrec
        exact hrec
      have hpoch_1a_bd := abs_ascPochhammer_div_factorial_le (1 + a) n₁
      have hpoch_2ab := pred_factorial_mul_le_ascPochhammer_of_pos (r := 2 + a + b)
        (by linarith) n₁
      have hmin_pos : 0 < min (2 + a + b) 1 := lt_min (by linarith) one_pos
      have hpoch_2ab_pos : 0 < (ascPochhammer ℝ n₁).eval (2 + a + b) :=
        lt_of_lt_of_le (mul_pos hmin_pos (Nat.cast_pos.mpr (n₁ - 1).factorial_pos)) hpoch_2ab
      have h2_le :
          |(-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ) * tsDensityCoeffTwo a b ubarLam n₁ 1 1 t| ≤
            D₂ * (R ^ n₁ / ((n₁ - 1).factorial : ℝ)) := by
        rw [tsDensityCoeffTwo_def]
        simp only [Nat.cast_one, mul_one]
        rw [hG2, hpoch_1a_eq]
        have hinv_2ab : |(ascPochhammer ℝ n₁).eval (2 + a + b)|⁻¹ ≤
            (min (2 + a + b) 1 * ((n₁ - 1).factorial : ℝ))⁻¹ := by
          rw [abs_of_pos hpoch_2ab_pos]
          exact inv_anti₀ (mul_pos hmin_pos (Nat.cast_pos.mpr (n₁ - 1).factorial_pos)) hpoch_2ab
        have hfac_pos : (0 : ℝ) < n₁.factorial := Nat.cast_pos.mpr n₁.factorial_pos
        have hGa_pos : 0 < Real.Gamma (1 + a) := Real.Gamma_pos_of_pos (by linarith)
        have hden_eq : |Real.Gamma (-a) * Real.Gamma (1 + a) * Real.Gamma (-b)| =
            |Real.Gamma (-a) * Real.Gamma (-b)| * Real.Gamma (1 + a) := by
          rw [mul_comm (Real.Gamma (-a)) (Real.Gamma (1 + a)), mul_assoc, abs_mul,
            abs_of_pos hGa_pos, mul_comm (Real.Gamma (1 + a))]
        have hpow_u : ubarLam ^ (1 + (n₁ : ℝ) + a + b) = ubarLam ^ (1 + a + b) * ubarLam ^ n₁ := by
          rw [show 1 + (n₁ : ℝ) + a + b = (1 + a + b) + (n₁ : ℝ) by ring,
            Real.rpow_add hubar, Real.rpow_natCast]
        rw [hpow_u, abs_mul, abs_div, abs_pow, abs_neg, abs_one, one_pow, abs_of_pos hfac_pos,
          abs_mul, abs_mul, abs_div, abs_mul, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul, abs_mul, abs_of_pos hGa_pos, hden_eq, abs_mul (ubarLam ^ (1 + a + b)),
          abs_of_pos (Real.rpow_pos_of_pos hubar _),
          abs_of_pos (pow_pos hubar _), abs_of_pos (pow_pos ht0 _)]
        have hcancel : (|Real.Gamma (-1 - a - b)| / |(ascPochhammer ℝ n₁).eval (2 + a + b)| *
              (|(ascPochhammer ℝ n₁).eval (1 + a)| * Real.Gamma (1 + a)) /
              (|Real.Gamma (-a) * Real.Gamma (-b)| * Real.Gamma (1 + a))) =
            (|Real.Gamma (-1 - a - b)| / |(ascPochhammer ℝ n₁).eval (2 + a + b)| *
              |(ascPochhammer ℝ n₁).eval (1 + a)|) / |Real.Gamma (-a) * Real.Gamma (-b)| := by
          rw [← mul_assoc, mul_div_mul_right _ _ hGa_pos.ne']
        rw [hcancel]
        calc 1 / (n₁.factorial : ℝ) *
              (((|Real.Gamma (-1 - a - b)| / |(ascPochhammer ℝ n₁).eval (2 + a + b)| *
                  |(ascPochhammer ℝ n₁).eval (1 + a)|) /
                  |Real.Gamma (-a) * Real.Gamma (-b)|) *
                (ubarLam ^ (1 + a + b) * ubarLam ^ n₁) * t ^ n₁)
            ≤ 1 / (n₁.factorial : ℝ) *
                (((|Real.Gamma (-1 - a - b)| / |(ascPochhammer ℝ n₁).eval (2 + a + b)| *
                    |(ascPochhammer ℝ n₁).eval (1 + a)|) /
                    |Real.Gamma (-a) * Real.Gamma (-b)|) *
                  (ubarLam ^ (1 + a + b) * ubarLam ^ n₁) * M ^ n₁) := by
              gcongr
          _ = (|(ascPochhammer ℝ n₁).eval (1 + a)| / (n₁.factorial : ℝ)) *
                (|Real.Gamma (-1 - a - b)| / |Real.Gamma (-a) * Real.Gamma (-b)|) *
                ubarLam ^ (1 + a + b) * ubarLam ^ n₁ * M ^ n₁ *
                |(ascPochhammer ℝ n₁).eval (2 + a + b)|⁻¹ := by ring
          _ ≤ (2 : ℝ) ^ (K₂ + n₁) *
                (|Real.Gamma (-1 - a - b)| / |Real.Gamma (-a) * Real.Gamma (-b)|) *
                ubarLam ^ (1 + a + b) * ubarLam ^ n₁ * M ^ n₁ *
                (min (2 + a + b) 1 * ((n₁ - 1).factorial : ℝ))⁻¹ := by
              gcongr
          _ = D₂ * (R ^ n₁ / ((n₁ - 1).factorial : ℝ)) := by
              dsimp only [D₂, R]
              rw [pow_add, mul_pow, mul_pow, div_eq_mul_inv, mul_inv]; ring
      dsimp only [g']
      rw [norm_mul, Real.norm_of_nonneg (Real.exp_nonneg _), Real.norm_eq_abs, mul_add]
      calc Real.exp (-x₂ * t) *
              |(-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ) * tsDensityCoeffOne a b ubarLam n₁ 1 1 t +
                (-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ) * tsDensityCoeffTwo a b ubarLam n₁ 1 1 t|
          ≤ 1 * (|(-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ) * tsDensityCoeffOne a b ubarLam n₁ 1 1 t| +
              |(-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ) * tsDensityCoeffTwo a b ubarLam n₁ 1 1 t|) :=
            mul_le_mul hexp (abs_add_le _ _) (abs_nonneg _) zero_le_one
        _ ≤ bound n₁ := by rw [one_mul]; exact add_le_add h1_le h2_le
    have hG_deriv_raw := hasDerivAt_tsum_of_isPreconnected hbound_sum isOpen_Ioo isPreconnected_Ioo
      (fun n₁ t ht ↦ hasDerivAt_tsOptionCoeff_term hx₂ ha_int hb_int n₁ ht.1) hg'_bd
      (y₀ := M / 2) ⟨half_pos hM_pos, half_lt_self hM_pos⟩
      (summable_tsOptionCoeff_of_mem ha hubar hx₂ hx₂_lt (half_pos hM_pos) hb_int)
      ⟨hz, by dsimp [M]; linarith⟩
    have hsum_g' : (∑' n₁ : ℕ, g' n₁ z) = C_pre * g z := by
      have hs := (hasSum_tsDensityCoeffOne_two_eq_integral ha hubar hz hb_int).mul_left
        (Real.exp (-x₂ * z))
      exact hs.tsum_eq.trans (by dsimp only [C_pre, g, h]; ring)
    have hG_deriv : HasDerivAt G (C_pre * g z) z := hsum_g' ▸ hG_deriv_raw
    have hJ_deriv : HasDerivAt J (-(C_pre * g z)) z := by
      have hd := (hg_int.hasDerivAt_integral_Ioi
        (hg_cont.continuousAt (Ioi_mem_nhds hz)) hz).const_mul C_pre
      exact hd.congr_deriv (by ring)
    exact (hG_deriv.add hJ_deriv).congr_deriv (by ring)
  have hconst : ∀ y₁ y₂ : ℝ, y₁ ∈ Set.Ioi (0 : ℝ) → y₂ ∈ Set.Ioi (0 : ℝ) →
      G y₁ + J y₁ = G y₂ + J y₂ := fun y₁ y₂ hy₁ hy₂ ↦
    isPreconnected_Ioi.eq_of_hasDerivWithinAt_zero
      (fun t ht ↦ (hG_add_J_deriv t ht).hasDerivWithinAt) hy₁ hy₂
  let yseq : ℕ → ℝ := fun n ↦ ((n : ℝ) + 1)⁻¹
  have hyseq_pos : ∀ n : ℕ, 0 < yseq n := fun n ↦ by dsimp [yseq]; positivity
  have hyseq_le1 : ∀ n : ℕ, yseq n ≤ 1 := fun n ↦ by
    dsimp [yseq]
    exact inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
  have hyseq_tendsto : Tendsto yseq atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_natCast_atTop_atTop.atTop_add tendsto_const_nhds)
  have hJ_tendsto : Tendsto (fun n ↦ J (yseq n)) atTop
      (𝓝 (C_pre * ∫ u in Set.Ioi (0 : ℝ), u ^ a * (ubarLam + u) ^ b / (x₂ + u))) := by
    have hrew : (fun n : ℕ ↦ J (yseq n)) = fun n : ℕ ↦
        C_pre * ∫ u in Set.Ioi (0 : ℝ),
          (Real.exp (-(x₂ + u) * yseq n) / (x₂ + u)) * u ^ a * (ubarLam + u) ^ b := by
      ext n; dsimp only [J, g, h]
      rw [laplaceTail_double_eq_single ha hubar hx₂ (hyseq_pos n)]
    rw [hrew]
    refine Filter.Tendsto.const_mul C_pre ?_
    refine tendsto_integral_of_dominated_convergence
      (F := fun n u ↦ (Real.exp (-(x₂ + u) * yseq n) / (x₂ + u)) * u ^ a * (ubarLam + u) ^ b)
      (f := fun u ↦ u ^ a * (ubarLam + u) ^ b / (x₂ + u))
      (bound := fun u ↦ x₂⁻¹ * (u ^ a * (ubarLam + u) ^ b)) ?_ (hu_ab_int.const_mul x₂⁻¹) ?_ ?_
    · intro n
      refine ContinuousOn.aestronglyMeasurable ?_ measurableSet_Ioi
      intro u (hu : 0 < u)
      have h1c : ContinuousAt (fun t : ℝ ↦ Real.exp (-(x₂ + t) * yseq n) / (x₂ + t)) u :=
        (Real.continuous_exp.comp (by fun_prop)).continuousAt.div (by fun_prop) (by linarith)
      have h2c : ContinuousAt (fun t : ℝ ↦ t ^ a) u :=
        Real.continuousAt_rpow_const _ a (Or.inl hu.ne')
      have h3c : ContinuousAt (fun t : ℝ ↦ (ubarLam + t) ^ b) u :=
        (Real.continuousAt_rpow_const _ b (Or.inl (show ubarLam + u ≠ 0 by linarith))).comp
          (by fun_prop : ContinuousAt (fun t : ℝ ↦ ubarLam + t) u)
      exact ((h1c.mul h2c).mul h3c).continuousWithinAt
    · intro n
      filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      rw [Real.norm_of_nonneg (by positivity)]
      have hexp : Real.exp (-(x₂ + u) * yseq n) ≤ 1 :=
        Real.exp_le_one_iff.mpr (by nlinarith [hyseq_pos n])
      have hden : (x₂ + u)⁻¹ ≤ x₂⁻¹ := inv_anti₀ hx₂ (by linarith)
      calc (Real.exp (-(x₂ + u) * yseq n) / (x₂ + u)) * u ^ a * (ubarLam + u) ^ b
          ≤ (1 / (x₂ + u)) * (u ^ a * (ubarLam + u) ^ b) := by
            rw [mul_assoc]; gcongr
        _ = (x₂ + u)⁻¹ * (u ^ a * (ubarLam + u) ^ b) := by rw [one_div]
        _ ≤ x₂⁻¹ * (u ^ a * (ubarLam + u) ^ b) := by gcongr
    · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u (hu : 0 < u)
      have hexp_lim : Tendsto (fun n : ℕ ↦ Real.exp (-(x₂ + u) * yseq n)) atTop (𝓝 1) := by
        have harg : Tendsto (fun n : ℕ ↦ -(x₂ + u) * yseq n) atTop (𝓝 0) := by
          simpa using hyseq_tendsto.const_mul (-(x₂ + u))
        simpa [Function.comp_def] using (Real.continuous_exp.tendsto 0).comp harg
      have hlim := ((hexp_lim.div_const (x₂ + u)).mul_const (u ^ a)).mul_const ((ubarLam + u) ^ b)
      rwa [show 1 / (x₂ + u) * u ^ a * (ubarLam + u) ^ b =
          u ^ a * (ubarLam + u) ^ b / (x₂ + u) by ring] at hlim
  let Rterm : ℕ → ℝ → ℝ := fun n₁ z ↦
    ((-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ)) *
      (tsOptionCoeffOne a b ubarLam n₁ 1 1 (-z) x₂ +
        tsOptionCoeffTwo a b ubarLam n₁ 1 1 (-z) x₂)
  have hS3 := sum_tsOptionCoeffThree_add_tail_at_zero ha ha_int hb_int hb_not_int hb_mem hubar
    hx₂ hx₂_lt
  let S₀ : ℝ := x₂ ^ a * (ubarLam - x₂) ^ b -
    C_pre * ∫ u in Set.Ioi (0 : ℝ), u ^ a * (ubarLam + u) ^ b / (x₂ + u)
  have hS3' : HasSum (fun n₁ : ℕ ↦ tsOptionCoeffThree a b ubarLam n₁ 1 1 x₂) S₀ := hS3
  have hG_split : ∀ z > 0, G z = (∑' n₁ : ℕ, Rterm n₁ z) + S₀ := fun z hz ↦ by
    have hsumG := summable_tsOptionCoeff_of_mem ha hubar hx₂ hx₂_lt hz hb_int
    have hsumR : Summable fun n₁ : ℕ ↦ Rterm n₁ z := by
      refine (hsumG.sub hS3'.summable).congr fun n₁ ↦ ?_
      dsimp only [Rterm]; rw [tsOptionCoeff_def]; ring
    dsimp only [G]
    simp_rw [show ∀ n₁, tsOptionCoeff a b ubarLam n₁ 1 1 (-z) x₂ =
        Rterm n₁ z + tsOptionCoeffThree a b ubarLam n₁ 1 1 x₂ from
      fun n₁ ↦ tsOptionCoeff_def a b ubarLam n₁ 1 1 (-z) x₂]
    rw [hsumR.tsum_add hS3'.summable, hS3'.tsum_eq]
  have hR_tendsto : Tendsto (fun n : ℕ ↦ ∑' n₁ : ℕ, Rterm n₁ (yseq n)) atTop (𝓝 0) := by
    let K₁ : ℕ := Nat.ceil |-b|
    let K₂ : ℕ := Nat.ceil |1 + a|
    let C₁ : ℝ := (|Real.Gamma (1 + a + b)| / |Real.Gamma (1 + a) * Real.Gamma (-a)|) *
      (2 : ℝ) ^ K₁ * Real.exp x₂
    let C₂ : ℝ := (|Real.Gamma (-1 - a - b)| / |Real.Gamma (-a) * Real.Gamma (-b)|) *
      ubarLam ^ (1 + a + b) * (2 : ℝ) ^ K₂ / min (2 + a + b) 1 * Real.exp x₂
    let U : ℝ := 2 * ubarLam
    let B : ℕ → ℝ := fun n₁ ↦
      C₁ * (U ^ n₁ / (n₁.factorial : ℝ)) + C₂ * (U ^ n₁ / ((n₁ - 1).factorial : ℝ))
    have hB_sum : Summable B := by
      have h1 := (Real.summable_pow_div_factorial U).mul_left C₁
      have h2 : Summable fun n₁ : ℕ ↦ C₂ * (U ^ n₁ / ((n₁ - 1).factorial : ℝ)) := by
        rw [← summable_nat_add_iff 1]
        refine ((Real.summable_pow_div_factorial U).mul_left (C₂ * U)).congr fun k ↦ ?_
        simp only [Nat.add_sub_cancel, pow_succ']; ring
      exact h1.add h2
    have hlow_bd : ∀ {s x : ℝ}, 1 ≤ s → 0 < x → x ≤ x₂ →
        |Real.analyticLowerGammaSeries s x| ≤ Real.exp x₂ := fun {s x} hs hx0 hx_le ↦ by
      have hsum_s := Real.hasSum_analyticLowerGammaSeries s x
      have hterm : ∀ k : ℕ, ‖(-x) ^ k / ((k.factorial : ℝ) * (s + k))‖ ≤
          x₂ ^ k / (k.factorial : ℝ) := fun k ↦ by
        have hsk : 1 ≤ s + (k : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) k]
        have hfac : (0 : ℝ) < k.factorial := Nat.cast_pos.mpr k.factorial_pos
        rw [Real.norm_eq_abs, abs_div, abs_pow, abs_neg, abs_of_pos hx0, abs_mul,
          abs_of_pos hfac, abs_of_pos (by linarith)]
        calc x ^ k / ((k.factorial : ℝ) * (s + k))
            ≤ x₂ ^ k / ((k.factorial : ℝ) * 1) :=
              div_le_div₀ (pow_nonneg (hx0.le.trans hx_le) k) (pow_le_pow_left₀ hx0.le hx_le k)
                (mul_pos hfac one_pos) (mul_le_mul_of_nonneg_left hsk hfac.le)
          _ = x₂ ^ k / (k.factorial : ℝ) := by rw [mul_one]
      have hbd_sum := Real.summable_pow_div_factorial x₂
      rw [← Real.norm_eq_abs, ← hsum_s.tsum_eq]
      exact (norm_tsum_le_tsum_norm hsum_s.summable.norm).trans
        ((Summable.tsum_le_tsum hterm hsum_s.summable.norm hbd_sum).trans_eq
          (Real.exp_eq_exp_ℝ ▸ (NormedSpace.expSeries_div_hasSum_exp x₂).tsum_eq))
    have hR_lim : ∀ n₁ : ℕ, Tendsto (fun n : ℕ ↦ Rterm n₁ (yseq n)) atTop (𝓝 0) := fun n₁ ↦ by
      have hs1 : 1 < (n₁ : ℝ) - a - b := by linarith [Nat.cast_nonneg (α := ℝ) n₁]
      have hs2 : 1 ≤ 1 + (n₁ : ℝ) := by linarith [Nat.cast_nonneg (α := ℝ) n₁]
      have hpow1 : Tendsto (fun n : ℕ ↦ yseq n ^ ((n₁ : ℝ) - a - b)) atTop (𝓝 0) := by
        rw [← Real.zero_rpow (by linarith : (n₁ : ℝ) - a - b ≠ 0)]
        exact (Real.continuousAt_rpow_const 0 _ (Or.inr (by linarith))).tendsto.comp hyseq_tendsto
      have hpow2 : Tendsto (fun n : ℕ ↦ yseq n ^ (1 + n₁)) atTop (𝓝 0) := by
        simpa using hyseq_tendsto.pow (1 + n₁)
      have hc1 : Tendsto (fun n : ℕ ↦
            (-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ) * tsOptionCoeffOne a b ubarLam n₁ 1 1 (-yseq n) x₂)
          atTop (𝓝 0) := by
        let K₁c : ℝ := (-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ) *
          ((ascPochhammer ℝ n₁).eval (-b) *
            (Real.Gamma (1 - (n₁ : ℝ) + a + b) / (Real.Gamma (1 + a) * Real.Gamma (-a))) *
            ubarLam ^ n₁)
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ ?_) (by simpa only [mul_zero] using hpow1.const_mul (|K₁c| * Real.exp x₂)))
        rw [tsOptionCoeffOne_def]
        simp only [Nat.cast_one, mul_one, one_ne_zero, false_and, ↓reduceIte, neg_neg,
          Real.analyticLowerGamma_of_pos_right _ (mul_pos (hyseq_pos n) hx₂)]
        have hxy : x₂ ^ (-(n₁ : ℝ) + a + b) * (yseq n * x₂) ^ ((n₁ : ℝ) - a - b) =
            yseq n ^ ((n₁ : ℝ) - a - b) := by
          rw [Real.mul_rpow (hyseq_pos n).le hx₂.le, mul_comm (yseq n ^ _), ← mul_assoc,
            ← Real.rpow_add hx₂, show -(n₁ : ℝ) + a + b + ((n₁ : ℝ) - a - b) = 0 by ring,
            Real.rpow_zero, one_mul]
        have heq_t : (-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ) *
              ((ascPochhammer ℝ n₁).eval (-b) *
                (Real.Gamma (1 - (n₁ : ℝ) + a + b) / (Real.Gamma (1 + a) * Real.Gamma (-a))) *
                ubarLam ^ n₁ * x₂ ^ (-(n₁ : ℝ) + a + b) *
                ((yseq n * x₂) ^ ((n₁ : ℝ) - a - b) *
                  Real.analyticLowerGammaSeries ((n₁ : ℝ) - a - b) (yseq n * x₂))) =
            K₁c * yseq n ^ ((n₁ : ℝ) - a - b) *
              Real.analyticLowerGammaSeries ((n₁ : ℝ) - a - b) (yseq n * x₂) := by
          dsimp only [K₁c]; rw [← hxy]; ring
        rw [Real.norm_eq_abs, heq_t, abs_mul, abs_mul,
          abs_of_pos (Real.rpow_pos_of_pos (hyseq_pos n) _)]
        have hbd := hlow_bd hs1.le (mul_pos (hyseq_pos n) hx₂)
          (mul_le_of_le_one_left hx₂.le (hyseq_le1 n))
        calc |K₁c| * yseq n ^ ((n₁ : ℝ) - a - b) *
              |Real.analyticLowerGammaSeries ((n₁ : ℝ) - a - b) (yseq n * x₂)|
            ≤ |K₁c| * yseq n ^ ((n₁ : ℝ) - a - b) * Real.exp x₂ := by gcongr
          _ = |K₁c| * Real.exp x₂ * yseq n ^ ((n₁ : ℝ) - a - b) := by ring
      have hc2 : Tendsto (fun n : ℕ ↦
            (-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ) * tsOptionCoeffTwo a b ubarLam n₁ 1 1 (-yseq n) x₂)
          atTop (𝓝 0) := by
        let K₂c : ℝ := (-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ) *
          ((ascPochhammer ℝ n₁).eval (1 + a) *
            (Real.Gamma (-1 - (n₁ : ℝ) - a - b) / (Real.Gamma (-a) * Real.Gamma (-b))) *
            ubarLam ^ (1 + (n₁ : ℝ) + a + b))
        refine tendsto_zero_iff_norm_tendsto_zero.mpr (squeeze_zero (fun _ ↦ norm_nonneg _)
          (fun n ↦ ?_) (by simpa only [mul_zero] using hpow2.const_mul (|K₂c| * Real.exp x₂)))
        rw [tsOptionCoeffTwo_def]
        simp only [Nat.cast_one, mul_one, one_ne_zero, false_and, ↓reduceIte, neg_neg,
          Real.analyticLowerGamma_of_pos_right _ (mul_pos (hyseq_pos n) hx₂)]
        have hxy : x₂ ^ (-1 - (n₁ : ℝ)) * (yseq n * x₂) ^ (1 + (n₁ : ℝ)) = yseq n ^ (1 + n₁) := by
          rw [Real.mul_rpow (hyseq_pos n).le hx₂.le, mul_comm (yseq n ^ _), ← mul_assoc,
            ← Real.rpow_add hx₂, show -1 - (n₁ : ℝ) + (1 + (n₁ : ℝ)) = 0 by ring,
            Real.rpow_zero, one_mul, show 1 + (n₁ : ℝ) = ((1 + n₁ : ℕ) : ℝ) by push_cast; rfl,
            Real.rpow_natCast]
        have heq_t : (-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ) *
              ((ascPochhammer ℝ n₁).eval (1 + a) *
                (Real.Gamma (-1 - (n₁ : ℝ) - a - b) / (Real.Gamma (-a) * Real.Gamma (-b))) *
                ubarLam ^ (1 + (n₁ : ℝ) + a + b) * x₂ ^ (-1 - (n₁ : ℝ)) *
                ((yseq n * x₂) ^ (1 + (n₁ : ℝ)) *
                  Real.analyticLowerGammaSeries (1 + (n₁ : ℝ)) (yseq n * x₂))) =
            K₂c * yseq n ^ (1 + n₁) *
              Real.analyticLowerGammaSeries (1 + (n₁ : ℝ)) (yseq n * x₂) := by
          dsimp only [K₂c]; rw [← hxy]; ring
        rw [Real.norm_eq_abs, heq_t, abs_mul, abs_mul, abs_of_pos (pow_pos (hyseq_pos n) _)]
        have hbd := hlow_bd hs2 (mul_pos (hyseq_pos n) hx₂)
          (mul_le_of_le_one_left hx₂.le (hyseq_le1 n))
        calc |K₂c| * yseq n ^ (1 + n₁) *
              |Real.analyticLowerGammaSeries (1 + (n₁ : ℝ)) (yseq n * x₂)|
            ≤ |K₂c| * yseq n ^ (1 + n₁) * Real.exp x₂ := by gcongr
          _ = |K₂c| * Real.exp x₂ * yseq n ^ (1 + n₁) := by ring
      simpa only [Rterm, mul_add, add_zero] using hc1.add hc2
    have hR_bd : ∀ n n₁ : ℕ, ‖Rterm n₁ (yseq n)‖ ≤ B n₁ := fun n n₁ ↦ by
      have hz0 : 0 < yseq n := hyseq_pos n
      have hz1 : yseq n ≤ 1 := hyseq_le1 n
      have hG1 : Real.Gamma (1 - (n₁ : ℝ) + a + b) =
          (-1 : ℝ) ^ n₁ * Real.Gamma (1 + a + b) / (ascPochhammer ℝ n₁).eval (-a - b) := by
        have h := Gamma_sub_nat_eq (1 + a + b)
          (fun m hm ↦ hb_int (m - 1) (by push_cast; linarith)) n₁
        rwa [show 1 + a + b - (n₁ : ℝ) = 1 - (n₁ : ℝ) + a + b by ring,
          show 1 - (1 + a + b) = -a - b by ring] at h
      have hpoch_ab : (n₁.factorial : ℝ) ≤ (ascPochhammer ℝ n₁).eval (-a - b) :=
        factorial_le_ascPochhammer_of_one_lt (by linarith) n₁
      have hpoch_ab_pos : (0 : ℝ) < (ascPochhammer ℝ n₁).eval (-a - b) :=
        lt_of_lt_of_le (Nat.cast_pos.mpr n₁.factorial_pos) hpoch_ab
      have hinv_ab : |(ascPochhammer ℝ n₁).eval (-a - b)|⁻¹ ≤ (n₁.factorial : ℝ)⁻¹ := by
        rw [abs_of_pos hpoch_ab_pos]
        exact inv_anti₀ (Nat.cast_pos.mpr n₁.factorial_pos) hpoch_ab
      have hpoch_b := abs_ascPochhammer_div_factorial_le (-b) n₁
      have h1_bd : |(-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ) *
            tsOptionCoeffOne a b ubarLam n₁ 1 1 (-yseq n) x₂| ≤
          C₁ * (U ^ n₁ / (n₁.factorial : ℝ)) := by
        rw [tsOptionCoeffOne_def]
        simp only [Nat.cast_one, mul_one, one_ne_zero, false_and, ↓reduceIte, neg_neg,
          Real.analyticLowerGamma_of_pos_right _ (mul_pos hz0 hx₂)]
        rw [hG1]
        have hxy : x₂ ^ (-(n₁ : ℝ) + a + b) * (yseq n * x₂) ^ ((n₁ : ℝ) - a - b) =
            yseq n ^ ((n₁ : ℝ) - a - b) := by
          rw [Real.mul_rpow hz0.le hx₂.le, mul_comm (yseq n ^ _), ← mul_assoc,
            ← Real.rpow_add hx₂, show -(n₁ : ℝ) + a + b + ((n₁ : ℝ) - a - b) = 0 by ring,
            Real.rpow_zero, one_mul]
        have hy_le1 : yseq n ^ ((n₁ : ℝ) - a - b) ≤ 1 :=
          Real.rpow_le_one hz0.le hz1 (by linarith [Nat.cast_nonneg (α := ℝ) n₁])
        have hser := hlow_bd (s := (n₁ : ℝ) - a - b) (by linarith [Nat.cast_nonneg (α := ℝ) n₁])
          (mul_pos hz0 hx₂) (mul_le_of_le_one_left hx₂.le hz1)
        have heq_t : (-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ) * ((ascPochhammer ℝ n₁).eval (-b) *
              (((-1 : ℝ) ^ n₁ * Real.Gamma (1 + a + b) / (ascPochhammer ℝ n₁).eval (-a - b)) /
                (Real.Gamma (1 + a) * Real.Gamma (-a))) * ubarLam ^ n₁ *
              x₂ ^ (-(n₁ : ℝ) + a + b) * ((yseq n * x₂) ^ ((n₁ : ℝ) - a - b) *
                Real.analyticLowerGammaSeries ((n₁ : ℝ) - a - b) (yseq n * x₂))) =
            ((-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ)) * (ascPochhammer ℝ n₁).eval (-b) *
              (((-1 : ℝ) ^ n₁ * Real.Gamma (1 + a + b) / (ascPochhammer ℝ n₁).eval (-a - b)) /
                (Real.Gamma (1 + a) * Real.Gamma (-a))) * ubarLam ^ n₁ *
              (yseq n ^ ((n₁ : ℝ) - a - b) *
                Real.analyticLowerGammaSeries ((n₁ : ℝ) - a - b) (yseq n * x₂)) := by
          rw [← hxy]; ring
        have hfac_pos : (0 : ℝ) < n₁.factorial := Nat.cast_pos.mpr n₁.factorial_pos
        rw [heq_t, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one,
          one_pow, abs_of_pos hfac_pos, abs_div, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul, abs_of_pos (pow_pos hubar _),
          abs_mul (yseq n ^ ((n₁ : ℝ) - a - b)), abs_of_pos (Real.rpow_pos_of_pos hz0 _)]
        calc 1 / (n₁.factorial : ℝ) * |(ascPochhammer ℝ n₁).eval (-b)| *
              (|Real.Gamma (1 + a + b)| / |(ascPochhammer ℝ n₁).eval (-a - b)| /
                |Real.Gamma (1 + a) * Real.Gamma (-a)|) * ubarLam ^ n₁ *
              (yseq n ^ ((n₁ : ℝ) - a - b) *
                |Real.analyticLowerGammaSeries ((n₁ : ℝ) - a - b) (yseq n * x₂)|)
            = (|(ascPochhammer ℝ n₁).eval (-b)| / (n₁.factorial : ℝ)) *
                (|Real.Gamma (1 + a + b)| / |Real.Gamma (1 + a) * Real.Gamma (-a)|) *
                (ubarLam ^ n₁ * |(ascPochhammer ℝ n₁).eval (-a - b)|⁻¹) *
                (yseq n ^ ((n₁ : ℝ) - a - b) *
                  |Real.analyticLowerGammaSeries ((n₁ : ℝ) - a - b) (yseq n * x₂)|) := by ring
          _ ≤ (2 : ℝ) ^ (K₁ + n₁) *
                (|Real.Gamma (1 + a + b)| / |Real.Gamma (1 + a) * Real.Gamma (-a)|) *
                (ubarLam ^ n₁ * (n₁.factorial : ℝ)⁻¹) * (1 * Real.exp x₂) := by gcongr
          _ = C₁ * (U ^ n₁ / (n₁.factorial : ℝ)) := by
              dsimp only [C₁, U]; rw [pow_add, mul_pow, div_eq_mul_inv]; ring
      have hG2 : Real.Gamma (-1 - (n₁ : ℝ) - a - b) =
          (-1 : ℝ) ^ n₁ * Real.Gamma (-1 - a - b) / (ascPochhammer ℝ n₁).eval (2 + a + b) := by
        have h := Gamma_sub_nat_eq (-1 - a - b)
          (fun m hm ↦ hb_int (-1 - m) (by push_cast; linarith)) n₁
        rwa [show -1 - a - b - (n₁ : ℝ) = -1 - (n₁ : ℝ) - a - b by ring,
          show 1 - (-1 - a - b) = 2 + a + b by ring] at h
      have hpoch_1a := abs_ascPochhammer_div_factorial_le (1 + a) n₁
      have hpoch_2ab := pred_factorial_mul_le_ascPochhammer_of_pos (r := 2 + a + b) (by linarith) n₁
      have hmin_pos : 0 < min (2 + a + b) 1 := lt_min (by linarith) one_pos
      have hpoch_2ab_pos : 0 < (ascPochhammer ℝ n₁).eval (2 + a + b) :=
        lt_of_lt_of_le (mul_pos hmin_pos (Nat.cast_pos.mpr (n₁ - 1).factorial_pos)) hpoch_2ab
      have hinv_2ab : |(ascPochhammer ℝ n₁).eval (2 + a + b)|⁻¹ ≤
          (min (2 + a + b) 1 * ((n₁ - 1).factorial : ℝ))⁻¹ := by
        rw [abs_of_pos hpoch_2ab_pos]
        exact inv_anti₀ (mul_pos hmin_pos (Nat.cast_pos.mpr (n₁ - 1).factorial_pos)) hpoch_2ab
      have h2_bd : |(-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ) *
            tsOptionCoeffTwo a b ubarLam n₁ 1 1 (-yseq n) x₂| ≤
          C₂ * (U ^ n₁ / ((n₁ - 1).factorial : ℝ)) := by
        rw [tsOptionCoeffTwo_def]
        simp only [Nat.cast_one, mul_one, one_ne_zero, false_and, ↓reduceIte, neg_neg,
          Real.analyticLowerGamma_of_pos_right _ (mul_pos hz0 hx₂)]
        rw [hG2]
        have hxy : x₂ ^ (-1 - (n₁ : ℝ)) * (yseq n * x₂) ^ (1 + (n₁ : ℝ)) = yseq n ^ (1 + n₁) := by
          rw [Real.mul_rpow hz0.le hx₂.le, mul_comm (yseq n ^ _), ← mul_assoc,
            ← Real.rpow_add hx₂, show -1 - (n₁ : ℝ) + (1 + (n₁ : ℝ)) = 0 by ring,
            Real.rpow_zero, one_mul, show 1 + (n₁ : ℝ) = ((1 + n₁ : ℕ) : ℝ) by push_cast; rfl,
            Real.rpow_natCast]
        have hy_le1 : yseq n ^ (1 + n₁) ≤ 1 := pow_le_one₀ hz0.le hz1
        have hser := hlow_bd (s := 1 + (n₁ : ℝ)) (by linarith [Nat.cast_nonneg (α := ℝ) n₁])
          (mul_pos hz0 hx₂) (mul_le_of_le_one_left hx₂.le hz1)
        have hpow_u : ubarLam ^ (1 + (n₁ : ℝ) + a + b) = ubarLam ^ (1 + a + b) * ubarLam ^ n₁ := by
          rw [show 1 + (n₁ : ℝ) + a + b = (1 + a + b) + (n₁ : ℝ) by ring,
            Real.rpow_add hubar, Real.rpow_natCast]
        have heq_t : (-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ) * ((ascPochhammer ℝ n₁).eval (1 + a) *
              (((-1 : ℝ) ^ n₁ * Real.Gamma (-1 - a - b) / (ascPochhammer ℝ n₁).eval (2 + a + b)) /
                (Real.Gamma (-a) * Real.Gamma (-b))) * (ubarLam ^ (1 + a + b) * ubarLam ^ n₁) *
              x₂ ^ (-1 - (n₁ : ℝ)) * ((yseq n * x₂) ^ (1 + (n₁ : ℝ)) *
                Real.analyticLowerGammaSeries (1 + (n₁ : ℝ)) (yseq n * x₂))) =
            ((-1 : ℝ) ^ n₁ / (n₁.factorial : ℝ)) * (ascPochhammer ℝ n₁).eval (1 + a) *
              (((-1 : ℝ) ^ n₁ * Real.Gamma (-1 - a - b) / (ascPochhammer ℝ n₁).eval (2 + a + b)) /
                (Real.Gamma (-a) * Real.Gamma (-b))) * (ubarLam ^ (1 + a + b) * ubarLam ^ n₁) *
              (yseq n ^ (1 + n₁) *
                Real.analyticLowerGammaSeries (1 + (n₁ : ℝ)) (yseq n * x₂)) := by
          rw [← hxy]; ring
        have hfac_pos : (0 : ℝ) < n₁.factorial := Nat.cast_pos.mpr n₁.factorial_pos
        rw [hpow_u, heq_t, abs_mul, abs_mul, abs_mul, abs_mul, abs_div, abs_pow, abs_neg, abs_one,
          one_pow, abs_of_pos hfac_pos, abs_div, abs_div, abs_mul, abs_pow, abs_neg, abs_one,
          one_pow, one_mul, abs_mul (ubarLam ^ (1 + a + b)),
          abs_of_pos (Real.rpow_pos_of_pos hubar _), abs_of_pos (pow_pos hubar _),
          abs_mul (yseq n ^ (1 + n₁)), abs_of_pos (pow_pos hz0 _)]
        calc 1 / (n₁.factorial : ℝ) * |(ascPochhammer ℝ n₁).eval (1 + a)| *
              (|Real.Gamma (-1 - a - b)| / |(ascPochhammer ℝ n₁).eval (2 + a + b)| /
                |Real.Gamma (-a) * Real.Gamma (-b)|) * (ubarLam ^ (1 + a + b) * ubarLam ^ n₁) *
              (yseq n ^ (1 + n₁) * |Real.analyticLowerGammaSeries (1 + (n₁ : ℝ)) (yseq n * x₂)|)
            = (|(ascPochhammer ℝ n₁).eval (1 + a)| / (n₁.factorial : ℝ)) *
                (|Real.Gamma (-1 - a - b)| / |Real.Gamma (-a) * Real.Gamma (-b)|) *
                ubarLam ^ (1 + a + b) * ubarLam ^ n₁ * |(ascPochhammer ℝ n₁).eval (2 + a + b)|⁻¹ *
                (yseq n ^ (1 + n₁) *
                  |Real.analyticLowerGammaSeries (1 + (n₁ : ℝ)) (yseq n * x₂)|) := by ring
          _ ≤ (2 : ℝ) ^ (K₂ + n₁) *
                (|Real.Gamma (-1 - a - b)| / |Real.Gamma (-a) * Real.Gamma (-b)|) *
                ubarLam ^ (1 + a + b) * ubarLam ^ n₁ *
                (min (2 + a + b) 1 * ((n₁ - 1).factorial : ℝ))⁻¹ * (1 * Real.exp x₂) := by gcongr
          _ = C₂ * (U ^ n₁ / ((n₁ - 1).factorial : ℝ)) := by
              dsimp only [C₂, U]; rw [pow_add, mul_pow, div_eq_mul_inv, mul_inv]; ring
      dsimp only [Rterm]; rw [Real.norm_eq_abs, mul_add]
      exact (abs_add_le _ _).trans (add_le_add h1_bd h2_bd)
    simpa only [tsum_zero] using tendsto_tsum_of_dominated_convergence hB_sum hR_lim
      (Eventually.of_forall hR_bd)
  have hG_tendsto : Tendsto (fun n : ℕ ↦ G (yseq n)) atTop (𝓝 S₀) := by
    have heq : (fun n : ℕ ↦ G (yseq n)) = fun n ↦ (∑' n₁ : ℕ, Rterm n₁ (yseq n)) + S₀ :=
      funext fun n ↦ hG_split (yseq n) (hyseq_pos n)
    rw [heq]; simpa only [zero_add] using hR_tendsto.add_const S₀
  have hGJ_tendsto : Tendsto (fun n : ℕ ↦ G (yseq n) + J (yseq n)) atTop
      (𝓝 (x₂ ^ a * (ubarLam - x₂) ^ b)) := by
    have hsum := hG_tendsto.add hJ_tendsto
    have hlim_eq : S₀ + C_pre * ∫ u in Set.Ioi (0 : ℝ), u ^ a * (ubarLam + u) ^ b / (x₂ + u) =
        x₂ ^ a * (ubarLam - x₂) ^ b := by dsimp only [S₀]; ring
    exact hlim_eq ▸ hsum
  have hGJ_const : (fun n : ℕ ↦ G (yseq n) + J (yseq n)) = fun _ ↦ G y + J y :=
    funext fun n ↦ hconst (yseq n) y (hyseq_pos n) hy
  rw [hGJ_const] at hGJ_tendsto
  have hGJ_val : G y + J y = x₂ ^ a * (ubarLam - x₂) ^ b := tendsto_const_nhds_iff.mp hGJ_tendsto
  have hG_val : G y = x₂ ^ a * (ubarLam - x₂) ^ b - J y := eq_sub_of_add_eq hGJ_val
  exact (summable_tsOptionCoeff_of_mem ha hubar hx₂ hx₂_lt hy hb_int).hasSum_iff.mpr hG_val

theorem hasSum_tsOptionCoeff_n1_of_pos {a b ubarLam y x₂ : ℝ} (ha : 0 < a)
    (ha_int : ∀ m : ℤ, a ≠ m) (hb_int : ∀ m : ℤ, a + b ≠ m)
    (hubar : 0 < ubarLam) (hx₂ : 0 < x₂) (hx₂_lt : x₂ < ubarLam) (hy : 0 < y) :
    HasSum (fun n₁ : ℕ ↦ tsOptionCoeff a b ubarLam n₁ 1 1 (-y) x₂)
      (x₂ ^ a * (ubarLam - x₂) ^ b -
        (1 / (Real.Gamma (-a) * Real.Gamma (1 + a))) *
          ∫ t in Set.Ioi y, Real.exp (-x₂ * t) *
            ∫ u in Set.Ioi (0 : ℝ), Real.exp (-t * u) * u ^ a * (ubarLam + u) ^ b) := by
  let f : ℂ → ℂ := fun w ↦ ∑' n₁ : ℕ, tsOptionFiber a w ubarLam n₁ y x₂
  let g : ℂ → ℂ := fun w ↦
    (x₂ : ℂ) ^ (a : ℂ) * ((ubarLam - x₂ : ℝ) : ℂ) ^ w - laplaceTailFiber a w ubarLam y x₂
  have hf_an := analyticOnNhd_tsum_tsOptionFiber (y := y) (x₂ := x₂) ha hubar hx₂ hx₂_lt hy
  have hg_an := analyticOnNhd_laplaceTailFiber (y := y) (x₂ := x₂) ha hubar hx₂ hx₂_lt hy
  obtain ⟨r₁, r₂, hr₁₂, hsub, hnot_int⟩ := exists_nonint_subinterval a
  let b₀ : ℝ := (r₁ + r₂) / 2
  have hb₀_mem : b₀ ∈ Set.Ioo r₁ r₂ := ⟨by dsimp [b₀]; linarith, by dsimp [b₀]; linarith⟩
  have hsub_dom : ∀ r ∈ Set.Ioo r₁ r₂, (r : ℂ) ∈ fiberAnalyticDomain a := fun r hr ↦
    mem_fiberAnalyticDomain.mpr fun m hm ↦ by
      have hre : a + r = (m : ℝ) := by simpa using congrArg Complex.re hm
      have hr' := hsub hr
      have hm1 : (-2 : ℤ) < m := by exact_mod_cast (by linarith [hr'.1] : (-2 : ℝ) < m)
      have hm2 : m < (-1 : ℤ) := by exact_mod_cast (by linarith [hr'.2] : (m : ℝ) < -1)
      omega
  have hfg_real : ∀ r ∈ Set.Ioo r₁ r₂, f (r : ℂ) = g (r : ℂ) := fun r hr ↦ by
    have hhs := hasSum_tsOptionCoeff_n1_of_subinterval ha ha_int (hnot_int r hr) (hsub hr)
      hubar hx₂ hx₂_lt hy
    have hf_eq :
        f (r : ℂ) = ((∑' n₁ : ℕ, tsOptionCoeff a r ubarLam n₁ 1 1 (-y) x₂ : ℝ) : ℂ) := by
      dsimp only [f]
      simp_rw [tsOptionFiber_ofReal hubar hx₂ hy]
      exact (Complex.ofRealCLM.map_tsum hhs.summable).symm
    have hg_eq : g (r : ℂ) = ((x₂ ^ a * (ubarLam - x₂) ^ r -
        (1 / (Real.Gamma (-a) * Real.Gamma (1 + a))) *
          ∫ t in Set.Ioi y, Real.exp (-x₂ * t) *
            ∫ u in Set.Ioi (0 : ℝ), Real.exp (-t * u) * u ^ a * (ubarLam + u) ^ r : ℝ) : ℂ) := by
      dsimp only [g]
      rw [laplaceTailFiber_ofReal ha hubar hx₂ hy, ← Complex.ofReal_cpow hx₂.le,
        ← Complex.ofReal_cpow (by linarith : 0 ≤ ubarLam - x₂)]
      simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub]
    rw [hf_eq, hg_eq, hhs.tsum_eq]
  have hfreq : ∃ᶠ w in 𝓝[≠] (b₀ : ℂ), f w = g w := by
    let δ : ℝ := (r₂ - r₁) / 4
    have hδ : 0 < δ := by dsimp [δ]; linarith
    let s : ℕ → ℂ := fun n ↦ ((b₀ + δ / ((n : ℝ) + 1) : ℝ) : ℂ)
    have hs_tend : Tendsto s atTop (𝓝[≠] (b₀ : ℂ)) := by
      refine tendsto_nhdsWithin_iff.mpr ⟨?_, Eventually.of_forall fun n ↦ ?_⟩
      · have hre_tend : Tendsto (fun n : ℕ ↦ b₀ + δ / ((n : ℝ) + 1)) atTop (𝓝 b₀) := by
          simpa only [add_zero] using (tendsto_const_nhds (x := b₀)).add
            ((tendsto_const_nhds (x := δ)).div_atTop
              (tendsto_natCast_atTop_atTop.atTop_add (tendsto_const_nhds (x := (1 : ℝ)))))
        exact Complex.continuous_ofReal.tendsto b₀ |>.comp hre_tend
      · intro h; have hre := congrArg Complex.re h; simp only [s, Complex.ofReal_re] at hre
        linarith [show (0 : ℝ) < δ / ((n : ℝ) + 1) by positivity]
    have hmem : ∀ n : ℕ, b₀ + δ / ((n : ℝ) + 1) ∈ Ioo r₁ r₂ := fun n ↦ by
      have hinv : ((n : ℝ) + 1)⁻¹ ≤ 1 :=
        inv_le_one_of_one_le₀ (by linarith [Nat.cast_nonneg (α := ℝ) n])
      have hδ_le : δ / ((n : ℝ) + 1) ≤ δ := by rw [div_eq_mul_inv]; nlinarith
      refine ⟨?_, ?_⟩ <;> dsimp [b₀, δ] at hδ_le ⊢ <;>
        linarith [show (0 : ℝ) < δ / ((n : ℝ) + 1) by positivity]
    exact hs_tend.frequently (Eventually.of_forall fun n : ℕ ↦ hfg_real _ (hmem n)).frequently
  have heqOn := hf_an.eqOn_of_preconnected_of_frequently_eq hg_an
    (isPreconnected_fiberAnalyticDomain a) (hsub_dom b₀ hb₀_mem) hfreq
  have hb_dom : (b : ℂ) ∈ fiberAnalyticDomain a :=
    mem_fiberAnalyticDomain.mpr fun m h ↦ hb_int m (by simpa using congrArg Complex.re h)
  have hval := heqOn hb_dom
  have hf_b : f (b : ℂ) = ((∑' n₁ : ℕ, tsOptionCoeff a b ubarLam n₁ 1 1 (-y) x₂ : ℝ) : ℂ) := by
    dsimp only [f]; simp_rw [tsOptionFiber_ofReal hubar hx₂ hy]
    exact (Complex.ofRealCLM.map_tsum
      (summable_tsOptionCoeff_of_mem ha hubar hx₂ hx₂_lt hy hb_int)).symm
  have hg_b : g (b : ℂ) = ((x₂ ^ a * (ubarLam - x₂) ^ b -
      (1 / (Real.Gamma (-a) * Real.Gamma (1 + a))) *
        ∫ t in Set.Ioi y, Real.exp (-x₂ * t) *
          ∫ u in Set.Ioi (0 : ℝ), Real.exp (-t * u) * u ^ a * (ubarLam + u) ^ b : ℝ) : ℂ) := by
    dsimp only [g]
    rw [laplaceTailFiber_ofReal ha hubar hx₂ hy, ← Complex.ofReal_cpow hx₂.le,
      ← Complex.ofReal_cpow (by linarith : 0 ≤ ubarLam - x₂)]
    simp only [← Complex.ofReal_mul, ← Complex.ofReal_sub]
  change f (b : ℂ) = g (b : ℂ) at hval; rw [hf_b, hg_b] at hval
  exact (summable_tsOptionCoeff_of_mem ha hubar hx₂ hx₂_lt hy hb_int).hasSum_iff.mpr
    (Complex.ofReal_injective hval)

theorem hasSum_tsOptionCoeff_n1 {βPos βNeg ubarLam y x₂ : ℝ}
    (hnr : IsNonResonantBetaPair βPos βNeg) (hubar : 0 < ubarLam)
    (hx₂ : 0 < x₂) (hx₂_lt : x₂ < ubarLam) (hy : 0 < y) (n₂ n₃ : ℕ) :
    HasSum (fun n₁ : ℕ ↦ tsOptionCoeff βPos βNeg ubarLam n₁ n₂ n₃ (-y) x₂)
      (x₂ ^ (βPos * n₂) * (ubarLam - x₂) ^ (βNeg * n₃) -
        (1 / (Real.Gamma (-βPos * n₂) * Real.Gamma (1 + βPos * n₂))) *
          ∫ t in Set.Ioi y, Real.exp (-x₂ * t) *
            ∫ u in Set.Ioi (0 : ℝ),
              Real.exp (-t * u) * u ^ (βPos * n₂) * (ubarLam + u) ^ (βNeg * n₃)) := by
  obtain ⟨⟨hβPos0, _⟩, ⟨hβNeg0, _⟩, hnr_eq⟩ := isNonResonantBetaPair_iff.mp hnr
  rcases eq_or_ne n₂ 0 with rfl | hn₂_ne
  · simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, one_mul, Real.Gamma_zero,
      zero_mul, div_zero, sub_zero]
    exact hasSum_tsOptionCoeff_n2_zero hβPos0 hβNeg0
      (fun m n₃ hn₃ h ↦ hnr_eq 0 n₃ (by omega) m (by simpa using h)) hubar hx₂ hx₂_lt n₃
  have hn₂ : 1 ≤ n₂ := Nat.one_le_iff_ne_zero.mpr hn₂_ne
  rcases eq_or_ne n₃ 0 with rfl | hn₃_ne
  · have hns : ∀ k : ℕ, -βPos * (n₂ : ℝ) + k ≠ 0 := fun k hk ↦
      hnr_eq n₂ 0 (by omega) k (by simp [show (n₂ : ℝ) * βPos = βPos * n₂ by ring]; linarith)
    have hs := hasSum_single (0 : ℕ)
      (f := fun n₁ : ℕ ↦ tsOptionCoeff βPos βNeg ubarLam n₁ n₂ 0 (-y) x₂) fun n₁ (hn₁ : n₁ ≠ 0) ↦ by
        rw [tsOptionCoeff_n3_zero_of_n2_pos hβPos0 hn₂ hns hx₂ hy n₁,
          ite_eq_right_iff.mpr fun h ↦ absurd h hn₁]
    rw [tsOptionCoeff_n3_zero_of_n2_pos hβPos0 hn₂ hns hx₂ hy 0] at hs
    simp only [↓reduceIte] at hs; refine hs.trans_eq ?_
    have hG1 : Real.Gamma (1 + βPos * n₂) ≠ 0 := (Real.Gamma_pos_of_pos (by positivity)).ne'
    have h_eq : ∫ t in Set.Ioi y, Real.exp (-x₂ * t) *
          tsDensityCoeffOne βPos βNeg ubarLam 0 n₂ 0 t =
        (1 / (Real.Gamma (-βPos * n₂) * Real.Gamma (1 + βPos * n₂))) *
          ∫ t in Set.Ioi y, Real.exp (-x₂ * t) * ∫ u in Set.Ioi (0 : ℝ),
            Real.exp (-t * u) * u ^ (βPos * n₂) * (ubarLam + u) ^ (βNeg * (0 : ℕ)) := by
      rw [← integral_const_mul]
      refine setIntegral_congr_fun measurableSet_Ioi fun t (ht : y < t) ↦ ?_
      have ht_pos : 0 < t := hy.trans ht
      have hint_u : (∫ u in Set.Ioi (0 : ℝ),
            Real.exp (-t * u) * u ^ (βPos * n₂) * (ubarLam + u) ^ (βNeg * (0 : ℕ))) =
          t ^ (-(1 + βPos * n₂)) * Real.Gamma (1 + βPos * n₂) := by
        have h1 := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 1 + βPos * n₂)
          (by positivity) ht_pos
        have hcongr : (∫ u in Set.Ioi (0 : ℝ),
              Real.exp (-t * u) * u ^ (βPos * n₂) * (ubarLam + u) ^ (βNeg * (0 : ℕ))) =
            ∫ u in Set.Ioi (0 : ℝ), u ^ (1 + βPos * n₂ - 1) * Real.exp (-(t * u)) :=
          setIntegral_congr_fun measurableSet_Ioi fun _ _ ↦ by
            simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one, add_sub_cancel_left]
            rw [mul_comm, neg_mul]
        rw [hcongr, h1, one_div, Real.inv_rpow ht_pos.le, ← Real.rpow_neg ht_pos.le]
      rw [(tsDensityCoeffOne_n3_zero (βNeg := βNeg) (ubarLam := ubarLam) (x := t) hβPos0 n₂).2,
        hint_u, show -(1 + βPos * (n₂ : ℝ)) = -1 - βPos * n₂ by ring]
      field_simp [hG1]
    simp only [Nat.cast_zero, mul_zero, Real.rpow_zero, mul_one] at h_eq ⊢; rw [h_eq]
  · have hn₂_pos : (0 : ℝ) < n₂ := by exact_mod_cast (by omega : 0 < n₂)
    refine (hasSum_tsOptionCoeff_n1_of_pos (mul_pos hβPos0 hn₂_pos) (b := βNeg * n₃)
      (fun m hm ↦ hnr_eq n₂ 0 (by omega) m (by simp; linarith))
      (fun m hm ↦ hnr_eq n₂ n₃ (by omega) m (by linarith))
      hubar hx₂ hx₂_lt hy).congr_fun (fun n₁ ↦ ?_) |>.trans_eq ?_
    · have hn23 : ¬(n₂ = 0 ∧ n₃ = 0) := by omega
      simp [tsOptionCoeff_def, tsOptionCoeffOne_def, tsOptionCoeffTwo_def,
        tsOptionCoeffThree_def, hn23, neg_mul]
    · simp only [neg_mul]

end Papers.arxiv_2510_01211
