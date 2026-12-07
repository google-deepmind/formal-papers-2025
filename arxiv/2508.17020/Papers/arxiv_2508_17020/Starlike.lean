/-
Copyright (c) 2026 The Formal Papers contributors. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
-/
module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Vasudevarao Allu, Raju Biswas, Rajib
   Mandal, Hiroshi Yanagihara, "Landau-type theorems for certain bounded poly-analytic and
   reduced poly-analytic functions", arXiv:2508.17020, https://arxiv.org/abs/2508.17020v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Analysis.HarmonicMapping.Basic
public import Mathlib.Analysis.Calculus.IteratedDeriv.Defs
public import Mathlib.Analysis.Complex.Basic
public import Papers.arxiv_2508_17020.Defs

import Mathlib.Analysis.Analytic.Basic
import Mathlib.Analysis.Complex.CauchyIntegral
import Mathlib.Analysis.Complex.TaylorSeries
import Papers.arxiv_2508_17020.Lemmas
import TauCeti.AlgebraicTopology.Singular.InvarianceOfDomain

/-!
# Coefficient Criterion for Fully Starlike Poly-Analytic Functions

This module formalizes Lemma 2.3 of Allu, Biswas, Mandal, and Yanagihara
(`arXiv:2508.17020v2`) under standard Lean axioms, together with reusable Taylor series expansion
and absolute-summability lemmas for holomorphic functions on the open unit disk `ball (0 : ℂ) 1`.
Given a poly-analytic function `F(z) = ∑_{k=0}^{m-1} \bar{z}^k f_k(z)` of order `m ≥ 1` whose
analytic components satisfy `f_0(0) = 0`, `f_0'(0) = 1`, `f_k(0) = 0` (`1 ≤ k < m`), and the
Taylor-coefficient inequality `\ref{f4}` on `ball (0 : ℂ) r` (`r ∈ (0, 1)`), `F` is
sense-preserving (`Complex.IsSensePreservingOn`), injective (`Set.InjOn`), and fully starlike
(`IsFullyStarlikeOn`) on `ball (0 : ℂ) r`.

## Main declarations

- `Papers.arxiv_2508_17020.taylor_hasSum`: Taylor series expansion at `0` for functions
  holomorphic on `ball (0 : ℂ) 1`.
- `Papers.arxiv_2508_17020.taylor_deriv_hasSum`: term-by-term differentiated Taylor series at `0`
  for functions holomorphic on `ball (0 : ℂ) 1`.
- `Papers.arxiv_2508_17020.summable_taylor_norm_pow`,
  `Papers.arxiv_2508_17020.summable_taylor_deriv_norm_pow`,
  `Papers.arxiv_2508_17020.summable_taylor_deriv_shift2_norm_pow`: radial absolute-summability
  estimates on `[0, 1)` for Taylor coefficients at `0`.
- `Papers.arxiv_2508_17020.lem_polyAnalytic_fullyStarlike`: Taylor-coefficient sufficient
  condition for sense-preservation, univalence, and full starlikeness on `ball (0 : ℂ) r`.

## Source correspondence

Corresponds to Section 2 (Lemma 2.3) of
`P9_Allu_Biswas_Mandal_Yanagihara.tex` (`arXiv:2508.17020v2`):
- Lemma 2.3 (, lines 161–166) and equations `\ref{f4}`–`\ref{f5}` (lines 164–191):
  `lem_polyAnalytic_fullyStarlike`.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2508_17020

open Complex ComplexConjugate Filter Finset Metric Set Topology
open scoped Nat

/-! ### Taylor series identities for holomorphic components on the unit disk -/

/-- Pointwise Taylor series expansion around `0` for a function holomorphic on the open unit disk
`ball (0 : ℂ) 1`. -/
theorem taylor_hasSum {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦ (iteratedDeriv n f 0 / (n.factorial : ℂ)) * z ^ n) (f z) := by
  convert Complex.hasSum_taylorSeries_on_ball hf hz using 1
  ext n
  simp [div_eq_inv_mul]
  ring

/-- Pointwise Taylor series expansion around `0` for the complex derivative `deriv f` of a function
holomorphic on the open unit disk `ball (0 : ℂ) 1`. -/
theorem taylor_deriv_hasSum {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {z : ℂ} (hz : z ∈ ball (0 : ℂ) 1) :
    HasSum (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℂ) * (iteratedDeriv (n + 1) f 0 / ((n + 1).factorial : ℂ)) * z ^ n)
      (deriv f z) := by
  have hf' : DifferentiableOn ℂ (deriv f) (ball (0 : ℂ) 1) :=
    ((hf.analyticOnNhd isOpen_ball).deriv).differentiableOn
  have h1 := taylor_hasSum hf' hz
  convert h1 using 1
  ext n
  have hfac : ((n + 1).factorial : ℂ) = ((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hn_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [← iteratedDeriv_succ', hfac]
  field_simp [hn_ne]

/-- For a function `f` holomorphic on `ball (0 : ℂ) 1` and any radius `r ∈ [0, 1)`, the radial
majorant series `∑ ‖f^{(n)}(0) / n!‖ r^n` is summable. -/
theorem summable_taylor_norm_pow {f : ℂ → ℂ} (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1))
    {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦ ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ * r ^ n) := by
  set ρ : ℝ := (r + 1) / 2
  have hρ_pos : 0 < ρ := by dsimp [ρ]; linarith
  have hρ_lt1 : ρ < 1 := by dsimp [ρ]; linarith
  have hr_ρ : r ≤ ρ := by dsimp [ρ]; linarith
  have hρ_ball : (ρ : ℂ) ∈ ball (0 : ℂ) 1 := by
    rw [mem_ball, dist_zero_right, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    exact hρ_lt1
  have hs := (Complex.hasSum_taylorSeries_on_ball hf hρ_ball).summable.norm
  have hs' : Summable (fun n : ℕ ↦ ‖iteratedDeriv n f 0 / (n.factorial : ℂ)‖ * ρ ^ n) := by
    convert hs using 1
    ext n
    simp [div_eq_inv_mul, norm_pow, Complex.norm_real, Real.norm_of_nonneg hρ_pos.le]
    ring
  exact hs'.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ by gcongr

/-- For a function `f` holomorphic on `ball (0 : ℂ) 1` and any radius `r ∈ [0, 1)`, the radial
derivative majorant series `∑ (n + 1) ‖f^{(n+1)}(0) / (n + 1)!‖ r^n` is summable. -/
theorem summable_taylor_deriv_norm_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦
      ((n + 1 : ℕ) : ℝ) * ‖iteratedDeriv (n + 1) f 0 / ((n + 1).factorial : ℂ)‖ * r ^ n) := by
  have hf' : DifferentiableOn ℂ (deriv f) (ball (0 : ℂ) 1) :=
    ((hf.analyticOnNhd isOpen_ball).deriv).differentiableOn
  have hs := summable_taylor_norm_pow hf' hr0 hr1
  convert hs using 1
  ext n
  have hfac : ((n + 1).factorial : ℂ) = ((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ) := by
    rw [Nat.factorial_succ, Nat.cast_mul]
  have hn_ne : ((n + 1 : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.succ_ne_zero n)
  rw [← iteratedDeriv_succ', hfac]
  have halg : iteratedDeriv (n + 1) f 0 /
      (((n + 1 : ℕ) : ℂ) * (n.factorial : ℂ)) * ((n + 1 : ℕ) : ℂ) =
      iteratedDeriv (n + 1) f 0 / (n.factorial : ℂ) := by
    field_simp [hn_ne]
  rw [← halg, norm_mul, Complex.norm_natCast]
  ring

/-- Shifted radial derivative majorant summability `∑ (n + 2) ‖f^{(n+2)}(0) / (n + 2)!‖ r^{n+1}`
on `r ∈ [0, 1)` for a function `f` holomorphic on `ball (0 : ℂ) 1`. -/
theorem summable_taylor_deriv_shift2_norm_pow {f : ℂ → ℂ}
    (hf : DifferentiableOn ℂ f (ball (0 : ℂ) 1)) {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ ↦
      ((n + 2 : ℕ) : ℝ) * ‖iteratedDeriv (n + 2) f 0 / ((n + 2).factorial : ℂ)‖ * r ^ (n + 1)) :=
  (summable_taylor_deriv_norm_pow hf hr0 hr1).comp_injective (add_left_injective 1)

private lemma nat_abs_sub_sub_one_le {k n : ℕ} (hk : 1 ≤ k) (hn : 1 ≤ n) :
    |(n : ℝ) - (k : ℝ) - 1| ≤ (n : ℝ) + (k : ℝ) - 1 := by
  have hk_r : (1 : ℝ) ≤ k := Nat.one_le_cast.mpr hk
  have hn_r : (1 : ℝ) ≤ n := Nat.one_le_cast.mpr hn
  rw [abs_le]
  constructor <;> linarith

/-! ### Coefficient Criterion for Full Starlikeness -/

/-- Let `F(z) = ∑_{k=0}^{m-1} \bar{z}^k f_k(z)` (`m ≥ 1`) be a poly-analytic function in the open
unit disk `ball (0 : ℂ) 1` with holomorphic components satisfying `f_0(0) = 0`, `f_0'(0) = 1`, and
`f_k(0) = 0` for `1 ≤ k < m`. If the Taylor coefficients `a_n = f_0^{(n)}(0) / n!` and
`b_{k,n} = f_k^{(n)}(0) / n!` satisfy
`∑_{n=2}^∞ n |a_n| r^{n-1} + ∑_{k=1}^{m-1} r^k (∑_{n=1}^∞ n |b_{k,n}| r^{n-1}) +`
`∑_{k=1}^{m-1} k r^k (∑_{n=1}^∞ |b_{k,n}| r^{n-1}) < 1` for some `r ∈ (0, 1)`,
then `F` is sense-preserving, injective, and fully starlike on `ball (0 : ℂ) r`. -/
theorem lem_polyAnalytic_fullyStarlike {m : ℕ} (hm : 1 ≤ m) {f : ℕ → ℂ → ℂ}
    (hf : ∀ k ∈ Finset.range m, DifferentiableOn ℂ (f k) (ball (0 : ℂ) 1))
    (hf0_0 : f 0 0 = 0) (hf0'_0 : deriv (f 0) 0 = 1)
    (hfk_0 : ∀ k ∈ Finset.Ico 1 m, f k 0 = 0) {r : ℝ} (hr : r ∈ Ioo (0 : ℝ) 1)
    (hcoeff :
      let a : ℕ → ℂ := fun n ↦ iteratedDeriv n (f 0) 0 / (n.factorial : ℂ)
      let b : ℕ → ℕ → ℂ := fun k n ↦ iteratedDeriv n (f k) 0 / (n.factorial : ℂ)
      (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖a (n + 2)‖ * r ^ (n + 1)) +
        (∑ k ∈ Finset.Ico 1 m, r ^ k * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b k (n + 1)‖ * r ^ n) +
        (∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r ^ k * ∑' n : ℕ, ‖b k (n + 1)‖ * r ^ n) < 1) :
    let F : ℂ → ℂ := polyAnalyticFun m f
    Complex.IsSensePreservingOn F (ball (0 : ℂ) r) ∧ InjOn F (ball (0 : ℂ) r) ∧
      IsFullyStarlikeOn F r := by
  intro F
  let a : ℕ → ℂ := fun n ↦ iteratedDeriv n (f 0) 0 / (n.factorial : ℂ)
  let b : ℕ → ℕ → ℂ := fun k n ↦ iteratedDeriv n (f k) 0 / (n.factorial : ℂ)
  set S : ℝ :=
    (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖a (n + 2)‖ * r ^ (n + 1)) +
      (∑ k ∈ Finset.Ico 1 m, r ^ k * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b k (n + 1)‖ * r ^ n) +
      (∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r ^ k * ∑' n : ℕ, ‖b k (n + 1)‖ * r ^ n)
  have hS_lt1 : S < 1 := hcoeff
  have h0_mem : 0 ∈ Finset.range m := Finset.mem_range.mpr (by omega)
  have ha1 : a 1 = 1 := by simp [a, hf0'_0]
  have hF_c1 : ContDiffOn ℝ 1 F (ball (0 : ℂ) r) :=
    (contDiffOn_polyAnalyticFun isOpen_ball hf).mono (ball_subset_ball hr.2.le)
  have hF_0 : F 0 = 0 := (polyAnalyticFun_zero hm f).trans hf0_0
  have hsum_a2_r : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * ‖a (n + 2)‖ * r ^ (n + 1)) :=
    summable_taylor_deriv_shift2_norm_pow (hf 0 h0_mem) hr.1.le hr.2
  have hsum_b1_r : ∀ k ∈ Finset.Ico 1 m,
      Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖b k (n + 1)‖ * r ^ n) := by
    intro k hk
    have hkm : k ∈ Finset.range m := Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    exact summable_taylor_deriv_norm_pow (hf k hkm) hr.1.le hr.2
  have hsum_b0_r : ∀ k ∈ Finset.Ico 1 m, Summable (fun n : ℕ ↦ ‖b k (n + 1)‖ * r ^ n) := by
    intro k hk
    have hkm : k ∈ Finset.range m := Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
    have hs := ((summable_nat_add_iff 1).mpr
      (summable_taylor_norm_pow (hf k hkm) hr.1.le hr.2)).mul_right r⁻¹
    convert hs using 1
    ext n
    dsimp [b]
    rw [pow_succ]
    field_simp [hr.1.ne']
  have hwirt_bounds : ∀ z ∈ closedBall (0 : ℂ) r,
      ‖TauCeti.wirtingerDeriv F z 1 - 1‖ + ‖TauCeti.conjWirtingerDeriv F z 1‖ ≤ S := by
    intro z hz
    rw [mem_closedBall, dist_zero_right] at hz
    have hz_ball : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right]; exact hz.trans_lt hr.2
    have hfw : ∀ k ∈ Finset.range m, DifferentiableAt ℂ (f k) z := fun k hk ↦
      (hf k hk).differentiableAt (isOpen_ball.mem_nhds hz_ball)
    have hFz_eq : TauCeti.wirtingerDeriv F z 1 - 1 =
        (deriv (f 0) z - 1) + ∑ k ∈ Finset.Ico 1 m, (conj z) ^ k * deriv (f k) z := by
      rw [wirtingerDeriv_polyAnalyticFun hfw, Finset.range_eq_Ico,
        Finset.sum_eq_sum_Ico_succ_bot hm]
      simp only [pow_zero, one_mul]
      ring
    have hd0_sub : HasSum (fun n : ℕ ↦ ((n + 2 : ℕ) : ℂ) * a (n + 2) * z ^ (n + 1))
        (deriv (f 0) z - 1) := by
      have hs := taylor_deriv_hasSum (hf 0 h0_mem) hz_ball
      rw [← hasSum_nat_add_iff'
        (f := fun n : ℕ ↦
          ((n + 1 : ℕ) : ℂ) *
            (iteratedDeriv (n + 1) (f 0) 0 / ((n + 1).factorial : ℂ)) * z ^ n) 1]
        at hs
      simpa [a, ha1, hf0'_0, Nat.add_assoc] using hs
    have hd0_norm : ‖deriv (f 0) z - 1‖ ≤
        ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖a (n + 2)‖ * r ^ (n + 1) := by
      have hterm : ∀ n : ℕ,
          ‖((n + 2 : ℕ) : ℂ) * a (n + 2) * z ^ (n + 1)‖ ≤
            ((n + 2 : ℕ) : ℝ) * ‖a (n + 2)‖ * r ^ (n + 1) := by
        intro n
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
        gcongr
      rw [← hd0_sub.tsum_eq]
      exact (norm_tsum_le_tsum_norm
        (hsum_a2_r.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)).trans
        (Summable.tsum_le_tsum hterm
          (hsum_a2_r.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm) hsum_a2_r)
    have hdk_norm : ∀ k ∈ Finset.Ico 1 m,
        ‖(conj z) ^ k * deriv (f k) z‖ ≤
          r ^ k * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b k (n + 1)‖ * r ^ n := by
      intro k hk
      have hkm : k ∈ Finset.range m := Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      have hs := taylor_deriv_hasSum (hf k hkm) hz_ball
      have hterm : ∀ n : ℕ,
          ‖((n + 1 : ℕ) : ℂ) * b k (n + 1) * z ^ n‖ ≤
            ((n + 1 : ℕ) : ℝ) * ‖b k (n + 1)‖ * r ^ n := by
        intro n
        rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
        gcongr
      rw [norm_mul, norm_pow, Complex.norm_conj]
      have hts : ‖deriv (f k) z‖ ≤ ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b k (n + 1)‖ * r ^ n := by
        rw [← hs.tsum_eq]
        exact (norm_tsum_le_tsum_norm
          ((hsum_b1_r k hk).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)).trans
          (Summable.tsum_le_tsum hterm
            ((hsum_b1_r k hk).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm) (hsum_b1_r k hk))
      exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz k) hts (norm_nonneg _)
        (pow_nonneg hr.1.le k)
    have hfk_norm : ∀ k ∈ Finset.Ico 1 m,
        ‖(k : ℂ) * (conj z) ^ (k - 1) * f k z‖ ≤
          (k : ℝ) * r ^ k * ∑' n : ℕ, ‖b k (n + 1)‖ * r ^ n := by
      intro k hk
      have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
      have hkm : k ∈ Finset.range m := Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      have hs := taylor_hasSum (hf k hkm) hz_ball
      rw [← hasSum_nat_add_iff'
        (f := fun n : ℕ ↦ (iteratedDeriv n (f k) 0 / (n.factorial : ℂ)) * z ^ n) 1] at hs
      simp only [Finset.sum_range_one, pow_zero, mul_one, iteratedDeriv_zero, hfk_0 k hk,
        zero_div, sub_zero] at hs
      have hs_fac : HasSum (fun n : ℕ ↦ z * (b k (n + 1) * z ^ n)) (f k z) := by
        convert hs using 1
        ext n; rw [pow_succ']; ring
      have hterm : ∀ n : ℕ, ‖b k (n + 1) * z ^ n‖ ≤ ‖b k (n + 1)‖ * r ^ n := by
        intro n; rw [norm_mul, norm_pow]; gcongr
      have hfk_le : ‖f k z‖ ≤ ‖z‖ * ∑' n : ℕ, ‖b k (n + 1)‖ * r ^ n := by
        have hts : ‖∑' n : ℕ, b k (n + 1) * z ^ n‖ ≤ ∑' n : ℕ, ‖b k (n + 1)‖ * r ^ n :=
          (norm_tsum_le_tsum_norm
            ((hsum_b0_r k hk).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)).trans
            (Summable.tsum_le_tsum hterm
              ((hsum_b0_r k hk).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm) (hsum_b0_r k hk))
        have hfk_eq : f k z = z * ∑' n : ℕ, b k (n + 1) * z ^ n := by
          rw [← hs_fac.tsum_eq, tsum_mul_left]
        rw [hfk_eq, norm_mul]
        exact mul_le_mul_of_nonneg_left hts (norm_nonneg _)
      rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow, Complex.norm_conj]
      calc
        (k : ℝ) * ‖z‖ ^ (k - 1) * ‖f k z‖
          ≤ (k : ℝ) * ‖z‖ ^ (k - 1) * (‖z‖ * ∑' n : ℕ, ‖b k (n + 1)‖ * r ^ n) := by gcongr
        _ = (k : ℝ) * ‖z‖ ^ k * ∑' n : ℕ, ‖b k (n + 1)‖ * r ^ n := by
          have hk_eq : ‖z‖ ^ (k - 1) * ‖z‖ = ‖z‖ ^ k := by
            conv_rhs => rw [← Nat.sub_add_cancel hk1, pow_succ]
          linear_combination (k : ℝ) * (∑' n : ℕ, ‖b k (n + 1)‖ * r ^ n) * hk_eq
        _ ≤ (k : ℝ) * r ^ k * ∑' n : ℕ, ‖b k (n + 1)‖ * r ^ n := by
          gcongr
          exact tsum_nonneg fun _ ↦ mul_nonneg (norm_nonneg _) (pow_nonneg hr.1.le _)
    have hFz_le : ‖TauCeti.wirtingerDeriv F z 1 - 1‖ ≤
        (∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖a (n + 2)‖ * r ^ (n + 1)) +
          ∑ k ∈ Finset.Ico 1 m, r ^ k * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b k (n + 1)‖ * r ^ n := by
      rw [hFz_eq]
      exact (norm_add_le _ _).trans
        (add_le_add hd0_norm ((norm_sum_le _ _).trans (sum_le_sum hdk_norm)))
    have hFzb_le : ‖TauCeti.conjWirtingerDeriv F z 1‖ ≤
        ∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r ^ k * ∑' n : ℕ, ‖b k (n + 1)‖ * r ^ n := by
      rw [conjWirtingerDeriv_polyAnalyticFun hfw]
      exact (norm_sum_le _ _).trans (sum_le_sum hfk_norm)
    dsimp [S]
    linarith
  have hre_sub_ge : ∀ z ∈ ball (0 : ℂ) r,
      1 - S ≤ (TauCeti.wirtingerDeriv F z 1).re - ‖TauCeti.conjWirtingerDeriv F z 1‖ := by
    intro z hz
    have hb := hwirt_bounds z (ball_subset_closedBall hz)
    have h1 : 1 - ‖TauCeti.wirtingerDeriv F z 1 - 1‖ ≤ (TauCeti.wirtingerDeriv F z 1).re := by
      have hre : (1 : ℝ) - (TauCeti.wirtingerDeriv F z 1).re =
          (1 - TauCeti.wirtingerDeriv F z 1).re := by simp
      have habs : (1 - TauCeti.wirtingerDeriv F z 1).re ≤ ‖1 - TauCeti.wirtingerDeriv F z 1‖ :=
        Complex.re_le_norm _
      rw [norm_sub_rev] at habs
      linarith
    linarith
  have hsense : Complex.IsSensePreservingOn F (ball (0 : ℂ) r) := by
    rw [Complex.isSensePreservingOn_iff]
    intro z hz
    rw [Complex.planarWirtingerDeriv_apply, Complex.planarWirtingerDerivBar_apply]
    have h1 := hre_sub_ge z hz
    have h2 : (TauCeti.wirtingerDeriv F z 1).re ≤ ‖TauCeti.wirtingerDeriv F z 1‖ :=
      Complex.re_le_norm _
    linarith
  have hlip : ∀ z₁ ∈ ball (0 : ℂ) r, ∀ z₂ ∈ ball (0 : ℂ) r,
      (1 - S) * ‖z₂ - z₁‖ ≤ ‖F z₂ - F z₁‖ :=
    fun z₁ hz₁ z₂ hz₂ ↦
      norm_sub_ge_of_re_wirtingerDeriv_sub_norm_conj_ge hF_c1 hre_sub_ge hz₁ hz₂
  have hinj : InjOn F (ball (0 : ℂ) r) := by
    intro z₁ hz₁ z₂ hz₂ heq
    have hle := hlip z₁ hz₁ z₂ hz₂
    rw [heq, sub_self, norm_zero] at hle
    have h0 : ‖z₂ - z₁‖ ≤ 0 := nonpos_of_mul_nonpos_right hle (by linarith)
    exact (sub_eq_zero.mp (norm_le_zero_iff.mp h0)).symm
  have hne_zero : ∀ z ∈ ball (0 : ℂ) r, z ≠ 0 → F z ≠ 0 := by
    intro z hz hzne hFz0
    exact hzne (hinj hz (mem_ball_self hr.1) (hFz0.trans hF_0.symm))
  have hradial : ∀ z ∈ ball (0 : ℂ) r, z ≠ 0 →
      0 < ((z * TauCeti.wirtingerDeriv F z 1 -
        conj z * TauCeti.conjWirtingerDeriv F z 1) / F z).re := by
    intro z hz hzne
    rw [mem_ball, dist_zero_right] at hz
    have hz_pos : 0 < ‖z‖ := norm_pos_iff.mpr hzne
    have hz_ball : z ∈ ball (0 : ℂ) 1 := by
      rw [mem_ball, dist_zero_right]; exact hz.trans hr.2
    have hfw : ∀ k ∈ Finset.range m, DifferentiableAt ℂ (f k) z := fun k hk ↦
      (hf k hk).differentiableAt (isOpen_ball.mem_nhds hz_ball)
    have hsum_a2_z : Summable (fun n : ℕ ↦ ‖a (n + 2)‖ * ‖z‖ ^ (n + 1)) := by
      refine hsum_a2_r.of_nonneg_of_le (fun _ ↦ by positivity) fun n ↦ ?_
      have hn2 : (1 : ℝ) ≤ (n + 2 : ℕ) := by exact_mod_cast (by omega : 1 ≤ n + 2)
      have hpow_le : ‖z‖ ^ (n + 1) ≤ r ^ (n + 1) :=
        pow_le_pow_left₀ (norm_nonneg z) hz.le (n + 1)
      calc
        ‖a (n + 2)‖ * ‖z‖ ^ (n + 1) ≤ 1 * ‖a (n + 2)‖ * r ^ (n + 1) := by
          rw [one_mul]
          exact mul_le_mul_of_nonneg_left hpow_le (norm_nonneg _)
        _ ≤ ((n + 2 : ℕ) : ℝ) * ‖a (n + 2)‖ * r ^ (n + 1) :=
          mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hn2 (norm_nonneg _))
            (pow_nonneg hr.1.le (n + 1))
    have hsum_na2_z : Summable (fun n : ℕ ↦ ((n + 2 : ℕ) : ℝ) * ‖a (n + 2)‖ * ‖z‖ ^ (n + 1)) :=
      summable_taylor_deriv_shift2_norm_pow (hf 0 h0_mem) (norm_nonneg z) (hz.trans hr.2)
    have hsum_b0_z : ∀ k ∈ Finset.Ico 1 m, Summable (fun n : ℕ ↦ ‖b k (n + 1)‖ * ‖z‖ ^ n) := by
      intro k hk
      have hkm : k ∈ Finset.range m := Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      have hs :=
        (summable_taylor_norm_pow (hf k hkm) (norm_nonneg z) (hz.trans hr.2)).comp_injective
          (add_left_injective 1)
      have hdiv := hs.div_const ‖z‖
      convert hdiv using 1
      ext n
      dsimp [b]
      rw [pow_succ, mul_div_assoc, mul_div_cancel_right₀ _ hz_pos.ne']
    have hsum_nb_z : ∀ k ∈ Finset.Ico 1 m,
        Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖b k (n + 1)‖ * ‖z‖ ^ n) := by
      intro k hk
      have hkm : k ∈ Finset.range m := Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
      exact summable_taylor_deriv_norm_pow (hf k hkm) (norm_nonneg z) (hz.trans hr.2)
    set P : ℝ := ∑' n : ℕ, ‖a (n + 2)‖ * ‖z‖ ^ (n + 1)
    set Q : ℝ := ∑ k ∈ Finset.Ico 1 m, ‖z‖ ^ k * ∑' n : ℕ, ‖b k (n + 1)‖ * ‖z‖ ^ n
    set R1 : ℝ := ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖a (n + 2)‖ * ‖z‖ ^ (n + 1)
    set R2 : ℝ :=
      ∑ k ∈ Finset.Ico 1 m, ‖z‖ ^ k * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b k (n + 1)‖ * ‖z‖ ^ n
    set R3 : ℝ := ∑ k ∈ Finset.Ico 1 m, (k : ℝ) * ‖z‖ ^ k * ∑' n : ℕ, ‖b k (n + 1)‖ * ‖z‖ ^ n
    have hR_le_S : R1 + R2 + R3 ≤ S := by
      have hR1 : R1 ≤ ∑' n : ℕ, ((n + 2 : ℕ) : ℝ) * ‖a (n + 2)‖ * r ^ (n + 1) :=
        hsum_na2_z.tsum_le_tsum (fun n ↦ by gcongr) hsum_a2_r
      have hR2 : R2 ≤
          ∑ k ∈ Finset.Ico 1 m, r ^ k * ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖b k (n + 1)‖ * r ^ n := by
        refine sum_le_sum fun k hk ↦ ?_
        have h1 := (hsum_nb_z k hk).tsum_le_tsum (fun n ↦ by gcongr) (hsum_b1_r k hk)
        exact mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hz.le k) h1
          (tsum_nonneg fun _ ↦ by positivity) (pow_nonneg hr.1.le k)
      have hr0 : 0 ≤ r := hr.1.le
      have hR3 :
          R3 ≤ ∑ k ∈ Finset.Ico 1 m, (k : ℝ) * r ^ k * ∑' n : ℕ, ‖b k (n + 1)‖ * r ^ n := by
        refine sum_le_sum fun k hk ↦ ?_
        have h1 := (hsum_b0_z k hk).tsum_le_tsum (fun n ↦ by gcongr) (hsum_b0_r k hk)
        have h2 : (k : ℝ) * ‖z‖ ^ k ≤ (k : ℝ) * r ^ k := by gcongr
        refine mul_le_mul h2 h1
          (tsum_nonneg fun n : ℕ ↦
            mul_nonneg (norm_nonneg (b k (n + 1))) (pow_nonneg (norm_nonneg z) n))
          (mul_nonneg (Nat.cast_nonneg k) (pow_nonneg hr0 k))
      dsimp [S]
      linarith
    have hFz_lower : ‖z‖ * (1 - P - Q) ≤ ‖F z‖ := by
      have hf0_hs := taylor_hasSum (hf 0 h0_mem) hz_ball
      rw [← hasSum_nat_add_iff'
        (f := fun n : ℕ ↦ (iteratedDeriv n (f 0) 0 / (n.factorial : ℂ)) * z ^ n) 2] at hf0_hs
      simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
        pow_one, iteratedDeriv_zero, hf0_0, Nat.factorial_zero, Nat.factorial_one,
        Nat.cast_one, div_one, iteratedDeriv_one, hf0'_0, one_mul] at hf0_hs
      have htail0 : ‖f 0 z - z‖ ≤ ‖z‖ * P := by
        have hts : HasSum (fun n : ℕ ↦ z * (a (n + 2) * z ^ (n + 1))) (f 0 z - z) := by
          convert hf0_hs using 1
          ext n; dsimp [a]; rw [pow_succ']; ring
        rw [← hts.tsum_eq, tsum_mul_left, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
        have hterm : ∀ n : ℕ, ‖a (n + 2) * z ^ (n + 1)‖ ≤ ‖a (n + 2)‖ * ‖z‖ ^ (n + 1) :=
          fun n ↦ by rw [norm_mul, norm_pow]
        exact (norm_tsum_le_tsum_norm
          (hsum_a2_z.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)).trans
          (Summable.tsum_le_tsum hterm
            (hsum_a2_z.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm) hsum_a2_z)
      have hfk_tail : ‖∑ k ∈ Finset.Ico 1 m, (conj z) ^ k * f k z‖ ≤ ‖z‖ * Q := by
        rw [Finset.mul_sum]
        refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
        have hkm : k ∈ Finset.range m := Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
        have hsk := taylor_hasSum (hf k hkm) hz_ball
        rw [← hasSum_nat_add_iff'
          (f := fun n : ℕ ↦ (iteratedDeriv n (f k) 0 / (n.factorial : ℂ)) * z ^ n) 1] at hsk
        simp only [Finset.sum_range_one, pow_zero, mul_one, iteratedDeriv_zero, hfk_0 k hk,
          zero_div, sub_zero] at hsk
        have hsk' : HasSum (fun n : ℕ ↦ z * (b k (n + 1) * z ^ n)) (f k z) := by
          convert hsk using 1
          ext n; rw [pow_succ']; ring
        have hfk_le : ‖f k z‖ ≤ ‖z‖ * ∑' n : ℕ, ‖b k (n + 1)‖ * ‖z‖ ^ n := by
          rw [← hsk'.tsum_eq, tsum_mul_left, norm_mul]
          refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
          have hterm : ∀ n : ℕ, ‖b k (n + 1) * z ^ n‖ ≤ ‖b k (n + 1)‖ * ‖z‖ ^ n := fun n ↦ by
            rw [norm_mul, norm_pow]
          exact (norm_tsum_le_tsum_norm
            ((hsum_b0_z k hk).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)).trans
            (Summable.tsum_le_tsum hterm
              ((hsum_b0_z k hk).of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)
              (hsum_b0_z k hk))
        rw [norm_mul, norm_pow, Complex.norm_conj]
        calc
          ‖z‖ ^ k * ‖f k z‖ ≤ ‖z‖ ^ k * (‖z‖ * ∑' n : ℕ, ‖b k (n + 1)‖ * ‖z‖ ^ n) := by gcongr
          _ = ‖z‖ * (‖z‖ ^ k * ∑' n : ℕ, ‖b k (n + 1)‖ * ‖z‖ ^ n) := by ring
      have hF_split : F z = z + ((f 0 z - z) + ∑ k ∈ Finset.Ico 1 m, (conj z) ^ k * f k z) := by
        dsimp [F]
        rw [polyAnalyticFun_def, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm]
        simp only [pow_zero, one_mul]
        ring
      have htri1 : ‖z‖ ≤ ‖F z‖ + ‖(f 0 z - z) + ∑ k ∈ Finset.Ico 1 m, (conj z) ^ k * f k z‖ := by
        have := norm_add_le (F z) (-((f 0 z - z) + ∑ k ∈ Finset.Ico 1 m, (conj z) ^ k * f k z))
        rw [norm_neg] at this
        convert this using 2
        rw [hF_split]; ring
      have htri2 := norm_add_le (f 0 z - z) (∑ k ∈ Finset.Ico 1 m, (conj z) ^ k * f k z)
      linarith
    have hdiff_upper :
        ‖z * TauCeti.wirtingerDeriv F z 1 - conj z * TauCeti.conjWirtingerDeriv F z 1 - F z‖ ≤
          ‖z‖ * (R1 + R2 + R3 - P - Q) := by
      have hexpr :
          z * TauCeti.wirtingerDeriv F z 1 - conj z * TauCeti.conjWirtingerDeriv F z 1 - F z =
            (z * deriv (f 0) z - f 0 z) +
              ∑ k ∈ Finset.Ico 1 m,
                (conj z) ^ k * (z * deriv (f k) z - ((k + 1 : ℕ) : ℂ) * f k z) := by
        dsimp [F]
        rw [wirtingerDeriv_polyAnalyticFun hfw, conjWirtingerDeriv_polyAnalyticFun hfw,
          polyAnalyticFun_def, Finset.range_eq_Ico, Finset.sum_eq_sum_Ico_succ_bot hm,
          Finset.sum_eq_sum_Ico_succ_bot hm]
        simp only [mul_add, Finset.mul_sum, pow_zero, one_mul, mul_assoc, zero_add]
        have hsum_eq :
            ∑ k ∈ Finset.Ico 1 m, (conj z) ^ k * (z * deriv (f k) z - ((k + 1 : ℕ) : ℂ) * f k z) =
              (∑ k ∈ Finset.Ico 1 m, z * ((conj z) ^ k * deriv (f k) z)) -
                (∑ k ∈ Finset.Ico 1 m, conj z * ((k : ℂ) * ((conj z) ^ (k - 1) * f k z))) -
                (∑ k ∈ Finset.Ico 1 m, (conj z) ^ k * f k z) := by
          rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
          refine sum_congr rfl fun k hk ↦ ?_
          have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
          have hconj_pow : conj z * ((k : ℂ) * ((conj z) ^ (k - 1) * f k z)) =
              (k : ℂ) * ((conj z) ^ k * f k z) := by
            have hc : conj z * (conj z) ^ (k - 1) = (conj z) ^ k := by
              conv_rhs => rw [← Nat.sub_add_cancel hk1, pow_succ']
            calc
              conj z * ((k : ℂ) * ((conj z) ^ (k - 1) * f k z))
                = (k : ℂ) * ((conj z * (conj z) ^ (k - 1)) * f k z) := by ring
              _ = (k : ℂ) * ((conj z) ^ k * f k z) := by rw [hc]
          rw [hconj_pow]
          push_cast
          ring
        rw [hsum_eq]
        ring
      have h0_part : ‖z * deriv (f 0) z - f 0 z‖ ≤ ‖z‖ * (R1 - P) := by
        have hs_d := taylor_deriv_hasSum (hf 0 h0_mem) hz_ball
        have hs_f := taylor_hasSum (hf 0 h0_mem) hz_ball
        rw [← hasSum_nat_add_iff'
          (f := fun n : ℕ ↦
            ((n + 1 : ℕ) : ℂ) *
              (iteratedDeriv (n + 1) (f 0) 0 / ((n + 1).factorial : ℂ)) * z ^ n) 1]
          at hs_d
        rw [← hasSum_nat_add_iff'
          (f := fun n : ℕ ↦ (iteratedDeriv n (f 0) 0 / (n.factorial : ℂ)) * z ^ n) 2] at hs_f
        simp only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add, pow_zero, mul_one,
          pow_one, iteratedDeriv_zero, hf0_0, Nat.factorial_zero, Nat.factorial_one,
          Nat.cast_one, div_one, iteratedDeriv_one, hf0'_0, one_mul] at hs_d hs_f
        have hcomb : HasSum (fun n : ℕ ↦ z * (((n + 1 : ℕ) : ℂ) * a (n + 2) * z ^ (n + 1)))
            (z * deriv (f 0) z - f 0 z) := by
          have h1 := (hs_d.mul_left z).sub hs_f
          convert h1 using 1
          · ext n
            dsimp [a]
            have hn2 : n + 1 + 1 = n + 2 := by omega
            rw [hn2]
            simp only [Nat.cast_add, Nat.cast_one, pow_succ']
            ring
          · ring
        have hsum_sub :
            Summable (fun n : ℕ ↦ ((n + 1 : ℕ) : ℝ) * ‖a (n + 2)‖ * ‖z‖ ^ (n + 1)) := by
          have h1 := hsum_na2_z.sub hsum_a2_z
          convert h1 using 1
          ext n; push_cast; ring
        have hterm : ∀ n : ℕ,
            ‖((n + 1 : ℕ) : ℂ) * a (n + 2) * z ^ (n + 1)‖ ≤
              ((n + 1 : ℕ) : ℝ) * ‖a (n + 2)‖ * ‖z‖ ^ (n + 1) := fun n ↦ by
          rw [norm_mul, norm_mul, Complex.norm_natCast, norm_pow]
        rw [← hcomb.tsum_eq, tsum_mul_left, norm_mul]
        refine mul_le_mul_of_nonneg_left ?_ (norm_nonneg z)
        have hts : ‖∑' n : ℕ, ((n + 1 : ℕ) : ℂ) * a (n + 2) * z ^ (n + 1)‖ ≤
            ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖a (n + 2)‖ * ‖z‖ ^ (n + 1) :=
          (norm_tsum_le_tsum_norm
            (hsum_sub.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)).trans
            ((hsum_sub.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm).tsum_le_tsum hterm hsum_sub)
        have hts_eq : ∑' n : ℕ, ((n + 1 : ℕ) : ℝ) * ‖a (n + 2)‖ * ‖z‖ ^ (n + 1) = R1 - P := by
          dsimp [R1, P]
          rw [← hsum_na2_z.tsum_sub hsum_a2_z]
          congr 1; ext n; push_cast; ring
        linarith
      have hk_part :
          ‖∑ k ∈ Finset.Ico 1 m,
              (conj z) ^ k * (z * deriv (f k) z - ((k + 1 : ℕ) : ℂ) * f k z)‖ ≤
            ‖z‖ * (R2 + R3 - Q) := by
        have hdecomp : R2 + R3 - Q =
            ∑ k ∈ Finset.Ico 1 m, ‖z‖ ^ k *
              ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + (k : ℝ) - 1) * ‖b k (n + 1)‖ * ‖z‖ ^ n := by
          dsimp [R2, R3, Q]
          rw [← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
          refine sum_congr rfl fun k hk ↦ ?_
          have h2 : (k : ℝ) * ∑' n : ℕ, ‖b k (n + 1)‖ * ‖z‖ ^ n =
              ∑' n : ℕ, (k : ℝ) * ‖b k (n + 1)‖ * ‖z‖ ^ n := by
            rw [← tsum_mul_left]; congr 1; ext n; ring
          have h1 : (k : ℝ) * ‖z‖ ^ k * ∑' n : ℕ, ‖b k (n + 1)‖ * ‖z‖ ^ n =
              ‖z‖ ^ k * ∑' n : ℕ, (k : ℝ) * ‖b k (n + 1)‖ * ‖z‖ ^ n := by
            linear_combination (‖z‖ ^ k) * h2
          rw [h1, ← mul_add, ← mul_sub]
          congr 1
          have hsum_k : Summable (fun n : ℕ ↦ (k : ℝ) * ‖b k (n + 1)‖ * ‖z‖ ^ n) := by
            simpa [mul_assoc] using (hsum_b0_z k hk).mul_left (k : ℝ)
          rw [← (hsum_nb_z k hk).tsum_add hsum_k,
            ← ((hsum_nb_z k hk).add hsum_k).tsum_sub (hsum_b0_z k hk)]
          congr 1; ext n; ring
        rw [hdecomp, Finset.mul_sum]
        refine (norm_sum_le _ _).trans (sum_le_sum fun k hk ↦ ?_)
        have hk1 : 1 ≤ k := (Finset.mem_Ico.mp hk).1
        have hkm : k ∈ Finset.range m := Finset.mem_range.mpr (Finset.mem_Ico.mp hk).2
        have hs_d := taylor_deriv_hasSum (hf k hkm) hz_ball
        have hs_f := taylor_hasSum (hf k hkm) hz_ball
        rw [← hasSum_nat_add_iff'
          (f := fun n : ℕ ↦ (iteratedDeriv n (f k) 0 / (n.factorial : ℂ)) * z ^ n) 1] at hs_f
        simp only [Finset.sum_range_one, pow_zero, mul_one, iteratedDeriv_zero, hfk_0 k hk,
          zero_div, sub_zero] at hs_f
        have hcomb : HasSum
            (fun n : ℕ ↦ z * ((((n + 1 : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ)) * b k (n + 1) * z ^ n))
            (z * deriv (f k) z - ((k + 1 : ℕ) : ℂ) * f k z) := by
          have h1 := (hs_d.mul_left z).sub (hs_f.mul_left ((k + 1 : ℕ) : ℂ))
          convert h1 using 1
          ext n; rw [pow_succ']; ring
        have hsum_abs : Summable
            (fun n : ℕ ↦ (((n + 1 : ℕ) : ℝ) + (k : ℝ) - 1) * ‖b k (n + 1)‖ * ‖z‖ ^ n) := by
          have h1 :=
            ((hsum_nb_z k hk).add ((hsum_b0_z k hk).mul_left (k : ℝ))).sub (hsum_b0_z k hk)
          convert h1 using 1
          ext n; ring
        have hterm : ∀ n : ℕ,
            ‖(((n + 1 : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ)) * b k (n + 1) * z ^ n‖ ≤
              (((n + 1 : ℕ) : ℝ) + (k : ℝ) - 1) * ‖b k (n + 1)‖ * ‖z‖ ^ n := by
          intro n
          rw [norm_mul, norm_mul, norm_pow]
          have hcoeff_eq : (((n + 1 : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ)) =
              ((((n + 1 : ℕ) : ℝ) - (k : ℝ) - 1 : ℝ) : ℂ) := by
            push_cast; ring
          rw [hcoeff_eq, Complex.norm_real, Real.norm_eq_abs]
          gcongr
          exact nat_abs_sub_sub_one_le hk1 (Nat.succ_pos n)
        rw [norm_mul, norm_pow, Complex.norm_conj, ← hcomb.tsum_eq, tsum_mul_left, norm_mul]
        have hts :
            ‖∑' n : ℕ, (((n + 1 : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ)) * b k (n + 1) * z ^ n‖ ≤
              ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + (k : ℝ) - 1) * ‖b k (n + 1)‖ * ‖z‖ ^ n :=
          (norm_tsum_le_tsum_norm
            (hsum_abs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm)).trans
            ((hsum_abs.of_nonneg_of_le (fun _ ↦ norm_nonneg _) hterm).tsum_le_tsum hterm hsum_abs)
        calc
          ‖z‖ ^ k * (‖z‖ *
              ‖∑' n : ℕ, (((n + 1 : ℕ) : ℂ) - ((k + 1 : ℕ) : ℂ)) * b k (n + 1) * z ^ n‖)
            ≤ ‖z‖ ^ k * (‖z‖ *
                ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + (k : ℝ) - 1) * ‖b k (n + 1)‖ * ‖z‖ ^ n) := by
              gcongr
          _ = ‖z‖ * (‖z‖ ^ k *
                ∑' n : ℕ, (((n + 1 : ℕ) : ℝ) + (k : ℝ) - 1) * ‖b k (n + 1)‖ * ‖z‖ ^ n) := by
              ring
      rw [hexpr]
      calc
        ‖(z * deriv (f 0) z - f 0 z) +
            ∑ k ∈ Finset.Ico 1 m, (conj z) ^ k * (z * deriv (f k) z - ((k + 1 : ℕ) : ℂ) * f k z)‖
          ≤ ‖z * deriv (f 0) z - f 0 z‖ +
              ‖∑ k ∈ Finset.Ico 1 m,
                (conj z) ^ k * (z * deriv (f k) z - ((k + 1 : ℕ) : ℂ) * f k z)‖ :=
            norm_add_le _ _
        _ ≤ ‖z‖ * (R1 - P) + ‖z‖ * (R2 + R3 - Q) := add_le_add h0_part hk_part
        _ = ‖z‖ * (R1 + R2 + R3 - P - Q) := by ring
    have hP_nonneg : 0 ≤ P := tsum_nonneg fun _ ↦ by positivity
    have hQ_nonneg : 0 ≤ Q := sum_nonneg fun _ _ ↦
      mul_nonneg (pow_nonneg (norm_nonneg _) _) (tsum_nonneg fun _ ↦ by positivity)
    have hR3_nonneg : 0 ≤ R3 := sum_nonneg fun _ _ ↦
      mul_nonneg (by positivity) (tsum_nonneg fun _ ↦ by positivity)
    have hR1_ge_P : P ≤ R1 := by
      refine hsum_a2_z.tsum_le_tsum (fun n ↦ ?_) hsum_na2_z
      have hn2 : (1 : ℝ) ≤ (n + 2 : ℕ) := by norm_cast; omega
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _) hn2)
        (pow_nonneg (norm_nonneg z) (n + 1))
    have hR2_ge_Q : Q ≤ R2 := by
      refine sum_le_sum fun k hk ↦ mul_le_mul_of_nonneg_left ?_ (pow_nonneg (norm_nonneg _) k)
      refine (hsum_b0_z k hk).tsum_le_tsum (fun n ↦ ?_) (hsum_nb_z k hk)
      have hn1 : (1 : ℝ) ≤ (n + 1 : ℕ) := by norm_cast; omega
      exact mul_le_mul_of_nonneg_right (le_mul_of_one_le_left (norm_nonneg _) hn1)
        (pow_nonneg (norm_nonneg z) n)
    have h1PQ_pos : 0 < 1 - P - Q := by linarith
    have hstrict_norm :
        ‖z * TauCeti.wirtingerDeriv F z 1 - conj z * TauCeti.conjWirtingerDeriv F z 1 - F z‖ <
          ‖F z‖ := by
      have hlt1 : R1 + R2 + R3 - P - Q < 1 - P - Q := by linarith
      calc
        ‖z * TauCeti.wirtingerDeriv F z 1 - conj z * TauCeti.conjWirtingerDeriv F z 1 - F z‖
          ≤ ‖z‖ * (R1 + R2 + R3 - P - Q) := hdiff_upper
        _ < ‖z‖ * (1 - P - Q) := mul_lt_mul_of_pos_left hlt1 hz_pos
        _ ≤ ‖F z‖ := hFz_lower
    have hFz_ne : F z ≠ 0 := hne_zero z (mem_ball.mpr (by simpa [dist_zero_right] using hz)) hzne
    have hquot_lt1 :
        ‖(z * TauCeti.wirtingerDeriv F z 1 -
          conj z * TauCeti.conjWirtingerDeriv F z 1) / F z - 1‖ < 1 := by
      have hsub : (z * TauCeti.wirtingerDeriv F z 1 -
          conj z * TauCeti.conjWirtingerDeriv F z 1) / F z - 1 =
          (z * TauCeti.wirtingerDeriv F z 1 -
            conj z * TauCeti.conjWirtingerDeriv F z 1 - F z) / F z := by
        field_simp [hFz_ne]
      rw [hsub, norm_div, div_lt_one (norm_pos_iff.mpr hFz_ne)]
      exact hstrict_norm
    have hre1 :
        (1 : ℝ) - ((z * TauCeti.wirtingerDeriv F z 1 -
          conj z * TauCeti.conjWirtingerDeriv F z 1) / F z).re ≤
        ‖(z * TauCeti.wirtingerDeriv F z 1 -
          conj z * TauCeti.conjWirtingerDeriv F z 1) / F z - 1‖ := by
      have h1 : (1 : ℝ) - ((z * TauCeti.wirtingerDeriv F z 1 -
          conj z * TauCeti.conjWirtingerDeriv F z 1) / F z).re =
          (1 - (z * TauCeti.wirtingerDeriv F z 1 -
            conj z * TauCeti.conjWirtingerDeriv F z 1) / F z).re := by simp
      rw [h1, norm_sub_rev]
      exact Complex.re_le_norm _
    linarith
  have hstar : ∀ r₀ ∈ Ioo (0 : ℝ) r, StarConvex ℝ (0 : ℂ) (F '' ball (0 : ℂ) r₀) := by
    intro r₀ hr₀ w₀ hw₀ t u ht hu htu
    obtain ⟨z₀, hz₀, rfl⟩ := hw₀
    rw [smul_zero, zero_add, Complex.real_smul]
    rcases eq_or_ne z₀ 0 with rfl | hz₀_ne
    · refine ⟨0, mem_ball_self hr₀.1, ?_⟩
      simp [hF_0]
    rcases eq_or_lt_of_le hu with hu0 | hu_pos
    · refine ⟨0, mem_ball_self hr₀.1, ?_⟩
      rw [← hu0]
      simp [hF_0]
    rcases eq_or_lt_of_le (show u ≤ 1 by linarith) with hu1 | hu_lt1
    · refine ⟨z₀, hz₀, ?_⟩
      rw [hu1]
      simp
    have hz₀_r : z₀ ∈ ball (0 : ℂ) r := ball_subset_ball hr₀.2.le hz₀
    have hFz₀_ne : F z₀ ≠ 0 := hne_zero z₀ hz₀_r hz₀_ne
    set s₀ : ℝ := ‖z₀‖
    have hs₀_pos : 0 < s₀ := norm_pos_iff.mpr hz₀_ne
    have hs₀_lt : s₀ < r₀ := by simpa [s₀, mem_ball, dist_zero_right] using hz₀
    have hcl_sub_r₀ : closedBall (0 : ℂ) s₀ ⊆ ball (0 : ℂ) r₀ := closedBall_subset_ball hs₀_lt
    have hcl_sub_r : closedBall (0 : ℂ) s₀ ⊆ ball (0 : ℂ) r :=
      hcl_sub_r₀.trans (ball_subset_ball hr₀.2.le)
    let E : Set ℝ := {τ ∈ Icc (0 : ℝ) 1 | ∃ z ∈ closedBall (0 : ℂ) s₀, F z = (τ : ℂ) * F z₀}
    have hE_1 : 1 ∈ E :=
      ⟨⟨zero_le_one, le_rfl⟩, z₀, by simp [s₀, mem_closedBall, dist_zero_right], by simp⟩
    have hE_closed : IsClosed E := by
      have hcont_map : Continuous (fun τ : ℝ ↦ (τ : ℂ) * F z₀) := by fun_prop
      have hcomp_F : IsCompact (F '' closedBall (0 : ℂ) s₀) :=
        (isCompact_closedBall (x := (0 : ℂ)) (r := s₀)).image_of_continuousOn
          (hF_c1.continuousOn.mono hcl_sub_r)
      exact isClosed_Icc.inter (hcomp_F.isClosed.preimage hcont_map)
    let Et : Set ℝ := E ∩ Icc u 1
    have hEt_ne : Et.Nonempty := ⟨1, hE_1, ⟨hu_lt1.le, le_rfl⟩⟩
    have hEt_closed : IsClosed Et := hE_closed.inter isClosed_Icc
    have hEt_bdd : BddBelow Et := ⟨u, fun _ h ↦ h.2.1⟩
    set τstar : ℝ := sInf Et
    have hτstar_mem : τstar ∈ Et := hEt_closed.csInf_mem hEt_ne hEt_bdd
    have hτstar_ge : u ≤ τstar := hτstar_mem.2.1
    have hτstar_le : τstar ≤ 1 := hτstar_mem.2.2
    have hτstar_pos : 0 < τstar := hu_pos.trans_le hτstar_ge
    obtain ⟨zstar, hzstar_cl, hFzstar⟩ := hτstar_mem.1.2
    have hzstar_r : zstar ∈ ball (0 : ℂ) r := hcl_sub_r hzstar_cl
    have hzstar_ne : zstar ≠ 0 := by
      intro h0
      rw [h0, hF_0] at hFzstar
      rcases mul_eq_zero.mp hFzstar.symm with hτ0 | hFz0
      · exact hτstar_pos.ne' (Complex.ofReal_eq_zero.mp hτ0)
      · exact hFz₀_ne hFz0
    have hU_open : IsOpen (F '' ball (0 : ℂ) r) :=
      (isOpen_ball (x := (0 : ℂ)) (ε := r)).image_of_continuousOn_of_injOn (E := ℂ) (F := ℂ)
        hF_c1.continuousOn hinj rfl
    have hU_nhds : F zstar ∈ F '' ball (0 : ℂ) r := ⟨zstar, hzstar_r, rfl⟩
    have hτ_nhds : ∀ᶠ (τ : ℝ) in 𝓝 τstar, (τ : ℂ) * F z₀ ∈ F '' ball (0 : ℂ) r := by
      have hcont_line : Continuous (fun τ : ℝ ↦ (τ : ℂ) * F z₀) :=
        Complex.continuous_ofReal.mul continuous_const
      exact (hcont_line.continuousAt (x := τstar)).preimage_mem_nhds
        (by rw [← hFzstar]; exact hU_open.mem_nhds hU_nhds)
    classical
    let ζ : ℝ → ℂ := fun τ ↦
      if h : (τ : ℂ) * F z₀ ∈ F '' ball (0 : ℂ) r then h.choose else zstar
    have hζ_spec : ∀ᶠ (τ : ℝ) in 𝓝 τstar, ζ τ ∈ ball (0 : ℂ) r ∧ F (ζ τ) = (τ : ℂ) * F z₀ := by
      filter_upwards [hτ_nhds] with τ hτ
      dsimp [ζ]
      split_ifs
      exact hτ.choose_spec
    have hζ_star : ζ τstar = zstar := by
      have h1 : (τstar : ℂ) * F z₀ ∈ F '' ball (0 : ℂ) r := by rw [← hFzstar]; exact hU_nhds
      dsimp [ζ]; split_ifs
      exact hinj h1.choose_spec.1 hzstar_r (h1.choose_spec.2.trans hFzstar.symm)
    have hζ_lip : ∀ᶠ τ in 𝓝 τstar, ‖ζ τ - zstar‖ ≤ (‖F z₀‖ / (1 - S)) * |τ - τstar| := by
      filter_upwards [hζ_spec] with τ hτ
      have hle := hlip zstar hzstar_r (ζ τ) hτ.1
      rw [hτ.2, hFzstar, ← sub_mul, ← Complex.ofReal_sub, norm_mul, Complex.norm_real,
        Real.norm_eq_abs] at hle
      calc
        ‖ζ τ - zstar‖ ≤ (|τ - τstar| * ‖F z₀‖) / (1 - S) := (le_div_iff₀' (by linarith)).mpr hle
        _ = (‖F z₀‖ / (1 - S)) * |τ - τstar| := by ring
    let A : ℂ := TauCeti.wirtingerDeriv F zstar 1
    let B : ℂ := TauCeti.conjWirtingerDeriv F zstar 1
    let J : ℝ := Complex.complexJacobian F zstar
    have hJ_pos : 0 < J :=
      Complex.isSensePreservingOn_iff_complexJacobian_pos.mp hsense zstar hzstar_r
    have hJ_ne : (J : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hJ_pos.ne'
    have hJ_formula : (J : ℂ) = conj A * A - B * conj B := by
      dsimp [J, A, B]
      rw [Complex.complexJacobian_apply, Complex.planarWirtingerDeriv_apply,
        Complex.planarWirtingerDerivBar_apply, ← Complex.normSq_eq_norm_sq,
        ← Complex.normSq_eq_norm_sq]
      push_cast
      rw [Complex.normSq_eq_conj_mul_self, Complex.normSq_eq_conj_mul_self]
      ring
    let ζ' : ℂ := (conj A * F z₀ - B * conj (F z₀)) / (J : ℂ)
    have hF_fderiv : HasFDerivAt F (fderiv ℝ F zstar) zstar :=
      (hF_c1.differentiableOn one_ne_zero zstar hzstar_r).differentiableAt
        (isOpen_ball.mem_nhds hzstar_r) |>.hasFDerivAt
    have hfderiv_wirt : ∀ v : ℂ, fderiv ℝ F zstar v = v * A + conj v * B := by
      intro v
      rw [TauCeti.fderiv_apply_eq_smul_wirtingerDeriv_add_smul_conjWirtingerDeriv]
      simp [A, B, smul_eq_mul]
    have hζ_hasDeriv : HasDerivAt ζ ζ' τstar := by
      rw [hasDerivAt_iff_tendsto_slope]
      have hlittleo := hF_fderiv.isLittleO.norm_norm
      have hζ_tendsto : Tendsto ζ (𝓝[≠] τstar) (𝓝 zstar) := by
        rw [Metric.tendsto_nhdsWithin_nhds]
        intro ε hε
        have hK : 0 < ‖F z₀‖ / (1 - S) + 1 := by positivity
        obtain ⟨δ₁, hδ₁, h1⟩ := Metric.eventually_nhds_iff.mp hζ_lip
        refine ⟨min δ₁ (ε / (‖F z₀‖ / (1 - S) + 1)), lt_min hδ₁ (div_pos hε hK), fun τ _ hd ↦ ?_⟩
        rw [dist_eq_norm, Real.norm_eq_abs] at hd
        rw [dist_eq_norm]
        calc
          ‖ζ τ - zstar‖ ≤ (‖F z₀‖ / (1 - S)) * |τ - τstar| :=
            h1 (lt_of_lt_of_le hd (min_le_left _ _))
          _ ≤ (‖F z₀‖ / (1 - S) + 1) * |τ - τstar| := by gcongr; linarith
          _ < (‖F z₀‖ / (1 - S) + 1) * (ε / (‖F z₀‖ / (1 - S) + 1)) :=
            mul_lt_mul_of_pos_left (lt_of_lt_of_le hd (min_le_right _ _)) hK
          _ = ε := mul_div_cancel₀ _ hK.ne'
      have hcomp_o : Tendsto (fun τ : ℝ ↦
          ‖ζ τ - zstar‖⁻¹ *
            ‖F (ζ τ) - F zstar - ((ζ τ - zstar) * A + conj (ζ τ - zstar) * B)‖)
          (𝓝[≠] τstar) (𝓝 0) := by
        have hlim0 := hlittleo.tendsto_div_nhds_zero
        exact (hlim0.comp hζ_tendsto).congr fun τ ↦ by
          simp [Function.comp_apply, hfderiv_wirt, div_eq_inv_mul]
      have hbound_o : ∀ᶠ τ in 𝓝[≠] τstar,
          ‖((τ - τstar : ℝ)⁻¹ : ℂ) * (ζ τ - zstar) - ζ'‖ ≤
            ((‖F z₀‖ / (1 - S)) * ((‖A‖ + ‖B‖) / J)) *
              (‖ζ τ - zstar‖⁻¹ *
                ‖F (ζ τ) - F zstar - ((ζ τ - zstar) * A + conj (ζ τ - zstar) * B)‖) := by
        have hnhds1 := eventually_nhdsWithin_of_eventually_nhds (s := {τstar}ᶜ) hζ_spec
        have hnhds2 := eventually_nhdsWithin_of_eventually_nhds (s := {τstar}ᶜ) hζ_lip
        filter_upwards [hnhds1, hnhds2, self_mem_nhdsWithin] with τ hτ hlip_τ hτ_ne
        have hτt_ne : (τ - τstar : ℝ) ≠ 0 := sub_ne_zero.mpr hτ_ne
        have hτt_c_ne : ((τ - τstar : ℝ) : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτt_ne
        set R : ℂ := F (ζ τ) - F zstar - ((ζ τ - zstar) * A + conj (ζ τ - zstar) * B)
        have hF_diff : F (ζ τ) - F zstar = ((τ - τstar : ℝ) : ℂ) * F z₀ := by
          rw [hτ.2, hFzstar, ← sub_mul, Complex.ofReal_sub]
        have hlin1 : (ζ τ - zstar) * A + conj (ζ τ - zstar) * B =
            ((τ - τstar : ℝ) : ℂ) * F z₀ - R := by
          dsimp [R]; rw [hF_diff]; ring
        have hlin2 : conj (ζ τ - zstar) * conj A + (ζ τ - zstar) * conj B =
            ((τ - τstar : ℝ) : ℂ) * conj (F z₀) - conj R := by
          have := congr_arg conj hlin1
          simp only [map_add, map_mul, starRingEnd_self_apply] at this
          simpa [map_sub] using this
        have halg : ((τ - τstar : ℝ)⁻¹ : ℂ) * (ζ τ - zstar) - ζ' =
            -((τ - τstar : ℝ)⁻¹ : ℂ) * ((conj A * R - B * conj R) / (J : ℂ)) := by
          dsimp [ζ']
          apply mul_left_cancel₀ hJ_ne
          have hJ_lhs : (J : ℂ) * (((τ - τstar : ℝ)⁻¹ : ℂ) * (ζ τ - zstar)) =
              ((τ - τstar : ℝ)⁻¹ : ℂ) *
                (conj A * ((ζ τ - zstar) * A + conj (ζ τ - zstar) * B) -
                  B * (conj (ζ τ - zstar) * conj A + (ζ τ - zstar) * conj B)) := by
            rw [hJ_formula]; ring
          rw [mul_sub, hJ_lhs, hlin1, hlin2, mul_div_cancel₀ _ hJ_ne]
          field_simp [hτt_c_ne]
          ring
        rw [halg, norm_mul, norm_neg, norm_inv, Complex.norm_real, Real.norm_eq_abs, norm_div,
          Complex.norm_real, Real.norm_of_nonneg hJ_pos.le]
        have hR_le : ‖conj A * R - B * conj R‖ ≤ (‖A‖ + ‖B‖) * ‖R‖ := by
          calc
            ‖conj A * R - B * conj R‖ ≤ ‖conj A * R‖ + ‖B * conj R‖ := norm_sub_le _ _
            _ = ‖A‖ * ‖R‖ + ‖B‖ * ‖R‖ := by
              rw [norm_mul, Complex.norm_conj, norm_mul, Complex.norm_conj]
            _ = (‖A‖ + ‖B‖) * ‖R‖ := by ring
        rcases eq_or_ne (ζ τ) zstar with heq | hζ_ne
        · have hR0 : R = 0 := by dsimp [R]; simp [heq]
          simp [hR0]
        · have hζ_norm_pos : 0 < ‖ζ τ - zstar‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hζ_ne)
          have h1 : |τ - τstar|⁻¹ * ‖ζ τ - zstar‖ ≤ ‖F z₀‖ / (1 - S) := by
            rw [inv_mul_le_iff₀ (abs_pos.mpr hτt_ne), mul_comm]
            exact hlip_τ
          calc
            |τ - τstar|⁻¹ * (‖conj A * R - B * conj R‖ / J)
              ≤ |τ - τstar|⁻¹ * (((‖A‖ + ‖B‖) * ‖R‖) / J) := by gcongr
            _ = (|τ - τstar|⁻¹ * ‖ζ τ - zstar‖) * ((‖A‖ + ‖B‖) / J) *
                  (‖ζ τ - zstar‖⁻¹ * ‖R‖) := by
              field_simp [hζ_norm_pos.ne', hJ_pos.ne']
            _ ≤ (‖F z₀‖ / (1 - S)) * ((‖A‖ + ‖B‖) / J) * (‖ζ τ - zstar‖⁻¹ * ‖R‖) := by gcongr
      have h_eq : (fun τ : ℝ ↦ slope ζ τstar τ - ζ') =
          fun τ : ℝ ↦ ((τ - τstar : ℝ)⁻¹ : ℂ) * (ζ τ - zstar) - ζ' := by
        ext τ
        rw [slope_def_module, Complex.real_smul, hζ_star]
        push_cast
        rfl
      have hsq : Tendsto (fun τ : ℝ ↦ ((τ - τstar : ℝ)⁻¹ : ℂ) * (ζ τ - zstar) - ζ')
          (𝓝[≠] τstar) (𝓝 0) := by
        refine squeeze_zero_norm' hbound_o ?_
        simpa using hcomp_o.const_mul ((‖F z₀‖ / (1 - S)) * ((‖A‖ + ‖B‖) / J))
      rw [← tendsto_sub_nhds_zero_iff]
      exact hsq.congr fun τ ↦ (congr_fun h_eq τ).symm
    have hderiv_norm_sq :
        HasDerivAt (fun τ : ℝ ↦ (ζ τ).re ^ 2 + (ζ τ).im ^ 2)
          (2 * (conj zstar * ζ').re) τstar := by
      have hre : HasDerivAt (fun τ : ℝ ↦ (ζ τ).re) ζ'.re τstar :=
        Complex.reCLM.hasFDerivAt.comp_hasDerivAt τstar hζ_hasDeriv
      have him : HasDerivAt (fun τ : ℝ ↦ (ζ τ).im) ζ'.im τstar :=
        Complex.imCLM.hasFDerivAt.comp_hasDerivAt τstar hζ_hasDeriv
      convert ((hre.pow 2).add (him.pow 2)) using 1
      rw [hζ_star]
      simp only [Complex.mul_re, Complex.conj_re, Complex.conj_im, neg_mul, sub_neg_eq_add]
      ring
    have hrad_deriv_pos : 0 < 2 * (conj zstar * ζ').re := by
      have hτstar_ne : (τstar : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr hτstar_pos.ne'
      have hFz₀_eq : F z₀ = F zstar / (τstar : ℂ) := by
        rw [hFzstar]; field_simp [hτstar_ne]
      have hFzstar_ne : F zstar ≠ 0 := hne_zero zstar hzstar_r hzstar_ne
      have hre_val : (conj zstar * ζ').re =
          (Complex.normSq (F zstar) / (τstar * J)) *
            (((zstar * A - conj zstar * B) / F zstar).re) := by
        have h1 : conj zstar * ζ' =
            ((1 / (τstar * J) : ℝ) : ℂ) *
              (conj (zstar * A) * F zstar - conj zstar * B * conj (F zstar)) := by
          dsimp [ζ']
          rw [hFz₀_eq, map_div₀, Complex.conj_ofReal]
          push_cast
          simp only [map_mul]
          field_simp [hτstar_ne, hJ_ne]
        have h2 : (conj (zstar * A) * F zstar - conj zstar * B * conj (F zstar)).re =
            ((zstar * A - conj zstar * B) * conj (F zstar)).re := by
          simp only [map_mul, Complex.sub_re, Complex.sub_im, Complex.mul_re, Complex.mul_im,
            Complex.conj_re, Complex.conj_im]
          ring
        have h3 : ((zstar * A - conj zstar * B) / F zstar) *
            ((Complex.normSq (F zstar) : ℝ) : ℂ) =
            (zstar * A - conj zstar * B) * conj (F zstar) := by
          rw [Complex.normSq_eq_conj_mul_self, mul_comm (conj (F zstar)) (F zstar)]
          field_simp [hFzstar_ne]
        rw [h1, Complex.re_ofReal_mul, h2, ← h3, mul_comm _ ((Complex.normSq (F zstar) : ℝ) : ℂ),
          Complex.re_ofReal_mul]
        ring
      rw [hre_val]
      have hnsq_pos : 0 < Complex.normSq (F zstar) := Complex.normSq_pos.mpr hFzstar_ne
      have hrad := hradial zstar hzstar_r hzstar_ne
      have hmul_pos : 0 < (Complex.normSq (F zstar) / (τstar * J)) *
          ((zstar * A - conj zstar * B) / F zstar).re :=
        mul_pos (div_pos hnsq_pos (mul_pos hτstar_pos hJ_pos)) hrad
      linarith
    by_cases hu_eq : u = τstar
    · rw [← hu_eq] at hFzstar
      exact ⟨zstar, hcl_sub_r₀ hzstar_cl, hFzstar⟩
    · have hu_lt : u < τstar := lt_of_le_of_ne hτstar_ge hu_eq
      have hslope_lim := hderiv_norm_sq.tendsto_slope_zero
      have hpos_ev := (tendsto_order.mp hslope_lim).1 0 hrad_deriv_pos
      rw [eventually_nhdsWithin_iff, Metric.eventually_nhds_iff] at hpos_ev
      obtain ⟨δ₁, hδ₁, h1⟩ := hpos_ev
      obtain ⟨δ₂, hδ₂, h2⟩ := Metric.eventually_nhds_iff.mp hζ_spec
      set δ : ℝ := min ((τstar - u) / 2) (min (δ₁ / 2) (δ₂ / 2))
      have hδ_pos : 0 < δ :=
        lt_min (half_pos (sub_pos.mpr hu_lt)) (lt_min (half_pos hδ₁) (half_pos hδ₂))
      set τ₁ : ℝ := τstar - δ
      have hτ₁_gt_u : u < τ₁ := by
        dsimp [τ₁, δ]; linarith [min_le_left ((τstar - u) / 2) (min (δ₁ / 2) (δ₂ / 2))]
      have hτ₁_lt : τ₁ < τstar := by dsimp [τ₁]; linarith
      have hdist_δ : dist (-δ) 0 < δ₁ := by
        rw [dist_zero_right, Real.norm_eq_abs, abs_neg, abs_of_pos hδ_pos]
        exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_left _ _)) (half_lt_self hδ₁)
      have hslope_pos := h1 hdist_δ (neg_ne_zero.mpr hδ_pos.ne')
      have hsub_eq : τstar + -δ = τ₁ := by dsimp [τ₁]; ring
      rw [hsub_eq, hζ_star] at hslope_pos
      have hnorm_lt : (ζ τ₁).re ^ 2 + (ζ τ₁).im ^ 2 < zstar.re ^ 2 + zstar.im ^ 2 := by
        have hdiv_pos :
            0 < ((ζ τ₁).re ^ 2 + (ζ τ₁).im ^ 2 - (zstar.re ^ 2 + zstar.im ^ 2)) / (-δ) := by
          simpa [smul_eq_mul, div_eq_inv_mul] using hslope_pos
        have hneg_denom : -δ < 0 := neg_lt_zero.mpr hδ_pos
        have hnum_neg : (ζ τ₁).re ^ 2 + (ζ τ₁).im ^ 2 - (zstar.re ^ 2 + zstar.im ^ 2) < 0 := by
          by_contra hge
          push Not at hge
          have :
              ((ζ τ₁).re ^ 2 + (ζ τ₁).im ^ 2 - (zstar.re ^ 2 + zstar.im ^ 2)) / (-δ) ≤ 0 :=
            div_nonpos_of_nonneg_of_nonpos hge hneg_denom.le
          linarith
        linarith
      have hζτ₁_cl : ζ τ₁ ∈ closedBall (0 : ℂ) s₀ := by
        rw [mem_closedBall, dist_zero_right]
        have hzstar_le_s₀ : ‖zstar‖ ≤ s₀ := by
          simpa [mem_closedBall, dist_zero_right] using hzstar_cl
        have hsq1 : ‖ζ τ₁‖ ^ 2 < ‖zstar‖ ^ 2 := by
          rw [← Complex.normSq_eq_norm_sq, ← Complex.normSq_eq_norm_sq, Complex.normSq_apply,
            Complex.normSq_apply]
          simpa only [sq] using hnorm_lt
        have hlt_norm : ‖ζ τ₁‖ < ‖zstar‖ := by nlinarith [norm_nonneg (ζ τ₁), norm_nonneg zstar]
        linarith
      have hdist_τ₁ : dist τ₁ τstar < δ₂ := by
        rw [Real.dist_eq, show τ₁ - τstar = -δ by dsimp [τ₁]; ring, abs_neg, abs_of_pos hδ_pos]
        exact lt_of_le_of_lt ((min_le_right _ _).trans (min_le_right _ _)) (half_lt_self hδ₂)
      have hτ₁_in_Et : τ₁ ∈ Et :=
        ⟨⟨⟨hu_pos.le.trans hτ₁_gt_u.le, hτ₁_lt.le.trans hτstar_le⟩,
            ζ τ₁, hζτ₁_cl, (h2 hdist_τ₁).2⟩,
          ⟨hτ₁_gt_u.le, hτ₁_lt.le.trans hτstar_le⟩⟩
      exact absurd (csInf_le hEt_bdd hτ₁_in_Et) (not_le.mpr hτ₁_lt)
  exact ⟨hsense, hinj, ⟨hF_c1, hsense, hF_0, hne_zero, hstar, hradial⟩⟩

end Papers.arxiv_2508_17020
