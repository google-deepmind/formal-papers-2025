module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ben Green, Mehtaab Sawhney, "Bounds for
   monochromatic solutions to $\{x+y,xy\}$", arXiv:2511.09365, https://arxiv.org/abs/2511.09365v2.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_09365.PrimeExpSumsTypeI
public import Mathlib.NumberTheory.ArithmeticFunction.VonMangoldt

import PaperLib.NumberTheory.ExponentialSum.WeylDifferencing
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Log

/-!
# Log-Power Polynomial Exponential Sum Estimate Over the Primes

This module proves the Type II dyadic Cauchy--Schwarz / Fejer-kernel / Dirichlet amplification
bound and combines it with Vaughan's identity and the Type 0/I bounds from `PrimeExpSumsTypeI`
to establish the log-power Weyl rational-approximation estimate
`exists_nat_approx_withLogs_vonMangoldt_pow` for von Mangoldt monomial exponential sums, all
under standard Lean axioms.

## Main declarations

* `exists_nat_approx_withLogs_vonMangoldt_pow`: if $|\sum_{n \le X} \Lambda(n) e(n^m \theta)| \ge
  \varepsilon X$, then there exists $1 \le q \le (\log X / \varepsilon)^C$ such that
  $\|\theta q\|_{\mathbb{R}/\mathbb{Z}} \le (\log X / \varepsilon)^C X^{-m}$.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`):
* Appendix B (`\label{with-logs}` in the proof of `\label{log-free-weyl}`, lines 1072--1084):
  Type I/II Vaughan-identity deduction of the log-power prime Weyl estimate without $X^{o(1)}$
  divisor-bound losses.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09365

open Finset

/-! ### 5. Type II Sums and Main Log-Power Theorem -/

private lemma L_pow_const_bounds {L : ℝ} (hL : 4 / 3 < L) :
    (2 : ℝ) ≤ L ^ 3 ∧ (3 : ℝ) ≤ L ^ 4 ∧ (4 : ℝ) ≤ L ^ 5 ∧ (8 : ℝ) ≤ L ^ 8 ∧
      (16 : ℝ) ≤ L ^ 10 ∧ (24 : ℝ) ≤ L ^ 12 ∧ (27 : ℝ) ≤ L ^ 12 ∧ (32 : ℝ) ≤ L ^ 13 := by
  have hp : ∀ k : ℕ, (4 / 3 : ℝ) ^ k ≤ L ^ k := fun k ↦ pow_le_pow_left₀ (by norm_num) hL.le k
  exact ⟨(by norm_num : (2 : ℝ) ≤ (4 / 3) ^ 3).trans (hp 3),
    (by norm_num : (3 : ℝ) ≤ (4 / 3) ^ 4).trans (hp 4),
    (by norm_num : (4 : ℝ) ≤ (4 / 3) ^ 5).trans (hp 5),
    (by norm_num : (8 : ℝ) ≤ (4 / 3) ^ 8).trans (hp 8),
    (by norm_num : (16 : ℝ) ≤ (4 / 3) ^ 10).trans (hp 10),
    (by norm_num : (24 : ℝ) ≤ (4 / 3) ^ 12).trans (hp 12),
    (by norm_num : (27 : ℝ) ≤ (4 / 3) ^ 12).trans (hp 12),
    (by norm_num : (32 : ℝ) ≤ (4 / 3) ^ 13).trans (hp 13)⟩

private lemma dyadic_typeII_subinterval {m A : ℕ}
    {X ε θ L : ℝ} (hε0 : 0 < ε) (hL : 4 / 3 < L) (hlogX : Real.log X ≤ L)
    (hinv : ε⁻¹ ≤ 2 * L) (h1logX : 1 + Real.log X ≤ 3 * L) (hX_gt : L ^ (4 * A) < X)
    (hS : (ε / 4) * X ≤ ‖ArithmeticFunction.vaughanSumTypeII (L ^ A) (L ^ A) X
      (fun n ↦ CircleMethod.stdExp ((n : ℝ) ^ m * θ))‖) :
    ∃ U₁ U₂ : ℕ, 1 ≤ U₁ ∧ U₁ ≤ U₂ ∧ U₂ ≤ 2 * U₁ ∧ L ^ A < (U₁ : ℝ) ∧ (U₂ : ℝ) ≤ X / L ^ A ∧
      (1 / L ^ 50) * (⌊X / (U₁ : ℝ)⌋₊ : ℝ) ^ 2 * (U₂ : ℝ) ≤
        ∑ r₂ ∈ Finset.Icc 1 ⌊X / (U₁ : ℝ)⌋₊, ∑ r₁ ∈ Finset.Icc 1 ⌊X / (U₁ : ℝ)⌋₊,
          ‖∑ u ∈ Finset.Icc U₁ (min U₂ (min ⌊X / (r₁ : ℝ)⌋₊ ⌊X / (r₂ : ℝ)⌋₊)),
            CircleMethod.stdExp ((((r₁ : ℝ) ^ m - (r₂ : ℝ) ^ m) * θ) * (u : ℝ) ^ m)‖ := by
  have hL1 : 1 ≤ L := by linarith
  have hX_pos : 0 < X := lt_trans (by positivity) hX_gt
  obtain ⟨h2L, h3L, h4L, h8L, _, _, h27L, _⟩ := L_pow_const_bounds hL
  have hX9 : X / L ^ 9 ≤ (ε / 4) * X := by
    have hX8L : X / (8 * L) ≤ (ε / 4) * X := by
      rw [div_le_iff₀ (by positivity)]; nlinarith [(inv_le_iff_one_le_mul₀ hε0).mp hinv]
    exact (div_le_div_of_nonneg_left hX_pos.le (by positivity)
      ((mul_le_mul_of_nonneg_right h8L (by positivity)).trans_eq (by ring))).trans hX8L
  rw [ArithmeticFunction.vaughanSumTypeII_eq_sum_mul] at hS
  set U_lo : ℕ := ⌊L ^ A⌋₊ + 1; set U_hi : ℕ := ⌊X / L ^ A⌋₊
  let g : ℕ → ℂ := fun u ↦ ∑ r ∈ Finset.Ioc ⌊L ^ A⌋₊ ⌊X / (u : ℝ)⌋₊,
    (ArithmeticFunction.vonMangoldt r : ℂ) * CircleMethod.stdExp (((u * r : ℕ) : ℝ) ^ m * θ)
  have hIoc_eq : Finset.Ioc ⌊L ^ A⌋₊ U_hi = Finset.Icc U_lo U_hi := by
    ext u; simp only [Finset.mem_Ioc, Finset.mem_Icc, U_lo]; omega
  have hS_Icc : X / L ^ 9 ≤ ‖∑ u ∈ Finset.Icc U_lo U_hi,
      (ArithmeticFunction.vaughanWeightB (L ^ A) u : ℂ) * g u‖ := by
    rw [← hIoc_eq]; exact hX9.trans hS
  have hU_lo_le_hi : U_lo ≤ U_hi := by
    by_contra! hlt
    rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty, norm_zero] at hS_Icc
    linarith [show 0 < X / L ^ 9 by positivity]
  have hU_lo1 : 1 ≤ U_lo := by dsimp [U_lo]; omega
  have hU_hi_X : (U_hi : ℝ) ≤ X :=
    (Nat.floor_le (by positivity)).trans (div_le_self hX_pos.le (one_le_pow₀ hL1))
  have hlog_blocks : ((Nat.log 2 U_hi + 1 : ℕ) : ℝ) ≤ L ^ 5 :=
    (natLog_two_add_one_le (hU_lo1.trans hU_lo_le_hi) hU_hi_X hL hlogX).trans
      ((mul_le_mul_of_nonneg_right h3L (by positivity)).trans_eq (by ring))
  rw [sum_Icc_dyadic_partition hU_lo1] at hS_Icc
  obtain ⟨i, _, hi_max⟩ := Finset.exists_max_image (Finset.range (Nat.log 2 U_hi + 1))
    (fun i ↦ ‖∑ u ∈ Finset.Icc (max U_lo (2 ^ i)) (min U_hi (2 ^ (i + 1) - 1)),
      (ArithmeticFunction.vaughanWeightB (L ^ A) u : ℂ) * g u‖)
    ⟨0, Finset.mem_range.mpr (Nat.succ_pos _)⟩
  set U₁ : ℕ := max U_lo (2 ^ i); set U₂ : ℕ := min U_hi (2 ^ (i + 1) - 1)
  set S_blk : ℂ := ∑ u ∈ Finset.Icc U₁ U₂, (ArithmeticFunction.vaughanWeightB (L ^ A) u : ℂ) * g u
  have hblock_lb : X / L ^ 14 ≤ ‖S_blk‖ := by
    have htri := hS_Icc.trans ((norm_sum_le _ _).trans ((Finset.sum_le_sum hi_max).trans_eq
      (by rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul])))
    have hmul := mul_le_mul_of_nonneg_right hlog_blocks (norm_nonneg S_blk)
    rw [div_le_iff₀ (by positivity)] at htri ⊢
    rw [show L ^ 14 = L ^ 5 * L ^ 9 by ring]; nlinarith [htri, hmul]
  have hU₁1 : 1 ≤ U₁ := hU_lo1.trans (le_max_left _ _)
  have hU₁U₂ : U₁ ≤ U₂ := by
    by_contra! hlt
    have hemp : S_blk = 0 := by dsimp [S_blk]; rw [Finset.Icc_eq_empty (by omega), Finset.sum_empty]
    rw [hemp, norm_zero] at hblock_lb; linarith [show 0 < X / L ^ 14 by positivity]
  have hU₂_2U₁ : U₂ ≤ 2 * U₁ := by
    have h1 : 2 ^ i ≤ U₁ := le_max_right _ _
    have h2 : U₂ ≤ 2 ^ (i + 1) - 1 := min_le_right _ _
    have hp : 0 < 2 ^ i := Nat.pow_pos two_pos
    rw [pow_succ'] at h2; omega
  have hLA_lt_U₁ : L ^ A < (U₁ : ℝ) := by
    have hlo : L ^ A < (U_lo : ℝ) := by dsimp [U_lo]; push_cast; exact Nat.lt_floor_add_one (L ^ A)
    exact hlo.trans_le (by exact_mod_cast le_max_left U_lo (2 ^ i))
  have hU₂_hi : (U₂ : ℝ) ≤ X / L ^ A :=
    (by exact_mod_cast min_le_left U_hi _ : (U₂ : ℝ) ≤ U_hi).trans (Nat.floor_le (by positivity))
  set R_max : ℕ := ⌊X / (U₁ : ℝ)⌋₊
  have hU₂R_le_2X : (U₂ : ℝ) * (R_max : ℝ) ≤ 2 * X := by
    have h1 : (R_max : ℝ) * (U₁ : ℝ) ≤ X :=
      (le_div_iff₀ (Nat.cast_pos.mpr hU₁1)).mp (Nat.floor_le (by positivity))
    have h2 : (U₂ : ℝ) ≤ 2 * (U₁ : ℝ) := by exact_mod_cast hU₂_2U₁
    nlinarith [Nat.cast_nonneg (α := ℝ) R_max]
  have hcs : (X / L ^ 14) ^ 2 ≤ (∑ u ∈ Finset.Icc U₁ U₂, (u.divisors.card : ℝ) ^ 2) *
      (∑ u ∈ Finset.Icc U₁ U₂, ‖g u‖ ^ 2) := by
    have h1 : X / L ^ 14 ≤ ∑ u ∈ Finset.Icc U₁ U₂, (u.divisors.card : ℝ) * ‖g u‖ :=
      hblock_lb.trans ((norm_sum_le _ _).trans (Finset.sum_le_sum fun u _ ↦ by
        rw [norm_mul, Complex.norm_real, Real.norm_eq_abs]
        exact mul_le_mul_of_nonneg_right
          (ArithmeticFunction.abs_vaughanWeightB_le_card_divisors _ u) (norm_nonneg _)))
    exact (pow_le_pow_left₀ (by positivity) h1 2).trans (Finset.sum_mul_sq_le_sq_mul_sq _ _ _)
  have hdiv_sq : ∑ u ∈ Finset.Icc U₁ U₂, (u.divisors.card : ℝ) ^ 2 ≤ (U₂ : ℝ) * L ^ 15 := by
    have hsub : ∑ u ∈ Finset.Icc U₁ U₂, (u.divisors.card : ℝ) ^ 2 ≤
        ∑ u ∈ Finset.Icc 1 U₂, (u.divisors.card : ℝ) ^ 2 :=
      Finset.sum_le_sum_of_subset_of_nonneg
        (Finset.Icc_subset_Icc hU₁1 (le_refl U₂)) (fun u _ _ ↦ sq_nonneg (u.divisors.card : ℝ))
    have h2 := ArithmeticFunction.sum_Icc_card_divisors_sq_le (X := (U₂ : ℝ))
      (by exact_mod_cast hU₁1.trans hU₁U₂)
    rw [Nat.floor_natCast] at h2
    have hU₂_X : (U₂ : ℝ) ≤ X := hU₂_hi.trans (div_le_self hX_pos.le (one_le_pow₀ hL1))
    have hlogU₂ : 1 + Real.log (U₂ : ℝ) ≤ 3 * L :=
      (by linarith [Real.log_le_log (Nat.cast_pos.mpr (hU₁1.trans hU₁U₂)) hU₂_X] :
        1 + Real.log (U₂ : ℝ) ≤ 1 + Real.log X).trans h1logX
    have hpow3 : (1 + Real.log (U₂ : ℝ)) ^ 3 ≤ L ^ 15 :=
      ((pow_le_pow_left₀ (by linarith [Real.log_nonneg (by exact_mod_cast hU₁1.trans hU₁U₂ :
          (1 : ℝ) ≤ U₂)]) hlogU₂ 3).trans_eq (by ring : (3 * L) ^ 3 = 27 * L ^ 3)).trans
        ((mul_le_mul_of_nonneg_right h27L (by positivity)).trans_eq (by ring))
    exact (hsub.trans h2).trans (mul_le_mul_of_nonneg_left hpow3 (Nat.cast_nonneg U₂))
  let w : ℕ → ℝ := fun r ↦ if ⌊L ^ A⌋₊ < r then ArithmeticFunction.vonMangoldt r else 0
  have hw_nn : ∀ r, 0 ≤ w r := fun r ↦ by
    dsimp [w]; split_ifs <;> [exact ArithmeticFunction.vonMangoldt_nonneg; exact le_rfl]
  have hw_le : ∀ r ∈ Finset.Icc 1 R_max, w r ≤ L := fun r hr ↦ by
    dsimp [w]; split_ifs with hgt
    · have hrX : (r : ℝ) ≤ X :=
        ((by exact_mod_cast (Finset.mem_Icc.mp hr).2 : (r : ℝ) ≤ R_max).trans
          (Nat.floor_le (by positivity))).trans (div_le_self hX_pos.le (by exact_mod_cast hU₁1))
      exact ArithmeticFunction.vonMangoldt_le_log.trans
        ((Real.log_le_log (Nat.cast_pos.mpr (Finset.mem_Icc.mp hr).1) hrX).trans hlogX)
    · positivity
  have hfloor_symm : ∀ {u r : ℕ}, 1 ≤ u → 1 ≤ r →
      (u ≤ ⌊X / (r : ℝ)⌋₊ ↔ r ≤ ⌊X / (u : ℝ)⌋₊) := fun {u r} hu1 hr1 ↦ by
    have hu_pos : (0 : ℝ) < u := Nat.cast_pos.mpr hu1
    have hr_pos : (0 : ℝ) < r := Nat.cast_pos.mpr hr1
    rw [Nat.le_floor_iff (div_nonneg hX_pos.le hr_pos.le),
      Nat.le_floor_iff (div_nonneg hX_pos.le hu_pos.le),
      le_div_iff₀ hr_pos, le_div_iff₀ hu_pos, mul_comm]
  let term : ℕ → ℕ → ℂ := fun u r ↦
    if u ≤ ⌊X / (r : ℝ)⌋₊ then (w r : ℂ) * CircleMethod.stdExp (((u * r : ℕ) : ℝ) ^ m * θ) else 0
  have hg_eq : ∀ u ∈ Finset.Icc U₁ U₂, g u = ∑ r ∈ Finset.Icc 1 R_max, term u r := fun u hu ↦ by
    have hu1 : 1 ≤ u := hU₁1.trans (Finset.mem_Icc.mp hu).1
    have hu_Rmax : ⌊X / (u : ℝ)⌋₊ ≤ R_max := Nat.floor_mono (div_le_div_of_nonneg_left
      hX_pos.le (Nat.cast_pos.mpr hU₁1) (by exact_mod_cast (Finset.mem_Icc.mp hu).1))
    have hrew : ∑ r ∈ Finset.Icc 1 R_max, term u r = ∑ r ∈ Finset.Icc 1 R_max,
        if ⌊L ^ A⌋₊ < r ∧ r ≤ ⌊X / (u : ℝ)⌋₊ then
          (ArithmeticFunction.vonMangoldt r : ℂ) * CircleMethod.stdExp (((u * r : ℕ) : ℝ) ^ m * θ)
        else 0 := Finset.sum_congr rfl fun r hr ↦ by
      dsimp [term, w]; simp only [hfloor_symm hu1 (Finset.mem_Icc.mp hr).1]
      by_cases h1 : r ≤ ⌊X / (u : ℝ)⌋₊ <;> by_cases h2 : ⌊L ^ A⌋₊ < r <;> simp [h1, h2]
    rw [hrew, ← Finset.sum_filter]
    refine Finset.sum_congr ?_ fun _ _ ↦ rfl
    ext r; simp only [Finset.mem_filter, Finset.mem_Icc, Finset.mem_Ioc]; omega
  have hg_sq_le : ∑ u ∈ Finset.Icc U₁ U₂, ‖g u‖ ^ 2 ≤ L ^ 2 *
      ∑ r₂ ∈ Finset.Icc 1 R_max, ∑ r₁ ∈ Finset.Icc 1 R_max,
        ‖∑ u ∈ Finset.Icc U₁ (min U₂ (min ⌊X / (r₁ : ℝ)⌋₊ ⌊X / (r₂ : ℝ)⌋₊)),
          CircleMethod.stdExp ((((r₁ : ℝ) ^ m - (r₂ : ℝ) ^ m) * θ) * (u : ℝ) ^ m)‖ := by
    have hexp_u : ∀ u ∈ Finset.Icc U₁ U₂, ‖g u‖ ^ 2 = ∑ r₁ ∈ Finset.Icc 1 R_max,
        ∑ r₂ ∈ Finset.Icc 1 R_max, (term u r₁ * starRingEnd ℂ (term u r₂)).re := fun u hu ↦ by
      rw [hg_eq u hu, norm_sq_eq_re_mul_conj, map_sum, Finset.sum_mul]
      simp_rw [Finset.mul_sum, Complex.re_sum]
    rw [Finset.sum_congr rfl hexp_u, Finset.sum_comm,
      (Finset.sum_congr rfl fun _ _ ↦ Finset.sum_comm).trans Finset.sum_comm, Finset.mul_sum]
    refine Finset.sum_le_sum fun r₂ hr₂ ↦ ?_
    rw [Finset.mul_sum]; refine Finset.sum_le_sum fun r₁ hr₁ ↦ ?_
    set M' : ℕ := min ⌊X / (r₁ : ℝ)⌋₊ ⌊X / (r₂ : ℝ)⌋₊
    have hpt : ∀ u : ℕ, (term u r₁ * starRingEnd ℂ (term u r₂)).re =
        if u ≤ M' then w r₁ * w r₂ *
          (CircleMethod.stdExp ((((r₁ : ℝ) ^ m - (r₂ : ℝ) ^ m) * θ) * (u : ℝ) ^ m)).re
        else 0 := fun u ↦ by
      dsimp [term, M']; simp only [Nat.le_min]
      by_cases hu1 : u ≤ ⌊X / (r₁ : ℝ)⌋₊ <;> by_cases hu2 : u ≤ ⌊X / (r₂ : ℝ)⌋₊
      · simp only [hu1, hu2, ↓reduceIte, and_self]
        rw [← RCLike.star_def, star_mul', Complex.star_def, Complex.conj_ofReal,
          ← RCLike.star_def, CircleMethod.star_stdExp]
        have hid : ((w r₁ : ℂ) * CircleMethod.stdExp (((u * r₁ : ℕ) : ℝ) ^ m * θ)) *
            ((w r₂ : ℂ) * CircleMethod.stdExp (-(((u * r₂ : ℕ) : ℝ) ^ m * θ))) =
            (((w r₁ * w r₂ : ℝ) : ℂ)) *
              CircleMethod.stdExp ((((r₁ : ℝ) ^ m - (r₂ : ℝ) ^ m) * θ) * (u : ℝ) ^ m) := by
          push_cast
          rw [show ((w r₁ : ℂ) * CircleMethod.stdExp (((u : ℝ) * (r₁ : ℝ)) ^ m * θ)) *
              ((w r₂ : ℂ) * CircleMethod.stdExp (-(((u : ℝ) * (r₂ : ℝ)) ^ m * θ))) =
              ((w r₁ : ℂ) * (w r₂ : ℂ)) * (CircleMethod.stdExp (((u : ℝ) * (r₁ : ℝ)) ^ m * θ) *
                CircleMethod.stdExp (-(((u : ℝ) * (r₂ : ℝ)) ^ m * θ))) by ring,
            ← CircleMethod.stdExp_add]
          congr 2; rw [mul_pow, mul_pow]; ring
        rw [hid, Complex.re_ofReal_mul]
      · simp [hu1, hu2]
      · simp [hu1, hu2]
      · simp [hu1, hu2]
    simp_rw [hpt, ← Finset.sum_filter]
    have hflt : (Finset.Icc U₁ U₂).filter (· ≤ M') = Finset.Icc U₁ (min U₂ M') := by
      ext u; simp only [Finset.mem_filter, Finset.mem_Icc, Nat.le_min]; tauto
    rw [hflt, ← Finset.mul_sum, ← Complex.re_sum]
    have hw_prod : w r₁ * w r₂ ≤ L ^ 2 :=
      (mul_le_mul (hw_le r₁ hr₁) (hw_le r₂ hr₂) (hw_nn r₂) (by positivity)).trans_eq (sq L).symm
    exact (mul_le_mul_of_nonneg_left (Complex.re_le_norm _)
      (mul_nonneg (hw_nn r₁) (hw_nn r₂))).trans (mul_le_mul_of_nonneg_right hw_prod (norm_nonneg _))
  refine ⟨U₁, U₂, hU₁1, hU₁U₂, hU₂_2U₁, hLA_lt_U₁, hU₂_hi, ?_⟩
  set S_dbl : ℝ := ∑ r₂ ∈ Finset.Icc 1 R_max, ∑ r₁ ∈ Finset.Icc 1 R_max,
    ‖∑ u ∈ Finset.Icc U₁ (min U₂ (min ⌊X / (r₁ : ℝ)⌋₊ ⌊X / (r₂ : ℝ)⌋₊)),
      CircleMethod.stdExp ((((r₁ : ℝ) ^ m - (r₂ : ℝ) ^ m) * θ) * (u : ℝ) ^ m)‖
  have hS_dbl_nn : 0 ≤ S_dbl :=
    Finset.sum_nonneg fun _ _ ↦ Finset.sum_nonneg fun _ _ ↦ norm_nonneg _
  have hX_lb : ((U₂ : ℝ) * (R_max : ℝ) / (2 * L ^ 14)) ^ 2 ≤ (X / L ^ 14) ^ 2 := by
    refine pow_le_pow_left₀ (by positivity) ?_ 2
    rw [div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [show (0 : ℝ) < L ^ 14 by positivity]
  have hprod_ub : (X / L ^ 14) ^ 2 ≤ (U₂ : ℝ) * L ^ 17 * S_dbl :=
    hcs.trans ((mul_le_mul hdiv_sq hg_sq_le (Finset.sum_nonneg fun _ _ ↦ sq_nonneg _)
      (by positivity)).trans_eq (by ring))
  have h2 : ((U₂ : ℝ) * (R_max : ℝ)) ^ 2 ≤ 4 * L ^ 28 * ((U₂ : ℝ) * L ^ 17 * S_dbl) := by
    have hcomb := hX_lb.trans hprod_ub
    rw [div_pow, show (2 * L ^ 14) ^ 2 = 4 * L ^ 28 by ring] at hcomb
    exact ((div_le_iff₀ (by positivity : (0 : ℝ) < 4 * L ^ 28)).mp hcomb).trans_eq (mul_comm _ _)
  have h1 : (U₂ : ℝ) * (R_max : ℝ) ^ 2 ≤ 4 * L ^ 45 * S_dbl :=
    le_of_mul_le_mul_left ((by ring : (U₂ : ℝ) * ((U₂ : ℝ) * (R_max : ℝ) ^ 2) =
      ((U₂ : ℝ) * (R_max : ℝ)) ^ 2).trans_le
      (h2.trans_eq (by ring : 4 * L ^ 28 * ((U₂ : ℝ) * L ^ 17 * S_dbl) =
        (U₂ : ℝ) * (4 * L ^ 45 * S_dbl)))) (Nat.cast_pos.mpr (hU₁1.trans hU₁U₂))
  have h4L45 : 4 * L ^ 45 ≤ L ^ 50 :=
    (mul_le_mul_of_nonneg_right h4L (by positivity)).trans_eq (by ring)
  rw [one_div_mul_eq_div, div_mul_eq_mul_div, div_le_iff₀ (by positivity)]
  calc (R_max : ℝ) ^ 2 * (U₂ : ℝ) = (U₂ : ℝ) * (R_max : ℝ) ^ 2 := by ring
    _ ≤ 4 * L ^ 45 * S_dbl := h1
    _ ≤ L ^ 50 * S_dbl := mul_le_mul_of_nonneg_right h4L45 hS_dbl_nn
    _ = S_dbl * L ^ 50 := by ring

private def typeIIExpA (m B_W : ℕ) : ℕ :=
  let K₂ := 57 * B_W + 56 * m
  let K₃ := 57 * B_W + 67
  let K₄ := (K₃ + 1) * B_W
  let K₅ := K₃ + K₄
  K₂ + 2 * K₅ + 36

private def typeIIExpOut (m B_W : ℕ) : ℕ :=
  let K₂ := 57 * B_W + 56 * m
  let K₃ := 57 * B_W + 67
  let K₄ := (K₃ + 1) * B_W
  let K₅ := K₃ + K₄
  K₄ + 3 * m + 2 * K₅ + K₂ + 57 * B_W + 26

private lemma exists_of_vaughanSumTypeII {m B_W A : ℕ}
    (hm : 1 ≤ m) (hB_W : 1 ≤ B_W) (hA_ge : typeIIExpA m B_W ≤ A)
    (hweyl : ∀ {N : ℕ} {ε θ : ℝ}, 2 ≤ N → 0 < ε → ε < 1 / 2 →
      ε * (N : ℝ) ≤ ‖∑ n ∈ intervalIcc N, CircleMethod.stdExp (θ * (n : ℝ) ^ m)‖ →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (Real.log (N : ℝ) / ε) ^ B_W ∧
        Real.distInt ((q : ℝ) * θ) ≤ (Real.log (N : ℝ) / ε) ^ B_W * ((N : ℝ) ^ m)⁻¹)
    {X ε θ L : ℝ} (hε0 : 0 < ε) (hL : 4 / 3 < L) (hlogX : Real.log X ≤ L)
    (hinv : ε⁻¹ ≤ 2 * L) (h1logX : 1 + Real.log X ≤ 3 * L) (hX_gt : L ^ (4 * A) < X)
    (hS : (ε / 4) * X ≤ ‖ArithmeticFunction.vaughanSumTypeII (L ^ A) (L ^ A) X
      (fun n ↦ CircleMethod.stdExp ((n : ℝ) ^ m * θ))‖) :
    ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ L ^ typeIIExpOut m B_W ∧
      Real.distInt (θ * (q : ℝ)) ≤ L ^ typeIIExpOut m B_W * (X ^ m)⁻¹ := by
  have hL1 : 1 ≤ L := by linarith
  have hL_gt1 : 1 < L := by linarith
  have hX_pos : 0 < X := lt_trans (by positivity) hX_gt
  obtain ⟨h2L, _, h4L, h8L, h16L, h24L, _, h32L⟩ := L_pow_const_bounds hL
  set K₁ : ℕ := 57 * B_W + 53
  set K₂ : ℕ := 57 * B_W + 56 * m
  set K₃ : ℕ := 57 * B_W + 67
  set K₄ : ℕ := (K₃ + 1) * B_W
  set K₅ : ℕ := K₃ + K₄
  have hK₄_pos : 1 ≤ K₄ := Nat.mul_pos (by omega) hB_W
  have hA_def : K₂ + 2 * K₅ + 36 ≤ A := hA_ge
  obtain ⟨U₁, U₂, hU₁1, hU₁U₂, _, hLA_lt_U₁, hU₂_hi, hS_dbl⟩ :=
    dyadic_typeII_subinterval hε0 hL hlogX hinv h1logX hX_gt hS
  have hU₂1 : 1 ≤ U₂ := hU₁1.trans hU₁U₂
  have hU₂_pos : (0 : ℝ) < U₂ := Nat.cast_pos.mpr hU₂1
  have hLA_lt_U₂ : L ^ A < (U₂ : ℝ) := hLA_lt_U₁.trans_le (by exact_mod_cast hU₁U₂)
  set R_max : ℕ := ⌊X / (U₁ : ℝ)⌋₊
  have hLA_le_XU₂ : L ^ A ≤ X / (U₂ : ℝ) :=
    (le_div_iff₀ hU₂_pos).mpr
      ((mul_comm (L ^ A) (U₂ : ℝ)).trans_le ((le_div_iff₀ (by positivity : 0 < L ^ A)).mp hU₂_hi))
  have hXU₂_le_XU₁ : X / (U₂ : ℝ) ≤ X / (U₁ : ℝ) :=
    div_le_div_of_nonneg_left hX_pos.le (Nat.cast_pos.mpr hU₁1) (by exact_mod_cast hU₁U₂)
  have hLA_ge16 : (16 : ℝ) ≤ L ^ A :=
    h16L.trans (pow_le_pow_right₀ hL1 (by omega : 10 ≤ A))
  have hRmax_ge_XU₂ : X / (2 * (U₂ : ℝ)) ≤ (R_max : ℝ) := by
    have hlt := Nat.lt_floor_add_one (X / (U₁ : ℝ))
    have hXU₂_ge16 : (16 : ℝ) ≤ X / (U₂ : ℝ) := hLA_ge16.trans hLA_le_XU₂
    have hhalf : X / (2 * (U₂ : ℝ)) ≤ X / (U₂ : ℝ) - 1 := by
      rw [show X / (2 * (U₂ : ℝ)) = (X / (U₂ : ℝ)) / 2 by ring]; linarith
    linarith
  have hRmax_ge_LA : L ^ A / 2 ≤ (R_max : ℝ) :=
    (by rw [show X / (2 * (U₂ : ℝ)) = (X / (U₂ : ℝ)) / 2 by ring]; linarith :
      L ^ A / 2 ≤ X / (2 * (U₂ : ℝ))).trans hRmax_ge_XU₂
  have hRmax2 : 2 ≤ R_max := by
    have : (2 : ℝ) ≤ R_max := by linarith
    exact_mod_cast this
  have hRmax1 : 1 ≤ R_max := by omega
  have hRmax_X : (R_max : ℝ) ≤ X :=
    (Nat.floor_le (by positivity)).trans (div_le_self hX_pos.le (by exact_mod_cast hU₁1))
  obtain ⟨r₂, _, hr₂_max⟩ := Finset.exists_max_image (Finset.Icc 1 R_max)
    (fun r₂ ↦ ∑ r₁ ∈ Finset.Icc 1 R_max,
      ‖∑ u ∈ Finset.Icc U₁ (min U₂ (min ⌊X / (r₁ : ℝ)⌋₊ ⌊X / (r₂ : ℝ)⌋₊)),
        CircleMethod.stdExp ((((r₁ : ℝ) ^ m - (r₂ : ℝ) ^ m) * θ) * (u : ℝ) ^ m)‖)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hRmax1⟩⟩
  let g₁ : ℕ → ℝ := fun r₁ ↦
    ‖∑ u ∈ Finset.Icc U₁ (min U₂ (min ⌊X / (r₁ : ℝ)⌋₊ ⌊X / (r₂ : ℝ)⌋₊)),
      CircleMethod.stdExp ((((r₁ : ℝ) ^ m - (r₂ : ℝ) ^ m) * θ) * (u : ℝ) ^ m)‖
  have hr₂_sum : (1 / L ^ 50) * (R_max : ℝ) * (U₂ : ℝ) ≤ ∑ r₁ ∈ Finset.Icc 1 R_max, g₁ r₁ := by
    have h1 : (1 / L ^ 50) * (R_max : ℝ) ^ 2 * (U₂ : ℝ) ≤
        (R_max : ℝ) * ∑ r₁ ∈ Finset.Icc 1 R_max, g₁ r₁ :=
      hS_dbl.trans ((Finset.sum_le_sum hr₂_max).trans_eq
        (by rw [Finset.sum_const, Nat.card_Icc, Nat.add_sub_cancel, nsmul_eq_mul]))
    exact le_of_mul_le_mul_left
      ((by ring : (R_max : ℝ) * ((1 / L ^ 50) * (R_max : ℝ) * (U₂ : ℝ)) =
        (1 / L ^ 50) * (R_max : ℝ) ^ 2 * (U₂ : ℝ)).trans_le h1) (Nat.cast_pos.mpr hRmax1)
  have hg₁_ub : ∀ r₁ ∈ Finset.Icc 1 R_max, g₁ r₁ ≤ (U₂ : ℝ) := fun r₁ _ ↦ by
    refine (CircleMethod.norm_sum_stdExp_le_card _ _).trans ?_
    have hcard : (Finset.Icc U₁ (min U₂ (min ⌊X / (r₁ : ℝ)⌋₊ ⌊X / (r₂ : ℝ)⌋₊))).card ≤ U₂ := by
      rw [Nat.card_Icc]
      have := min_le_left U₂ (min ⌊X / (r₁ : ℝ)⌋₊ ⌊X / (r₂ : ℝ)⌋₊)
      omega
    exact_mod_cast hcard
  set η₁ : ℝ := 1 / L ^ 53
  have h2η₁ : 2 * η₁ ≤ 1 / L ^ 50 := by
    dsimp [η₁]; rw [mul_one_div, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc 2 * L ^ 50 ≤ L ^ 3 * L ^ 50 := mul_le_mul_of_nonneg_right h2L (by positivity)
      _ = L ^ 53 := by ring
  set S₀ := (Finset.Icc 1 R_max).filter fun r₁ ↦ η₁ * (U₂ : ℝ) ≤ g₁ r₁
  have hS₀_card : η₁ * (R_max : ℝ) ≤ (S₀.card : ℝ) := by
    refine card_filter_ge_of_sum_ge hU₂_pos (by positivity)
      (by rw [Nat.card_Icc, Nat.add_sub_cancel]) hg₁_ub ?_
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2η₁ (Nat.cast_nonneg R_max)) hU₂_pos.le).trans hr₂_sum
  set Δ₁ : ℝ := L ^ K₂ * ((U₂ : ℝ) ^ m)⁻¹
  have hex_q1 : ∀ r₁ : ℕ, ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ L ^ (57 * B_W) ∧
      (r₁ ∈ S₀ → Real.distInt ((q : ℝ) * (((r₁ : ℝ) ^ m - (r₂ : ℝ) ^ m) * θ)) ≤ Δ₁) := by
    intro r₁
    by_cases hr₁ : r₁ ∈ S₀
    · have hη₁_sum : η₁ * (U₂ : ℝ) ≤ g₁ r₁ := (Finset.mem_filter.mp hr₁).2
      have hη₁_lt : η₁ < 1 / 2 := by
        dsimp [η₁]; rw [div_lt_div_iff₀ (by positivity) zero_lt_two, one_mul, one_mul]
        exact h2L.trans_lt (pow_lt_pow_right₀ hL_gt1 (by norm_num))
      have hη₁_U₂ : 4 ≤ η₁ * (U₂ : ℝ) := by
        dsimp [η₁]; rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
        calc 4 * L ^ 53 ≤ L ^ 5 * L ^ 53 := mul_le_mul_of_nonneg_right h4L (by positivity)
          _ = L ^ 58 := by ring
          _ ≤ L ^ A := pow_le_pow_right₀ hL1 (by omega)
          _ ≤ (U₂ : ℝ) := hLA_lt_U₂.le
      obtain ⟨q, hq1, hq_le, hq_dist⟩ := exists_nat_approx_of_Icc_weylSum hweyl hU₁1
        (min_le_left U₂ _) (by positivity) hη₁_lt hη₁_U₂ hη₁_sum
      have hU₂_X : (U₂ : ℝ) ≤ X := hU₂_hi.trans (div_le_self hX_pos.le (one_le_pow₀ hL1))
      have hlogU₂ : Real.log (U₂ : ℝ) ≤ L := (Real.log_le_log hU₂_pos hU₂_X).trans hlogX
      have hrat1 : 2 * Real.log (U₂ : ℝ) / η₁ ≤ L ^ 57 := by
        rw [show 2 * Real.log (U₂ : ℝ) / η₁ = 2 * Real.log (U₂ : ℝ) * L ^ 53 by
          dsimp [η₁]; field_simp [show L ≠ 0 by positivity]]
        calc 2 * Real.log (U₂ : ℝ) * L ^ 53 ≤ L ^ 3 * L * L ^ 53 :=
              mul_le_mul_of_nonneg_right
                (mul_le_mul h2L hlogU₂ (Real.log_nonneg (by exact_mod_cast hU₂1)) (by positivity))
                (by positivity)
          _ = L ^ 57 := by ring
      have hrat2 : 2 / η₁ ≤ L ^ 56 := by
        rw [show 2 / η₁ = 2 * L ^ 53 by dsimp [η₁]; field_simp [show L ≠ 0 by positivity]]
        exact (mul_le_mul_of_nonneg_right h2L (by positivity)).trans_eq (by ring)
      have hp1 : (2 * Real.log (U₂ : ℝ) / η₁) ^ B_W ≤ L ^ (57 * B_W) :=
        (pow_le_pow_left₀ (div_nonneg (mul_nonneg zero_le_two
          (Real.log_nonneg (by exact_mod_cast hU₂1))) (by positivity)) hrat1 B_W).trans_eq
          (pow_mul L 57 B_W).symm
      have hp2 : (2 / η₁) ^ m ≤ L ^ (56 * m) :=
        (pow_le_pow_left₀ (by positivity) hrat2 m).trans_eq (pow_mul L 56 m).symm
      refine ⟨q, hq1, hq_le.trans hp1, fun _ ↦ hq_dist.trans ?_⟩
      calc (2 * Real.log (U₂ : ℝ) / η₁) ^ B_W * (2 / η₁) ^ m * ((U₂ : ℝ) ^ m)⁻¹
          ≤ L ^ (57 * B_W) * L ^ (56 * m) * ((U₂ : ℝ) ^ m)⁻¹ :=
            mul_le_mul_of_nonneg_right
              (mul_le_mul hp1 hp2 (by positivity) (by positivity)) (by positivity)
        _ = Δ₁ := by dsimp [Δ₁, K₂]; rw [← pow_add]
    · exact ⟨1, le_rfl, by exact_mod_cast one_le_pow₀ hL1, fun hmem ↦ absurd hmem hr₁⟩
  let q_fn : ℕ → ℕ := fun r₁ ↦ (hex_q1 r₁).choose
  set Q₁_nat : ℕ := ⌊L ^ (57 * B_W)⌋₊
  have hQ₁_pos : 1 ≤ Q₁_nat := Nat.floor_pos.mpr (one_le_pow₀ hL1)
  obtain ⟨q₁, hq₁_mem, hq₁_fiber⟩ := exists_fiber_card_ge (s := S₀) (t := Finset.Icc 1 Q₁_nat)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hQ₁_pos⟩⟩ q_fn fun r₁ _ ↦ Finset.mem_Icc.mpr
      ⟨(hex_q1 r₁).choose_spec.1, Nat.le_floor (hex_q1 r₁).choose_spec.2.1⟩
  have hq₁1 : 1 ≤ q₁ := (Finset.mem_Icc.mp hq₁_mem).1
  have hq₁_le : (q₁ : ℝ) ≤ L ^ (57 * B_W) :=
    (by exact_mod_cast (Finset.mem_Icc.mp hq₁_mem).2 : (q₁ : ℝ) ≤ Q₁_nat).trans
      (Nat.floor_le (by positivity))
  set S₁ := S₀.filter fun r₁ ↦ q_fn r₁ = q₁
  set δ₁ : ℝ := 1 / L ^ K₁
  have hS₁_card : δ₁ * (R_max : ℝ) ≤ (S₁.card : ℝ) := by
    have hcard_Q₁ : ((Finset.Icc 1 Q₁_nat).card : ℝ) ≤ L ^ (57 * B_W) := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le (by positivity)
    refine (?_ : δ₁ * (R_max : ℝ) ≤ (S₀.card : ℝ) / ((Finset.Icc 1 Q₁_nat).card : ℝ)).trans
      hq₁_fiber
    have h1 := div_le_div_of_nonneg_left
      (mul_nonneg (by positivity : 0 ≤ η₁) (Nat.cast_nonneg R_max))
      (Nat.cast_pos.mpr (by rw [Nat.card_Icc, Nat.add_sub_cancel]; exact hQ₁_pos)) hcard_Q₁
    have h2 := div_le_div_of_nonneg_right hS₀_card
      (Nat.cast_nonneg (Finset.Icc 1 Q₁_nat).card)
    refine (?_ : δ₁ * (R_max : ℝ) ≤ η₁ * (R_max : ℝ) / L ^ (57 * B_W)).trans (h1.trans h2)
    dsimp [δ₁, η₁, K₁]
    rw [show (1 / L ^ 53) * (R_max : ℝ) / L ^ (57 * B_W) =
      (1 / (L ^ (57 * B_W) * L ^ 53)) * (R_max : ℝ) by ring, ← pow_add]
  set α₁ : ℝ := (q₁ : ℝ) * θ
  set β₀ : ℝ := (q₁ : ℝ) * θ * (r₂ : ℝ) ^ m
  have hS₁_sub : S₁ ⊆ Finset.Icc 1 R_max :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  have hS₁_dist : ∀ r ∈ S₁, Real.distInt (α₁ * (r : ℝ) ^ m - β₀) ≤ Δ₁ := fun r hr ↦ by
    obtain ⟨hr_S₀, hr_q⟩ := Finset.mem_filter.mp hr
    have hd := (hex_q1 r).choose_spec.2.2 hr_S₀
    change q_fn r = q₁ at hr_q
    rw [show α₁ * (r : ℝ) ^ m - β₀ = (q₁ : ℝ) * (((r : ℝ) ^ m - (r₂ : ℝ) ^ m) * θ) by
      dsimp [α₁, β₀]; ring, ← hr_q]
    exact hd
  set M_real : ℝ := (U₂ : ℝ) ^ m / L ^ (K₂ + 10)
  set M : ℕ := ⌊M_real⌋₊
  have hU₂m_gt : L ^ A < (U₂ : ℝ) ^ m :=
    hLA_lt_U₂.trans_le ((pow_one (U₂ : ℝ)).symm.trans_le
      (pow_le_pow_right₀ (by exact_mod_cast hU₂1) hm))
  have hM_real_gt : L ^ (A - (K₂ + 10)) ≤ M_real := by
    dsimp [M_real]; rw [le_div_iff₀ (by positivity), ← pow_add,
      Nat.sub_add_cancel (by omega : K₂ + 10 ≤ A)]
    exact hU₂m_gt.le
  have hM_real_ge4 : 4 ≤ M_real :=
    (h4L.trans (pow_le_pow_right₀ hL1 (by omega : 5 ≤ A - (K₂ + 10)))).trans hM_real_gt
  have hM1 : 1 ≤ M := Nat.floor_pos.mpr (by linarith)
  have hM_ge_half : M_real / 2 ≤ (M : ℝ) := by
    have := Nat.lt_floor_add_one M_real; linarith
  have hM_lb : (U₂ : ℝ) ^ m / L ^ (K₂ + 13) ≤ (M : ℝ) := by
    refine (?_ : (U₂ : ℝ) ^ m / L ^ (K₂ + 13) ≤ M_real / 2).trans hM_ge_half
    dsimp [M_real]
    rw [div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h1 : L ^ (K₂ + 10) * 2 ≤ L ^ (K₂ + 13) := by
      calc L ^ (K₂ + 10) * 2 ≤ L ^ (K₂ + 10) * L ^ 3 :=
            mul_le_mul_of_nonneg_left h2L (by positivity)
        _ = L ^ (K₂ + 13) := by rw [← pow_add]
    exact mul_le_mul_of_nonneg_left h1 (by positivity)
  have hM_LA : L ^ (A - (K₂ + 13)) ≤ (M : ℝ) := by
    refine (?_ : L ^ (A - (K₂ + 13)) ≤ (U₂ : ℝ) ^ m / L ^ (K₂ + 13)).trans hM_lb
    rw [le_div_iff₀ (by positivity), ← pow_add, Nat.sub_add_cancel (by omega : K₂ + 13 ≤ A)]
    exact hU₂m_gt.le
  have hMΔ₁ : (M : ℝ) * Δ₁ ≤ 1 / 16 := by
    have h1 : (M : ℝ) * Δ₁ ≤ 1 / L ^ 10 := by
      dsimp [Δ₁]
      refine (mul_le_mul_of_nonneg_right (Nat.floor_le (by positivity) : (M : ℝ) ≤ M_real)
        (by positivity)).trans_eq ?_
      dsimp [M_real]
      have hU_ne : (U₂ : ℝ) ^ m ≠ 0 := by positivity
      have hL_ne : L ≠ 0 := by positivity
      rw [pow_add L K₂ 10]; field_simp [hU_ne, hL_ne]
    exact h1.trans (one_div_le_one_div_of_le (by norm_num) h16L)
  have hδ₁M : 8 ≤ δ₁ * (M : ℝ) := by
    dsimp [δ₁]; rw [one_div_mul_eq_div, le_div_iff₀ (by positivity)]
    refine (?_ : 8 * L ^ K₁ ≤ L ^ (A - (K₂ + 13))).trans hM_LA
    calc 8 * L ^ K₁ ≤ L ^ 8 * L ^ K₁ := mul_le_mul_of_nonneg_right h8L (by positivity)
      _ = L ^ (8 + K₁) := (pow_add L 8 K₁).symm
      _ ≤ L ^ (A - (K₂ + 13)) := pow_le_pow_right₀ hL1 (by omega)
  have hfej := fejer_sum_weyl_lower hM1 hMΔ₁ hδ₁M hS₁_sub hS₁_card hS₁_dist
  set η₂ : ℝ := 1 / L ^ K₃
  have h2η₂ : 2 * η₂ ≤ δ₁ / 16 := by
    dsimp [η₂, δ₁]; rw [mul_one_div, div_div, div_le_div_iff₀ (by positivity) (by positivity)]
    have h32_14 : (32 : ℝ) ≤ L ^ 14 :=
      h32L.trans (pow_le_pow_right₀ hL1 (by norm_num : 13 ≤ 14))
    calc 2 * (L ^ K₁ * 16) = 32 * L ^ K₁ := by ring
      _ ≤ L ^ 14 * L ^ K₁ := mul_le_mul_of_nonneg_right h32_14 (by positivity)
      _ = 1 * L ^ K₃ := by dsimp [K₃, K₁]; rw [← pow_add, one_mul]; congr 1; omega
  let g₂ : ℕ → ℝ := fun h ↦
    ‖∑ r ∈ Finset.Icc 1 R_max, CircleMethod.stdExp (((h : ℝ) * α₁) * (r : ℝ) ^ m)‖
  have hg₂_ub : ∀ h ∈ Finset.Icc 1 M, g₂ h ≤ (R_max : ℝ) := fun h _ ↦
    (CircleMethod.norm_sum_stdExp_le_card _ _).trans_eq
      (by rw [Nat.card_Icc, Nat.add_sub_cancel])
  set H₀ := (Finset.Icc 1 M).filter fun h ↦ η₂ * (R_max : ℝ) ≤ g₂ h
  have hH₀_card : η₂ * (M : ℝ) ≤ (H₀.card : ℝ) := by
    refine card_filter_ge_of_sum_ge (Nat.cast_pos.mpr hRmax1) (by positivity)
      (by rw [Nat.card_Icc, Nat.add_sub_cancel]) hg₂_ub ?_
    exact (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right h2η₂ (Nat.cast_nonneg M)) (Nat.cast_nonneg R_max)).trans hfej
  set Δ_H : ℝ := L ^ K₄ * ((R_max : ℝ) ^ m)⁻¹
  have hex_q' : ∀ h : ℕ, ∃ q' : ℕ, 1 ≤ q' ∧ (q' : ℝ) ≤ L ^ K₄ ∧
      (h ∈ H₀ → Real.distInt ((h : ℝ) * ((q' : ℝ) * α₁)) ≤ Δ_H) := by
    intro h
    by_cases hh : h ∈ H₀
    · have hh_sum : η₂ * (R_max : ℝ) ≤
          ‖∑ r ∈ intervalIcc R_max, CircleMethod.stdExp (((h : ℝ) * α₁) * (r : ℝ) ^ m)‖ := by
        rw [intervalIcc_def]; exact (Finset.mem_filter.mp hh).2
      have hη₂_lt : η₂ < 1 / 2 := by
        dsimp [η₂]; rw [div_lt_div_iff₀ (by positivity) zero_lt_two, one_mul, one_mul]
        exact h2L.trans_lt (pow_lt_pow_right₀ hL_gt1 (by omega : 3 < K₃))
      obtain ⟨q', hq'1, hq'_le, hq'_dist⟩ := hweyl hRmax2 (by positivity) hη₂_lt hh_sum
      have hlogR : Real.log (R_max : ℝ) ≤ L :=
        (Real.log_le_log (Nat.cast_pos.mpr hRmax1) hRmax_X).trans hlogX
      have hrat : Real.log (R_max : ℝ) / η₂ ≤ L ^ (K₃ + 1) := by
        rw [show Real.log (R_max : ℝ) / η₂ = Real.log (R_max : ℝ) * L ^ K₃ by
          dsimp [η₂]; field_simp [show L ≠ 0 by positivity]]
        exact (mul_le_mul_of_nonneg_right hlogR (by positivity)).trans_eq
          (pow_succ' L K₃).symm
      have hp : (Real.log (R_max : ℝ) / η₂) ^ B_W ≤ L ^ K₄ :=
        (pow_le_pow_left₀ (div_nonneg (Real.log_nonneg (by exact_mod_cast hRmax1))
          (by positivity)) hrat B_W).trans_eq (pow_mul L (K₃ + 1) B_W).symm
      refine ⟨q', hq'1, hq'_le.trans hp, fun _ ↦ ?_⟩
      rw [show (h : ℝ) * ((q' : ℝ) * α₁) = (q' : ℝ) * ((h : ℝ) * α₁) by ring]
      exact hq'_dist.trans (mul_le_mul_of_nonneg_right hp (by positivity))
    · exact ⟨1, le_rfl, by exact_mod_cast one_le_pow₀ hL1, fun hmem ↦ absurd hmem hh⟩
  let q'_fn : ℕ → ℕ := fun h ↦ (hex_q' h).choose
  set Q'_nat : ℕ := ⌊L ^ K₄⌋₊
  have hQ'_pos : 1 ≤ Q'_nat := Nat.floor_pos.mpr (one_le_pow₀ hL1)
  obtain ⟨q', hq'_mem, hq'_fiber⟩ := exists_fiber_card_ge (s := H₀) (t := Finset.Icc 1 Q'_nat)
    ⟨1, Finset.mem_Icc.mpr ⟨le_rfl, hQ'_pos⟩⟩ q'_fn fun h _ ↦ Finset.mem_Icc.mpr
      ⟨(hex_q' h).choose_spec.1, Nat.le_floor (hex_q' h).choose_spec.2.1⟩
  have hq'1 : 1 ≤ q' := (Finset.mem_Icc.mp hq'_mem).1
  have hq'_le : (q' : ℝ) ≤ L ^ K₄ :=
    (by exact_mod_cast (Finset.mem_Icc.mp hq'_mem).2 : (q' : ℝ) ≤ Q'_nat).trans
      (Nat.floor_le (by positivity))
  set H₁ := H₀.filter fun h ↦ q'_fn h = q'
  set η_H : ℝ := 1 / L ^ K₅
  have hH₁_card : η_H * (M : ℝ) ≤ (H₁.card : ℝ) := by
    have hcard_Q' : ((Finset.Icc 1 Q'_nat).card : ℝ) ≤ L ^ K₄ := by
      rw [Nat.card_Icc, Nat.add_sub_cancel]; exact Nat.floor_le (by positivity)
    have h1 := div_le_div_of_nonneg_left
      (mul_nonneg (by positivity : 0 ≤ η₂) (Nat.cast_nonneg M))
      (Nat.cast_pos.mpr (by rw [Nat.card_Icc, Nat.add_sub_cancel]; exact hQ'_pos)) hcard_Q'
    have h2 := div_le_div_of_nonneg_right hH₀_card
      (Nat.cast_nonneg (Finset.Icc 1 Q'_nat).card)
    refine (?_ : η_H * (M : ℝ) ≤ η₂ * (M : ℝ) / L ^ K₄).trans ((h1.trans h2).trans hq'_fiber)
    dsimp [η_H, η₂, K₅]
    rw [show (1 / L ^ K₃) * (M : ℝ) / L ^ K₄ = (1 / (L ^ K₃ * L ^ K₄)) * (M : ℝ) by ring,
      ← pow_add]
  have hH₁_sub : H₁ ⊆ Finset.Icc 1 M :=
    (Finset.filter_subset _ _).trans (Finset.filter_subset _ _)
  set γ : ℝ := (q' : ℝ) * α₁
  have hH₁_dist : ∀ h ∈ H₁, Real.distInt ((h : ℝ) * γ) ≤ Δ_H := fun h hh ↦ by
    obtain ⟨hh_H₀, hh_q⟩ := Finset.mem_filter.mp hh
    change q'_fn h = q' at hh_q
    dsimp [γ]; rw [← hh_q]; exact (hex_q' h).choose_spec.2.2 hh_H₀
  have hη_H1 : η_H ≤ 1 := div_le_one_of_le₀ (one_le_pow₀ hL1) (by positivity)
  have hΔ_H_small : Δ_H ≤ η_H / 24 := by
    have hRm_lb : L ^ (A - 3) ≤ (R_max : ℝ) ^ m := by
      have h1 : L ^ (A - 3) ≤ (R_max : ℝ) := by
        refine (?_ : L ^ (A - 3) ≤ L ^ A / 2).trans hRmax_ge_LA
        rw [le_div_iff₀ zero_lt_two]
        calc L ^ (A - 3) * 2 ≤ L ^ (A - 3) * L ^ 3 :=
              mul_le_mul_of_nonneg_left h2L (by positivity)
          _ = L ^ A := by rw [← pow_add, Nat.sub_add_cancel (by omega)]
      exact h1.trans ((pow_one (R_max : ℝ)).symm.trans_le
        (pow_le_pow_right₀ (by exact_mod_cast hRmax1) hm))
    dsimp [Δ_H, η_H]
    rw [div_div, ← div_eq_mul_inv, div_le_div_iff₀ (by positivity) (by positivity), one_mul]
    calc L ^ K₄ * (L ^ K₅ * 24)
        ≤ L ^ K₄ * (L ^ K₅ * L ^ 12) :=
          mul_le_mul_of_nonneg_left
            (mul_le_mul_of_nonneg_left h24L (by positivity)) (by positivity)
      _ = L ^ (K₄ + K₅ + 12) := by rw [← pow_add, ← pow_add]; congr 1
      _ ≤ L ^ (A - 3) := pow_le_pow_right₀ hL1 (by omega)
      _ ≤ (R_max : ℝ) ^ m := hRm_lb
  have hη_H_M : 24 ≤ η_H ^ 2 * (M : ℝ) := by
    dsimp [η_H]; rw [div_pow, one_pow, one_div_mul_eq_div, le_div_iff₀ (by positivity), ← pow_mul]
    refine (?_ : 24 * L ^ (K₅ * 2) ≤ L ^ (A - (K₂ + 13))).trans hM_LA
    calc 24 * L ^ (K₅ * 2) ≤ L ^ 12 * L ^ (K₅ * 2) :=
          mul_le_mul_of_nonneg_right h24L (by positivity)
      _ = L ^ (12 + K₅ * 2) := (pow_add L 12 (K₅ * 2)).symm
      _ ≤ L ^ (A - (K₂ + 13)) := pow_le_pow_right₀ hL1 (by omega)
  obtain ⟨q₂, hq₂1, hq₂_le, hq₂_dist⟩ := exists_nat_approx_of_dense_linear_distInt hM1
    (by positivity) hη_H1 (by positivity) hΔ_H_small hη_H_M hH₁_sub hH₁_card hH₁_dist
  set q : ℕ := q₂ * q' * q₁
  have hq1 : 1 ≤ q := Nat.mul_pos (Nat.mul_pos hq₂1 hq'1) hq₁1
  have hq₂_pow : (q₂ : ℝ) ≤ L ^ (K₅ + 8) := by
    refine hq₂_le.trans ?_
    rw [show 8 / η_H = 8 * L ^ K₅ by dsimp [η_H]; field_simp [show L ≠ 0 by positivity]]
    exact (mul_le_mul_of_nonneg_right h8L (by positivity)).trans_eq
      (by rw [← pow_add, add_comm])
  have htypeII_eq : typeIIExpOut m B_W = K₄ + 3 * m + 2 * K₅ + K₂ + 57 * B_W + 26 := rfl
  have hq_bound : (q : ℝ) ≤ L ^ typeIIExpOut m B_W := by
    dsimp [q]; push_cast
    calc (q₂ : ℝ) * (q' : ℝ) * (q₁ : ℝ)
        ≤ L ^ (K₅ + 8) * L ^ K₄ * L ^ (57 * B_W) :=
          mul_le_mul (mul_le_mul hq₂_pow hq'_le (by positivity) (by positivity))
            hq₁_le (by positivity) (by positivity)
      _ = L ^ (K₅ + 8 + K₄ + 57 * B_W) := by rw [← pow_add, ← pow_add]
      _ ≤ L ^ typeIIExpOut m B_W :=
          pow_le_pow_right₀ hL1 (by rw [htypeII_eq]; omega)
  have hRmax_inv_m : ((R_max : ℝ) ^ m)⁻¹ ≤ L ^ (3 * m) * (U₂ : ℝ) ^ m * (X ^ m)⁻¹ := by
    have hX_le : X ≤ 2 * (U₂ : ℝ) * (R_max : ℝ) := by
      rw [div_le_iff₀ (by positivity)] at hRmax_ge_XU₂; linarith
    have hXm : X ^ m ≤ (2 : ℝ) ^ m * (U₂ : ℝ) ^ m * (R_max : ℝ) ^ m :=
      (pow_le_pow_left₀ hX_pos.le hX_le m).trans_eq (by rw [mul_pow, mul_pow])
    have h2m : (2 : ℝ) ^ m ≤ L ^ (3 * m) :=
      (pow_le_pow_left₀ zero_le_two h2L m).trans_eq (pow_mul L 3 m).symm
    rw [inv_le_iff_one_le_mul₀ (by positivity)]
    calc (1 : ℝ) = X ^ m * (X ^ m)⁻¹ := (mul_inv_cancel₀ (by positivity)).symm
      _ ≤ ((2 : ℝ) ^ m * (U₂ : ℝ) ^ m * (R_max : ℝ) ^ m) * (X ^ m)⁻¹ :=
          mul_le_mul_of_nonneg_right hXm (by positivity)
      _ ≤ (L ^ (3 * m) * (U₂ : ℝ) ^ m * (R_max : ℝ) ^ m) * (X ^ m)⁻¹ :=
          mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right
              (mul_le_mul_of_nonneg_right h2m (by positivity)) (by positivity))
            (by positivity)
      _ = L ^ (3 * m) * (U₂ : ℝ) ^ m * (X ^ m)⁻¹ * (R_max : ℝ) ^ m := by ring
  refine ⟨q, hq1, hq_bound, ?_⟩
  rw [show θ * (q : ℝ) = (q₂ : ℝ) * γ by dsimp [q, γ, α₁]; push_cast; ring]
  refine hq₂_dist.trans ?_
  have hnum : 32 * Δ_H ≤ L ^ (13 + K₄ + 3 * m) * (U₂ : ℝ) ^ m * (X ^ m)⁻¹ := by
    dsimp [Δ_H]
    calc 32 * (L ^ K₄ * ((R_max : ℝ) ^ m)⁻¹)
        ≤ L ^ 13 * (L ^ K₄ * (L ^ (3 * m) * (U₂ : ℝ) ^ m * (X ^ m)⁻¹)) :=
          mul_le_mul h32L (mul_le_mul_of_nonneg_left hRmax_inv_m (by positivity))
            (by positivity) (by positivity)
      _ = (L ^ 13 * L ^ K₄ * L ^ (3 * m)) * (U₂ : ℝ) ^ m * (X ^ m)⁻¹ := by ring
      _ = L ^ (13 + K₄ + 3 * m) * (U₂ : ℝ) ^ m * (X ^ m)⁻¹ := by rw [← pow_add, ← pow_add]
  have hden : (U₂ : ℝ) ^ m / L ^ (2 * K₅ + K₂ + 13) ≤ η_H ^ 2 * (M : ℝ) := by
    refine (?_ : (U₂ : ℝ) ^ m / L ^ (2 * K₅ + K₂ + 13) ≤
      η_H ^ 2 * ((U₂ : ℝ) ^ m / L ^ (K₂ + 13))).trans
      (mul_le_mul_of_nonneg_left hM_lb (by positivity))
    refine le_of_eq ?_
    dsimp [η_H]
    rw [div_pow, one_pow, ← pow_mul, mul_comm K₅ 2,
      show 2 * K₅ + K₂ + 13 = 2 * K₅ + (K₂ + 13) by omega,
      pow_add L (2 * K₅) (K₂ + 13), div_mul_eq_div_div_swap]
    ring
  have hquot := div_le_div₀ (by positivity) hnum (by positivity) hden
  refine hquot.trans ?_
  have hcancel : L ^ (13 + K₄ + 3 * m) * (U₂ : ℝ) ^ m * (X ^ m)⁻¹ /
      ((U₂ : ℝ) ^ m / L ^ (2 * K₅ + K₂ + 13)) =
      L ^ (K₄ + 3 * m + 2 * K₅ + K₂ + 26) * (X ^ m)⁻¹ := by
    have hU_ne : (U₂ : ℝ) ^ m ≠ 0 := by positivity
    rw [div_div_eq_mul_div,
      show L ^ (13 + K₄ + 3 * m) * (U₂ : ℝ) ^ m * (X ^ m)⁻¹ * L ^ (2 * K₅ + K₂ + 13) /
          (U₂ : ℝ) ^ m =
        (L ^ (13 + K₄ + 3 * m) * L ^ (2 * K₅ + K₂ + 13)) * (X ^ m)⁻¹ *
          ((U₂ : ℝ) ^ m / (U₂ : ℝ) ^ m) by ring,
      div_self hU_ne, mul_one, ← pow_add]
    congr 2; omega
  rw [hcancel]
  exact mul_le_mul_of_nonneg_right
    (pow_le_pow_right₀ hL1 (by rw [htypeII_eq]; omega)) (by positivity)

/-- Log-power Weyl rational-approximation estimate for von Mangoldt monomial exponential sums:
for every $m \ge 1$, there exists $C \ge 1$ such that if $X \ge 2$, $0 < \varepsilon < 1/2$, and
$\bigl|\sum_{1 \le n \le X} \Lambda(n) e(n^m \theta)\bigr| \ge \varepsilon X$, then there exists
$1 \le q \le (\log X / \varepsilon)^C$ satisfying
$\|\theta q\|_{\mathbb{R}/\mathbb{Z}} \le (\log X / \varepsilon)^C X^{-m}$. -/
theorem exists_nat_approx_withLogs_vonMangoldt_pow (m : ℕ) (hm : 1 ≤ m) :
    ∃ C ≥ (1 : ℝ), ∀ {X ε θ : ℝ}, 2 ≤ X → 0 < ε → ε < 1 / 2 →
      ε * X ≤ ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊,
        (ArithmeticFunction.vonMangoldt n : ℂ) *
          CircleMethod.stdExp ((n : ℝ) ^ m * θ)‖ →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (Real.log X / ε) ^ C ∧
        Real.distInt (θ * (q : ℝ)) ≤ (Real.log X / ε) ^ C * (X ^ m)⁻¹ := by
  obtain ⟨C_W, hC_W1, hweyl_raw⟩ := exists_nat_approx_of_weylSum m hm
  set B_W : ℕ := ⌈C_W⌉₊
  have hB_W1 : 1 ≤ B_W := Nat.le_ceil C_W |> fun h ↦ by exact_mod_cast hC_W1.trans h
  have hweyl : ∀ {N : ℕ} {ε θ : ℝ}, 2 ≤ N → 0 < ε → ε < 1 / 2 →
      ε * (N : ℝ) ≤ ‖∑ n ∈ intervalIcc N, CircleMethod.stdExp (θ * (n : ℝ) ^ m)‖ →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (Real.log (N : ℝ) / ε) ^ B_W ∧
        Real.distInt ((q : ℝ) * θ) ≤ (Real.log (N : ℝ) / ε) ^ B_W * ((N : ℝ) ^ m)⁻¹ := by
    intro N ε θ hN hε0 hε hsum
    obtain ⟨q, hq1, hq_le, hq_dist⟩ := hweyl_raw hN hε0 hε hsum
    have hLN_gt : 1 ≤ Real.log (N : ℝ) / ε := by
      have := (log_div_eps_real_bounds (X := (N : ℝ)) (by exact_mod_cast hN) hε0 hε).1
      linarith
    have hp : (Real.log (N : ℝ) / ε) ^ C_W ≤ (Real.log (N : ℝ) / ε) ^ B_W :=
      (Real.rpow_le_rpow_of_exponent_le hLN_gt (Nat.le_ceil C_W)).trans_eq
        (Real.rpow_natCast _ B_W)
    rw [Real.rpow_neg (Nat.cast_nonneg N), Real.rpow_natCast] at hq_dist
    exact ⟨q, hq1, hq_le.trans hp,
      hq_dist.trans (mul_le_mul_of_nonneg_right hp (by positivity))⟩
  set A : ℕ := typeIIExpA m B_W
  have hA36 : 36 ≤ A := by dsimp [A, typeIIExpA]; omega
  set B_tot : ℕ :=
    max (max (4 * m * A + 1) (20 * B_W + 2 * m * A + 22 * m)) (typeIIExpOut m B_W)
  have hB_tot1 : 1 ≤ B_tot := le_trans (by omega : 1 ≤ 4 * m * A + 1)
    (le_max_of_le_left (le_max_left _ _))
  refine ⟨(B_tot : ℝ), by exact_mod_cast hB_tot1, fun {X ε θ} hX hε0 hε hsum ↦ ?_⟩
  set L : ℝ := Real.log X / ε
  obtain ⟨hL_gt, hlogX, hinv, h1logX⟩ := log_div_eps_real_bounds hX hε0 hε
  have hL1 : 1 ≤ L := by linarith
  rw [Real.rpow_natCast L B_tot]
  rcases le_or_gt X (L ^ (4 * A)) with hX_small | hX_gt
  · refine ⟨1, le_rfl, by exact_mod_cast one_le_pow₀ hL1, ?_⟩
    rw [Nat.cast_one, mul_one]
    have hXm : X ^ m ≤ L ^ (4 * m * A) :=
      (pow_le_pow_left₀ (by linarith) hX_small m).trans_eq
        (by rw [← pow_mul]; congr 1; ring)
    have hLB : L ^ (4 * m * A) ≤ L ^ B_tot :=
      pow_le_pow_right₀ hL1
        (le_trans (by omega : 4 * m * A ≤ 4 * m * A + 1) (le_max_of_le_left (le_max_left _ _)))
    refine (Real.distInt_le_half θ).trans ((by norm_num : (1 / 2 : ℝ) ≤ 1).trans ?_)
    rw [le_mul_inv_iff₀ (by positivity)]
    simpa using hXm.trans hLB
  · let f : ℕ → ℂ := fun n ↦ CircleMethod.stdExp ((n : ℝ) ^ m * θ)
    have hv := ArithmeticFunction.sum_Icc_vonMangoldt_mul_eq_vaughan
      (U := L ^ A) (V := L ^ A) (N := X) (one_le_pow₀ hL1) (one_le_pow₀ hL1) (by linarith) f
    have htri : ‖∑ n ∈ Finset.Icc 1 ⌊X⌋₊, (ArithmeticFunction.vonMangoldt n : ℂ) * f n‖ ≤
        ‖ArithmeticFunction.vaughanSumZero (L ^ A) X f‖ +
          ‖ArithmeticFunction.vaughanSumTypeIOne (L ^ A) (L ^ A) X f‖ +
          ‖ArithmeticFunction.vaughanSumTypeITwo (L ^ A) X f‖ +
          ‖ArithmeticFunction.vaughanSumTypeII (L ^ A) (L ^ A) X f‖ := by
      rw [hv]
      exact ((norm_add_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
        (add_le_add (add_le_add (norm_sub_le _ _) le_rfl) le_rfl)
    have hS0 := norm_vaughanSumZero_lt f (fun _ ↦ CircleMethod.norm_stdExp _) (by omega)
      hε0 hL_gt hlogX hinv hX_gt
    have hcases : (ε / 4) * X ≤ ‖ArithmeticFunction.vaughanSumTypeIOne (L ^ A) (L ^ A) X f‖ ∨
        (ε / 4) * X ≤ ‖ArithmeticFunction.vaughanSumTypeITwo (L ^ A) X f‖ ∨
        (ε / 4) * X ≤ ‖ArithmeticFunction.vaughanSumTypeII (L ^ A) (L ^ A) X f‖ := by
      by_contra! hlt
      linarith [hsum.trans htri, hlt.1, hlt.2.1, hlt.2.2]
    rcases hcases with hI1 | hI2 | hII
    · obtain ⟨q, hq1, hq_le, hq_dist⟩ := exists_of_vaughanSumTypeIOne hA36 hweyl
        hε0 hL_gt hlogX hinv h1logX hX_gt hI1
      have h1 : 20 * B_W + 2 * m * A ≤ B_tot :=
        le_trans (by omega) (le_max_of_le_left (le_max_right _ _))
      have h2 : 20 * B_W + 2 * m * A + 22 * m ≤ B_tot :=
        le_max_of_le_left (le_max_right _ _)
      exact ⟨q, hq1, hq_le.trans (pow_le_pow_right₀ hL1 h1),
        hq_dist.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 h2) (by positivity))⟩
    · obtain ⟨q, hq1, hq_le, hq_dist⟩ := exists_of_vaughanSumTypeITwo hA36 hweyl
        hε0 hL_gt hlogX hinv h1logX hX_gt hI2
      have h1 : 20 * B_W + 2 * m * A ≤ B_tot :=
        le_trans (by omega) (le_max_of_le_left (le_max_right _ _))
      have h2 : 20 * B_W + 2 * m * A + 22 * m ≤ B_tot :=
        le_max_of_le_left (le_max_right _ _)
      exact ⟨q, hq1, hq_le.trans (pow_le_pow_right₀ hL1 h1),
        hq_dist.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 h2) (by positivity))⟩
    · obtain ⟨q, hq1, hq_le, hq_dist⟩ := exists_of_vaughanSumTypeII hm hB_W1 le_rfl hweyl
        hε0 hL_gt hlogX hinv h1logX hX_gt hII
      have h1 : typeIIExpOut m B_W ≤ B_tot := le_max_right _ _
      exact ⟨q, hq1, hq_le.trans (pow_le_pow_right₀ hL1 h1),
        hq_dist.trans (mul_le_mul_of_nonneg_right (pow_le_pow_right₀ hL1 h1) (by positivity))⟩

end Papers.arxiv_2511_09365
