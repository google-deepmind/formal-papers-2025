module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Simon Kristensen, Mathias Løkkegaard
   Laursen, "Infinite products with algebraic numbers", arXiv:2502.03154,
   https://arxiv.org/abs/2502.03154v1. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.SpecialFunctions.Log.Base
public import Papers.arxiv_2502_03154.Defs

import Mathlib.Analysis.Calculus.MeanValue
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Analysis.SpecialFunctions.Pow.Deriv
import Mathlib.Analysis.SpecificLimits.Basic
import Papers.arxiv_2502_03154.SeriesAux

/-!
# Auxiliary Analytic and Degree-Tower Estimates for the Single-Sequence Upper Bound

This module provides the real-analytic inequalities, degree-tower weights `towerExp` and
`towerWeight`, and series tail bounds used in the proof of the upper bound lemma in Section 3 of
*Infinite products with algebraic numbers* by Simon Kristensen and Mathias Løkkegaard Laursen
(`arXiv:2502.03154v1`), verified under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2502_03154.towerExp`, `Papers.arxiv_2502_03154.towerWeight`:
  the degree-tower exponent `D ^ n * ∏_{i=1}^{n-1} (D_i + d_i)` and its cumulative weight, together
  with their exact recurrence `towerExp_succ_eq_and_towerWeight_succ`.
- `Papers.arxiv_2502_03154.tail_sum_Ico_le_of_two_pow_le`,
  `Papers.arxiv_2502_03154.exists_tail_rpow_bound`,
  `Papers.arxiv_2502_03154.tsum_tail_le_of_two_pow_le`: finite and infinite tail bounds for
  `∑ b_n / x_n`.

## Source correspondence

- `main.tex` (`arXiv:2502.03154v1`, Section 3):
  supporting estimates for Lemma 16 (`lem:upper bound 1`, lines 445–851).
-/

public section

namespace Papers.arxiv_2502_03154

open Filter Real Set
open scoped Topology

/-! ### Elementary real-analytic inequalities -/

/-- Monotonicity on `[1, ∞)` from unit-step monotonicity. -/
theorem mono_from_step_u {f : ℕ → ℝ} (hmono : ∀ n : ℕ, 1 ≤ n → f n ≤ f (n + 1)) {m n : ℕ}
    (hm : 1 ≤ m) (hmn : m ≤ n) : f m ≤ f n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih => exact ih.trans (hmono k (hm.trans hmk))

private lemma mul_rpow_le_self {a K t : ℝ} (ha1 : a < 1) (hK : 0 < K)
    (ht : max 1 (K ^ (1 / (1 - a))) ≤ t) : K * t ^ a ≤ t := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have ht1 : 1 ≤ t := (le_max_left _ _).trans ht
  have ht0 : 0 < t := zero_lt_one.trans_le ht1
  have hpow : K ≤ t ^ (1 - a) := by
    calc K = (K ^ (1 / (1 - a))) ^ (1 - a) := by
          rw [← rpow_mul hK.le, one_div_mul_cancel h1a.ne', rpow_one]
      _ ≤ t ^ (1 - a) := rpow_le_rpow (by positivity) ((le_max_right _ _).trans ht) h1a.le
  calc K * t ^ a ≤ t ^ (1 - a) * t ^ a := mul_le_mul_of_nonneg_right hpow (by positivity)
    _ = t ^ ((1 - a) + a) := (rpow_add ht0 _ _).symm
    _ = t := by rw [sub_add_cancel, rpow_one]

/-- Eventually `C * (N ^ 2 + 1) ^ 2 ≤ (2 ^ (N - 1)) ^ c` for any `c > 0` and `C : ℝ`. -/
theorem eventually_poly_le_rpow_two_pow {c : ℝ} (hc : 0 < c) (C : ℝ) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N ≥ N₀, C * ((N : ℝ) ^ 2 + 1) ^ 2 ≤ ((2 : ℝ) ^ (N - 1)) ^ c := by
  set α : ℝ := c * Real.log 2 / 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hα : 0 < α := by positivity
  set M : ℕ := max 2 (Nat.ceil (480 * max C 1 / α ^ 5) + 1)
  refine ⟨M, le_max_left _ _, fun N hN ↦ ?_⟩
  have hN2 : 2 ≤ N := (le_max_left _ _).trans hN
  have hNR : (2 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN2
  have hN_sub : (N : ℝ) / 2 ≤ ((N - 1 : ℕ) : ℝ) := by
    rw [Nat.cast_sub (by omega : 1 ≤ N), Nat.cast_one]
    linarith
  set y : ℝ := c * Real.log 2 * ((N - 1 : ℕ) : ℝ)
  have hy_ge : α * (N : ℝ) ≤ y := by
    dsimp only [α, y]
    nlinarith [mul_pos hc hlog2]
  have hy0 : 0 ≤ y := by positivity
  have hexp_eq : ((2 : ℝ) ^ (N - 1)) ^ c = Real.exp y := by
    rw [← rpow_natCast, ← rpow_mul zero_le_two, rpow_def_of_pos zero_lt_two]
    congr 1; ring
  have hfact : y ^ 5 / (Nat.factorial 5 : ℝ) ≤ Real.exp y :=
    Real.pow_div_factorial_le_exp y hy0 5
  have hN_big : 480 * max C 1 / α ^ 5 ≤ (N : ℝ) := by
    have h1 : Nat.ceil (480 * max C 1 / α ^ 5) ≤ N :=
      le_trans (Nat.le_succ _) ((le_max_right _ _).trans hN)
    exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
  have h480 : 480 * max C 1 ≤ α ^ 5 * (N : ℝ) := by
    have hα5 : 0 < α ^ 5 := pow_pos hα 5
    exact (div_le_iff₀ hα5).mp hN_big |>.trans_eq (mul_comm _ _)
  have hpoly : ((N : ℝ) ^ 2 + 1) ^ 2 ≤ 4 * (N : ℝ) ^ 4 := by
    have h1 : (1 : ℝ) ≤ (N : ℝ) ^ 2 := by nlinarith
    nlinarith
  have hC_le : C * ((N : ℝ) ^ 2 + 1) ^ 2 ≤ 4 * max C 1 * (N : ℝ) ^ 4 := by
    calc C * ((N : ℝ) ^ 2 + 1) ^ 2
        ≤ max C 1 * ((N : ℝ) ^ 2 + 1) ^ 2 :=
          mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
      _ ≤ max C 1 * (4 * (N : ℝ) ^ 4) :=
          mul_le_mul_of_nonneg_left hpoly (by positivity)
      _ = 4 * max C 1 * (N : ℝ) ^ 4 := by ring
  have h5 : (Nat.factorial 5 : ℝ) = 120 := by norm_num [Nat.factorial]
  rw [hexp_eq]
  calc C * ((N : ℝ) ^ 2 + 1) ^ 2
      ≤ 4 * max C 1 * (N : ℝ) ^ 4 := hC_le
    _ = (480 * max C 1) * (N : ℝ) ^ 4 / 120 := by ring
    _ ≤ (α ^ 5 * (N : ℝ)) * (N : ℝ) ^ 4 / 120 := by gcongr
    _ = (α * (N : ℝ)) ^ 5 / (Nat.factorial 5 : ℝ) := by rw [h5]; ring
    _ ≤ y ^ 5 / (Nat.factorial 5 : ℝ) := by gcongr
    _ ≤ Real.exp y := hfact

/-- For `0 < a < 1`, `c > 0`, `d > 0`, `t ↦ c * t ^ a - d * t` is antitone on
`[max 1 ((c * a / d) ^ (1 / (1 - a))), ∞)`. -/
theorem antitoneOn_mul_rpow_sub_mul {a c d : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    (hc : 0 < c) (hd : 0 < d) :
    AntitoneOn (fun t : ℝ ↦ c * t ^ a - d * t)
      (Ici (max 1 ((c * a / d) ^ (1 / (1 - a))))) := by
  set T : ℝ := max 1 ((c * a / d) ^ (1 / (1 - a)))
  have hT1 : 1 ≤ T := le_max_left _ _
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  have hcont : ContinuousOn (fun t : ℝ ↦ c * t ^ a - d * t) (Ici T) := by
    refine ContinuousOn.sub ?_ (continuous_const.mul continuous_id).continuousOn
    refine continuousOn_const.mul fun t ht ↦ ?_
    have ht0 : t ≠ 0 := (lt_of_lt_of_le (by positivity : (0 : ℝ) < T) ht).ne'
    exact (continuousAt_rpow_const t a (Or.inl ht0)).continuousWithinAt
  have hdiff : DifferentiableOn ℝ (fun t : ℝ ↦ c * t ^ a - d * t) (interior (Ici T)) := by
    rw [interior_Ici]
    intro t ht
    have ht0 : t ≠ 0 := (lt_trans (by positivity : (0 : ℝ) < T) ht).ne'
    have hr := (Real.hasDerivAt_rpow_const (Or.inl ht0 : t ≠ 0 ∨ 1 ≤ a)).const_mul c
    have h1 : HasDerivAt (fun s : ℝ ↦ c * s ^ a - d * s) (c * (a * t ^ (a - 1)) - d) t := by
      simpa using hr.fun_sub ((hasDerivAt_id t).const_mul d)
    exact h1.differentiableAt.differentiableWithinAt
  refine antitoneOn_of_deriv_nonpos (convex_Ici T) hcont hdiff fun t ht ↦ ?_
  rw [interior_Ici] at ht
  have ht0 : 0 < t := lt_trans (by positivity) ht
  have hderiv : deriv (fun s : ℝ ↦ c * s ^ a - d * s) t = c * (a * t ^ (a - 1)) - d := by
    have hr := (Real.hasDerivAt_rpow_const (Or.inl ht0.ne' : t ≠ 0 ∨ 1 ≤ a)).const_mul c
    simpa using (hr.fun_sub ((hasDerivAt_id t).const_mul d)).deriv
  rw [hderiv, sub_nonpos]
  have hpow : c * a / d ≤ t ^ (1 - a) := by
    calc c * a / d = ((c * a / d) ^ (1 / (1 - a))) ^ (1 - a) := by
          rw [← rpow_mul (by positivity), one_div_mul_cancel h1a.ne', rpow_one]
      _ ≤ t ^ (1 - a) := rpow_le_rpow (by positivity) ((le_max_right _ _).trans ht.le) h1a.le
  have hta : t ^ (a - 1) = (t ^ (1 - a))⁻¹ := by
    rw [← rpow_neg ht0.le, neg_sub]
  rw [hta, ← mul_assoc, ← div_eq_mul_inv]
  exact (div_le_iff₀ (rpow_pos_of_pos ht0 _)).mpr
    ((div_le_iff₀ hd).mp hpow |>.trans_eq (mul_comm _ _))

private lemma antitoneOn_two_pow_rpow_div {a c : ℝ} (ha0 : 0 < a) (ha1 : a < 1) (hc : 0 < c) :
    AntitoneOn (fun y : ℝ ↦ (2 : ℝ) ^ (c * (Real.logb 2 y) ^ a) / y)
      (Ici ((2 : ℝ) ^ max 1 ((c * a) ^ (1 / (1 - a))))) := by
  set T : ℝ := max 1 ((c * a) ^ (1 / (1 - a)))
  have hanti := antitoneOn_mul_rpow_sub_mul ha0 ha1 hc zero_lt_one
  simp only [div_one, one_mul] at hanti
  intro y₁ hy₁ y₂ hy₂ hy
  have h2T_pos : (0 : ℝ) < (2 : ℝ) ^ T := rpow_pos_of_pos zero_lt_two T
  have hy₁_pos : 0 < y₁ := lt_of_lt_of_le h2T_pos hy₁
  have hy₂_pos : 0 < y₂ := lt_of_lt_of_le hy₁_pos hy
  have hlog₁ : T ≤ Real.logb 2 y₁ := (le_logb_iff_rpow_le one_lt_two hy₁_pos).mpr hy₁
  have hlog₂ : T ≤ Real.logb 2 y₂ := (le_logb_iff_rpow_le one_lt_two hy₂_pos).mpr hy₂
  have hlog_le : Real.logb 2 y₁ ≤ Real.logb 2 y₂ :=
    Real.logb_le_logb_of_le one_lt_two hy₁_pos hy
  have hrew (y : ℝ) (hy0 : 0 < y) :
      (2 : ℝ) ^ (c * (Real.logb 2 y) ^ a) / y =
        (2 : ℝ) ^ (c * (Real.logb 2 y) ^ a - Real.logb 2 y) := by
    rw [rpow_sub zero_lt_two, rpow_logb zero_lt_two one_lt_two.ne' hy0]
  dsimp only
  rw [hrew y₁ hy₁_pos, hrew y₂ hy₂_pos]
  exact rpow_le_rpow_of_exponent_le one_le_two (hanti hlog₁ hlog₂ hlog_le)

/-- For `t ∈ [0, 1]`, `t / 2 ≤ log_2 (1 + t)`. -/
theorem logb_two_one_add_ge_half {t : ℝ} (ht0 : 0 ≤ t) (ht1 : t ≤ 1) :
    t / 2 ≤ Real.logb 2 (1 + t) := by
  have h1t : 0 < 1 + t := by linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hlog2_le : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have hlog_ge : t / 2 ≤ Real.log (1 + t) := by
    have h1 := Real.one_sub_inv_le_log_of_pos h1t
    have h2 : t / 2 ≤ 1 - (1 + t)⁻¹ := by
      have : 1 - (1 + t)⁻¹ = t / (1 + t) := by field_simp [h1t.ne']; ring
      rw [this]
      exact div_le_div_of_nonneg_left ht0 h1t (by linarith)
    exact h2.trans h1
  rw [Real.logb]
  calc t / 2 ≤ Real.log (1 + t) := hlog_ge
    _ = Real.log (1 + t) / 1 := (div_one _).symm
    _ ≤ Real.log (1 + t) / Real.log 2 :=
        div_le_div_of_nonneg_left (by linarith) hlog2_pos hlog2_le

/-- Telescoping bound `∑_{j=k+1}^m 1 / j^2 ≤ 1 / k` for `1 ≤ k`. -/
theorem sum_inv_sq_Icc_le {k m : ℕ} (hk : 1 ≤ k) :
    ∑ j ∈ Finset.Icc (k + 1) m, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 / (k : ℝ) := by
  have hstep : ∀ n : ℕ, k ≤ n →
      ∑ j ∈ Finset.Icc (k + 1) n, (1 : ℝ) / (j : ℝ) ^ 2 ≤ 1 / (k : ℝ) - 1 / (n : ℝ) := by
    intro n hkn
    induction n with
    | zero => omega
    | succ n ihn =>
      by_cases hkn' : k ≤ n
      · rw [Finset.sum_Icc_succ_top (by omega : k + 1 ≤ n + 1)]
        have hn1 : (0 : ℝ) < n := by exact_mod_cast (by omega : 0 < n)
        have hinv : (1 : ℝ) / ((n + 1 : ℕ) : ℝ) ^ 2 ≤ 1 / (n : ℝ) - 1 / ((n + 1 : ℕ) : ℝ) := by
          have hcast : ((n + 1 : ℕ) : ℝ) = (n : ℝ) + 1 := by push_cast; ring
          rw [hcast]
          have hdiff : 1 / (n : ℝ) - 1 / ((n : ℝ) + 1) = 1 / ((n : ℝ) * ((n : ℝ) + 1)) := by
            field_simp [hn1.ne']; ring
          rw [hdiff]
          exact one_div_le_one_div_of_le (by positivity) (by nlinarith)
        linarith [ihn hkn']
      · have hE : Finset.Icc (k + 1) (n + 1) = ∅ := Finset.Icc_eq_empty (by omega)
        have hkeq : k = n + 1 := by omega
        rw [hE, Finset.sum_empty, hkeq, sub_self]
  by_cases hkm : k ≤ m
  · have hpos : (0 : ℝ) ≤ 1 / (m : ℝ) := by positivity
    linarith [hstep m hkm]
  · have hE : Finset.Icc (k + 1) m = ∅ := Finset.Icc_eq_empty (by omega)
    rw [hE, Finset.sum_empty]
    positivity

private lemma exists_add_five_le_two_pow_rpow {a : ℝ} (ha0 : 0 < a) :
    ∃ T₀ : ℝ, 1 ≤ T₀ ∧ ∀ t : ℝ, T₀ ≤ t → t + 5 ≤ (2 : ℝ) ^ (t ^ a) := by
  set r : ℕ := Nat.ceil (2 / a) + 1
  have hr_ge : 2 / a ≤ (r : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
  have har : 2 ≤ a * (r : ℝ) := by linarith [(div_le_iff₀ ha0).mp hr_ge]
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  set T₀ : ℝ := max 6 (2 * (Nat.factorial r : ℝ) / (Real.log 2) ^ r)
  refine ⟨T₀, by linarith [le_max_left 6 (2 * (Nat.factorial r : ℝ) / (Real.log 2) ^ r)],
    fun t ht ↦ ?_⟩
  have ht6 : 6 ≤ t := (le_max_left _ _).trans ht
  have ht1 : 1 ≤ t := by linarith
  have ht0 : 0 < t := by linarith
  have ht_big : 2 * (Nat.factorial r : ℝ) / (Real.log 2) ^ r ≤ t := (le_max_right _ _).trans ht
  set y : ℝ := Real.log 2 * t ^ a
  have hy0 : 0 ≤ y := by positivity
  have h2eq : (2 : ℝ) ^ (t ^ a) = Real.exp y := by
    rw [rpow_def_of_pos zero_lt_two]
  have hfact := Real.pow_div_factorial_le_exp y hy0 r
  have hy_pow : (Real.log 2) ^ r * t ^ 2 ≤ y ^ r := by
    dsimp only [y]
    rw [mul_pow, ← rpow_natCast (t ^ a), ← rpow_mul ht0.le, ← rpow_natCast t 2]
    gcongr
    simpa using har
  have hmain : 2 * t ≤ (Real.log 2) ^ r * t ^ 2 / (Nat.factorial r : ℝ) := by
    have hfac_pos : (0 : ℝ) < (Nat.factorial r : ℝ) := by exact_mod_cast Nat.factorial_pos r
    have hlog_pow : 0 < (Real.log 2) ^ r := pow_pos hlog2 r
    have hmul : 2 * (Nat.factorial r : ℝ) ≤ (Real.log 2) ^ r * t :=
      (div_le_iff₀ hlog_pow).mp ht_big |>.trans_eq (mul_comm _ _)
    rw [le_div_iff₀ hfac_pos]
    nlinarith
  rw [h2eq]
  calc t + 5 ≤ 2 * t := by linarith
    _ ≤ (Real.log 2) ^ r * t ^ 2 / (Nat.factorial r : ℝ) := hmain
    _ ≤ y ^ r / (Nat.factorial r : ℝ) := by gcongr
    _ ≤ Real.exp y := hfact

/-- Rewrites a positive finite product as `2 ^ ∑ log_2 (x n)`. -/
theorem prod_Icc_eq_two_rpow_sum_logb {x : ℕ → ℝ} {N : ℕ}
    (hx : ∀ n ∈ Finset.Icc 1 N, 0 < x n) :
    ∏ n ∈ Finset.Icc 1 N, x n = (2 : ℝ) ^ (∑ n ∈ Finset.Icc 1 N, Real.logb 2 (x n)) := by
  rw [Real.rpow_sum_of_pos zero_lt_two]
  exact Finset.prod_congr rfl fun n hn ↦
    (rpow_logb zero_lt_two one_lt_two.ne' (hx n hn)).symm

/-- A nonnegative real sequence taking arbitrarily small values infinitely often has
`liminf = 0`. -/
theorem liminf_eq_zero_of_nonneg_of_forall_lt {f : ℕ → ℝ} (hnn : ∀ N, 0 ≤ f N)
    (hlt : ∀ δ : ℝ, 0 < δ → ∀ M : ℕ, ∃ N : ℕ, M ≤ N ∧ f N < δ) :
    Filter.liminf f Filter.atTop = 0 := by
  have hbl : IsBoundedUnder (· ≥ ·) atTop f :=
    ⟨0, eventually_map.mpr (Eventually.of_forall hnn)⟩
  have hcl : IsCoboundedUnder (· ≥ ·) atTop f := by
    refine ⟨1, fun b hb ↦ ?_⟩
    obtain ⟨M, hM⟩ := eventually_atTop.mp hb
    obtain ⟨N, hNM, hNlt⟩ := hlt 1 zero_lt_one M
    exact (hM N hNM).trans hNlt.le
  refine le_antisymm ?_ (Filter.le_liminf_of_le hcl (Eventually.of_forall hnn))
  refine le_of_forall_pos_le_add fun δ hδ ↦ ?_
  rw [zero_add]
  have hfreq : ∃ᶠ N in atTop, f N ≤ δ := Filter.frequently_atTop.mpr fun M ↦ by
    obtain ⟨N, hNM, hNlt⟩ := hlt δ hδ M
    exact ⟨N, hNM, hNlt.le⟩
  exact Filter.liminf_le_of_frequently_le hfreq hbl

/-! ### Degree-tower weights and exact telescoping identity -/

/-- The degree-tower exponent `E_n = D ^ n * ∏_{i=1}^{n-1} (D_i + d_i)`. -/
noncomputable def towerExp (α : ℕ → ℂ) (D n : ℕ) : ℕ :=
  D ^ n * ∏ i ∈ Finset.Icc 1 (n - 1), (seqAbsDeg α i + seqRelDeg α i)

/-- Cumulative degree-tower weight `W_N = D ^ N + ∑_{n=1}^N D ^ (N - n) * E_n`. -/
noncomputable def towerWeight (α : ℕ → ℂ) (D N : ℕ) : ℕ :=
  D ^ N + ∑ n ∈ Finset.Icc 1 N, D ^ (N - n) * towerExp α D n

/-- Definitional formula for `towerExp`. -/
theorem towerExp_eq (α : ℕ → ℂ) (D n : ℕ) :
    towerExp α D n =
      D ^ n * ∏ i ∈ Finset.Icc 1 (n - 1), (seqAbsDeg α i + seqRelDeg α i) := by
  rfl

/-- Definitional formula for `towerWeight`. -/
theorem towerWeight_eq (α : ℕ → ℂ) (D N : ℕ) :
    towerWeight α D N = D ^ N + ∑ n ∈ Finset.Icc 1 N, D ^ (N - n) * towerExp α D n := by
  rfl

/-- The weighted sum of `towerExp` over `[1, N]` is bounded above by `towerWeight`. -/
theorem sum_towerExp_le_towerWeight (α : ℕ → ℂ) (D N : ℕ) :
    ∑ n ∈ Finset.Icc 1 N, D ^ (N - n) * towerExp α D n ≤ towerWeight α D N := by
  exact Nat.le_add_left _ _

private lemma towerExp_one (α : ℕ → ℂ) (D : ℕ) : towerExp α D 1 = D := by
  simp [towerExp]

private lemma towerExp_succ (α : ℕ → ℂ) (D : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    towerExp α D (N + 1) = D * (seqAbsDeg α N + seqRelDeg α N) * towerExp α D N := by
  dsimp only [towerExp]
  rw [Nat.add_sub_cancel]
  have hIcc : Finset.Icc 1 N = insert N (Finset.Icc 1 (N - 1)) := by
    ext k; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  have hnotmem : N ∉ Finset.Icc 1 (N - 1) := by simp only [Finset.mem_Icc]; omega
  rw [hIcc, Finset.prod_insert hnotmem, pow_succ']
  ring

/-- Lower bound `2 ^ (n - 1) ≤ towerExp α D n` for algebraic sequences and `D ≥ 1`. -/
theorem two_pow_le_towerExp {α : ℕ → ℂ} {D : ℕ} (hD : 1 ≤ D)
    (hα : ∀ n, 1 ≤ n → IsAlgebraic ℚ (α n)) {n : ℕ} (_hn : 1 ≤ n) :
    2 ^ (n - 1) ≤ towerExp α D n := by
  dsimp only [towerExp]
  have hDpow : 1 ≤ D ^ n := Nat.one_le_pow n D hD
  have hprod : 2 ^ (n - 1) ≤ ∏ i ∈ Finset.Icc 1 (n - 1), (seqAbsDeg α i + seqRelDeg α i) := by
    calc 2 ^ (n - 1) = ∏ _i ∈ Finset.Icc 1 (n - 1), 2 := by simp [Nat.card_Icc]
      _ ≤ ∏ i ∈ Finset.Icc 1 (n - 1), (seqAbsDeg α i + seqRelDeg α i) := by
        refine Finset.prod_le_prod fun i hi ↦ ?_
        have hi1 : 1 ≤ i := (Finset.mem_Icc.mp hi).1
        have h1 := one_le_seqAbsDeg hα i
        have h2 := one_le_seqRelDeg hα hi1
        omega
  calc 2 ^ (n - 1) = 1 * 2 ^ (n - 1) := (one_mul _).symm
    _ ≤ D ^ n * ∏ i ∈ Finset.Icc 1 (n - 1), (seqAbsDeg α i + seqRelDeg α i) :=
      Nat.mul_le_mul hDpow hprod

/-- Monotonicity of `towerExp` on `[1, ∞)` for algebraic sequences and `D ≥ 1`. -/
theorem towerExp_mono {α : ℕ → ℂ} {D : ℕ} (hD : 1 ≤ D)
    (hα : ∀ n, 1 ≤ n → IsAlgebraic ℚ (α n)) {m n : ℕ} (hm : 1 ≤ m) (hmn : m ≤ n) :
    towerExp α D m ≤ towerExp α D n := by
  induction hmn with
  | refl => exact le_rfl
  | @step k hmk ih =>
    have hk1 : 1 ≤ k := hm.trans hmk
    rw [towerExp_succ α D hk1]
    have hfac : 1 ≤ D * (seqAbsDeg α k + seqRelDeg α k) :=
      Nat.mul_pos hD (by linarith [one_le_seqAbsDeg hα k, one_le_seqRelDeg hα hk1])
    exact ih.trans (Nat.le_mul_of_pos_left _ hfac)

/-- Step comparison `D * D_N * E_N ≤ E_{N+1}`. -/
theorem mul_seqAbsDeg_mul_towerExp_le_succ {α : ℕ → ℂ} {D N : ℕ} (hN : 1 ≤ N) :
    D * seqAbsDeg α N * towerExp α D N ≤ towerExp α D (N + 1) := by
  rw [towerExp_succ α D hN]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left D (Nat.le_add_right _ _))

/-- Exact joint recurrence `E_{N+1} = D * D_N * W_N` and `W_{N+1} = D * (D_N + 1) * W_N`. -/
theorem towerExp_succ_eq_and_towerWeight_succ (α : ℕ → ℂ) (D : ℕ) {N : ℕ} (hN : 1 ≤ N) :
    towerExp α D (N + 1) = D * seqAbsDeg α N * towerWeight α D N ∧
      towerWeight α D (N + 1) = D * (seqAbsDeg α N + 1) * towerWeight α D N := by
  have hW_step : ∀ k : ℕ, 1 ≤ k →
      towerExp α D (k + 1) = D * seqAbsDeg α k * towerWeight α D k →
      towerWeight α D (k + 1) = D * (seqAbsDeg α k + 1) * towerWeight α D k := by
    intro k hk hE
    dsimp only [towerWeight]
    have hIcc : Finset.Icc 1 (k + 1) = insert (k + 1) (Finset.Icc 1 k) := by
      ext j; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
    have hnotmem : k + 1 ∉ Finset.Icc 1 k := by simp only [Finset.mem_Icc]; omega
    rw [hIcc, Finset.sum_insert hnotmem, Nat.sub_self, pow_zero, one_mul]
    have hsum_eq : ∑ n ∈ Finset.Icc 1 k, D ^ (k + 1 - n) * towerExp α D n =
        D * ∑ n ∈ Finset.Icc 1 k, D ^ (k - n) * towerExp α D n := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n hn ↦ ?_
      have hnk : n ≤ k := (Finset.mem_Icc.mp hn).2
      rw [show k + 1 - n = (k - n) + 1 by omega, pow_succ', mul_assoc]
    rw [hsum_eq, pow_succ', hE]
    dsimp only [towerWeight]
    ring
  induction N with
  | zero => omega
  | succ m ih =>
    cases m with
    | zero =>
      have hD1 : seqAbsDeg α 1 = seqRelDeg α 1 := by
        rw [seqAbsDeg_succ, seqAbsDeg_zero, one_mul]
      have hW1 : towerWeight α D 1 = 2 * D := by
        dsimp only [towerWeight]
        have hIcc : Finset.Icc 1 1 = {1} := by decide
        rw [hIcc, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul, pow_one, towerExp_one]
        ring
      have hE2 : towerExp α D 2 = D * seqAbsDeg α 1 * towerWeight α D 1 := by
        rw [towerExp_succ α D le_rfl, towerExp_one, hW1, hD1]
        ring
      exact ⟨hE2, hW_step 1 le_rfl hE2⟩
    | succ k =>
      obtain ⟨hEk, hWk⟩ := ih (Nat.succ_pos k)
      have hEk1 : towerExp α D (k + 2 + 1) =
          D * seqAbsDeg α (k + 2) * towerWeight α D (k + 2) := by
        rw [towerExp_succ α D (Nat.succ_pos (k + 1)), seqAbsDeg_succ α (k + 1), hEk, hWk]
        ring
      exact ⟨hEk1, hW_step (k + 2) (Nat.succ_pos (k + 1)) hEk1⟩

/-- Exponential growth `(2 * D) ^ (N - N₁) * W_{N₁} ≤ W_N` for `1 ≤ N₁ ≤ N`. -/
theorem two_mul_D_pow_mul_towerWeight_le {α : ℕ → ℂ} {D : ℕ}
    (hα : ∀ n, 1 ≤ n → IsAlgebraic ℚ (α n)) {N₁ N : ℕ} (hN₁ : 1 ≤ N₁) (hN : N₁ ≤ N) :
    (2 * D) ^ (N - N₁) * towerWeight α D N₁ ≤ towerWeight α D N := by
  induction hN with
  | refl => simp
  | @step m hm ih =>
    have hm1 : 1 ≤ m := hN₁.trans hm
    have hstep := (towerExp_succ_eq_and_towerWeight_succ α D hm1).2
    have hD1 : 2 ≤ seqAbsDeg α m + 1 := Nat.succ_le_succ (one_le_seqAbsDeg hα m)
    rw [Nat.succ_eq_add_one, Nat.sub_add_comm hm, pow_succ', mul_assoc, hstep]
    calc 2 * D * ((2 * D) ^ (m - N₁) * towerWeight α D N₁)
        ≤ 2 * D * towerWeight α D m := Nat.mul_le_mul_left _ ih
      _ = D * 2 * towerWeight α D m := by ring
      _ ≤ D * (seqAbsDeg α m + 1) * towerWeight α D m :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left D hD1)

/-- Lower bound `2 ^ N ≤ towerWeight α D N` for algebraic sequences and `D ≥ 1`. -/
theorem two_pow_le_towerWeight {α : ℕ → ℂ} {D : ℕ} (hD : 1 ≤ D)
    (hα : ∀ n, 1 ≤ n → IsAlgebraic ℚ (α n)) {N : ℕ} (hN : 1 ≤ N) :
    2 ^ N ≤ towerWeight α D N := by
  have h1 := two_mul_D_pow_mul_towerWeight_le (D := D) hα le_rfl hN
  have hW1 : 2 ≤ towerWeight α D 1 := by
    dsimp only [towerWeight]
    have hIcc : Finset.Icc 1 1 = {1} := by decide
    rw [hIcc, Finset.sum_singleton, Nat.sub_self, pow_zero, one_mul, pow_one, towerExp_one]
    omega
  have hpow : 2 ^ (N - 1) ≤ (2 * D) ^ (N - 1) := Nat.pow_le_pow_left (by nlinarith) _
  calc 2 ^ N = 2 ^ (N - 1) * 2 := by rw [← pow_succ, Nat.sub_add_cancel hN]
    _ ≤ (2 * D) ^ (N - 1) * towerWeight α D 1 := Nat.mul_le_mul hpow hW1
    _ ≤ towerWeight α D N := h1

/-! ### Series tail estimates -/

/-- Finite-interval tail bound when `x_n ≥ 2 ^ n` and `b_n ≤ 2 ^ ((log_2 x_n) ^ a)` on
`[N + 1, k)`. -/
theorem tail_sum_Ico_le_of_two_pow_le {a : ℝ} (ha0 : 0 < a) (ha1 : a < 1)
    {x b : ℕ → ℝ} (hx1 : ∀ n, 1 ≤ n → 1 ≤ x n) (hmono : ∀ n, 1 ≤ n → x n ≤ x (n + 1)) :
    ∃ N₀ : ℕ, 2 ≤ N₀ ∧ ∀ N k : ℕ, N₀ ≤ N → N + 1 ≤ k →
      (∀ n ∈ Finset.Ico (N + 1) k, (2 : ℝ) ^ n ≤ x n ∧ 0 ≤ b n ∧
        b n ≤ (2 : ℝ) ^ ((Real.logb 2 (x n)) ^ a)) →
      ∑ n ∈ Finset.Ico (N + 1) k, b n / x n ≤
        (2 : ℝ) ^ (2 * (Real.logb 2 (x (N + 1))) ^ a) / x (N + 1) := by
  obtain ⟨T₅, hT₅1, hT₅⟩ := exists_add_five_le_two_pow_rpow ha0
  set T₁ : ℝ := max 1 (a ^ (1 / (1 - a)))
  set T₂ : ℝ := max 1 ((2 * a) ^ (1 / (1 - a)))
  set N₀ : ℕ := max 2 (Nat.ceil (max T₅ (max T₁ T₂)) + 1)
  have hanti1 := antitoneOn_two_pow_rpow_div ha0 ha1 zero_lt_one
  simp only [one_mul] at hanti1
  have hanti_half :=
    antitoneOn_mul_rpow_sub_mul ha0 ha1 zero_lt_one (by norm_num : (0 : ℝ) < 1 / 2)
  have hT₂_eq : max 1 ((1 * a / (1 / 2)) ^ (1 / (1 - a))) = T₂ := by
    dsimp only [T₂]; congr 2; ring
  rw [hT₂_eq] at hanti_half
  refine ⟨N₀, le_max_left _ _, fun N k hN hNk hgood ↦ ?_⟩
  rcases eq_or_lt_of_le hNk with rfl | hNlt
  · rw [Finset.Ico_self, Finset.sum_empty]
    have hxN1 : 0 < x (N + 1) := zero_lt_one.trans_le (hx1 (N + 1) (by omega))
    positivity
  · set t : ℝ := Real.logb 2 (x (N + 1))
    have hN1_mem : N + 1 ∈ Finset.Ico (N + 1) k := Finset.mem_Ico.mpr ⟨le_rfl, hNlt⟩
    have hxN1_2 : (2 : ℝ) ^ (N + 1) ≤ x (N + 1) := (hgood (N + 1) hN1_mem).1
    have hxN1_pos : 0 < x (N + 1) := lt_of_lt_of_le (by positivity) hxN1_2
    have ht_ge_N1 : ((N + 1 : ℕ) : ℝ) ≤ t := by
      rw [le_logb_iff_rpow_le one_lt_two hxN1_pos, rpow_natCast]
      exact hxN1_2
    have hN_ge_max : max T₅ (max T₁ T₂) ≤ (N : ℝ) := by
      have h1 : Nat.ceil (max T₅ (max T₁ T₂)) ≤ N :=
        le_trans (Nat.le_succ _) ((le_max_right _ _).trans hN)
      exact (Nat.le_ceil _).trans (by exact_mod_cast h1)
    have ht_ge_max : max T₅ (max T₁ T₂) ≤ t :=
      hN_ge_max.trans
        ((by exact_mod_cast Nat.le_succ N : (N : ℝ) ≤ ((N + 1 : ℕ) : ℝ)).trans ht_ge_N1)
    have ht_T₅ : T₅ ≤ t := (le_max_left _ _).trans ht_ge_max
    have ht_T₁ : T₁ ≤ t := ((le_max_left _ _).trans (le_max_right _ _)).trans ht_ge_max
    have ht_T₂ : T₂ ≤ t := ((le_max_right _ _).trans (le_max_right _ _)).trans ht_ge_max
    have ht0 : 0 ≤ t := (zero_le_one.trans hT₅1).trans ht_T₅
    set m : ℕ := Nat.floor (t + 1)
    have hm_le : (m : ℝ) ≤ t + 1 := Nat.floor_le (by linarith)
    have ht_lt_m1 : t + 1 < ((m + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.lt_floor_add_one (t + 1)
    have hsplit := (Finset.sum_filter_add_sum_filter_not (Finset.Ico (N + 1) k)
      (fun n ↦ n ≤ m) (fun n ↦ b n / x n)).symm
    have h2T₁_le_xN1 : (2 : ℝ) ^ T₁ ≤ x (N + 1) :=
      (le_logb_iff_rpow_le one_lt_two hxN1_pos).mp ht_T₁
    have hpart1 : ∑ n ∈ (Finset.Ico (N + 1) k).filter (fun n ↦ n ≤ m), b n / x n ≤
        (t + 1) * ((2 : ℝ) ^ (t ^ a) / x (N + 1)) := by
      have hterm (n : ℕ) (hn : n ∈ (Finset.Ico (N + 1) k).filter (fun n ↦ n ≤ m)) :
          b n / x n ≤ (2 : ℝ) ^ (t ^ a) / x (N + 1) := by
        obtain ⟨hn_ico, -⟩ := Finset.mem_filter.mp hn
        obtain ⟨hn_ge, -⟩ := Finset.mem_Ico.mp hn_ico
        obtain ⟨-, -, hbn⟩ := hgood n hn_ico
        have hxn_ge : x (N + 1) ≤ x n := mono_from_step_u hmono (by omega) hn_ge
        have hxn_pos : 0 < x n := hxN1_pos.trans_le hxn_ge
        calc b n / x n ≤ (2 : ℝ) ^ ((Real.logb 2 (x n)) ^ a) / x n :=
              div_le_div_of_nonneg_right hbn hxn_pos.le
          _ ≤ (2 : ℝ) ^ (t ^ a) / x (N + 1) :=
              hanti1 h2T₁_le_xN1 (h2T₁_le_xN1.trans hxn_ge) hxn_ge
      have hcard : ((Finset.Ico (N + 1) k).filter (fun n ↦ n ≤ m)).card ≤ m := by
        have hsub : (Finset.Ico (N + 1) k).filter (fun n ↦ n ≤ m) ⊆ Finset.Icc 1 m := by
          intro n hn
          obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
          exact Finset.mem_Icc.mpr ⟨by have := (Finset.mem_Ico.mp hn1).1; omega, hn2⟩
        exact (Finset.card_le_card hsub).trans (by simp [Nat.card_Icc])
      calc ∑ n ∈ (Finset.Ico (N + 1) k).filter (fun n ↦ n ≤ m), b n / x n
          ≤ ∑ _n ∈ (Finset.Ico (N + 1) k).filter (fun n ↦ n ≤ m),
              ((2 : ℝ) ^ (t ^ a) / x (N + 1)) := Finset.sum_le_sum hterm
        _ = (((Finset.Ico (N + 1) k).filter (fun n ↦ n ≤ m)).card : ℝ) *
              ((2 : ℝ) ^ (t ^ a) / x (N + 1)) := by simp
        _ ≤ (m : ℝ) * ((2 : ℝ) ^ (t ^ a) / x (N + 1)) :=
            mul_le_mul_of_nonneg_right (by exact_mod_cast hcard) (by positivity)
        _ ≤ (t + 1) * ((2 : ℝ) ^ (t ^ a) / x (N + 1)) :=
            mul_le_mul_of_nonneg_right hm_le (by positivity)
    set r : ℝ := (2 : ℝ) ^ (-(1 / 2 : ℝ))
    have hr0 : 0 ≤ r := by positivity
    have hr_lt : r < 3 / 4 := by
      have hr2 : r ^ 2 < (3 / 4 : ℝ) ^ 2 := by
        have : r ^ 2 = 1 / 2 := by
          dsimp only [r]
          rw [← rpow_natCast, ← rpow_mul zero_le_two]
          norm_num
        rw [this]; norm_num
      nlinarith
    have hpart2 : ∑ n ∈ (Finset.Ico (N + 1) k).filter (fun n ↦ ¬ n ≤ m), b n / x n ≤
        4 * ((2 : ℝ) ^ (t ^ a) / x (N + 1)) := by
      have hterm2 (n : ℕ) (hn : n ∈ (Finset.Ico (N + 1) k).filter (fun n ↦ ¬ n ≤ m)) :
          b n / x n ≤ ((2 : ℝ) ^ (t ^ a) / x (N + 1)) * r ^ (n - (m + 1)) := by
        obtain ⟨hn_ico, hnm⟩ := Finset.mem_filter.mp hn
        obtain ⟨hx2n, -, hbn⟩ := hgood n hn_ico
        have hnm1 : m + 1 ≤ n := by omega
        have hnR_gt : t < (n : ℝ) := by
          have : ((m + 1 : ℕ) : ℝ) ≤ (n : ℝ) := by exact_mod_cast hnm1
          linarith
        have h2n_ge : (2 : ℝ) ^ T₁ ≤ (2 : ℝ) ^ n := by
          rw [← rpow_natCast]
          exact rpow_le_rpow_of_exponent_le one_le_two (ht_T₁.trans hnR_gt.le)
        have hxn_pos : 0 < x n := lt_of_lt_of_le (by positivity) hx2n
        have hstep1 : b n / x n ≤ (2 : ℝ) ^ ((n : ℝ) ^ a - (n : ℝ)) := by
          calc b n / x n ≤ (2 : ℝ) ^ ((Real.logb 2 (x n)) ^ a) / x n :=
                div_le_div_of_nonneg_right hbn hxn_pos.le
            _ ≤ (2 : ℝ) ^ ((Real.logb 2 ((2 : ℝ) ^ n)) ^ a) / (2 : ℝ) ^ n :=
                hanti1 h2n_ge (h2n_ge.trans hx2n) hx2n
            _ = (2 : ℝ) ^ ((n : ℝ) ^ a - (n : ℝ)) := by
                rw [Real.logb_pow, Real.logb_self_eq_one one_lt_two, mul_one,
                  rpow_sub zero_lt_two, rpow_natCast]
        have hdiff_half := hanti_half ht_T₂ (ht_T₂.trans hnR_gt.le) hnR_gt.le
        simp only [one_mul] at hdiff_half
        have hsub_ge : ((n - (m + 1) : ℕ) : ℝ) ≤ (n : ℝ) - t := by
          rw [Nat.cast_sub hnm1]; linarith
        have hexp_le : (n : ℝ) ^ a - (n : ℝ) ≤
            (t ^ a - t) + -(1 / 2 : ℝ) * ((n - (m + 1) : ℕ) : ℝ) := by linarith
        calc b n / x n ≤ (2 : ℝ) ^ ((n : ℝ) ^ a - (n : ℝ)) := hstep1
          _ ≤ (2 : ℝ) ^ ((t ^ a - t) + -(1 / 2 : ℝ) * ((n - (m + 1) : ℕ) : ℝ)) :=
              rpow_le_rpow_of_exponent_le one_le_two hexp_le
          _ = (2 : ℝ) ^ (t ^ a - t) * r ^ (n - (m + 1)) := by
              rw [rpow_add zero_lt_two, rpow_mul zero_le_two, rpow_natCast]
          _ = ((2 : ℝ) ^ (t ^ a) / x (N + 1)) * r ^ (n - (m + 1)) := by
              rw [rpow_sub zero_lt_two, rpow_logb zero_lt_two one_lt_two.ne' hxN1_pos]
      have hsub2 : (Finset.Ico (N + 1) k).filter (fun n ↦ ¬ n ≤ m) ⊆ Finset.Ico (m + 1) k := by
        intro n hn
        obtain ⟨hn1, hn2⟩ := Finset.mem_filter.mp hn
        exact Finset.mem_Ico.mpr ⟨by omega, (Finset.mem_Ico.mp hn1).2⟩
      have hgeom : ∑ n ∈ Finset.Ico (m + 1) k, r ^ (n - (m + 1)) ≤ 4 := by
        have hshift : ∑ n ∈ Finset.Ico (m + 1) k, r ^ (n - (m + 1)) =
            ∑ j ∈ Finset.range (k - (m + 1)), r ^ j := by
          refine Finset.sum_nbij' (· - (m + 1)) (· + (m + 1)) ?_ ?_ ?_ ?_ ?_
          · intro n hn; rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega
          · intro j hj; rw [Finset.mem_range] at hj; rw [Finset.mem_Ico]; omega
          · intro n hn; rw [Finset.mem_Ico] at hn; omega
          · intro j _; omega
          · intro n _; rfl
        rw [hshift, geom_sum_eq (by linarith)]
        have h1r : 0 < 1 - r := by linarith
        have hrm : 0 ≤ r ^ (k - (m + 1)) := pow_nonneg hr0 _
        calc (r ^ (k - (m + 1)) - 1) / (r - 1) = (1 - r ^ (k - (m + 1))) / (1 - r) := by
              field_simp [h1r.ne', (show r - 1 ≠ 0 by linarith)]; ring
          _ ≤ 1 / (1 - r) := div_le_div_of_nonneg_right (by linarith) h1r.le
          _ ≤ 1 / (1 - 3 / 4) := one_div_le_one_div_of_le (by norm_num) (by linarith)
          _ = 4 := by norm_num
      calc ∑ n ∈ (Finset.Ico (N + 1) k).filter (fun n ↦ ¬ n ≤ m), b n / x n
          ≤ ∑ n ∈ (Finset.Ico (N + 1) k).filter (fun n ↦ ¬ n ≤ m),
              ((2 : ℝ) ^ (t ^ a) / x (N + 1)) * r ^ (n - (m + 1)) := Finset.sum_le_sum hterm2
        _ ≤ ∑ n ∈ Finset.Ico (m + 1) k,
              ((2 : ℝ) ^ (t ^ a) / x (N + 1)) * r ^ (n - (m + 1)) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub2 fun _ _ _ ↦ by positivity
        _ = ((2 : ℝ) ^ (t ^ a) / x (N + 1)) *
              ∑ n ∈ Finset.Ico (m + 1) k, r ^ (n - (m + 1)) := (Finset.mul_sum _ _ _).symm
        _ ≤ ((2 : ℝ) ^ (t ^ a) / x (N + 1)) * 4 :=
            mul_le_mul_of_nonneg_left hgeom (by positivity)
        _ = 4 * ((2 : ℝ) ^ (t ^ a) / x (N + 1)) := mul_comm _ _
    have hsum_le : ∑ n ∈ Finset.Ico (N + 1) k, b n / x n ≤
        (t + 5) * ((2 : ℝ) ^ (t ^ a) / x (N + 1)) := by linarith
    calc ∑ n ∈ Finset.Ico (N + 1) k, b n / x n
        ≤ (t + 5) * ((2 : ℝ) ^ (t ^ a) / x (N + 1)) := hsum_le
      _ ≤ (2 : ℝ) ^ (t ^ a) * ((2 : ℝ) ^ (t ^ a) / x (N + 1)) :=
          mul_le_mul_of_nonneg_right (hT₅ t ht_T₅) (by positivity)
      _ = (2 : ℝ) ^ (2 * t ^ a) / x (N + 1) := by
          rw [mul_div_assoc', ← rpow_add zero_lt_two, two_mul]

/-- Summability and power-decay tail bound `∑' j, b (k₁ + j) / x (k₁ + j) ≤ C / x_{k₁}^β`
from `n ^ (1 + ε) < x n` and `b n ≤ 2 ^ ((log_2 x n) ^ a)`. -/
theorem exists_tail_rpow_bound {ε a : ℝ} (hε : 0 < ε) (ha0 : 0 < a) (ha1 : a < 1)
    {x b : ℕ → ℝ} (hx1 : ∀ n, 1 ≤ n → 1 ≤ x n) (hmono : ∀ n, 1 ≤ n → x n ≤ x (n + 1))
    {N_grow : ℕ} (hN_grow1 : 2 ≤ N_grow)
    (hgrow : ∀ n, N_grow ≤ n → (n : ℝ) ^ (1 + ε) < x n)
    (hb : ∀ n, N_grow ≤ n → 0 ≤ b n ∧ b n ≤ (2 : ℝ) ^ ((Real.logb 2 (x n)) ^ a)) :
    (∀ N : ℕ, N_grow ≤ N → Summable (fun k : ℕ ↦ b (N + k + 1) / x (N + k + 1))) ∧
      ∃ N_y : ℕ, N_grow ≤ N_y ∧ ∀ k₁ : ℕ, N_y + 1 ≤ k₁ →
        ∑' j : ℕ, b (k₁ + j) / x (k₁ + j) ≤
          (2 + 2 / ε) / (x k₁) ^ (ε / (2 * (2 + ε))) := by
  have h1a : 0 < 1 - a := sub_pos.mpr ha1
  set K₁ : ℝ := 2 * (1 + ε) / ε
  have hK₁ : 0 < K₁ := by positivity
  set T₁ : ℝ := max 1 (a ^ (1 / (1 - a)))
  set T_req : ℝ := max T₁ (max (max 1 (K₁ ^ (1 / (1 - a)))) (max 1 ((2 : ℝ) ^ (1 / (1 - a)))))
  set N_y : ℕ := max N_grow (2 ^ (Nat.ceil T_req + 1))
  let y : ℕ → ℝ := fun n ↦ x n / (2 : ℝ) ^ ((Real.logb 2 (x n)) ^ a)
  let z : ℕ → ℝ := fun m ↦ y (N_y + m)
  have hanti1 := antitoneOn_two_pow_rpow_div ha0 ha1 zero_lt_one
  simp only [one_mul] at hanti1
  have hlog_ge (n : ℕ) (hn : N_y ≤ n) : T_req ≤ Real.logb 2 (x n) := by
    have hn_grow : N_grow ≤ n := (le_max_left _ _).trans hn
    have hxn_gt : (n : ℝ) ^ (1 + ε) < x n := hgrow n hn_grow
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast (by omega : 1 ≤ n)
    have hxn_ge_n : (n : ℝ) ≤ x n := by
      calc (n : ℝ) = (n : ℝ) ^ (1 : ℝ) := (rpow_one _).symm
        _ ≤ (n : ℝ) ^ (1 + ε) := rpow_le_rpow_of_exponent_le hn1 (by linarith)
        _ ≤ x n := hxn_gt.le
    have hxn_pos : 0 < x n := lt_of_lt_of_le (by positivity) hxn_ge_n
    rw [le_logb_iff_rpow_le one_lt_two hxn_pos]
    have hceil : T_req ≤ ((Nat.ceil T_req + 1 : ℕ) : ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast Nat.le_succ _)
    calc (2 : ℝ) ^ T_req ≤ (2 : ℝ) ^ ((Nat.ceil T_req + 1 : ℕ) : ℝ) :=
          rpow_le_rpow_of_exponent_le one_le_two hceil
      _ = ((2 ^ (Nat.ceil T_req + 1) : ℕ) : ℝ) := by rw [rpow_natCast]; push_cast; rfl
      _ ≤ (n : ℝ) := by exact_mod_cast ((le_max_right _ _).trans hn)
      _ ≤ x n := hxn_ge_n
  have hz_mono : ∀ m, 1 ≤ m → z m ≤ z (m + 1) := by
    intro m hm
    dsimp only [z, y]
    have h1 : N_y ≤ N_y + m := Nat.le_add_right _ _
    have hxm_pos : 0 < x (N_y + m) := zero_lt_one.trans_le (hx1 _ (by omega))
    have hxm1_pos : 0 < x (N_y + (m + 1)) := zero_lt_one.trans_le (hx1 _ (by omega))
    have hxm_le : x (N_y + m) ≤ x (N_y + (m + 1)) := by
      rw [show N_y + (m + 1) = (N_y + m) + 1 by omega]
      exact hmono (N_y + m) (by omega)
    have h2T : (2 : ℝ) ^ T₁ ≤ x (N_y + m) :=
      (le_logb_iff_rpow_le one_lt_two hxm_pos).mp ((le_max_left _ _).trans (hlog_ge _ h1))
    have hinv := hanti1 h2T (h2T.trans hxm_le) hxm_le
    have hpos_l : 0 < (2 : ℝ) ^ ((Real.logb 2 (x (N_y + (m + 1)))) ^ a) / x (N_y + (m + 1)) := by
      positivity
    have hrec := inv_anti₀ hpos_l hinv
    simpa [inv_div] using hrec
  have hz_grow : ∀ m : ℕ, 1 ≤ m → (m : ℝ) ^ (1 + ε / 2) ≤ z m := by
    intro m hm
    dsimp only [z, y]
    set n := N_y + m
    have hn : N_y ≤ n := Nat.le_add_right _ _
    have hn_grow : N_grow ≤ n := (le_max_left _ _).trans hn
    have hxn_pos : 0 < x n := zero_lt_one.trans_le (hx1 n (by omega))
    have hK_le := mul_rpow_le_self ha1 hK₁
      (((le_max_left _ _).trans (le_max_right _ _)).trans (hlog_ge n hn))
    have hlog_sub : ((1 + ε / 2) / (1 + ε)) * Real.logb 2 (x n) ≤
        Real.logb 2 (x n) - (Real.logb 2 (x n)) ^ a := by
      have h1 : (Real.logb 2 (x n)) ^ a ≤ (ε / (2 * (1 + ε))) * Real.logb 2 (x n) := by
        have hpos : 0 < 2 * (1 + ε) := by positivity
        have hKeq : (ε / (2 * (1 + ε))) * K₁ = 1 := by
          dsimp only [K₁]; field_simp [hε.ne', hpos.ne']
        have hmul := mul_le_mul_of_nonneg_left hK_le (show 0 ≤ ε / (2 * (1 + ε)) by positivity)
        rwa [← mul_assoc, hKeq, one_mul] at hmul
      have h2 : (1 + ε / 2) / (1 + ε) + ε / (2 * (1 + ε)) = 1 := by
        field_simp [(show (1 : ℝ) + ε ≠ 0 by linarith)]; ring
      have h3 : ((1 + ε / 2) / (1 + ε)) * Real.logb 2 (x n) +
          (ε / (2 * (1 + ε))) * Real.logb 2 (x n) = Real.logb 2 (x n) := by
        rw [← add_mul, h2, one_mul]
      linarith
    have hy_ge_rpow : (x n) ^ ((1 + ε / 2) / (1 + ε)) ≤
        x n / (2 : ℝ) ^ ((Real.logb 2 (x n)) ^ a) := by
      have hrew : x n / (2 : ℝ) ^ ((Real.logb 2 (x n)) ^ a) =
          (2 : ℝ) ^ (Real.logb 2 (x n) - (Real.logb 2 (x n)) ^ a) := by
        rw [rpow_sub zero_lt_two, rpow_logb zero_lt_two one_lt_two.ne' hxn_pos]
      have hrew2 : (x n) ^ ((1 + ε / 2) / (1 + ε)) =
          (2 : ℝ) ^ (((1 + ε / 2) / (1 + ε)) * Real.logb 2 (x n)) := by
        rw [mul_comm, rpow_mul zero_le_two, rpow_logb zero_lt_two one_lt_two.ne' hxn_pos]
      rw [hrew, hrew2]
      exact rpow_le_rpow_of_exponent_le one_le_two hlog_sub
    have hxn_gt : (n : ℝ) ^ (1 + ε) ≤ x n := (hgrow n hn_grow).le
    have hmn : (m : ℝ) ≤ (n : ℝ) := by exact_mod_cast (show m ≤ n by omega)
    calc (m : ℝ) ^ (1 + ε / 2) ≤ (n : ℝ) ^ (1 + ε / 2) :=
          rpow_le_rpow (Nat.cast_nonneg m) hmn (by positivity)
      _ = ((n : ℝ) ^ (1 + ε)) ^ ((1 + ε / 2) / (1 + ε)) := by
          rw [← rpow_mul (Nat.cast_nonneg n), mul_div_cancel₀ _ (by linarith)]
      _ ≤ (x n) ^ ((1 + ε / 2) / (1 + ε)) := rpow_le_rpow (by positivity) hxn_gt (by positivity)
      _ ≤ x n / (2 : ℝ) ^ ((Real.logb 2 (x n)) ^ a) := hy_ge_rpow
  have hsum_y_ge : ∀ k₁ : ℕ, N_y + 1 ≤ k₁ →
      Summable (fun j : ℕ ↦ b (k₁ + j) / x (k₁ + j)) ∧
        ∑' j : ℕ, b (k₁ + j) / x (k₁ + j) ≤
          (2 + 2 / ε) / (x k₁) ^ (ε / (2 * (2 + ε))) := by
    intro k₁ hk₁
    obtain ⟨hsum_z, hlt_z⟩ :=
      tsum_one_div_lt_of_rpow_le (show 0 < ε / 2 by positivity) hz_mono hz_grow
        (N := k₁ - N_y) (by omega)
    have hz_eq (j : ℕ) : z (k₁ - N_y + j) = y (k₁ + j) := by
      dsimp only [z]; congr 1; omega
    have hsum_1y : Summable (fun j : ℕ ↦ 1 / y (k₁ + j)) := by
      simpa [hz_eq] using hsum_z
    have hle_term (j : ℕ) : b (k₁ + j) / x (k₁ + j) ≤ 1 / y (k₁ + j) := by
      have hge : N_grow ≤ k₁ + j := by omega
      have hxp : 0 < x (k₁ + j) := zero_lt_one.trans_le (hx1 _ (by omega))
      dsimp only [y]
      rw [one_div_div]
      exact div_le_div_of_nonneg_right (hb _ hge).2 hxp.le
    have hsum_bx : Summable (fun j : ℕ ↦ b (k₁ + j) / x (k₁ + j)) :=
      hsum_1y.of_nonneg_of_le (fun j ↦ div_nonneg (hb _ (by omega)).1
        (zero_le_one.trans (hx1 _ (by omega)))) hle_term
    refine ⟨hsum_bx, ?_⟩
    have hxk₁_pos : 0 < x k₁ := zero_lt_one.trans_le (hx1 k₁ (by omega))
    have h2_le := mul_rpow_le_self ha1 zero_lt_two
      (((le_max_right _ _).trans (le_max_right _ _)).trans (hlog_ge k₁ (by omega)))
    have hyk₁_ge : (x k₁) ^ (1 / 2 : ℝ) ≤ y k₁ := by
      dsimp only [y]
      have hrew : x k₁ / (2 : ℝ) ^ ((Real.logb 2 (x k₁)) ^ a) =
          (2 : ℝ) ^ (Real.logb 2 (x k₁) - (Real.logb 2 (x k₁)) ^ a) := by
        rw [rpow_sub zero_lt_two, rpow_logb zero_lt_two one_lt_two.ne' hxk₁_pos]
      have hrew2 : (x k₁) ^ (1 / 2 : ℝ) = (2 : ℝ) ^ ((1 / 2 : ℝ) * Real.logb 2 (x k₁)) := by
        rw [mul_comm, rpow_mul zero_le_two, rpow_logb zero_lt_two one_lt_two.ne' hxk₁_pos]
      rw [hrew, hrew2]
      exact rpow_le_rpow_of_exponent_le one_le_two (by linarith)
    have hexp_eq : (ε / 2) / (1 + ε / 2) = ε / (2 + ε) := by
      field_simp [(show (2 : ℝ) + ε ≠ 0 by linarith)]
    have hpow_ge : (x k₁) ^ (ε / (2 * (2 + ε))) ≤ (y k₁) ^ ((ε / 2) / (1 + ε / 2)) := by
      rw [hexp_eq]
      calc (x k₁) ^ (ε / (2 * (2 + ε)))
          = ((x k₁) ^ (1 / 2 : ℝ)) ^ (ε / (2 + ε)) := by
              rw [← rpow_mul hxk₁_pos.le]; congr 1
              field_simp [(show (2 : ℝ) + ε ≠ 0 by linarith)]
        _ ≤ (y k₁) ^ (ε / (2 + ε)) := rpow_le_rpow (by positivity) hyk₁_ge (by positivity)
    have hzk₁ : z (k₁ - N_y) = y k₁ := by dsimp only [z]; congr 1; omega
    have hconst : 2 + 1 / (ε / 2) = 2 + 2 / ε := by field_simp [hε.ne']
    calc ∑' j : ℕ, b (k₁ + j) / x (k₁ + j)
        ≤ ∑' j : ℕ, 1 / y (k₁ + j) := hsum_bx.tsum_le_tsum hle_term hsum_1y
      _ = ∑' j : ℕ, 1 / z (k₁ - N_y + j) := by simp_rw [hz_eq]
      _ ≤ (2 + 1 / (ε / 2)) / z (k₁ - N_y) ^ ((ε / 2) / (1 + ε / 2)) := hlt_z.le
      _ = (2 + 2 / ε) / (y k₁) ^ ((ε / 2) / (1 + ε / 2)) := by rw [hconst, hzk₁]
      _ ≤ (2 + 2 / ε) / (x k₁) ^ (ε / (2 * (2 + ε))) :=
          div_le_div_of_nonneg_left (by positivity) (by positivity) hpow_ge
  refine ⟨fun N hN ↦ ?_, N_y, le_max_left _ _, fun k₁ hk₁ ↦ (hsum_y_ge k₁ hk₁).2⟩
  have hbase : Summable (fun j : ℕ ↦ b (N_y + 1 + j) / x (N_y + 1 + j)) :=
    (hsum_y_ge (N_y + 1) le_rfl).1
  have hshift : Summable (fun n : ℕ ↦ b n / x n) := by
    rw [← summable_nat_add_iff (N_y + 1)]
    simpa [Nat.add_comm] using hbase
  have hNshift := (summable_nat_add_iff (N + 1)).mpr hshift
  simpa [Nat.add_comm, Nat.add_left_comm, Nat.add_assoc] using hNshift

/-- Passes a uniform finite-interval tail bound to the infinite tail sum. -/
theorem tsum_tail_le_of_two_pow_le {a : ℝ} {x b : ℕ → ℝ} {N₀ : ℕ}
    (hIco : ∀ N k : ℕ, N₀ ≤ N → N + 1 ≤ k →
      (∀ n ∈ Finset.Ico (N + 1) k, (2 : ℝ) ^ n ≤ x n ∧ 0 ≤ b n ∧
        b n ≤ (2 : ℝ) ^ ((Real.logb 2 (x n)) ^ a)) →
      ∑ n ∈ Finset.Ico (N + 1) k, b n / x n ≤
        (2 : ℝ) ^ (2 * (Real.logb 2 (x (N + 1))) ^ a) / x (N + 1))
    {N : ℕ} (hN : N₀ ≤ N)
    (hsum : Summable (fun k : ℕ ↦ b (N + k + 1) / x (N + k + 1)))
    (hgood : ∀ n, N + 1 ≤ n → (2 : ℝ) ^ n ≤ x n ∧ 0 ≤ b n ∧
      b n ≤ (2 : ℝ) ^ ((Real.logb 2 (x n)) ^ a)) :
    ∑' k : ℕ, b (N + k + 1) / x (N + k + 1) ≤
      (2 : ℝ) ^ (2 * (Real.logb 2 (x (N + 1))) ^ a) / x (N + 1) := by
  refine le_of_tendsto hsum.hasSum.tendsto_sum_nat (Eventually.of_forall fun M ↦ ?_)
  have hshift : ∑ k ∈ Finset.range M, b (N + k + 1) / x (N + k + 1) =
      ∑ n ∈ Finset.Ico (N + 1) (N + 1 + M), b n / x n := by
    refine Finset.sum_nbij' (· + (N + 1)) (· - (N + 1)) ?_ ?_ ?_ ?_ ?_
    · intro k hk; rw [Finset.mem_range] at hk; rw [Finset.mem_Ico]; omega
    · intro n hn; rw [Finset.mem_Ico] at hn; rw [Finset.mem_range]; omega
    · intro k _; omega
    · intro n hn; rw [Finset.mem_Ico] at hn; omega
    · intro k _
      have hidx : k + (N + 1) = N + k + 1 := by omega
      rw [hidx]
  rw [hshift]
  exact hIco N (N + 1 + M) hN (by omega) fun n hn ↦ hgood n (Finset.mem_Ico.mp hn).1

end Papers.arxiv_2502_03154
