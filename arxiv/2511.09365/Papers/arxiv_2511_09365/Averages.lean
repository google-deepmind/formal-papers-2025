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

public import Papers.arxiv_2511_09365.Defs

import Mathlib.Analysis.SpecialFunctions.Log.NegMulLog
import Mathlib.Data.Nat.ModEq
import Mathlib.Tactic.Positivity

/-!
# Properties of Uniform and Logarithmic Averages

This module establishes harmonic-sum bounds, shift-invariance estimates for uniform and
logarithmic averages, residue-class splitting for logarithmic averages, and the Frobenius coin
averaging lemma.

## Main declarations

* `harmonicSum_sub_log_le`, `log_le_harmonicSum`: quantitative comparison of $H_m$ and $\log m$.
* `norm_unifAvg_Ico_sub_shift_le`, `ord_avg_shift`, `ord_avg_shift_dyadic`: uniform shift
  estimates.
* `log_avg_shift`: logarithmic shift estimate.
* `residue_split`: residue-class splitting.
* `frobenius_coin`: coprime linear progression averaging.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`), Appendix A:
* `\label{avg-shifts}`: `ord_avg_shift`,
  `log_avg_shift`.
* `\label{residue-split}`: `residue_split`.
* `\label{frobenius-coin}`: `frobenius_coin`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_09365

open Finset

/-! ### 1. Harmonic Sum Bounds -/

private lemma inv_nat_le_log_div_sub {k : ℕ} (hk : 2 ≤ k) :
    ((k : ℝ)⁻¹) ≤ Real.log (k : ℝ) - Real.log ((k - 1 : ℕ) : ℝ) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr (by omega)
  have hkm : (0 : ℝ) < (k - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega), Nat.cast_one]
  have hlog := Real.log_le_sub_one_of_pos (div_pos hkm hk0)
  rw [Real.log_div hkm.ne' hk0.ne'] at hlog
  have hdiff : ((k - 1 : ℕ) : ℝ) / (k : ℝ) - 1 = -((k : ℝ)⁻¹) := by
    rw [hcast]
    field_simp [hk0.ne']
    ring
  linarith

private lemma log_succ_sub_le_inv_nat {k : ℕ} (hk : 1 ≤ k) :
    Real.log ((k + 1 : ℕ) : ℝ) - Real.log (k : ℝ) ≤ ((k : ℝ)⁻¹) := by
  have hk0 : (0 : ℝ) < k := Nat.cast_pos.mpr hk
  have hk1 : (0 : ℝ) < (k + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have hlog := Real.log_le_sub_one_of_pos (div_pos hk1 hk0)
  rw [Real.log_div hk1.ne' hk0.ne'] at hlog
  have hcast : ((k + 1 : ℕ) : ℝ) = (k : ℝ) + 1 := by push_cast; ring
  have hdiff : ((k + 1 : ℕ) : ℝ) / (k : ℝ) - 1 = ((k : ℝ)⁻¹) := by
    rw [hcast]
    field_simp [hk0.ne']
    ring
  linarith

/-- Sum of `1/n` over `Finset.Icc a b` (`1 ≤ a ≤ b`) is bounded above by `1/a + log(b/a)`. -/
theorem sum_Icc_inv_le_add_log_div {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ n ∈ Finset.Icc a b, ((n : ℝ)⁻¹) ≤ ((a : ℝ)⁻¹) + Real.log ((b : ℝ) / a) := by
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb0 : (0 : ℝ) < b := Nat.cast_pos.mpr (ha.trans hab)
  have hcons : Finset.Icc a b = insert a (Finset.Icc (a + 1) b) := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
  rw [hcons, Finset.sum_insert (by simp)]
  have htail : ∑ n ∈ Finset.Icc (a + 1) b, ((n : ℝ)⁻¹) ≤
      ∑ n ∈ Finset.Icc (a + 1) b, (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    have hn2 : 2 ≤ n := by have := (Finset.mem_Icc.mp hn).1; omega
    exact inv_nat_le_log_div_sub hn2
  have htel : ∑ n ∈ Finset.Icc (a + 1) b, (Real.log (n : ℝ) - Real.log ((n - 1 : ℕ) : ℝ)) =
      Real.log (b : ℝ) - Real.log (a : ℝ) := by
    clear htail hcons ha0 hb0
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
        have hIcc : Finset.Icc (a + 1) (m + 1) =
            insert (m + 1) (Finset.Icc (a + 1) m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        simp only [Nat.add_sub_cancel]
        ring
  rw [Real.log_div hb0.ne' ha0.ne']
  linarith [htail, htel]

/-- Sum of `1/n` over `Finset.Icc a b` (`1 ≤ a`) is bounded below by `log((b+1)/a)` when `a ≤ b`. -/
theorem log_div_le_sum_Icc_inv {a b : ℕ} (ha : 1 ≤ a) (hab : a ≤ b) :
    Real.log (((b + 1 : ℕ) : ℝ) / a) ≤ ∑ n ∈ Finset.Icc a b, ((n : ℝ)⁻¹) := by
  have ha0 : (0 : ℝ) < a := Nat.cast_pos.mpr ha
  have hb1 : (0 : ℝ) < (b + 1 : ℕ) := Nat.cast_pos.mpr (by omega)
  have htel : ∑ n ∈ Finset.Icc a b, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) =
      Real.log ((b + 1 : ℕ) : ℝ) - Real.log (a : ℝ) := by
    clear ha0 hb1
    induction b, hab using Nat.le_induction with
    | base => simp
    | succ m hm ih =>
        have hIcc : Finset.Icc a (m + 1) = insert (m + 1) (Finset.Icc a m) := by
          ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
        rw [hIcc, Finset.sum_insert (by simp), ih]
        ring
  have hle : ∑ n ∈ Finset.Icc a b, (Real.log ((n + 1 : ℕ) : ℝ) - Real.log (n : ℝ)) ≤
      ∑ n ∈ Finset.Icc a b, ((n : ℝ)⁻¹) := by
    refine Finset.sum_le_sum fun n hn ↦ ?_
    exact log_succ_sub_le_inv_nat (ha.trans (Finset.mem_Icc.mp hn).1)
  rw [Real.log_div hb1.ne' ha0.ne']
  linarith

/-- Lower bound $H_m \ge \log m$ for $m \ge 1$. -/
theorem log_le_harmonicSum {m : ℝ} (hm : 1 ≤ m) : Real.log m ≤ harmonicSum m := by
  have h1 : 1 ≤ ⌊m⌋₊ := Nat.floor_pos.mpr hm
  have hm_lt : m < ((⌊m⌋₊ + 1 : ℕ) : ℝ) := by
    push_cast
    exact Nat.lt_floor_add_one m
  have hlog : Real.log m ≤ Real.log ((⌊m⌋₊ + 1 : ℕ) : ℝ) :=
    Real.log_le_log (by linarith) hm_lt.le
  have hsum := log_div_le_sum_Icc_inv le_rfl h1
  rw [Nat.cast_one, div_one] at hsum
  exact hlog.trans hsum

/-- Upper bound $H_m \le 1 + \log m$ for $m \ge 1$. -/
theorem harmonicSum_le_one_add_log {m : ℝ} (hm : 1 ≤ m) : harmonicSum m ≤ 1 + Real.log m := by
  have h1 : 1 ≤ ⌊m⌋₊ := Nat.floor_pos.mpr hm
  have hsum := sum_Icc_inv_le_add_log_div le_rfl h1
  have hfl : (⌊m⌋₊ : ℝ) ≤ m := Nat.floor_le (by linarith)
  have hlog : Real.log (⌊m⌋₊ : ℝ) ≤ Real.log m :=
    Real.log_le_log (Nat.cast_pos.mpr h1) hfl
  rw [Nat.cast_one, div_one, inv_one] at hsum
  rw [harmonicSum_def]
  linarith

/-- Difference of harmonic sums: $H_m - H_k \le 2/k + \log(m/k)$ for $1 \le k \le m$. -/
theorem harmonicSum_sub_le {k m : ℝ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    harmonicSum m - harmonicSum k ≤ 2 / k + Real.log (m / k) := by
  have hk_fl : 1 ≤ ⌊k⌋₊ := Nat.floor_pos.mpr hk
  have hm_fl : ⌊k⌋₊ ≤ ⌊m⌋₊ := Nat.floor_mono hkm
  rcases eq_or_lt_of_le hm_fl with heq | hlt
  · have hdiff : harmonicSum m - harmonicSum k = 0 := by
      simp [harmonicSum_def, heq]
    have hlog_nn : 0 ≤ Real.log (m / k) :=
      Real.log_nonneg ((one_le_div (by linarith)).mpr hkm)
    rw [hdiff]
    positivity
  · have hsplit : Finset.Icc 1 ⌊m⌋₊ = Finset.Icc 1 ⌊k⌋₊ ∪ Finset.Icc (⌊k⌋₊ + 1) ⌊m⌋₊ := by
      ext x
      simp only [Finset.mem_Icc, Finset.mem_union]
      omega
    have hdisj : Disjoint (Finset.Icc 1 ⌊k⌋₊) (Finset.Icc (⌊k⌋₊ + 1) ⌊m⌋₊) := by
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Icc] at hx1 hx2
      omega
    have hdiff : harmonicSum m - harmonicSum k =
        ∑ n ∈ Finset.Icc (⌊k⌋₊ + 1) ⌊m⌋₊, ((n : ℝ)⁻¹) := by
      rw [harmonicSum_def, harmonicSum_def, hsplit, Finset.sum_union hdisj]
      ring
    have htail : ∑ n ∈ Finset.Icc (⌊k⌋₊ + 1) ⌊m⌋₊, ((n : ℝ)⁻¹) ≤
        Real.log (⌊m⌋₊ : ℝ) - Real.log (⌊k⌋₊ : ℝ) := by
      have h1 := sum_Icc_inv_le_add_log_div hk_fl hm_fl
      have hsplit2 : Finset.Icc ⌊k⌋₊ ⌊m⌋₊ = insert ⌊k⌋₊ (Finset.Icc (⌊k⌋₊ + 1) ⌊m⌋₊) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit2, Finset.sum_insert (by simp), Real.log_div
        (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))] at h1
      linarith
    have hlogm : Real.log (⌊m⌋₊ : ℝ) ≤ Real.log m :=
      Real.log_le_log (Nat.cast_pos.mpr (by omega)) (Nat.floor_le (by linarith))
    have hlogk : Real.log k - Real.log (⌊k⌋₊ : ℝ) ≤ 2 / k := by
      have hk_lt : k < (⌊k⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one k
      have hkfl_pos : (0 : ℝ) < (⌊k⌋₊ : ℝ) := Nat.cast_pos.mpr hk_fl
      have hratio : k / (⌊k⌋₊ : ℝ) ≤ 1 + 1 / (⌊k⌋₊ : ℝ) := by
        rw [div_le_iff₀ hkfl_pos]
        nlinarith [div_mul_cancel₀ (1 : ℝ) hkfl_pos.ne']
      have hlog1 := Real.log_le_sub_one_of_pos (div_pos (show (0 : ℝ) < k by linarith) hkfl_pos)
      have h2k : 1 / (⌊k⌋₊ : ℝ) ≤ 2 / k := by
        rw [div_le_div_iff₀ hkfl_pos (by linarith)]
        have : k < 2 * (⌊k⌋₊ : ℝ) := by
          have hge1 : (1 : ℝ) ≤ (⌊k⌋₊ : ℝ) := by exact_mod_cast hk_fl
          linarith
        linarith
      rw [Real.log_div (by linarith) hkfl_pos.ne'] at hlog1
      linarith
    rw [hdiff, Real.log_div (by linarith) (by linarith)]
    linarith

/-- Complementary lower bound for harmonic sum differences:
$H_m - H_k \ge \log(m/k) - 2/k$ for $1 \le k \le m$. -/
theorem log_div_sub_le_harmonicSum_sub {k m : ℝ} (hk : 1 ≤ k) (hkm : k ≤ m) :
    Real.log (m / k) - 2 / k ≤ harmonicSum m - harmonicSum k := by
  have hk_fl : 1 ≤ ⌊k⌋₊ := Nat.floor_pos.mpr hk
  have hm_fl : ⌊k⌋₊ ≤ ⌊m⌋₊ := Nat.floor_mono hkm
  have hsplit : Finset.Icc 1 ⌊m⌋₊ = Finset.Icc 1 ⌊k⌋₊ ∪ Finset.Icc (⌊k⌋₊ + 1) ⌊m⌋₊ := by
    ext x; simp only [Finset.mem_Icc, Finset.mem_union]; omega
  have hdisj : Disjoint (Finset.Icc 1 ⌊k⌋₊) (Finset.Icc (⌊k⌋₊ + 1) ⌊m⌋₊) := by
    rw [Finset.disjoint_left]; intro x hx1 hx2; simp only [Finset.mem_Icc] at hx1 hx2; omega
  have hdiff : harmonicSum m - harmonicSum k =
      ∑ n ∈ Finset.Icc (⌊k⌋₊ + 1) ⌊m⌋₊, ((n : ℝ)⁻¹) := by
    rw [harmonicSum_def, harmonicSum_def, hsplit, Finset.sum_union hdisj]
    ring
  have hlow : Real.log ((⌊m⌋₊ + 1 : ℕ) : ℝ) - Real.log ((⌊k⌋₊ + 1 : ℕ) : ℝ) ≤
      harmonicSum m - harmonicSum k := by
    rw [hdiff]
    rcases eq_or_lt_of_le hm_fl with heq | hlt
    · simp [heq]
    · have h1 := log_div_le_sum_Icc_inv (a := ⌊k⌋₊ + 1) (b := ⌊m⌋₊) (by omega) (by omega)
      rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (Nat.cast_ne_zero.mpr (by omega))] at h1
      exact h1
  have hm_lt : Real.log m ≤ Real.log ((⌊m⌋₊ + 1 : ℕ) : ℝ) := by
    refine Real.log_le_log (by linarith) ?_
    push_cast
    exact (Nat.lt_floor_add_one m).le
  have hk_add : Real.log ((⌊k⌋₊ + 1 : ℕ) : ℝ) - Real.log k ≤ 2 / k := by
    have hfl : (⌊k⌋₊ : ℝ) ≤ k := Nat.floor_le (by linarith)
    have h1 := Real.log_le_sub_one_of_pos
      (div_pos (by positivity : (0 : ℝ) < (⌊k⌋₊ + 1 : ℕ)) (show (0 : ℝ) < k by linarith))
    rw [Real.log_div (Nat.cast_ne_zero.mpr (by omega)) (by linarith)] at h1
    have hcast : ((⌊k⌋₊ + 1 : ℕ) : ℝ) = (⌊k⌋₊ : ℝ) + 1 := by push_cast; ring
    have hdiv : ((⌊k⌋₊ + 1 : ℕ) : ℝ) / k - 1 ≤ 2 / k := by
      rw [hcast, div_sub_one (by linarith), div_le_div_iff₀ (by linarith) (by linarith)]
      nlinarith
    linarith
  rw [Real.log_div (by linarith) (by linarith)]
  linarith

/-! ### 2. Shift Invariance of Uniform and Logarithmic Averages -/

/-- General uniform shift estimate on `[a, b)`:
$\|\mathbb{E}_{n \in [a,b)} f(n) - \mathbb{E}_{n \in [a,b)} f(n + h)\| \le 2 |h| / (b - a)$. -/
theorem norm_unifAvg_Ico_sub_shift_le {a b : ℤ} (hab : a < b) {f : ℤ → ℂ} (hf : IsOneBounded f)
    (h : ℤ) :
    ‖unifAvg (Finset.Ico a b) (fun n ↦ f n) -
        unifAvg (Finset.Ico a b) (fun n ↦ f (n + h))‖ ≤
      2 * (h.natAbs : ℝ) / ((b - a).toNat : ℝ) := by
  let S := Finset.Ico a b
  let T := Finset.Ico (a + h) (b + h)
  have hM : 1 ≤ S.card := by simp [S]; omega
  have hcard : (S.card : ℝ) = ((b - a).toNat : ℝ) := by simp [S]
  have hshift : ∑ n ∈ S, f (n + h) = ∑ m ∈ T, f m := by
    refine Finset.sum_bij (fun n _ ↦ n + h) (fun n hn ↦ ?_) (fun _ _ _ _ h12 ↦ by omega)
      (fun m hm ↦ ⟨m - h, ?_, by ring⟩) (fun _ _ ↦ rfl)
    · simp only [S, T, Finset.mem_Ico] at hn ⊢; omega
    · simp only [S, T, Finset.mem_Ico] at hm ⊢; omega
  have hdiff_sum : ∑ n ∈ S, f n - ∑ m ∈ T, f m =
      ∑ n ∈ S \ T, f n - ∑ m ∈ T \ S, f m := by
    have hs1 : ∑ n ∈ S, f n = ∑ x ∈ S ∩ T, f x + ∑ n ∈ S \ T, f n := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S) (s₂ := T))]
      have hset : S \ (S ∩ T) = S \ T := by ext x; simp
      rw [hset, add_comm]
    have hs2 : ∑ m ∈ T, f m = ∑ x ∈ S ∩ T, f x + ∑ m ∈ T \ S, f m := by
      rw [← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := S) (s₂ := T))]
      have hset : T \ (S ∩ T) = T \ S := by ext x; simp
      rw [hset, add_comm]
    rw [hs1, hs2]
    ring
  have hcard_ST : (S \ T).card ≤ h.natAbs := by
    by_cases hh : 0 ≤ h
    · have hnat : (h.natAbs : ℤ) = h := Int.natAbs_of_nonneg hh
      refine (Finset.card_le_card (show S \ T ⊆ Finset.Ico a (a + h) from fun n hn ↦ ?_)).trans
        (by rw [Int.card_Ico]; omega)
      simp only [S, T, Finset.mem_sdiff, Finset.mem_Ico] at hn ⊢; omega
    · have hnat : (h.natAbs : ℤ) = -h := Int.ofNat_natAbs_of_nonpos (by omega)
      refine (Finset.card_le_card (show S \ T ⊆ Finset.Ico (b + h) b from fun n hn ↦ ?_)).trans
        (by rw [Int.card_Ico]; omega)
      simp only [S, T, Finset.mem_sdiff, Finset.mem_Ico] at hn ⊢; omega
  have hcard_TS : (T \ S).card ≤ h.natAbs := by
    by_cases hh : 0 ≤ h
    · have hnat : (h.natAbs : ℤ) = h := Int.natAbs_of_nonneg hh
      refine (Finset.card_le_card (show T \ S ⊆ Finset.Ico b (b + h) from fun n hn ↦ ?_)).trans
        (by rw [Int.card_Ico]; omega)
      simp only [S, T, Finset.mem_sdiff, Finset.mem_Ico] at hn ⊢; omega
    · have hnat : (h.natAbs : ℤ) = -h := Int.ofNat_natAbs_of_nonpos (by omega)
      refine (Finset.card_le_card (show T \ S ⊆ Finset.Ico (a + h) a from fun n hn ↦ ?_)).trans
        (by rw [Int.card_Ico]; omega)
      simp only [S, T, Finset.mem_sdiff, Finset.mem_Ico] at hn ⊢; omega
  have hsum_bd : ‖∑ n ∈ S, f n - ∑ m ∈ T, f m‖ ≤ 2 * (h.natAbs : ℝ) := by
    rw [hdiff_sum]
    have h1 : ‖∑ n ∈ S \ T, f n‖ ≤ ((S \ T).card : ℝ) := by
      calc ‖∑ n ∈ S \ T, f n‖ ≤ ∑ n ∈ S \ T, ‖f n‖ := norm_sum_le _ _
        _ ≤ ∑ _n ∈ S \ T, (1 : ℝ) := Finset.sum_le_sum fun n _ ↦ hf n
        _ = _ := by simp
    have h2 : ‖∑ m ∈ T \ S, f m‖ ≤ ((T \ S).card : ℝ) := by
      calc ‖∑ m ∈ T \ S, f m‖ ≤ ∑ m ∈ T \ S, ‖f m‖ := norm_sum_le _ _
        _ ≤ ∑ _m ∈ T \ S, (1 : ℝ) := Finset.sum_le_sum fun m _ ↦ hf m
        _ = _ := by simp
    have hc1 : ((S \ T).card : ℝ) ≤ (h.natAbs : ℝ) := by exact_mod_cast hcard_ST
    have hc2 : ((T \ S).card : ℝ) ≤ (h.natAbs : ℝ) := by exact_mod_cast hcard_TS
    linarith [norm_sub_le (∑ n ∈ S \ T, f n) (∑ m ∈ T \ S, f m)]
  rw [unifAvg_def, unifAvg_def, ← mul_sub, hshift, norm_mul, norm_inv, Complex.norm_natCast,
    hcard, ← div_eq_inv_mul]
  exact div_le_div_of_nonneg_right hsum_bd (Nat.cast_nonneg _)

/-- Uniform average shift invariance on `[N]`:
$\|\mathbb{E}_{n \in [N]} f(n) - \mathbb{E}_{n \in [N]} f(n + h)\| \le 2 |h| / N$. -/
theorem ord_avg_shift {N : ℕ} (hN : 1 ≤ N) {f : ℤ → ℂ} (hf : IsOneBounded f) (h : ℤ) :
    ‖unifAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) -
        unifAvg (intervalIcc N) (fun n ↦ f ((n : ℤ) + h))‖ ≤
      2 * (h.natAbs : ℝ) / (N : ℝ) := by
  have heq : ∀ g : ℤ → ℂ,
      unifAvg (intervalIcc N) (fun n ↦ g (n : ℤ)) =
        unifAvg (Finset.Ico (1 : ℤ) (N + 1)) g := fun g ↦ by
    rw [unifAvg_def, unifAvg_def]
    have hcard : (intervalIcc N).card = (Finset.Ico (1 : ℤ) (N + 1)).card := by simp
    rw [hcard]
    congr 1
    refine Finset.sum_bij (fun n _ ↦ (n : ℤ)) (fun n hn ↦ ?_) (fun _ _ _ _ h12 ↦ by omega)
      (fun m hm ↦ ⟨m.toNat, ?_, by rw [Finset.mem_Ico] at hm; omega⟩) (fun _ _ ↦ rfl)
    · rw [mem_intervalIcc] at hn; rw [Finset.mem_Ico]; omega
    · rw [Finset.mem_Ico] at hm; rw [mem_intervalIcc]; omega
  rw [heq f, heq (fun x ↦ f (x + h))]
  have hbound := norm_unifAvg_Ico_sub_shift_le (a := (1 : ℤ)) (b := (N + 1 : ℤ)) (by omega) hf h
  simpa [show ((N : ℤ) + 1 - 1).toNat = N by omega] using hbound

/-- Uniform average shift invariance on `dyadicInterval X`. -/
theorem ord_avg_shift_dyadic {X : ℝ} (hX : 1 ≤ X) {f : ℤ → ℂ} (hf : IsOneBounded f) (h : ℤ) :
    ‖unifAvg (dyadicInterval X) (fun n ↦ f (n : ℤ)) -
        unifAvg (dyadicInterval X) (fun n ↦ f ((n : ℤ) + h))‖ ≤
      2 * (h.natAbs : ℝ) / ((dyadicInterval X).card : ℝ) := by
  have hlt : ⌈X⌉₊ < ⌈2 * X⌉₊ := by
    have h1 : (⌈X⌉₊ : ℝ) < X + 1 := Nat.ceil_lt_add_one (by linarith)
    exact Nat.lt_ceil.mpr (by linarith)
  have heq : ∀ g : ℤ → ℂ,
      unifAvg (dyadicInterval X) (fun n ↦ g (n : ℤ)) =
        unifAvg (Finset.Ico (⌈X⌉₊ : ℤ) (⌈2 * X⌉₊ : ℤ)) g := fun g ↦ by
    rw [unifAvg_def, unifAvg_def]
    have hcard : (dyadicInterval X).card = (Finset.Ico (⌈X⌉₊ : ℤ) (⌈2 * X⌉₊ : ℤ)).card := by
      simp [dyadicInterval_def]
    rw [hcard]
    congr 1
    refine Finset.sum_bij (fun n _ ↦ (n : ℤ)) (fun n hn ↦ ?_) (fun _ _ _ _ h12 ↦ by omega)
      (fun m hm ↦ ⟨m.toNat, ?_, by rw [Finset.mem_Ico] at hm; omega⟩) (fun _ _ ↦ rfl)
    · rw [dyadicInterval_def, Finset.mem_Ico] at hn
      rw [Finset.mem_Ico]; omega
    · rw [Finset.mem_Ico] at hm; rw [dyadicInterval_def, Finset.mem_Ico]; omega
  rw [heq f, heq (fun x ↦ f (x + h))]
  have hbound := norm_unifAvg_Ico_sub_shift_le (a := (⌈X⌉₊ : ℤ)) (b := (⌈2 * X⌉₊ : ℤ))
    (by exact_mod_cast hlt) hf h
  have hcard : (((⌈2 * X⌉₊ : ℤ) - (⌈X⌉₊ : ℤ)).toNat : ℝ) = ((dyadicInterval X).card : ℝ) := by
    rw [dyadicInterval_def, Nat.card_Ico]; congr 1; omega
  rwa [hcard] at hbound

private lemma sum_Icc_inv_pred_sub_inv {a b : ℕ} (_ha : 1 ≤ a) (hab : a ≤ b) :
    ∑ m ∈ Finset.Icc (a + 1) b, ((((m - 1 : ℕ) : ℝ)⁻¹) - ((m : ℝ)⁻¹)) =
      ((a : ℝ)⁻¹) - ((b : ℝ)⁻¹) := by
  induction b, hab using Nat.le_induction with
  | base => simp
  | succ m hm ih =>
      have hIcc : Finset.Icc (a + 1) (m + 1) = insert (m + 1) (Finset.Icc (a + 1) m) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ih]
      simp only [Nat.add_sub_cancel]
      ring

private lemma sum_Icc_shift_pos_diff_le {N h : ℕ} (hh1 : 1 ≤ h) (hh2 : 2 * h ≤ N)
    {f : ℤ → ℂ} (hf : IsOneBounded f) :
    ‖∑ n ∈ Finset.Icc 1 N, f ((n : ℤ) + h) / (n : ℂ) -
        ∑ n ∈ Finset.Icc 1 N, f (n : ℤ) / (n : ℂ)‖ ≤
      5 * (1 + Real.log (h : ℝ)) := by
  have hsum1 : ∑ n ∈ Finset.Icc 1 N, f ((n : ℤ) + h) / (n : ℂ) =
      ∑ m ∈ Finset.Icc (h + 1) N, f (m : ℤ) / ((m - h : ℕ) : ℂ) +
        ∑ n ∈ Finset.Icc (N - h + 1) N, f ((n : ℤ) + h) / (n : ℂ) := by
    have hsplitN : Finset.Icc 1 N = Finset.Icc 1 (N - h) ∪ Finset.Icc (N - h + 1) N := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisjN : Disjoint (Finset.Icc 1 (N - h)) (Finset.Icc (N - h + 1) N) := by
      rw [Finset.disjoint_left]; intro n hn1 hn2; simp only [Finset.mem_Icc] at hn1 hn2; omega
    rw [hsplitN, Finset.sum_union hdisjN]
    congr 1
    refine Finset.sum_bij (fun n _ ↦ n + h) (fun n hn ↦ ?_) (fun _ _ _ _ h12 ↦ by omega)
      (fun m hm ↦ ⟨m - h, ?_, by rw [Finset.mem_Icc] at hm; omega⟩) (fun n _ ↦ ?_)
    · rw [Finset.mem_Icc] at hn ⊢; omega
    · rw [Finset.mem_Icc] at hm ⊢; omega
    · simp
  have hsum2 : ∑ n ∈ Finset.Icc 1 N, f (n : ℤ) / (n : ℂ) =
      ∑ n ∈ Finset.Icc 1 h, f (n : ℤ) / (n : ℂ) +
        ∑ m ∈ Finset.Icc (h + 1) N, f (m : ℤ) / (m : ℂ) := by
    have hsplit : Finset.Icc 1 N = Finset.Icc 1 h ∪ Finset.Icc (h + 1) N := by
      ext n; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc 1 h) (Finset.Icc (h + 1) N) := by
      rw [Finset.disjoint_left]; intro n hn1 hn2; simp only [Finset.mem_Icc] at hn1 hn2; omega
    rw [hsplit, Finset.sum_union hdisj]
  have hid : ∑ m ∈ Finset.Icc (h + 1) N, f (m : ℤ) / ((m - h : ℕ) : ℂ) -
        ∑ m ∈ Finset.Icc (h + 1) N, f (m : ℤ) / (m : ℂ) =
      ∑ m ∈ Finset.Icc (h + 1) N, f (m : ℤ) * (((m - h : ℕ) : ℂ)⁻¹ - (m : ℂ)⁻¹) := by
    rw [← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun m _ ↦ ?_
    ring
  have hrew : ∑ n ∈ Finset.Icc 1 N, f ((n : ℤ) + h) / (n : ℂ) -
        ∑ n ∈ Finset.Icc 1 N, f (n : ℤ) / (n : ℂ) =
      (∑ m ∈ Finset.Icc (h + 1) N, f (m : ℤ) * (((m - h : ℕ) : ℂ)⁻¹ - (m : ℂ)⁻¹)) -
        ∑ n ∈ Finset.Icc 1 h, f (n : ℤ) / (n : ℂ) +
          ∑ n ∈ Finset.Icc (N - h + 1) N, f ((n : ℤ) + h) / (n : ℂ) := by
    rw [hsum1, hsum2, ← hid]; ring
  have ht1 : ‖∑ m ∈ Finset.Icc (h + 1) N, f (m : ℤ) * (((m - h : ℕ) : ℂ)⁻¹ - (m : ℂ)⁻¹)‖ ≤
      2 + Real.log (h : ℝ) := by
    have hsplit : Finset.Icc (h + 1) N = Finset.Icc (h + 1) (2 * h) ∪ Finset.Icc (2 * h + 1) N := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
    have hdisj : Disjoint (Finset.Icc (h + 1) (2 * h)) (Finset.Icc (2 * h + 1) N) := by
      rw [Finset.disjoint_left]; intro m hm1 hm2; simp only [Finset.mem_Icc] at hm1 hm2; omega
    have htri : ‖∑ m ∈ Finset.Icc (h + 1) N, f (m : ℤ) * (((m - h : ℕ) : ℂ)⁻¹ - (m : ℂ)⁻¹)‖ ≤
        ∑ m ∈ Finset.Icc (h + 1) N, ((h : ℝ) / ((m : ℝ) * ((m - h : ℕ) : ℝ))) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun m hm ↦ ?_)
      have hm_gt : h < m := (Finset.mem_Icc.mp hm).1
      have hm_sub : 1 ≤ m - h := by omega
      have hm_p : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
      have hmh_p : (0 : ℝ) < (m - h : ℕ) := Nat.cast_pos.mpr hm_sub
      have hsub_eq : (((m - h : ℕ) : ℂ)⁻¹ - (m : ℂ)⁻¹) =
          (((h : ℝ) / ((m : ℝ) * ((m - h : ℕ) : ℝ)) : ℝ) : ℂ) := by
        have hm_cast : (m : ℂ) = ((m - h : ℕ) : ℂ) + (h : ℂ) := by
          exact_mod_cast (show m = m - h + h by omega)
        have h1 : (m : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have h2 : ((m - h : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [h1, h2]
        rw [hm_cast]; ring
      rw [norm_mul, hsub_eq, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      exact mul_le_of_le_one_left (by positivity) (hf m)
    have htri_rhs : ∑ m ∈ Finset.Icc (h + 1) N, (h : ℝ) / ((m : ℝ) * ((m - h : ℕ) : ℝ)) =
        ∑ m ∈ Finset.Icc (h + 1) (2 * h), (h : ℝ) / ((m : ℝ) * ((m - h : ℕ) : ℝ)) +
          ∑ m ∈ Finset.Icc (2 * h + 1) N, (h : ℝ) / ((m : ℝ) * ((m - h : ℕ) : ℝ)) := by
      rw [hsplit, Finset.sum_union hdisj]
    have hpart1 : ∑ m ∈ Finset.Icc (h + 1) (2 * h), (h : ℝ) / ((m : ℝ) * ((m - h : ℕ) : ℝ)) ≤
        1 + Real.log (h : ℝ) := by
      have hbd : ∑ m ∈ Finset.Icc (h + 1) (2 * h), (h : ℝ) / ((m : ℝ) * ((m - h : ℕ) : ℝ)) ≤
          ∑ m ∈ Finset.Icc (h + 1) (2 * h), (((m - h : ℕ) : ℝ)⁻¹) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hmem := Finset.mem_Icc.mp hm
        have hp : (0 : ℝ) < (m - h : ℕ) := Nat.cast_pos.mpr (by omega)
        have hp2 : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
        have hm_ge : (h : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : h ≤ m)
        rw [div_le_iff₀ (mul_pos hp2 hp)]
        calc (h : ℝ) ≤ (m : ℝ) := hm_ge
          _ = ((m - h : ℕ) : ℝ)⁻¹ * ((m : ℝ) * ((m - h : ℕ) : ℝ)) := by
                field_simp [hp.ne']
      have hre : ∑ m ∈ Finset.Icc (h + 1) (2 * h), (((m - h : ℕ) : ℝ)⁻¹) =
          harmonicSum (h : ℝ) := by
        rw [harmonicSum_def, Nat.floor_natCast]
        refine Finset.sum_bij (fun m _ ↦ m - h) (fun m hm ↦ ?_)
          (fun m₁ hm₁ m₂ hm₂ h12 ↦ by
            rw [Finset.mem_Icc] at hm₁ hm₂; omega)
          (fun k hk ↦ ⟨k + h, by rw [Finset.mem_Icc] at hk ⊢; omega, by omega⟩)
          (fun _ _ ↦ rfl)
        rw [Finset.mem_Icc] at hm ⊢; omega
      exact (hbd.trans_eq hre).trans (harmonicSum_le_one_add_log (by exact_mod_cast hh1))
    have hpart2 : ∑ m ∈ Finset.Icc (2 * h + 1) N, (h : ℝ) / ((m : ℝ) * ((m - h : ℕ) : ℝ)) ≤
        1 := by
      have hbd : ∑ m ∈ Finset.Icc (2 * h + 1) N, (h : ℝ) / ((m : ℝ) * ((m - h : ℕ) : ℝ)) ≤
          ∑ m ∈ Finset.Icc (2 * h + 1) N,
            2 * (h : ℝ) * ((((m - 1 : ℕ) : ℝ)⁻¹) - ((m : ℝ)⁻¹)) := by
        refine Finset.sum_le_sum fun m hm ↦ ?_
        have hmem := Finset.mem_Icc.mp hm
        have hm1 : 1 ≤ m - 1 := by omega
        have hmp : (0 : ℝ) < m := Nat.cast_pos.mpr (by omega)
        have hmhp : (0 : ℝ) < (m - h : ℕ) := Nat.cast_pos.mpr (by omega)
        have hm1p : (0 : ℝ) < (m - 1 : ℕ) := Nat.cast_pos.mpr (by omega)
        have hmh : (m : ℝ) ≤ 2 * ((m - h : ℕ) : ℝ) := by
          exact_mod_cast (by omega : m ≤ 2 * (m - h))
        have hmm : ((m - 1 : ℕ) : ℝ) ≤ (m : ℝ) := by exact_mod_cast (by omega : m - 1 ≤ m)
        have hsub : (((m - 1 : ℕ) : ℝ)⁻¹) - ((m : ℝ)⁻¹) =
            1 / ((m : ℝ) * ((m - 1 : ℕ) : ℝ)) := by
          have hm_cast : (m : ℝ) = ((m - 1 : ℕ) : ℝ) + 1 := by
            exact_mod_cast (show m = m - 1 + 1 by omega)
          field_simp [hmp.ne', hm1p.ne']
          rw [hm_cast]; ring
        have hprod : (m : ℝ) * ((m - 1 : ℕ) : ℝ) ≤ 2 * ((m : ℝ) * ((m - h : ℕ) : ℝ)) := by
          nlinarith
        rw [hsub, mul_one_div, div_le_div_iff₀ (mul_pos hmp hmhp) (mul_pos hmp hm1p)]
        nlinarith [show (0 : ℝ) < h from Nat.cast_pos.mpr hh1, hprod]
      have htel : ∑ m ∈ Finset.Icc (2 * h + 1) N,
            2 * (h : ℝ) * ((((m - 1 : ℕ) : ℝ)⁻¹) - ((m : ℝ)⁻¹)) =
          2 * (h : ℝ) * (((2 * h : ℕ) : ℝ)⁻¹ - (N : ℝ)⁻¹) := by
        rw [← Finset.mul_sum, sum_Icc_inv_pred_sub_inv (by omega) hh2]
      refine hbd.trans (htel.trans_le ?_)
      have hp : (0 : ℝ) < h := Nat.cast_pos.mpr hh1
      have hNp : (0 : ℝ) ≤ (N : ℝ)⁻¹ := by positivity
      calc 2 * (h : ℝ) * (((2 * h : ℕ) : ℝ)⁻¹ - (N : ℝ)⁻¹)
          ≤ 2 * (h : ℝ) * ((2 * (h : ℝ))⁻¹ - 0) := by push_cast; gcongr
        _ = 1 := by field_simp [hp.ne']; ring
    linarith [htri, htri_rhs, hpart1, hpart2]
  have ht2 : ‖∑ n ∈ Finset.Icc 1 h, f (n : ℤ) / (n : ℂ)‖ ≤ 1 + Real.log (h : ℝ) := by
    calc ‖∑ n ∈ Finset.Icc 1 h, f (n : ℤ) / (n : ℂ)‖
        ≤ ∑ n ∈ Finset.Icc 1 h, ‖f (n : ℤ) / (n : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ n ∈ Finset.Icc 1 h, ((n : ℝ)⁻¹) := Finset.sum_le_sum fun n hn ↦ by
            rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
            exact mul_le_of_le_one_left (by positivity) (hf n)
      _ = harmonicSum (h : ℝ) := by rw [harmonicSum_def, Nat.floor_natCast]
      _ ≤ 1 + Real.log (h : ℝ) := harmonicSum_le_one_add_log (by exact_mod_cast hh1)
  have ht3 : ‖∑ n ∈ Finset.Icc (N - h + 1) N, f ((n : ℤ) + h) / (n : ℂ)‖ ≤ 2 := by
    have htri : ‖∑ n ∈ Finset.Icc (N - h + 1) N, f ((n : ℤ) + h) / (n : ℂ)‖ ≤
        ∑ _n ∈ Finset.Icc (N - h + 1) N, (2 : ℝ) / (N : ℝ) := by
      refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n hn ↦ ?_)
      have hmem := Finset.mem_Icc.mp hn
      have hn1 : 1 ≤ n := by omega
      have hN_le : (N : ℝ) ≤ 2 * (n : ℝ) := by exact_mod_cast (by omega : N ≤ 2 * n)
      rw [norm_div, Complex.norm_natCast]
      calc ‖f ((n : ℤ) + h)‖ / (n : ℝ) ≤ 1 / (n : ℝ) :=
            div_le_div_of_nonneg_right (hf _) (Nat.cast_nonneg n)
        _ ≤ 2 / (N : ℝ) := by
            rw [div_le_div_iff₀ (Nat.cast_pos.mpr hn1) (Nat.cast_pos.mpr (by omega))]
            linarith
    have hcard : (Finset.Icc (N - h + 1) N).card = h := by rw [Nat.card_Icc]; omega
    rw [Finset.sum_const, hcard, nsmul_eq_mul] at htri
    have hNpos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    have hhN : 2 * (h : ℝ) ≤ N := by exact_mod_cast hh2
    calc _ ≤ (h : ℝ) * (2 / (N : ℝ)) := htri
      _ = (2 * (h : ℝ)) / (N : ℝ) := by ring
      _ ≤ 1 := (div_le_one hNpos).mpr hhN
      _ ≤ 2 := by norm_num
  have hlog_nn : 0 ≤ Real.log (h : ℝ) := Real.log_natCast_nonneg h
  rw [hrew]
  calc ‖_‖ ≤ ‖∑ m ∈ Finset.Icc (h + 1) N, f (m : ℤ) * (((m - h : ℕ) : ℂ)⁻¹ - (m : ℂ)⁻¹)‖ +
          ‖∑ n ∈ Finset.Icc 1 h, f (n : ℤ) / (n : ℂ)‖ +
          ‖∑ n ∈ Finset.Icc (N - h + 1) N, f ((n : ℤ) + h) / (n : ℂ)‖ := by
        linarith [norm_add_le
          ((∑ m ∈ Finset.Icc (h + 1) N, f (m : ℤ) * (((m - h : ℕ) : ℂ)⁻¹ - (m : ℂ)⁻¹)) -
            ∑ n ∈ Finset.Icc 1 h, f (n : ℤ) / (n : ℂ))
          (∑ n ∈ Finset.Icc (N - h + 1) N, f ((n : ℤ) + h) / (n : ℂ)),
          norm_sub_le (∑ m ∈ Finset.Icc (h + 1) N, f (m : ℤ) * (((m - h : ℕ) : ℂ)⁻¹ - (m : ℂ)⁻¹))
            (∑ n ∈ Finset.Icc 1 h, f (n : ℤ) / (n : ℂ))]
    _ ≤ (2 + Real.log (h : ℝ)) + (1 + Real.log (h : ℝ)) + 2 := by linarith
    _ ≤ 5 * (1 + Real.log (h : ℝ)) := by linarith

private lemma log_avg_shift_pos {N h : ℕ} (hN : 2 ≤ N) (hh : 1 ≤ h) {f : ℤ → ℂ}
    (hf : IsOneBounded f) :
    ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) -
        logAvg (intervalIcc N) (fun n ↦ f ((n : ℤ) + h))‖ ≤
      5 * (1 + Real.log (h : ℝ)) / Real.log (N : ℝ) := by
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  by_cases hhN : 2 * h ≤ N
  · have hden : ∑ n ∈ intervalIcc N, ((n : ℂ)⁻¹) = ((harmonicSum (N : ℝ) : ℝ) : ℂ) := by
      rw [harmonicSum_def, Nat.floor_natCast, intervalIcc_def]; push_cast; rfl
    have hH_pos : 0 < harmonicSum (N : ℝ) := harmonicSum_pos (by exact_mod_cast (by omega : 1 ≤ N))
    have hlog_le_H : Real.log (N : ℝ) ≤ harmonicSum (N : ℝ) :=
      log_le_harmonicSum (by exact_mod_cast (by omega : 1 ≤ N))
    rw [logAvg_def, logAvg_def, ← sub_div, hden, norm_div, Complex.norm_real,
      Real.norm_of_nonneg hH_pos.le, intervalIcc_def]
    have hnum := sum_Icc_shift_pos_diff_le hh hhN hf
    rw [norm_sub_rev] at hnum
    exact (div_le_div_of_nonneg_right hnum hH_pos.le).trans
      (div_le_div_of_nonneg_left (by positivity) hlogN_pos hlog_le_H)
  · have hh_gt : (N : ℝ) / 2 < h := by
      have : N < 2 * h := by omega
      have : (N : ℝ) < 2 * (h : ℝ) := by exact_mod_cast this
      linarith
    have hlog_cmp : Real.log (N : ℝ) ≤ 1 + Real.log (h : ℝ) := by
      have h1 : Real.log ((N : ℝ) / 2) ≤ Real.log (h : ℝ) :=
        Real.log_le_log (by positivity) hh_gt.le
      rw [Real.log_div (by positivity) (by norm_num)] at h1
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have htriv : ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) -
        logAvg (intervalIcc N) (fun n ↦ f ((n : ℤ) + h))‖ ≤ 2 := by
      have h1 := norm_logAvg_le (intervalIcc N) (fun _ hn ↦ (mem_intervalIcc.mp hn).1)
        (fun n ↦ f (n : ℤ)) zero_le_one fun n _ ↦ hf n
      have h2 := norm_logAvg_le (intervalIcc N) (fun _ hn ↦ (mem_intervalIcc.mp hn).1)
        (fun n ↦ f ((n : ℤ) + h)) zero_le_one fun n _ ↦ hf _
      linarith [norm_sub_le (logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)))
        (logAvg (intervalIcc N) (fun n ↦ f ((n : ℤ) + h)))]
    have hratio : (1 : ℝ) ≤ (1 + Real.log (h : ℝ)) / Real.log (N : ℝ) :=
      (one_le_div hlogN_pos).mpr hlog_cmp
    calc ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) -
            logAvg (intervalIcc N) (fun n ↦ f ((n : ℤ) + h))‖
        ≤ 2 := htriv
      _ ≤ 5 * 1 := by norm_num
      _ ≤ 5 * ((1 + Real.log (h : ℝ)) / Real.log (N : ℝ)) := by gcongr
      _ = 5 * (1 + Real.log (h : ℝ)) / Real.log (N : ℝ) := by ring

/-- Logarithmic average shift invariance:
$\|\mathbb{E}_{n \in [N]}^{\log} f(n) - \mathbb{E}_{n \in [N]}^{\log} f(n + h)\| \ll
(1 + \log |h|) / \log N$ for $N \ge 2$ and $h \ne 0$. -/
theorem log_avg_shift :
    ∃ C > 0, ∀ {N : ℕ}, 2 ≤ N → ∀ {f : ℤ → ℂ}, IsOneBounded f → ∀ {h : ℤ}, h ≠ 0 →
      ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) -
          logAvg (intervalIcc N) (fun n ↦ f ((n : ℤ) + h))‖ ≤
        C * (1 + Real.log (h.natAbs : ℝ)) / Real.log (N : ℝ) := by
  refine ⟨5, by norm_num, fun {N} hN {f} hf {h} hh ↦ ?_⟩
  have hnat : 1 ≤ h.natAbs := Int.natAbs_pos.mpr hh
  by_cases hhpos : 0 ≤ h
  · have hh_eq : (h.natAbs : ℤ) = h := Int.natAbs_of_nonneg hhpos
    calc ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) -
            logAvg (intervalIcc N) (fun n ↦ f ((n : ℤ) + h))‖
        = ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) -
            logAvg (intervalIcc N) (fun n ↦ f ((n : ℤ) + (h.natAbs : ℕ)))‖ := by
              rw [← hh_eq]; rfl
      _ ≤ 5 * (1 + Real.log (h.natAbs : ℝ)) / Real.log (N : ℝ) :=
            log_avg_shift_pos hN hnat hf
  · push Not at hhpos
    have hsub : h = -(h.natAbs : ℤ) := by omega
    let g : ℤ → ℂ := fun n ↦ f (n + h)
    have hg : IsOneBounded g := hf.shift h
    have hshift : (fun n : ℕ ↦ g ((n : ℤ) + (h.natAbs : ℕ))) = fun n : ℕ ↦ f (n : ℤ) := by
      ext n
      dsimp [g]
      rw [hsub]
      simp only [Int.natAbs_neg, Int.natAbs_natCast]
      ring_nf
    have hbound := log_avg_shift_pos hN hnat hg
    rw [hshift] at hbound
    rw [norm_sub_rev]
    exact hbound

/-! ### 3. Residue-Class Splitting and Frobenius Coin Lemma -/

/-- Residue-class splitting for logarithmic averages:
$\|\mathbb{E}_{a \in \{0,\dots,q-1\}} \mathbb{E}_{n \in [N]}^{\log} f(qn + a) -
\mathbb{E}_{n \in [N]}^{\log} f(n)\| \ll (1 + \log q) / \log N$. -/
theorem residue_split :
    ∃ C > 0, ∀ {N q : ℕ}, 2 ≤ N → 1 ≤ q → ∀ {f : ℤ → ℂ}, IsOneBounded f →
      ‖unifAvg (Finset.range q) (fun a ↦
          logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * (n : ℤ) + (a : ℤ)))) -
          logAvg (intervalIcc N) (fun n ↦ f (n : ℤ))‖ ≤
        C * (1 + Real.log (q : ℝ)) / Real.log (N : ℝ) := by
  refine ⟨8, by norm_num, fun {N q} hN hq {f} hf ↦ ?_⟩
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rcases eq_or_lt_of_le hq with rfl | hq2
  · have hlhs : unifAvg (Finset.range 1) (fun a ↦
        logAvg (intervalIcc N) (fun n ↦ f (((1 : ℕ) : ℤ) * (n : ℤ) + (a : ℤ)))) =
        logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) := by
      simp [unifAvg_def]
    rw [hlhs, sub_self, norm_zero]
    positivity
  by_cases hqN : N < q
  · have hlog_lt : Real.log (N : ℝ) ≤ Real.log (q : ℝ) :=
      Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast hqN.le)
    have h1 : ‖unifAvg (Finset.range q) (fun a ↦
        logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * (n : ℤ) + (a : ℤ))))‖ ≤ 1 :=
      norm_unifAvg_le _ _ zero_le_one fun _ _ ↦
        norm_logAvg_le _ (fun _ hn ↦ (mem_intervalIcc.mp hn).1) _ zero_le_one fun _ _ ↦ hf _
    have h2 : ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ))‖ ≤ 1 :=
      norm_logAvg_le _ (fun _ hn ↦ (mem_intervalIcc.mp hn).1) _ zero_le_one fun _ _ ↦ hf _
    have htri : ‖unifAvg (Finset.range q) (fun a ↦
        logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * (n : ℤ) + (a : ℤ)))) -
        logAvg (intervalIcc N) (fun n ↦ f (n : ℤ))‖ ≤ 2 :=
      (norm_sub_le _ _).trans (by linarith)
    have hratio : 1 ≤ (1 + Real.log (q : ℝ)) / Real.log (N : ℝ) :=
      (one_le_div hlogN_pos).mpr (by linarith)
    calc ‖unifAvg (Finset.range q) (fun a ↦
            logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * (n : ℤ) + (a : ℤ)))) -
            logAvg (intervalIcc N) (fun n ↦ f (n : ℤ))‖
        ≤ 2 := htri
      _ ≤ 8 * 1 := by norm_num
      _ ≤ 8 * ((1 + Real.log (q : ℝ)) / Real.log (N : ℝ)) := by gcongr
      _ = 8 * (1 + Real.log (q : ℝ)) / Real.log (N : ℝ) := by ring
  push Not at hqN
  have hden_eq : ∑ n ∈ intervalIcc N, ((n : ℂ)⁻¹) = ((harmonicSum (N : ℝ) : ℝ) : ℂ) := by
    rw [harmonicSum_def, Nat.floor_natCast, intervalIcc_def]; push_cast; rfl
  have hHN_pos : 0 < harmonicSum (N : ℝ) :=
    harmonicSum_pos (by exact_mod_cast (by omega : 1 ≤ N))
  have hlog_le_H : Real.log (N : ℝ) ≤ harmonicSum (N : ℝ) :=
    log_le_harmonicSum (by exact_mod_cast (by omega : 1 ≤ N))
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  let mid : ℂ := ((harmonicSum (N : ℝ) : ℂ)⁻¹) *
    ∑ a ∈ Finset.range q, ∑ n ∈ intervalIcc N, f ((q : ℤ) * n + a) / ((q : ℂ) * n + a)
  have hrew : unifAvg (Finset.range q) (fun a ↦
      logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n + a))) =
      ((harmonicSum (N : ℝ) : ℂ)⁻¹) *
        ∑ a ∈ Finset.range q, ∑ n ∈ intervalIcc N, f ((q : ℤ) * n + a) / ((q : ℂ) * n) := by
    rw [unifAvg_def, Finset.card_range]
    simp_rw [logAvg_def, hden_eq, div_eq_mul_inv]
    rw [Finset.mul_sum]
    calc ∑ a ∈ Finset.range q, (q : ℂ)⁻¹ *
            ((∑ n ∈ intervalIcc N, f ((q : ℤ) * n + a) * (n : ℂ)⁻¹) *
              (harmonicSum (N : ℝ) : ℂ)⁻¹)
        = ∑ a ∈ Finset.range q, (harmonicSum (N : ℝ) : ℂ)⁻¹ *
            ∑ n ∈ intervalIcc N, f ((q : ℤ) * n + a) * ((q : ℂ) * n)⁻¹ := by
          refine Finset.sum_congr rfl fun a _ ↦ ?_
          rw [show (q : ℂ)⁻¹ * ((∑ n ∈ intervalIcc N, f ((q : ℤ) * n + a) * (n : ℂ)⁻¹) *
                (harmonicSum (N : ℝ) : ℂ)⁻¹) =
              (harmonicSum (N : ℝ) : ℂ)⁻¹ * ((q : ℂ)⁻¹ *
                ∑ n ∈ intervalIcc N, f ((q : ℤ) * n + a) * (n : ℂ)⁻¹) by ring]
          congr 1
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [mul_inv]; ring
      _ = (harmonicSum (N : ℝ) : ℂ)⁻¹ * ∑ a ∈ Finset.range q, ∑ n ∈ intervalIcc N,
            f ((q : ℤ) * n + a) * ((q : ℂ) * n)⁻¹ := (Finset.mul_sum _ _ _).symm
  have hstep1 : ‖unifAvg (Finset.range q) (fun a ↦
      logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n + a))) - mid‖ ≤
      2 / harmonicSum (N : ℝ) := by
    rw [hrew]
    dsimp [mid]
    rw [← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv, Complex.norm_real,
      Real.norm_of_nonneg hHN_pos.le, ← div_eq_inv_mul]
    refine div_le_div_of_nonneg_right ?_ hHN_pos.le
    calc ‖∑ a ∈ Finset.range q, (∑ n ∈ intervalIcc N, f ((q : ℤ) * n + a) / ((q : ℂ) * n) -
            ∑ n ∈ intervalIcc N, f ((q : ℤ) * n + a) / ((q : ℂ) * n + a))‖
        ≤ ∑ a ∈ Finset.range q, ‖∑ n ∈ intervalIcc N, f ((q : ℤ) * n + a) / ((q : ℂ) * n) -
            ∑ n ∈ intervalIcc N, f ((q : ℤ) * n + a) / ((q : ℂ) * n + a)‖ := norm_sum_le _ _
      _ ≤ ∑ a ∈ Finset.range q, ∑ n ∈ intervalIcc N,
            ‖f ((q : ℤ) * n + a) * (1 / ((q : ℂ) * n) - 1 / ((q : ℂ) * n + a))‖ := by
            refine Finset.sum_le_sum fun a _ ↦ ?_
            rw [← Finset.sum_sub_distrib]
            refine (norm_sum_le _ _).trans (Finset.sum_le_sum fun n _ ↦ ?_)
            ring_nf; exact le_rfl
      _ ≤ ∑ a ∈ Finset.range q, ∑ n ∈ intervalIcc N, ((q : ℝ)⁻¹ * (1 / ((n : ℝ) ^ 2))) := by
            refine Finset.sum_le_sum fun a ha ↦ Finset.sum_le_sum fun n hn ↦ ?_
            have ha_lt : a < q := Finset.mem_range.mp ha
            have hn1 : 1 ≤ n := (mem_intervalIcc.mp hn).1
            have hdiff : (1 / ((q : ℂ) * n) - 1 / ((q : ℂ) * n + a)) =
                (((a : ℝ) / (((q : ℝ) * n) * ((q : ℝ) * n + a)) : ℝ) : ℂ) := by
              have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hn0 : (n : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have hqna : ((q : ℂ) * n + a) ≠ 0 := by
                have hpos : 0 < q * n + a :=
                  add_pos_of_pos_of_nonneg (Nat.mul_pos (by omega) hn1) (Nat.zero_le a)
                exact_mod_cast hpos.ne'
              push_cast
              field_simp [hq0, hn0, hqna]
              ring
            rw [norm_mul, hdiff, Complex.norm_real, Real.norm_of_nonneg (by positivity)]
            refine (mul_le_of_le_one_left (by positivity) (hf _)).trans ?_
            have hqn_le : (q : ℝ) * n ≤ (q : ℝ) * n + a := by linarith [Nat.cast_nonneg (α := ℝ) a]
            have ha_le : (a : ℝ) ≤ q := by exact_mod_cast ha_lt.le
            have hnp : (0 : ℝ) < n := Nat.cast_pos.mpr hn1
            calc (a : ℝ) / (((q : ℝ) * n) * ((q : ℝ) * n + a))
                ≤ (q : ℝ) / (((q : ℝ) * n) * ((q : ℝ) * n)) :=
                  div_le_div₀ (Nat.cast_nonneg q) ha_le (by positivity)
                    (mul_le_mul_of_nonneg_left hqn_le (by positivity))
              _ = (q : ℝ)⁻¹ * (1 / (n : ℝ) ^ 2) := by
                  field_simp [hq_pos.ne', hnp.ne']
      _ = ∑ n ∈ intervalIcc N, (1 / ((n : ℝ) ^ 2)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul, ← Finset.mul_sum,
              ← mul_assoc, mul_inv_cancel₀ hq_pos.ne', one_mul]
      _ ≤ 2 := by
            rw [intervalIcc_def]
            have h1 : Finset.Icc 1 N = insert 1 (Finset.Icc 2 N) := by
              ext n; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
            rw [h1, Finset.sum_insert (by simp)]
            have h2 : ∑ n ∈ Finset.Icc 2 N, (1 / ((n : ℝ) ^ 2)) ≤
                ∑ n ∈ Finset.Icc 2 N, ((((n - 1 : ℕ) : ℝ)⁻¹) - ((n : ℝ)⁻¹)) := by
              refine Finset.sum_le_sum fun n hn ↦ ?_
              have hn2 : 2 ≤ n := (Finset.mem_Icc.mp hn).1
              have hcast : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
                exact_mod_cast (show n = n - 1 + 1 by omega)
              have h10 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              have h20 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
              rw [sub_inv_eq_add_div hn2, hcast, div_le_div_iff₀ (by positivity) (by positivity)]
              nlinarith [show (0 : ℝ) < ((n - 1 : ℕ) : ℝ) from Nat.cast_pos.mpr (by omega)]
            have htel : ∑ n ∈ Finset.Icc 2 N, ((((n - 1 : ℕ) : ℝ)⁻¹) - ((n : ℝ)⁻¹)) =
                1 - (N : ℝ)⁻¹ := by
              simpa using sum_Icc_inv_pred_sub_inv (a := 1) (b := N) le_rfl (by omega)
            linarith [h2, htel, show (0 : ℝ) ≤ (N : ℝ)⁻¹ by positivity,
              show (1 / (1 : ℝ) ^ 2) = 1 by norm_num]
  have hmid_rew : mid = ((harmonicSum (N : ℝ) : ℂ)⁻¹) *
      ∑ m ∈ Finset.Icc q (q * N + (q - 1)), f (m : ℤ) / (m : ℂ) := by
    dsimp [mid]
    congr 1
    rw [← Finset.sum_product']
    refine Finset.sum_bij (fun p _ ↦ q * p.2 + p.1) (fun p hp ↦ ?_)
      (fun p₁ hp₁ p₂ hp₂ h12 ↦ ?_) (fun m hm ↦ ?_) (fun p _ ↦ by push_cast; ring)
    · rw [Finset.mem_product, Finset.mem_range, mem_intervalIcc] at hp
      rw [Finset.mem_Icc]
      have hlo : q ≤ q * p.2 := Nat.le_mul_of_pos_right q hp.2.1
      have hhi : q * p.2 ≤ q * N := Nat.mul_le_mul_left q hp.2.2
      omega
    · rw [Finset.mem_product, Finset.mem_range, mem_intervalIcc] at hp₁ hp₂
      have hm1 : (q * p₁.2 + p₁.1) / q = p₁.2 := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp₁.1, add_zero]
      have hm2 : (q * p₂.2 + p₂.1) / q = p₂.2 := by
        rw [Nat.mul_add_div (by omega), Nat.div_eq_of_lt hp₂.1, add_zero]
      have hqeq : p₁.2 = p₂.2 := by rw [← hm1, ← hm2, h12]
      rw [hqeq] at h12
      exact Prod.ext (by omega) hqeq
    · rw [Finset.mem_Icc] at hm
      refine ⟨(m % q, m / q),
        Finset.mem_product.mpr ⟨Finset.mem_range.mpr (Nat.mod_lt m hq), ?_⟩, ?_⟩
      · rw [mem_intervalIcc]
        have hm_div_le : m / q ≤ N := by
          by_contra! hgt
          have h1 : q * (N + 1) ≤ q * (m / q) := Nat.mul_le_mul_left q hgt
          have h2 : q * (m / q) ≤ m := Nat.mul_div_le m q
          have h3 : q * N + (q - 1) < q * (N + 1) := by rw [mul_add, mul_one]; omega
          omega
        exact ⟨Nat.div_pos hm.1 hq, hm_div_le⟩
      · exact Nat.div_add_mod m q
  have hstep2 : ‖mid - logAvg (intervalIcc N) (fun n ↦ f (n : ℤ))‖ ≤
      (6 + 2 * Real.log (q : ℝ)) / harmonicSum (N : ℝ) := by
    rw [hmid_rew, logAvg_def, hden_eq, intervalIcc_def, div_eq_inv_mul, ← mul_sub, norm_mul,
      norm_inv, Complex.norm_real, Real.norm_of_nonneg hHN_pos.le, ← div_eq_inv_mul]
    refine div_le_div_of_nonneg_right ?_ hHN_pos.le
    let S1 := Finset.Icc q (q * N + (q - 1))
    let S2 := Finset.Icc 1 N
    have hdiff_set : ∑ m ∈ S1, f (m : ℤ) / (m : ℂ) - ∑ n ∈ S2, f (n : ℤ) / (n : ℂ) =
        ∑ m ∈ S1 \ S2, f (m : ℤ) / (m : ℂ) - ∑ n ∈ S2 \ S1, f (n : ℤ) / (n : ℂ) := by
      have hs1 : ∑ m ∈ S1, f (m : ℤ) / (m : ℂ) =
          ∑ x ∈ S1 ∩ S2, f (x : ℤ) / (x : ℂ) + ∑ m ∈ S1 \ S2, f (m : ℤ) / (m : ℂ) := by
        rw [← Finset.sum_sdiff (Finset.inter_subset_left (s₁ := S1) (s₂ := S2))]
        have hset : S1 \ (S1 ∩ S2) = S1 \ S2 := by ext x; simp
        rw [hset, add_comm]
      have hs2 : ∑ n ∈ S2, f (n : ℤ) / (n : ℂ) =
          ∑ x ∈ S1 ∩ S2, f (x : ℤ) / (x : ℂ) + ∑ n ∈ S2 \ S1, f (n : ℤ) / (n : ℂ) := by
        rw [← Finset.sum_sdiff (Finset.inter_subset_right (s₁ := S1) (s₂ := S2))]
        have hset : S2 \ (S1 ∩ S2) = S2 \ S1 := by ext x; simp
        rw [hset, add_comm]
      rw [hs1, hs2]
      ring
    have hb1 : ‖∑ m ∈ S1 \ S2, f (m : ℤ) / (m : ℂ)‖ ≤
        ∑ m ∈ Finset.Icc (N + 1) (q * N + (q - 1)), ((m : ℝ)⁻¹) := by
      have hsub : S1 \ S2 ⊆ Finset.Icc (N + 1) (q * N + (q - 1)) := fun m hm ↦ by
        simp only [S1, S2, Finset.mem_sdiff, Finset.mem_Icc] at hm ⊢; omega
      calc ‖∑ m ∈ S1 \ S2, f (m : ℤ) / (m : ℂ)‖
          ≤ ∑ m ∈ S1 \ S2, ‖f (m : ℤ) / (m : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ m ∈ S1 \ S2, ((m : ℝ)⁻¹) := Finset.sum_le_sum fun m _ ↦ by
              rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
              exact mul_le_of_le_one_left (by positivity) (hf _)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have hb2 : ‖∑ n ∈ S2 \ S1, f (n : ℤ) / (n : ℂ)‖ ≤ ∑ n ∈ Finset.Icc 1 (q - 1), ((n : ℝ)⁻¹) := by
      have hN_le : N ≤ q * N + (q - 1) := by
        have : N ≤ q * N := Nat.le_mul_of_pos_left N hq
        omega
      have hsub : S2 \ S1 ⊆ Finset.Icc 1 (q - 1) := fun n hn ↦ by
        simp only [S1, S2, Finset.mem_sdiff, Finset.mem_Icc] at hn ⊢; omega
      calc ‖∑ n ∈ S2 \ S1, f (n : ℤ) / (n : ℂ)‖
          ≤ ∑ n ∈ S2 \ S1, ‖f (n : ℤ) / (n : ℂ)‖ := norm_sum_le _ _
        _ ≤ ∑ n ∈ S2 \ S1, ((n : ℝ)⁻¹) := Finset.sum_le_sum fun n _ ↦ by
              rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
              exact mul_le_of_le_one_left (by positivity) (hf _)
        _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    have hsum1 : ∑ m ∈ Finset.Icc (N + 1) (q * N + (q - 1)), ((m : ℝ)⁻¹) ≤
        3 + Real.log (q : ℝ) := by
      have hN_le : N ≤ q * N + (q - 1) := by
        have : N ≤ q * N := Nat.le_mul_of_pos_left N hq
        omega
      have hsub := harmonicSum_sub_le (k := (N : ℝ)) (m := ((q * N + (q - 1) : ℕ) : ℝ))
        (by exact_mod_cast (by omega : 1 ≤ N)) (by exact_mod_cast hN_le)
      have hdiff_eq : harmonicSum ((q * N + (q - 1) : ℕ) : ℝ) - harmonicSum (N : ℝ) =
          ∑ m ∈ Finset.Icc (N + 1) (q * N + (q - 1)), ((m : ℝ)⁻¹) := by
        rw [harmonicSum_def, harmonicSum_def, Nat.floor_natCast, Nat.floor_natCast]
        have hsp : Finset.Icc 1 (q * N + (q - 1)) =
            Finset.Icc 1 N ∪ Finset.Icc (N + 1) (q * N + (q - 1)) := by
          ext m; simp only [Finset.mem_Icc, Finset.mem_union]; omega
        have hdj : Disjoint (Finset.Icc 1 N) (Finset.Icc (N + 1) (q * N + (q - 1))) := by
          rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
        rw [hsp, Finset.sum_union hdj]; ring
      have hrat : ((q * N + (q - 1) : ℕ) : ℝ) / (N : ℝ) ≤ 2 * (q : ℝ) := by
        rw [div_le_iff₀ (Nat.cast_pos.mpr (by omega))]
        have hq_sub : q - 1 ≤ q := Nat.sub_le q 1
        have hq_mul : q ≤ q * N := Nat.le_mul_of_pos_right q (by omega)
        have h2mul : 2 * q * N = q * N + q * N := by ring
        exact_mod_cast (show q * N + (q - 1) ≤ 2 * q * N by omega)
      have hlog_bd : Real.log (((q * N + (q - 1) : ℕ) : ℝ) / (N : ℝ)) ≤
          Real.log 2 + Real.log (q : ℝ) := by
        calc Real.log (((q * N + (q - 1) : ℕ) : ℝ) / (N : ℝ))
            ≤ Real.log (2 * (q : ℝ)) := Real.log_le_log (by positivity) hrat
          _ = Real.log 2 + Real.log (q : ℝ) := Real.log_mul (by norm_num) hq_pos.ne'
      have h2N : 2 / (N : ℝ) ≤ 1 := (div_le_one (Nat.cast_pos.mpr (by omega))).mpr
        (by exact_mod_cast hN)
      have hlog2 : Real.log 2 ≤ 1 := by
        linarith [Real.log_le_sub_one_of_pos (by norm_num : (0 : ℝ) < 2)]
      linarith
    have hsum2 : ∑ n ∈ Finset.Icc 1 (q - 1), ((n : ℝ)⁻¹) ≤ 1 + Real.log (q : ℝ) := by
      have h1 : ∑ n ∈ Finset.Icc 1 (q - 1), ((n : ℝ)⁻¹) ≤ harmonicSum (q : ℝ) := by
        rw [harmonicSum_def, Nat.floor_natCast]
        exact Finset.sum_le_sum_of_subset_of_nonneg (Finset.Icc_subset_Icc_right (Nat.sub_le q 1))
          fun _ _ _ ↦ by positivity
      exact h1.trans (harmonicSum_le_one_add_log (by exact_mod_cast hq))
    rw [hdiff_set]
    linarith [norm_sub_le (∑ m ∈ S1 \ S2, f (m : ℤ) / (m : ℂ))
      (∑ n ∈ S2 \ S1, f (n : ℤ) / (n : ℂ))]
  have hlogq_nn : 0 ≤ Real.log (q : ℝ) := Real.log_natCast_nonneg q
  calc ‖unifAvg (Finset.range q) (fun a ↦
          logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n + a))) -
          logAvg (intervalIcc N) (fun n ↦ f (n : ℤ))‖
      ≤ ‖unifAvg (Finset.range q) (fun a ↦
          logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n + a))) - mid‖ +
          ‖mid - logAvg (intervalIcc N) (fun n ↦ f (n : ℤ))‖ :=
        norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ ≤ 2 / harmonicSum (N : ℝ) + (6 + 2 * Real.log (q : ℝ)) / harmonicSum (N : ℝ) := by gcongr
    _ = (8 + 2 * Real.log (q : ℝ)) / harmonicSum (N : ℝ) := by ring
    _ ≤ (8 * (1 + Real.log (q : ℝ))) / Real.log (N : ℝ) :=
          div_le_div₀ (by positivity) (by linarith) hlogN_pos hlog_le_H
    _ = 8 * (1 + Real.log (q : ℝ)) / Real.log (N : ℝ) := by ring
where
  sub_inv_eq_add_div {n : ℕ} (hn : 2 ≤ n) :
      ((((n - 1 : ℕ) : ℝ)⁻¹) - ((n : ℝ)⁻¹)) = 1 / ((n : ℝ) * ((n - 1 : ℕ) : ℝ)) := by
    have hcast : (n : ℝ) = ((n - 1 : ℕ) : ℝ) + 1 := by
      exact_mod_cast (show n = n - 1 + 1 by omega)
    have h1 : (n : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    have h2 : ((n - 1 : ℕ) : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    field_simp [h1, h2]
    rw [hcast]; ring

/-- Coprime progression averaging:
$\|\mathbb{E}_{n \in [N]}^{\log} \mathbb{E}_{h \in [H]} f(qn + bh) -
\mathbb{E}_{n \in [N]}^{\log} f(n)\| \ll \frac{1 + \log q + \log(bH)}{\log N} + \frac{q}{H}$. -/
theorem frobenius_coin :
    ∃ C > 0, ∀ {N q b H : ℕ}, 2 ≤ N → 1 ≤ q → 1 ≤ b → 1 ≤ H → Nat.Coprime q b →
      ∀ {f : ℤ → ℂ}, IsOneBounded f →
        ‖logAvg (intervalIcc N) (fun n ↦
            unifAvg (intervalIcc H) (fun h ↦ f ((q : ℤ) * n + (b : ℤ) * h))) -
            logAvg (intervalIcc N) (fun n ↦ f (n : ℤ))‖ ≤
          C * ((1 + Real.log (q : ℝ) + Real.log ((b * H : ℕ) : ℝ)) / Real.log (N : ℝ) +
            (q : ℝ) / H) := by
  obtain ⟨C_shift, hCshift_pos, hshift⟩ := log_avg_shift
  obtain ⟨C_res, hCres_pos, hres⟩ := residue_split
  refine ⟨max (2 + C_shift + C_res) 2, by positivity, fun {N q b H} hN hq hb hH hcop {f} hf ↦ ?_⟩
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hterm_nn : 0 ≤ (1 + Real.log (q : ℝ) + Real.log ((b * H : ℕ) : ℝ)) / Real.log (N : ℝ) := by
    have := Real.log_natCast_nonneg q
    have := Real.log_natCast_nonneg (b * H)
    positivity
  by_cases hHq : H < q
  · have htriv : ‖logAvg (intervalIcc N) (fun n ↦
        unifAvg (intervalIcc H) (fun h ↦ f ((q : ℤ) * n + (b : ℤ) * h))) -
        logAvg (intervalIcc N) (fun n ↦ f (n : ℤ))‖ ≤ 2 := by
      have h1 := norm_logAvg_le (intervalIcc N) (fun _ hn ↦ (mem_intervalIcc.mp hn).1)
        (fun n ↦ unifAvg (intervalIcc H) (fun h ↦ f ((q : ℤ) * n + (b : ℤ) * h)))
        zero_le_one fun n _ ↦ norm_unifAvg_le (intervalIcc H)
          (fun h ↦ f ((q : ℤ) * n + (b : ℤ) * h)) zero_le_one fun _ _ ↦ hf _
      have h2 := norm_logAvg_le (intervalIcc N) (fun _ hn ↦ (mem_intervalIcc.mp hn).1)
        (fun n ↦ f (n : ℤ)) zero_le_one fun _ _ ↦ hf _
      linarith [norm_sub_le (logAvg (intervalIcc N) (fun n ↦
        unifAvg (intervalIcc H) (fun h ↦ f ((q : ℤ) * n + (b : ℤ) * h))))
        (logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)))]
    have hqH : (1 : ℝ) ≤ (q : ℝ) / H :=
      (one_le_div (Nat.cast_pos.mpr hH)).mpr (by exact_mod_cast hHq.le)
    have hmax : 2 ≤ max (2 + C_shift + C_res) 2 := le_max_right _ _
    nlinarith
  push Not at hHq
  let Htilde : ℕ := q * (H / q)
  have hHdiv : 1 ≤ H / q := Nat.div_pos hHq hq
  have hHtilde_pos : 1 ≤ Htilde := Nat.mul_pos hq hHdiv
  have hHtilde_le : Htilde ≤ H := Nat.mul_div_le H q
  have hH_rem : H - Htilde < q := by
    have := Nat.div_add_mod H q
    have := Nat.mod_lt H hq
    dsimp [Htilde]; omega
  have htrunc : ‖logAvg (intervalIcc N) (fun n ↦
      unifAvg (intervalIcc H) (fun h ↦ f ((q : ℤ) * n + (b : ℤ) * h))) -
      logAvg (intervalIcc N) (fun n ↦
        unifAvg (intervalIcc Htilde) (fun h ↦ f ((q : ℤ) * n + (b : ℤ) * h)))‖ ≤
      2 * (q : ℝ) / H := by
    rw [← logAvg_sub]
    refine norm_logAvg_le (intervalIcc N) (fun _ hn ↦ (mem_intervalIcc.mp hn).1) _
      (by positivity) fun n _ ↦ ?_
    let S := intervalIcc H
    let T := intervalIcc Htilde
    have hTS : T ⊆ S := Finset.Icc_subset_Icc_right hHtilde_le
    have hcard_S : S.card = H := card_intervalIcc H
    have hcard_T : T.card = Htilde := card_intervalIcc Htilde
    have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
    have hHt_pos : (0 : ℝ) < Htilde := Nat.cast_pos.mpr hHtilde_pos
    have hdiff_unif : unifAvg S (fun h ↦ f ((q : ℤ) * n + (b : ℤ) * h)) -
        unifAvg T (fun h ↦ f ((q : ℤ) * n + (b : ℤ) * h)) =
        (((H : ℂ)⁻¹) - ((Htilde : ℂ)⁻¹)) *
          ∑ h ∈ T, f ((q : ℤ) * n + (b : ℤ) * h) +
        ((H : ℂ)⁻¹) * ∑ h ∈ S \ T, f ((q : ℤ) * n + (b : ℤ) * h) := by
      rw [unifAvg_def, unifAvg_def, hcard_S, hcard_T, ← Finset.sum_sdiff hTS]
      ring
    rw [hdiff_unif]
    have ht1 : ‖(((H : ℂ)⁻¹) - ((Htilde : ℂ)⁻¹)) *
        ∑ h ∈ T, f ((q : ℤ) * n + (b : ℤ) * h)‖ ≤ ((H - Htilde : ℕ) : ℝ) / H := by
      have hinv : (((H : ℂ)⁻¹) - ((Htilde : ℂ)⁻¹)) =
          (-(((H - Htilde : ℕ) : ℝ) / ((H : ℝ) * Htilde) : ℝ) : ℂ) := by
        have hH_cast : (H : ℂ) = (Htilde : ℂ) + ((H - Htilde : ℕ) : ℂ) := by
          exact_mod_cast (show H = Htilde + (H - Htilde) by omega)
        have hHc0 : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        have hHtc0 : (Htilde : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
        push_cast
        field_simp [hHc0, hHtc0]
        rw [hH_cast]; ring
      rw [norm_mul, hinv, Complex.norm_neg_natCast_helper, Complex.norm_real,
        Real.norm_of_nonneg (by positivity)]
      have hsumT : ‖∑ h ∈ T, f ((q : ℤ) * n + (b : ℤ) * h)‖ ≤ (Htilde : ℝ) := by
        calc ‖∑ h ∈ T, f ((q : ℤ) * n + (b : ℤ) * h)‖
            ≤ ∑ h ∈ T, ‖f ((q : ℤ) * n + (b : ℤ) * h)‖ := norm_sum_le _ _
          _ ≤ ∑ _h ∈ T, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hf _
          _ = (Htilde : ℝ) := by simp [hcard_T]
      calc (((H - Htilde : ℕ) : ℝ) / ((H : ℝ) * Htilde)) * ‖∑ h ∈ T, _‖
          ≤ (((H - Htilde : ℕ) : ℝ) / ((H : ℝ) * Htilde)) * (Htilde : ℝ) := by gcongr
        _ = ((H - Htilde : ℕ) : ℝ) / (H : ℝ) := by field_simp [hHt_pos.ne']
    have ht2 : ‖((H : ℂ)⁻¹) * ∑ h ∈ S \ T, f ((q : ℤ) * n + (b : ℤ) * h)‖ ≤
        ((H - Htilde : ℕ) : ℝ) / H := by
      have hcard_ST : (S \ T).card = H - Htilde := by
        rw [Finset.card_sdiff_of_subset hTS, hcard_S, hcard_T]
      rw [norm_mul, norm_inv, Complex.norm_natCast, ← div_eq_inv_mul]
      refine div_le_div_of_nonneg_right ?_ hH_pos.le
      calc ‖∑ h ∈ S \ T, f ((q : ℤ) * n + (b : ℤ) * h)‖
          ≤ ∑ h ∈ S \ T, ‖f ((q : ℤ) * n + (b : ℤ) * h)‖ := norm_sum_le _ _
        _ ≤ ∑ _h ∈ S \ T, (1 : ℝ) := Finset.sum_le_sum fun _ _ ↦ hf _
        _ = ((H - Htilde : ℕ) : ℝ) := by simp [hcard_ST]
    have hrem : ((H - Htilde : ℕ) : ℝ) ≤ q := by exact_mod_cast hH_rem.le
    calc ‖(((H : ℂ)⁻¹) - ((Htilde : ℂ)⁻¹)) * ∑ h ∈ T, f ((q : ℤ) * n + (b : ℤ) * h) +
            ((H : ℂ)⁻¹) * ∑ h ∈ S \ T, f ((q : ℤ) * n + (b : ℤ) * h)‖
        ≤ ‖(((H : ℂ)⁻¹) - ((Htilde : ℂ)⁻¹)) * ∑ h ∈ T, f ((q : ℤ) * n + (b : ℤ) * h)‖ +
            ‖((H : ℂ)⁻¹) * ∑ h ∈ S \ T, f ((q : ℤ) * n + (b : ℤ) * h)‖ := norm_add_le _ _
      _ ≤ ((H - Htilde : ℕ) : ℝ) / H + ((H - Htilde : ℕ) : ℝ) / H := by linarith
      _ ≤ (q : ℝ) / H + (q : ℝ) / H := by gcongr
      _ = 2 * (q : ℝ) / H := by ring
  let step2Avg : ℂ := unifAvg (intervalIcc Htilde) (fun h ↦
    logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n + ((b * h % q : ℕ) : ℤ))))
  have hswap : logAvg (intervalIcc N) (fun n ↦
      unifAvg (intervalIcc Htilde) (fun h ↦ f ((q : ℤ) * n + (b : ℤ) * h))) =
      unifAvg (intervalIcc Htilde) (fun h ↦
        logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n + (b : ℤ) * h))) := by
    simp_rw [logAvg_def, unifAvg_def, div_eq_mul_inv]
    calc (∑ n ∈ intervalIcc N, ((#(intervalIcc Htilde) : ℂ)⁻¹ *
            ∑ h ∈ intervalIcc Htilde, f ((q : ℤ) * n + (b : ℤ) * h)) * (n : ℂ)⁻¹) *
            (∑ n ∈ intervalIcc N, ((n : ℂ)⁻¹))⁻¹
        = ((#(intervalIcc Htilde) : ℂ)⁻¹ * ∑ n ∈ intervalIcc N, ∑ h ∈ intervalIcc Htilde,
            f ((q : ℤ) * n + (b : ℤ) * h) * (n : ℂ)⁻¹) *
            (∑ n ∈ intervalIcc N, ((n : ℂ)⁻¹))⁻¹ := by
          congr 1; rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun n _ ↦ ?_
          rw [mul_assoc, Finset.sum_mul]
      _ = ((#(intervalIcc Htilde) : ℂ)⁻¹ * ∑ h ∈ intervalIcc Htilde, ∑ n ∈ intervalIcc N,
            f ((q : ℤ) * n + (b : ℤ) * h) * (n : ℂ)⁻¹) *
            (∑ n ∈ intervalIcc N, ((n : ℂ)⁻¹))⁻¹ := by
          rw [Finset.sum_comm]
      _ = (#(intervalIcc Htilde) : ℂ)⁻¹ * ∑ h ∈ intervalIcc Htilde,
            (∑ n ∈ intervalIcc N, f ((q : ℤ) * n + (b : ℤ) * h) * (n : ℂ)⁻¹) *
              (∑ n ∈ intervalIcc N, ((n : ℂ)⁻¹))⁻¹ := by
          rw [mul_assoc, ← Finset.sum_mul, ← mul_assoc]
  have hshift_h : ‖unifAvg (intervalIcc Htilde) (fun h ↦
      logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n + (b : ℤ) * h))) - step2Avg‖ ≤
      C_shift * (1 + Real.log ((b * H : ℕ) : ℝ)) / Real.log (N : ℝ) := by
    dsimp [step2Avg]
    rw [unifAvg_def, unifAvg_def, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv,
      Complex.norm_natCast, card_intervalIcc, ← div_eq_inv_mul]
    have hnum_sum :
        ‖∑ h ∈ intervalIcc Htilde, (logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n + (b : ℤ) * h)) -
          logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n + ((b * h % q : ℕ) : ℤ))))‖ ≤
        (Htilde : ℝ) * (C_shift * (1 + Real.log ((b * H : ℕ) : ℝ)) / Real.log (N : ℝ)) := by
      calc ‖∑ h ∈ intervalIcc Htilde,
            (logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n + (b : ℤ) * h)) -
              logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n + ((b * h % q : ℕ) : ℤ))))‖
          ≤ ∑ h ∈ intervalIcc Htilde,
              ‖logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n + (b : ℤ) * h)) -
                logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n + ((b * h % q : ℕ) : ℤ)))‖ :=
            norm_sum_le _ _
        _ ≤ ∑ _h ∈ intervalIcc Htilde,
              C_shift * (1 + Real.log ((b * H : ℕ) : ℝ)) / Real.log (N : ℝ) := by
              refine Finset.sum_le_sum fun h hh ↦ ?_
              let σ : ℕ := b * h / q
              let g : ℤ → ℂ := fun n ↦ f ((q : ℤ) * n + ((b * h % q : ℕ) : ℤ))
              have hg : IsOneBounded g := fun n ↦ hf _
              have hdecomp : ∀ n : ℤ, f ((q : ℤ) * n + (b : ℤ) * h) = g (n + (σ : ℤ)) := fun n ↦ by
                dsimp [g, σ]
                congr 1
                have hdiv : q * (b * h / q) + b * h % q = b * h := Nat.div_add_mod (b * h) q
                have : (q : ℤ) * ((b * h / q : ℕ) : ℤ) + ((b * h % q : ℕ) : ℤ) = (b : ℤ) * h := by
                  exact_mod_cast hdiv
                linarith
              by_cases hσ : σ = 0
              · have heq : (fun n : ℕ ↦ f ((q : ℤ) * n + (b : ℤ) * h)) =
                    (fun n : ℕ ↦ f ((q : ℤ) * n + ((b * h % q : ℕ) : ℤ))) := by
                  ext n
                  rw [hdecomp n, hσ, Nat.cast_zero, add_zero]
                rw [heq, sub_self, norm_zero]
                have := Real.log_natCast_nonneg (b * H)
                positivity
              · have hb_rew : (fun n : ℕ ↦ f ((q : ℤ) * n + (b : ℤ) * h)) =
                    fun n : ℕ ↦ g ((n : ℤ) + (σ : ℤ)) := funext fun n ↦ hdecomp n
                have ha_rew : (fun n : ℕ ↦ f ((q : ℤ) * n + ((b * h % q : ℕ) : ℤ))) =
                    fun n : ℕ ↦ g (n : ℤ) := rfl
                rw [hb_rew, ha_rew, norm_sub_rev]
                have hs := hshift hN hg (h := (σ : ℤ)) (by exact_mod_cast hσ)
                have hσ_le : (σ : ℝ) ≤ ((b * H : ℕ) : ℝ) := by
                  have h1 : h ≤ H := (mem_intervalIcc.mp hh).2.trans hHtilde_le
                  have h2 : σ ≤ b * H :=
                    (Nat.div_le_self (b * h) q).trans (Nat.mul_le_mul_left b h1)
                  exact_mod_cast h2
                have hσ_pos : 0 < (σ : ℝ) := Nat.cast_pos.mpr (Nat.pos_of_ne_zero hσ)
                have hlog_le : Real.log ((σ : ℤ).natAbs : ℝ) ≤ Real.log ((b * H : ℕ) : ℝ) := by
                  simpa using Real.log_le_log hσ_pos hσ_le
                refine hs.trans ?_
                gcongr
        _ = (Htilde : ℝ) * (C_shift * (1 + Real.log ((b * H : ℕ) : ℝ)) / Real.log (N : ℝ)) := by
              rw [Finset.sum_const, card_intervalIcc, nsmul_eq_mul]
    calc ‖∑ h ∈ intervalIcc Htilde,
            (logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n + (b : ℤ) * h)) -
              logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n + ((b * h % q : ℕ) : ℤ))))‖ /
            (Htilde : ℝ)
        ≤ ((Htilde : ℝ) * (C_shift * (1 + Real.log ((b * H : ℕ) : ℝ)) / Real.log (N : ℝ))) /
            (Htilde : ℝ) := div_le_div_of_nonneg_right hnum_sum (Nat.cast_nonneg _)
      _ = C_shift * (1 + Real.log ((b * H : ℕ) : ℝ)) / Real.log (N : ℝ) := by
            field_simp [Nat.cast_ne_zero.mpr (by omega : Htilde ≠ 0)]
  have hstep2_eq : step2Avg = unifAvg (Finset.range q) (fun a ↦
      logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n + a))) := by
    dsimp [step2Avg]
    rw [unifAvg_def, unifAvg_def, card_intervalIcc, Finset.card_range]
    have hsplit : intervalIcc Htilde =
        (Finset.range (H / q)).biUnion (fun m ↦ Finset.Icc (m * q + 1) (m * q + q)) := by
      ext h
      simp only [mem_intervalIcc, Finset.mem_biUnion, Finset.mem_range, Finset.mem_Icc]
      constructor
      · rintro ⟨hh1, hh2⟩
        refine ⟨(h - 1) / q, ?_, ?_, ?_⟩
        · have : h - 1 < q * (H / q) := by dsimp [Htilde] at hh2; omega
          exact Nat.div_lt_of_lt_mul this
        · have hle := Nat.div_mul_le_self (h - 1) q
          omega
        · have hdm := Nat.div_add_mod' (h - 1) q
          have hml := Nat.mod_lt (h - 1) hq
          omega
      · rintro ⟨m, hm, hlo, hhi⟩
        refine ⟨by omega, ?_⟩
        calc h ≤ m * q + q := hhi
          _ = (m + 1) * q := by ring
          _ ≤ (H / q) * q := Nat.mul_le_mul_right q hm
          _ = Htilde := by dsimp [Htilde]; ring
    have hdisj : Set.PairwiseDisjoint (Finset.range (H / q) : Set ℕ)
        (fun m ↦ Finset.Icc (m * q + 1) (m * q + q)) := by
      intro m₁ _ m₂ _ hne
      change Disjoint _ _
      rw [Finset.disjoint_left]
      intro x hx1 hx2
      rw [Finset.mem_Icc] at hx1 hx2
      rcases lt_or_gt_of_ne hne with hlt | hlt
      · have hle : m₁ * q + q ≤ m₂ * q := by
          simpa [Nat.add_mul] using Nat.mul_le_mul_right q hlt
        omega
      · have hle : m₂ * q + q ≤ m₁ * q := by
          simpa [Nat.add_mul] using Nat.mul_le_mul_right q hlt
        omega
    rw [hsplit, Finset.sum_biUnion hdisj]
    have hblock : ∀ m ∈ Finset.range (H / q),
        ∑ h ∈ Finset.Icc (m * q + 1) (m * q + q),
          logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n + ((b * h % q : ℕ) : ℤ))) =
        ∑ a ∈ Finset.range q, logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n + a)) := by
      intro m _
      refine Finset.sum_bij (fun h _ ↦ b * h % q) (fun h _ ↦ Finset.mem_range.mpr (Nat.mod_lt _ hq))
        (fun h₁ hh₁ h₂ hh₂ hmod ↦ ?_) (fun a ha ↦ ?_) (fun _ _ ↦ rfl)
      · rw [Finset.mem_Icc] at hh₁ hh₂
        have hcongr : b * h₁ ≡ b * h₂ [MOD q] := hmod
        have hh_congr : h₁ ≡ h₂ [MOD q] := hcongr.cancel_left_of_coprime hcop
        rw [Nat.ModEq] at hh_congr
        have h1 : h₁ - (m * q + 1) < q := by omega
        have h2 : h₂ - (m * q + 1) < q := by omega
        have hsub_mod : (h₁ - (m * q + 1)) % q = (h₂ - (m * q + 1)) % q := by
          have hs1 : h₁ = (h₁ - (m * q + 1)) + (m * q + 1) := by omega
          have hs2 : h₂ = (h₂ - (m * q + 1)) + (m * q + 1) := by omega
          exact Nat.ModEq.add_right_cancel' (m * q + 1) (by rw [← hs1, ← hs2]; exact hh_congr)
        rw [Nat.mod_eq_of_lt h1, Nat.mod_eq_of_lt h2] at hsub_mod
        omega
      · let inv_b : ℕ := ((Int.gcdA (b : ℤ) (q : ℤ)) % (q : ℤ)).toNat
        have hinv : (b * inv_b) % q = 1 % q := by
          have hbez : (1 : ℤ) =
              (b : ℤ) * Int.gcdA (b : ℤ) (q : ℤ) + (q : ℤ) * Int.gcdB (b : ℤ) (q : ℤ) := by
            have hg : Int.gcd (b : ℤ) (q : ℤ) = 1 := by
              simpa [Int.gcd_natCast_natCast] using hcop.symm.gcd_eq_one
            have := Int.gcd_eq_gcd_ab (b : ℤ) (q : ℤ)
            rw [hg, Nat.cast_one] at this
            exact this
          have hqZ : (0 : ℤ) < q := by exact_mod_cast hq
          have hmod_nonneg : 0 ≤ Int.gcdA (b : ℤ) (q : ℤ) % (q : ℤ) :=
            Int.emod_nonneg _ hqZ.ne'
          have hinvZ : (inv_b : ℤ) = Int.gcdA (b : ℤ) (q : ℤ) % (q : ℤ) :=
            Int.toNat_of_nonneg hmod_nonneg
          have hmodEq : ((b : ℤ) * (inv_b : ℤ)) % (q : ℤ) = (1 : ℤ) % (q : ℤ) := by
            calc ((b : ℤ) * (inv_b : ℤ)) % (q : ℤ)
                = ((b : ℤ) * (Int.gcdA (b : ℤ) (q : ℤ) % (q : ℤ))) % (q : ℤ) := by rw [hinvZ]
              _ = ((b : ℤ) * Int.gcdA (b : ℤ) (q : ℤ)) % (q : ℤ) := by
                    rw [Int.mul_emod, Int.emod_emod, ← Int.mul_emod]
              _ = (1 - (q : ℤ) * Int.gcdB (b : ℤ) (q : ℤ)) % (q : ℤ) := by
                    congr 1; linarith
              _ = ((1 : ℤ) + (q : ℤ) * (-Int.gcdB (b : ℤ) (q : ℤ))) % (q : ℤ) := by
                    congr 1; ring
              _ = (1 : ℤ) % (q : ℤ) := Int.add_mul_emod_self_left _ _ _
          exact_mod_cast hmodEq
        let t : ℕ := (a * inv_b) % q
        have ht_lt : t < q := Nat.mod_lt _ hq
        let r : ℕ := if m * q + 1 ≤ m * q + t then m * q + t else (m + 1) * q + t
        have hr_mem : r ∈ Finset.Icc (m * q + 1) (m * q + q) := by
          rw [Finset.mem_Icc]
          dsimp [r]
          split_ifs with hcond
          · exact ⟨hcond, by omega⟩
          · have : t = 0 := by omega
            rw [this, add_zero, add_mul, one_mul]
            omega
        refine ⟨r, hr_mem, ?_⟩
        have hr_mod : r % q = t := by
          dsimp [r]
          split_ifs <;> simp [Nat.add_mod, Nat.mod_eq_of_lt ht_lt]
        have h1 : b * r ≡ b * t [MOD q] :=
          Nat.ModEq.mul_left b (hr_mod.trans (Nat.mod_eq_of_lt ht_lt).symm)
        have h2 : b * t ≡ b * (a * inv_b) [MOD q] :=
          Nat.ModEq.mul_left b (Nat.mod_modEq (a * inv_b) q)
        have h3 : a * (b * inv_b) ≡ a * 1 [MOD q] := Nat.ModEq.mul_left a hinv
        have h4 : b * r ≡ a [MOD q] := by
          refine h1.trans (h2.trans ?_)
          simpa [Nat.mul_left_comm] using h3
        exact Eq.trans h4 (Nat.mod_eq_of_lt (Finset.mem_range.mp ha))
    have hsum_eq :
        ∑ m ∈ Finset.range (H / q), ∑ h ∈ Finset.Icc (m * q + 1) (m * q + q),
            logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n + ((b * h % q : ℕ) : ℤ))) =
          ((H / q : ℕ) : ℂ) *
            ∑ a ∈ Finset.range q, logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n + a)) := by
      calc ∑ m ∈ Finset.range (H / q), ∑ h ∈ Finset.Icc (m * q + 1) (m * q + q),
              logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n + ((b * h % q : ℕ) : ℤ)))
          = ∑ _m ∈ Finset.range (H / q),
              ∑ a ∈ Finset.range q, logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n + a)) :=
            Finset.sum_congr rfl fun m hm ↦ hblock m hm
        _ = ((H / q : ℕ) : ℂ) *
              ∑ a ∈ Finset.range q, logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n + a)) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
    have hsum_rew :
        (∑ m ∈ Finset.range (H / q), ∑ h ∈ Finset.Icc (m * q + 1) (m * q + q),
            logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n + (b : ℤ) * (h : ℤ) % (q : ℤ)))) =
          ∑ m ∈ Finset.range (H / q), ∑ h ∈ Finset.Icc (m * q + 1) (m * q + q),
            logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n + ((b * h % q : ℕ) : ℤ))) := by
      refine Finset.sum_congr rfl fun m _ ↦ Finset.sum_congr rfl fun h _ ↦ ?_
      congr 1
    rw [hsum_rew]
    rw [hsum_eq]
    have hHt_cast : (Htilde : ℂ) = ((H / q : ℕ) : ℂ) * (q : ℂ) := by
      dsimp [Htilde]; push_cast; ring
    have hHq0 : ((H / q : ℕ) : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hHt_cast, mul_inv, ← mul_assoc]
    field_simp [hHq0]
  have hstep2_res : ‖step2Avg - logAvg (intervalIcc N) (fun n ↦ f (n : ℤ))‖ ≤
      C_res * (1 + Real.log (q : ℝ)) / Real.log (N : ℝ) := by
    rw [hstep2_eq]
    exact hres hN hq hf
  have hlog_add_le : 1 + Real.log (q : ℝ) ≤ 1 + Real.log (q : ℝ) + Real.log ((b * H : ℕ) : ℝ) := by
    linarith [Real.log_natCast_nonneg (b * H)]
  have hlog_bH_le : 1 + Real.log ((b * H : ℕ) : ℝ) ≤
      1 + Real.log (q : ℝ) + Real.log ((b * H : ℕ) : ℝ) := by
    linarith [Real.log_natCast_nonneg q]
  calc ‖logAvg (intervalIcc N) (fun n ↦
          unifAvg (intervalIcc H) (fun h ↦ f ((q : ℤ) * n + (b : ℤ) * h))) -
          logAvg (intervalIcc N) (fun n ↦ f (n : ℤ))‖
      ≤ ‖logAvg (intervalIcc N) (fun n ↦
            unifAvg (intervalIcc H) (fun h ↦ f ((q : ℤ) * n + (b : ℤ) * h))) -
            logAvg (intervalIcc N) (fun n ↦
              unifAvg (intervalIcc Htilde) (fun h ↦ f ((q : ℤ) * n + (b : ℤ) * h)))‖ +
          ‖unifAvg (intervalIcc Htilde) (fun h ↦
              logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n + (b : ℤ) * h))) - step2Avg‖ +
          ‖step2Avg - logAvg (intervalIcc N) (fun n ↦ f (n : ℤ))‖ := by
        rw [← hswap]
        linarith [norm_sub_le_norm_sub_add_norm_sub
          (logAvg (intervalIcc N) (fun n ↦
            unifAvg (intervalIcc H) (fun h ↦ f ((q : ℤ) * n + (b : ℤ) * h))))
          (logAvg (intervalIcc N) (fun n ↦
            unifAvg (intervalIcc Htilde) (fun h ↦ f ((q : ℤ) * n + (b : ℤ) * h))))
          (logAvg (intervalIcc N) (fun n ↦ f (n : ℤ))),
          norm_sub_le_norm_sub_add_norm_sub
          (logAvg (intervalIcc N) (fun n ↦
            unifAvg (intervalIcc Htilde) (fun h ↦ f ((q : ℤ) * n + (b : ℤ) * h))))
          step2Avg
          (logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)))]
    _ ≤ 2 * (q : ℝ) / H + C_shift * (1 + Real.log ((b * H : ℕ) : ℝ)) / Real.log (N : ℝ) +
          C_res * (1 + Real.log (q : ℝ)) / Real.log (N : ℝ) := by linarith
    _ ≤ 2 * ((q : ℝ) / H) +
          C_shift * ((1 + Real.log (q : ℝ) + Real.log ((b * H : ℕ) : ℝ)) / Real.log (N : ℝ)) +
          C_res * ((1 + Real.log (q : ℝ) + Real.log ((b * H : ℕ) : ℝ)) / Real.log (N : ℝ)) := by
        rw [show 2 * (q : ℝ) / H = 2 * ((q : ℝ) / H) by ring]
        simp_rw [mul_div_assoc]
        gcongr
    _ ≤ max (2 + C_shift + C_res) 2 *
          ((1 + Real.log (q : ℝ) + Real.log ((b * H : ℕ) : ℝ)) / Real.log (N : ℝ) +
            (q : ℝ) / H) := by
        have hm1 : 2 ≤ max (2 + C_shift + C_res) 2 := le_max_right _ _
        have hm2 : C_shift + C_res ≤ max (2 + C_shift + C_res) 2 :=
          le_trans (by linarith) (le_max_left _ _)
        have hqH_nn : 0 ≤ (q : ℝ) / H := by positivity
        nlinarith
where
  Complex.norm_neg_natCast_helper (x : ℂ) : ‖-x‖ = ‖x‖ := norm_neg x

end Papers.arxiv_2511_09365
