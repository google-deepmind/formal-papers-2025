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

public import Papers.arxiv_2511_09365.Averages

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Tactic.Positivity

/-!
# Dilation, Elliott's Inequality, and Iterated Logarithmic Averages

This module develops multiplicative averaging tools from Appendix A of Green and Sawhney
(`arXiv:2511.09365v2`), establishing:
- logarithmic dilation invariance (`logAvg_dilate`);
- the logarithmic Elliott inequality (`elliot_logAvg`) together with a
  self-contained proof of the second-moment prime orthogonality estimate;
- iterated logarithmic averages (`iterLogAvg`) and the multi-factor iterated Elliott inequality
  (`elliot_logAvg_fin`).

## Main declarations

* `unifAvg_ofReal`, `logAvg_unifAvg_comm`: basic real-valued and Fubini identities for `unifAvg`
  and `logAvg`.
* `logAvg_dilate`, `logAvg_dilate_mul`: logarithmic average under prime/integer dilations.
* `elliot_logAvg`: logarithmic Elliott inequality.
* `iterLogAvg`, `elliot_logAvg_fin`: iterated logarithmic averages over finite prime families.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`), Appendix A:
* `\label{lem:dilate}`: `logAvg_dilate`, `logAvg_dilate_mul`.
* `\label{lem:Elliot}`: `elliot_logAvg`, `elliot_logAvg_fin`.

## Formalization Notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2511_09365

open Finset

/-! ### 0. Average Interchange Helpers -/

/-- `unifAvg` of a real-valued function cast to `ℂ`. -/
theorem unifAvg_ofReal {α : Type*} (S : Finset α) (f : α → ℝ) :
    unifAvg S (fun x ↦ (f x : ℂ)) =
      ((((S.card : ℝ)⁻¹ * ∑ x ∈ S, f x) : ℝ) : ℂ) := by
  rw [unifAvg_def]
  push_cast
  rfl

/-- Interchange of `logAvg` and `unifAvg`. -/
theorem logAvg_unifAvg_comm {β : Type*} (S : Finset ℕ) (T : Finset β)
    (g : ℕ → β → ℂ) :
    logAvg S (fun n ↦ unifAvg T (fun h ↦ g n h)) =
      unifAvg T (fun h ↦ logAvg S (fun n ↦ g n h)) := by
  simp only [logAvg_def, unifAvg_def, div_eq_mul_inv, Finset.mul_sum, Finset.sum_mul]
  rw [Finset.sum_comm]
  refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun n _ ↦ ?_
  ring

/-! ### 1. Dilation Invariance of Logarithmic Averages -/

private lemma sum_Icc_dilate_eq {N q : ℕ} (hq : 1 ≤ q) (f : ℤ → ℂ) :
    ∑ n ∈ intervalIcc N, (if q ∣ n then (q : ℂ) * f ((n / q : ℕ) : ℤ) else 0) / (n : ℂ) =
      ∑ m ∈ intervalIcc (N / q), f (m : ℤ) / (m : ℂ) := by
  have hite : ∀ n : ℕ, (if q ∣ n then (q : ℂ) * f ((n / q : ℕ) : ℤ) else 0) / (n : ℂ) =
      if q ∣ n then (q : ℂ) * f ((n / q : ℕ) : ℤ) / (n : ℂ) else 0 := fun n ↦ by
    split_ifs <;> simp
  simp_rw [hite, ← Finset.sum_filter (p := fun n ↦ q ∣ n)]
  refine Finset.sum_bij (fun n _ ↦ n / q) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ h12 ↦ ?_)
    (fun m hm ↦ ?_) (fun n hn ↦ ?_)
  · rw [Finset.mem_filter, mem_intervalIcc] at hn
    rw [mem_intervalIcc]
    refine ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hq, Nat.div_le_div_right hn.1.2⟩
  · rw [Finset.mem_filter] at hn₁ hn₂
    calc n₁ = q * (n₁ / q) := (Nat.mul_div_cancel' hn₁.2).symm
      _ = q * (n₂ / q) := by rw [h12]
      _ = n₂ := Nat.mul_div_cancel' hn₂.2
  · rw [mem_intervalIcc] at hm
    refine ⟨q * m, Finset.mem_filter.mpr ⟨mem_intervalIcc.mpr ⟨?_, ?_⟩, dvd_mul_right q m⟩, ?_⟩
    · exact Nat.mul_pos hq hm.1
    · exact (Nat.mul_le_mul_left q hm.2).trans (Nat.mul_div_le N q)
    · exact Nat.mul_div_cancel_left m hq
  · rw [Finset.mem_filter] at hn
    have hndiv : (n : ℂ) = (q : ℂ) * ((n / q : ℕ) : ℂ) := by
      exact_mod_cast (Nat.mul_div_cancel' hn.2).symm
    have hq0 : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hndiv]
    field_simp [hq0]

/-- Logarithmic dilation invariance:
$\|\mathbb{E}_{n \in [N]}^{\log}(f(n) - q\mathbf{1}_{q\mid n} f(n/q))\| \ll \frac{\log q}{\log N}$
for $N \ge 2$, $q \ge 1$, and $1$-bounded $f$. -/
theorem logAvg_dilate :
    ∃ C > 0, ∀ {N q : ℕ}, 2 ≤ N → 1 ≤ q → ∀ {f : ℤ → ℂ}, IsOneBounded f →
      ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ) -
          if q ∣ n then (q : ℂ) * f ((n / q : ℕ) : ℤ) else 0)‖ ≤
        C * Real.log (q : ℝ) / Real.log (N : ℝ) := by
  refine ⟨6, by norm_num, fun {N q} hN hq {f} hf ↦ ?_⟩
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  rcases eq_or_lt_of_le hq with rfl | hq2
  · have hz : (fun n : ℕ ↦ f (n : ℤ) -
        if 1 ∣ n then ((1 : ℕ) : ℂ) * f ((n / 1 : ℕ) : ℤ) else 0) = fun _ ↦ 0 := by
      ext n; simp
    rw [hz]
    simp [logAvg_def]
  have hlogq_ge : Real.log 2 ≤ Real.log (q : ℝ) :=
    Real.log_le_log (by norm_num) (by exact_mod_cast hq2)
  have hlog2_gt : (1 / 2 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hden_eq : ∑ n ∈ intervalIcc N, ((n : ℂ)⁻¹) = ((harmonicSum (N : ℝ) : ℝ) : ℂ) := by
    rw [harmonicSum_def, Nat.floor_natCast, intervalIcc_def]; push_cast; rfl
  have hHN_pos : 0 < harmonicSum (N : ℝ) :=
    harmonicSum_pos (by exact_mod_cast (by omega : 1 ≤ N))
  have hlog_le_H : Real.log (N : ℝ) ≤ harmonicSum (N : ℝ) :=
    log_le_harmonicSum (by exact_mod_cast (by omega : 1 ≤ N))
  by_cases hqN : N < q
  · have hdiv0 : N / q = 0 := Nat.div_eq_of_lt hqN
    have hndiv : ∀ n ∈ intervalIcc N, ¬ (q ∣ n) := fun n hn hdiv ↦ by
      have hn' := mem_intervalIcc.mp hn
      have := Nat.le_of_dvd hn'.1 hdiv
      omega
    have hnorm : ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ) -
        if q ∣ n then (q : ℂ) * f ((n / q : ℕ) : ℤ) else 0)‖ ≤ 1 := by
      refine norm_logAvg_le (intervalIcc N) (fun _ hn ↦ (mem_intervalIcc.mp hn).1) _
        zero_le_one fun n hn ↦ ?_
      rw [ite_eq_right_iff.mpr (fun hc ↦ False.elim (hndiv n hn hc)), sub_zero]
      exact hf _
    have hratio : 1 ≤ Real.log (q : ℝ) / Real.log (N : ℝ) :=
      (one_le_div hlogN_pos).mpr (Real.log_le_log (by exact_mod_cast (by omega : 0 < N))
        (by exact_mod_cast hqN.le))
    calc ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ) -
            if q ∣ n then (q : ℂ) * f ((n / q : ℕ) : ℤ) else 0)‖
        ≤ 1 := hnorm
      _ ≤ 6 * (1 : ℝ) := by norm_num
      _ ≤ 6 * (Real.log (q : ℝ) / Real.log (N : ℝ)) := by gcongr
      _ = 6 * Real.log (q : ℝ) / Real.log (N : ℝ) := by ring
  push Not at hqN
  have hM_pos : 1 ≤ N / q := Nat.div_pos hqN (by omega)
  rw [logAvg_def, hden_eq]
  have hnum_eq : ∑ n ∈ intervalIcc N, (f (n : ℤ) -
      if q ∣ n then (q : ℂ) * f ((n / q : ℕ) : ℤ) else 0) / (n : ℂ) =
      ∑ m ∈ Finset.Icc (N / q + 1) N, f (m : ℤ) / (m : ℂ) := by
    simp_rw [sub_div, Finset.sum_sub_distrib, sum_Icc_dilate_eq hq f]
    have hsplit : intervalIcc N = intervalIcc (N / q) ∪ Finset.Icc (N / q + 1) N := by
      ext m; simp only [mem_intervalIcc, Finset.mem_union, Finset.mem_Icc]
      have : N / q ≤ N := Nat.div_le_self N q
      omega
    have hdisj : Disjoint (intervalIcc (N / q)) (Finset.Icc (N / q + 1) N) := by
      rw [Finset.disjoint_left]; intro m h1 h2
      rw [mem_intervalIcc] at h1; rw [Finset.mem_Icc] at h2; omega
    rw [hsplit, Finset.sum_union hdisj]
    ring
  rw [hnum_eq, norm_div, Complex.norm_real, Real.norm_of_nonneg hHN_pos.le]
  have hnum_bd : ‖∑ m ∈ Finset.Icc (N / q + 1) N, f (m : ℤ) / (m : ℂ)‖ ≤
      harmonicSum (N : ℝ) - harmonicSum ((N / q : ℕ) : ℝ) := by
    have hsum_eq : ∑ m ∈ Finset.Icc (N / q + 1) N, ((m : ℝ)⁻¹) =
        harmonicSum (N : ℝ) - harmonicSum ((N / q : ℕ) : ℝ) := by
      rw [harmonicSum_def, harmonicSum_def, Nat.floor_natCast, Nat.floor_natCast]
      have hsplit : Finset.Icc 1 N = Finset.Icc 1 (N / q) ∪ Finset.Icc (N / q + 1) N := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_union]
        have : N / q ≤ N := Nat.div_le_self N q
        omega
      have hdisj : Disjoint (Finset.Icc 1 (N / q)) (Finset.Icc (N / q + 1) N) := by
        rw [Finset.disjoint_left]; intro m h1 h2; simp only [Finset.mem_Icc] at h1 h2; omega
      rw [hsplit, Finset.sum_union hdisj]; ring
    rw [← hsum_eq]
    calc ‖∑ m ∈ Finset.Icc (N / q + 1) N, f (m : ℤ) / (m : ℂ)‖
        ≤ ∑ m ∈ Finset.Icc (N / q + 1) N, ‖f (m : ℤ) / (m : ℂ)‖ := norm_sum_le _ _
      _ ≤ ∑ m ∈ Finset.Icc (N / q + 1) N, ((m : ℝ)⁻¹) := by
            refine Finset.sum_le_sum fun m _ ↦ ?_
            rw [norm_div, Complex.norm_natCast, div_eq_mul_inv]
            exact mul_le_of_le_one_left (by positivity) (hf _)
  have hdiff_bd := harmonicSum_sub_le (k := ((N / q : ℕ) : ℝ)) (m := (N : ℝ))
    (by exact_mod_cast hM_pos) (by exact_mod_cast Nat.div_le_self N q)
  have hrat : (N : ℝ) / ((N / q : ℕ) : ℝ) ≤ 2 * (q : ℝ) := by
    have hdiv_lt : (N : ℝ) < (q : ℝ) * (((N / q : ℕ) : ℝ) + 1) := by
      have : N < q * (N / q + 1) := Nat.lt_mul_div_succ N (by omega)
      exact_mod_cast this
    have h1 : (N : ℝ) ≤ 2 * (q : ℝ) * ((N / q : ℕ) : ℝ) := by
      have hge1 : (1 : ℝ) ≤ ((N / q : ℕ) : ℝ) := by exact_mod_cast hM_pos
      have hq_nn : (0 : ℝ) ≤ q := Nat.cast_nonneg q
      nlinarith
    rw [div_le_iff₀ (Nat.cast_pos.mpr hM_pos)]
    linarith
  have hlog_bd : Real.log ((N : ℝ) / ((N / q : ℕ) : ℝ)) ≤ Real.log 2 + Real.log (q : ℝ) :=
    (Real.log_le_log (by positivity) hrat).trans_eq (Real.log_mul (by norm_num)
      (Nat.cast_ne_zero.mpr (by omega)))
  have h2k : 2 / ((N / q : ℕ) : ℝ) ≤ 2 :=
    (div_le_iff₀ (Nat.cast_pos.mpr hM_pos)).mpr (by
      have : (1 : ℝ) ≤ ((N / q : ℕ) : ℝ) := by exact_mod_cast hM_pos
      linarith)
  have hlog2_lt : Real.log 2 ≤ 1 := by linarith [Real.log_two_lt_d9]
  have htot : harmonicSum (N : ℝ) - harmonicSum ((N / q : ℕ) : ℝ) ≤ 6 * Real.log (q : ℝ) := by
    have h3 : (3 : ℝ) ≤ 6 * Real.log 2 := by linarith
    linarith
  calc ‖∑ m ∈ Finset.Icc (N / q + 1) N, f (m : ℤ) / (m : ℂ)‖ / harmonicSum (N : ℝ)
      ≤ (harmonicSum (N : ℝ) - harmonicSum ((N / q : ℕ) : ℝ)) / harmonicSum (N : ℝ) :=
          div_le_div_of_nonneg_right hnum_bd hHN_pos.le
    _ ≤ (6 * Real.log (q : ℝ)) / harmonicSum (N : ℝ) :=
          div_le_div_of_nonneg_right htot hHN_pos.le
    _ ≤ (6 * Real.log (q : ℝ)) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlogN_pos hlog_le_H
    _ = 6 * Real.log (q : ℝ) / Real.log (N : ℝ) := by ring

/-- Dilation invariance for scaled functions $n \mapsto f(qn)$ (`\label{lem:dilate}` form used in
Elliott's inequality and the inverse theorem). -/
theorem logAvg_dilate_mul :
    ∃ C > 0, ∀ {N q : ℕ}, 2 ≤ N → 1 ≤ q → ∀ {f : ℤ → ℂ}, IsOneBounded f →
      ‖logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n)) -
          logAvg (intervalIcc N) (fun n ↦ if q ∣ n then (q : ℂ) * f (n : ℤ) else 0)‖ ≤
        C * Real.log (q : ℝ) / Real.log (N : ℝ) := by
  obtain ⟨C, hC, hdil⟩ := logAvg_dilate
  refine ⟨C, hC, fun {N q} hN hq {f} hf ↦ ?_⟩
  let g : ℤ → ℂ := fun m ↦ f ((q : ℤ) * m)
  have hg : IsOneBounded g := hf.comp_mul (q : ℤ)
  have heq : logAvg (intervalIcc N) (fun n ↦ f ((q : ℤ) * n)) -
      logAvg (intervalIcc N) (fun n ↦ if q ∣ n then (q : ℂ) * f (n : ℤ) else 0) =
      logAvg (intervalIcc N) (fun n ↦ g (n : ℤ) -
        if q ∣ n then (q : ℂ) * g ((n / q : ℕ) : ℤ) else 0) := by
    rw [← logAvg_sub]
    refine congrArg (logAvg (intervalIcc N)) (funext fun n ↦ ?_)
    split_ifs with hdiv
    · dsimp [g]
      have hmul : (q : ℤ) * ((n : ℤ) / (q : ℤ)) = (n : ℤ) :=
        Int.mul_ediv_cancel' (Int.natCast_dvd_natCast.mpr hdiv)
      rw [hmul]
    · simp [g]
  rw [heq]
  exact hdil hN hq hg

/-! ### 2. Logarithmic Elliott Inequality -/

private lemma elliot_diag_bound {N : ℕ} (hN : 2 ≤ N) {mcP : Finset ℕ}
    (hP_prime : ∀ p ∈ mcP, p.Prime) :
    ∑ p ∈ mcP, ((p : ℝ) ^ 2)⁻¹ *
        ((logAvg (intervalIcc N) (fun n ↦
          (((if p ∣ n then (p : ℝ) - 1 else (-1 : ℝ)) ^ 2 : ℝ) : ℂ))).re) ≤
      2 * ∑ p ∈ mcP, ((p : ℝ)⁻¹) := by
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun p hp ↦ ?_
  have hp_ge2 : 2 ≤ p := (hP_prime p hp).two_le
  have hp_pos : (0 : ℝ) < p := Nat.cast_pos.mpr (by omega)
  have hden_pos : 0 < ∑ n ∈ intervalIcc N, ((n : ℝ)⁻¹) :=
    Finset.sum_pos (fun n hn ↦ by have := (mem_intervalIcc.mp hn).1; positivity)
      (intervalIcc_nonempty_iff.mpr (by omega))
  have hre : (logAvg (intervalIcc N) (fun n ↦
      (((if p ∣ n then (p : ℝ) - 1 else (-1 : ℝ)) ^ 2 : ℝ) : ℂ))).re =
      (∑ n ∈ intervalIcc N, (if p ∣ n then (p : ℝ) - 1 else (-1 : ℝ)) ^ 2 / (n : ℝ)) /
        (∑ n ∈ intervalIcc N, ((n : ℝ)⁻¹)) := by
    rw [logAvg_ofReal, Complex.ofReal_re]
  rw [hre]
  have hpt : ∀ n : ℕ, (if p ∣ n then (p : ℝ) - 1 else (-1 : ℝ)) ^ 2 ≤
      1 + if p ∣ n then (p : ℝ) ^ 2 else 0 := fun n ↦ by
    split_ifs <;> nlinarith
  have hsum_le : ∑ n ∈ intervalIcc N, (if p ∣ n then (p : ℝ) - 1 else (-1 : ℝ)) ^ 2 / (n : ℝ) ≤
      (∑ n ∈ intervalIcc N, ((n : ℝ)⁻¹)) +
        ∑ n ∈ (intervalIcc N).filter (p ∣ ·), (p : ℝ) ^ 2 / (n : ℝ) := by
    have hsplit : ∑ n ∈ intervalIcc N, (if p ∣ n then (p : ℝ) ^ 2 else (0 : ℝ)) / (n : ℝ) =
        ∑ n ∈ (intervalIcc N).filter (p ∣ ·), (p : ℝ) ^ 2 / (n : ℝ) := by
      have hite : ∀ n : ℕ, (if p ∣ n then (p : ℝ) ^ 2 else (0 : ℝ)) / (n : ℝ) =
          if p ∣ n then (p : ℝ) ^ 2 / (n : ℝ) else 0 := fun n ↦ by
        split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_filter (p := (p ∣ ·))]
    rw [← hsplit, ← Finset.sum_add_distrib]
    refine Finset.sum_le_sum fun n _ ↦ ?_
    have h0 := div_le_div_of_nonneg_right (hpt n) (Nat.cast_nonneg n)
    rw [add_div, one_div] at h0
    exact h0
  have hdiv_sum : ∑ n ∈ (intervalIcc N).filter (p ∣ ·), (p : ℝ) ^ 2 / (n : ℝ) ≤
      (p : ℝ) * ∑ n ∈ intervalIcc N, ((n : ℝ)⁻¹) := by
    have hrew : ∑ n ∈ (intervalIcc N).filter (p ∣ ·), (p : ℝ) ^ 2 / (n : ℝ) =
        (p : ℝ) * ∑ m ∈ intervalIcc (N / p), ((m : ℝ)⁻¹) := by
      rw [Finset.mul_sum]
      refine Finset.sum_bij (fun n _ ↦ n / p) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ h12 ↦ ?_)
        (fun m hm ↦ ?_) (fun n hn ↦ ?_)
      · rw [Finset.mem_filter, mem_intervalIcc] at hn
        rw [mem_intervalIcc]
        exact ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) (by omega), Nat.div_le_div_right hn.1.2⟩
      · rw [Finset.mem_filter] at hn₁ hn₂
        calc n₁ = p * (n₁ / p) := (Nat.mul_div_cancel' hn₁.2).symm
          _ = p * (n₂ / p) := by rw [h12]
          _ = n₂ := Nat.mul_div_cancel' hn₂.2
      · rw [mem_intervalIcc] at hm
        refine ⟨p * m, Finset.mem_filter.mpr ⟨mem_intervalIcc.mpr ⟨Nat.mul_pos (by omega) hm.1,
          (Nat.mul_le_mul_left p hm.2).trans (Nat.mul_div_le N p)⟩, dvd_mul_right p m⟩,
          Nat.mul_div_cancel_left m (by omega)⟩
      · rw [Finset.mem_filter] at hn
        have hcast : (n : ℝ) = (p : ℝ) * ((n / p : ℕ) : ℝ) := by
          exact_mod_cast (Nat.mul_div_cancel' hn.2).symm
        rw [hcast]
        field_simp [hp_pos.ne']
    have hsub : intervalIcc (N / p) ⊆ intervalIcc N :=
      Finset.Icc_subset_Icc_right (Nat.div_le_self N p)
    have hmono : ∑ m ∈ intervalIcc (N / p), ((m : ℝ)⁻¹) ≤ ∑ n ∈ intervalIcc N, ((n : ℝ)⁻¹) :=
      Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    rw [hrew]
    exact mul_le_mul_of_nonneg_left hmono hp_pos.le
  have hquot : (∑ n ∈ intervalIcc N, (if p ∣ n then (p : ℝ) - 1 else (-1 : ℝ)) ^ 2 / (n : ℝ)) /
      (∑ n ∈ intervalIcc N, ((n : ℝ)⁻¹)) ≤ 1 + (p : ℝ) := by
    rw [div_le_iff₀ hden_pos]
    nlinarith
  have h1p : 1 + (p : ℝ) ≤ 2 * (p : ℝ) := by
    have : (2 : ℝ) ≤ p := by exact_mod_cast hp_ge2
    linarith
  calc ((p : ℝ) ^ 2)⁻¹ *
        ((∑ n ∈ intervalIcc N, (if p ∣ n then (p : ℝ) - 1 else (-1 : ℝ)) ^ 2 / (n : ℝ)) /
          (∑ n ∈ intervalIcc N, ((n : ℝ)⁻¹)))
      ≤ ((p : ℝ) ^ 2)⁻¹ * (2 * (p : ℝ)) := by gcongr; exact hquot.trans h1p
    _ = 2 * ((p : ℝ)⁻¹) := by field_simp [hp_pos.ne']

private lemma sum_intervalIcc_dvd_inv_eq {N q : ℕ} (hq : 1 ≤ q) :
    ∑ n ∈ (intervalIcc N).filter (q ∣ ·), ((q : ℝ) / (n : ℝ)) = harmonicSum ((N / q : ℕ) : ℝ) := by
  rw [harmonicSum_def, Nat.floor_natCast, ← intervalIcc_def]
  refine Finset.sum_bij (fun n _ ↦ n / q) (fun n hn ↦ ?_) (fun n₁ hn₁ n₂ hn₂ h12 ↦ ?_)
    (fun m hm ↦ ?_) (fun n hn ↦ ?_)
  · rw [Finset.mem_filter, mem_intervalIcc] at hn
    rw [mem_intervalIcc]
    exact ⟨Nat.div_pos (Nat.le_of_dvd hn.1.1 hn.2) hq, Nat.div_le_div_right hn.1.2⟩
  · rw [Finset.mem_filter] at hn₁ hn₂
    calc n₁ = q * (n₁ / q) := (Nat.mul_div_cancel' hn₁.2).symm
      _ = q * (n₂ / q) := by rw [h12]
      _ = n₂ := Nat.mul_div_cancel' hn₂.2
  · rw [mem_intervalIcc] at hm
    refine ⟨q * m, Finset.mem_filter.mpr ⟨mem_intervalIcc.mpr ⟨Nat.mul_pos hq hm.1,
      (Nat.mul_le_mul_left q hm.2).trans (Nat.mul_div_le N q)⟩, dvd_mul_right q m⟩,
      Nat.mul_div_cancel_left m hq⟩
  · rw [Finset.mem_filter] at hn
    have hcast : (n : ℝ) = (q : ℝ) * ((n / q : ℕ) : ℝ) := by
      exact_mod_cast (Nat.mul_div_cancel' hn.2).symm
    have hq0 : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
    rw [hcast]
    field_simp [hq0]

private lemma elliot_offdiag_bound {N : ℕ} (hN : 16 ≤ N) {P : ℝ} {mcP : Finset ℕ}
    (hP_mem : ∀ p ∈ mcP, p.Prime ∧ (p : ℝ) ≤ P) (hP_small : P ≤ (N : ℝ) ^ (1 / 4 : ℝ))
    {p₁ p₂ : ℕ} (hp₁ : p₁ ∈ mcP) (hp₂ : p₂ ∈ mcP) (hne : p₁ ≠ p₂) :
    (logAvg (intervalIcc N) (fun n ↦
        (((if p₁ ∣ n then (p₁ : ℝ) - 1 else (-1 : ℝ)) *
          (if p₂ ∣ n then (p₂ : ℝ) - 1 else (-1 : ℝ)) : ℝ) : ℂ))).re ≤
      16 * ((p₁ : ℝ) * (p₂ : ℝ)) / ((N : ℝ) * Real.log (N : ℝ)) := by
  have h1 := hP_mem p₁ hp₁
  have h2 := hP_mem p₂ hp₂
  have hcop : Nat.Coprime p₁ p₂ := (h1.1.coprime_iff_not_dvd).mpr fun hdvd ↦
    hne ((Nat.prime_dvd_prime_iff_eq h1.1 h2.1).mp hdvd)
  have hp1_pos : (0 : ℝ) < p₁ := Nat.cast_pos.mpr h1.1.pos
  have hp2_pos : (0 : ℝ) < p₂ := Nat.cast_pos.mpr h2.1.pos
  have hP_pos : 0 < P := hp1_pos.trans_le h1.2
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hp1p2_le : (p₁ : ℝ) * (p₂ : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    calc (p₁ : ℝ) * (p₂ : ℝ) ≤ P * P := mul_le_mul h1.2 h2.2 hp2_pos.le hP_pos.le
      _ ≤ (N : ℝ) ^ (1 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) :=
            mul_le_mul hP_small hP_small (by positivity) (by positivity)
      _ = (N : ℝ) ^ (1 / 2 : ℝ) := by rw [← Real.rpow_add hNp]; norm_num
  have hN_ge_sq : (4 : ℝ) ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
    have h4 : (4 : ℝ) ^ 2 ≤ ((N : ℝ) ^ (1 / 2 : ℝ)) ^ 2 := by
      rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNp.le]
      norm_num; exact_mod_cast hN
    exact le_of_pow_le_pow_left₀ (by norm_num : (2 : ℕ) ≠ 0) (by positivity) h4
  have hp1p2_mul_le : p₁ * p₂ ≤ N := by
    have hle1 : (N : ℝ) ^ (1 / 2 : ℝ) ≤ (N : ℝ) :=
      (Real.rpow_le_rpow_of_exponent_le
        (by exact_mod_cast (by omega : 1 ≤ N)) (by norm_num)).trans_eq (Real.rpow_one _)
    exact_mod_cast hp1p2_le.trans hle1
  have hM12 : 1 ≤ N / (p₁ * p₂) := Nat.div_pos hp1p2_mul_le (Nat.mul_pos h1.1.pos h2.1.pos)
  have hM1 : 1 ≤ N / p₁ := Nat.div_pos (by nlinarith [h2.1.two_le] : p₁ ≤ N) h1.1.pos
  have hM2 : 1 ≤ N / p₂ := Nat.div_pos (by nlinarith [h1.1.two_le] : p₂ ≤ N) h2.1.pos
  have hHN_eq : ∑ n ∈ intervalIcc N, ((n : ℝ)⁻¹) = harmonicSum (N : ℝ) := by
    rw [harmonicSum_def, Nat.floor_natCast, intervalIcc_def]
  have hHN_pos : 0 < harmonicSum (N : ℝ) :=
    harmonicSum_pos (by exact_mod_cast (by omega : 1 ≤ N))
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlog_le_H : Real.log (N : ℝ) ≤ harmonicSum (N : ℝ) :=
    log_le_harmonicSum (by exact_mod_cast (by omega : 1 ≤ N))
  have hre : (logAvg (intervalIcc N) (fun n ↦
      (((if p₁ ∣ n then (p₁ : ℝ) - 1 else (-1 : ℝ)) *
        (if p₂ ∣ n then (p₂ : ℝ) - 1 else (-1 : ℝ)) : ℝ) : ℂ))).re =
      ((harmonicSum ((N / (p₁ * p₂) : ℕ) : ℝ) - harmonicSum ((N / p₂ : ℕ) : ℝ)) +
        (harmonicSum (N : ℝ) - harmonicSum ((N / p₁ : ℕ) : ℝ))) / harmonicSum (N : ℝ) := by
    rw [logAvg_ofReal, Complex.ofReal_re, hHN_eq]
    congr 1
    have hpt : ∀ n : ℕ, (if p₁ ∣ n then (p₁ : ℝ) - 1 else (-1 : ℝ)) *
        (if p₂ ∣ n then (p₂ : ℝ) - 1 else (-1 : ℝ)) =
        (if p₁ * p₂ ∣ n then (p₁ * p₂ : ℝ) else 0) -
          (if p₁ ∣ n then (p₁ : ℝ) else 0) -
          (if p₂ ∣ n then (p₂ : ℝ) else 0) + 1 := fun n ↦ by
      have hdvd : p₁ * p₂ ∣ n ↔ p₁ ∣ n ∧ p₂ ∣ n :=
        ⟨fun hab ↦ ⟨(dvd_mul_right p₁ p₂).trans hab, (dvd_mul_left p₂ p₁).trans hab⟩,
         fun ⟨ha, hb⟩ ↦ hcop.mul_dvd_of_dvd_of_dvd ha hb⟩
      by_cases d1 : p₁ ∣ n <;> by_cases d2 : p₂ ∣ n
      · have d12 : p₁ * p₂ ∣ n := hdvd.mpr ⟨d1, d2⟩
        simp [d1, d2, d12]; ring
      · have d12 : ¬ (p₁ * p₂ ∣ n) := fun h ↦ d2 (hdvd.mp h).2
        simp [d1, d2, d12]; ring
      · have d12 : ¬ (p₁ * p₂ ∣ n) := fun h ↦ d1 (hdvd.mp h).1
        simp [d1, d2, d12]; ring
      · have d12 : ¬ (p₁ * p₂ ∣ n) := fun h ↦ d1 (hdvd.mp h).1
        simp [d1, d2, d12]
    have hs1 : ∑ n ∈ intervalIcc N, (if p₁ * p₂ ∣ n then ((p₁ * p₂ : ℕ) : ℝ) else 0) / (n : ℝ) =
        harmonicSum ((N / (p₁ * p₂) : ℕ) : ℝ) := by
      have hite : ∀ n : ℕ, (if p₁ * p₂ ∣ n then ((p₁ * p₂ : ℕ) : ℝ) else 0) / (n : ℝ) =
          if p₁ * p₂ ∣ n then ((p₁ * p₂ : ℕ) : ℝ) / (n : ℝ) else 0 := fun n ↦ by
        split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_filter (p := (p₁ * p₂ ∣ ·))]
      exact sum_intervalIcc_dvd_inv_eq (Nat.mul_pos h1.1.pos h2.1.pos)
    have hs2 : ∑ n ∈ intervalIcc N, (if p₁ ∣ n then (p₁ : ℝ) else 0) / (n : ℝ) =
        harmonicSum ((N / p₁ : ℕ) : ℝ) := by
      have hite : ∀ n : ℕ, (if p₁ ∣ n then (p₁ : ℝ) else 0) / (n : ℝ) =
          if p₁ ∣ n then (p₁ : ℝ) / (n : ℝ) else 0 := fun n ↦ by
        split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_filter (p := (p₁ ∣ ·))]
      exact sum_intervalIcc_dvd_inv_eq h1.1.pos
    have hs3 : ∑ n ∈ intervalIcc N, (if p₂ ∣ n then (p₂ : ℝ) else 0) / (n : ℝ) =
        harmonicSum ((N / p₂ : ℕ) : ℝ) := by
      have hite : ∀ n : ℕ, (if p₂ ∣ n then (p₂ : ℝ) else 0) / (n : ℝ) =
          if p₂ ∣ n then (p₂ : ℝ) / (n : ℝ) else 0 := fun n ↦ by
        split_ifs <;> simp
      simp_rw [hite, ← Finset.sum_filter (p := (p₂ ∣ ·))]
      exact sum_intervalIcc_dvd_inv_eq h2.1.pos
    simp_rw [hpt, add_div, sub_div, Finset.sum_add_distrib, Finset.sum_sub_distrib, one_div]
    rw [← Nat.cast_mul p₁ p₂, hs1, hs2, hs3, hHN_eq]
    ring
  have hbA := harmonicSum_sub_le (k := ((N / p₁ : ℕ) : ℝ)) (m := (N : ℝ))
    (by exact_mod_cast hM1) (by exact_mod_cast Nat.div_le_self N p₁)
  have hdiv_le_12 : N / (p₁ * p₂) ≤ N / p₂ := by
    rw [mul_comm p₁ p₂, ← Nat.div_div_eq_div_mul]
    exact Nat.div_le_self _ _
  have hbB := log_div_sub_le_harmonicSum_sub (k := ((N / (p₁ * p₂) : ℕ) : ℝ))
    (m := ((N / p₂ : ℕ) : ℝ)) (by exact_mod_cast hM12) (by exact_mod_cast hdiv_le_12)
  have hm1_ge : (N : ℝ) / (2 * (p₁ : ℝ)) ≤ ((N / p₁ : ℕ) : ℝ) := by
    have hlt1 : (N : ℝ) < (p₁ : ℝ) * (((N / p₁ : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ N h1.1.pos
    have h1m : (1 : ℝ) ≤ ((N / p₁ : ℕ) : ℝ) := by exact_mod_cast hM1
    rw [div_le_iff₀ (by positivity)]
    linarith only [hlt1, mul_le_mul_of_nonneg_left h1m hp1_pos.le]
  have hratioA : (N : ℝ) / ((N / p₁ : ℕ) : ℝ) ≤ (p₁ : ℝ) * (1 + 2 * (p₁ : ℝ) / (N : ℝ)) := by
    have hlt : (N : ℝ) < (p₁ : ℝ) * (((N / p₁ : ℕ) : ℝ) + 1) := by
      exact_mod_cast Nat.lt_mul_div_succ N h1.1.pos
    have hM1_pos : (0 : ℝ) < ((N / p₁ : ℕ) : ℝ) := Nat.cast_pos.mpr hM1
    rw [div_le_iff₀ hM1_pos]
    calc (N : ℝ) ≤ (p₁ : ℝ) * ((N / p₁ : ℕ) : ℝ) + (p₁ : ℝ) := by linarith
      _ = (p₁ : ℝ) * ((N / p₁ : ℕ) : ℝ) +
            (p₁ : ℝ) * ((N : ℝ) / (2 * (p₁ : ℝ)) * (2 * (p₁ : ℝ) / (N : ℝ))) := by
            congr 1; field_simp [hp1_pos.ne', hNp.ne']
      _ ≤ (p₁ : ℝ) * ((N / p₁ : ℕ) : ℝ) +
            (p₁ : ℝ) * (((N / p₁ : ℕ) : ℝ) * (2 * (p₁ : ℝ) / (N : ℝ))) := by
            gcongr
      _ = (p₁ : ℝ) * (1 + 2 * (p₁ : ℝ) / (N : ℝ)) * ((N / p₁ : ℕ) : ℝ) := by ring
  have hlogA : Real.log ((N : ℝ) / ((N / p₁ : ℕ) : ℝ)) ≤
      Real.log (p₁ : ℝ) + 2 * (p₁ : ℝ) / (N : ℝ) := by
    have h1 := Real.log_le_log (by positivity) hratioA
    rw [Real.log_mul hp1_pos.ne' (by positivity)] at h1
    have h2 := Real.log_le_sub_one_of_pos (by positivity : 0 < 1 + 2 * (p₁ : ℝ) / (N : ℝ))
    linarith
  have h2p12_le : 2 * (p₁ : ℝ) * (p₂ : ℝ) / (N : ℝ) ≤ 1 / 2 := by
    have h4mul : 4 * ((p₁ : ℝ) * (p₂ : ℝ)) ≤ (N : ℝ) := by
      have hsq_eq : (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) = (N : ℝ) := by
        rw [← Real.rpow_add hNp]; norm_num
      calc 4 * ((p₁ : ℝ) * (p₂ : ℝ)) ≤ (N : ℝ) ^ (1 / 2 : ℝ) * (N : ℝ) ^ (1 / 2 : ℝ) :=
            mul_le_mul hN_ge_sq hp1p2_le (by positivity) (by positivity)
        _ = (N : ℝ) := hsq_eq
    rw [div_le_iff₀ hNp]
    linarith
  have hm12_ge : (N : ℝ) / (2 * (p₁ : ℝ) * (p₂ : ℝ)) ≤ ((N / (p₁ * p₂) : ℕ) : ℝ) := by
    have hlt12 : (N : ℝ) < (p₁ : ℝ) * (p₂ : ℝ) * (((N / (p₁ * p₂) : ℕ) : ℝ) + 1) := by
      have hnat : N < p₁ * p₂ * (N / (p₁ * p₂) + 1) :=
        Nat.lt_mul_div_succ N (Nat.mul_pos h1.1.pos h2.1.pos)
      have hcast : (N : ℝ) < ((p₁ * p₂ : ℕ) : ℝ) * (((N / (p₁ * p₂) : ℕ) : ℝ) + 1) := by
        exact_mod_cast hnat
      push_cast at hcast
      linarith
    have h1m12 : (1 : ℝ) ≤ ((N / (p₁ * p₂) : ℕ) : ℝ) := by exact_mod_cast hM12
    rw [div_le_iff₀ (by positivity)]
    have hmul : (p₁ : ℝ) * (p₂ : ℝ) * 1 ≤ (p₁ : ℝ) * (p₂ : ℝ) * ((N / (p₁ * p₂) : ℕ) : ℝ) :=
      mul_le_mul_of_nonneg_left h1m12 (by positivity)
    linarith only [hlt12, hmul]
  have hratioB : (p₁ : ℝ) * (1 - 2 * (p₁ : ℝ) * (p₂ : ℝ) / (N : ℝ)) ≤
      ((N / p₂ : ℕ) : ℝ) / ((N / (p₁ * p₂) : ℕ) : ℝ) := by
    have hlt2 : (N : ℝ) / (p₂ : ℝ) - 1 < ((N / p₂ : ℕ) : ℝ) := by
      have : N < p₂ * (N / p₂ + 1) := Nat.lt_mul_div_succ N h2.1.pos
      have hcast : (N : ℝ) < (p₂ : ℝ) * (((N / p₂ : ℕ) : ℝ) + 1) := by exact_mod_cast this
      rw [sub_lt_iff_lt_add, div_lt_iff₀ hp2_pos]
      linarith
    have hle12 : ((N / (p₁ * p₂) : ℕ) : ℝ) ≤ (N : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ)) := by
      rw [le_div_iff₀ (by positivity)]
      exact_mod_cast Nat.div_mul_le_self N (p₁ * p₂)
    have hp1_mul_le : (p₁ : ℝ) * ((N / (p₁ * p₂) : ℕ) : ℝ) ≤ (N : ℝ) / (p₂ : ℝ) := by
      calc (p₁ : ℝ) * ((N / (p₁ * p₂) : ℕ) : ℝ)
          ≤ (p₁ : ℝ) * ((N : ℝ) / ((p₁ : ℝ) * (p₂ : ℝ))) := by gcongr
        _ = (N : ℝ) / (p₂ : ℝ) := by field_simp [hp1_pos.ne', hp2_pos.ne']
    have hcorr_ge : 1 ≤ (p₁ : ℝ) * (2 * (p₁ : ℝ) * (p₂ : ℝ) / (N : ℝ)) *
        ((N / (p₁ * p₂) : ℕ) : ℝ) := by
      have hprod1 : 1 ≤ (2 * (p₁ : ℝ) * (p₂ : ℝ) / (N : ℝ)) * ((N / (p₁ * p₂) : ℕ) : ℝ) := by
        calc (1 : ℝ) = (2 * (p₁ : ℝ) * (p₂ : ℝ) / (N : ℝ)) *
              ((N : ℝ) / (2 * (p₁ : ℝ) * (p₂ : ℝ))) := by
              field_simp [hp1_pos.ne', hp2_pos.ne', hNp.ne']
          _ ≤ (2 * (p₁ : ℝ) * (p₂ : ℝ) / (N : ℝ)) * ((N / (p₁ * p₂) : ℕ) : ℝ) := by
              gcongr
      have hp1_ge2 : (2 : ℝ) ≤ (p₁ : ℝ) := by exact_mod_cast h1.1.two_le
      nlinarith only [hprod1, hp1_ge2]
    have hM12_pos : (0 : ℝ) < ((N / (p₁ * p₂) : ℕ) : ℝ) := Nat.cast_pos.mpr hM12
    rw [le_div_iff₀ hM12_pos]
    calc (p₁ : ℝ) * (1 - 2 * (p₁ : ℝ) * (p₂ : ℝ) / (N : ℝ)) * ((N / (p₁ * p₂) : ℕ) : ℝ)
        = (p₁ : ℝ) * ((N / (p₁ * p₂) : ℕ) : ℝ) -
            (p₁ : ℝ) * (2 * (p₁ : ℝ) * (p₂ : ℝ) / (N : ℝ)) * ((N / (p₁ * p₂) : ℕ) : ℝ) := by ring
      _ ≤ (N : ℝ) / (p₂ : ℝ) - 1 := by linarith only [hp1_mul_le, hcorr_ge]
      _ ≤ ((N / p₂ : ℕ) : ℝ) := hlt2.le
  have hlogB : Real.log (p₁ : ℝ) - 4 * (p₁ : ℝ) * (p₂ : ℝ) / (N : ℝ) ≤
      Real.log (((N / p₂ : ℕ) : ℝ) / ((N / (p₁ * p₂) : ℕ) : ℝ)) := by
    let u : ℝ := 2 * (p₁ : ℝ) * (p₂ : ℝ) / (N : ℝ)
    have hu_pos : 0 < 1 - u := by dsimp [u]; linarith only [h2p12_le]
    have hlog_u : -(2 * u) ≤ Real.log (1 - u) := by
      have hinv := Real.log_le_sub_one_of_pos (inv_pos.mpr hu_pos)
      rw [Real.log_inv] at hinv
      have hfrac : (1 - u)⁻¹ - 1 ≤ 2 * u := by
        have hsub : (1 - u)⁻¹ - 1 = u / (1 - u) := by field_simp [hu_pos.ne']; ring
        rw [hsub, div_le_iff₀ hu_pos]
        have hu_nn : 0 ≤ u := by dsimp [u]; positivity
        have hu_le : u ≤ 1 / 2 := h2p12_le
        nlinarith only [hu_nn, hu_le]
      linarith only [hinv, hfrac]
    have hle := Real.log_le_log (by exact mul_pos hp1_pos hu_pos) hratioB
    rw [Real.log_mul hp1_pos.ne' hu_pos.ne'] at hle
    have h4u : 4 * (p₁ : ℝ) * (p₂ : ℝ) / (N : ℝ) = 2 * u := by dsimp [u]; ring
    linarith only [hlog_u, hle, h4u]
  have hm1_inv : 2 / ((N / p₁ : ℕ) : ℝ) ≤ 4 * (p₁ : ℝ) / (N : ℝ) := by
    have hM1_pos : (0 : ℝ) < ((N / p₁ : ℕ) : ℝ) := Nat.cast_pos.mpr hM1
    rw [div_le_iff₀ hM1_pos]
    calc (2 : ℝ) = (4 * (p₁ : ℝ) / (N : ℝ)) * ((N : ℝ) / (2 * (p₁ : ℝ))) := by
          field_simp [hp1_pos.ne', hNp.ne']; ring
      _ ≤ (4 * (p₁ : ℝ) / (N : ℝ)) * ((N / p₁ : ℕ) : ℝ) := by gcongr
  have hm12_inv : 2 / ((N / (p₁ * p₂) : ℕ) : ℝ) ≤ 4 * (p₁ : ℝ) * (p₂ : ℝ) / (N : ℝ) := by
    have hM12_pos : (0 : ℝ) < ((N / (p₁ * p₂) : ℕ) : ℝ) := Nat.cast_pos.mpr hM12
    rw [div_le_iff₀ hM12_pos]
    calc (2 : ℝ) = (4 * (p₁ : ℝ) * (p₂ : ℝ) / (N : ℝ)) *
            ((N : ℝ) / (2 * (p₁ : ℝ) * (p₂ : ℝ))) := by
          field_simp [hp1_pos.ne', hp2_pos.ne', hNp.ne']; ring
      _ ≤ (4 * (p₁ : ℝ) * (p₂ : ℝ) / (N : ℝ)) * ((N / (p₁ * p₂) : ℕ) : ℝ) := by gcongr
  have hp1_le_p12 : (p₁ : ℝ) ≤ (p₁ : ℝ) * (p₂ : ℝ) := by
    have hp2_ge2 : (2 : ℝ) ≤ (p₂ : ℝ) := by exact_mod_cast h2.1.two_le
    nlinarith only [hp1_pos, hp2_ge2]
  have hnum_bd : (harmonicSum ((N / (p₁ * p₂) : ℕ) : ℝ) - harmonicSum ((N / p₂ : ℕ) : ℝ)) +
      (harmonicSum (N : ℝ) - harmonicSum ((N / p₁ : ℕ) : ℝ)) ≤
      16 * ((p₁ : ℝ) * (p₂ : ℝ)) / (N : ℝ) := by
    have hp_div_le : 6 * (p₁ : ℝ) / (N : ℝ) ≤ 6 * ((p₁ : ℝ) * (p₂ : ℝ)) / (N : ℝ) := by gcongr
    have hdiffA : harmonicSum (N : ℝ) - harmonicSum ((N / p₁ : ℕ) : ℝ) ≤
        Real.log (p₁ : ℝ) + 6 * (p₁ : ℝ) / (N : ℝ) := by
      calc harmonicSum (N : ℝ) - harmonicSum ((N / p₁ : ℕ) : ℝ)
          ≤ 2 / ((N / p₁ : ℕ) : ℝ) + Real.log ((N : ℝ) / ((N / p₁ : ℕ) : ℝ)) := hbA
        _ ≤ 4 * (p₁ : ℝ) / (N : ℝ) + (Real.log (p₁ : ℝ) + 2 * (p₁ : ℝ) / (N : ℝ)) :=
            add_le_add hm1_inv hlogA
        _ = Real.log (p₁ : ℝ) + 6 * (p₁ : ℝ) / (N : ℝ) := by ring
    have hdiffB : harmonicSum ((N / (p₁ * p₂) : ℕ) : ℝ) - harmonicSum ((N / p₂ : ℕ) : ℝ) ≤
        -Real.log (p₁ : ℝ) + 8 * (p₁ : ℝ) * (p₂ : ℝ) / (N : ℝ) := by
      calc harmonicSum ((N / (p₁ * p₂) : ℕ) : ℝ) - harmonicSum ((N / p₂ : ℕ) : ℝ)
          = -(harmonicSum ((N / p₂ : ℕ) : ℝ) - harmonicSum ((N / (p₁ * p₂) : ℕ) : ℝ)) := by ring
        _ ≤ -(Real.log (((N / p₂ : ℕ) : ℝ) / ((N / (p₁ * p₂) : ℕ) : ℝ)) -
              2 / ((N / (p₁ * p₂) : ℕ) : ℝ)) := neg_le_neg hbB
        _ ≤ -(Real.log (p₁ : ℝ) - 4 * (p₁ : ℝ) * (p₂ : ℝ) / (N : ℝ) -
              4 * (p₁ : ℝ) * (p₂ : ℝ) / (N : ℝ)) := by linarith only [hlogB, hm12_inv]
        _ = -Real.log (p₁ : ℝ) + 8 * (p₁ : ℝ) * (p₂ : ℝ) / (N : ℝ) := by ring
    calc (harmonicSum ((N / (p₁ * p₂) : ℕ) : ℝ) - harmonicSum ((N / p₂ : ℕ) : ℝ)) +
          (harmonicSum (N : ℝ) - harmonicSum ((N / p₁ : ℕ) : ℝ))
        ≤ (-Real.log (p₁ : ℝ) + 8 * (p₁ : ℝ) * (p₂ : ℝ) / (N : ℝ)) +
            (Real.log (p₁ : ℝ) + 6 * (p₁ : ℝ) / (N : ℝ)) := add_le_add hdiffB hdiffA
      _ ≤ (-Real.log (p₁ : ℝ) + 8 * (p₁ : ℝ) * (p₂ : ℝ) / (N : ℝ)) +
            (Real.log (p₁ : ℝ) + 6 * ((p₁ : ℝ) * (p₂ : ℝ)) / (N : ℝ)) := by gcongr
      _ = 14 * ((p₁ : ℝ) * (p₂ : ℝ)) / (N : ℝ) := by ring
      _ ≤ 16 * ((p₁ : ℝ) * (p₂ : ℝ)) / (N : ℝ) := by gcongr; norm_num
  rw [hre]
  calc ((harmonicSum ((N / (p₁ * p₂) : ℕ) : ℝ) - harmonicSum ((N / p₂ : ℕ) : ℝ)) +
          (harmonicSum (N : ℝ) - harmonicSum ((N / p₁ : ℕ) : ℝ))) / harmonicSum (N : ℝ)
      ≤ (16 * ((p₁ : ℝ) * (p₂ : ℝ)) / (N : ℝ)) / harmonicSum (N : ℝ) :=
          div_le_div_of_nonneg_right hnum_bd hHN_pos.le
    _ ≤ (16 * ((p₁ : ℝ) * (p₂ : ℝ)) / (N : ℝ)) / Real.log (N : ℝ) :=
          div_le_div_of_nonneg_left (by positivity) hlogN_pos hlog_le_H
    _ = 16 * ((p₁ : ℝ) * (p₂ : ℝ)) / ((N : ℝ) * Real.log (N : ℝ)) := by ring

private lemma elliot_second_moment {N : ℕ} (hN : 16 ≤ N) {P : ℝ} {mcP : Finset ℕ}
    (hmcP : mcP.Nonempty) (hP_mem : ∀ p ∈ mcP, p.Prime ∧ (p : ℝ) ≤ P)
    (hP_small : P ≤ (N : ℝ) ^ (1 / 4 : ℝ)) :
    (logAvg (intervalIcc N) (fun n ↦
        ((‖logAvg mcP (fun p ↦ if p ∣ n then (p : ℂ) - 1 else (-1 : ℂ))‖ ^ 2 : ℝ) : ℂ))).re ≤
      18 * ((∑ p ∈ mcP, ((p : ℝ)⁻¹))⁻¹) := by
  let S : ℝ := ∑ p ∈ mcP, ((p : ℝ)⁻¹)
  have hS_pos : 0 < S := Finset.sum_pos (fun p hp ↦ by
    have := (hP_mem p hp).1.pos; positivity) hmcP
  let w : ℕ → ℕ → ℝ := fun p n ↦ if p ∣ n then (p : ℝ) - 1 else (-1 : ℝ)
  have hpt : ∀ n : ℕ,
      ((‖logAvg mcP (fun p ↦ if p ∣ n then (p : ℂ) - 1 else (-1 : ℂ))‖ ^ 2 : ℝ) : ℂ) =
        (((S ^ 2)⁻¹ * ∑ p₁ ∈ mcP, ∑ p₂ ∈ mcP,
            ((p₁ : ℝ)⁻¹ * (p₂ : ℝ)⁻¹) * (w p₁ n * w p₂ n) : ℝ) : ℂ) := fun n ↦ by
    have hlog_real : logAvg mcP (fun p ↦ if p ∣ n then (p : ℂ) - 1 else (-1 : ℂ)) =
        (((∑ p ∈ mcP, w p n / (p : ℝ)) / S : ℝ) : ℂ) := by
      have hrew : (fun p : ℕ ↦ if p ∣ n then (p : ℂ) - 1 else (-1 : ℂ)) =
          fun p : ℕ ↦ (w p n : ℂ) := by
        ext p; dsimp [w]; split_ifs <;> simp
      rw [hrew, logAvg_ofReal]
    rw [hlog_real, Complex.norm_real, Real.norm_eq_abs, sq_abs, div_pow, ← div_eq_inv_mul]
    congr 1
    rw [sq, Finset.sum_mul_sum]
    congr 1
    refine Finset.sum_congr rfl fun p₁ _ ↦ Finset.sum_congr rfl fun p₂ _ ↦ ?_
    ring
  have hre : (logAvg (intervalIcc N) (fun n ↦
      ((‖logAvg mcP (fun p ↦ if p ∣ n then (p : ℂ) - 1 else (-1 : ℂ))‖ ^ 2 : ℝ) : ℂ))).re =
      (S ^ 2)⁻¹ * ∑ p₁ ∈ mcP, ∑ p₂ ∈ mcP, ((p₁ : ℝ)⁻¹ * (p₂ : ℝ)⁻¹) *
        (logAvg (intervalIcc N) (fun n ↦ ((w p₁ n * w p₂ n : ℝ) : ℂ))).re := by
    have hcongr : logAvg (intervalIcc N) (fun n ↦
        ((‖logAvg mcP (fun p ↦ if p ∣ n then (p : ℂ) - 1 else (-1 : ℂ))‖ ^ 2 : ℝ) : ℂ)) =
        logAvg (intervalIcc N) (fun n ↦
          (((S ^ 2)⁻¹ * ∑ p₁ ∈ mcP, ∑ p₂ ∈ mcP,
            ((p₁ : ℝ)⁻¹ * (p₂ : ℝ)⁻¹) * (w p₁ n * w p₂ n) : ℝ) : ℂ)) :=
      congrArg (logAvg (intervalIcc N)) (funext hpt)
    rw [hcongr, logAvg_ofReal, Complex.ofReal_re]
    simp_rw [logAvg_ofReal, Complex.ofReal_re, div_eq_mul_inv]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₁ _ ↦ ?_
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun p₂ _ ↦ ?_
    refine Finset.sum_congr rfl fun n _ ↦ ?_
    ring
  have hdiag : ∑ p ∈ mcP, ((p : ℝ)⁻¹ * (p : ℝ)⁻¹) *
      (logAvg (intervalIcc N) (fun n ↦ ((w p n * w p n : ℝ) : ℂ))).re ≤ 2 * S := by
    have heq_diag : ∑ p ∈ mcP, ((p : ℝ)⁻¹ * (p : ℝ)⁻¹) *
        (logAvg (intervalIcc N) (fun n ↦ ((w p n * w p n : ℝ) : ℂ))).re =
        ∑ p ∈ mcP, ((p : ℝ) ^ 2)⁻¹ * (logAvg (intervalIcc N) (fun n ↦
          (((if p ∣ n then (p : ℝ) - 1 else (-1 : ℝ)) ^ 2 : ℝ) : ℂ))).re := by
      refine Finset.sum_congr rfl fun p _ ↦ ?_
      congr 1
      · rw [sq, mul_inv]
      · refine congrArg Complex.re (congrArg (logAvg (intervalIcc N)) (funext fun n ↦ ?_))
        dsimp [w]
        split_ifs
        · congr 1; exact (sq ((p : ℝ) - 1)).symm
        · norm_num
    rw [heq_diag]
    exact elliot_diag_bound (by omega) fun p hp ↦ (hP_mem p hp).1
  have hoff_term : ∀ p₁ ∈ mcP, ∀ p₂ ∈ mcP, p₁ ≠ p₂ →
      ((p₁ : ℝ)⁻¹ * (p₂ : ℝ)⁻¹) *
        (logAvg (intervalIcc N) (fun n ↦ ((w p₁ n * w p₂ n : ℝ) : ℂ))).re ≤
      16 / ((N : ℝ) * Real.log (N : ℝ)) := by
    intro p₁ hp₁ p₂ hp₂ hne
    have h1 := (hP_mem p₁ hp₁).1
    have h2 := (hP_mem p₂ hp₂).1
    have hlogN : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
    have hoff := elliot_offdiag_bound hN hP_mem hP_small hp₁ hp₂ hne
    have hp1p : (0 : ℝ) < p₁ := Nat.cast_pos.mpr h1.pos
    have hp2p : (0 : ℝ) < p₂ := Nat.cast_pos.mpr h2.pos
    calc ((p₁ : ℝ)⁻¹ * (p₂ : ℝ)⁻¹) *
          (logAvg (intervalIcc N) (fun n ↦ ((w p₁ n * w p₂ n : ℝ) : ℂ))).re
        ≤ ((p₁ : ℝ)⁻¹ * (p₂ : ℝ)⁻¹) *
            (16 * ((p₁ : ℝ) * (p₂ : ℝ)) / ((N : ℝ) * Real.log (N : ℝ))) := by
          gcongr
      _ = 16 / ((N : ℝ) * Real.log (N : ℝ)) := by
          field_simp [hp1p.ne', hp2p.ne', hlogN.ne']
  have hNp : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hp0 := hmcP.choose_spec
  have hP_ge2 : 2 ≤ P := by
    have htwo : (2 : ℝ) ≤ (hmcP.choose : ℝ) := by exact_mod_cast (hP_mem _ hp0).1.two_le
    exact htwo.trans (hP_mem _ hp0).2
  have hmcP_card_le : (mcP.card : ℝ) ≤ P := by
    have hsub : mcP ⊆ Finset.Icc 1 ⌊P⌋₊ := fun p hp ↦ Finset.mem_Icc.mpr
      ⟨(hP_mem p hp).1.pos, Nat.le_floor (hP_mem p hp).2⟩
    have h1 : (mcP.card : ℝ) ≤ (Finset.Icc 1 ⌊P⌋₊).card := by
      exact_mod_cast Finset.card_le_card hsub
    have h2 : ((Finset.Icc 1 ⌊P⌋₊).card : ℝ) = ⌊P⌋₊ := by simp
    exact h1.trans (h2 ▸ Nat.floor_le (by positivity))
  have hS_ge : (mcP.card : ℝ) / P ≤ S := by
    rw [div_le_iff₀ (by linarith)]
    calc (mcP.card : ℝ) = ∑ _p ∈ mcP, (1 : ℝ) := by simp
      _ = ∑ p ∈ mcP, (p : ℝ)⁻¹ * (p : ℝ) := by
          refine Finset.sum_congr rfl fun p hp ↦ ?_
          have hp0' : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (hP_mem p hp).1.ne_zero
          field_simp [hp0']
      _ ≤ ∑ p ∈ mcP, (p : ℝ)⁻¹ * P := Finset.sum_le_sum fun p hp ↦ by
          gcongr; exact (hP_mem p hp).2
      _ = S * P := by rw [← Finset.sum_mul]
  have hS_le : S ≤ P / 2 := by
    calc S = ∑ p ∈ mcP, (p : ℝ)⁻¹ := rfl
      _ ≤ ∑ _p ∈ mcP, (1 / 2 : ℝ) := Finset.sum_le_sum fun p hp ↦ by
          have : (2 : ℝ) ≤ p := by exact_mod_cast (hP_mem p hp).1.two_le
          exact inv_le_of_inv_le₀ (by norm_num) (by linarith)
      _ = (mcP.card : ℝ) / 2 := by simp [div_eq_mul_inv]
      _ ≤ P / 2 := by gcongr
  have hsplit_sum : ∑ p₁ ∈ mcP, ∑ p₂ ∈ mcP, ((p₁ : ℝ)⁻¹ * (p₂ : ℝ)⁻¹) *
      (logAvg (intervalIcc N) (fun n ↦ ((w p₁ n * w p₂ n : ℝ) : ℂ))).re ≤
      2 * S + (mcP.card : ℝ) ^ 2 * (16 / ((N : ℝ) * Real.log (N : ℝ))) := by
    have hdecomp : ∑ p₁ ∈ mcP, ∑ p₂ ∈ mcP, ((p₁ : ℝ)⁻¹ * (p₂ : ℝ)⁻¹) *
          (logAvg (intervalIcc N) (fun n ↦ ((w p₁ n * w p₂ n : ℝ) : ℂ))).re =
        ∑ p₁ ∈ mcP, (((p₁ : ℝ)⁻¹ * (p₁ : ℝ)⁻¹) *
          (logAvg (intervalIcc N) (fun n ↦ ((w p₁ n * w p₁ n : ℝ) : ℂ))).re +
          ∑ p₂ ∈ mcP.erase p₁, ((p₁ : ℝ)⁻¹ * (p₂ : ℝ)⁻¹) *
            (logAvg (intervalIcc N) (fun n ↦ ((w p₁ n * w p₂ n : ℝ) : ℂ))).re) := by
      refine Finset.sum_congr rfl fun p₁ hp₁ ↦ ?_
      rw [← Finset.add_sum_erase _ _ hp₁]
    rw [hdecomp, Finset.sum_add_distrib]
    have hoff_sum : ∑ p₁ ∈ mcP, ∑ p₂ ∈ mcP.erase p₁, ((p₁ : ℝ)⁻¹ * (p₂ : ℝ)⁻¹) *
          (logAvg (intervalIcc N) (fun n ↦ ((w p₁ n * w p₂ n : ℝ) : ℂ))).re ≤
        (mcP.card : ℝ) ^ 2 * (16 / ((N : ℝ) * Real.log (N : ℝ))) := by
      calc ∑ p₁ ∈ mcP, ∑ p₂ ∈ mcP.erase p₁, ((p₁ : ℝ)⁻¹ * (p₂ : ℝ)⁻¹) *
            (logAvg (intervalIcc N) (fun n ↦ ((w p₁ n * w p₂ n : ℝ) : ℂ))).re
          ≤ ∑ p₁ ∈ mcP, ∑ _p₂ ∈ mcP.erase p₁, 16 / ((N : ℝ) * Real.log (N : ℝ)) := by
            refine Finset.sum_le_sum fun p₁ hp₁ ↦ Finset.sum_le_sum fun p₂ hp₂ ↦ ?_
            have hmem2 := (Finset.mem_erase.mp hp₂).2
            have hne := (Finset.mem_erase.mp hp₂).1.symm
            exact hoff_term p₁ hp₁ p₂ hmem2 hne
        _ ≤ ∑ _p₁ ∈ mcP, (mcP.card : ℝ) * (16 / ((N : ℝ) * Real.log (N : ℝ))) := by
            refine Finset.sum_le_sum fun p₁ hp₁ ↦ ?_
            rw [Finset.sum_const, nsmul_eq_mul, Finset.card_erase_of_mem hp₁]
            gcongr
            exact_mod_cast Nat.sub_le mcP.card 1
        _ = (mcP.card : ℝ) ^ 2 * (16 / ((N : ℝ) * Real.log (N : ℝ))) := by
            rw [Finset.sum_const, nsmul_eq_mul]; ring
    linarith
  have hoff_S : (S ^ 2)⁻¹ * ((mcP.card : ℝ) ^ 2 * (16 / ((N : ℝ) * Real.log (N : ℝ)))) ≤
      16 * S⁻¹ := by
    have hcard_sq : (mcP.card : ℝ) ^ 2 / S ^ 2 ≤ P ^ 2 := by
      have hcard_div : (mcP.card : ℝ) / S ≤ P := by
        rw [div_le_iff₀ hS_pos]
        rw [div_le_iff₀ (by linarith)] at hS_ge
        linarith only [hS_ge]
      calc (mcP.card : ℝ) ^ 2 / S ^ 2 = ((mcP.card : ℝ) / S) ^ 2 := (div_pow _ _ 2).symm
        _ ≤ P ^ 2 := pow_le_pow_left₀ (by positivity) hcard_div 2
    have hP3_le : P ^ 2 * S ≤ (N : ℝ) * Real.log (N : ℝ) := by
      have hN14_ge : (2 : ℝ) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
        have h4 : (2 : ℝ) ^ 4 ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 4 := by
          rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNp.le]
          norm_num; exact_mod_cast hN
        exact le_of_pow_le_pow_left₀ (by norm_num : (4 : ℕ) ≠ 0) (by positivity) h4
      have hlogN_ge : (2 : ℝ) ≤ Real.log (N : ℝ) := by
        have h1 : Real.log 16 ≤ Real.log (N : ℝ) :=
          Real.log_le_log (by norm_num) (by exact_mod_cast hN)
        have h2 : Real.log 16 = 4 * Real.log 2 := by
          rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
        linarith [Real.log_two_gt_d9]
      have hP3 : P ^ 3 ≤ (N : ℝ) ^ (3 / 4 : ℝ) := by
        calc P ^ 3 ≤ ((N : ℝ) ^ (1 / 4 : ℝ)) ^ 3 :=
              pow_le_pow_left₀ (by linarith) hP_small 3
          _ = (N : ℝ) ^ (3 / 4 : ℝ) := by
              rw [← Real.rpow_natCast ((N : ℝ) ^ _), ← Real.rpow_mul hNp.le]; norm_num
      have hN34_mul : (N : ℝ) ^ (3 / 4 : ℝ) * 2 ≤ (N : ℝ) := by
        have hsum : (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) = (N : ℝ) := by
          rw [← Real.rpow_add hNp]; norm_num
        calc (N : ℝ) ^ (3 / 4 : ℝ) * 2 ≤ (N : ℝ) ^ (3 / 4 : ℝ) * (N : ℝ) ^ (1 / 4 : ℝ) := by
              gcongr
          _ = (N : ℝ) := hsum
      calc P ^ 2 * S ≤ P ^ 2 * (P / 2) := by gcongr
        _ = P ^ 3 / 2 := by ring
        _ ≤ (N : ℝ) ^ (3 / 4 : ℝ) / 2 := by gcongr
        _ ≤ (N : ℝ) * 1 := by linarith
        _ ≤ (N : ℝ) * Real.log (N : ℝ) := by gcongr; linarith
    calc (S ^ 2)⁻¹ * ((mcP.card : ℝ) ^ 2 * (16 / ((N : ℝ) * Real.log (N : ℝ))))
        = ((mcP.card : ℝ) ^ 2 / S ^ 2) * (16 / ((N : ℝ) * Real.log (N : ℝ))) := by ring
      _ ≤ P ^ 2 * (16 / ((N : ℝ) * Real.log (N : ℝ))) := by gcongr
      _ = (16 * (P ^ 2 * S)) / (S * ((N : ℝ) * Real.log (N : ℝ))) := by
          field_simp [hS_pos.ne', hNp.ne', hlogN_pos.ne']
      _ ≤ (16 * ((N : ℝ) * Real.log (N : ℝ))) / (S * ((N : ℝ) * Real.log (N : ℝ))) := by
          have hNL_nn : 0 ≤ (N : ℝ) * Real.log (N : ℝ) := by positivity
          gcongr
      _ = 16 * S⁻¹ := by field_simp [hS_pos.ne', hNp.ne', hlogN_pos.ne']
  rw [hre]
  calc (S ^ 2)⁻¹ * ∑ p₁ ∈ mcP, ∑ p₂ ∈ mcP, ((p₁ : ℝ)⁻¹ * (p₂ : ℝ)⁻¹) *
        (logAvg (intervalIcc N) (fun n ↦ ((w p₁ n * w p₂ n : ℝ) : ℂ))).re
      ≤ (S ^ 2)⁻¹ * (2 * S + (mcP.card : ℝ) ^ 2 * (16 / ((N : ℝ) * Real.log (N : ℝ)))) := by
          gcongr
    _ = 2 * S⁻¹ + (S ^ 2)⁻¹ * ((mcP.card : ℝ) ^ 2 * (16 / ((N : ℝ) * Real.log (N : ℝ)))) := by
          field_simp [hS_pos.ne']
    _ ≤ 2 * S⁻¹ + 16 * S⁻¹ := by gcongr
    _ = 18 * S⁻¹ := by ring

/-- Logarithmic Elliott inequality: for a finite nonempty set of primes
$\mathcal{P}$ bounded by $P$ and any $1$-bounded function $f : \mathbb{Z} \to \mathbb{C}$,
$\|\mathbb{E}_{n \in [N]}^{\log} f(n) - \mathbb{E}_{n \in [N], p \in \mathcal{P}}^{\log} f(pn)\|
\ll \frac{\log P}{\log N} + \bigl(\sum_{p \in \mathcal{P}} \frac{1}{p}\bigr)^{-1/2}$. -/
theorem elliot_logAvg :
    ∃ C > 0, ∀ {N : ℕ} {P : ℝ} {mcP : Finset ℕ}, 2 ≤ N → mcP.Nonempty →
      (∀ p ∈ mcP, p.Prime ∧ (p : ℝ) ≤ P) → ∀ {f : ℤ → ℂ}, IsOneBounded f →
        ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) -
            logAvg mcP (fun p ↦ logAvg (intervalIcc N) (fun n ↦ f ((p : ℤ) * n)))‖ ≤
          C * (Real.log P / Real.log (N : ℝ) +
            (∑ p ∈ mcP, ((p : ℝ)⁻¹)) ^ (-(1 / 2 : ℝ))) := by
  obtain ⟨C_dil, hCdil_pos, hdil⟩ := logAvg_dilate_mul
  refine ⟨max (C_dil + 5) 8, by positivity, fun {N P mcP} hN hmcP hP_mem {f} hf ↦ ?_⟩
  have hp0 := hmcP.choose_spec
  have hP_ge2 : 2 ≤ P := by
    have : (2 : ℝ) ≤ (hmcP.choose : ℝ) := by exact_mod_cast (hP_mem _ hp0).1.two_le
    exact this.trans (hP_mem _ hp0).2
  have hlogP_ge : Real.log 2 ≤ Real.log P := Real.log_le_log (by norm_num) hP_ge2
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  let S : ℝ := ∑ p ∈ mcP, ((p : ℝ)⁻¹)
  have hS_pos : 0 < S :=
    Finset.sum_pos (fun p hp ↦ by have := (hP_mem p hp).1.pos; positivity) hmcP
  have hS_rpow_nn : 0 ≤ S ^ (-(1 / 2 : ℝ)) := Real.rpow_nonneg hS_pos.le _
  have htriv : ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) -
      logAvg mcP (fun p ↦ logAvg (intervalIcc N) (fun n ↦ f ((p : ℤ) * n)))‖ ≤ 2 := by
    have h1 := norm_logAvg_le (intervalIcc N) (fun _ hn ↦ (mem_intervalIcc.mp hn).1)
      (fun n ↦ f (n : ℤ)) zero_le_one fun _ _ ↦ hf _
    have h2 := norm_logAvg_le mcP (fun p hp ↦ (hP_mem p hp).1.pos)
      (fun p ↦ logAvg (intervalIcc N) (fun n ↦ f ((p : ℤ) * n))) zero_le_one fun _ _ ↦
        norm_logAvg_le _ (fun _ hn ↦ (mem_intervalIcc.mp hn).1) _ zero_le_one fun _ _ ↦ hf _
    linarith [norm_sub_le (logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)))
      (logAvg mcP (fun p ↦ logAvg (intervalIcc N) (fun n ↦ f ((p : ℤ) * n))))]
  by_cases hN16 : N < 16
  · have hlogN_le : Real.log (N : ℝ) ≤ 4 * Real.log P := by
      have h1 : Real.log (N : ℝ) ≤ Real.log 16 :=
        Real.log_le_log (by exact_mod_cast (by omega : 0 < N)) (by exact_mod_cast hN16.le)
      have h2 : Real.log 16 = 4 * Real.log 2 := by
        rw [show (16 : ℝ) = 2 ^ 4 by norm_num, Real.log_pow]; norm_num
      linarith
    have hratio : 1 / 4 ≤ Real.log P / Real.log (N : ℝ) := by
      rw [le_div_iff₀ hlogN_pos]; linarith
    have hC8 : 8 ≤ max (C_dil + 5) 8 := le_max_right _ _
    nlinarith
  push Not at hN16
  by_cases hPlrg : (N : ℝ) ^ (1 / 4 : ℝ) < P
  · have hlog_gt : (1 / 4 : ℝ) * Real.log (N : ℝ) < Real.log P := by
      have h1 : Real.log ((N : ℝ) ^ (1 / 4 : ℝ)) < Real.log P :=
        Real.log_lt_log (by positivity) hPlrg
      rwa [Real.log_rpow (by exact_mod_cast (by omega : 0 < N))] at h1
    have hratio : 1 / 4 ≤ Real.log P / Real.log (N : ℝ) := by
      rw [le_div_iff₀ hlogN_pos]; linarith
    have hC8 : 8 ≤ max (C_dil + 5) 8 := le_max_right _ _
    nlinarith
  push Not at hPlrg
  let A : ℂ := logAvg mcP (fun p ↦ logAvg (intervalIcc N) (fun n ↦ f ((p : ℤ) * n)))
  let B : ℂ := logAvg mcP (fun p ↦
    logAvg (intervalIcc N) (fun n ↦ if p ∣ n then (p : ℂ) * f (n : ℤ) else 0))
  have hAB : ‖A - B‖ ≤ C_dil * Real.log P / Real.log (N : ℝ) := by
    have hdiff : A - B = logAvg mcP (fun p ↦
        logAvg (intervalIcc N) (fun n ↦ f ((p : ℤ) * n)) -
          logAvg (intervalIcc N) (fun n ↦ if p ∣ n then (p : ℂ) * f (n : ℤ) else 0)) := by
      rw [logAvg_sub]
    rw [hdiff]
    refine norm_logAvg_le mcP (fun p hp ↦ (hP_mem p hp).1.pos) _
      (div_nonneg (mul_nonneg hCdil_pos.le (by linarith)) hlogN_pos.le) fun p hp ↦ ?_
    have hdil_p := hdil hN (hP_mem p hp).1.pos hf
    have hlogp_le : Real.log (p : ℝ) ≤ Real.log P :=
      Real.log_le_log (Nat.cast_pos.mpr (hP_mem p hp).1.pos) (hP_mem p hp).2
    exact hdil_p.trans (div_le_div_of_nonneg_right (by gcongr) hlogN_pos.le)
  have hB_swap : B = logAvg (intervalIcc N) (fun n ↦
      f (n : ℤ) * logAvg mcP (fun p ↦ if p ∣ n then (p : ℂ) else 0)) := by
    dsimp [B]
    simp_rw [logAvg_def, div_eq_mul_inv]
    simp only [Finset.sum_mul, Finset.mul_sum]
    rw [Finset.sum_comm]
    refine Finset.sum_congr rfl fun n _ ↦ Finset.sum_congr rfl fun p _ ↦ ?_
    split_ifs <;> ring
  have hL_rew : logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) =
      logAvg (intervalIcc N) (fun n ↦ f (n : ℤ) * logAvg mcP (fun _ ↦ (1 : ℂ))) := by
    have hc := logAvg_const hmcP (fun p hp ↦ (hP_mem p hp).1.pos) (1 : ℂ)
    simp_rw [hc, mul_one]
  have hLB : ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) - B‖ ≤
      5 * S ^ (-(1 / 2 : ℝ)) := by
    rw [hL_rew, hB_swap, ← logAvg_sub]
    have hfun : (fun n : ℕ ↦ f (n : ℤ) * logAvg mcP (fun _ ↦ (1 : ℂ)) -
        f (n : ℤ) * logAvg mcP (fun p ↦ if p ∣ n then (p : ℂ) else 0)) =
        fun n : ℕ ↦ (-f (n : ℤ)) *
          logAvg mcP (fun p ↦ if p ∣ n then (p : ℂ) - 1 else (-1 : ℂ)) := by
      ext n
      rw [← mul_sub, ← logAvg_sub]
      have heq : (fun p : ℕ ↦ (1 : ℂ) - if p ∣ n then (p : ℂ) else 0) =
          fun p : ℕ ↦ (-1 : ℂ) * (if p ∣ n then (p : ℂ) - 1 else (-1 : ℂ)) := by
        ext p; split_ifs <;> ring
      rw [heq, logAvg_const_mul]
      ring
    rw [hfun]
    have hcs := norm_logAvg_mul_sq_le (intervalIcc N)
      (fun _ hn ↦ (mem_intervalIcc.mp hn).1) (fun n ↦ -f (n : ℤ))
      (fun n ↦ logAvg mcP (fun p ↦ if p ∣ n then (p : ℂ) - 1 else (-1 : ℂ)))
    have hf_sq : (logAvg (intervalIcc N) (fun n ↦ ((‖-f (n : ℤ)‖ ^ 2 : ℝ) : ℂ))).re ≤ 1 := by
      have hb : ‖logAvg (intervalIcc N) (fun n ↦ ((‖-f (n : ℤ)‖ ^ 2 : ℝ) : ℂ))‖ ≤ 1 := by
        refine norm_logAvg_le _ (fun _ hn ↦ (mem_intervalIcc.mp hn).1) _ zero_le_one fun n _ ↦ ?_
        rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _), norm_neg]
        have := hf (n : ℤ)
        nlinarith [norm_nonneg (f (n : ℤ))]
      exact (Complex.re_le_norm _).trans hb
    have hsec := elliot_second_moment hN16 hmcP hP_mem hPlrg
    have hnn : 0 ≤ (logAvg (intervalIcc N) (fun n ↦
        ((‖logAvg mcP (fun p ↦ if p ∣ n then (p : ℂ) - 1 else (-1 : ℂ))‖ ^ 2 : ℝ) : ℂ))).re :=
      logAvg_ofReal_re_nonneg _ _ fun _ _ ↦ sq_nonneg _
    have hsq_le : ‖logAvg (intervalIcc N) (fun n ↦ (-f (n : ℤ)) *
        logAvg mcP (fun p ↦ if p ∣ n then (p : ℂ) - 1 else (-1 : ℂ)))‖ ^ 2 ≤
        (5 * S ^ (-(1 / 2 : ℝ))) ^ 2 := by
      calc _ ≤ 1 * (18 * S⁻¹) := by
            refine hcs.trans (mul_le_mul hf_sq hsec hnn zero_le_one)
        _ = 18 * S⁻¹ := one_mul _
        _ ≤ 25 * S⁻¹ := by gcongr; norm_num
        _ = (5 * S ^ (-(1 / 2 : ℝ))) ^ 2 := by
            rw [mul_pow, ← Real.rpow_natCast (S ^ _), ← Real.rpow_mul hS_pos.le]
            norm_num; rw [Real.rpow_neg_one]
    exact le_of_sq_le_sq hsq_le (by positivity)
  have hC_ge : C_dil + 5 ≤ max (C_dil + 5) 8 := le_max_left _ _
  have hlogP_nn : 0 ≤ Real.log P := by linarith
  have hsum_nn : 0 ≤ Real.log P / Real.log (N : ℝ) + S ^ (-(1 / 2 : ℝ)) :=
    add_nonneg (div_nonneg hlogP_nn hlogN_pos.le) hS_rpow_nn
  calc ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) - A‖
      ≤ ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) - B‖ + ‖B - A‖ :=
          norm_sub_le_norm_sub_add_norm_sub _ _ _
    _ = ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) - B‖ + ‖A - B‖ := by rw [norm_sub_rev B A]
    _ ≤ 5 * S ^ (-(1 / 2 : ℝ)) + C_dil * Real.log P / Real.log (N : ℝ) := by linarith
    _ = 5 * S ^ (-(1 / 2 : ℝ)) + C_dil * (Real.log P / Real.log (N : ℝ)) := by ring
    _ ≤ (C_dil + 5) * (Real.log P / Real.log (N : ℝ) + S ^ (-(1 / 2 : ℝ))) := by
          have h1 : 0 ≤ Real.log P / Real.log (N : ℝ) := div_nonneg hlogP_nn hlogN_pos.le
          nlinarith [hCdil_pos, hS_rpow_nn, h1]
    _ ≤ max (C_dil + 5) 8 * (Real.log P / Real.log (N : ℝ) + S ^ (-(1 / 2 : ℝ))) :=
          mul_le_mul_of_nonneg_right hC_ge hsum_nn

/-! ### 3. Iterated Logarithmic Averages & Iterated Elliott Inequality -/

/-- Iterated logarithmic average over a `Fin m`-indexed family of finite positive-integer sets. -/
noncomputable def iterLogAvg : ∀ {m : ℕ}, (Fin m → Finset ℕ) → ((Fin m → ℕ) → ℂ) → ℂ
  | 0, _, f => f Fin.elim0
  | _ + 1, mcP, f =>
      logAvg (mcP 0) (fun p ↦ iterLogAvg (fun i ↦ mcP i.succ) (fun ps ↦ f (Fin.cons p ps)))

/-- Evaluation of `iterLogAvg` on `Fin 0`. -/
@[simp]
theorem iterLogAvg_zero (mcP : Fin 0 → Finset ℕ) (f : (Fin 0 → ℕ) → ℂ) :
    iterLogAvg mcP f = f Fin.elim0 := rfl

/-- Recursive unfolding of `iterLogAvg` on `Fin (m + 1)`. -/
@[simp]
theorem iterLogAvg_succ {m : ℕ} (mcP : Fin (m + 1) → Finset ℕ) (f : (Fin (m + 1) → ℕ) → ℂ) :
    iterLogAvg mcP f =
      logAvg (mcP 0) (fun p ↦ iterLogAvg (fun i ↦ mcP i.succ) (fun ps ↦ f (Fin.cons p ps))) :=
  rfl

/-- Subtraction linearity of `iterLogAvg`. -/
theorem iterLogAvg_sub : ∀ {m : ℕ} (mcP : Fin m → Finset ℕ) (f g : (Fin m → ℕ) → ℂ),
    iterLogAvg mcP (fun ps ↦ f ps - g ps) = iterLogAvg mcP f - iterLogAvg mcP g
  | 0, _, _, _ => rfl
  | _ + 1, mcP, f, g => by
      simp only [iterLogAvg_succ]
      simp_rw [iterLogAvg_sub]
      exact logAvg_sub _ _ _

/-- Norm bound for `iterLogAvg` over families of positive-integer finsets. -/
theorem norm_iterLogAvg_le : ∀ {m : ℕ} (mcP : Fin m → Finset ℕ)
    (_ : ∀ i, ∀ n ∈ mcP i, 1 ≤ n) (f : (Fin m → ℕ) → ℂ) {C : ℝ} (_ : 0 ≤ C)
    (_ : ∀ ps, (∀ i, ps i ∈ mcP i) → ‖f ps‖ ≤ C),
    ‖iterLogAvg mcP f‖ ≤ C
  | 0, _, _, f, _, _, hf => hf Fin.elim0 fun i ↦ Fin.elim0 i
  | _ + 1, mcP, hpos, f, C, hC, hf => by
      rw [iterLogAvg_succ]
      refine norm_logAvg_le (mcP 0) (hpos 0) _ hC fun p hp ↦ ?_
      refine norm_iterLogAvg_le (fun i ↦ mcP i.succ) (fun i ↦ hpos i.succ) _ hC fun ps hps ↦ ?_
      refine hf (Fin.cons p ps) fun i ↦ ?_
      refine Fin.cases ?_ (fun j ↦ ?_) i
      · simpa using hp
      · simpa using hps j

/-- Iterated logarithmic Elliott inequality (`\label{lem:Elliot}` for $m$ prime sets):
$\bigl\|\mathbb{E}_{n \in [N]}^{\log} f(n) -
\mathbb{E}_{p_1 \in \mathcal{P}_1, \dots, p_m \in \mathcal{P}_m, n \in [N]}^{\log}
f(p_1 \cdots p_m n)\bigr\| \ll m \bigl(\frac{\log P}{\log N} +
\max_i (\sum_{p \in \mathcal{P}_i} \frac{1}{p})^{-1/2}\bigr)$. -/
theorem elliot_logAvg_fin :
    ∃ C > 0, ∀ {N m : ℕ} {P E : ℝ} {mcP : Fin m → Finset ℕ}, 2 ≤ N →
      (∀ i, (mcP i).Nonempty) →
      (∀ i, ∀ p ∈ mcP i, p.Prime ∧ (p : ℝ) ≤ P) →
      (∀ i, Real.log P / Real.log (N : ℝ) +
        (∑ p ∈ mcP i, ((p : ℝ)⁻¹)) ^ (-(1 / 2 : ℝ)) ≤ E) →
      ∀ {f : ℤ → ℂ}, IsOneBounded f →
        ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) -
            iterLogAvg mcP (fun ps ↦
              logAvg (intervalIcc N) (fun n ↦ f ((∏ i, (ps i : ℤ)) * n)))‖ ≤
          C * (m : ℝ) * E := by
  obtain ⟨C, hC_pos, hE1⟩ := elliot_logAvg
  refine ⟨C, hC_pos, fun {N m} ↦ ?_⟩
  induction m with
  | zero =>
      intro P E mcP hN hne hP hE f hf
      simp only [iterLogAvg_zero, Fin.prod_univ_zero, one_mul, sub_self, norm_zero, Nat.cast_zero,
        mul_zero, zero_mul, le_refl]
  | succ k ih =>
      intro P E mcP hN hne hP hE f hf
      have h1 : ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) -
          logAvg (mcP 0) (fun p ↦ logAvg (intervalIcc N) (fun n ↦ f ((p : ℤ) * n)))‖ ≤
          C * E := by
        refine (hE1 hN (hne 0) (hP 0) hf).trans ?_
        exact mul_le_mul_of_nonneg_left (hE 0) hC_pos.le
      have h2 : ‖logAvg (mcP 0) (fun p ↦ logAvg (intervalIcc N) (fun n ↦ f ((p : ℤ) * n))) -
          iterLogAvg mcP (fun ps ↦
            logAvg (intervalIcc N) (fun n ↦ f ((∏ i, (ps i : ℤ)) * n)))‖ ≤
          C * (k : ℝ) * E := by
        rw [iterLogAvg_succ, ← logAvg_sub]
        have hE_nn : 0 ≤ C * (k : ℝ) * E := by
          have hk0 : 0 ≤ (C * E) := by
            have := hE1 hN (hne 0) (hP 0) hf
            linarith [norm_nonneg (logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) -
              logAvg (mcP 0) (fun p ↦ logAvg (intervalIcc N) (fun n ↦ f ((p : ℤ) * n))))]
          have hE0 : 0 ≤ E := nonneg_of_mul_nonneg_right hk0 hC_pos
          positivity
        refine norm_logAvg_le (mcP 0) (fun p hp ↦ (hP 0 p hp).1.pos) _ hE_nn fun p hp ↦ ?_
        have ih_p := ih (P := P) (E := E) (mcP := fun i ↦ mcP i.succ) hN (fun i ↦ hne i.succ)
          (fun i ↦ hP i.succ) (fun i ↦ hE i.succ) (hf.comp_mul (p : ℤ))
        have heq_p : iterLogAvg (fun i ↦ mcP i.succ) (fun ps ↦
            logAvg (intervalIcc N) (fun n ↦ f ((p : ℤ) * ((∏ i, (ps i : ℤ)) * n)))) =
            iterLogAvg (fun i ↦ mcP i.succ) (fun ps ↦
              logAvg (intervalIcc N) (fun n ↦
                f ((∏ i, ((Fin.cons (α := fun _ ↦ ℕ) p ps i : ℕ) : ℤ)) * n))) := by
          congr 1
          ext ps
          congr 1
          ext n
          congr 1
          have hprod : ∏ i : Fin (k + 1), ((Fin.cons (α := fun _ ↦ ℕ) p ps i : ℕ) : ℤ) =
              (p : ℤ) * ∏ i : Fin k, (ps i : ℤ) := by
            rw [Fin.prod_univ_succ]
            simp
          rw [hprod, mul_assoc]
        simpa [heq_p] using ih_p
      calc ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) -
              iterLogAvg mcP (fun ps ↦
                logAvg (intervalIcc N) (fun n ↦ f ((∏ i, (ps i : ℤ)) * n)))‖
          ≤ ‖logAvg (intervalIcc N) (fun n ↦ f (n : ℤ)) -
                logAvg (mcP 0) (fun p ↦ logAvg (intervalIcc N) (fun n ↦ f ((p : ℤ) * n)))‖ +
              ‖logAvg (mcP 0) (fun p ↦ logAvg (intervalIcc N) (fun n ↦ f ((p : ℤ) * n))) -
                iterLogAvg mcP (fun ps ↦
                  logAvg (intervalIcc N) (fun n ↦ f ((∏ i, (ps i : ℤ)) * n)))‖ :=
            norm_sub_le_norm_sub_add_norm_sub _ _ _
        _ ≤ C * E + C * (k : ℝ) * E := add_le_add h1 h2
        _ = C * ((k + 1 : ℕ) : ℝ) * E := by push_cast; ring

end Papers.arxiv_2511_09365
