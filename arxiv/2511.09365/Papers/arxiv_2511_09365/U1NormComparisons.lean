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

public import Papers.arxiv_2511_09365.MultiplicativeAverages

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Tactic.Positivity

/-!
# Comparison of Local Logarithmic $U^1$-Norms

This module establishes the local $U^1_{\log}$-norm comparison lemma from
Appendix A of Green and Sawhney (`arXiv:2511.09365v2`), together with a counterexample showing
why the literal unsquared formulation requires either squared norms or square-root error terms.

## Main declarations

* `u1LogNormSq_le_of_dvd`, `u1LogNorm_le_of_dvd`: comparison of
  $\|f\|_{U^1_{\log}[N; q, H]}$ and $\|f\|_{U^1_{\log}[N; \tilde q, \tilde H]}$ when
  $q \mid \tilde q$ and $\tilde H \tilde q < H q < N/2$.
* `gp_compar_erratum_counterexample`: Lean counterexample to the unsquared `\label{gp-compar}`
  formulation.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`), Appendix A:
* `\label{gp-compar}`: `u1LogNormSq_le_of_dvd`, `u1LogNorm_le_of_dvd`,
  `gp_compar_erratum_counterexample`.

## Formalization Notes

In Appendix A (`\label{gp-compar}`, `sums-products-main.tex:1055`), the proof establishes the
squared inequality $\|f\|_{U^1_{\log}[N; q, H]}^2 \le \|f\|_{U^1_{\log}[N; \tilde q, \tilde H]}^2
+ O(\frac{\log |Hq|}{\log N} + \frac{\tilde H \tilde q}{H q})$, but the stated lemma omits the
squares on the norms (or equivalently the square root on the error term). Taking $q = \tilde q =
\tilde H = 1$, $H = 2^K$, $N = 2^{K^2}$, and $f = \mathbf{1}_{[2^{K-1}, 2^K]}$ yields
$\|f\|_{U^1_{\log}[N;1,H]} \gg K^{-1/2}$ while $\|f\|_{U^1_{\log}[N;1,1]} +
\frac{\log H}{\log N} + \frac{1}{H} \ll K^{-1}$ (`gp_compar_erratum_counterexample`).
-/

@[expose] public section

namespace Papers.arxiv_2511_09365

open Finset

/-- Squared local $U^1_{\log}$-norm monotonicity (`\label{gp-compar}` corrected form):
if $q \mid \tilde q$ and $\tilde H \tilde q < H q < N / 2$, then
$\|f\|_{U^1_{\log}[N; q, H]}^2 \le \|f\|_{U^1_{\log}[N; \tilde q, \tilde H]}^2 +
O\bigl(\frac{\log(Hq)}{\log N} + \frac{\tilde H \tilde q}{Hq}\bigr)$. -/
theorem u1LogNormSq_le_of_dvd :
    ∃ C > 0, ∀ {N q qtilde H Htilde : ℕ}, 1 ≤ q → 1 ≤ qtilde → 1 ≤ H → 1 ≤ Htilde →
      q ∣ qtilde → Htilde * qtilde < H * q → (H * q : ℝ) < (N : ℝ) / 2 →
      ∀ {f : ℤ → ℂ}, IsOneBounded f →
        u1LogNormSq N q H f ≤ u1LogNormSq N qtilde Htilde f +
          C * (Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ) +
            ((Htilde * qtilde : ℕ) : ℝ) / ((H * q : ℕ) : ℝ)) := by
  obtain ⟨C_shift, hCshift_pos, hshift⟩ := log_avg_shift
  refine ⟨max (3 * C_shift) 4, by positivity,
    fun {N q qtilde H Htilde} hq hqt hH hHt hdvd hlt hN2 {f} hf ↦ ?_⟩
  have hHq_ge2 : 2 ≤ H * q := by
    have : 1 ≤ Htilde * qtilde := Nat.mul_pos hHt hqt
    omega
  have hN_ge5 : 5 ≤ N := by
    have : (2 : ℝ) ≤ (H * q : ℝ) := by exact_mod_cast hHq_ge2
    have : (4 : ℝ) < (N : ℝ) := by linarith
    have : 4 < N := by exact_mod_cast this
    omega
  have hN2' : 2 ≤ N := by omega
  have hlogN_pos : 0 < Real.log (N : ℝ) := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  obtain ⟨m, rfl⟩ := hdvd
  have hm_pos : 1 ≤ m := by
    by_contra hm0
    have : m = 0 := by omega
    subst this; omega
  let A : ℤ → ℂ := fun n ↦ unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h))
  let B : ℤ → ℂ := fun n ↦ unifAvg (intervalIcc Htilde) (fun ht ↦
    unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h + ((q * m : ℕ) : ℤ) * ht)))
  have hA_bd : ∀ n : ℤ, ‖A n‖ ≤ 1 := fun n ↦
    norm_unifAvg_le _ _ zero_le_one fun _ _ ↦ hf _
  have hB_bd : ∀ n : ℤ, ‖B n‖ ≤ 1 := fun n ↦
    norm_unifAvg_le _ _ zero_le_one fun _ _ ↦
      norm_unifAvg_le _ _ zero_le_one fun _ _ ↦ hf _
  have hAB_diff : ∀ n : ℤ, ‖A n - B n‖ ≤
      2 * ((Htilde * (q * m) : ℕ) : ℝ) / ((H * q : ℕ) : ℝ) := fun n ↦ by
    have hconst : A n = unifAvg (intervalIcc Htilde) (fun _ ↦ A n) := by
      rw [unifAvg_def, card_intervalIcc, Finset.sum_const, card_intervalIcc, nsmul_eq_mul]
      have hHt0 : (Htilde : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      field_simp [hHt0]
    rw [hconst]
    dsimp [B]
    rw [unifAvg_def, unifAvg_def, ← mul_sub, ← Finset.sum_sub_distrib, norm_mul, norm_inv,
      Complex.norm_natCast, card_intervalIcc, ← div_eq_inv_mul]
    have hHt_pos : (0 : ℝ) < Htilde := Nat.cast_pos.mpr hHt
    rw [div_le_iff₀ hHt_pos]
    calc ‖∑ ht ∈ intervalIcc Htilde, (A n -
            unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h + ((q * m : ℕ) : ℤ) * ht)))‖
        ≤ ∑ ht ∈ intervalIcc Htilde, ‖A n -
            unifAvg (intervalIcc H) (fun h ↦ f (n + (q : ℤ) * h + ((q * m : ℕ) : ℤ) * ht))‖ :=
          norm_sum_le _ _
      _ ≤ ∑ _ht ∈ intervalIcc Htilde, 2 * ((Htilde * (q * m) : ℕ) : ℝ) / ((H * q : ℕ) : ℝ) := by
          refine Finset.sum_le_sum fun ht hht ↦ ?_
          have g_bd : IsOneBounded (fun x : ℤ ↦ f (n + (q : ℤ) * x)) := fun _ ↦ hf _
          have hs := ord_avg_shift hH g_bd ((m : ℤ) * (ht : ℤ))
          have hrew : (fun h : ℕ ↦ f (n + (q : ℤ) * ((h : ℤ) + (m : ℤ) * ht))) =
              fun h : ℕ ↦ f (n + (q : ℤ) * h + ((q * m : ℕ) : ℤ) * ht) := by
            ext h; push_cast; ring_nf
          rw [hrew] at hs
          refine hs.trans ?_
          have hht_le : ht ≤ Htilde := (mem_intervalIcc.mp hht).2
          have hnat_abs : ((m : ℤ) * (ht : ℤ)).natAbs = m * ht := by
            rw [← Nat.cast_mul, Int.natAbs_natCast]
          rw [hnat_abs]
          have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
          have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
          have hqm : 2 * ((m * ht : ℕ) : ℝ) / (H : ℝ) =
              2 * ((ht * (q * m) : ℕ) : ℝ) / ((H * q : ℕ) : ℝ) := by
            push_cast; field_simp [hq_pos.ne', hH_pos.ne']
          rw [hqm]
          gcongr
      _ = (2 * ((Htilde * (q * m) : ℕ) : ℝ) / ((H * q : ℕ) : ℝ)) * (Htilde : ℝ) := by
          rw [Finset.sum_const, card_intervalIcc, nsmul_eq_mul, mul_comm]
  have hsq_pt : ∀ n : ℤ, ‖A n‖ ^ 2 ≤
      ‖B n‖ ^ 2 + 4 * ((Htilde * (q * m) : ℕ) : ℝ) / ((H * q : ℕ) : ℝ) := fun n ↦ by
    have hdiff_le : ‖A n‖ - ‖B n‖ ≤ ‖A n - B n‖ := norm_sub_norm_le _ _
    have hsum_le : ‖A n‖ + ‖B n‖ ≤ 2 := by linarith [hA_bd n, hB_bd n]
    have h2 : (‖A n‖ + ‖B n‖) * (‖A n‖ - ‖B n‖) ≤ 2 * ‖A n - B n‖ := by
      rcases le_total 0 (‖A n‖ - ‖B n‖) with hnn | hneg
      · exact mul_le_mul hsum_le hdiff_le hnn (by positivity)
      · have hmul_nonpos : (‖A n‖ + ‖B n‖) * (‖A n‖ - ‖B n‖) ≤ 0 :=
          mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg
        exact hmul_nonpos.trans (by positivity)
    calc ‖A n‖ ^ 2 = ‖B n‖ ^ 2 + (‖A n‖ + ‖B n‖) * (‖A n‖ - ‖B n‖) := by ring
      _ ≤ ‖B n‖ ^ 2 + 2 * ‖A n - B n‖ := by linarith [h2]
      _ ≤ ‖B n‖ ^ 2 + 2 * (2 * ((Htilde * (q * m) : ℕ) : ℝ) / ((H * q : ℕ) : ℝ)) := by
          gcongr; exact hAB_diff n
      _ = ‖B n‖ ^ 2 + 4 * ((Htilde * (q * m) : ℕ) : ℝ) / ((H * q : ℕ) : ℝ) := by ring
  let U : ℤ → ℂ := fun x ↦
    ((‖unifAvg (intervalIcc Htilde)
      (fun ht ↦ f (x + ((q * m : ℕ) : ℤ) * ht))‖ ^ 2 : ℝ) : ℂ)
  have hU_bd : IsOneBounded U := fun x ↦ by
    dsimp [U]
    rw [Complex.norm_real, Real.norm_of_nonneg (sq_nonneg _)]
    have h1 := norm_unifAvg_le (intervalIcc Htilde)
      (fun ht ↦ f (x + ((q * m : ℕ) : ℤ) * ht)) zero_le_one fun _ _ ↦ hf _
    exact pow_le_one₀ (norm_nonneg _) h1
  have hB_cs : ∀ n : ℤ, ‖B n‖ ^ 2 ≤
      (unifAvg (intervalIcc H) (fun h ↦ U (n + (q : ℤ) * h))).re := fun n ↦ by
    have hB_swap : B n = unifAvg (intervalIcc H) (fun h ↦
        unifAvg (intervalIcc Htilde)
          (fun ht ↦ f (n + (q : ℤ) * h + ((q * m : ℕ) : ℤ) * ht))) := by
      dsimp [B]
      simp_rw [unifAvg_def, card_intervalIcc, Finset.mul_sum]
      rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun h _ ↦ Finset.sum_congr rfl fun ht _ ↦ ?_
      ring
    rw [hB_swap]
    have hcs := norm_unifAvg_mul_sq_le (intervalIcc H) (fun _ ↦ (1 : ℂ))
      (fun h ↦ unifAvg (intervalIcc Htilde)
        (fun ht ↦ f (n + (q : ℤ) * h + ((q * m : ℕ) : ℤ) * ht)))
    have h1_avg : (unifAvg (intervalIcc H) (fun _ ↦ ((‖(1 : ℂ)‖ ^ 2 : ℝ) : ℂ))).re = 1 := by
      rw [unifAvg_def, card_intervalIcc, Finset.sum_const, card_intervalIcc, nsmul_eq_mul]
      simp only [norm_one, one_pow, Complex.ofReal_one, mul_one]
      have hH0 : (H : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      rw [inv_mul_cancel₀ hH0, Complex.one_re]
    simp only [one_mul] at hcs
    rw [h1_avg, one_mul] at hcs
    exact hcs
  have hU_shift : ∀ h ∈ intervalIcc H,
      (logAvg (intervalIcc N) (fun n ↦ U ((n : ℤ) + (q : ℤ) * h))).re ≤
        u1LogNormSq N (q * m) Htilde f +
          3 * C_shift * Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ) := by
    intro h hh
    have hh1 : 1 ≤ h := (mem_intervalIcc.mp hh).1
    have hqh_ne : (q : ℤ) * h ≠ 0 := by positivity
    have hs := hshift hN2' hU_bd hqh_ne
    have hdiff_re : (logAvg (intervalIcc N) (fun n ↦ U ((n : ℤ) + (q : ℤ) * h))).re -
        (logAvg (intervalIcc N) (fun n ↦ U (n : ℤ))).re ≤
        ‖logAvg (intervalIcc N) (fun n ↦ U (n : ℤ)) -
          logAvg (intervalIcc N) (fun n ↦ U ((n : ℤ) + (q : ℤ) * h))‖ := by
      rw [norm_sub_rev, ← Complex.sub_re]
      exact Complex.re_le_norm _
    have hqh_le : ((q * h : ℕ) : ℝ) ≤ ((H * q : ℕ) : ℝ) := by
      have hh2 : h ≤ H := (mem_intervalIcc.mp hh).2
      exact_mod_cast show q * h ≤ H * q by nlinarith
    have hnat_abs : ((q : ℤ) * h).natAbs = q * h := by
      rw [← Nat.cast_mul, Int.natAbs_natCast]
    have h1_lt : (1 : ℝ) < 2 * Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hlogHq_ge : Real.log 2 ≤ Real.log ((H * q : ℕ) : ℝ) :=
      Real.log_le_log (by norm_num) (by exact_mod_cast hHq_ge2)
    have h1add : 1 + Real.log (((q : ℤ) * h).natAbs : ℝ) ≤ 3 * Real.log ((H * q : ℕ) : ℝ) := by
      rw [hnat_abs]
      have hle : Real.log ((q * h : ℕ) : ℝ) ≤ Real.log ((H * q : ℕ) : ℝ) :=
        Real.log_le_log (Nat.cast_pos.mpr (Nat.mul_pos hq hh1)) hqh_le
      calc 1 + Real.log ((q * h : ℕ) : ℝ)
          ≤ 2 * Real.log 2 + Real.log ((H * q : ℕ) : ℝ) := add_le_add h1_lt.le hle
        _ ≤ 2 * Real.log ((H * q : ℕ) : ℝ) + Real.log ((H * q : ℕ) : ℝ) := by gcongr
        _ = 3 * Real.log ((H * q : ℕ) : ℝ) := by ring
    have herr : C_shift * (1 + Real.log (((q : ℤ) * h).natAbs : ℝ)) / Real.log (N : ℝ) ≤
        3 * C_shift * Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ) := by
      have : C_shift * (1 + Real.log (((q : ℤ) * h).natAbs : ℝ)) ≤
          3 * C_shift * Real.log ((H * q : ℕ) : ℝ) := by nlinarith
      exact div_le_div_of_nonneg_right this hlogN_pos.le
    have hu1_eq : (logAvg (intervalIcc N) (fun n ↦ U (n : ℤ))).re =
        u1LogNormSq N (q * m) Htilde f := rfl
    linarith
  have hmain_swap :
      (logAvg (intervalIcc N) (fun n ↦
        unifAvg (intervalIcc H) (fun h ↦ U ((n : ℤ) + (q : ℤ) * h)))).re =
      (unifAvg (intervalIcc H) (fun h ↦
        logAvg (intervalIcc N) (fun n ↦ U ((n : ℤ) + (q : ℤ) * h)))).re := by
    rw [logAvg_unifAvg_comm]
  have hlog_avg_re_B :
      (logAvg (intervalIcc N) (fun n ↦ ((‖B n‖ ^ 2 : ℝ) : ℂ))).re ≤
        u1LogNormSq N (q * m) Htilde f +
          3 * C_shift * Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ) := by
    have hmono : (logAvg (intervalIcc N) (fun n ↦ ((‖B n‖ ^ 2 : ℝ) : ℂ))).re ≤
        (logAvg (intervalIcc N) (fun n ↦
          unifAvg (intervalIcc H) (fun h ↦ U ((n : ℤ) + (q : ℤ) * h)))).re := by
      have hreal : (logAvg (intervalIcc N) (fun n ↦
          unifAvg (intervalIcc H) (fun h ↦ U ((n : ℤ) + (q : ℤ) * h)))) =
          logAvg (intervalIcc N) (fun n ↦
            (((unifAvg (intervalIcc H) (fun h ↦ U ((n : ℤ) + (q : ℤ) * h))).re : ℝ) : ℂ)) := by
        refine congrArg (logAvg (intervalIcc N)) (funext fun n ↦ ?_)
        dsimp [U]
        rw [unifAvg_ofReal, Complex.ofReal_re]
      rw [hreal, logAvg_ofReal, logAvg_ofReal, Complex.ofReal_re, Complex.ofReal_re]
      refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ ↦ ?_)
        (Finset.sum_nonneg fun _ _ ↦ by positivity)
      exact div_le_div_of_nonneg_right (hB_cs (n : ℤ)) (Nat.cast_nonneg n)
    have havgH : (unifAvg (intervalIcc H) (fun h ↦
        logAvg (intervalIcc N) (fun n ↦ U ((n : ℤ) + (q : ℤ) * h)))).re ≤
        u1LogNormSq N (q * m) Htilde f +
          3 * C_shift * Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ) := by
      have hre_unif : (unifAvg (intervalIcc H) (fun h ↦
          logAvg (intervalIcc N) (fun n ↦ U ((n : ℤ) + (q : ℤ) * h)))).re =
          (H : ℝ)⁻¹ * ∑ h ∈ intervalIcc H,
            (logAvg (intervalIcc N) (fun n ↦ U ((n : ℤ) + (q : ℤ) * h))).re := by
        have hrew : (fun h : ℕ ↦ logAvg (intervalIcc N) (fun n ↦ U ((n : ℤ) + (q : ℤ) * h))) =
            fun h : ℕ ↦ (((logAvg (intervalIcc N)
              (fun n ↦ U ((n : ℤ) + (q : ℤ) * h))).re : ℝ) : ℂ) := funext fun h ↦ by
          dsimp [U]; rw [logAvg_ofReal, Complex.ofReal_re]
        rw [hrew, unifAvg_ofReal, card_intervalIcc, Complex.ofReal_re]
      rw [hre_unif]
      have hsum_le : ∑ h ∈ intervalIcc H,
            (logAvg (intervalIcc N) (fun n ↦ U ((n : ℤ) + (q : ℤ) * h))).re ≤
          (H : ℝ) * (u1LogNormSq N (q * m) Htilde f +
            3 * C_shift * Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ)) := by
        calc _ ≤ ∑ _h ∈ intervalIcc H, (u1LogNormSq N (q * m) Htilde f +
                3 * C_shift * Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ)) :=
              Finset.sum_le_sum fun h hh ↦ hU_shift h hh
          _ = _ := by rw [Finset.sum_const, card_intervalIcc, nsmul_eq_mul]
      have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
      calc (H : ℝ)⁻¹ * ∑ h ∈ intervalIcc H,
              (logAvg (intervalIcc N) (fun n ↦ U ((n : ℤ) + (q : ℤ) * h))).re
          ≤ (H : ℝ)⁻¹ * ((H : ℝ) * (u1LogNormSq N (q * m) Htilde f +
              3 * C_shift * Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ))) := by gcongr
        _ = u1LogNormSq N (q * m) Htilde f +
              3 * C_shift * Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ) := by
            field_simp [hH_pos.ne']
    linarith [hmono, hmain_swap, havgH]
  have hu1A : u1LogNormSq N q H f ≤
      (logAvg (intervalIcc N) (fun n ↦ ((‖B n‖ ^ 2 : ℝ) : ℂ))).re +
        4 * ((Htilde * (q * m) : ℕ) : ℝ) / ((H * q : ℕ) : ℝ) := by
    have hconst : (4 * ((Htilde * (q * m) : ℕ) : ℝ) / ((H * q : ℕ) : ℝ)) =
        (logAvg (intervalIcc N) (fun _ ↦
          ((4 * ((Htilde * (q * m) : ℕ) : ℝ) / ((H * q : ℕ) : ℝ) : ℝ) : ℂ))).re := by
      rw [logAvg_const (intervalIcc_nonempty_iff.mpr (by omega))
        (fun _ hn ↦ (mem_intervalIcc.mp hn).1), Complex.ofReal_re]
    rw [u1LogNormSq_def, hconst, ← Complex.add_re, ← logAvg_add]
    have hrew : logAvg (intervalIcc N) (fun n ↦ ((‖B n‖ ^ 2 : ℝ) : ℂ) +
        ((4 * ((Htilde * (q * m) : ℕ) : ℝ) / ((H * q : ℕ) : ℝ) : ℝ) : ℂ)) =
        logAvg (intervalIcc N) (fun n ↦
          ((‖B n‖ ^ 2 + 4 * ((Htilde * (q * m) : ℕ) : ℝ) / ((H * q : ℕ) : ℝ) : ℝ) : ℂ)) := by
      refine congrArg (logAvg (intervalIcc N)) (funext fun n ↦ ?_)
      push_cast; rfl
    rw [hrew, logAvg_ofReal, logAvg_ofReal, Complex.ofReal_re, Complex.ofReal_re]
    refine div_le_div_of_nonneg_right (Finset.sum_le_sum fun n _ ↦ ?_)
      (Finset.sum_nonneg fun _ _ ↦ by positivity)
    exact div_le_div_of_nonneg_right (hsq_pt (n : ℤ)) (Nat.cast_nonneg n)
  have hc1 : 3 * C_shift ≤ max (3 * C_shift) 4 := le_max_left _ _
  have hc2 : 4 ≤ max (3 * C_shift) 4 := le_max_right _ _
  have hterm1 : 0 ≤ Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ) := by
    have := Real.log_nonneg (show (1 : ℝ) ≤ (H * q : ℕ) by exact_mod_cast (by omega : 1 ≤ H * q))
    positivity
  have hterm2 : 0 ≤ ((Htilde * (q * m) : ℕ) : ℝ) / ((H * q : ℕ) : ℝ) := by positivity
  calc u1LogNormSq N q H f
      ≤ u1LogNormSq N (q * m) Htilde f +
          3 * C_shift * Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ) +
          4 * ((Htilde * (q * m) : ℕ) : ℝ) / ((H * q : ℕ) : ℝ) := by linarith
    _ ≤ u1LogNormSq N (q * m) Htilde f +
          max (3 * C_shift) 4 * Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ) +
          max (3 * C_shift) 4 * ((Htilde * (q * m) : ℕ) : ℝ) / ((H * q : ℕ) : ℝ) := by
        gcongr
    _ = u1LogNormSq N (q * m) Htilde f +
          max (3 * C_shift) 4 * (Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ) +
            ((Htilde * (q * m) : ℕ) : ℝ) / ((H * q : ℕ) : ℝ)) := by ring

/-- Local $U^1_{\log}$-norm monotonicity (`\label{gp-compar}` corrected form with square-root
error):
if $q \mid \tilde q$ and $\tilde H \tilde q < H q < N / 2$, then
$\|f\|_{U^1_{\log}[N; q, H]} \le \|f\|_{U^1_{\log}[N; \tilde q, \tilde H]} +
O\bigl(\sqrt{\frac{\log(Hq)}{\log N} + \frac{\tilde H \tilde q}{Hq}}\bigr)$. -/
theorem u1LogNorm_le_of_dvd :
    ∃ C > 0, ∀ {N q qtilde H Htilde : ℕ}, 1 ≤ q → 1 ≤ qtilde → 1 ≤ H → 1 ≤ Htilde →
      q ∣ qtilde → Htilde * qtilde < H * q → (H * q : ℝ) < (N : ℝ) / 2 →
      ∀ {f : ℤ → ℂ}, IsOneBounded f →
        u1LogNorm N q H f ≤ u1LogNorm N qtilde Htilde f +
          Real.sqrt (C * (Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ) +
            ((Htilde * qtilde : ℕ) : ℝ) / ((H * q : ℕ) : ℝ))) := by
  obtain ⟨C, hC, hsq⟩ := u1LogNormSq_le_of_dvd
  refine ⟨C, hC, fun {N q qtilde H Htilde} hq hqt hH hHt hdvd hlt hN2 {f} hf ↦ ?_⟩
  have h1 := hsq hq hqt hH hHt hdvd hlt hN2 hf
  have h_err_nn : 0 ≤ C * (Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ) +
      ((Htilde * qtilde : ℕ) : ℝ) / ((H * q : ℕ) : ℝ)) := by
    have hHq_ge1 : (1 : ℝ) ≤ (H * q : ℕ) := by exact_mod_cast (by nlinarith : 1 ≤ H * q)
    have hN_ge2 : (2 : ℝ) < (N : ℝ) := by
      have : (2 : ℝ) ≤ (H : ℝ) * (q : ℝ) := by
        have : 1 ≤ Htilde * qtilde := Nat.mul_pos hHt hqt
        exact_mod_cast (by omega : 2 ≤ H * q)
      linarith
    have := Real.log_nonneg hHq_ge1
    have := Real.log_pos (by linarith : (1 : ℝ) < (N : ℝ))
    positivity
  have hsqrt_le := Real.sqrt_le_sqrt h1
  rw [← u1LogNorm_def] at hsqrt_le
  have hadd : Real.sqrt (u1LogNormSq N qtilde Htilde f +
      C * (Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ) +
        ((Htilde * qtilde : ℕ) : ℝ) / ((H * q : ℕ) : ℝ))) ≤
      u1LogNorm N qtilde Htilde f +
        Real.sqrt (C * (Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ) +
          ((Htilde * qtilde : ℕ) : ℝ) / ((H * q : ℕ) : ℝ))) := by
    refine Real.sqrt_le_iff.mpr ⟨add_nonneg (u1LogNorm_nonneg _ _ _ _) (Real.sqrt_nonneg _), ?_⟩
    rw [add_sq, u1LogNorm_sq, Real.sq_sqrt h_err_nn]
    have hcross : 0 ≤ 2 * u1LogNorm N qtilde Htilde f *
        Real.sqrt (C * (Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ) +
          ((Htilde * qtilde : ℕ) : ℝ) / ((H * q : ℕ) : ℝ))) := by
      have := u1LogNorm_nonneg N qtilde Htilde f
      positivity
    linarith
  exact hsqrt_le.trans hadd

/-- Erratum counterexample for the literal unsquared `\label{gp-compar}` statement:
for every constant $C > 0$, choosing $q = \tilde q = \tilde H = 1$, $H = 2^K$, $N = 2^{K^2}$
for $K$ sufficiently large, and $f = \mathbf{1}_{[2^{K-1}, 2^K]}$ violates the unsquared
comparison inequality $\|f\|_{U^1_{\log}[N;1,H]} \le \|f\|_{U^1_{\log}[N;1,1]} +
C\bigl(\frac{\log(Hq)}{\log N} + \frac{\tilde H \tilde q}{Hq}\bigr)$. -/
theorem gp_compar_erratum_counterexample (C : ℝ) (hC : 0 < C) :
    ∃ (N q qtilde H Htilde : ℕ) (f : ℤ → ℂ),
      1 ≤ q ∧ 1 ≤ qtilde ∧ 1 ≤ H ∧ 1 ≤ Htilde ∧
      q ∣ qtilde ∧ Htilde * qtilde < H * q ∧ (H * q : ℝ) < (N : ℝ) / 2 ∧
      IsOneBounded f ∧
      u1LogNorm N q H f > u1LogNorm N qtilde Htilde f +
        C * (Real.log ((H * q : ℕ) : ℝ) / Real.log (N : ℝ) +
          ((Htilde * qtilde : ℕ) : ℝ) / ((H * q : ℕ) : ℝ)) := by
  obtain ⟨K, hK_big⟩ := exists_nat_gt (max 16 ((8 * (3 + 2 * C)) ^ 2))
  have hK16 : 16 < K := by
    have : (16 : ℝ) < K := lt_of_le_of_lt (le_max_left _ _) hK_big
    exact_mod_cast this
  have hK_sq : (8 * (3 + 2 * C)) ^ 2 < (K : ℝ) := lt_of_le_of_lt (le_max_right _ _) hK_big
  let H : ℕ := 2 ^ K
  let N : ℕ := 2 ^ (K ^ 2)
  let f : ℤ → ℂ := fun n ↦ if (2 ^ (K - 1) : ℤ) ≤ n ∧ n ≤ (2 ^ K : ℤ) then 1 else 0
  have hf_bd : IsOneBounded f := fun n ↦ by dsimp [f]; split_ifs <;> simp
  have hH_gt1 : 1 < H := one_lt_pow₀ (by norm_num) (by omega)
  have hK_lt_K2 : K + 1 < K ^ 2 := by nlinarith
  have hHN2 : ((H * 1 : ℕ) : ℝ) < (N : ℝ) / 2 := by
    have hpow : (2 : ℕ) ^ (K + 1) < 2 ^ (K ^ 2) := Nat.pow_lt_pow_right (by norm_num) hK_lt_K2
    have hcast : ((2 ^ (K + 1) : ℕ) : ℝ) < (N : ℝ) := by exact_mod_cast hpow
    have h2eq : ((2 ^ (K + 1) : ℕ) : ℝ) = 2 * ((H * 1 : ℕ) : ℝ) := by
      dsimp [H]; rw [Nat.mul_one, pow_succ']; push_cast; ring
    linarith
  have hlog2_pos : 0 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_gt : 1 / 2 < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogN_eq : Real.log (N : ℝ) = (K : ℝ) ^ 2 * Real.log 2 := by
    dsimp [N]; push_cast; rw [Real.log_pow]; push_cast; ring
  have hlogH_eq : Real.log ((H * 1 : ℕ) : ℝ) = (K : ℝ) * Real.log 2 := by
    dsimp [H]; rw [Nat.mul_one]; push_cast; rw [Real.log_pow]
  have hHN_le : harmonicSum (N : ℝ) ≤ 2 * (K : ℝ) ^ 2 * Real.log 2 := by
    have h1 := harmonicSum_le_one_add_log (m := (N : ℝ)) (by
      have : 1 ≤ N := Nat.one_le_pow _ _ (by norm_num)
      exact_mod_cast this)
    have hK2 : 1 ≤ (K : ℝ) ^ 2 * Real.log 2 := by
      have : (16 : ℝ) < K := by exact_mod_cast hK16
      nlinarith
    linarith [hlogN_eq]
  have hHN_ge : (K : ℝ) ^ 2 * Real.log 2 ≤ harmonicSum (N : ℝ) := by
    have h1 := log_le_harmonicSum (m := (N : ℝ)) (by
      have : 1 ≤ N := Nat.one_le_pow _ _ (by norm_num)
      exact_mod_cast this)
    linarith [hlogN_eq]
  have hHN_pos : 0 < harmonicSum (N : ℝ) := by
    have : 0 < (K : ℝ) ^ 2 * Real.log 2 := by
      have : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
      positivity
    linarith
  have hLHS_sq : 1 / (64 * (K : ℝ)) ≤ u1LogNormSq N 1 H f := by
    let M : ℕ := 2 ^ (K - 2)
    have hM_le_N : M ≤ N :=
      Nat.pow_le_pow_right (by norm_num) ((Nat.sub_le K 2).trans (by nlinarith))
    have hM_ge1 : 1 ≤ M := Nat.one_le_pow _ _ (by norm_num)
    have h2K_eq : 2 ^ K = 4 * M := by
      dsimp [M]
      rw [show K = (K - 2) + 2 by omega, pow_add]; norm_num; ring
    have h2K1_eq : 2 ^ (K - 1) = 2 * M := by
      dsimp [M]
      rw [show K - 1 = (K - 2) + 1 by omega, pow_add]; norm_num; ring
    have hn_avg : ∀ n ∈ intervalIcc M,
        (1 / 4 : ℝ) ≤ ‖unifAvg (intervalIcc H) (fun h ↦ f ((n : ℤ) + 1 * h))‖ := by
      intro n hn
      have hn' := mem_intervalIcc.mp hn
      let W : Finset ℕ := Finset.Icc (2 * M) (3 * M - 1)
      have hW_sub : W ⊆ intervalIcc H := fun h hh ↦ by
        rw [Finset.mem_Icc] at hh
        rw [mem_intervalIcc]
        omega
      have hW_card : W.card = M := by
        dsimp [W]; simp only [Nat.card_Icc]; omega
      have hval : ∀ h ∈ W, f ((n : ℤ) + 1 * h) = 1 := fun h hh ↦ by
        rw [Finset.mem_Icc] at hh
        dsimp [f]
        refine ite_eq_left_iff.mpr fun hnot ↦ False.elim (hnot ?_)
        have hlo : (2 ^ (K - 1) : ℤ) ≤ (n : ℤ) + 1 * (h : ℤ) := by
          rw [one_mul]; exact_mod_cast (by omega : 2 ^ (K - 1) ≤ n + h)
        have hhi : (n : ℤ) + 1 * (h : ℤ) ≤ (2 ^ K : ℤ) := by
          rw [one_mul]; exact_mod_cast (by omega : n + h ≤ 2 ^ K)
        exact ⟨hlo, hhi⟩
      have hnonneg : ∀ h ∈ intervalIcc H, 0 ≤ (f ((n : ℤ) + 1 * h)).re ∧
          (f ((n : ℤ) + 1 * h)).im = 0 := fun h _ ↦ by
        dsimp [f]; split_ifs <;> simp
      have hre_avg : (unifAvg (intervalIcc H) (fun h ↦ f ((n : ℤ) + 1 * h))).re =
          (H : ℝ)⁻¹ * ∑ h ∈ intervalIcc H, (f ((n : ℤ) + 1 * h)).re := by
        have hrew : (fun h : ℕ ↦ f ((n : ℤ) + 1 * h)) =
            fun h : ℕ ↦ ((f ((n : ℤ) + 1 * h)).re : ℂ) := funext fun h ↦ by
          dsimp [f]; split_ifs <;> simp
        rw [hrew, unifAvg_ofReal, card_intervalIcc, Complex.ofReal_re]
      have hre_ge : (1 / 4 : ℝ) ≤ (unifAvg (intervalIcc H) (fun h ↦ f ((n : ℤ) + 1 * h))).re := by
        rw [hre_avg]
        have hsum_ge : (M : ℝ) ≤ ∑ h ∈ intervalIcc H, (f ((n : ℤ) + 1 * h)).re := by
          calc (M : ℝ) = ∑ _h ∈ W, (1 : ℝ) := by
                rw [Finset.sum_const, hW_card, nsmul_eq_mul, mul_one]
            _ = ∑ h ∈ W, (f ((n : ℤ) + 1 * h)).re := Finset.sum_congr rfl fun h hh ↦ by
                rw [hval h hh, Complex.one_re]
            _ ≤ ∑ h ∈ intervalIcc H, (f ((n : ℤ) + 1 * h)).re :=
                Finset.sum_le_sum_of_subset_of_nonneg hW_sub fun h hh _ ↦ (hnonneg h hh).1
        have hH_pos : (0 : ℝ) < H := Nat.cast_pos.mpr (by omega)
        have hHM : (H : ℝ) = 4 * (M : ℝ) := by exact_mod_cast h2K_eq
        calc (1 / 4 : ℝ) = (H : ℝ)⁻¹ * (M : ℝ) := by
              rw [hHM]; field_simp [show (M : ℝ) ≠ 0 by exact_mod_cast (by omega : M ≠ 0)]
          _ ≤ (H : ℝ)⁻¹ * ∑ h ∈ intervalIcc H, (f ((n : ℤ) + 1 * h)).re := by gcongr
      exact hre_ge.trans (Complex.re_le_norm _)
    have hlog_num : (K : ℝ) / 2 * Real.log 2 / 16 ≤
        ∑ n ∈ intervalIcc N, ‖unifAvg (intervalIcc H) (fun h ↦ f ((n : ℤ) + 1 * h))‖ ^ 2 /
          (n : ℝ) := by
      have hsub : intervalIcc M ⊆ intervalIcc N := Finset.Icc_subset_Icc_right hM_le_N
      have hterm_ge : (K : ℝ) / 2 * Real.log 2 ≤ ∑ n ∈ intervalIcc M, ((n : ℝ)⁻¹) := by
        have hlogM : Real.log (M : ℝ) ≤ ∑ n ∈ intervalIcc M, ((n : ℝ)⁻¹) := by
          have h := log_le_harmonicSum (m := (M : ℝ)) (by exact_mod_cast hM_ge1)
          rwa [harmonicSum_def, Nat.floor_natCast, ← intervalIcc_def] at h
        have hM_log : Real.log (M : ℝ) = ((K - 2 : ℕ) : ℝ) * Real.log 2 := by
          dsimp [M]; push_cast; rw [Real.log_pow]
        have hK_half : (K : ℝ) / 2 ≤ ((K - 2 : ℕ) : ℝ) := by
          have h1 : (K : ℝ) / 2 ≤ (K : ℝ) - 2 := by
            have : (16 : ℝ) < K := by exact_mod_cast hK16
            linarith
          have h2 : ((K - 2 : ℕ) : ℝ) = (K : ℝ) - 2 := by
            rw [Nat.cast_sub (by omega)]; norm_num
          linarith
        nlinarith [hlogM, hM_log, hK_half]
      calc (K : ℝ) / 2 * Real.log 2 / 16
          ≤ (∑ n ∈ intervalIcc M, ((n : ℝ)⁻¹)) / 16 := by gcongr
        _ = ∑ n ∈ intervalIcc M, (1 / 16 : ℝ) / (n : ℝ) := by
            rw [div_eq_mul_inv, Finset.sum_mul]
            refine Finset.sum_congr rfl fun n _ ↦ by ring
        _ ≤ ∑ n ∈ intervalIcc M,
              ‖unifAvg (intervalIcc H) (fun h ↦ f ((n : ℤ) + 1 * h))‖ ^ 2 / (n : ℝ) := by
            refine Finset.sum_le_sum fun n hn ↦ ?_
            refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
            have := hn_avg n hn
            nlinarith
        _ ≤ ∑ n ∈ intervalIcc N,
              ‖unifAvg (intervalIcc H) (fun h ↦ f ((n : ℤ) + 1 * h))‖ ^ 2 / (n : ℝ) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub fun _ _ _ ↦ by positivity
    rw [u1LogNormSq_def, logAvg_ofReal, Complex.ofReal_re]
    have hden_eq : ∑ n ∈ intervalIcc N, ((n : ℝ)⁻¹) = harmonicSum (N : ℝ) := by
      rw [harmonicSum_def, Nat.floor_natCast, intervalIcc_def]
    rw [hden_eq]
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    calc 1 / (64 * (K : ℝ))
        = ((K : ℝ) / 2 * Real.log 2 / 16) / (2 * (K : ℝ) ^ 2 * Real.log 2) := by
          field_simp [hK_pos.ne', hlog2_pos.ne']; ring
      _ ≤ (∑ n ∈ intervalIcc N,
            ‖unifAvg (intervalIcc H) (fun h ↦ f ((n : ℤ) + 1 * h))‖ ^ 2 / (n : ℝ)) /
            harmonicSum (N : ℝ) := by
          refine div_le_div₀ (by positivity) hlog_num hHN_pos hHN_le
  have hLHS_ge : (1 : ℝ) / (8 * Real.sqrt (K : ℝ)) ≤ u1LogNorm N 1 H f := by
    rw [u1LogNorm_def]
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hsqrt_eq : Real.sqrt (1 / (64 * (K : ℝ))) = 1 / (8 * Real.sqrt (K : ℝ)) := by
      rw [one_div, Real.sqrt_inv, show (64 : ℝ) * K = 8 ^ 2 * K by norm_num,
        Real.sqrt_mul (by positivity), Real.sqrt_sq (by norm_num), one_div]
    rw [← hsqrt_eq]
    exact Real.sqrt_le_sqrt hLHS_sq
  have hRHS_sq : u1LogNormSq N 1 1 f ≤ 9 / (K : ℝ) ^ 2 := by
    have hsum_le : ∑ n ∈ intervalIcc N,
        ‖unifAvg (intervalIcc 1) (fun h ↦ f ((n : ℤ) + 1 * h))‖ ^ 2 / (n : ℝ) ≤ 4 := by
      let T : Finset ℕ := Finset.Icc (2 ^ (K - 1) - 1) (2 ^ K - 1)
      have hterm_zero : ∀ n ∈ intervalIcc N, n ∉ T →
          ‖unifAvg (intervalIcc 1) (fun h ↦ f ((n : ℤ) + 1 * h))‖ ^ 2 / (n : ℝ) = 0 := by
        intro n _ hnT
        have havg1 : unifAvg (intervalIcc 1) (fun h ↦ f ((n : ℤ) + 1 * h)) = f ((n : ℤ) + 1) := by
          simp [unifAvg_def, intervalIcc_def]
        rw [havg1]
        have hnot : ¬ ((2 ^ (K - 1) : ℤ) ≤ (n : ℤ) + 1 ∧ (n : ℤ) + 1 ≤ (2 ^ K : ℤ)) := by
          intro hcond
          apply hnT
          rw [Finset.mem_Icc]
          have hlo : 2 ^ (K - 1) ≤ n + 1 := by exact_mod_cast hcond.1
          have hhi : n + 1 ≤ 2 ^ K := by exact_mod_cast hcond.2
          omega
        dsimp [f]
        have hzero : (if (2 ^ (K - 1) : ℤ) ≤ (n : ℤ) + 1 ∧ (n : ℤ) + 1 ≤ (2 ^ K : ℤ)
            then (1 : ℂ) else 0) = 0 := ite_eq_right_iff.mpr fun hc ↦ False.elim (hnot hc)
        rw [hzero]; simp
      have hsum_T : ∑ n ∈ intervalIcc N,
            ‖unifAvg (intervalIcc 1) (fun h ↦ f ((n : ℤ) + 1 * h))‖ ^ 2 / (n : ℝ) =
          ∑ n ∈ (intervalIcc N).filter (· ∈ T),
            ‖unifAvg (intervalIcc 1) (fun h ↦ f ((n : ℤ) + 1 * h))‖ ^ 2 / (n : ℝ) := by
        symm
        refine Finset.sum_filter_of_ne fun n hn hn0 ↦ ?_
        by_contra hnt
        exact hn0 (hterm_zero n hn hnt)
      rw [hsum_T]
      have h2K1_ge2 : 2 ≤ 2 ^ (K - 1) := by
        simpa using Nat.pow_le_pow_right (by norm_num : 1 ≤ 2) (by omega : 1 ≤ K - 1)
      have ha_ge1 : 1 ≤ 2 ^ (K - 1) - 1 := by omega
      have hab : 2 ^ (K - 1) - 1 ≤ 2 ^ K - 1 := by
        have : 2 ^ (K - 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
        omega
      have hsub_T : (intervalIcc N).filter (· ∈ T) ⊆ T := fun _ hx ↦ (Finset.mem_filter.mp hx).2
      calc ∑ n ∈ (intervalIcc N).filter (· ∈ T),
              ‖unifAvg (intervalIcc 1) (fun h ↦ f ((n : ℤ) + 1 * h))‖ ^ 2 / (n : ℝ)
          ≤ ∑ n ∈ (intervalIcc N).filter (· ∈ T), ((n : ℝ)⁻¹) := by
            refine Finset.sum_le_sum fun n _ ↦ ?_
            rw [div_eq_mul_inv]
            refine mul_le_of_le_one_left (by positivity) ?_
            have := norm_unifAvg_le (intervalIcc 1) (fun h ↦ f ((n : ℤ) + 1 * h)) zero_le_one
              fun _ _ ↦ hf_bd _
            nlinarith [norm_nonneg (unifAvg (intervalIcc 1) (fun h ↦ f ((n : ℤ) + 1 * h)))]
        _ ≤ ∑ n ∈ T, ((n : ℝ)⁻¹) :=
            Finset.sum_le_sum_of_subset_of_nonneg hsub_T fun _ _ _ ↦ by positivity
        _ ≤ ((2 ^ (K - 1) - 1 : ℕ) : ℝ)⁻¹ +
              Real.log (((2 ^ K - 1 : ℕ) : ℝ) / ((2 ^ (K - 1) - 1 : ℕ) : ℝ)) :=
            sum_Icc_inv_le_add_log_div ha_ge1 hab
        _ ≤ 1 + Real.log 4 := by
            have h1 : ((2 ^ (K - 1) - 1 : ℕ) : ℝ)⁻¹ ≤ 1 := by
              exact inv_le_one_of_one_le₀ (by exact_mod_cast ha_ge1)
            have hdiv4 : ((2 ^ K - 1 : ℕ) : ℝ) / ((2 ^ (K - 1) - 1 : ℕ) : ℝ) ≤ 4 := by
              rw [div_le_iff₀ (Nat.cast_pos.mpr ha_ge1)]
              have hnat : 2 ^ K - 1 ≤ 4 * (2 ^ (K - 1) - 1) := by
                have h2eq : 2 ^ K = 2 * 2 ^ (K - 1) := by
                  rw [← pow_succ', show K - 1 + 1 = K by omega]
                omega
              exact_mod_cast hnat
            have hnum_pos : (0 : ℝ) < ((2 ^ K - 1 : ℕ) : ℝ) := by
              have : 2 ^ (K - 1) ≤ 2 ^ K := Nat.pow_le_pow_right (by norm_num) (by omega)
              exact_mod_cast (by omega : 0 < 2 ^ K - 1)
            have hden_pos : (0 : ℝ) < ((2 ^ (K - 1) - 1 : ℕ) : ℝ) := by exact_mod_cast ha_ge1
            have h2 := Real.log_le_log (div_pos hnum_pos hden_pos) hdiv4
            linarith
        _ ≤ 4 := by
            have hlog4 : Real.log 4 = 2 * Real.log 2 := by
              rw [show (4 : ℝ) = 2 ^ 2 by norm_num, Real.log_pow]; norm_num
            linarith [Real.log_two_lt_d9]
    rw [u1LogNormSq_def, logAvg_ofReal, Complex.ofReal_re]
    have hden_eq : ∑ n ∈ intervalIcc N, ((n : ℝ)⁻¹) = harmonicSum (N : ℝ) := by
      rw [harmonicSum_def, Nat.floor_natCast, intervalIcc_def]
    rw [hden_eq]
    have hden_ge : (1 / 2 : ℝ) * (K : ℝ) ^ 2 ≤ harmonicSum (N : ℝ) := by
      have hK2_nn : 0 ≤ (K : ℝ) ^ 2 := by positivity
      calc (1 / 2 : ℝ) * (K : ℝ) ^ 2 ≤ Real.log 2 * (K : ℝ) ^ 2 := by gcongr
        _ = (K : ℝ) ^ 2 * Real.log 2 := by ring
        _ ≤ harmonicSum (N : ℝ) := hHN_ge
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    calc (∑ n ∈ intervalIcc N,
            ‖unifAvg (intervalIcc 1) (fun h ↦ f ((n : ℤ) + 1 * h))‖ ^ 2 / (n : ℝ)) /
            harmonicSum (N : ℝ)
        ≤ 4 / ((1 / 2 : ℝ) * (K : ℝ) ^ 2) :=
            div_le_div₀ (by positivity) hsum_le (by positivity) hden_ge
      _ = 8 / (K : ℝ) ^ 2 := by ring
      _ ≤ 9 / (K : ℝ) ^ 2 := by gcongr; norm_num
  have hRHS_le : u1LogNorm N 1 1 f ≤ 3 / (K : ℝ) := by
    rw [u1LogNorm_def]
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hsqrt_eq : Real.sqrt (9 / (K : ℝ) ^ 2) = 3 / (K : ℝ) := by
      rw [Real.sqrt_div (by norm_num), Real.sqrt_sq hK_pos.le, show (9 : ℝ) = 3 ^ 2 by norm_num,
        Real.sqrt_sq (by norm_num)]
    rw [← hsqrt_eq]
    exact Real.sqrt_le_sqrt hRHS_sq
  have hlog_ratio : Real.log ((H * 1 : ℕ) : ℝ) / Real.log (N : ℝ) = 1 / (K : ℝ) := by
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    rw [hlogH_eq, hlogN_eq]
    field_simp [hK_pos.ne', hlog2_pos.ne']
  have hH_ratio : ((1 * 1 : ℕ) : ℝ) / ((H * 1 : ℕ) : ℝ) ≤ 1 / (K : ℝ) := by
    have hK_le_2K : K ≤ 2 ^ K := Nat.lt_two_pow_self.le
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hcast : (K : ℝ) ≤ ((H * 1 : ℕ) : ℝ) := by
      dsimp [H]; rw [Nat.mul_one]; exact_mod_cast hK_le_2K
    simpa using one_div_le_one_div_of_le hK_pos hcast
  have hstrict : (3 + 2 * C) / (K : ℝ) < 1 / (8 * Real.sqrt (K : ℝ)) := by
    have hK_pos : (0 : ℝ) < K := by exact_mod_cast (by omega : 0 < K)
    have hsqrt_gt : 8 * (3 + 2 * C) < Real.sqrt (K : ℝ) := by
      have := Real.sqrt_lt_sqrt (by positivity) hK_sq
      rwa [Real.sqrt_sq (by positivity)] at this
    rw [div_lt_div_iff₀ hK_pos (by positivity)]
    have hsq_eq : Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) = (K : ℝ) :=
      Real.mul_self_sqrt hK_pos.le
    calc (3 + 2 * C) * (8 * Real.sqrt (K : ℝ))
        = (8 * (3 + 2 * C)) * Real.sqrt (K : ℝ) := by ring
      _ < Real.sqrt (K : ℝ) * Real.sqrt (K : ℝ) := by gcongr
      _ = 1 * (K : ℝ) := by rw [hsq_eq, one_mul]
  refine ⟨N, 1, 1, H, 1, f, le_rfl, le_rfl, by omega, le_rfl, dvd_refl 1, by omega,
    by simpa using hHN2, hf_bd, ?_⟩
  have hcomb : u1LogNorm N 1 1 f + C * (Real.log ((H * 1 : ℕ) : ℝ) / Real.log (N : ℝ) +
      ((1 * 1 : ℕ) : ℝ) / ((H * 1 : ℕ) : ℝ)) ≤ (3 + 2 * C) / (K : ℝ) := by
    calc u1LogNorm N 1 1 f + C * (Real.log ((H * 1 : ℕ) : ℝ) / Real.log (N : ℝ) +
          ((1 * 1 : ℕ) : ℝ) / ((H * 1 : ℕ) : ℝ))
        ≤ 3 / (K : ℝ) + C * (1 / (K : ℝ) + 1 / (K : ℝ)) := by
          rw [hlog_ratio]; gcongr
      _ = (3 + 2 * C) / (K : ℝ) := by ring
  exact hcomb.trans_lt (hstrict.trans_le hLHS_ge)

end Papers.arxiv_2511_09365
