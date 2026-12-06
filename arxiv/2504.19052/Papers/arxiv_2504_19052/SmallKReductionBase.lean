module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, "On the Largest Prime factor
   of the $k$-generalized Pell numbers", arXiv:2504.19052 (v1), https://arxiv.org/abs/2504.19052.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.Data.Int.KPellBinet
public import Papers.arxiv_2504_19052.LogCertConstants

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2504_19052.KPellIdentities
import Papers.arxiv_2504_19052.Section4Bounds
import Papers.arxiv_2504_19052.SmoothFibonacci

/-!
# Shared Analytic and Batch-Certificate Machinery for Small-$k$ Reductions ($2 \le k \le 1100$)

Provides the shared analytic reductions and `checkKPellTau1Batch` wrappers used across the
parallel small-$k$ LLL-reduction modules (`SmallKReductionPart1`–`SmallKReductionPart7`) for
Herbert Batte, *"On the Largest Prime factor of the $k$-generalized Pell numbers"*
(`arXiv:2504.19052v1`).

## Main declarations

- `exists_snd_mem_of_map_fst_eq_range'`: extracts `(k, q) ∈ entries` from a kernel-verified
  `entries.map Prod.fst = List.range' a count` witness.
- `tau1_lb_of_batch`: specializes `le_abs_tau1_div_log_alpha_of_checkKPellTau1Batch` to the
  predefined dyadic enclosures `log2Lo`/`Hi`, `log3Lo`/`Hi`, `log5Lo`/`Hi`, `log7Lo`/`Hi`,
  `logPhiLo`/`Hi`, `logTenDivLo`/`Hi`, and `rPhiLo`/`Hi`.
- `n_le_480_of_tau1_lb_le_20`, `n_le_480_of_tau1_lb_gt_20`, `n_le_60_of_tau1_lb`: deduce $n \le 480$
  (Round 1) and $n \le 60$ (Round 2) from certified lower bounds on $|\tau_1(k) / \log \alpha(k)|$.

## Source correspondence

Supports Section 4.2.1 (`main.tex` lines 654–694) of `arXiv:2504.19052v1`.

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2504_19052

open Int Real

section ListHelpers

/-- If `entries.map Prod.fst = List.range' a count`, then every `k` with `a ≤ k < a + count`
appears as the first coordinate of some pair `(k, q) ∈ entries`. -/
theorem exists_snd_mem_of_map_fst_eq_range' {entries : List (ℕ × ℕ)} {a count k : ℕ}
    (hmap : entries.map Prod.fst = List.range' a count) (ha : a ≤ k) (hb : k < a + count) :
    ∃ q : ℕ, (k, q) ∈ entries := by
  have hk_mem : k ∈ entries.map Prod.fst := by
    rw [hmap, List.mem_range']; exact ⟨k - a, by omega, by omega⟩
  obtain ⟨⟨k', q⟩, hmem, hfst⟩ := List.mem_map.mp hk_mem
  dsimp at hfst; subst hfst; exact ⟨q, hmem⟩

end ListHelpers

section AnalyticBounds

private lemma log_kPellRoot_gt_88 {k : ℕ} (hk : 2 ≤ k) :
    (88 / 100 : ℝ) < Real.log (Int.kPellRoot k) := by
  have hb := Real.exp_bound (x := (22 / 25 : ℝ)) (by norm_num) (n := 6) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb
  norm_num [Nat.factorial] at hb
  have hsqrt2 : (1414 / 1000 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h1 : (88 / 100 : ℝ) < Real.log (1 + Real.sqrt 2) := by
    rw [show (88 / 100 : ℝ) = 22 / 25 by norm_num, Real.lt_log_iff_exp_lt (by positivity)]
    linarith only [(abs_le.mp hb).2, hsqrt2]
  exact h1.trans_le (Real.log_le_log (by positivity) (Int.one_add_sqrt_two_le_kPellRoot hk))

private lemma log_kPellRoot_gt_95_of_ge_21 {k : ℕ} (hk : 21 ≤ k) :
    (95 / 100 : ℝ) < Real.log (Int.kPellRoot k) := by
  have hsqrt5 : (2236 / 1000 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have hφ_gt : (1618 / 1000 : ℝ) < Real.goldenRatio := by
    rw [Real.goldenRatio]; linarith only [hsqrt5]
  have hφ_sq : (26179 / 10000 : ℝ) < Real.goldenRatio ^ 2 := by
    nlinarith only [hφ_gt]
  have hφ3 : (4 : ℝ) < Real.goldenRatio ^ 3 :=
    (by norm_num : (4 : ℝ) < (1618 / 1000 : ℝ) ^ 3).trans
      (pow_lt_pow_left₀ hφ_gt (by norm_num) (by decide))
  have hφ21 : (1000 : ℝ) < Real.goldenRatio ^ 21 := by
    calc (1000 : ℝ) < 4 ^ 7 := by norm_num
      _ < (Real.goldenRatio ^ 3) ^ 7 := pow_lt_pow_left₀ hφ3 (by norm_num) (by decide)
      _ = Real.goldenRatio ^ 21 := by rw [← pow_mul]
  have hφk : (1000 : ℝ) < Real.goldenRatio ^ k :=
    hφ21.trans_le (pow_le_pow_right₀ Real.one_lt_goldenRatio.le hk)
  have hφ_neg : Real.goldenRatio ^ (-(k : ℤ)) < 1 / 1000 := by
    rw [zpow_neg, zpow_natCast, inv_lt_comm₀ (pow_pos Real.goldenRatio_pos k) (by norm_num)]
    linarith only [hφk]
  have hα_gt : (26 / 10 : ℝ) < Int.kPellRoot k := by
    have hlow := goldenRatio_sq_mul_one_sub_lt_kPellRoot (by omega : 2 ≤ k)
    have hprod : (26 / 10 : ℝ) < Real.goldenRatio ^ 2 * (1 - Real.goldenRatio ^ (-(k : ℤ))) := by
      nlinarith only [hφ_sq, hφ_neg]
    exact hprod.trans hlow
  have hb := Real.exp_bound (x := (19 / 20 : ℝ)) (by norm_num) (n := 6) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb
  norm_num [Nat.factorial] at hb
  have hexp_lt : Real.exp (95 / 100 : ℝ) < Int.kPellRoot k := by
    rw [show (95 / 100 : ℝ) = 19 / 20 by norm_num]
    linarith only [(abs_le.mp hb).2, hα_gt]
  exact (Real.lt_log_iff_exp_lt (Int.kPellRoot_pos (by omega))).mpr hexp_lt

private lemma abs_tau1_div_log_alpha_lt_contra {k n a b c d E : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n)
    (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d)
    (htau : (1 : ℝ) / (2 : ℝ) ^ E ≤
      |((a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 +
          (d : ℝ) * Real.log 7 - (n : ℝ) * Real.log (Int.kPellRoot k) -
          Real.log (Int.kPellBinetCoeff k (Int.kPellRoot k))) /
        Real.log (Int.kPellRoot k)|) :
    (n : ℝ) * Real.log (Int.kPellRoot k) < ((E + 3 : ℕ) : ℝ) * Real.log 2 := by
  have hub := abs_tau1_div_log_alpha_lt hk hn hprod
  have hα_pos := Int.kPellRoot_pos hk
  have hαn_pos : 0 < Int.kPellRoot k ^ n := pow_pos hα_pos n
  have h1 : (1 : ℝ) / (2 : ℝ) ^ E < 5 / Int.kPellRoot k ^ n := htau.trans_lt hub
  have h2 : Int.kPellRoot k ^ n < 5 * (2 : ℝ) ^ E := by
    have h1' := (div_lt_div_iff₀ (pow_pos (by norm_num) E) hαn_pos).mp h1
    rwa [one_mul] at h1'
  have hpow : Int.kPellRoot k ^ n < (2 : ℝ) ^ (E + 3) := by
    calc Int.kPellRoot k ^ n < 5 * (2 : ℝ) ^ E := h2
      _ < (2 : ℝ) ^ 3 * (2 : ℝ) ^ E :=
          mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) E)
      _ = (2 : ℝ) ^ (E + 3) := by rw [← pow_add, Nat.add_comm]
  have hlog := Real.log_lt_log hαn_pos hpow
  rwa [Real.log_pow, Real.log_pow] at hlog

/-- For `2 ≤ k`, `4 ≤ n`, and a certified lower bound `1 / 2 ^ 460 ≤ |τ₁ / log α(k)|`,
necessarily `n ≤ 480`. -/
theorem n_le_480_of_tau1_lb_le_20 {k n a b c d : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n)
    (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d)
    (htau : (1 : ℝ) / (2 : ℝ) ^ 460 ≤
      |((a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 +
          (d : ℝ) * Real.log 7 - (n : ℝ) * Real.log (Int.kPellRoot k) -
          Real.log (Int.kPellBinetCoeff k (Int.kPellRoot k))) /
        Real.log (Int.kPellRoot k)|) :
    n ≤ 480 := by
  by_contra! hn480
  have hlog := abs_tau1_div_log_alpha_lt_contra hk hn hprod htau
  push_cast at hlog
  have hα_mul : (481 : ℝ) * (88 / 100 : ℝ) < (n : ℝ) * Real.log (Int.kPellRoot k) :=
    calc (481 : ℝ) * (88 / 100 : ℝ)
        ≤ (n : ℝ) * (88 / 100 : ℝ) := by
          have : (481 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn480
          linarith only [this]
      _ < (n : ℝ) * Real.log (Int.kPellRoot k) :=
          mul_lt_mul_of_pos_left (log_kPellRoot_gt_88 hk) (by positivity)
  have h2_mul : (463 : ℝ) * Real.log 2 < (463 : ℝ) * 0.6932 :=
    mul_lt_mul_of_pos_left (by linarith only [Real.log_two_lt_d9]) (by norm_num)
  linarith only [hα_mul, hlog, h2_mul]

/-- For `21 ≤ k`, `4 ≤ n`, `E ≤ 640`, and `1 / 2 ^ E ≤ |τ₁ / log α(k)|`, necessarily `n ≤ 480`. -/
theorem n_le_480_of_tau1_lb_gt_20 {k n a b c d E : ℕ} (hk : 21 ≤ k) (hn : 4 ≤ n) (hE : E ≤ 640)
    (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d)
    (htau : (1 : ℝ) / (2 : ℝ) ^ E ≤
      |((a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 +
          (d : ℝ) * Real.log 7 - (n : ℝ) * Real.log (Int.kPellRoot k) -
          Real.log (Int.kPellBinetCoeff k (Int.kPellRoot k))) /
        Real.log (Int.kPellRoot k)|) :
    n ≤ 480 := by
  by_contra! hn480
  have hlog := abs_tau1_div_log_alpha_lt_contra (by omega) hn hprod htau
  push_cast at hlog
  have hE_r : (E : ℝ) + 3 ≤ 643 := by exact_mod_cast (by omega : E + 3 ≤ 643)
  have hα_mul : (481 : ℝ) * (95 / 100 : ℝ) < (n : ℝ) * Real.log (Int.kPellRoot k) :=
    calc (481 : ℝ) * (95 / 100 : ℝ)
        ≤ (n : ℝ) * (95 / 100 : ℝ) := by
          have : (481 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn480
          linarith only [this]
      _ < (n : ℝ) * Real.log (Int.kPellRoot k) :=
          mul_lt_mul_of_pos_left (log_kPellRoot_gt_95_of_ge_21 hk) (by positivity)
  have h2_mul : ((E : ℝ) + 3) * Real.log 2 < (643 : ℝ) * 0.6932 :=
    calc ((E : ℝ) + 3) * Real.log 2
        ≤ (643 : ℝ) * Real.log 2 := mul_le_mul_of_nonneg_right hE_r (Real.log_pos one_lt_two).le
      _ < (643 : ℝ) * 0.6932 :=
          mul_lt_mul_of_pos_left (by linarith only [Real.log_two_lt_d9]) (by norm_num)
  linarith only [hα_mul, hlog, h2_mul]

/-- For `2 ≤ k`, `4 ≤ n`, and `1 / 2 ^ 62 ≤ |τ₁ / log α(k)|`, necessarily `n ≤ 60`. -/
theorem n_le_60_of_tau1_lb {k n a b c d : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n)
    (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d)
    (htau : (1 : ℝ) / (2 : ℝ) ^ 62 ≤
      |((a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 +
          (d : ℝ) * Real.log 7 - (n : ℝ) * Real.log (Int.kPellRoot k) -
          Real.log (Int.kPellBinetCoeff k (Int.kPellRoot k))) /
        Real.log (Int.kPellRoot k)|) :
    n ≤ 60 := by
  by_contra! hn60
  have hlog := abs_tau1_div_log_alpha_lt_contra hk hn hprod htau
  push_cast at hlog
  have hα_mul : (61 : ℝ) * (88 / 100 : ℝ) < (n : ℝ) * Real.log (Int.kPellRoot k) :=
    calc (61 : ℝ) * (88 / 100 : ℝ)
        ≤ (n : ℝ) * (88 / 100 : ℝ) := by
          have : (61 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn60
          linarith only [this]
      _ < (n : ℝ) * Real.log (Int.kPellRoot k) :=
          mul_lt_mul_of_pos_left (log_kPellRoot_gt_88 hk) (by positivity)
  have h2_mul : (65 : ℝ) * Real.log 2 < (65 : ℝ) * 0.6932 :=
    mul_lt_mul_of_pos_left (by linarith only [Real.log_two_lt_d9]) (by norm_num)
  linarith only [hα_mul, hlog, h2_mul]

end AnalyticBounds

section BatchWrapper

/-- Specialize `le_abs_tau1_div_log_alpha_of_checkKPellTau1Batch` using the certified dyadic
enclosures at shift `sh` and `atanh` depth `depth`. -/
theorem tau1_lb_of_batch {sh depth abcdBits twoPowExp : ℕ} {entries : List (ℕ × ℕ)}
    (hsh : 1 ≤ sh)
    (hbatch : checkKPellTau1Batch sh abcdBits 1 twoPowExp
      (log2Lo sh depth) (log2Hi sh depth) (log3Lo sh depth) (log3Hi sh depth)
      (log5Lo sh depth) (log5Hi sh depth) (log7Lo sh depth) (log7Hi sh depth)
      (logPhiLo sh depth) (logPhiHi sh depth)
      (logTenDivLo sh depth) (logTenDivHi sh depth)
      (rPhiLo sh) (rPhiHi sh) entries = true)
    {k q a b c d n : ℕ} (hmem : (k, q) ∈ entries)
    (habcd : (a + b + c + d : ℝ) ≤ (2 : ℝ) ^ abcdBits) :
    (1 : ℝ) / (2 : ℝ) ^ twoPowExp ≤
      |((a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 +
          (d : ℝ) * Real.log 7 - (n : ℝ) * Real.log (Int.kPellRoot k) -
          Real.log (Int.kPellBinetCoeff k (Int.kPellRoot k))) /
        Real.log (Int.kPellRoot k)| := by
  simpa using le_abs_tau1_div_log_alpha_of_checkKPellTau1Batch hbatch
    (log2_enclosure sh depth hsh) (log3_enclosure sh depth hsh)
    (log5_enclosure sh depth hsh) (log7_enclosure sh depth hsh)
    (logPhi_enclosure sh depth hsh) (logTenDiv_enclosure sh depth hsh)
    (rPhi_enclosure sh hsh) (k, q) hmem a b c d n habcd

end BatchWrapper

end Papers.arxiv_2504_19052
