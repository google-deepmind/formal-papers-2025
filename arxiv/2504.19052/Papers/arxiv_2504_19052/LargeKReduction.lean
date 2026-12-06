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

public import PaperLib.Data.Int.KPell

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2504_19052.KPellIdentities
import Papers.arxiv_2504_19052.LogCertConstants
import Papers.arxiv_2504_19052.Section4Bounds
import Papers.arxiv_2504_19052.SmoothFibonacci

/-!
# Large-$k$ Linear-Form Reduction ($k > 1100$)

Formalizes the four-round $\tau_2 / \log \varphi$ LLL-multiplier reduction of Section 4.2.2
(`main.tex` lines 696–726) of Herbert Batte, *"On the Largest Prime factor of the $k$-generalized
Pell numbers"* (`arXiv:2504.19052v1`), eliminating every $\{2, 3, 5, 7\}$-smooth $k$-generalized
Pell number $P_n^{(k)} = 2^a \cdot 3^b \cdot 5^c \cdot 7^d$ with $k > 1100$ and $n \ge 4$.

## Main declarations

- `le_8775_of_sevenSmooth_of_gt_2500`: Round 1 (`abcdBits = 750`) reduces $k > 2500$ to
  $k \le 8775$.
- `le_2500_of_sevenSmooth`: Round 2 (`abcdBits = 180`) eliminates all $k > 2500$.
- `le_1181_of_sevenSmooth`: Round 3 (`abcdBits = 156`, sharp $\Gamma_2$ bound) reduces
  $k \le 2500$ to $k \le 1181$.
- `le_1100_of_sevenSmooth`, `no_sevenSmooth_of_gt_1100`: Round 4 (`abcdBits = 148`, sharp
  $\Gamma_2$ bound) reduces to $k \le 1100$, eliminating all $k > 1100$.

## Source correspondence

From `main.tex` (`arXiv:2504.19052v1`), Section 4.2.2
(lines 696–726).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2504_19052

open Int Real

section CertConstants

private lemma log_goldenRatio_gt_largeK : (481 / 1000 : ℝ) < Real.log Real.goldenRatio := by
  have hb := Real.exp_bound (x := (481 / 1000 : ℝ)) (by norm_num) (n := 5) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb
  norm_num [Nat.factorial] at hb
  have hsqrt5 : (2236 / 1000 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [Real.lt_log_iff_exp_lt Real.goldenRatio_pos, Real.goldenRatio]
  linarith only [(abs_le.mp hb).2, hsqrt5]

private def tau2Q1 : ℕ := natOfWords [0x0000000000000002, 0x2522568b4c4c5a0d, 0xa8f638dc9c516cd1,
  0x295fbbd816fc528b, 0x4f50cd355ced0d47, 0x2136f25a49ac521d, 0xf69987f08b9f37ae,
  0xad0e99f29fa348e5, 0xa506539f46f2c940, 0x9b2059df7e39e4d8, 0x5cc56cba18b8ce1b,
  0xfcba299a09a34b32, 0x7ce7ed3cf03426f1, 0x55a577459027c284, 0xd1f42cc8345c44b7,
  0xb451f1fc73cb89d4, 0x1217ccfe3c5ef10d, 0x925c73d477dffde7, 0x13dadebda10dc806,
  0xb0d134252c3e00ef, 0x394073bd1d596f37, 0xddf20acffd488941, 0x272f19b0ca0ff818,
  0x5ae049db72d94458, 0x923c2fa71b1a1c4c, 0xdbe8f7e4b8883d48, 0x956d2ca56d9b078b,
  0x5ca719782b4528b8, 0x8d20e0941910248e, 0x8785e31f4188a40e, 0xbd02ab7f14b3da73,
  0x70268e2df18f5bf1, 0x076172ebb35f2306, 0x66b7821b63ba7e79, 0x063a342256170ce4,
  0xd019ebb72497f6aa, 0x78441cdcbfb13b3d, 0xb62f5aa28a06a0fe, 0x898b0faeefe64a32,
  0x2e802f5b49704b7f, 0xd3965243ecb6d26c, 0x9a34cfe207d807f0, 0x09574febf25ff206,
  0xb5c618522c46daa5, 0xf168a8ae2dd10561, 0x46eebaf548d2b7e3, 0x381a84782ace2695,
  0x60ffcf9938db46f8]

private def tau2Q2 : ℕ := natOfWords [0x00000000018036ec, 0xd08ee376d5291339, 0xc5802d3b68f5e70a,
  0xcc9573e4a729e3d1, 0xcee71c09325542b7, 0x1a76a54ce577bc40, 0x7229548f09634a31,
  0xb309e7b4edb9937b, 0x95a2482c9806004b, 0x9f21de88692a40c5, 0x1727b1b7943afa7c,
  0x523f05a4d032113c]

private def tau2Q3 : ℕ := natOfWords [0x003b53ea3b035174, 0xd9735bc708e26587, 0x6cfb8b7fd7fe4858,
  0xea4bcedcf1187560, 0x28ec67c7fbdd19f4, 0xa8762adcdeddc5c1, 0xa6abc91e70fcbe49,
  0xc9a200c6efa3e54e, 0xc8e55fd069bdc7b6, 0x3b41cb434fe17ccd]

private def tau2Q4 : ℕ := natOfWords [0x00000000000a9a1a, 0xe5624169adc2866c, 0x3801862ad3c4b8a3,
  0xec059e96ec367f68, 0xdf9ca0e5574bac16, 0x2374c9c79ede0c83, 0x623a8af710d0ade7,
  0xe8d4ea2fcd1e65c5, 0xdd8693a5d3a4dd69, 0x6c10a6a7a8510084]

private theorem tau2_cert1_ok :
    checkTau2DivLogPhiCert 3840 750 1 3011
      (log2Lo 3840 9) (log2Hi 3840 9) (log3Lo 3840 9) (log3Hi 3840 9)
      (log5Lo 3840 9) (log5Hi 3840 9) (log7Lo 3840 9) (log7Hi 3840 9)
      (logPhiLo 3840 9) (logPhiHi 3840 9) (logTenDivLo 3840 9) (logTenDivHi 3840 9)
      tau2Q1 = true := by
  decide +kernel

private theorem tau2_cert2_ok :
    checkTau2DivLogPhiCert 960 180 1 730
      (log2Lo 960 7) (log2Hi 960 7) (log3Lo 960 7) (log3Hi 960 7)
      (log5Lo 960 7) (log5Hi 960 7) (log7Lo 960 7) (log7Hi 960 7)
      (logPhiLo 960 7) (logPhiHi 960 7) (logTenDivLo 960 7) (logTenDivHi 960 7)
      tau2Q2 = true := by
  decide +kernel

private theorem tau2_cert3_ok :
    checkTau2DivLogPhiCert 896 156 1 632
      (log2Lo 896 7) (log2Hi 896 7) (log3Lo 896 7) (log3Hi 896 7)
      (log5Lo 896 7) (log5Hi 896 7) (log7Lo 896 7) (log7Hi 896 7)
      (logPhiLo 896 7) (logPhiHi 896 7) (logTenDivLo 896 7) (logTenDivHi 896 7)
      tau2Q3 = true := by
  decide +kernel

private theorem tau2_cert4_ok :
    checkTau2DivLogPhiCert 896 148 1 598
      (log2Lo 896 7) (log2Hi 896 7) (log3Lo 896 7) (log3Hi 896 7)
      (log5Lo 896 7) (log5Hi 896 7) (log7Lo 896 7) (log7Hi 896 7)
      (logPhiLo 896 7) (logPhiHi 896 7) (logTenDivLo 896 7) (logTenDivHi 896 7)
      tau2Q4 = true := by
  decide +kernel

private lemma tau2_lb_of_round1 {a b c d n : ℕ}
    (habcd : (a + b + c + d : ℝ) ≤ (2 : ℝ) ^ 750) :
    (1 : ℝ) / (2 : ℝ) ^ 3011 ≤
      |((a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 +
          (d : ℝ) * Real.log 7 + Real.log ((10 : ℝ) / (5 - Real.sqrt 5)) -
          2 * (n : ℝ) * Real.log Real.goldenRatio) / Real.log Real.goldenRatio| := by
  simpa using le_abs_tau2_div_log_phi_of_checkTau2DivLogPhiCert (n := n) tau2_cert1_ok habcd
    (log2_enclosure 3840 9 (by decide)) (log3_enclosure 3840 9 (by decide))
    (log5_enclosure 3840 9 (by decide)) (log7_enclosure 3840 9 (by decide))
    (logPhi_enclosure 3840 9 (by decide)) (logTenDiv_enclosure 3840 9 (by decide))

private lemma tau2_lb_of_round2 {a b c d n : ℕ}
    (habcd : (a + b + c + d : ℝ) ≤ (2 : ℝ) ^ 180) :
    (1 : ℝ) / (2 : ℝ) ^ 730 ≤
      |((a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 +
          (d : ℝ) * Real.log 7 + Real.log ((10 : ℝ) / (5 - Real.sqrt 5)) -
          2 * (n : ℝ) * Real.log Real.goldenRatio) / Real.log Real.goldenRatio| := by
  simpa using le_abs_tau2_div_log_phi_of_checkTau2DivLogPhiCert (n := n) tau2_cert2_ok habcd
    (log2_enclosure 960 7 (by decide)) (log3_enclosure 960 7 (by decide))
    (log5_enclosure 960 7 (by decide)) (log7_enclosure 960 7 (by decide))
    (logPhi_enclosure 960 7 (by decide)) (logTenDiv_enclosure 960 7 (by decide))

private lemma tau2_lb_of_round3 {a b c d n : ℕ}
    (habcd : (a + b + c + d : ℝ) ≤ (2 : ℝ) ^ 156) :
    (1 : ℝ) / (2 : ℝ) ^ 632 ≤
      |((a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 +
          (d : ℝ) * Real.log 7 + Real.log ((10 : ℝ) / (5 - Real.sqrt 5)) -
          2 * (n : ℝ) * Real.log Real.goldenRatio) / Real.log Real.goldenRatio| := by
  simpa using le_abs_tau2_div_log_phi_of_checkTau2DivLogPhiCert (n := n) tau2_cert3_ok habcd
    (log2_enclosure 896 7 (by decide)) (log3_enclosure 896 7 (by decide))
    (log5_enclosure 896 7 (by decide)) (log7_enclosure 896 7 (by decide))
    (logPhi_enclosure 896 7 (by decide)) (logTenDiv_enclosure 896 7 (by decide))

private lemma tau2_lb_of_round4 {a b c d n : ℕ}
    (habcd : (a + b + c + d : ℝ) ≤ (2 : ℝ) ^ 148) :
    (1 : ℝ) / (2 : ℝ) ^ 598 ≤
      |((a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 +
          (d : ℝ) * Real.log 7 + Real.log ((10 : ℝ) / (5 - Real.sqrt 5)) -
          2 * (n : ℝ) * Real.log Real.goldenRatio) / Real.log Real.goldenRatio| := by
  simpa using le_abs_tau2_div_log_phi_of_checkTau2DivLogPhiCert (n := n) tau2_cert4_ok habcd
    (log2_enclosure 896 7 (by decide)) (log3_enclosure 896 7 (by decide))
    (log5_enclosure 896 7 (by decide)) (log7_enclosure 896 7 (by decide))
    (logPhi_enclosure 896 7 (by decide)) (logTenDiv_enclosure 896 7 (by decide))

end CertConstants

section ReductionRounds

/-- Round 1 of Section 4.2.2 (`abcdBits = 750`): if $k > 2500$, $n \ge 4$, and
$P_n^{(k)} = 2^a 3^b 5^c 7^d$, then $k \le 8775$. -/
theorem le_8775_of_sevenSmooth_of_gt_2500 {k n a b c d : ℕ} (hk : 2500 < k) (hn : 4 ≤ n)
    (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    k ≤ 8775 := by
  have hlb := tau2_lb_of_round1 (n := n) (sum_exponents_le_two_pow_750_of_gt_2500 hk hn hprod)
  have hub := abs_tau2_div_log_phi_lt hk hn hprod
  have hφ_pos : 0 < Real.goldenRatio ^ ((k : ℝ) / 2) :=
    Real.rpow_pos_of_pos Real.goldenRatio_pos _
  have hpow_lt : Real.goldenRatio ^ ((k : ℝ) / 2) < (2 : ℝ) ^ 3019 := by
    have h1 : (1 : ℝ) / (2 : ℝ) ^ 3011 < 140 / Real.goldenRatio ^ ((k : ℝ) / 2) :=
      hlb.trans_lt hub
    have h2 : Real.goldenRatio ^ ((k : ℝ) / 2) < 140 * (2 : ℝ) ^ 3011 := by
      have h1' := (div_lt_div_iff₀ (pow_pos (by norm_num) 3011) hφ_pos).mp h1
      rwa [one_mul] at h1'
    calc Real.goldenRatio ^ ((k : ℝ) / 2)
        < 140 * (2 : ℝ) ^ 3011 := h2
      _ < (2 : ℝ) ^ 8 * (2 : ℝ) ^ 3011 :=
          mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) 3011)
      _ = (2 : ℝ) ^ 3019 := by rw [← pow_add]
  have hlog := Real.log_lt_log hφ_pos hpow_lt
  rw [Real.log_rpow Real.goldenRatio_pos, Real.log_pow] at hlog; push_cast at hlog
  have hphi_mul : (k : ℝ) / 2 * (481 / 1000 : ℝ) < (k : ℝ) / 2 * Real.log Real.goldenRatio :=
    mul_lt_mul_of_pos_left log_goldenRatio_gt_largeK
      (div_pos (by exact_mod_cast (by omega : 0 < k)) (by norm_num))
  have h2_mul : (3019 : ℝ) * Real.log 2 < (3019 : ℝ) * 0.6932 :=
    mul_lt_mul_of_pos_left (by linarith only [Real.log_two_lt_d9]) (by norm_num)
  have hk_r : (k : ℝ) < 8702 := by linarith only [hphi_mul, hlog, h2_mul]
  exact_mod_cast (by
    have hk_nat : k < 8702 := by exact_mod_cast hk_r
    omega : k ≤ 8775)

/-- Round 2 of Section 4.2.2 (`abcdBits = 180`): no $k > 2500$, $n \ge 4$ satisfies
$P_n^{(k)} = 2^a 3^b 5^c 7^d$. -/
theorem le_2500_of_sevenSmooth {k n a b c d : ℕ} (hn : 4 ≤ n)
    (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    k ≤ 2500 := by
  by_contra! hk2500
  have hk8775 : k ≤ 8775 := le_8775_of_sevenSmooth_of_gt_2500 hk2500 hn hprod
  have hlb := tau2_lb_of_round2 (n := n)
    (sum_exponents_le_two_pow_180_of_le_8775 (by omega) hk8775 hn hprod)
  have hub := abs_tau2_div_log_phi_lt hk2500 hn hprod
  have hφ_pos : 0 < Real.goldenRatio ^ ((k : ℝ) / 2) :=
    Real.rpow_pos_of_pos Real.goldenRatio_pos _
  have hpow_lt : Real.goldenRatio ^ ((k : ℝ) / 2) < (2 : ℝ) ^ 738 := by
    have h1 : (1 : ℝ) / (2 : ℝ) ^ 730 < 140 / Real.goldenRatio ^ ((k : ℝ) / 2) :=
      hlb.trans_lt hub
    have h2 : Real.goldenRatio ^ ((k : ℝ) / 2) < 140 * (2 : ℝ) ^ 730 := by
      have h1' := (div_lt_div_iff₀ (pow_pos (by norm_num) 730) hφ_pos).mp h1
      rwa [one_mul] at h1'
    calc Real.goldenRatio ^ ((k : ℝ) / 2)
        < 140 * (2 : ℝ) ^ 730 := h2
      _ < (2 : ℝ) ^ 8 * (2 : ℝ) ^ 730 :=
          mul_lt_mul_of_pos_right (by norm_num) (pow_pos (by norm_num) 730)
      _ = (2 : ℝ) ^ 738 := by rw [← pow_add]
  have hlog := Real.log_lt_log hφ_pos hpow_lt
  rw [Real.log_rpow Real.goldenRatio_pos, Real.log_pow] at hlog; push_cast at hlog
  have hk_r : (2501 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk2500
  have hphi_mul : (2501 / 2 : ℝ) * (481 / 1000 : ℝ) < (k : ℝ) / 2 * Real.log Real.goldenRatio :=
    calc (2501 / 2 : ℝ) * (481 / 1000 : ℝ)
        ≤ (k : ℝ) / 2 * (481 / 1000 : ℝ) := by linarith only [hk_r]
      _ < (k : ℝ) / 2 * Real.log Real.goldenRatio :=
        mul_lt_mul_of_pos_left log_goldenRatio_gt_largeK (by positivity)
  have h2_mul : (738 : ℝ) * Real.log 2 < (738 : ℝ) * 0.6932 :=
    mul_lt_mul_of_pos_left (by linarith only [Real.log_two_lt_d9]) (by norm_num)
  linarith only [hphi_mul, hlog, h2_mul]

private lemma sixteen_mul_n_lt_two_pow_of_le_K {k n a b c d K B E : ℕ}
    (hk : 2 ≤ k) (hkK : k ≤ K) (hn : 4 ≤ n) (hKm : (K : ℝ) < (2 : ℝ) ^ B)
    (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d)
    (hbound : 16 * (2.3 * 10 ^ 23 * (K : ℝ) ^ 7 * ((B : ℝ) * 0.6932) ^ 3) ≤ (2 : ℝ) ^ E) :
    16 * (n : ℝ) < (2 : ℝ) ^ E := by
  have hpos : 1 ≤ Int.kPellStdSeq k n := kPellStdSeq_pos (by omega)
  have hP : maxPrimeFacConv (Int.kPellStdSeq k n) ≤ 7 :=
    (maxPrimeFacConv_le_seven_iff_exists_sevenSmooth hpos).mpr ⟨a, b, c, d, hprod⟩
  have hn_lt := lemma_4_1_a hk hn hP
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hkK_r : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
  have hK_pos : (0 : ℝ) < (K : ℝ) := by linarith only [hk_r, hkK_r]
  have hlog2_lt : Real.log 2 < 0.6932 := by linarith only [Real.log_two_lt_d9]
  have hlogK_lt : Real.log (K : ℝ) < (B : ℝ) * 0.6932 := by
    have h1 := Real.log_lt_log hK_pos hKm
    rw [Real.log_pow] at h1
    nlinarith only [h1, hlog2_lt]
  have hlogk_lt : Real.log (k : ℝ) < (B : ℝ) * 0.6932 :=
    (Real.log_le_log (by positivity) hkK_r).trans_lt hlogK_lt
  have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (by linarith only [hk_r])
  have hk7_le : (k : ℝ) ^ 7 ≤ (K : ℝ) ^ 7 := pow_le_pow_left₀ (by positivity) hkK_r 7
  have hlogk3_lt : (Real.log (k : ℝ)) ^ 3 < ((B : ℝ) * 0.6932) ^ 3 :=
    pow_lt_pow_left₀ hlogk_lt hlogk_nn (by decide)
  have hn_ub : (n : ℝ) < 2.3 * 10 ^ 23 * (K : ℝ) ^ 7 * ((B : ℝ) * 0.6932) ^ 3 := by
    have hmul1 : 2.3 * 10 ^ 23 * (k : ℝ) ^ 7 ≤ 2.3 * 10 ^ 23 * (K : ℝ) ^ 7 :=
      mul_le_mul_of_nonneg_left hk7_le (by positivity)
    have hmul2 : (2.3 * 10 ^ 23 * (k : ℝ) ^ 7) * (Real.log (k : ℝ)) ^ 3 <
        (2.3 * 10 ^ 23 * (K : ℝ) ^ 7) * ((B : ℝ) * 0.6932) ^ 3 :=
      mul_lt_mul' hmul1 hlogk3_lt (by positivity) (by positivity)
    exact hn_lt.trans hmul2
  linarith only [hn_ub, hbound]

/-- Round 3 of Section 4.2.2 (`abcdBits = 156`, sharp $\Gamma_2$ estimate): reduces $k \le 2500$
to $k \le 1181$. -/
theorem le_1181_of_sevenSmooth {k n a b c d : ℕ} (hn : 4 ≤ n)
    (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    k ≤ 1181 := by
  have hk2500 : k ≤ 2500 := le_2500_of_sevenSmooth hn hprod
  by_contra! hk1181
  have hk2 : 2 ≤ k := by omega
  have hlb := tau2_lb_of_round3 (n := n)
    (sum_exponents_le_two_pow_156_of_le_2500 hk2 hk2500 hn hprod)
  have hub := abs_tau2_div_log_phi_lt_sharp (by omega) hk2500 hn hprod
  have h16n := sixteen_mul_n_lt_two_pow_of_le_K hk2 hk2500 hn
    (K := 2500) (B := 12) (E := 170) (by norm_num) hprod (by norm_num)
  have hφ_pos : 0 < Real.goldenRatio ^ (k - 2) := pow_pos Real.goldenRatio_pos _
  have hpow_lt : Real.goldenRatio ^ (k - 2) < (2 : ℝ) ^ 802 := by
    have h1 : (1 : ℝ) / (2 : ℝ) ^ 632 < 16 * (n : ℝ) / Real.goldenRatio ^ (k - 2) :=
      hlb.trans_lt hub
    have h2 : Real.goldenRatio ^ (k - 2) < 16 * (n : ℝ) * (2 : ℝ) ^ 632 := by
      have h1' := (div_lt_div_iff₀ (pow_pos (by norm_num) 632) hφ_pos).mp h1
      rwa [one_mul] at h1'
    calc Real.goldenRatio ^ (k - 2)
        < 16 * (n : ℝ) * (2 : ℝ) ^ 632 := h2
      _ < (2 : ℝ) ^ 170 * (2 : ℝ) ^ 632 :=
          mul_lt_mul_of_pos_right h16n (pow_pos (by norm_num) 632)
      _ = (2 : ℝ) ^ 802 := by rw [← pow_add]
  have hlog := Real.log_lt_log hφ_pos hpow_lt
  rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog
  have hk2_r : (1180 : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1180 ≤ k - 2)
  have hphi_mul : (1180 : ℝ) * (481 / 1000 : ℝ) < ((k - 2 : ℕ) : ℝ) * Real.log Real.goldenRatio :=
    calc (1180 : ℝ) * (481 / 1000 : ℝ)
        ≤ ((k - 2 : ℕ) : ℝ) * (481 / 1000 : ℝ) := by linarith only [hk2_r]
      _ < ((k - 2 : ℕ) : ℝ) * Real.log Real.goldenRatio :=
        mul_lt_mul_of_pos_left log_goldenRatio_gt_largeK (by positivity)
  have h2_mul : (802 : ℝ) * Real.log 2 < (802 : ℝ) * 0.6932 :=
    mul_lt_mul_of_pos_left (by linarith only [Real.log_two_lt_d9]) (by norm_num)
  linarith only [hphi_mul, hlog, h2_mul]

/-- Round 4 of Section 4.2.2 (`abcdBits = 148`, sharp $\Gamma_2$ estimate): reduces $k \le 1181$
to $k \le 1100$. -/
theorem le_1100_of_sevenSmooth {k n a b c d : ℕ} (hn : 4 ≤ n)
    (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    k ≤ 1100 := by
  have hk1181 : k ≤ 1181 := le_1181_of_sevenSmooth hn hprod
  by_contra! hk1100
  have hk2 : 2 ≤ k := by omega
  have hlb := tau2_lb_of_round4 (n := n)
    (sum_exponents_le_two_pow_148_of_le_1181 hk2 hk1181 hn hprod)
  have hub := abs_tau2_div_log_phi_lt_sharp (by omega) (by omega) hn hprod
  have h16n := sixteen_mul_n_lt_two_pow_of_le_K hk2 hk1181 hn
    (K := 1181) (B := 11) (E := 162) (by norm_num) hprod (by norm_num)
  have hφ_pos : 0 < Real.goldenRatio ^ (k - 2) := pow_pos Real.goldenRatio_pos _
  have hpow_lt : Real.goldenRatio ^ (k - 2) < (2 : ℝ) ^ 760 := by
    have h1 : (1 : ℝ) / (2 : ℝ) ^ 598 < 16 * (n : ℝ) / Real.goldenRatio ^ (k - 2) :=
      hlb.trans_lt hub
    have h2 : Real.goldenRatio ^ (k - 2) < 16 * (n : ℝ) * (2 : ℝ) ^ 598 := by
      have h1' := (div_lt_div_iff₀ (pow_pos (by norm_num) 598) hφ_pos).mp h1
      rwa [one_mul] at h1'
    calc Real.goldenRatio ^ (k - 2)
        < 16 * (n : ℝ) * (2 : ℝ) ^ 598 := h2
      _ < (2 : ℝ) ^ 162 * (2 : ℝ) ^ 598 :=
          mul_lt_mul_of_pos_right h16n (pow_pos (by norm_num) 598)
      _ = (2 : ℝ) ^ 760 := by rw [← pow_add]
  have hlog := Real.log_lt_log hφ_pos hpow_lt
  rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog
  have hk2_r : (1099 : ℝ) ≤ ((k - 2 : ℕ) : ℝ) := by exact_mod_cast (by omega : 1099 ≤ k - 2)
  have hphi_mul : (1099 : ℝ) * (481 / 1000 : ℝ) < ((k - 2 : ℕ) : ℝ) * Real.log Real.goldenRatio :=
    calc (1099 : ℝ) * (481 / 1000 : ℝ)
        ≤ ((k - 2 : ℕ) : ℝ) * (481 / 1000 : ℝ) := by linarith only [hk2_r]
      _ < ((k - 2 : ℕ) : ℝ) * Real.log Real.goldenRatio :=
        mul_lt_mul_of_pos_left log_goldenRatio_gt_largeK (by positivity)
  have h2_mul : (760 : ℝ) * Real.log 2 < (760 : ℝ) * 0.69315 :=
    mul_lt_mul_of_pos_left (by linarith only [Real.log_two_lt_d9]) (by norm_num)
  linarith only [hphi_mul, hlog, h2_mul]

/-- Complete elimination of large orders $k > 1100$: no $k$-generalized Pell number
$P_n^{(k)}$ with $k > 1100$ and $n \ge 4$ is $\{2, 3, 5, 7\}$-smooth. -/
theorem no_sevenSmooth_of_gt_1100 {k n a b c d : ℕ} (hk : 1100 < k) (hn : 4 ≤ n)
    (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    False :=
  (le_1100_of_sevenSmooth hn hprod).not_gt hk

end ReductionRounds

end Papers.arxiv_2504_19052
