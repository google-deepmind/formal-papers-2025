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
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Data.Finset.NatDivisors
public import Mathlib.Data.Nat.Totient

import PaperLib.NumberTheory.Analytic.FareyArcs.Basic
import PaperLib.NumberTheory.Analytic.FareyArcs.ReciprocalSum
import PaperLib.NumberTheory.ExponentialSum.WeylDifferencing
import PaperLib.NumberTheory.ExponentialSum.WeylInequality
import PaperLib.NumberTheory.SmoothNumbers.DivisorTotient
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
import Mathlib.NumberTheory.ArithmeticFunction.Moebius
import Mathlib.NumberTheory.DiophantineApproximation.Basic
import TauCeti.Data.Int.GCD

/-!
# Polynomial Weyl Estimates and Reduced-Residue Gauss Sum Decay

This module proves divisor-power moment bounds, 1D log-power and log-free rational-approximation
forms of Weyl's inequality for monomial phases $e(\theta n^m)$, and power-saving bounds for
complete and reduced-residue modular monomial exponential sums, all under standard Lean axioms.

## Main declarations

* `sum_Icc_card_divisors_pow_le`: moment bound $\sum_{n \le M} \tau(n)^k \le M (\log M + 1)^{2^k}$.
* `exists_nat_approx_of_weylSum`: log-power 1D Weyl rational approximation for $e(\theta n^m)$.
* `norm_sum_coprime_pow_stdExp_le`: power-saving decay for reduced-residue monomial Gauss sums.
* `exists_nat_approx_logFree_of_weylSum`: log-free 1D Weyl rational approximation via major-arc
  Riemann-sum / oscillatory-integral asymptotics.

## Source correspondence

`sums-products-main.tex` (`arXiv:2511.09365v2`):
* Section 3 & Appendix B: 1D polynomial Weyl rational approximation (with and without
  logarithmic losses) and Hua-type modular Gauss sum bounds.

## Formalization Notes

None.
-/

public section

namespace Papers.arxiv_2511_09365

open Finset
open scoped Polynomial

/-! ### 1. Divisor-Power Moment Bound -/

/-- Moment bound for powers of the divisor function: for $M \ge 1$ and $k \in \mathbb{N}$,
$\sum_{1 \le n \le M} \tau(n)^k \le M (\log M + 1)^{2^k}$. -/
theorem sum_Icc_card_divisors_pow_le {M : ℕ} (hM : 1 ≤ M) (k : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ k ≤
      (M : ℝ) * (Real.log (M : ℝ) + 1) ^ (2 ^ k) := by
  calc ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ k
      ≤ ∑ n ∈ Finset.Icc 1 M, (M : ℝ) * ((n.divisors.card : ℝ) ^ k / (n : ℝ)) := by
        refine Finset.sum_le_sum fun n hn ↦ ?_
        have hn0 : (0 : ℝ) < n := Nat.cast_pos.mpr (Finset.mem_Icc.mp hn).1
        have hnM : (n : ℝ) ≤ M := by exact_mod_cast (Finset.mem_Icc.mp hn).2
        exact (by field_simp [hn0.ne'] : (n.divisors.card : ℝ) ^ k =
          (n : ℝ) * ((n.divisors.card : ℝ) ^ k / (n : ℝ))).trans_le
          (mul_le_mul_of_nonneg_right hnM (by positivity))
    _ = (M : ℝ) * ∑ n ∈ Finset.Icc 1 M, (n.divisors.card : ℝ) ^ k / (n : ℝ) :=
        (Finset.mul_sum _ _ _).symm
    _ ≤ (M : ℝ) * (Real.log (M : ℝ) + 1) ^ (2 ^ k) :=
        mul_le_mul_of_nonneg_left (Nat.sum_Icc_card_divisors_pow_div_le hM k) (by positivity)

/-! ### 2. 1D Log-Power Polynomial Weyl Rational Approximation -/

private lemma log_div_eps_bounds {N : ℕ} {ε : ℝ} (hN : 2 ≤ N) (hε0 : 0 < ε) (hε : ε < 1 / 2) :
    4 / 3 < Real.log (N : ℝ) / ε ∧ Real.log (N : ℝ) ≤ Real.log (N : ℝ) / ε ∧
      ε⁻¹ ≤ 2 * (Real.log (N : ℝ) / ε) := by
  have hlog2 : (2 / 3 : ℝ) < Real.log (N : ℝ) :=
    (by linarith [Real.log_two_gt_d9] : (2 / 3 : ℝ) < Real.log 2).trans_le
      (Real.log_le_log zero_lt_two (by exact_mod_cast hN))
  have hinv : 2 < ε⁻¹ := (lt_inv_comm₀ zero_lt_two hε0).mpr (by linarith)
  refine ⟨?_, ?_, ?_⟩
  · rw [div_eq_mul_inv]
    exact (by norm_num : (4 / 3 : ℝ) = (2 / 3) * 2).trans_lt
      (mul_lt_mul'' hlog2 hinv (by norm_num) zero_le_two)
  · rw [div_eq_mul_inv]; exact le_mul_of_one_le_right (by linarith) (by linarith)
  · rw [div_eq_mul_inv]; nlinarith [mul_lt_mul_of_pos_right hlog2 (inv_pos.mpr hε0)]

private lemma sum_intervalIcc_stdExp_linear_eq (N : ℕ) (θ : ℝ) :
    ∑ n ∈ intervalIcc N, CircleMethod.stdExp (θ * (n : ℝ) ^ 1) =
      ∑ k ∈ Finset.Ioc (0 : ℤ) N, CircleMethod.stdExp ((k : ℝ) * θ) := by
  rw [intervalIcc_def]
  refine Finset.sum_bij (fun n _ ↦ (n : ℤ))
    (fun n hn ↦ by rw [Finset.mem_Icc] at hn; rw [Finset.mem_Ioc]; omega)
    (fun _ _ _ _ hab ↦ Int.ofNat.inj hab)
    (fun k hk ↦ ⟨k.toNat,
      by rw [Finset.mem_Ioc] at hk; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      by rw [Finset.mem_Ioc] at hk; exact Int.toNat_of_nonneg (by omega)⟩)
    (fun n _ ↦ by rw [pow_one, Int.cast_natCast, mul_comm])

private lemma sum_intervalIcc_stdExp_pow_eq_Ico_poly (m N : ℕ) (θ : ℝ) :
    ∑ n ∈ intervalIcc N, CircleMethod.stdExp (θ * (n : ℝ) ^ m) =
      ∑ j ∈ Finset.Ico (0 : ℤ) N, CircleMethod.stdExp
        ((Polynomial.C θ * (Polynomial.X + Polynomial.C 1) ^ m).eval (j : ℝ)) := by
  rw [intervalIcc_def]
  refine Finset.sum_bij (fun n _ ↦ (n : ℤ) - 1)
    (fun n hn ↦ by rw [Finset.mem_Icc] at hn; rw [Finset.mem_Ico]; omega)
    (fun a _ b _ hab ↦ by omega)
    (fun j hj ↦ ⟨(j + 1).toNat,
      by rw [Finset.mem_Ico] at hj; exact Finset.mem_Icc.mpr ⟨by omega, by omega⟩,
      by rw [Finset.mem_Ico] at hj; have := Int.toNat_of_nonneg (a := j + 1) (by omega); omega⟩)
    (fun n _ ↦ by simp only [Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
      Polynomial.eval_add, Polynomial.eval_X, Int.cast_sub, Int.cast_natCast, Int.cast_one,
      sub_add_cancel])

private lemma natDegree_shifted_monomial_le (m : ℕ) (θ : ℝ) :
    (Polynomial.C θ * (Polynomial.X + Polynomial.C (1 : ℝ)) ^ m).natDegree ≤ m := by
  have hm_deg : ((Polynomial.X + Polynomial.C (1 : ℝ)) ^ m).natDegree = m := by
    rw [(Polynomial.monic_X_add_C (1 : ℝ)).natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
  exact (Polynomial.natDegree_C_mul_le θ _).trans hm_deg.le

private lemma coeff_shifted_monomial (m : ℕ) (θ : ℝ) :
    (Polynomial.C θ * (Polynomial.X + Polynomial.C (1 : ℝ)) ^ m).coeff m = θ := by
  set P : ℝ[X] := (Polynomial.X + Polynomial.C (1 : ℝ)) ^ m
  have hmon : P.Monic := (Polynomial.monic_X_add_C (1 : ℝ)).pow m
  have hm_deg : P.natDegree = m := by
    dsimp [P]
    rw [(Polynomial.monic_X_add_C (1 : ℝ)).natDegree_pow, Polynomial.natDegree_X_add_C, mul_one]
  have hc : P.coeff m = 1 := hm_deg ▸ hmon.coeff_natDegree
  rw [Polynomial.coeff_C_mul, hc, mul_one]

private lemma le_two_pow_pred {m : ℕ} (hm : 2 ≤ m) : m ≤ 2 ^ (m - 1) := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hm; simp only [show 2 + k - 1 = k + 1 by omega]
  induction k with
  | zero => norm_num
  | succ k ih =>
      have hk1 : 1 ≤ 2 ^ (k + 1) := Nat.one_le_pow _ _ (by norm_num)
      exact (by omega : 2 + (k + 1) ≤ 2 ^ (k + 1) + 2 ^ (k + 1)).trans_eq (by ring)

private lemma norm_weylSum_pow_le_sum_expSumCap {m N : ℕ} (hm : 2 ≤ m) (hN : 1 ≤ N) (θ : ℝ) :
    ‖∑ n ∈ intervalIcc N, CircleMethod.stdExp (θ * (n : ℝ) ^ m)‖ ^ (2 ^ (m - 1)) ≤
      (2 * (N : ℝ)) ^ (2 ^ (m - 1) - m) *
        (((m - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m - 2) * (N : ℝ) ^ (m - 1) +
          (2 : ℝ) ^ (m - 1) * ∑ u ∈ Finset.Icc 1 (m.factorial * N ^ (m - 1)),
            (u.divisors.card : ℝ) ^ (m - 1) * Real.expSumCap (N : ℝ) ((u : ℝ) * θ)) := by
  rw [sum_intervalIcc_stdExp_pow_eq_Ico_poly]
  have hsharp := Polynomial.norm_sum_stdExp_pow_le_sharp hm hN (natDegree_shifted_monomial_le m θ)
  rw [coeff_shifted_monomial] at hsharp
  refine hsharp.trans (mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m - 1)))) (by positivity))
  exact (Finset.sum_le_sum fun h _ ↦ Real.linearExpBound_le_expSumCap N _).trans
    (PaperLib.Nat.sum_piFinset_Ico_le_sum_Icc_card_divisors_pow (r := m - 1) (H := N)
      (Nat.factorial_pos m) (g := fun u : ℕ ↦ Real.expSumCap (N : ℝ) ((u : ℝ) * θ))
      (fun _ ↦ Real.expSumCap_nonneg (Nat.cast_nonneg N) _))

private lemma sum_expSumCap_weyl_le_of_rat_approx {m N q : ℕ} {a : ℤ} {θ L G : ℝ}
    (hm : 2 ≤ m) (hN : 2 ≤ N) (hq : 1 ≤ q) (hcop : IsCoprime a (q : ℤ))
    (happrox : |θ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2) (hL1 : 1 ≤ L) (hlogN : Real.log (N : ℝ) ≤ L)
    (hG1 : 1 ≤ G) (hGN : G ≤ (N : ℝ)) (hGq : G ≤ (q : ℝ)) (hq_hi : (q : ℝ) ≤ (N : ℝ) ^ m / G) :
    ∑ u ∈ Finset.Icc 1 (m.factorial * N ^ (m - 1)), Real.expSumCap (N : ℝ) ((u : ℝ) * θ) ≤
      (18 * (m.factorial : ℝ) + 6) * ((m : ℝ) + 1) * L * (N : ℝ) ^ m / G := by
  set M : ℕ := m.factorial * N ^ (m - 1)
  have hM1 : 1 ≤ M := Nat.mul_pos (Nat.factorial_pos m) (Nat.pow_pos (by omega))
  have hrec := CircleMethod.sum_Icc_expSumCap_const_le hq hM1 (Nat.cast_nonneg N) hcop happrox
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hG_pos : 0 < G := by positivity
  have hq_le_Nm : (q : ℝ) ≤ (N : ℝ) ^ m := hq_hi.trans (div_le_self (by positivity) hG1)
  have hlogq : 1 + Real.log (q : ℝ) ≤ ((m : ℝ) + 1) * L := by
    have hlq : Real.log (q : ℝ) ≤ (m : ℝ) * L := (Real.log_le_log hq_pos hq_le_Nm).trans
      ((Real.log_pow (N : ℝ) m).trans_le (mul_le_mul_of_nonneg_left hlogN (Nat.cast_nonneg m)))
    nlinarith
  have hMN : (M : ℝ) * (N : ℝ) = (m.factorial : ℝ) * (N : ℝ) ^ m := by
    dsimp [M]; push_cast; rw [mul_assoc, ← pow_succ, show m - 1 + 1 = m by omega]
  have hNm1_G : (N : ℝ) ^ (m - 1) ≤ (N : ℝ) ^ m / G := by
    rw [le_div_iff₀ hG_pos, show m = (m - 1) + 1 by omega, pow_succ]
    exact mul_le_mul_of_nonneg_left hGN (by positivity)
  have hMm1 : (M : ℝ) ≤ (m.factorial : ℝ) * ((N : ℝ) ^ m / G) := by
    dsimp [M]; push_cast; exact mul_le_mul_of_nonneg_left hNm1_G (by positivity)
  have hN_le : (N : ℝ) ≤ (N : ℝ) ^ m / G := by
    refine (?_ : (N : ℝ) ≤ (N : ℝ) ^ (m - 1)).trans hNm1_G
    conv_lhs => rw [← pow_one (N : ℝ)]
    exact pow_le_pow_right₀ (by exact_mod_cast (by omega : 1 ≤ N)) (by omega)
  have hmL1 : 1 ≤ ((m : ℝ) + 1) * L := by nlinarith
  have hfac_nn : (0 : ℝ) ≤ 6 * (m.factorial : ℝ) := by positivity
  have hterm1 : (3 * (M : ℝ) / (q : ℝ)) * (2 * (N : ℝ)) ≤
      6 * (m.factorial : ℝ) * ((m : ℝ) + 1) * L * ((N : ℝ) ^ m / G) := by
    have h1 : (3 * (M : ℝ) / (q : ℝ)) * (2 * (N : ℝ)) ≤
        6 * (m.factorial : ℝ) * ((N : ℝ) ^ m / G) := by
      rw [show (3 * (M : ℝ) / (q : ℝ)) * (2 * (N : ℝ)) = 6 * ((M : ℝ) * (N : ℝ)) / (q : ℝ) by ring,
        hMN, show 6 * ((m.factorial : ℝ) * (N : ℝ) ^ m) / (q : ℝ) =
          6 * (m.factorial : ℝ) * ((N : ℝ) ^ m / (q : ℝ)) by ring]
      exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_left (by positivity) hG_pos hGq) hfac_nn
    exact h1.trans ((by ring : 6 * (m.factorial : ℝ) * ((N : ℝ) ^ m / G) =
      6 * (m.factorial : ℝ) * 1 * ((N : ℝ) ^ m / G)).trans_le
      ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmL1 hfac_nn)
        (by positivity)).trans_eq (by ring)))
  have hterm2 : (3 * (M : ℝ) / (q : ℝ)) * (4 * (q : ℝ) * (1 + Real.log (q : ℝ))) ≤
      12 * (m.factorial : ℝ) * ((m : ℝ) + 1) * L * ((N : ℝ) ^ m / G) := by
    rw [show (3 * (M : ℝ) / (q : ℝ)) * (4 * (q : ℝ) * (1 + Real.log (q : ℝ))) =
      12 * (M : ℝ) * (1 + Real.log (q : ℝ)) by field_simp [hq_pos.ne']; norm_num]
    exact (mul_le_mul (mul_le_mul_of_nonneg_left hMm1 (by norm_num)) hlogq
      (by positivity) (by positivity)).trans_eq (by ring)
  have hterm3 : 2 * (N : ℝ) + 4 * (q : ℝ) * (1 + Real.log (q : ℝ)) ≤
      6 * ((m : ℝ) + 1) * L * ((N : ℝ) ^ m / G) := by
    have hq_part := (mul_le_mul (mul_le_mul_of_nonneg_left hq_hi (by norm_num : (0 : ℝ) ≤ 4))
      hlogq (by positivity) (by positivity)).trans_eq
      (by ring : 4 * ((N : ℝ) ^ m / G) * (((m : ℝ) + 1) * L) =
        4 * ((m : ℝ) + 1) * L * ((N : ℝ) ^ m / G))
    have hN_part : 2 * (N : ℝ) ≤ 2 * ((m : ℝ) + 1) * L * ((N : ℝ) ^ m / G) :=
      (by linarith : 2 * (N : ℝ) ≤ 2 * 1 * ((N : ℝ) ^ m / G)).trans
        ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hmL1 (by norm_num))
          (by positivity)).trans_eq (by ring))
    linarith
  refine hrec.trans ?_
  have hexp_lhs :
      (3 * (M : ℝ) / (q : ℝ) + 1) * (2 * (N : ℝ) + 4 * (q : ℝ) * (1 + Real.log (q : ℝ))) =
        (3 * (M : ℝ) / (q : ℝ)) * (2 * (N : ℝ)) +
          (3 * (M : ℝ) / (q : ℝ)) * (4 * (q : ℝ) * (1 + Real.log (q : ℝ))) +
          (2 * (N : ℝ) + 4 * (q : ℝ) * (1 + Real.log (q : ℝ))) := by ring
  have hexp_rhs : (18 * (m.factorial : ℝ) + 6) * ((m : ℝ) + 1) * L * (N : ℝ) ^ m / G =
      6 * (m.factorial : ℝ) * ((m : ℝ) + 1) * L * ((N : ℝ) ^ m / G) +
        12 * (m.factorial : ℝ) * ((m : ℝ) + 1) * L * ((N : ℝ) ^ m / G) +
        6 * ((m : ℝ) + 1) * L * ((N : ℝ) ^ m / G) := by ring
  rw [hexp_lhs, hexp_rhs]; linarith

/-- Log-power 1D polynomial Weyl rational approximation: if $m \ge 1$, $N \ge 2$,
$0 < \varepsilon < 1/2$, and $|\sum_{n=1}^{N} e(\theta n^m)| \ge \varepsilon N$, then there exists
$1 \le q \le (\log N / \varepsilon)^C$ such that
$\|q\theta\|_{\mathbb{R}/\mathbb{Z}} \le (\log N / \varepsilon)^C N^{-m}$. -/
theorem exists_nat_approx_of_weylSum (m : ℕ) (hm : 1 ≤ m) :
    ∃ C ≥ (1 : ℝ), ∀ {N : ℕ} {ε θ : ℝ}, 2 ≤ N → 0 < ε → ε < 1 / 2 →
      ε * (N : ℝ) ≤ ‖∑ n ∈ intervalIcc N, CircleMethod.stdExp (θ * (n : ℝ) ^ m)‖ →
      ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ (Real.log (N : ℝ) / ε) ^ C ∧
        Real.distInt ((q : ℝ) * θ) ≤ (Real.log (N : ℝ) / ε) ^ C * (N : ℝ) ^ (-(m : ℝ)) := by
  rcases eq_or_lt_of_le hm with rfl | hm2'
  · refine ⟨4, by norm_num, fun {N ε θ} hN hε0 hε hsum ↦ ?_⟩
    set L : ℝ := Real.log (N : ℝ) / ε
    obtain ⟨hL_gt, _, hinv_le⟩ := log_div_eps_bounds hN hε0 hε
    have hL1 : 1 ≤ L := by linarith
    have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
    refine ⟨1, le_rfl, by simpa using Real.one_le_rpow hL1 (by norm_num : (0 : ℝ) ≤ 4), ?_⟩
    rw [Nat.cast_one, one_mul]
    by_cases hd0 : Real.distInt θ = 0
    · rw [hd0]; positivity
    · have hd_pos : 0 < Real.distInt θ := lt_of_le_of_ne (Real.distInt_nonneg θ) (Ne.symm hd0)
      rw [sum_intervalIcc_stdExp_linear_eq] at hsum
      have h1 := CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap (Nat.cast_nonneg N) θ
      rw [sub_zero, Int.cast_natCast] at h1
      have hcap := (hsum.trans h1).trans (Real.expSumCap_le_inv_distInt hd_pos)
      have hdist : Real.distInt θ ≤ ε⁻¹ * (N : ℝ) ^ (-1 : ℝ) := by
        rw [Real.rpow_neg_one, ← mul_inv]; exact (le_inv_comm₀ (mul_pos hε0 hN_pos) hd_pos).mp hcap
      have hL4 : ε⁻¹ ≤ L ^ (4 : ℝ) := by
        rw [show (4 : ℝ) = ((4 : ℕ) : ℝ) by norm_num, Real.rpow_natCast]
        have hpow3 : (64 / 27 : ℝ) ≤ L ^ 3 := (by norm_num : (64 / 27 : ℝ) = (4 / 3) ^ 3).trans_le
          (pow_le_pow_left₀ (by norm_num) hL_gt.le 3)
        have hmul : (64 / 27 : ℝ) * L ≤ L ^ 4 := by
          rw [show L ^ 4 = L ^ 3 * L by ring]; exact mul_le_mul_of_nonneg_right hpow3 (by linarith)
        linarith
      exact hdist.trans (mul_le_mul_of_nonneg_right hL4 (by positivity))
  have hm2 : 2 ≤ m := hm2'
  let K : ℕ := 2 ^ (m - 1); let E : ℕ := 2 ^ (2 * (m - 1))
  let C_div : ℝ := (m.factorial : ℝ) * ((m.factorial : ℝ) + (m : ℝ) + 1) ^ E
  let C_cap : ℝ := (18 * (m.factorial : ℝ) + 6) * ((m : ℝ) + 1)
  let C_tot : ℝ := (2 : ℝ) ^ K * (2 : ℝ) ^ (K - m) *
    (((m - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m - 2) + (2 : ℝ) ^ (m - 1) * Real.sqrt (C_div * C_cap))
  let A₀ : ℕ := 3 * (⌈C_tot⌉₊ + 1); let F : ℕ := K + A₀
  let D : ℕ := E + F + 1; let B : ℕ := 2 * m * D
  have hD_pos : 1 ≤ D := Nat.le_add_left 1 (E + F)
  refine ⟨(B : ℝ), by exact_mod_cast (Nat.mul_pos (by omega : 0 < 2 * m) hD_pos),
    fun {N ε θ} hN hε0 hε hsum ↦ ?_⟩
  set L : ℝ := Real.log (N : ℝ) / ε
  obtain ⟨hL_gt, hlogN, hinv_le⟩ := log_div_eps_bounds hN hε0 hε
  have hL1 : 1 ≤ L := by linarith
  rw [Real.rpow_natCast L B, Real.rpow_neg (Nat.cast_nonneg N), Real.rpow_natCast]
  rcases le_or_gt ((N : ℝ) ^ m) (2 * L ^ B) with hsmall | hlarge
  · refine ⟨1, le_rfl, by exact_mod_cast one_le_pow₀ hL1, ?_⟩
    rw [Nat.cast_one, one_mul]
    exact (Real.distInt_le_half θ).trans
      ((le_mul_inv_iff₀ (by positivity : (0 : ℝ) < (N : ℝ) ^ m)).mpr (by linarith))
  · set K_dir : ℝ := (N : ℝ) ^ m / L ^ B
    have hLB_pos : 0 < L ^ B := by positivity
    have hK_gt2 : 2 < K_dir := (lt_div_iff₀ hLB_pos).mpr hlarge
    set Q : ℕ := ⌊K_dir⌋₊
    have hQ_pos : 0 < Q := Nat.floor_pos.mpr (show 1 ≤ K_dir by linarith)
    obtain ⟨r, hr_approx, hr_den⟩ := Real.exists_rat_abs_sub_le_and_den_le θ hQ_pos
    set q : ℕ := r.den; set a : ℤ := r.num
    have hq1 : 1 ≤ q := r.pos
    have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
    have hcop : IsCoprime a (q : ℤ) :=
      Int.isCoprime_iff_nat_coprime.mpr (Int.natAbs_natCast q ▸ r.reduced)
    have hK_lt_Q1 : K_dir < (Q : ℝ) + 1 := Nat.lt_floor_add_one K_dir
    have hqK : (q : ℝ) ≤ K_dir := (Nat.cast_le.mpr hr_den).trans (Nat.floor_le (by positivity))
    have hr_cast : (r : ℝ) = (a : ℝ) / q := by exact_mod_cast (Rat.num_div_den r).symm
    have hdist_q : Real.distInt ((q : ℝ) * θ) ≤ L ^ B * ((N : ℝ) ^ m)⁻¹ := by
      have h1 : |(q : ℝ) * θ - a| ≤ 1 / ((Q : ℝ) + 1) := by
        rw [show (q : ℝ) * θ - (a : ℝ) = (q : ℝ) * (θ - (r : ℝ)) by
          rw [hr_cast]; field_simp [hq_pos.ne'], abs_mul, abs_of_pos hq_pos]
        exact (mul_le_mul_of_nonneg_left hr_approx hq_pos.le).trans_eq (by field_simp [hq_pos.ne'])
      exact (Real.distInt_le_abs_sub_int _ a).trans
        ((h1.trans (one_div_le_one_div_of_le (by positivity) hK_lt_Q1.le)).trans_eq
          (by dsimp [K_dir]; field_simp [hLB_pos.ne']))
    refine ⟨q, hq1, ?_, hdist_q⟩
    by_contra! hq_gt
    have hq_sq : |θ - (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
      rw [← hr_cast]; refine hr_approx.trans (one_div_le_one_div_of_le (by positivity) ?_)
      have : (q : ℝ) ≤ Q := by exact_mod_cast hr_den
      nlinarith
    have h2D_le_B : 2 * D ≤ B := by
      change 2 * D ≤ 2 * m * D; rw [mul_right_comm]
      exact Nat.le_mul_of_pos_right (2 * D) (by omega)
    have hLD_lt_N : L ^ (2 * D) < (N : ℝ) := by
      refine lt_of_pow_lt_pow_left₀ m (Nat.cast_nonneg N) ?_
      rw [← pow_mul, show 2 * D * m = B by dsimp [B]; ring]; linarith
    have hcap_sum := sum_expSumCap_weyl_le_of_rat_approx hm2 hN hq1 hcop hq_sq hL1 hlogN
      (one_le_pow₀ hL1) hLD_lt_N.le ((pow_le_pow_right₀ hL1 h2D_le_B).trans hq_gt.le)
      (hqK.trans (div_le_div_of_nonneg_left (by positivity) (by positivity)
        (pow_le_pow_right₀ hL1 h2D_le_B)))
    set M : ℕ := m.factorial * N ^ (m - 1)
    have hM1 : 1 ≤ M := Nat.mul_pos (Nat.factorial_pos m) (Nat.pos_of_ne_zero (by positivity))
    have hdiv_sum : ∑ u ∈ Finset.Icc 1 M, (u.divisors.card : ℝ) ^ (2 * (m - 1)) ≤
        C_div * (N : ℝ) ^ (m - 1) * L ^ E := by
      have hlogM : Real.log (M : ℝ) + 1 ≤ ((m.factorial : ℝ) + (m : ℝ) + 1) * L := by
        have hfac_log : Real.log (m.factorial : ℝ) ≤ (m.factorial : ℝ) * L :=
          ((Real.log_le_sub_one_of_pos (Nat.cast_pos.mpr (Nat.factorial_pos m))).trans
            (by linarith)).trans (le_mul_of_one_le_right (Nat.cast_nonneg _) hL1)
        have hlog_eq : Real.log (M : ℝ) =
            Real.log (m.factorial : ℝ) + ((m - 1 : ℕ) : ℝ) * Real.log (N : ℝ) := by
          dsimp [M]; push_cast
          rw [Real.log_mul (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) (by positivity),
            Real.log_pow]
        have hNm_log : ((m - 1 : ℕ) : ℝ) * Real.log (N : ℝ) ≤ (m : ℝ) * L :=
          mul_le_mul (by exact_mod_cast Nat.sub_le m 1) hlogN
            (Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ N))) (Nat.cast_nonneg m)
        linarith
      have hMR : (M : ℝ) = (m.factorial : ℝ) * (N : ℝ) ^ (m - 1) := by dsimp [M]; push_cast; rfl
      have hpow : (Real.log (M : ℝ) + 1) ^ E ≤ ((m.factorial : ℝ) + (m : ℝ) + 1) ^ E * L ^ E :=
        (pow_le_pow_left₀ (by positivity) hlogM E).trans_eq (mul_pow _ _ _)
      refine (sum_Icc_card_divisors_pow_le hM1 (2 * (m - 1))).trans ?_
      change (M : ℝ) * (Real.log (M : ℝ) + 1) ^ E ≤ C_div * (N : ℝ) ^ (m - 1) * L ^ E
      exact (mul_le_mul_of_nonneg_left hpow (Nat.cast_nonneg M)).trans_eq
        (by rw [hMR]; dsimp [C_div]; ring)
    set T : ℝ := ∑ u ∈ Finset.Icc 1 M,
      (u.divisors.card : ℝ) ^ (m - 1) * Real.expSumCap (N : ℝ) ((u : ℝ) * θ)
    have hT_nn : 0 ≤ T := Finset.sum_nonneg fun _ _ ↦
      mul_nonneg (by positivity) (Real.expSumCap_nonneg (Nat.cast_nonneg N) _)
    have hT_le : T ≤ Real.sqrt (C_div * C_cap) * ((N : ℝ) ^ m / L ^ F) := by
      have hcs := Finset.sum_mul_sq_le_sq_mul_sq (Finset.Icc 1 M)
        (fun u ↦ (u.divisors.card : ℝ) ^ (m - 1))
        (fun u ↦ Real.expSumCap (N : ℝ) ((u : ℝ) * θ))
      have hdiv_rw : (∑ u ∈ Finset.Icc 1 M, ((u.divisors.card : ℝ) ^ (m - 1)) ^ 2) =
          ∑ u ∈ Finset.Icc 1 M, (u.divisors.card : ℝ) ^ (2 * (m - 1)) :=
        Finset.sum_congr rfl fun _ _ ↦ by rw [← pow_mul, mul_comm]
      have hcap_sq : ∑ u ∈ Finset.Icc 1 M, (Real.expSumCap (N : ℝ) ((u : ℝ) * θ)) ^ 2 ≤
          (N : ℝ) * ∑ u ∈ Finset.Icc 1 M, Real.expSumCap (N : ℝ) ((u : ℝ) * θ) := by
        rw [Finset.mul_sum]; exact Finset.sum_le_sum fun _ _ ↦ by
          rw [sq]; exact mul_le_mul_of_nonneg_right (Real.expSumCap_le_left _ _)
            (Real.expSumCap_nonneg (Nat.cast_nonneg N) _)
      rw [hdiv_rw] at hcs
      have hprod := mul_le_mul hdiv_sum
        (hcap_sq.trans (mul_le_mul_of_nonneg_left hcap_sum (Nat.cast_nonneg N)))
        (by positivity) (by positivity)
      have hN_2m : (N : ℝ) ^ (m - 1) * (N : ℝ) * (N : ℝ) ^ m = ((N : ℝ) ^ m) ^ 2 := by
        rw [← pow_succ, show m - 1 + 1 = m by omega, sq]
      have hL_pow : L ^ E * L / L ^ (2 * D) ≤ 1 / (L ^ F) ^ 2 := by
        rw [← pow_succ, div_le_div_iff₀ (by positivity) (by positivity), one_mul,
          ← pow_mul, ← pow_add]
        exact pow_le_pow_right₀ hL1
          ((fun e f : ℕ ↦ by omega : ∀ e f : ℕ, e + 1 + f * 2 ≤ 2 * (e + f + 1)) E F)
      have hT_sq : T ^ 2 ≤ C_div * C_cap * ((N : ℝ) ^ m / L ^ F) ^ 2 := by
        calc T ^ 2
          _ ≤ (C_div * (N : ℝ) ^ (m - 1) * L ^ E) *
                ((N : ℝ) * (C_cap * L * (N : ℝ) ^ m / L ^ (2 * D))) := hcs.trans hprod
          _ = C_div * C_cap * ((N : ℝ) ^ m) ^ 2 * (L ^ E * L / L ^ (2 * D)) := by
                rw [← hN_2m]; ring
          _ ≤ C_div * C_cap * ((N : ℝ) ^ m) ^ 2 * (1 / (L ^ F) ^ 2) :=
                mul_le_mul_of_nonneg_left hL_pow (by dsimp [C_div, C_cap]; positivity)
          _ = C_div * C_cap * ((N : ℝ) ^ m / L ^ F) ^ 2 := by ring
      have h1 := Real.sqrt_le_sqrt hT_sq
      rwa [Real.sqrt_sq hT_nn, Real.sqrt_mul (by dsimp [C_div]; positivity),
        Real.sqrt_sq (by positivity)] at h1
    have hF_le_2D : F ≤ 2 * D := (fun e f : ℕ ↦ by omega : ∀ e f : ℕ, f ≤ 2 * (e + f + 1)) E F
    have hdiag : (N : ℝ) ^ (m - 1) ≤ (N : ℝ) ^ m / L ^ F := by
      rw [le_div_iff₀ (by positivity), show m = (m - 1) + 1 by omega, pow_succ]
      exact mul_le_mul_of_nonneg_left ((pow_le_pow_right₀ hL1 hF_le_2D).trans hLD_lt_N.le)
        (by positivity)
    have hKm : m ≤ K := le_two_pow_pred hm2
    have hupper : ‖∑ n ∈ intervalIcc N, CircleMethod.stdExp (θ * (n : ℝ) ^ m)‖ ^ K ≤
        (2 : ℝ) ^ (K - m) * (((m - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m - 2) +
          (2 : ℝ) ^ (m - 1) * Real.sqrt (C_div * C_cap)) * (N : ℝ) ^ K / L ^ F := by
      refine (norm_weylSum_pow_le_sum_expSumCap hm2 (by omega) θ).trans ?_
      have hbr := (add_le_add
        (mul_le_mul_of_nonneg_left hdiag
          (by positivity : (0 : ℝ) ≤ (m - 1 : ℕ) * (2 : ℝ) ^ (m - 2)))
        (mul_le_mul_of_nonneg_left hT_le
          (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (m - 1)))).trans_eq
        (by ring : ((m - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m - 2) * ((N : ℝ) ^ m / L ^ F) +
          (2 : ℝ) ^ (m - 1) * (Real.sqrt (C_div * C_cap) * ((N : ℝ) ^ m / L ^ F)) =
          (((m - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m - 2) +
            (2 : ℝ) ^ (m - 1) * Real.sqrt (C_div * C_cap)) * ((N : ℝ) ^ m / L ^ F))
      refine (mul_le_mul_of_nonneg_left hbr (by positivity)).trans_eq ?_
      rw [mul_pow]
      have hNK : (N : ℝ) ^ (K - m) * (N : ℝ) ^ m = (N : ℝ) ^ K := by
        rw [← pow_add, Nat.sub_add_cancel hKm]
      calc (2 : ℝ) ^ (K - m) * (N : ℝ) ^ (K - m) * ((((m - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m - 2) +
              (2 : ℝ) ^ (m - 1) * Real.sqrt (C_div * C_cap)) * ((N : ℝ) ^ m / L ^ F))
          = (2 : ℝ) ^ (K - m) * (((m - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m - 2) +
              (2 : ℝ) ^ (m - 1) * Real.sqrt (C_div * C_cap)) *
              ((N : ℝ) ^ (K - m) * (N : ℝ) ^ m) / L ^ F := by ring
        _ = (2 : ℝ) ^ (K - m) * (((m - 1 : ℕ) : ℝ) * (2 : ℝ) ^ (m - 2) +
              (2 : ℝ) ^ (m - 1) * Real.sqrt (C_div * C_cap)) * (N : ℝ) ^ K / L ^ F := by rw [hNK]
    have hlower : ((N : ℝ) / (2 * L)) ^ K ≤
        ‖∑ n ∈ intervalIcc N, CircleMethod.stdExp (θ * (n : ℝ) ^ m)‖ ^ K := by
      have h1 : (N : ℝ) / (2 * L) ≤ ε * (N : ℝ) := by
        rw [div_le_iff₀ (by positivity)]
        nlinarith [(inv_le_iff_one_le_mul₀ hε0).mp hinv_le, Nat.cast_nonneg (α := ℝ) N]
      exact pow_le_pow_left₀ (by positivity) (h1.trans hsum) K
    have hcomb := hlower.trans hupper; rw [div_pow, mul_pow] at hcomb
    have hLA₀ : L ^ A₀ ≤ C_tot := by
      have h2 := (div_le_div_iff₀ (by positivity) (by positivity)).mp hcomb
      have hLF_eq : L ^ F = L ^ A₀ * L ^ K := by dsimp [F]; rw [pow_add, mul_comm]
      rw [hLF_eq] at h2
      exact le_of_mul_le_mul_left (a := (N : ℝ) ^ K * L ^ K) (by dsimp [C_tot]; linarith)
        (by positivity)
    have hLA₀_gt : C_tot < L ^ A₀ := by
      have hbern := one_add_mul_le_pow (by norm_num : (-2 : ℝ) ≤ 1 / 3) A₀
      rw [show (1 : ℝ) + 1 / 3 = 4 / 3 by norm_num] at hbern
      have h43 : (1 : ℝ) + (⌈C_tot⌉₊ + 1 : ℕ) ≤ (4 / 3 : ℝ) ^ A₀ :=
        (show (1 : ℝ) + (⌈C_tot⌉₊ + 1 : ℕ) ≤ 1 + (A₀ : ℝ) * (1 / 3) by
          dsimp [A₀]; push_cast; linarith).trans hbern
      have hceil : C_tot < (1 : ℝ) + (⌈C_tot⌉₊ + 1 : ℕ) := by
        push_cast; linarith [Nat.le_ceil C_tot]
      exact hceil.trans_le (h43.trans (pow_le_pow_left₀ (by positivity) hL_gt.le A₀))
    linarith

/-! ### 3. Complete and Reduced-Residue Modular Polynomial Gauss Sums -/

private noncomputable def completeModSum (m q : ℕ) (a : ℤ) : ℂ :=
  ∑ r ∈ Finset.Icc 1 q, CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ m / q)

private lemma norm_completeModSum_le_q (m q : ℕ) (a : ℤ) : ‖completeModSum m q a‖ ≤ q := by
  simpa [completeModSum] using CircleMethod.norm_sum_stdExp_le_card (Finset.Icc 1 q)
    (fun r ↦ (a : ℝ) * (r : ℝ) ^ m / q)

private lemma completeModSum_one_eq_zero {q : ℕ} {a : ℤ}
    (hq : 2 ≤ q) (hcop : IsCoprime a (q : ℤ)) :
    completeModSum 1 q a = 0 := by
  dsimp [completeModSum]
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr (by omega)
  have hne1 : CircleMethod.stdExp ((a : ℝ) / q) ≠ 1 := by
    intro heq
    have h4 := CircleMethod.four_mul_distInt_le_norm_stdExp_sub_one ((a : ℝ) / q)
    rw [heq, sub_self, norm_zero] at h4
    obtain ⟨m, hm⟩ := Real.distInt_eq_zero_iff.mp
      (le_antisymm (by linarith) (Real.distInt_nonneg _))
    have ha_int : a = (q : ℤ) * m := by
      have hm' : (a : ℝ) = (q : ℝ) * (m : ℝ) := by field_simp [hq_pos.ne'] at hm; linarith
      exact_mod_cast hm'
    have hdvd : (q : ℤ) ∣ 1 := by
      rcases hcop with ⟨u, v, huv⟩
      exact ⟨u * m + v, by rw [ha_int] at huv; linear_combination huv.symm⟩
    have := Int.natAbs_le_of_dvd_ne_zero hdvd one_ne_zero
    omega
  have hmul : (∑ r ∈ Finset.Icc 1 q, CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ 1 / q)) *
      (CircleMethod.stdExp ((a : ℝ) / q) - 1) = 0 := by
    rw [Finset.sum_mul]
    have hterm : ∀ r : ℕ, CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ 1 / q) *
        (CircleMethod.stdExp ((a : ℝ) / q) - 1) =
        CircleMethod.stdExp ((a : ℝ) * ((r + 1 : ℕ) : ℝ) / q) -
          CircleMethod.stdExp ((a : ℝ) * (r : ℝ) / q) := fun r ↦ by
      rw [pow_one, mul_sub, mul_one, ← CircleMethod.stdExp_add]; congr 2; push_cast; ring
    simp_rw [hterm]
    have htel : ∀ k : ℕ, 1 ≤ k → ∑ r ∈ Finset.Icc 1 k,
        (CircleMethod.stdExp ((a : ℝ) * ((r + 1 : ℕ) : ℝ) / q) -
          CircleMethod.stdExp ((a : ℝ) * (r : ℝ) / q)) =
        CircleMethod.stdExp ((a : ℝ) * ((k + 1 : ℕ) : ℝ) / q) -
          CircleMethod.stdExp ((a : ℝ) * (1 : ℝ) / q) := by
      intro k hk
      induction k, hk using Nat.le_induction with
      | base => simp only [Finset.Icc_self, Finset.sum_singleton]; norm_num
      | succ m _ ih =>
          have hIcc : Finset.Icc 1 (m + 1) = insert (m + 1) (Finset.Icc 1 m) := by
            ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
          rw [hIcc, Finset.sum_insert (by simp), ih]; ring
    rw [htel q (by omega)]
    rw [show (a : ℝ) * ((q + 1 : ℕ) : ℝ) / q = (a : ℝ) * (1 : ℝ) / q + (a : ℤ) by
      push_cast; field_simp [hq_pos.ne']; ring, CircleMethod.stdExp_add_intCast, sub_self]
  exact (mul_eq_zero.mp hmul).resolve_right (sub_ne_zero.mpr hne1)

private lemma exists_norm_completeModSum_le (m : ℕ) (hm : 1 ≤ m) :
    ∃ C₁ ≥ (1 : ℝ), ∀ {q : ℕ} {a : ℤ}, 1 ≤ q → IsCoprime a (q : ℤ) →
      ‖completeModSum m q a‖ ≤ C₁ * (q : ℝ) ^ (1 - 1 / (2 : ℝ) ^ m) := by
  rcases eq_or_lt_of_le hm with rfl | hm2'
  · refine ⟨1, le_rfl, fun {q a} hq hcop ↦ ?_⟩
    rcases eq_or_lt_of_le hq with rfl | hq2
    · simp [completeModSum]
    · rw [completeModSum_one_eq_zero hq2 hcop, norm_zero]; positivity
  have hm2 : 2 ≤ m := hm2'
  let ε : ℝ := 1 / (2 : ℝ) ^ m
  have hε : 0 < ε := by dsimp [ε]; positivity
  refine ⟨3 * PaperLib.Polynomial.weylConst m ε,
    by linarith [PaperLib.Polynomial.one_le_weylConst m ε],
    fun {q a} hq hcop ↦ ?_⟩
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  have heq : completeModSum m q a = ∑ j ∈ Finset.Ico (0 : ℤ) q,
      CircleMethod.stdExp
        ((Polynomial.C ((a : ℝ) / q) * (Polynomial.X + Polynomial.C 1) ^ m).eval (j : ℝ)) := by
    dsimp [completeModSum]
    have h1 := sum_intervalIcc_stdExp_pow_eq_Ico_poly m q ((a : ℝ) / q)
    rw [intervalIcc_def] at h1
    exact (Finset.sum_congr rfl fun r _ ↦ by congr 1; ring).trans h1
  rw [heq]
  have hap : |(Polynomial.C ((a : ℝ) / q) * (Polynomial.X + Polynomial.C 1) ^ m).coeff m -
      (a : ℝ) / q| ≤ 1 / (q : ℝ) ^ 2 := by
    rw [coeff_shifted_monomial, sub_self, abs_zero]; positivity
  have hw := PaperLib.Polynomial.norm_sum_stdExp_le_weylConst hm2 hq
    (natDegree_shifted_monomial_le m ((a : ℝ) / q)) hq
    (Int.isCoprime_iff_nat_coprime.mp hcop) hap hε
  refine hw.trans ?_
  have hbr : 1 / (q : ℝ) + 1 / (q : ℝ) + (q : ℝ) / (q : ℝ) ^ m ≤ 3 * (q : ℝ) ^ (-1 : ℝ) := by
    have hqm : (q : ℝ) / (q : ℝ) ^ m ≤ 1 / (q : ℝ) := by
      rw [div_le_div_iff₀ (by positivity) hq_pos]; nlinarith [pow_le_pow_right₀ hq1 hm2]
    rw [Real.rpow_neg_one, ← one_div]; linarith
  have hrpow : (1 / (q : ℝ) + 1 / (q : ℝ) + (q : ℝ) / (q : ℝ) ^ m) ^ (1 / (2 : ℝ) ^ (m - 1)) ≤
      3 * (q : ℝ) ^ (-(1 / (2 : ℝ) ^ (m - 1))) := by
    have h1 := Real.rpow_le_rpow (by positivity) hbr
      (by positivity : (0 : ℝ) ≤ 1 / (2 : ℝ) ^ (m - 1))
    rw [Real.mul_rpow (by norm_num) (by positivity), ← Real.rpow_mul hq_pos.le, neg_one_mul] at h1
    have h3 : (3 : ℝ) ^ (1 / (2 : ℝ) ^ (m - 1)) ≤ 3 := by
      conv_rhs => rw [← Real.rpow_one (3 : ℝ)]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num)
        (div_le_one_of_le₀ (one_le_pow₀ (by norm_num)) (by positivity))
    exact h1.trans (mul_le_mul_of_nonneg_right h3 (by positivity))
  have hw_nn : 0 ≤ PaperLib.Polynomial.weylConst m ε * (q : ℝ) ^ (1 + ε) :=
    mul_nonneg (zero_le_one.trans (PaperLib.Polynomial.one_le_weylConst m ε)) (by positivity)
  refine (mul_le_mul_of_nonneg_left hrpow hw_nn).trans_eq ?_
  rw [show PaperLib.Polynomial.weylConst m ε * (q : ℝ) ^ (1 + ε) *
      (3 * (q : ℝ) ^ (-(1 / (2 : ℝ) ^ (m - 1)))) =
      3 * PaperLib.Polynomial.weylConst m ε *
        ((q : ℝ) ^ (1 + ε) * (q : ℝ) ^ (-(1 / (2 : ℝ) ^ (m - 1)))) by ring,
    ← Real.rpow_add hq_pos]
  congr 2; dsimp [ε]
  rw [show (2 : ℝ) ^ m = 2 * (2 : ℝ) ^ (m - 1) by
    conv_lhs => rw [show m = (m - 1) + 1 by omega, pow_succ']]
  field_simp; ring

private lemma sum_Icc_mul_periodic_completeModSum (m b q' : ℕ) (hq' : 1 ≤ q') (a' : ℤ) :
    ∑ k ∈ Finset.Icc 1 (b * q'), CircleMethod.stdExp ((a' : ℝ) * (k : ℝ) ^ m / q') =
      (b : ℂ) * completeModSum m q' a' := by
  have hq'_pos : (0 : ℝ) < q' := Nat.cast_pos.mpr hq'
  induction b with
  | zero => simp
  | succ b ih =>
      rw [Nat.add_one_mul]
      have hsplit : Finset.Icc 1 (b * q' + q') =
          Finset.Icc 1 (b * q') ∪ Finset.Icc (b * q' + 1) (b * q' + q') := by
        ext k; simp only [Finset.mem_Icc, Finset.mem_union]; omega
      have hdisj : Disjoint (Finset.Icc 1 (b * q')) (Finset.Icc (b * q' + 1) (b * q' + q')) :=
        Finset.disjoint_left.mpr fun _ hk1 hk2 ↦ by rw [Finset.mem_Icc] at hk1 hk2; omega
      rw [hsplit, Finset.sum_union hdisj, ih, Nat.cast_add, Nat.cast_one, add_mul, one_mul]
      congr 1; dsimp [completeModSum]
      refine Finset.sum_bij (fun k _ ↦ k - b * q')
        (fun k hk ↦ by rw [Finset.mem_Icc] at hk ⊢; omega)
        (fun x hx y hy hxy ↦ by rw [Finset.mem_Icc] at hx hy; omega)
        (fun r hr ↦ ⟨b * q' + r, by rw [Finset.mem_Icc] at hr ⊢; omega, by omega⟩)
        (fun k hk ↦ ?_)
      rw [Finset.mem_Icc] at hk
      set r : ℕ := k - b * q'
      have hkr_nat : b * q' + r = k := Nat.add_sub_of_le (by omega)
      have hdvd : ((q' : ℤ)) ∣ ((k : ℤ) ^ m - (r : ℤ) ^ m) :=
        dvd_trans ⟨b, by rw [← hkr_nat]; push_cast; ring⟩ (sub_dvd_pow_sub_pow (k : ℤ) (r : ℤ) m)
      obtain ⟨t, ht⟩ := hdvd
      have hkr : (k : ℝ) ^ m = (r : ℝ) ^ m + (q' : ℝ) * (t : ℝ) := by
        exact_mod_cast (by linarith : (k : ℤ) ^ m = (r : ℤ) ^ m + (q' : ℤ) * t)
      rw [show (a' : ℝ) * (k : ℝ) ^ m / q' =
          (a' : ℝ) * (r : ℝ) ^ m / q' + ((a' * t : ℤ) : ℝ) by
        rw [hkr]; push_cast; field_simp [hq'_pos.ne'], CircleMethod.stdExp_add_intCast]

private lemma sum_coprime_eq_moebius_divisors {q : ℕ} (hq : 1 ≤ q) (f : ℕ → ℂ) :
    ∑ r ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q), f r =
      ∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
        ∑ k ∈ Finset.Icc 1 (q / d), f (d * k) := by
  have hmoeb : ∀ n : ℕ, 1 ≤ n → (∑ d ∈ n.divisors, (ArithmeticFunction.moebius d : ℂ)) =
      if n = 1 then 1 else 0 := fun n hn ↦ by
    have h1 : (ArithmeticFunction.moebius * (ArithmeticFunction.zeta : ArithmeticFunction ℤ)) n =
        (1 : ArithmeticFunction ℤ) n := by rw [ArithmeticFunction.moebius_mul_coe_zeta]
    rw [ArithmeticFunction.mul_apply, ArithmeticFunction.one_apply] at h1
    have hsumZ : ∑ d ∈ n.divisors, ArithmeticFunction.moebius d = if n = 1 then 1 else 0 := by
      rw [← h1, Nat.sum_divisorsAntidiagonal fun x y ↦
        ArithmeticFunction.moebius x * (ArithmeticFunction.zeta : ArithmeticFunction ℤ) y]
      refine Finset.sum_congr rfl fun d hd ↦ ?_
      have hdiv_ne : n / d ≠ 0 := (Nat.div_pos
        (Nat.le_of_dvd hn (Nat.dvd_of_mem_divisors hd)) (Nat.pos_of_mem_divisors hd)).ne'
      simp [ArithmeticFunction.zeta_apply, hdiv_ne]
    exact_mod_cast hsumZ
  have hq0 : q ≠ 0 := by omega
  rw [Finset.sum_filter]
  have hterm : ∀ r ∈ Finset.Icc 1 q, (if Nat.Coprime r q then f r else 0) =
      ∑ d ∈ q.divisors, if d ∣ r then (ArithmeticFunction.moebius d : ℂ) * f r else 0 :=
    fun r hr ↦ by
      have hg1 : 1 ≤ Nat.gcd r q := Nat.gcd_pos_of_pos_left q (Finset.mem_Icc.mp hr).1
      have hg0 : Nat.gcd r q ≠ 0 := by omega
      have hfilt : q.divisors.filter (· ∣ r) = (Nat.gcd r q).divisors := by
        ext d; simp only [Finset.mem_filter, Nat.mem_divisors, Nat.dvd_gcd_iff, hq0, hg0, ne_eq,
          not_false_eq_true, and_true]; tauto
      rw [← Finset.sum_filter, hfilt, ← Finset.sum_mul, hmoeb _ hg1]
      simp only [Nat.coprime_iff_gcd_eq_one]; split_ifs <;> simp
  rw [Finset.sum_congr rfl hterm, Finset.sum_comm]; refine Finset.sum_congr rfl fun d hd ↦ ?_
  rw [Finset.mul_sum, ← Finset.sum_filter]
  have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
  refine Finset.sum_bij (fun r _ ↦ r / d) ?_ ?_ ?_
    (fun r hr ↦ by rw [Finset.mem_filter] at hr; rw [Nat.mul_div_cancel' hr.2])
  · intro r hr; rw [Finset.mem_filter, Finset.mem_Icc] at hr; obtain ⟨⟨hr1, hrq⟩, k, rfl⟩ := hr
    rw [Finset.mem_Icc, Nat.mul_div_cancel_left k hd_pos]
    exact ⟨by nlinarith, (Nat.le_div_iff_mul_le hd_pos).mpr (by linarith)⟩
  · intro x hx y hy hxy; rw [Finset.mem_filter] at hx hy
    rw [← Nat.mul_div_cancel' hx.2, ← Nat.mul_div_cancel' hy.2, hxy]
  · intro k hk; rw [Finset.mem_Icc] at hk
    exact ⟨d * k, Finset.mem_filter.mpr ⟨Finset.mem_Icc.mpr
      ⟨one_le_mul_of_one_le_of_one_le hd_pos hk.1,
        by linarith [(Nat.le_div_iff_mul_le hd_pos).mp hk.2]⟩, dvd_mul_right d k⟩,
      Nat.mul_div_cancel_left k hd_pos⟩

private lemma q_le_totient_mul_rpow {η : ℝ} (hη : 0 < η) {q : ℕ} (hq : 1 ≤ q) :
    (q : ℝ) ≤ (Nat.divisorRpowBoundConst η) ^ 2 * (q.totient : ℝ) * (q : ℝ) ^ (2 * η) := by
  have htot_pos : (0 : ℝ) < q.totient := Nat.cast_pos.mpr (Nat.totient_pos.mpr hq)
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hC_pos : 0 < Nat.divisorRpowBoundConst η := Nat.divisorRpowBoundConst_pos hη
  have hdiv_bound : ∀ a ∈ q.divisors, (8 : ℝ) ^ a.primeFactors.card / (a : ℝ) ≤
      (Nat.divisorRpowBoundConst η * (q : ℝ) ^ η) ^ 3 := fun a ha ↦ by
    have ha_pos : 1 ≤ a := Nat.pos_of_mem_divisors ha
    have ha_le : (a : ℝ) ≤ q := by exact_mod_cast Nat.le_of_dvd hq (Nat.dvd_of_mem_divisors ha)
    have h2R : (2 : ℝ) ^ a.primeFactors.card ≤ (a.divisors.card : ℝ) :=
      by exact_mod_cast Nat.two_pow_card_primeFactors_le_card_divisors (by omega : a ≠ 0)
    have h8 : (8 : ℝ) ^ a.primeFactors.card ≤ (a.divisors.card : ℝ) ^ 3 := by
      rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul, mul_comm, pow_mul]
      exact pow_le_pow_left₀ (by positivity) h2R 3
    have hcard := (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hη a).trans
      (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (by positivity) ha_le hη.le) hC_pos.le)
    exact (div_le_self (by positivity) (by exact_mod_cast ha_pos)).trans
      (h8.trans (pow_le_pow_left₀ (by positivity) hcard 3))
  have hsum_le : ((q : ℝ) / (q.totient : ℝ)) ^ 2 ≤
      ((Nat.divisorRpowBoundConst η) ^ 2 * (q : ℝ) ^ (2 * η)) ^ 2 := by
    refine (Nat.div_totient_sq_le_sum_divisors (by omega)).trans
      ((Finset.sum_le_sum hdiv_bound).trans ?_)
    rw [Finset.sum_const, nsmul_eq_mul]
    refine (mul_le_mul_of_nonneg_right
      (Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hη q) (by positivity)).trans_eq ?_
    rw [show (Nat.divisorRpowBoundConst η * (q : ℝ) ^ η) *
        (Nat.divisorRpowBoundConst η * (q : ℝ) ^ η) ^ 3 =
        (Nat.divisorRpowBoundConst η) ^ 4 * ((q : ℝ) ^ η) ^ 4 by ring, mul_pow, ← pow_mul,
      ← Real.rpow_natCast ((q : ℝ) ^ η) 4, ← Real.rpow_mul hq_pos.le,
      ← Real.rpow_natCast ((q : ℝ) ^ (2 * η)) 2, ← Real.rpow_mul hq_pos.le]; ring_nf
  have h1 := Real.sqrt_le_sqrt hsum_le
  rw [Real.sqrt_sq (by positivity), Real.sqrt_sq (by positivity), div_le_iff₀ htot_pos] at h1
  linarith

/-- Power-saving bound for reduced-residue modular polynomial Gauss sums: for every $m \ge 1$,
there exist $C, c > 0$ such that for all $q \ge 1$ and coprime $a \in \mathbb{Z}$,
$\bigl|\sum_{1 \le r \le q,\, (r,q)=1} e(a r^m / q)\bigr| \le C \varphi(q) q^{-c}$. -/
theorem norm_sum_coprime_pow_stdExp_le (m : ℕ) (hm : 1 ≤ m) :
    ∃ C > (0 : ℝ), ∃ c > (0 : ℝ), ∀ {q : ℕ} {a : ℤ}, 1 ≤ q → IsCoprime a (q : ℤ) →
      ‖∑ r ∈ (Finset.Icc 1 q).filter (Nat.Coprime · q),
          CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ m / (q : ℝ))‖ ≤
        C * (q.totient : ℝ) * (q : ℝ) ^ (-c) := by
  obtain ⟨C₁, hC₁, hcomp⟩ := exists_norm_completeModSum_le m hm
  let δ : ℝ := 1 / (2 : ℝ) ^ (m + 1); have hδ : 0 < δ := by dsimp [δ]; positivity
  let η : ℝ := δ / 6; have hη : 0 < η := by dsimp [η]; positivity
  let C_η : ℝ := Nat.divisorRpowBoundConst η
  have hC_η : 0 < C_η := Nat.divisorRpowBoundConst_pos hη
  refine ⟨C₁ * C_η ^ 3, by positivity, δ / 2, by positivity, fun {q a} hq hcop ↦ ?_⟩
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hq1 : (1 : ℝ) ≤ q := by exact_mod_cast hq
  rw [sum_coprime_eq_moebius_divisors hq
    (fun r ↦ CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ m / (q : ℝ)))]
  have htri : ‖∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
      ∑ k ∈ Finset.Icc 1 (q / d), CircleMethod.stdExp ((a : ℝ) * ((d * k : ℕ) : ℝ) ^ m / (q : ℝ))‖ ≤
      ∑ d ∈ q.divisors, ‖∑ k ∈ Finset.Icc 1 (q / d),
        CircleMethod.stdExp ((a : ℝ) * ((d * k : ℕ) : ℝ) ^ m / (q : ℝ))‖ :=
    (norm_sum_le _ _).trans (Finset.sum_le_sum fun d _ ↦ by
      rw [norm_mul, Complex.norm_intCast]
      have hmu : ‖(ArithmeticFunction.moebius d : ℝ)‖ ≤ 1 := by
        rcases ArithmeticFunction.moebius_eq_or d with h | h | h <;> simp [h]
      simpa using mul_le_of_le_one_left (norm_nonneg _) hmu)
  have hdiv_term : ∀ d ∈ q.divisors,
      ‖∑ k ∈ Finset.Icc 1 (q / d),
          CircleMethod.stdExp ((a : ℝ) * ((d * k : ℕ) : ℝ) ^ m / (q : ℝ))‖ ≤
        C₁ * (q : ℝ) ^ (1 - δ) := fun d hd ↦ by
    have hd_pos : 1 ≤ d := Nat.pos_of_mem_divisors hd
    have hdR_pos : (0 : ℝ) < d := Nat.cast_pos.mpr hd_pos
    have hd_dvd : d ∣ q := Nat.dvd_of_mem_divisors hd
    rcases lt_or_ge ((q : ℝ) ^ (1 / (2 * (m : ℝ)))) (d : ℝ) with hd_big | hd_small
    · have hcard : ‖∑ k ∈ Finset.Icc 1 (q / d),
          CircleMethod.stdExp ((a : ℝ) * ((d * k : ℕ) : ℝ) ^ m / (q : ℝ))‖ ≤ ((q / d : ℕ) : ℝ) := by
        simpa using CircleMethod.norm_sum_stdExp_le_card (Finset.Icc 1 (q / d))
          (fun k ↦ (a : ℝ) * ((d * k : ℕ) : ℝ) ^ m / (q : ℝ))
      have hqd : ((q / d : ℕ) : ℝ) ≤ (q : ℝ) / d :=
        (le_div_iff₀ hdR_pos).mpr (by exact_mod_cast Nat.div_mul_le_self q d)
      have hexp_cmp : 1 - 1 / (2 * (m : ℝ)) ≤ 1 - δ := by
        dsimp [δ]
        have h2m : (2 : ℝ) * (m : ℝ) ≤ (2 : ℝ) ^ (m + 1) := by
          exact_mod_cast (Nat.mul_le_mul_left 2 Nat.lt_two_pow_self.le).trans_eq
            (pow_succ' 2 m).symm
        linarith [one_div_le_one_div_of_le (by positivity : (0 : ℝ) < 2 * (m : ℝ)) h2m]
      refine (hcard.trans hqd).trans
        ((div_le_div_of_nonneg_left hq_pos.le (by positivity) hd_big.le).trans ?_)
      rw [show (q : ℝ) / (q : ℝ) ^ (1 / (2 * (m : ℝ))) = (q : ℝ) ^ (1 - 1 / (2 * (m : ℝ))) by
        rw [sub_eq_add_neg, Real.rpow_add hq_pos, Real.rpow_one, Real.rpow_neg hq_pos.le,
          div_eq_mul_inv]]
      exact (Real.rpow_le_rpow_of_exponent_le hq1 hexp_cmp).trans
        (le_mul_of_one_le_left (by positivity) hC₁)
    · set g : ℕ := Nat.gcd (d ^ m) q
      have hg_pos : 1 ≤ g := Nat.gcd_pos_of_pos_right _ hq
      have hgR_pos : (0 : ℝ) < g := Nat.cast_pos.mpr hg_pos
      have hd_dvd_g : d ∣ g := Nat.dvd_gcd (dvd_pow_self d (by omega)) hd_dvd
      have hg_dvd_q : g ∣ q := Nat.gcd_dvd_right (d ^ m) q
      have hg_dvd_dm : g ∣ d ^ m := Nat.gcd_dvd_left (d ^ m) q
      set q' : ℕ := q / g
      have hq'_pos : 1 ≤ q' := Nat.div_pos (Nat.le_of_dvd hq hg_dvd_q) hg_pos
      have hq'_Rpos : (0 : ℝ) < q' := Nat.cast_pos.mpr hq'_pos
      have hgj : g * q' = q := Nat.mul_div_cancel' hg_dvd_q
      have hqd_eq : q / d = (g / d) * q' := by
        rw [← (by rw [← mul_assoc, Nat.mul_div_cancel' hd_dvd_g, hgj] : d * ((g / d) * q') = q),
          Nat.mul_div_cancel_left _ hd_pos]
      set b_dm : ℕ := d ^ m / g; set a' : ℤ := a * (b_dm : ℤ)
      have hcop' : IsCoprime a' (q' : ℤ) :=
        (hcop.of_isCoprime_of_dvd_right (by exact_mod_cast dvd_of_mul_left_eq g hgj)).mul_left
          (Nat.isCoprime_iff_coprime.mpr (Nat.coprime_div_gcd_div_gcd hg_pos))
      have hphase_eq : ∑ k ∈ Finset.Icc 1 (q / d),
          CircleMethod.stdExp ((a : ℝ) * ((d * k : ℕ) : ℝ) ^ m / (q : ℝ)) =
          ((g / d : ℕ) : ℂ) * completeModSum m q' a' := by
        rw [hqd_eq, ← sum_Icc_mul_periodic_completeModSum m (g / d) q' hq'_pos a']
        refine Finset.sum_congr rfl fun k _ ↦ ?_; congr 1
        have hdm_eq : (b_dm : ℝ) * (g : ℝ) = (d : ℝ) ^ m := by
          exact_mod_cast Nat.div_mul_cancel hg_dvd_dm
        have hq_eq : (g : ℝ) * (q' : ℝ) = (q : ℝ) := by exact_mod_cast hgj
        dsimp [a']; push_cast; rw [mul_pow, ← hdm_eq, ← hq_eq]
        field_simp [hgR_pos.ne', hq'_Rpos.ne']
      rw [hphase_eq, norm_mul, Complex.norm_natCast]
      have hdm_le : (g : ℝ) ≤ (q : ℝ) ^ (1 / 2 : ℝ) := by
        have hmR_pos : (0 : ℝ) < m := Nat.cast_pos.mpr hm
        have hgd : (g : ℝ) ≤ (d : ℝ) ^ m :=
          by exact_mod_cast Nat.le_of_dvd (by positivity) hg_dvd_dm
        refine hgd.trans ?_; rw [← Real.rpow_natCast (d : ℝ) m]
        exact (Real.rpow_le_rpow hdR_pos.le hd_small hmR_pos.le).trans_eq
          (by rw [← Real.rpow_mul hq_pos.le]; congr 1; field_simp [hmR_pos.ne'])
      have hq'_ge : (q : ℝ) ^ (1 / 2 : ℝ) ≤ (q' : ℝ) := by
        have hq_eq : (g : ℝ) * (q' : ℝ) = (q : ℝ) := by exact_mod_cast hgj
        have hsq_q : (q : ℝ) ^ (1 / 2 : ℝ) * (q : ℝ) ^ (1 / 2 : ℝ) = (q : ℝ) := by
          rw [← Real.rpow_add hq_pos, add_halves, Real.rpow_one]
        nlinarith [mul_le_mul_of_nonneg_right hdm_le hq'_Rpos.le]
      calc ((g / d : ℕ) : ℝ) * ‖completeModSum m q' a'‖
          ≤ (g : ℝ) * (C₁ * (q' : ℝ) ^ (1 - 1 / (2 : ℝ) ^ m)) :=
            mul_le_mul (by exact_mod_cast Nat.div_le_self g d) (hcomp hq'_pos hcop')
              (norm_nonneg _) hgR_pos.le
        _ = C₁ * (q : ℝ) * (q' : ℝ) ^ (-(1 / (2 : ℝ) ^ m)) := by
            rw [sub_eq_add_neg, Real.rpow_add hq'_Rpos, Real.rpow_one,
              show C₁ * (q : ℝ) * (q' : ℝ) ^ (-(1 / (2 : ℝ) ^ m)) =
                C₁ * ((g : ℝ) * (q' : ℝ)) * (q' : ℝ) ^ (-(1 / (2 : ℝ) ^ m)) by
                rw [show (g : ℝ) * (q' : ℝ) = (q : ℝ) by exact_mod_cast hgj]]; ring
        _ ≤ C₁ * (q : ℝ) * ((q : ℝ) ^ (1 / 2 : ℝ)) ^ (-(1 / (2 : ℝ) ^ m)) := by
            refine mul_le_mul_of_nonneg_left ?_ (by positivity)
            rw [Real.rpow_neg hq'_Rpos.le, Real.rpow_neg (by positivity)]
            exact inv_anti₀ (by positivity)
              (Real.rpow_le_rpow (by positivity) hq'_ge (by positivity))
        _ = C₁ * (q : ℝ) ^ (1 - δ) := by
            rw [← Real.rpow_mul hq_pos.le, sub_eq_add_neg, Real.rpow_add hq_pos, Real.rpow_one,
              mul_assoc]; congr 2; dsimp [δ]; rw [pow_succ']; field_simp
  have hsum_d := htri.trans ((Finset.sum_le_sum hdiv_term).trans_eq
    (by rw [Finset.sum_const, nsmul_eq_mul]))
  have htau := Nat.card_divisors_le_divisorRpowBoundConst_mul_rpow hη q
  have htot := q_le_totient_mul_rpow hη hq
  calc ‖∑ d ∈ q.divisors, (ArithmeticFunction.moebius d : ℂ) *
        ∑ k ∈ Finset.Icc 1 (q / d), CircleMethod.stdExp ((a : ℝ) * ((d * k : ℕ) : ℝ) ^ m / (q : ℝ))‖
      ≤ (C_η * (q : ℝ) ^ η) * (C₁ * (q : ℝ) ^ (1 - δ)) :=
        hsum_d.trans (mul_le_mul_of_nonneg_right htau (by positivity))
    _ = C₁ * C_η * (q : ℝ) * ((q : ℝ) ^ η * (q : ℝ) ^ (-δ)) := by
        rw [sub_eq_add_neg, Real.rpow_add hq_pos, Real.rpow_one]; ring
    _ ≤ C₁ * C_η * (C_η ^ 2 * (q.totient : ℝ) * (q : ℝ) ^ (2 * η)) *
          ((q : ℝ) ^ η * (q : ℝ) ^ (-δ)) :=
        mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left htot (by positivity)) (by positivity)
    _ = C₁ * C_η ^ 3 * (q.totient : ℝ) * (q : ℝ) ^ (-(δ / 2)) := by
        rw [show C₁ * C_η * (C_η ^ 2 * (q.totient : ℝ) * (q : ℝ) ^ (2 * η)) *
          ((q : ℝ) ^ η * (q : ℝ) ^ (-δ)) = C₁ * C_η ^ 3 * (q.totient : ℝ) *
            ((q : ℝ) ^ (2 * η) * (q : ℝ) ^ η * (q : ℝ) ^ (-δ)) by ring,
          ← Real.rpow_add hq_pos, ← Real.rpow_add hq_pos]; congr 2; dsimp [η]; ring

/-! ### 4. Major-Arc Factorization and Oscillatory Integral Decay -/

private noncomputable def weylOscIntegral (k P : ℕ) (β : ℝ) : ℂ :=
  ∫ γ in (0 : ℝ)..P, CircleMethod.stdExp (β * γ ^ k)

private lemma abs_pow_sub_pow_le {x y B : ℝ}
    (hx0 : 0 ≤ x) (hxB : x ≤ B) (hy0 : 0 ≤ y) (hyB : y ≤ B) (k : ℕ) :
    |x ^ k - y ^ k| ≤ (k : ℝ) * B ^ (k - 1) * |x - y| := by
  have hB0 : 0 ≤ B := hx0.trans hxB
  induction k with
  | zero => simp
  | succ k ih =>
      rcases eq_or_ne k 0 with rfl | hk0
      · simp
      · have hB_pow : B * B ^ (k - 1) = B ^ k := by
          simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] using (pow_succ' B (k - 1)).symm
        rw [show x ^ (k + 1) - y ^ (k + 1) = x * (x ^ k - y ^ k) + (x - y) * y ^ k by ring]
        refine (abs_add_le _ _).trans ?_
        rw [abs_mul, abs_mul, abs_of_nonneg hx0, abs_of_nonneg (pow_nonneg hy0 k)]
        refine (add_le_add (mul_le_mul hxB ih (abs_nonneg _) hB0)
          (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hy0 hyB k) (abs_nonneg _))).trans_eq ?_
        simp only [Nat.add_sub_cancel]
        rw [show B * ((k : ℝ) * B ^ (k - 1) * |x - y|) + |x - y| * B ^ k =
          ((k : ℝ) * (B * B ^ (k - 1)) + B ^ k) * |x - y| by ring, hB_pow]; push_cast; ring

private lemma intervalIntegral_blocks (q L : ℕ) {f : ℝ → ℂ} (hf : Continuous f) :
    ∫ γ in (0 : ℝ)..((L * q : ℕ) : ℝ), f γ =
      ∑ u ∈ Finset.Icc 1 L, ∫ γ in (((u - 1) * q : ℕ) : ℝ)..((u * q : ℕ) : ℝ), f γ := by
  induction L with
  | zero => simp
  | succ L ih =>
      have hIcc : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
        ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hIcc, Finset.sum_insert (by simp), ← ih, Nat.add_sub_cancel, add_comm (∫ γ in _.._, f γ)]
      exact (intervalIntegral.integral_add_adjacent_intervals
        (hf.intervalIntegrable _ _) (hf.intervalIntegrable _ _)).symm

private lemma stdExp_div_add_mul_pow (k q u r : ℕ) (hq : 1 ≤ q) (a : ℤ) (β : ℝ) :
    CircleMethod.stdExp (((a : ℝ) / q + β) * ((((u - 1) * q + r : ℕ) : ℝ) ^ k)) =
      CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ k / q) *
        CircleMethod.stdExp (β * ((((u - 1) * q + r : ℕ) : ℝ) ^ k)) := by
  set m : ℕ := (u - 1) * q + r
  have hmod : (m : ℤ) ≡ (r : ℤ) [ZMOD (q : ℤ)] :=
    Int.modEq_iff_dvd.mpr ⟨-((u - 1 : ℕ) : ℤ), by dsimp [m]; ring⟩
  rcases Int.modEq_iff_dvd.mp (hmod.pow k) with ⟨t, ht⟩
  have hq_ne : (q : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hm_pow : (m : ℝ) ^ k = (r : ℝ) ^ k - (q : ℝ) * (t : ℝ) := by
    have htR : (r : ℝ) ^ k - (m : ℝ) ^ k = (q : ℝ) * (t : ℝ) := by exact_mod_cast ht
    linarith
  have h1 : ((a : ℝ) / q) * (m : ℝ) ^ k = (a : ℝ) * (r : ℝ) ^ k / q - ((a * t : ℤ) : ℝ) := by
    rw [hm_pow]; push_cast; field_simp [hq_ne]
  rw [show ((a : ℝ) / q + β) * (m : ℝ) ^ k =
    ((a : ℝ) * (r : ℝ) ^ k / q + β * (m : ℝ) ^ k) - ((a * t : ℤ) : ℝ) by linarith,
    CircleMethod.stdExp_sub_intCast, CircleMethod.stdExp_add]

private lemma sum_Icc_mul_blocks (q L : ℕ) (f : ℕ → ℂ) :
    ∑ m ∈ Finset.Icc 1 (L * q), f m =
      ∑ u ∈ Finset.Icc 1 L, ∑ r ∈ Finset.Icc 1 q, f ((u - 1) * q + r) := by
  induction L with
  | zero => simp
  | succ L ih =>
      have hsplit : Finset.Icc 1 ((L + 1) * q) =
          Finset.Icc 1 (L * q) ∪ Finset.Ioc (L * q) ((L + 1) * q) := by
        ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
        have := Nat.mul_le_mul_right q (show L ≤ L + 1 by omega); omega
      have hdisj : Disjoint (Finset.Icc 1 (L * q)) (Finset.Ioc (L * q) ((L + 1) * q)) :=
        Finset.disjoint_left.mpr fun _ hm₁ hm₂ ↦ by
          rw [Finset.mem_Icc] at hm₁; rw [Finset.mem_Ioc] at hm₂; omega
      have hIcc : Finset.Icc 1 (L + 1) = insert (L + 1) (Finset.Icc 1 L) := by
        ext u; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [hsplit, Finset.sum_union hdisj, ih, hIcc, Finset.sum_insert (by simp), add_comm]
      congr 1; simp only [Nat.add_sub_cancel]
      refine (Finset.sum_nbij (fun r ↦ L * q + r)
        (fun r hr ↦ by
          rw [Finset.mem_Icc] at hr; rw [Finset.mem_Ioc]; exact ⟨by omega, by nlinarith⟩)
        (fun _ _ _ _ heq ↦ by dsimp only at heq; omega) (fun m hm ↦ ?_) fun _ _ ↦ rfl).symm
      rw [Set.mem_image]; rw [Finset.mem_coe, Finset.mem_Ioc] at hm
      have hhi : m ≤ L * q + q := hm.2.trans_eq (by ring)
      exact ⟨m - L * q, Finset.mem_coe.mpr (Finset.mem_Icc.mpr ⟨by omega, by omega⟩), by omega⟩

private lemma norm_major_approx_cell_le {k P q u r : ℕ} (hq : 1 ≤ q)
    (hu1 : 1 ≤ u) (huP : u * q ≤ P) (hrq : r ≤ q) (a : ℤ) (β : ℝ) :
    ‖CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ k / q) *
        CircleMethod.stdExp (β * ((((u - 1) * q + r : ℕ) : ℝ) ^ k)) -
      (q : ℂ)⁻¹ * CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ k / q) *
        ∫ γ in (((u - 1) * q : ℕ) : ℝ)..((u * q : ℕ) : ℝ), CircleMethod.stdExp (β * γ ^ k)‖ ≤
      2 * Real.pi * k * |β| * (P : ℝ) ^ (k - 1) * q := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  have hqC_ne : (q : ℂ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hosc_cont : Continuous fun γ : ℝ ↦ CircleMethod.stdExp (β * γ ^ k) := by fun_prop
  set a₀ : ℝ := (((u - 1) * q : ℕ) : ℝ); set b₀ : ℝ := ((u * q : ℕ) : ℝ)
  set m : ℕ := (u - 1) * q + r
  have hlen : b₀ - a₀ = q := by
    have hnat : u * q = (u - 1) * q + q := by
      rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hu1]
    dsimp [a₀, b₀]; rw [hnat]; push_cast; ring
  have hconst_int : CircleMethod.stdExp (β * (m : ℝ) ^ k) =
      (q : ℂ)⁻¹ * ∫ _γ in a₀..b₀, CircleMethod.stdExp (β * (m : ℝ) ^ k) := by
    rw [intervalIntegral.integral_const, hlen, Complex.real_smul, Complex.ofReal_natCast,
      ← mul_assoc, inv_mul_cancel₀ hqC_ne, one_mul]
  have hrew : CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ k / q) *
        CircleMethod.stdExp (β * (m : ℝ) ^ k) -
      (q : ℂ)⁻¹ * CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ k / q) *
        ∫ γ in a₀..b₀, CircleMethod.stdExp (β * γ ^ k) =
      (q : ℂ)⁻¹ * CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ k / q) *
        ∫ γ in a₀..b₀,
          (CircleMethod.stdExp (β * (m : ℝ) ^ k) - CircleMethod.stdExp (β * γ ^ k)) := by
    nth_rw 1 [hconst_int]
    rw [intervalIntegral.integral_sub intervalIntegrable_const (hosc_cont.intervalIntegrable _ _)]
    ring
  rw [hrew, norm_mul, norm_mul, norm_inv, Complex.norm_natCast, CircleMethod.norm_stdExp, mul_one]
  have ha₀_le_b₀ : a₀ ≤ b₀ := by linarith
  have hm_hi : (m : ℝ) ≤ b₀ := by
    have : (u - 1) * q + r ≤ u * q := (Nat.add_le_add_left hrq _).trans_eq
      (by rw [← Nat.succ_mul, Nat.succ_eq_add_one, Nat.sub_add_cancel hu1])
    dsimp [m, b₀]; exact_mod_cast this
  have hb₀_le_P : b₀ ≤ P := by dsimp [b₀]; exact_mod_cast huP
  have hpt_le : ∀ γ ∈ Set.uIoc a₀ b₀,
      ‖CircleMethod.stdExp (β * (m : ℝ) ^ k) - CircleMethod.stdExp (β * γ ^ k)‖ ≤
        2 * Real.pi * k * |β| * (P : ℝ) ^ (k - 1) * q := fun γ hγ ↦ by
    rw [Set.uIoc_of_le ha₀_le_b₀] at hγ
    have hγ0 : 0 ≤ γ := (Nat.cast_nonneg _).trans hγ.1.le
    have hdiff_q : |(m : ℝ) - γ| ≤ q := abs_le.mpr
      ⟨by linarith [hγ.2, (show a₀ ≤ m by dsimp [a₀, m]; exact_mod_cast Nat.le_add_right _ r)],
       by linarith [hγ.1]⟩
    exact (CircleMethod.norm_stdExp_sub_stdExp_le _ _).trans ((by rw [← mul_sub, abs_mul]; ring :
      _ = 2 * Real.pi * |β| * |(m : ℝ) ^ k - γ ^ k|).trans_le
      ((mul_le_mul_of_nonneg_left ((abs_pow_sub_pow_le (Nat.cast_nonneg m) (hm_hi.trans hb₀_le_P)
        hγ0 (hγ.2.trans hb₀_le_P) k).trans (mul_le_mul_of_nonneg_left hdiff_q (by positivity)))
        (by positivity)).trans_eq (by ring)))
  have hint_bound := intervalIntegral.norm_integral_le_of_norm_le_const hpt_le
  rw [abs_of_nonneg (sub_nonneg.mpr ha₀_le_b₀), hlen] at hint_bound
  exact (mul_le_mul_of_nonneg_left hint_bound (by positivity)).trans_eq (by field_simp [hq_pos.ne'])

private lemma norm_weylSum_sub_major_approx_le {k P q : ℕ} (hq : 1 ≤ q) (a : ℤ) (β : ℝ) :
    ‖(∑ m ∈ Finset.Icc 1 P, CircleMethod.stdExp (((a : ℝ) / q + β) * (m : ℝ) ^ k)) -
        (q : ℂ)⁻¹ * completeModSum k q a * weylOscIntegral k P β‖ ≤
      (q : ℝ) * (2 + 2 * Real.pi * k * |β| * (P : ℝ) ^ k) := by
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq
  set L : ℕ := P / q
  have hLq_le : L * q ≤ P := Nat.div_mul_le_self P q
  have hrem_lt : P - L * q < q := by
    have hdiv : q * L + P % q = P := Nat.div_add_mod P q
    have := Nat.mod_lt P hq; have := Nat.mul_comm q L; omega
  have hweyl_split : ∑ m ∈ Finset.Icc 1 P, CircleMethod.stdExp (((a : ℝ) / q + β) * (m : ℝ) ^ k) =
      (∑ u ∈ Finset.Icc 1 L, ∑ r ∈ Finset.Icc 1 q,
        CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ k / q) *
          CircleMethod.stdExp (β * ((((u - 1) * q + r : ℕ) : ℝ) ^ k))) +
      ∑ m ∈ Finset.Ioc (L * q) P, CircleMethod.stdExp (((a : ℝ) / q + β) * (m : ℝ) ^ k) := by
    have hunion : Finset.Icc 1 P = Finset.Icc 1 (L * q) ∪ Finset.Ioc (L * q) P := by
      ext m; simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]; omega
    have hdisj : Disjoint (Finset.Icc 1 (L * q)) (Finset.Ioc (L * q) P) :=
      Finset.disjoint_left.mpr fun _ hm₁ hm₂ ↦ by
        rw [Finset.mem_Icc] at hm₁; rw [Finset.mem_Ioc] at hm₂; omega
    rw [hunion, Finset.sum_union hdisj, sum_Icc_mul_blocks q L]; congr 1
    exact Finset.sum_congr rfl fun u _ ↦ Finset.sum_congr rfl fun r _ ↦
      stdExp_div_add_mul_pow k q u r hq a β
  have hosc_cont : Continuous fun γ : ℝ ↦ CircleMethod.stdExp (β * γ ^ k) := by fun_prop
  have hosc_split : (q : ℂ)⁻¹ * completeModSum k q a * weylOscIntegral k P β =
      (∑ u ∈ Finset.Icc 1 L, ∑ r ∈ Finset.Icc 1 q,
        (q : ℂ)⁻¹ * CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ k / q) *
          ∫ γ in (((u - 1) * q : ℕ) : ℝ)..((u * q : ℕ) : ℝ), CircleMethod.stdExp (β * γ ^ k)) +
      (q : ℂ)⁻¹ * completeModSum k q a *
        ∫ γ in ((L * q : ℕ) : ℝ)..(P : ℝ), CircleMethod.stdExp (β * γ ^ k) := by
    dsimp [weylOscIntegral]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := ((L * q : ℕ) : ℝ))
      (hosc_cont.intervalIntegrable _ _) (hosc_cont.intervalIntegrable _ _), mul_add,
      intervalIntegral_blocks q L hosc_cont, Finset.mul_sum]; congr 1
    exact Finset.sum_congr rfl fun u _ ↦ by
      dsimp [completeModSum]; rw [Finset.mul_sum, Finset.sum_mul]
  set M_err : ℂ := ∑ u ∈ Finset.Icc 1 L, ∑ r ∈ Finset.Icc 1 q,
    (CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ k / q) *
        CircleMethod.stdExp (β * ((((u - 1) * q + r : ℕ) : ℝ) ^ k)) -
      (q : ℂ)⁻¹ * CircleMethod.stdExp ((a : ℝ) * (r : ℝ) ^ k / q) *
        ∫ γ in (((u - 1) * q : ℕ) : ℝ)..((u * q : ℕ) : ℝ), CircleMethod.stdExp (β * γ ^ k))
  set R₁ : ℂ := ∑ m ∈ Finset.Ioc (L * q) P, CircleMethod.stdExp (((a : ℝ) / q + β) * (m : ℝ) ^ k)
  set R₂ : ℂ := (q : ℂ)⁻¹ * completeModSum k q a *
    ∫ γ in ((L * q : ℕ) : ℝ)..(P : ℝ), CircleMethod.stdExp (β * γ ^ k)
  have hdiff_eq : (∑ m ∈ Finset.Icc 1 P, CircleMethod.stdExp (((a : ℝ) / q + β) * (m : ℝ) ^ k)) -
      (q : ℂ)⁻¹ * completeModSum k q a * weylOscIntegral k P β = M_err + R₁ - R₂ := by
    rw [hweyl_split, hosc_split]; dsimp [M_err, R₁, R₂]; simp only [Finset.sum_sub_distrib]; ring
  have hR₁_le : ‖R₁‖ ≤ q := (CircleMethod.norm_sum_stdExp_le_card _ _).trans
    ((by simp : ((Finset.Ioc (L * q) P).card : ℝ) = ((P - L * q : ℕ) : ℝ)).trans_le
      (by exact_mod_cast hrem_lt.le))
  have hR₂_le : ‖R₂‖ ≤ q := by
    dsimp [R₂]
    have hmod_le : ‖(q : ℂ)⁻¹ * completeModSum k q a‖ ≤ 1 := by
      rw [norm_mul, norm_inv, Complex.norm_natCast]
      exact (mul_le_mul_of_nonneg_left (norm_completeModSum_le_q k q a) (by positivity)).trans_eq
        (inv_mul_cancel₀ hq_pos.ne')
    have hint_le : ‖∫ γ in ((L * q : ℕ) : ℝ)..(P : ℝ), CircleMethod.stdExp (β * γ ^ k)‖ ≤ q := by
      have h1 := intervalIntegral.norm_integral_le_of_norm_le_const (C := 1)
        (a := ((L * q : ℕ) : ℝ)) (b := (P : ℝ))
        (f := fun γ ↦ CircleMethod.stdExp (β * γ ^ k)) fun _ _ ↦ (CircleMethod.norm_stdExp _).le
      have hleR : ((L * q : ℕ) : ℝ) ≤ P := by exact_mod_cast hLq_le
      have hsubR : (P : ℝ) - ((L * q : ℕ) : ℝ) ≤ q := by
        rw [← Nat.cast_sub hLq_le]; exact_mod_cast hrem_lt.le
      rw [abs_of_nonneg (sub_nonneg.mpr hleR)] at h1; linarith
    rw [norm_mul]
    exact (mul_le_mul hmod_le hint_le (norm_nonneg _) zero_le_one).trans_eq (one_mul _)
  have hM_le : ‖M_err‖ ≤ (q : ℝ) * (2 * Real.pi * k * |β| * (P : ℝ) ^ k) := by
    dsimp [M_err]
    refine ((norm_sum_le _ _).trans (Finset.sum_le_sum fun u hu ↦
      (norm_sum_le _ _).trans (Finset.sum_le_sum fun r hr ↦
        norm_major_approx_cell_le hq (Finset.mem_Icc.mp hu).1
          ((Nat.mul_le_mul_right q (Finset.mem_Icc.mp hu).2).trans hLq_le)
          (Finset.mem_Icc.mp hr).2 a β))).trans
      ((by simp [mul_assoc] : _ =
        ((L * q : ℕ) : ℝ) * (2 * Real.pi * k * |β| * (P : ℝ) ^ (k - 1) * q)).trans_le ?_)
    rcases eq_or_ne k 0 with rfl | hk0
    · simp
    · have hPk : (P : ℝ) * (P : ℝ) ^ (k - 1) = (P : ℝ) ^ k := by
        simpa [Nat.sub_add_cancel (Nat.pos_of_ne_zero hk0)] using (pow_succ' (P : ℝ) (k - 1)).symm
      exact (mul_le_mul_of_nonneg_right (by exact_mod_cast hLq_le : ((L * q : ℕ) : ℝ) ≤ P)
        (by positivity)).trans_eq (by rw [← hPk]; ring)
  rw [hdiff_eq]
  exact ((norm_sub_le _ _).trans (add_le_add (norm_add_le _ _) le_rfl)).trans
    ((add_le_add (add_le_add hM_le hR₁_le) hR₂_le).trans_eq (by ring))

private lemma integral_rpow_neg_nat_eq {k : ℕ} (hk : 2 ≤ k) {δ b : ℝ} (hδ : 0 < δ) (hδb : δ ≤ b) :
    ∫ γ in δ..b, γ ^ (-(k : ℤ)) = (δ ^ (1 - (k : ℤ)) - b ^ (1 - (k : ℤ))) / ((k : ℝ) - 1) := by
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hγ_ne : ∀ γ ∈ Set.Icc δ b, γ ≠ 0 := fun γ hγ ↦ (lt_of_lt_of_le hδ hγ.1).ne'
  set H : ℝ → ℝ := fun γ ↦ γ ^ (1 - (k : ℤ)) / (1 - (k : ℝ))
  have hH_cont : ContinuousOn H (Set.Icc δ b) :=
    (continuousOn_id.zpow₀ _ fun γ hγ ↦ Or.inl (hγ_ne γ hγ)).div_const _
  have hH_deriv : ∀ γ ∈ Set.Ioo δ b, HasDerivAt H (γ ^ (-(k : ℤ))) γ := fun γ hγ ↦ by
    have hz := (hasDerivAt_zpow (1 - (k : ℤ)) γ
      (Or.inl (lt_trans hδ hγ.1).ne')).div_const (1 - (k : ℝ))
    rwa [show (1 - (k : ℤ)) - 1 = -(k : ℤ) by omega,
      show ((1 - (k : ℤ) : ℤ) : ℝ) = 1 - (k : ℝ) by push_cast; ring,
      mul_div_cancel_left₀ _ (by linarith : (1 - (k : ℝ)) ≠ 0)] at hz
  have hint : IntervalIntegrable (fun γ : ℝ ↦ γ ^ (-(k : ℤ))) MeasureTheory.volume δ b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hδb).mpr
      (continuousOn_id.zpow₀ _ fun γ hγ ↦ Or.inl (hγ_ne γ hγ)).integrableOn_Icc
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδb hH_cont hH_deriv hint]; dsimp [H]
  field_simp [show (1 - (k : ℝ)) ≠ 0 by linarith, show ((k : ℝ) - 1) ≠ 0 by linarith]; ring

private lemma norm_integral_stdExp_pow_Icc_le {k : ℕ} (hk : 2 ≤ k) {β δ b : ℝ}
    (hβ : β ≠ 0) (hδ : 0 < δ) (hδb : δ ≤ b) :
    ‖∫ γ in δ..b, CircleMethod.stdExp (β * γ ^ k)‖ ≤
      δ ^ (1 - (k : ℤ)) / (Real.pi * |β| * k) := by
  have hk_pos : (0 : ℝ) < k := by positivity
  have hk_ne : (k : ℝ) ≠ 0 := hk_pos.ne'
  have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  set D : ℝ := 2 * Real.pi * β * k
  have hDC_ne : (D : ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (mul_ne_zero (mul_ne_zero (mul_ne_zero two_ne_zero Real.pi_ne_zero) hβ) hk_ne)
  set c : ℂ := -Complex.I / (D : ℂ)
  have hc_norm : ‖c‖ = 1 / (2 * Real.pi * |β| * k) := by
    dsimp [c, D]; rw [norm_div, norm_neg, Complex.norm_I, Complex.norm_real, Real.norm_eq_abs,
      abs_mul, abs_mul, abs_mul, abs_of_pos two_pos, abs_of_pos Real.pi_pos, abs_of_pos hk_pos]
  set F : ℝ → ℂ := fun γ ↦ c * ((γ ^ (1 - (k : ℤ)) : ℝ) : ℂ) * CircleMethod.stdExp (β * γ ^ k)
  set G : ℝ → ℂ := fun γ ↦
    c * ((((1 - (k : ℝ)) * γ ^ (-(k : ℤ)) : ℝ)) : ℂ) * CircleMethod.stdExp (β * γ ^ k)
  have hγ_ne : ∀ γ ∈ Set.Icc δ b, γ ≠ 0 := fun γ hγ ↦ (lt_of_lt_of_le hδ hγ.1).ne'
  have hF_cont : ContinuousOn F (Set.Icc δ b) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_id.zpow₀ _ fun γ hγ ↦ Or.inl (hγ_ne γ hγ)))).mul (by fun_prop)
  have hG_cont : ContinuousOn G (Set.Icc δ b) :=
    (continuousOn_const.mul (Complex.continuous_ofReal.comp_continuousOn
      (continuousOn_const.mul (continuousOn_id.zpow₀ _ fun γ hγ ↦ Or.inl (hγ_ne γ hγ))))).mul
      (by fun_prop)
  have hF_deriv : ∀ γ ∈ Set.Ioo δ b,
      HasDerivAt F (G γ + CircleMethod.stdExp (β * γ ^ k)) γ := fun γ hγ ↦ by
    have hγ_pos : 0 < γ := lt_trans hδ hγ.1
    have hzpow : HasDerivAt (fun t : ℝ ↦ t ^ (1 - (k : ℤ))) ((1 - (k : ℝ)) * γ ^ (-(k : ℤ))) γ := by
      have hz := hasDerivAt_zpow (1 - (k : ℤ)) γ (Or.inl hγ_pos.ne')
      rwa [show (1 - (k : ℤ)) - 1 = -(k : ℤ) by omega,
        show ((1 - (k : ℤ) : ℤ) : ℝ) = 1 - (k : ℝ) by push_cast; ring] at hz
    have hzC : HasDerivAt (fun t : ℝ ↦ ((t ^ (1 - (k : ℤ)) : ℝ) : ℂ))
        ((((1 - (k : ℝ)) * γ ^ (-(k : ℤ)) : ℝ)) : ℂ) γ := by
      have h1 := (Complex.ofRealCLM.hasDerivAt (x := γ ^ (1 - (k : ℤ)))).scomp γ hzpow
      rwa [Complex.real_smul, Complex.ofRealCLM_apply, Complex.ofReal_one, mul_one] at h1
    have hexp : HasDerivAt (fun t : ℝ ↦ CircleMethod.stdExp (β * t ^ k))
        (((β * ((k : ℝ) * γ ^ (k - 1)) : ℝ) : ℂ) *
          (2 * Real.pi * Complex.I * CircleMethod.stdExp (β * γ ^ k))) γ := by
      simpa only [Function.comp_def, Complex.real_smul] using
        (CircleMethod.hasDerivAt_stdExp (β * γ ^ k)).scomp γ ((hasDerivAt_pow k γ).const_mul β)
    have hzpow_cancel : γ ^ (1 - (k : ℤ)) * γ ^ (k - 1) = 1 := by
      rw [← zpow_natCast γ (k - 1), ← zpow_add₀ hγ_pos.ne',
        show (1 - (k : ℤ)) + ((k - 1 : ℕ) : ℤ) = 0 by omega, zpow_zero]
    have hc_cancel : c * (2 * Real.pi * Complex.I * (β : ℂ) * (k : ℂ)) = 1 := by
      dsimp [c]; rw [div_mul_eq_mul_div, show (-Complex.I) *
        (2 * Real.pi * Complex.I * (β : ℂ) * (k : ℂ)) = (D : ℂ) by
        dsimp [D]; push_cast; linear_combination -2 * Real.pi * β * k * Complex.I_sq,
        div_self hDC_ne]
    have hd_prod : c * ((((1 - (k : ℝ)) * γ ^ (-(k : ℤ)) : ℝ)) : ℂ) *
        CircleMethod.stdExp (β * γ ^ k) +
        c * ((γ ^ (1 - (k : ℤ)) : ℝ) : ℂ) * (((β * ((k : ℝ) * γ ^ (k - 1)) : ℝ) : ℂ) *
          (2 * Real.pi * Complex.I * CircleMethod.stdExp (β * γ ^ k))) =
        G γ + CircleMethod.stdExp (β * γ ^ k) := by
      dsimp [G]
      rw [show c * ((γ ^ (1 - (k : ℤ)) : ℝ) : ℂ) * (((β * ((k : ℝ) * γ ^ (k - 1)) : ℝ) : ℂ) *
          (2 * Real.pi * Complex.I * CircleMethod.stdExp (β * γ ^ k))) =
          (c * (2 * Real.pi * Complex.I * (β : ℂ) * (k : ℂ))) *
            (((γ ^ (1 - (k : ℤ)) * γ ^ (k - 1) : ℝ)) : ℂ) *
              CircleMethod.stdExp (β * γ ^ k) by push_cast; ring,
        hc_cancel, hzpow_cancel]; simp
    exact hd_prod ▸ (hzC.const_mul c).mul hexp
  have hint_G : IntervalIntegrable G MeasureTheory.volume δ b :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le hδb).mpr hG_cont.integrableOn_Icc
  have hint_exp : IntervalIntegrable (fun γ : ℝ ↦ CircleMethod.stdExp (β * γ ^ k))
      MeasureTheory.volume δ b :=
    (by fun_prop : Continuous fun γ : ℝ ↦ CircleMethod.stdExp (β * γ ^ k)).intervalIntegrable δ b
  have hFTC := intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hδb hF_cont hF_deriv
    (hint_G.add hint_exp)
  rw [intervalIntegral.integral_add hint_G hint_exp] at hFTC
  have heq : ∫ γ in δ..b, CircleMethod.stdExp (β * γ ^ k) = F b - F δ - ∫ γ in δ..b, G γ := by
    linear_combination hFTC
  have hF_norm : ∀ x > (0 : ℝ), ‖F x‖ = x ^ (1 - (k : ℤ)) / (2 * Real.pi * |β| * k) := fun x hx ↦ by
    dsimp [F]; rw [norm_mul, norm_mul, hc_norm, Complex.norm_real, Real.norm_eq_abs,
      abs_of_pos (zpow_pos hx _), CircleMethod.norm_stdExp, mul_one, one_div_mul_eq_div]
  have hdenom_ne : Real.pi * |β| * (k : ℝ) ≠ 0 :=
    mul_ne_zero (mul_ne_zero Real.pi_ne_zero (abs_ne_zero.mpr hβ)) hk_ne
  have hintG_le : ‖∫ γ in δ..b, G γ‖ ≤
      (δ ^ (1 - (k : ℤ)) - b ^ (1 - (k : ℤ))) / (2 * Real.pi * |β| * k) := by
    calc ‖∫ γ in δ..b, G γ‖
        ≤ ∫ γ in δ..b, ‖G γ‖ := intervalIntegral.norm_integral_le_integral_norm hδb
      _ = ∫ γ in δ..b, (((k : ℝ) - 1) / (2 * Real.pi * |β| * k) * γ ^ (-(k : ℤ))) := by
          refine intervalIntegral.integral_congr fun γ hγ ↦ ?_
          rw [Set.uIcc_of_le hδb] at hγ; dsimp [G]
          rw [norm_mul, norm_mul, hc_norm, Complex.norm_real, Real.norm_eq_abs,
            CircleMethod.norm_stdExp, mul_one, abs_mul,
            abs_of_pos (zpow_pos (lt_of_lt_of_le hδ hγ.1) _),
            show |1 - (k : ℝ)| = (k : ℝ) - 1 by rw [abs_sub_comm, abs_of_pos hk1_pos]]; ring
      _ = (δ ^ (1 - (k : ℤ)) - b ^ (1 - (k : ℤ))) / (2 * Real.pi * |β| * k) := by
          rw [intervalIntegral.integral_const_mul, integral_rpow_neg_nat_eq hk hδ hδb]
          field_simp [hk1_pos.ne', hdenom_ne]
  rw [heq]; refine ((norm_sub_le _ _).trans (add_le_add (norm_sub_le _ _) le_rfl)).trans ?_
  rw [hF_norm b (lt_of_lt_of_le hδ hδb), hF_norm δ hδ]
  exact (add_le_add le_rfl hintG_le).trans_eq (by field_simp [hdenom_ne]; ring)

private lemma norm_weylOscIntegral_le {k P : ℕ} (hk : 2 ≤ k) {β : ℝ} (hβ : β ≠ 0) :
    ‖weylOscIntegral k P β‖ ≤ 2 * |β| ^ (-(1 / (k : ℝ))) := by
  have htriv : ‖weylOscIntegral k P β‖ ≤ (P : ℝ) := by
    dsimp [weylOscIntegral]
    simpa [abs_of_nonneg (Nat.cast_nonneg (α := ℝ) P)] using
      intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := (0 : ℝ)) (b := (P : ℝ))
        (f := fun γ ↦ CircleMethod.stdExp (β * γ ^ k)) fun _ _ ↦ (CircleMethod.norm_stdExp _).le
  set δ : ℝ := |β| ^ (-(1 / (k : ℝ)))
  have hβ_pos : 0 < |β| := abs_pos.mpr hβ
  have hδ_pos : 0 < δ := Real.rpow_pos_of_pos hβ_pos _
  rcases le_or_gt (P : ℝ) δ with hPδ | hδP
  · linarith
  · have hcont : Continuous fun γ : ℝ ↦ CircleMethod.stdExp (β * γ ^ k) := by fun_prop
    dsimp [weylOscIntegral]
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := δ)
      (hcont.intervalIntegrable 0 δ) (hcont.intervalIntegrable δ P)]
    have hfirst : ‖∫ γ in (0 : ℝ)..δ, CircleMethod.stdExp (β * γ ^ k)‖ ≤ δ := by
      simpa [abs_of_pos hδ_pos] using
        intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := (0 : ℝ)) (b := δ)
          (f := fun γ ↦ CircleMethod.stdExp (β * γ ^ k)) fun _ _ ↦ (CircleMethod.norm_stdExp _).le
    have hsecond := norm_integral_stdExp_pow_Icc_le hk hβ hδ_pos hδP.le
    have hk_pos : (0 : ℝ) < k := by positivity
    have hδ_zpow : δ ^ (1 - (k : ℤ)) = δ * |β| := by
      rw [show (1 - (k : ℤ) : ℤ) = 1 + -(k : ℤ) by omega, zpow_add₀ hδ_pos.ne', zpow_one, zpow_neg,
        zpow_natCast]
      have hpow_k : δ ^ k = |β|⁻¹ := by
        dsimp [δ]; rw [← Real.rpow_natCast _ k, ← Real.rpow_mul hβ_pos.le,
          show -(1 / (k : ℝ)) * (k : ℝ) = -1 by field_simp [hk_pos.ne'], Real.rpow_neg_one]
      rw [hpow_k, inv_inv]
    have hquot_le : δ ^ (1 - (k : ℤ)) / (Real.pi * |β| * k) ≤ δ := by
      have hk2 : (2 : ℝ) ≤ k := by exact_mod_cast hk
      rw [hδ_zpow, show (δ * |β|) / (Real.pi * |β| * k) = δ / (Real.pi * k) by
        field_simp [hβ_pos.ne', Real.pi_ne_zero, hk_pos.ne']]
      exact div_le_self hδ_pos.le (by nlinarith [Real.two_le_pi])
    exact (norm_add_le _ _).trans ((add_le_add hfirst (hsecond.trans hquot_le)).trans_eq (by ring))

/-! ### 5. 1D Log-Free Polynomial Weyl Rational Approximation -/

/-- Log-free 1D polynomial Weyl rational approximation: for every $m \in \mathbb{N}$, there exists
$C \ge 1$ such that if $N \ge 1$, $0 < \varepsilon < 1/2$, and
$|\sum_{n=1}^{N} e(\theta n^m)| \ge \varepsilon N$, then either $N \le \varepsilon^{-C}$ or there
exists $1 \le q \le \varepsilon^{-C}$ with
$\|q\theta\|_{\mathbb{R}/\mathbb{Z}} \le \varepsilon^{-C} N^{-m}$. -/
theorem exists_nat_approx_logFree_of_weylSum (m : ℕ) :
    ∃ C ≥ (1 : ℝ), ∀ {N : ℕ} {ε θ : ℝ}, 1 ≤ N → 0 < ε → ε < 1 / 2 →
      ε * (N : ℝ) ≤ ‖∑ n ∈ intervalIcc N, CircleMethod.stdExp (θ * (n : ℝ) ^ m)‖ →
      (N : ℝ) ≤ ε ^ (-C) ∨
        ∃ q : ℕ, 1 ≤ q ∧ (q : ℝ) ≤ ε ^ (-C) ∧
          Real.distInt ((q : ℝ) * θ) ≤ ε ^ (-C) * (N : ℝ) ^ (-(m : ℝ)) := by
  rcases m with _ | m'
  · refine ⟨1, le_rfl, fun {N ε θ} _ hε0 hε _ ↦ Or.inr ⟨1, le_rfl, ?_, ?_⟩⟩
    · rw [Nat.cast_one, Real.rpow_neg_one]
      linarith [(lt_inv_comm₀ zero_lt_two hε0).mpr (by linarith : ε < 2⁻¹)]
    · rw [Nat.cast_one, Nat.cast_zero, one_mul, neg_zero, Real.rpow_zero, mul_one,
        Real.rpow_neg_one]
      linarith [(lt_inv_comm₀ zero_lt_two hε0).mpr (by linarith : ε < 2⁻¹), Real.distInt_le_half θ]
  rcases m' with _ | m''
  · refine ⟨1, le_rfl, fun {N ε θ} hN hε0 hε hsum ↦ Or.inr ⟨1, le_rfl, ?_, ?_⟩⟩
    · rw [Nat.cast_one, Real.rpow_neg_one]
      linarith [(lt_inv_comm₀ zero_lt_two hε0).mpr (by linarith : ε < 2⁻¹)]
    · rw [Nat.cast_one, one_mul]
      by_cases hd0 : Real.distInt θ = 0
      · rw [hd0]; positivity
      · have hd_pos : 0 < Real.distInt θ := lt_of_le_of_ne (Real.distInt_nonneg θ) (Ne.symm hd0)
        rw [sum_intervalIcc_stdExp_linear_eq] at hsum
        have h1 := CircleMethod.norm_sum_Ioc_stdExp_le_expSumCap (Nat.cast_nonneg N) θ
        rw [sub_zero, Int.cast_natCast] at h1; rw [Real.rpow_neg_one, Real.rpow_neg_one, ← mul_inv]
        exact (le_inv_comm₀ (mul_pos hε0 (Nat.cast_pos.mpr hN)) hd_pos).mp
          ((hsum.trans h1).trans (Real.expSumCap_le_inv_distInt hd_pos))
  set m : ℕ := m'' + 2; have hm2 : 2 ≤ m := by omega
  obtain ⟨C₀, hC₀1, hlog_weyl⟩ := exists_nat_approx_of_weylSum m (by omega)
  obtain ⟨C₁, hC₁1, hcomp⟩ := exists_norm_completeModSum_le m (by omega)
  let K_err : ℝ := 2 * (2 + 2 * Real.pi * (m : ℝ)) * (8 * C₀) ^ (2 * C₀)
  let B₁ : ℕ := ⌈(2 * C₁) ^ (2 ^ m)⌉₊
  let C_nat : ℕ :=
    max (max (2 * (⌈K_err⌉₊ + 1)) (4 * (⌈2 * C₀ + 1⌉₊ + 1))) (B₁ + 2 ^ m + 3 * m + 2)
  refine ⟨(C_nat : ℝ), by exact_mod_cast (show 1 ≤ C_nat by dsimp [C_nat]; omega),
    fun {N ε θ} hN1 hε0 hε hsum ↦ ?_⟩
  by_cases hN_small : (N : ℝ) ≤ ε ^ (-(C_nat : ℝ))
  · exact Or.inl hN_small
  push Not at hN_small; refine Or.inr ?_
  have hinv_gt2 : 2 < ε⁻¹ := (lt_inv_comm₀ zero_lt_two hε0).mpr (by linarith)
  have hinv_pow : (ε⁻¹) ^ C_nat = ε ^ (-(C_nat : ℝ)) := by
    rw [Real.rpow_neg hε0.le, ← Real.inv_rpow hε0.le, Real.rpow_natCast]
  have h2C_lt_N : (2 : ℝ) ^ C_nat < (N : ℝ) :=
    (pow_lt_pow_left₀ hinv_gt2 zero_le_two (by dsimp [C_nat]; omega)).trans
      (hinv_pow.trans_lt hN_small)
  have hN2 : 2 ≤ N := by
    have h2 : (2 : ℝ) ≤ (2 : ℝ) ^ C_nat := by
      conv_lhs => rw [← pow_one (2 : ℝ)]
      exact pow_le_pow_right₀ one_le_two (by dsimp [C_nat]; omega)
    exact_mod_cast (h2.trans_lt h2C_lt_N).le
  have hN_pos : (0 : ℝ) < N := Nat.cast_pos.mpr (by omega)
  set L : ℝ := Real.log (N : ℝ) / ε
  obtain ⟨hL_gt, _, _⟩ := log_div_eps_bounds hN2 hε0 hε
  have hL1 : 1 ≤ L := by linarith
  obtain ⟨q₀, hq₀1, hq₀_le, hq₀_dist⟩ := hlog_weyl hN2 hε0 hε hsum
  set a₀ : ℤ := round ((q₀ : ℝ) * θ); set g : ℕ := Int.gcd a₀ q₀
  have hq₀_ne : q₀ ≠ 0 := by omega
  have hg_pos : 1 ≤ g := Int.gcd_pos_of_ne_zero_right a₀ (by exact_mod_cast hq₀_ne)
  have hg_dvd_q₀ : g ∣ q₀ := Nat.gcd_dvd_right a₀.natAbs q₀
  have hg_dvd_a₀ : (g : ℤ) ∣ a₀ := Int.gcd_dvd_left a₀ q₀
  set q : ℕ := q₀ / g; set a : ℤ := a₀ / (g : ℤ)
  have hq1 : 1 ≤ q := Nat.div_pos (Nat.le_of_dvd hq₀1 hg_dvd_q₀) hg_pos
  have hq_pos : (0 : ℝ) < q := Nat.cast_pos.mpr hq1
  have hq_le_L : (q : ℝ) ≤ L ^ C₀ :=
    (by exact_mod_cast Nat.div_le_self q₀ g : (q : ℝ) ≤ q₀).trans hq₀_le
  have hcop : IsCoprime a (q : ℤ) := TauCeti.Int.isCoprime_div_gcd_div_gcd hq₀_ne a₀
  have hrat_eq : (a : ℝ) / q = (a₀ : ℝ) / q₀ := by
    have ha_mul : a * (g : ℤ) = a₀ := Int.ediv_mul_cancel hg_dvd_a₀
    have hq_mul : q * g = q₀ := Nat.div_mul_cancel hg_dvd_q₀
    rw [div_eq_div_iff hq_pos.ne' (Nat.cast_ne_zero.mpr hq₀_ne),
      show (q₀ : ℝ) = (q : ℝ) * g by exact_mod_cast hq_mul.symm,
      show (a₀ : ℝ) = (a : ℝ) * g by exact_mod_cast ha_mul.symm]; ring
  set η : ℝ := θ - (a : ℝ) / q
  have hθ_eq : θ = (a : ℝ) / q + η := by dsimp [η]; ring
  have hη_bound : |η| * (N : ℝ) ^ m ≤ L ^ C₀ := by
    have hq₀R_pos : (0 : ℝ) < q₀ := Nat.cast_pos.mpr hq₀1
    have hη_q₀ : |η| = Real.distInt ((q₀ : ℝ) * θ) / q₀ := by
      rw [Real.distInt_def]; dsimp [η, a₀]
      rw [hrat_eq, show θ - (round ((q₀ : ℝ) * θ) : ℝ) / q₀ =
        ((q₀ : ℝ) * θ - round ((q₀ : ℝ) * θ)) / q₀ by field_simp [hq₀R_pos.ne'],
        abs_div, abs_of_pos hq₀R_pos]
    have hη_le : |η| ≤ L ^ C₀ * (N : ℝ) ^ (-(m : ℝ)) := by
      rw [hη_q₀]
      exact (div_le_self (Real.distInt_nonneg _) (by exact_mod_cast hq₀1)).trans hq₀_dist
    rw [Real.rpow_neg (Nat.cast_nonneg N), Real.rpow_natCast] at hη_le
    exact (mul_le_mul_of_nonneg_right hη_le (by positivity)).trans_eq
      (by field_simp [show (N : ℝ) ^ m ≠ 0 by positivity])
  have herr_le : (q : ℝ) * (2 + 2 * Real.pi * (m : ℝ) * |η| * (N : ℝ) ^ m) ≤
      (1 / 2 : ℝ) * ε * (N : ℝ) := by
    have hLC₀_ge1 : 1 ≤ L ^ C₀ := Real.one_le_rpow hL1 (by linarith)
    have herr1 : (q : ℝ) * (2 + 2 * Real.pi * (m : ℝ) * |η| * (N : ℝ) ^ m) ≤
        (2 + 2 * Real.pi * (m : ℝ)) * L ^ (2 * C₀) := by
      have hbr : 2 + 2 * Real.pi * (m : ℝ) * |η| * (N : ℝ) ^ m ≤
          (2 + 2 * Real.pi * (m : ℝ)) * L ^ C₀ := by
        nlinarith [mul_le_mul_of_nonneg_left hη_bound (by positivity : 0 ≤ 2 * Real.pi * (m : ℝ))]
      exact (mul_le_mul hq_le_L hbr (by positivity) (by positivity)).trans_eq
        (by rw [show L ^ C₀ * ((2 + 2 * Real.pi * (m : ℝ)) * L ^ C₀) =
          (2 + 2 * Real.pi * (m : ℝ)) * (L ^ C₀ * L ^ C₀) by ring,
          ← Real.rpow_add (by positivity), ← two_mul])
    have hlog_rpow : (Real.log (N : ℝ)) ^ (2 * C₀) ≤
        (8 * C₀) ^ (2 * C₀) * (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h1 := Real.log_le_rpow_div (Nat.cast_nonneg N) (by positivity : (0 : ℝ) < (8 * C₀)⁻¹)
      rw [div_inv_eq_mul, mul_comm _ (8 * C₀)] at h1
      have h2 := Real.rpow_le_rpow (Real.log_nonneg (by exact_mod_cast hN1)) h1
        (by positivity : (0 : ℝ) ≤ 2 * C₀)
      have hC₀_ne : C₀ ≠ 0 := by linarith
      rwa [Real.mul_rpow (by positivity) (by positivity), ← Real.rpow_mul hN_pos.le,
        show (8 * C₀)⁻¹ * (2 * C₀) = (1 / 4 : ℝ) by field_simp; norm_num] at h2
    have hK_le : K_err ≤ (N : ℝ) ^ (1 / 2 : ℝ) := by
      let u : ℕ := ⌈K_err⌉₊ + 1
      have hu2 : 2 * u ≤ C_nat := le_max_of_le_left (le_max_left _ _)
      have h2u : ((2 : ℝ) ^ u) ^ 2 ≤ (N : ℝ) := by
        rw [← pow_mul, mul_comm]; exact (pow_le_pow_right₀ one_le_two hu2).trans h2C_lt_N.le
      have hsqrt := Real.sqrt_le_sqrt h2u
      rw [Real.sqrt_sq (by positivity), Real.sqrt_eq_rpow] at hsqrt
      have hKu : K_err ≤ u := by dsimp [u]; push_cast; linarith [Nat.le_ceil K_err]
      exact (hKu.trans (by exact_mod_cast (Nat.lt_two_pow_self (n := u)).le)).trans hsqrt
    have hinv_le_N : (ε⁻¹) ^ (2 * C₀ + 1) ≤ (N : ℝ) ^ (1 / 4 : ℝ) := by
      have h4R : (4 : ℝ) * ((⌈2 * C₀ + 1⌉₊ : ℝ) + 1) ≤ C_nat := by
        exact_mod_cast (le_max_of_le_left (le_max_right _ _) : 4 * (⌈2 * C₀ + 1⌉₊ + 1) ≤ C_nat)
      have hexp : 2 * C₀ + 1 ≤ (C_nat : ℝ) / 4 := by linarith [Nat.le_ceil (2 * C₀ + 1)]
      refine (Real.rpow_le_rpow_of_exponent_le (by linarith) hexp).trans ?_
      rw [show (ε⁻¹) ^ ((C_nat : ℝ) / 4) = (ε ^ (-(C_nat : ℝ))) ^ (1 / 4 : ℝ) by
        rw [← hinv_pow, ← Real.rpow_natCast (ε⁻¹) C_nat, ← Real.rpow_mul (by positivity)]; ring_nf]
      exact Real.rpow_le_rpow (by positivity) hN_small.le (by norm_num)
    have hprod_N : K_err * (N : ℝ) ^ (1 / 4 : ℝ) * (ε⁻¹) ^ (2 * C₀ + 1) ≤ (N : ℝ) :=
      (mul_le_mul (mul_le_mul_of_nonneg_right hK_le (by positivity)) hinv_le_N
        (by positivity) (by positivity)).trans_eq
        (by rw [← Real.rpow_add hN_pos, ← Real.rpow_add hN_pos]; norm_num)
    have herr2 : 2 * ε⁻¹ * ((2 + 2 * Real.pi * (m : ℝ)) * L ^ (2 * C₀)) ≤ (N : ℝ) := by
      rw [show L ^ (2 * C₀) = (Real.log (N : ℝ)) ^ (2 * C₀) * (ε⁻¹) ^ (2 * C₀) by
        dsimp [L]; rw [div_eq_mul_inv,
          Real.mul_rpow (Real.log_nonneg (by exact_mod_cast hN1)) (by positivity)],
        show 2 * ε⁻¹ * ((2 + 2 * Real.pi * (m : ℝ)) *
          ((Real.log (N : ℝ)) ^ (2 * C₀) * (ε⁻¹) ^ (2 * C₀))) =
          2 * (2 + 2 * Real.pi * (m : ℝ)) * (Real.log (N : ℝ)) ^ (2 * C₀) *
            ((ε⁻¹) ^ (2 * C₀) * ε⁻¹) by ring,
        show (ε⁻¹) ^ (2 * C₀) * ε⁻¹ = (ε⁻¹) ^ (2 * C₀ + 1) by
          rw [Real.rpow_add (by positivity), Real.rpow_one]]
      exact ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hlog_rpow (by positivity))
        (by positivity)).trans_eq (by dsimp [K_err]; ring)).trans hprod_N
    have hmul_eps := mul_le_mul_of_nonneg_left herr2 (by positivity : 0 ≤ (2 * ε⁻¹)⁻¹)
    rw [inv_mul_cancel_left₀ (by positivity)] at hmul_eps
    exact herr1.trans (hmul_eps.trans_eq (by field_simp [hε0.ne']))
  have hmaj := norm_weylSum_sub_major_approx_le (k := m) (P := N) hq1 a η
  have hmain_lb : (1 / 2 : ℝ) * ε * (N : ℝ) ≤
      (q : ℝ)⁻¹ * ‖completeModSum m q a‖ * ‖weylOscIntegral m N η‖ := by
    rw [intervalIcc_def, hθ_eq] at hsum
    have hle := norm_le_norm_sub_add
      (∑ n ∈ Finset.Icc 1 N, CircleMethod.stdExp (((a : ℝ) / q + η) * (n : ℝ) ^ m))
      ((q : ℂ)⁻¹ * completeModSum m q a * weylOscIntegral m N η)
    rw [norm_mul, norm_mul, norm_inv, Complex.norm_natCast] at hle; linarith
  have hosc_triv : ‖weylOscIntegral m N η‖ ≤ (N : ℝ) := by
    dsimp [weylOscIntegral]; simpa [abs_of_pos hN_pos] using
      intervalIntegral.norm_integral_le_of_norm_le_const (C := 1) (a := (0 : ℝ)) (b := (N : ℝ))
        (f := fun γ ↦ CircleMethod.stdExp (η * γ ^ m)) fun _ _ ↦ (CircleMethod.norm_stdExp _).le
  have hq_pow_bound : (q : ℝ) ≤ (ε⁻¹) ^ (B₁ + 2 ^ m) := by
    have hmod : (q : ℝ)⁻¹ * ‖completeModSum m q a‖ ≤ C₁ * (q : ℝ) ^ (-(1 / (2 : ℝ) ^ m)) :=
      (mul_le_mul_of_nonneg_left (hcomp hq1 hcop) (by positivity)).trans_eq
        (by rw [← Real.rpow_neg_one,
          show (q : ℝ) ^ (-1 : ℝ) * (C₁ * (q : ℝ) ^ (1 - 1 / (2 : ℝ) ^ m)) =
            C₁ * ((q : ℝ) ^ (-1 : ℝ) * (q : ℝ) ^ (1 - 1 / (2 : ℝ) ^ m)) by ring,
          ← Real.rpow_add hq_pos]; ring_nf)
    have h2 : (1 / 2 : ℝ) * ε ≤ C₁ * (q : ℝ) ^ (-(1 / (2 : ℝ) ^ m)) :=
      le_of_mul_le_mul_right
        (hmain_lb.trans (mul_le_mul hmod hosc_triv (norm_nonneg _) (by positivity))) hN_pos
    have hqr_pos : 0 < (q : ℝ) ^ (1 / (2 : ℝ) ^ m) := by positivity
    rw [Real.rpow_neg hq_pos.le, ← div_eq_mul_inv, le_div_iff₀ hqr_pos] at h2
    have h3 : (q : ℝ) ^ (1 / (2 : ℝ) ^ m) ≤ 2 * C₁ * ε⁻¹ :=
      (by field_simp [hε0.ne'] : (q : ℝ) ^ (1 / (2 : ℝ) ^ m) =
        2 * ε⁻¹ * ((1 / 2 : ℝ) * ε * (q : ℝ) ^ (1 / (2 : ℝ) ^ m))).trans_le
        ((mul_le_mul_of_nonneg_left h2 (by positivity)).trans_eq (by ring))
    have hp := pow_le_pow_left₀ (by positivity) h3 (2 ^ m)
    rw [mul_pow, ← Real.rpow_natCast ((q : ℝ) ^ (1 / (2 : ℝ) ^ m)) (2 ^ m),
      ← Real.rpow_mul hq_pos.le, Nat.cast_pow, Nat.cast_ofNat,
      one_div_mul_cancel (by positivity), Real.rpow_one] at hp
    have h2C₁ : (2 * C₁) ^ (2 ^ m) ≤ (ε⁻¹) ^ B₁ :=
      ((Nat.le_ceil _).trans (by exact_mod_cast (Nat.lt_two_pow_self (n := B₁)).le)).trans
        (pow_le_pow_left₀ zero_le_two hinv_gt2.le B₁)
    exact hp.trans ((mul_le_mul_of_nonneg_right h2C₁ (by positivity)).trans_eq (pow_add _ _ _).symm)
  have hq_final : (q : ℝ) ≤ ε ^ (-(C_nat : ℝ)) := by
    rw [← hinv_pow]; exact hq_pow_bound.trans (pow_le_pow_right₀ (by linarith)
      (le_trans (by omega : B₁ + 2 ^ m ≤ B₁ + 2 ^ m + 3 * m + 2) (le_max_right _ _)))
  refine ⟨q, hq1, hq_final, ?_⟩
  by_cases hη0 : η = 0
  · rw [hθ_eq, hη0, add_zero, mul_div_cancel₀ _ hq_pos.ne', Real.distInt_intCast]; positivity
  · have hmod1 : (q : ℝ)⁻¹ * ‖completeModSum m q a‖ ≤ 1 :=
      (inv_mul_le_iff₀ hq_pos).mpr ((norm_completeModSum_le_q m q a).trans_eq (mul_one _).symm)
    have h1 : (1 / 2 : ℝ) * ε * (N : ℝ) ≤ 2 * |η| ^ (-(1 / (m : ℝ))) :=
      hmain_lb.trans ((mul_le_mul hmod1 (norm_weylOscIntegral_le hm2 hη0) (norm_nonneg _)
        zero_le_one).trans_eq (one_mul _))
    have hη_pos : 0 < |η| := abs_pos.mpr hη0
    have hηr_pos : 0 < |η| ^ (1 / (m : ℝ)) := by positivity
    rw [Real.rpow_neg hη_pos.le, ← div_eq_mul_inv, le_div_iff₀ hηr_pos] at h1
    have h2 : |η| ^ (1 / (m : ℝ)) ≤ 4 * ε⁻¹ * (N : ℝ)⁻¹ :=
      (by field_simp [hε0.ne', hN_pos.ne'] : |η| ^ (1 / (m : ℝ)) =
        2 * ε⁻¹ * (N : ℝ)⁻¹ * ((1 / 2 : ℝ) * ε * (N : ℝ) * |η| ^ (1 / (m : ℝ)))).trans_le
        ((mul_le_mul_of_nonneg_left h1 (by positivity)).trans_eq (by ring))
    have hp := pow_le_pow_left₀ (by positivity) h2 m
    rw [mul_pow, mul_pow, ← Real.rpow_natCast (|η| ^ (1 / (m : ℝ))) m,
      ← Real.rpow_mul hη_pos.le, one_div_mul_cancel (Nat.cast_ne_zero.mpr (by omega)),
      Real.rpow_one, inv_pow (N : ℝ) m, ← Real.rpow_natCast (N : ℝ) m,
      ← Real.rpow_neg (Nat.cast_nonneg N)] at hp
    have hdist_le : Real.distInt ((q : ℝ) * θ) ≤ (q : ℝ) * |η| :=
      (Real.distInt_le_abs_sub_int _ a).trans_eq
        (by rw [show (q : ℝ) * θ - a = (q : ℝ) * η by rw [hθ_eq]; field_simp [hq_pos.ne']; ring,
          abs_mul, abs_of_pos hq_pos])
    have h4m : (4 : ℝ) ^ m ≤ (ε⁻¹) ^ (2 * m) := by
      rw [show (4 : ℝ) ^ m = (2 : ℝ) ^ (2 * m) by
        rw [show (4 : ℝ) = (2 : ℝ) ^ 2 by norm_num, ← pow_mul]]
      exact pow_le_pow_left₀ zero_le_two hinv_gt2.le (2 * m)
    calc Real.distInt ((q : ℝ) * θ)
        ≤ (ε⁻¹) ^ (B₁ + 2 ^ m) * (4 ^ m * (ε⁻¹) ^ m * (N : ℝ) ^ (-(m : ℝ))) :=
          hdist_le.trans (mul_le_mul hq_pow_bound hp (abs_nonneg _) (by positivity))
      _ ≤ (ε⁻¹) ^ (B₁ + 2 ^ m) * ((ε⁻¹) ^ (2 * m) * (ε⁻¹) ^ m * (N : ℝ) ^ (-(m : ℝ))) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_right h4m (by positivity)) (by positivity)) (by positivity)
      _ = (ε⁻¹) ^ (B₁ + 2 ^ m + 3 * m) * (N : ℝ) ^ (-(m : ℝ)) := by
          rw [show (ε⁻¹) ^ (B₁ + 2 ^ m) * ((ε⁻¹) ^ (2 * m) * (ε⁻¹) ^ m * (N : ℝ) ^ (-(m : ℝ))) =
            ((ε⁻¹) ^ (B₁ + 2 ^ m) * (ε⁻¹) ^ (2 * m) * (ε⁻¹) ^ m) * (N : ℝ) ^ (-(m : ℝ)) by ring,
            ← pow_add, ← pow_add]; congr 2; omega
      _ ≤ ε ^ (-(C_nat : ℝ)) * (N : ℝ) ^ (-(m : ℝ)) := by
          rw [← hinv_pow]; exact mul_le_mul_of_nonneg_right (pow_le_pow_right₀ (by linarith)
            (le_trans (by omega : B₁ + 2 ^ m + 3 * m ≤ B₁ + 2 ^ m + 3 * m + 2)
              (le_max_right _ _))) (by positivity)

end Papers.arxiv_2511_09365
