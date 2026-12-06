module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Steven Creech, Alia Hamieh, Simran Khunger,
   Kaneenika Sinha, Jakob Streipel, Kin Ming Tsang, "Explicit zero-free regions for automorphic
   $L$-functions", arXiv:2509.20873, https://arxiv.org/abs/2509.20873. Original paper copyright
   (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2509_20873.HalfDigammaBounds

import Mathlib.NumberTheory.LSeries.RiemannZeta

/-!
# Explicit Zeta Stechkin Bounds

This module proves explicit numerical Stechkin-difference bounds on the Riemann zeta function
$\zeta(s)$ for $1 < \sigma < \varphi$ at $m = 0$, and for $1 < \sigma < 1.15$ at $m \in \{0, 2, 4\}$
and both $|t| < 1$ and $|t| \ge 1$, replacing external citations to McCurley's Lemmas 3 and 7
with proofs under standard Lean axioms.
-/

public section

namespace Papers.arxiv_2509_20873

open Complex Real Filter Set

/-! ### Prime Logarithm Lower Bounds -/

private lemma log_five_lo : (1.609437 : ℝ) < Real.log 5 := by linarith [Real.log_five_gt_d9]

private lemma log_seven_lo : (1.94589 : ℝ) < Real.log 7 := by
  have h := lt_log_of_two_pow_mul_exp_lt (x := (7 : ℝ)) (r := (0.559596 : ℝ)) 2
    (by norm_num) (by norm_num) (by norm_num)
  linarith

private lemma log_eleven_lo : (2.39787 : ℝ) < Real.log 11 := by
  have h := lt_log_of_two_pow_mul_exp_lt (x := (11 : ℝ)) (r := (0.318434 : ℝ)) 3
    (by norm_num) (by norm_num) (by norm_num)
  linarith

private lemma log_thirteen_lo : (2.56492 : ℝ) < Real.log 13 := by
  have h := lt_log_of_two_pow_mul_exp_lt (x := (13 : ℝ)) (r := (0.485488 : ℝ)) 3
    (by norm_num) (by norm_num) (by norm_num)
  linarith

private lemma log_seventeen_lo : (2.83319 : ℝ) < Real.log 17 := by
  have h := lt_log_of_two_pow_mul_exp_lt (x := (17 : ℝ)) (r := (0.060605 : ℝ)) 4
    (by norm_num) (by norm_num) (by norm_num)
  linarith

private lemma log_nineteen_lo : (2.94441 : ℝ) < Real.log 19 := by
  have h := lt_log_of_two_pow_mul_exp_lt (x := (19 : ℝ)) (r := (0.171830 : ℝ)) 4
    (by norm_num) (by norm_num) (by norm_num)
  linarith

/-! ### Explicit Stechkin Bounds on $\zeta(\sigma)$ at $t = 0$ -/

private lemma riemannZeta_re_logDeriv_dirichlet_nonneg_le {σ : ℝ} (hσ : 1 < σ) (N : Finset ℕ) :
    ∑ n ∈ N, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ ≤
      -(logDeriv riemannZeta (σ : ℂ)).re := by
  have hσc : (1 : ℝ) < (σ : ℂ).re := by simpa using hσ
  have hsum : LSeriesSummable (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) :=
    ArithmeticFunction.LSeriesSummable_vonMangoldt hσc
  have hre_term : ∀ n : ℕ,
      (LSeries.term (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ) n).re =
        ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [LSeries.term_of_ne_zero hn,
        show (n : ℂ) ^ (σ : ℂ) = (((n : ℝ) ^ σ : ℝ) : ℂ) from by
          rw [← Complex.ofReal_natCast, Complex.ofReal_cpow (Nat.cast_nonneg n)]]
      have hnum : (ArithmeticFunction.vonMangoldt n : ℂ) / (((n : ℝ) ^ σ : ℝ) : ℂ) =
          ((ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ : ℝ) : ℂ) := by push_cast; rfl
      rw [hnum, Complex.ofReal_re]
  have hderiv : -(logDeriv riemannZeta (σ : ℂ)).re =
      ∑' n : ℕ, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ := by
    have hL := congrArg Complex.re
      (ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hσc)
    rw [neg_div, Complex.neg_re, div_eq_mul_inv] at hL
    have hsre : -(logDeriv riemannZeta (σ : ℂ)).re =
        (LSeries (fun n ↦ (ArithmeticFunction.vonMangoldt n : ℂ)) (σ : ℂ)).re := by
      have hld : (logDeriv riemannZeta (σ : ℂ)).re =
          (deriv riemannZeta (σ : ℂ) * (riemannZeta (σ : ℂ))⁻¹).re := by
        rw [logDeriv_apply, div_eq_mul_inv]
      linarith
    rw [hsre]
    have hmap := Complex.reCLM.hasSum hsum.hasSum
    simp only [Complex.reCLM_apply] at hmap
    exact (hmap.congr_fun (fun n ↦ (hre_term n).symm)).tsum_eq.symm
  rw [hderiv]
  have hsumm : Summable (fun n : ℕ ↦ ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ) := by
    refine (Complex.reCLM.summable hsum).congr fun n ↦ ?_
    simpa only [Complex.reCLM_apply] using hre_term n
  exact hsumm.sum_le_tsum N (fun n _ ↦ div_nonneg ArithmeticFunction.vonMangoldt_nonneg
    (Real.rpow_nonneg (Nat.cast_nonneg n) σ))

private lemma prime_rpow_le_rat {p m : ℕ} (hp : 1 ≤ p) {σ c : ℝ} (hσ : σ ≤ (m : ℝ) / 5)
    (hc : (p : ℝ) ^ m ≤ c ^ (5 : ℕ)) (hc0 : 0 ≤ c) : (p : ℝ) ^ σ ≤ c := by
  have hp1 : (1 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hp
  have h1 : (p : ℝ) ^ σ ≤ (p : ℝ) ^ ((m : ℝ) / 5) :=
    Real.rpow_le_rpow_of_exponent_le hp1 hσ
  have h2 : (p : ℝ) ^ ((m : ℝ) / 5) ≤ c := by
    rw [← Real.rpow_le_rpow_iff (by positivity) hc0 (by norm_num : (0 : ℝ) < 5),
      ← Real.rpow_mul (by positivity), div_mul_cancel₀ _ (by norm_num : (5 : ℝ) ≠ 0)]
    change (p : ℝ) ^ ((m : ℕ) : ℝ) ≤ c ^ ((5 : ℕ) : ℝ)
    rw [Real.rpow_natCast, Real.rpow_natCast]
    exact hc
  exact h1.trans h2

private lemma riemannZeta_re_logDeriv_neg_upper_phi {σ : ℝ} (hσ₁ : 1 < σ) :
    -(logDeriv riemannZeta (σ : ℂ)).re ≤
      1 / (σ - 1) - Real.log Real.pi / 2 +
        (1 / 2 : ℝ) * (Complex.digamma ((σ / 2 + 1 : ℝ) : ℂ)).re := by
  have hz := Nat.ExplicitPrimeAbundancy.neg_re_logDeriv_riemannZeta_eq (s := (σ : ℂ))
    (by simp [hσ₁])
  have hsum_nn : 0 ≤ ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
      (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) * (((σ : ℂ) - (ρ : ℂ))⁻¹).re := by
    refine tsum_nonneg fun ρ ↦ mul_nonneg (Nat.cast_nonneg _) ?_
    have hρ := Nat.ExplicitPrimeAbundancy.re_pos_and_lt_one_of_zetaEntireCompletion_eq_zero
      (Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mp ρ.2)
    rw [Complex.inv_re]
    refine div_nonneg (by simp; linarith) (Complex.normSq_nonneg _)
  have hs1 : (((σ : ℂ) - 1)⁻¹).re = 1 / (σ - 1) := by
    rw [← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_inv, Complex.ofReal_re,
      inv_eq_one_div]
  have hs0 : (((σ : ℂ))⁻¹).re = 1 / σ := by
    rw [← Complex.ofReal_inv, Complex.ofReal_re, inv_eq_one_div]
  have hdig : (Complex.digamma ((σ / 2 + 1 : ℝ) : ℂ)).re =
      (Complex.digamma ((σ : ℂ) / 2)).re + 2 / σ := by
    have hd := digamma_add_one_of_re_pos (z := (σ : ℂ) / 2) (by simp; linarith)
    have heq : (σ : ℂ) / 2 + 1 = ((σ / 2 + 1 : ℝ) : ℂ) := by push_cast; ring
    rw [heq] at hd
    have hr := congrArg Complex.re hd
    have hinv : (((σ : ℂ) / 2)⁻¹).re = 2 / σ := by
      rw [← Complex.ofReal_ofNat, ← Complex.ofReal_div, ← Complex.ofReal_inv, Complex.ofReal_re]
      field_simp
    rw [Complex.add_re, hinv] at hr
    exact hr
  have hhalf : (1 / 2 : ℝ) * (2 / σ) = 1 / σ := by field_simp
  rw [hs1, hs0] at hz
  linarith

private lemma prime_pow_rpow_le {p k : ℕ} {σ₁ c : ℝ} (hp : 0 < p) (hle : (p : ℝ) ^ σ₁ ≤ c) :
    ((p ^ k : ℕ) : ℝ) ^ σ₁ ≤ c ^ k := by
  have hp0 : (0 : ℝ) ≤ (p : ℝ) := Nat.cast_nonneg p
  push_cast
  rw [← Real.rpow_natCast (p : ℝ) k, ← Real.rpow_mul hp0,
    show (k : ℝ) * σ₁ = σ₁ * (k : ℝ) by ring, Real.rpow_mul hp0, Real.rpow_natCast]
  exact pow_le_pow_left₀ (by positivity) hle k

private lemma term_vonMangoldt_ge_of_rpow_le {p k : ℕ} (hp : Nat.Prime p) (hk : k ≠ 0)
    {σ₁ lo q : ℝ} (hlo0 : 0 ≤ lo) (hlo : lo ≤ Real.log p) (hq : 0 < q)
    (hle : (p : ℝ) ^ σ₁ ≤ q) :
    lo / q ^ k ≤ ArithmeticFunction.vonMangoldt (p ^ k) / ((p ^ k : ℕ) : ℝ) ^ σ₁ := by
  rw [ArithmeticFunction.vonMangoldt_apply_pow hk, ArithmeticFunction.vonMangoldt_apply_prime hp]
  have hpow_le := prime_pow_rpow_le (k := k) hp.pos hle
  have hpos_lhs : 0 < ((p ^ k : ℕ) : ℝ) ^ σ₁ :=
    Real.rpow_pos_of_pos (Nat.cast_pos.mpr (pow_pos hp.pos k)) σ₁
  have hqp : 0 < q ^ k := pow_pos hq k
  exact (div_le_div_of_nonneg_left hlo0 hpos_lhs hpow_le).trans
    (div_le_div_of_nonneg_right hlo hpos_lhs.le)

private lemma re_logDeriv_riemannZeta_sigma1_phi {σ₁ : ℝ} (hσ₁_lo : 1 < σ₁) (hσ₁_hi : σ₁ < 2.2) :
    (1 / Real.sqrt 5) * (logDeriv riemannZeta (σ₁ : ℂ)).re ≤ -0.1816 := by
  let S : Finset ℕ := {2, 4, 8, 16, 32, 3, 9, 27, 5, 25, 7, 11, 13, 17, 19}
  have hsum := riemannZeta_re_logDeriv_dirichlet_nonneg_le hσ₁_lo S
  have h115 : σ₁ ≤ 11 / 5 := by linarith
  have hp2 : (2 : ℝ) ^ σ₁ ≤ 4.6 :=
    prime_rpow_le_rat (m := 11) (by norm_num) h115 (by norm_num) (by norm_num)
  have hp3 : (3 : ℝ) ^ σ₁ ≤ 11.22 :=
    prime_rpow_le_rat (m := 11) (by norm_num) h115 (by norm_num) (by norm_num)
  have hp5 : (5 : ℝ) ^ σ₁ ≤ 34.5 :=
    prime_rpow_le_rat (m := 11) (by norm_num) h115 (by norm_num) (by norm_num)
  have hp7 : (7 : ℝ) ^ σ₁ ≤ 72.32 :=
    prime_rpow_le_rat (m := 11) (by norm_num) h115 (by norm_num) (by norm_num)
  have hp11 : (11 : ℝ) ^ σ₁ ≤ 195.47 :=
    prime_rpow_le_rat (m := 11) (by norm_num) h115 (by norm_num) (by norm_num)
  have hp13 : (13 : ℝ) ^ σ₁ ≤ 282.29 :=
    prime_rpow_le_rat (m := 11) (by norm_num) h115 (by norm_num) (by norm_num)
  have hp17 : (17 : ℝ) ^ σ₁ ≤ 509.33 :=
    prime_rpow_le_rat (m := 11) (by norm_num) h115 (by norm_num) (by norm_num)
  have hp19 : (19 : ℝ) ^ σ₁ ≤ 650.53 :=
    prime_rpow_le_rat (m := 11) (by norm_num) h115 (by norm_num) (by norm_num)
  have h2_1 := term_vonMangoldt_ge_of_rpow_le Nat.prime_two (k := 1) (by decide)
    (by norm_num) log_two_bounds.1.le (by norm_num) hp2
  have h2_2 := term_vonMangoldt_ge_of_rpow_le Nat.prime_two (k := 2) (by decide)
    (by norm_num) log_two_bounds.1.le (by norm_num) hp2
  have h2_3 := term_vonMangoldt_ge_of_rpow_le Nat.prime_two (k := 3) (by decide)
    (by norm_num) log_two_bounds.1.le (by norm_num) hp2
  have h2_4 := term_vonMangoldt_ge_of_rpow_le Nat.prime_two (k := 4) (by decide)
    (by norm_num) log_two_bounds.1.le (by norm_num) hp2
  have h2_5 := term_vonMangoldt_ge_of_rpow_le Nat.prime_two (k := 5) (by decide)
    (by norm_num) log_two_bounds.1.le (by norm_num) hp2
  have h3_1 := term_vonMangoldt_ge_of_rpow_le Nat.prime_three (k := 1) (by decide)
    (by norm_num) log_three_bounds.1.le (by norm_num) hp3
  have h3_2 := term_vonMangoldt_ge_of_rpow_le Nat.prime_three (k := 2) (by decide)
    (by norm_num) log_three_bounds.1.le (by norm_num) hp3
  have h3_3 := term_vonMangoldt_ge_of_rpow_le Nat.prime_three (k := 3) (by decide)
    (by norm_num) log_three_bounds.1.le (by norm_num) hp3
  have h5_1 := term_vonMangoldt_ge_of_rpow_le Nat.prime_five (k := 1) (by decide)
    (by norm_num) log_five_lo.le (by norm_num) hp5
  have h5_2 := term_vonMangoldt_ge_of_rpow_le Nat.prime_five (k := 2) (by decide)
    (by norm_num) log_five_lo.le (by norm_num) hp5
  have h7_1 := term_vonMangoldt_ge_of_rpow_le Nat.prime_seven (k := 1) (by decide)
    (by norm_num) log_seven_lo.le (by norm_num) hp7
  have h11_1 := term_vonMangoldt_ge_of_rpow_le (p := 11) (by decide) (k := 1) (by decide)
    (by norm_num) log_eleven_lo.le (by norm_num) hp11
  have h13_1 := term_vonMangoldt_ge_of_rpow_le (p := 13) (by decide) (k := 1) (by decide)
    (by norm_num) log_thirteen_lo.le (by norm_num) hp13
  have h17_1 := term_vonMangoldt_ge_of_rpow_le (p := 17) (by decide) (k := 1) (by decide)
    (by norm_num) log_seventeen_lo.le (by norm_num) hp17
  have h19_1 := term_vonMangoldt_ge_of_rpow_le (p := 19) (by decide) (k := 1) (by decide)
    (by norm_num) log_nineteen_lo.le (by norm_num) hp19
  have hS_eval : ∑ n ∈ S, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ₁ =
      ArithmeticFunction.vonMangoldt (2 ^ 1) / ((2 ^ 1 : ℕ) : ℝ) ^ σ₁ +
      ArithmeticFunction.vonMangoldt (2 ^ 2) / ((2 ^ 2 : ℕ) : ℝ) ^ σ₁ +
      ArithmeticFunction.vonMangoldt (2 ^ 3) / ((2 ^ 3 : ℕ) : ℝ) ^ σ₁ +
      ArithmeticFunction.vonMangoldt (2 ^ 4) / ((2 ^ 4 : ℕ) : ℝ) ^ σ₁ +
      ArithmeticFunction.vonMangoldt (2 ^ 5) / ((2 ^ 5 : ℕ) : ℝ) ^ σ₁ +
      ArithmeticFunction.vonMangoldt (3 ^ 1) / ((3 ^ 1 : ℕ) : ℝ) ^ σ₁ +
      ArithmeticFunction.vonMangoldt (3 ^ 2) / ((3 ^ 2 : ℕ) : ℝ) ^ σ₁ +
      ArithmeticFunction.vonMangoldt (3 ^ 3) / ((3 ^ 3 : ℕ) : ℝ) ^ σ₁ +
      ArithmeticFunction.vonMangoldt (5 ^ 1) / ((5 ^ 1 : ℕ) : ℝ) ^ σ₁ +
      ArithmeticFunction.vonMangoldt (5 ^ 2) / ((5 ^ 2 : ℕ) : ℝ) ^ σ₁ +
      ArithmeticFunction.vonMangoldt (7 ^ 1) / ((7 ^ 1 : ℕ) : ℝ) ^ σ₁ +
      ArithmeticFunction.vonMangoldt (11 ^ 1) / ((11 ^ 1 : ℕ) : ℝ) ^ σ₁ +
      ArithmeticFunction.vonMangoldt (13 ^ 1) / ((13 ^ 1 : ℕ) : ℝ) ^ σ₁ +
      ArithmeticFunction.vonMangoldt (17 ^ 1) / ((17 ^ 1 : ℕ) : ℝ) ^ σ₁ +
      ArithmeticFunction.vonMangoldt (19 ^ 1) / ((19 ^ 1 : ℕ) : ℝ) ^ σ₁ := by
    simp only [S]
    norm_num [Finset.sum_insert, Finset.sum_singleton]
    ring
  have hS_lo : (0.40621 : ℝ) ≤ ∑ n ∈ S, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ₁ := by
    rw [hS_eval]
    simp only [pow_one] at h2_1 h3_1 h5_1 h7_1 h11_1 h13_1 h17_1 h19_1
    linarith [show (0.40621 : ℝ) ≤
      0.69314718 / 4.6 ^ 1 + 0.69314718 / 4.6 ^ 2 + 0.69314718 / 4.6 ^ 3 +
      0.69314718 / 4.6 ^ 4 + 0.69314718 / 4.6 ^ 5 + 1.0986122 / 11.22 ^ 1 +
      1.0986122 / 11.22 ^ 2 + 1.0986122 / 11.22 ^ 3 + 1.609437 / 34.5 ^ 1 +
      1.609437 / 34.5 ^ 2 + 1.94589 / 72.32 ^ 1 + 2.39787 / 195.47 ^ 1 +
      2.56492 / 282.29 ^ 1 + 2.83319 / 509.33 ^ 1 + 2.94441 / 650.53 ^ 1 by norm_num]
  have hs5 : (1 / 2.2360680 : ℝ) ≤ 1 / Real.sqrt 5 :=
    (one_div_lt_one_div_of_lt (by positivity) sqrt_five_bounds.2).le
  have hneg : (1 / 2.2360680 : ℝ) * 0.40621 ≤
      (1 / Real.sqrt 5) * (-(logDeriv riemannZeta (σ₁ : ℂ)).re) :=
    mul_le_mul hs5 (by linarith) (by norm_num) (by positivity)
  linarith [show (0.1816 : ℝ) ≤ (1 / 2.2360680 : ℝ) * 0.40621 by norm_num]

/-- Stechkin bound on `ζ(σ)` at `t = 0` for `1 < σ < φ`. -/
theorem zeta_stechkin_m0_phi {σ : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < Real.goldenRatio) :
    -(logDeriv riemannZeta (σ : ℂ)).re +
      (1 / Real.sqrt 5) * (logDeriv riemannZeta (Real.stechkinSigma₁ σ : ℂ)).re ≤
      1 / (σ - 1) - 0.601655 := by
  have hz := riemannZeta_re_logDeriv_neg_upper_phi hσ₁
  have hs1_lo : 1 < Real.stechkinSigma₁ σ := hσ₁.trans (Real.lt_stechkinSigma₁ σ)
  have hs1_hi : Real.stechkinSigma₁ σ < 2.2 := by
    rw [Real.stechkinSigma₁_def]
    have hgr := goldenRatio_bounds.2
    have hsq : σ ^ 2 < 1.6180340 ^ 2 := by nlinarith
    have hrt : Real.sqrt (1 + 4 * σ ^ 2) < 3.3871 :=
      (Real.sqrt_lt' (by norm_num)).mpr (by linarith)
    linarith
  have hz1 := re_logDeriv_riemannZeta_sigma1_phi hs1_lo hs1_hi
  have hshift : (Complex.digamma ((σ / 2 + 1 : ℝ) : ℂ)).re =
      (Complex.digamma ((σ / 2 + 3 : ℝ) : ℂ)).re - 1 / (σ / 2 + 1) - 1 / (σ / 2 + 2) := by
    have hd1 := digamma_add_one_of_re_pos (z := ((σ / 2 + 1 : ℝ) : ℂ)) (by simp; linarith)
    have hd2 := digamma_add_one_of_re_pos (z := ((σ / 2 + 2 : ℝ) : ℂ)) (by simp; linarith)
    have heq1 : ((σ / 2 + 1 : ℝ) : ℂ) + 1 = ((σ / 2 + 2 : ℝ) : ℂ) := by push_cast; ring
    have heq2 : ((σ / 2 + 2 : ℝ) : ℂ) + 1 = ((σ / 2 + 3 : ℝ) : ℂ) := by push_cast; ring
    rw [heq1] at hd1; rw [heq2] at hd2
    have hr1 := congrArg Complex.re hd1
    have hr2 := congrArg Complex.re hd2
    rw [Complex.add_re, ← Complex.ofReal_inv, Complex.ofReal_re, inv_eq_one_div] at hr1 hr2
    linarith
  have hup := (re_digamma_ofReal_bounds (x := σ / 2 + 3) (by linarith)).2
  have hgr := goldenRatio_bounds.2
  have hb3 : σ / 2 + 3 ≤ 3.809017 := by linarith
  have hlog3 : Real.log (σ / 2 + 3) ≤ 1.33739119 := by
    have hl := Real.log_le_log (by linarith) hb3
    have hu := log_lt_of_lt_two_pow_mul_exp (x := (3.809017 : ℝ)) (r := (0.644244 : ℝ))
      (by norm_num) 1 (by norm_num) (by norm_num)
    linarith
  have hi3 : 1 / (2 * (3.809017 : ℝ)) ≤ 1 / (2 * (σ / 2 + 3)) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hi1 : 1 / (1.809017 : ℝ) ≤ 1 / (σ / 2 + 1) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hi2 : 1 / (2.809017 : ℝ) ≤ 1 / (σ / 2 + 2) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hpi := log_pi_bounds.1
  linarith [show (1 / 2 : ℝ) * (1.33739119 - 1 / (2 * 3.809017) - 1 / 1.809017 - 1 / 2.809017) -
    1.1447298 / 2 - 0.1816 ≤ -0.601655 by norm_num]

private lemma re_logDeriv_riemannZeta_sigma1_115 {σ₁ : ℝ} (hσ₁_lo : 1 < σ₁)
    (hσ₁_hi : σ₁ < 1.754) :
    (1 / Real.sqrt 5) * (logDeriv riemannZeta (σ₁ : ℂ)).re ≤ -0.305 := by
  let S : Finset ℕ := {2, 4, 8, 16, 3, 9, 5, 7, 11, 13, 17, 19}
  have hsum := riemannZeta_re_logDeriv_dirichlet_nonneg_le hσ₁_lo S
  have h95 : σ₁ ≤ 9 / 5 := by linarith
  have hp2 : (2 : ℝ) ^ σ₁ ≤ 3.49 :=
    prime_rpow_le_rat (m := 9) (by norm_num) h95 (by norm_num) (by norm_num)
  have hp3 : (3 : ℝ) ^ σ₁ ≤ 7.23 :=
    prime_rpow_le_rat (m := 9) (by norm_num) h95 (by norm_num) (by norm_num)
  have hp5 : (5 : ℝ) ^ σ₁ ≤ 18.12 :=
    prime_rpow_le_rat (m := 9) (by norm_num) h95 (by norm_num) (by norm_num)
  have hp7 : (7 : ℝ) ^ σ₁ ≤ 33.24 :=
    prime_rpow_le_rat (m := 9) (by norm_num) h95 (by norm_num) (by norm_num)
  have hp11 : (11 : ℝ) ^ σ₁ ≤ 74.91 :=
    prime_rpow_le_rat (m := 9) (by norm_num) h95 (by norm_num) (by norm_num)
  have hp13 : (13 : ℝ) ^ σ₁ ≤ 101.3 :=
    prime_rpow_le_rat (m := 9) (by norm_num) h95 (by norm_num) (by norm_num)
  have hp17 : (17 : ℝ) ^ σ₁ ≤ 164.0 :=
    prime_rpow_le_rat (m := 9) (by norm_num) h95 (by norm_num) (by norm_num)
  have hp19 : (19 : ℝ) ^ σ₁ ≤ 200.6 :=
    prime_rpow_le_rat (m := 9) (by norm_num) h95 (by norm_num) (by norm_num)
  have h2_1 := term_vonMangoldt_ge_of_rpow_le Nat.prime_two (k := 1) (by decide)
    (by norm_num) log_two_bounds.1.le (by norm_num) hp2
  have h2_2 := term_vonMangoldt_ge_of_rpow_le Nat.prime_two (k := 2) (by decide)
    (by norm_num) log_two_bounds.1.le (by norm_num) hp2
  have h2_3 := term_vonMangoldt_ge_of_rpow_le Nat.prime_two (k := 3) (by decide)
    (by norm_num) log_two_bounds.1.le (by norm_num) hp2
  have h2_4 := term_vonMangoldt_ge_of_rpow_le Nat.prime_two (k := 4) (by decide)
    (by norm_num) log_two_bounds.1.le (by norm_num) hp2
  have h3_1 := term_vonMangoldt_ge_of_rpow_le Nat.prime_three (k := 1) (by decide)
    (by norm_num) log_three_bounds.1.le (by norm_num) hp3
  have h3_2 := term_vonMangoldt_ge_of_rpow_le Nat.prime_three (k := 2) (by decide)
    (by norm_num) log_three_bounds.1.le (by norm_num) hp3
  have h5_1 := term_vonMangoldt_ge_of_rpow_le Nat.prime_five (k := 1) (by decide)
    (by norm_num) log_five_lo.le (by norm_num) hp5
  have h7_1 := term_vonMangoldt_ge_of_rpow_le Nat.prime_seven (k := 1) (by decide)
    (by norm_num) log_seven_lo.le (by norm_num) hp7
  have h11_1 := term_vonMangoldt_ge_of_rpow_le (p := 11) (by decide) (k := 1) (by decide)
    (by norm_num) log_eleven_lo.le (by norm_num) hp11
  have h13_1 := term_vonMangoldt_ge_of_rpow_le (p := 13) (by decide) (k := 1) (by decide)
    (by norm_num) log_thirteen_lo.le (by norm_num) hp13
  have h17_1 := term_vonMangoldt_ge_of_rpow_le (p := 17) (by decide) (k := 1) (by decide)
    (by norm_num) log_seventeen_lo.le (by norm_num) hp17
  have h19_1 := term_vonMangoldt_ge_of_rpow_le (p := 19) (by decide) (k := 1) (by decide)
    (by norm_num) log_nineteen_lo.le (by norm_num) hp19
  have hS_eval : ∑ n ∈ S, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ₁ =
      ArithmeticFunction.vonMangoldt (2 ^ 1) / ((2 ^ 1 : ℕ) : ℝ) ^ σ₁ +
      ArithmeticFunction.vonMangoldt (2 ^ 2) / ((2 ^ 2 : ℕ) : ℝ) ^ σ₁ +
      ArithmeticFunction.vonMangoldt (2 ^ 3) / ((2 ^ 3 : ℕ) : ℝ) ^ σ₁ +
      ArithmeticFunction.vonMangoldt (2 ^ 4) / ((2 ^ 4 : ℕ) : ℝ) ^ σ₁ +
      ArithmeticFunction.vonMangoldt (3 ^ 1) / ((3 ^ 1 : ℕ) : ℝ) ^ σ₁ +
      ArithmeticFunction.vonMangoldt (3 ^ 2) / ((3 ^ 2 : ℕ) : ℝ) ^ σ₁ +
      ArithmeticFunction.vonMangoldt (5 ^ 1) / ((5 ^ 1 : ℕ) : ℝ) ^ σ₁ +
      ArithmeticFunction.vonMangoldt (7 ^ 1) / ((7 ^ 1 : ℕ) : ℝ) ^ σ₁ +
      ArithmeticFunction.vonMangoldt (11 ^ 1) / ((11 ^ 1 : ℕ) : ℝ) ^ σ₁ +
      ArithmeticFunction.vonMangoldt (13 ^ 1) / ((13 ^ 1 : ℕ) : ℝ) ^ σ₁ +
      ArithmeticFunction.vonMangoldt (17 ^ 1) / ((17 ^ 1 : ℕ) : ℝ) ^ σ₁ +
      ArithmeticFunction.vonMangoldt (19 ^ 1) / ((19 ^ 1 : ℕ) : ℝ) ^ σ₁ := by
    simp only [S]
    norm_num [Finset.sum_insert, Finset.sum_singleton]
    ring
  have hS_lo : (0.684 : ℝ) ≤ ∑ n ∈ S, ArithmeticFunction.vonMangoldt n / (n : ℝ) ^ σ₁ := by
    rw [hS_eval]
    simp only [pow_one] at h2_1 h3_1 h5_1 h7_1 h11_1 h13_1 h17_1 h19_1
    linarith [show (0.684 : ℝ) ≤
      0.69314718 / 3.49 ^ 1 + 0.69314718 / 3.49 ^ 2 + 0.69314718 / 3.49 ^ 3 +
      0.69314718 / 3.49 ^ 4 + 1.0986122 / 7.23 ^ 1 + 1.0986122 / 7.23 ^ 2 +
      1.609437 / 18.12 ^ 1 + 1.94589 / 33.24 ^ 1 + 2.39787 / 74.91 ^ 1 +
      2.56492 / 101.3 ^ 1 + 2.83319 / 164.0 ^ 1 + 2.94441 / 200.6 ^ 1 by norm_num]
  have hs5 : (1 / 2.2360680 : ℝ) ≤ 1 / Real.sqrt 5 :=
    (one_div_lt_one_div_of_lt (by positivity) sqrt_five_bounds.2).le
  have hneg : (1 / 2.2360680 : ℝ) * 0.684 ≤
      (1 / Real.sqrt 5) * (-(logDeriv riemannZeta (σ₁ : ℂ)).re) :=
    mul_le_mul hs5 (by linarith) (by norm_num) (by positivity)
  linarith [show (0.305 : ℝ) ≤ (1 / 2.2360680 : ℝ) * 0.684 by norm_num]

/-- Sharpened Stechkin bound on `ζ(σ)` at `t = 0` for `1 < σ < 1.15`. -/
theorem zeta_stechkin_m0_115 {σ : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < 1.15) :
    -(logDeriv riemannZeta (σ : ℂ)).re +
      (1 / Real.sqrt 5) * (logDeriv riemannZeta (Real.stechkinSigma₁ σ : ℂ)).re ≤
      1 / (σ - 1) - 0.82 := by
  have hz := riemannZeta_re_logDeriv_neg_upper_phi hσ₁
  have hs1_lo : 1 < Real.stechkinSigma₁ σ := hσ₁.trans (Real.lt_stechkinSigma₁ σ)
  have hs1_hi : Real.stechkinSigma₁ σ < 1.754 := stechkinSigma₁_lt_of_lt_115 (by linarith) hσ₂
  have hz1 := re_logDeriv_riemannZeta_sigma1_115 hs1_lo hs1_hi
  have hshift : (Complex.digamma ((σ / 2 + 1 : ℝ) : ℂ)).re =
      (Complex.digamma ((σ / 2 + 3 : ℝ) : ℂ)).re - 1 / (σ / 2 + 1) - 1 / (σ / 2 + 2) := by
    have hd1 := digamma_add_one_of_re_pos (z := ((σ / 2 + 1 : ℝ) : ℂ)) (by simp; linarith)
    have hd2 := digamma_add_one_of_re_pos (z := ((σ / 2 + 2 : ℝ) : ℂ)) (by simp; linarith)
    have heq1 : ((σ / 2 + 1 : ℝ) : ℂ) + 1 = ((σ / 2 + 2 : ℝ) : ℂ) := by push_cast; ring
    have heq2 : ((σ / 2 + 2 : ℝ) : ℂ) + 1 = ((σ / 2 + 3 : ℝ) : ℂ) := by push_cast; ring
    rw [heq1] at hd1; rw [heq2] at hd2
    have hr1 := congrArg Complex.re hd1
    have hr2 := congrArg Complex.re hd2
    rw [Complex.add_re, ← Complex.ofReal_inv, Complex.ofReal_re, inv_eq_one_div] at hr1 hr2
    linarith
  have hup := (re_digamma_ofReal_bounds (x := σ / 2 + 3) (by linarith)).2
  have hb3 : σ / 2 + 3 ≤ 3.575 := by linarith
  have hlog3 : Real.log (σ / 2 + 3) ≤ 1.27398519 := by
    have hl := Real.log_le_log (by linarith) hb3
    have hu := log_lt_of_lt_two_pow_mul_exp (x := (3.575 : ℝ)) (r := (0.580838 : ℝ))
      (by norm_num) 1 (by norm_num) (by norm_num)
    linarith
  have hi3 : 1 / (2 * (3.575 : ℝ)) ≤ 1 / (2 * (σ / 2 + 3)) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hi1 : 1 / (1.575 : ℝ) ≤ 1 / (σ / 2 + 1) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hi2 : 1 / (2.575 : ℝ) ≤ 1 / (σ / 2 + 2) :=
    one_div_le_one_div_of_le (by linarith) (by linarith)
  have hpi := log_pi_bounds.1
  linarith [show (1 / 2 : ℝ) * (1.27398519 - 1 / (2 * 3.575) - 1 / 1.575 - 1 / 2.575) -
    1.1447298 / 2 - 0.305 ≤ -0.82 by norm_num]

/-! ### Explicit Stechkin Bounds on $\zeta(\sigma + imt)$ ($m \in \{2, 4\}$) -/

private lemma zeta_stechkin_identity {σ : ℝ} (hσ : 1 < σ) (m : ℕ) (t : ℝ) :
    -(logDeriv riemannZeta ((σ : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I)).re -
      (1 / Real.sqrt 5) *
        (-(logDeriv riemannZeta
          ((Real.stechkinSigma₁ σ : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I)).re) =
      (σ - 1) / ((σ - 1) ^ 2 + ((m : ℝ) * t) ^ 2) -
        (1 / Real.sqrt 5) *
          ((Real.stechkinSigma₁ σ - 1) /
            ((Real.stechkinSigma₁ σ - 1) ^ 2 + ((m : ℝ) * t) ^ 2)) -
        Real.stechkinKappa * Real.log Real.pi / 2 +
        (1 / 2 : ℝ) *
          ((Complex.digamma (((σ / 2 + 1 : ℝ) : ℂ) +
              (((m : ℝ) * t / 2 : ℝ) : ℂ) * Complex.I)).re -
            (1 / Real.sqrt 5) *
              (Complex.digamma (((Real.stechkinSigma₁ σ / 2 + 1 : ℝ) : ℂ) +
                (((m : ℝ) * t / 2 : ℝ) : ℂ) * Complex.I)).re) -
        ((∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
            (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
              ((((σ : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I - (ρ : ℂ))⁻¹).re)) -
          (1 / Real.sqrt 5) *
            ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
              (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
                ((((Real.stechkinSigma₁ σ : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I -
                  (ρ : ℂ))⁻¹).re)) := by
  have hre_s : 1 < ((σ : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I).re := by simp [hσ]
  have hre_s₁ : 1 < ((Real.stechkinSigma₁ σ : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I).re := by
    simpa using hσ.trans (Real.lt_stechkinSigma₁ σ)
  have h0 := Nat.ExplicitPrimeAbundancy.neg_re_logDeriv_riemannZeta_eq hre_s
  have h1 := Nat.ExplicitPrimeAbundancy.neg_re_logDeriv_riemannZeta_eq hre_s₁
  have hpole : ∀ u : ℝ, ((((u : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I - 1)⁻¹).re) =
      (u - 1) / ((u - 1) ^ 2 + ((m : ℝ) * t) ^ 2) := fun u ↦ by
    have heq : (u : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I - 1 =
        ((u - 1 : ℝ) : ℂ) + (((m : ℝ) * t : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq, re_inv_add_im_eq]
  have hdig : ∀ u : ℝ, 0 < u →
      (((u : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I)⁻¹).re +
        (Complex.digamma (((u : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I) / 2)).re / 2 =
        (1 / 2 : ℝ) * (Complex.digamma (((u / 2 + 1 : ℝ) : ℂ) +
          (((m : ℝ) * t / 2 : ℝ) : ℂ) * Complex.I)).re := fun u hu ↦ by
    have hz : 0 < (((u : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I) / 2).re := by simp [hu]
    have hd := digamma_add_one_of_re_pos hz
    have heq : ((u : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I) / 2 + 1 =
        ((u / 2 + 1 : ℝ) : ℂ) + (((m : ℝ) * t / 2 : ℝ) : ℂ) * Complex.I := by push_cast; ring
    rw [heq] at hd
    have hr := congrArg Complex.re hd
    have hinv : ((((u : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I) / 2)⁻¹).re =
        2 * (((u : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I)⁻¹).re := by
      have h2 : (((u : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I) / 2)⁻¹ =
          (2 : ℂ) * ((u : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I)⁻¹ := by field_simp
      rw [h2, ← Complex.ofReal_ofNat, Complex.re_ofReal_mul]
    rw [Complex.add_re, hinv] at hr
    linarith
  have hre0 := hdig σ (by linarith)
  have hre1 := hdig (Real.stechkinSigma₁ σ) (by linarith [Real.lt_stechkinSigma₁ σ])
  rw [h0, h1, hpole σ, hpole (Real.stechkinSigma₁ σ), Real.stechkinKappa_def]
  linear_combination hre0 - (1 / Real.sqrt 5) * hre1

private noncomputable def zetaZeroEquiv :
    Nat.ExplicitPrimeAbundancy.zetaZeroSupport ≃
      Nat.ExplicitPrimeAbundancy.zetaZeroSupport where
  toFun ρ := ⟨1 - starRingEnd ℂ (ρ : ℂ), by
    rw [Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff,
      ← Nat.ExplicitPrimeAbundancy.zetaZeroMult_pos_iff,
      Nat.ExplicitPrimeAbundancy.zetaZeroMult_one_sub,
      Nat.ExplicitPrimeAbundancy.zetaZeroMult_conj,
      Nat.ExplicitPrimeAbundancy.zetaZeroMult_pos_iff]
    exact Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mp ρ.2⟩
  invFun ρ := ⟨1 - starRingEnd ℂ (ρ : ℂ), by
    rw [Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff,
      ← Nat.ExplicitPrimeAbundancy.zetaZeroMult_pos_iff,
      Nat.ExplicitPrimeAbundancy.zetaZeroMult_one_sub,
      Nat.ExplicitPrimeAbundancy.zetaZeroMult_conj,
      Nat.ExplicitPrimeAbundancy.zetaZeroMult_pos_iff]
    exact Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mp ρ.2⟩
  left_inv ρ := by ext; simp
  right_inv ρ := by ext; simp

private lemma summable_zetaZero_refl_inv_sub {w : ℂ} (hw : 1 < w.re) :
    Summable (fun ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport ↦
      (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
        ((w - 1 + starRingEnd ℂ (ρ : ℂ))⁻¹).re) := by
  have ha := Nat.ExplicitPrimeAbundancy.summable_zetaZeroMult_mul_re_inv_sub hw
  refine (ha.comp_injective zetaZeroEquiv.injective).congr fun ρ ↦ ?_
  dsimp only [Function.comp_apply, zetaZeroEquiv]
  change (Nat.ExplicitPrimeAbundancy.zetaZeroMult (1 - starRingEnd ℂ (ρ : ℂ)) : ℝ) *
      ((w - (1 - starRingEnd ℂ (ρ : ℂ)))⁻¹).re =
    (Nat.ExplicitPrimeAbundancy.zetaZeroMult (ρ : ℂ) : ℝ) *
      ((w - 1 + starRingEnd ℂ (ρ : ℂ))⁻¹).re
  rw [Nat.ExplicitPrimeAbundancy.zetaZeroMult_one_sub, Nat.ExplicitPrimeAbundancy.zetaZeroMult_conj]
  have hsub : w - (1 - starRingEnd ℂ (ρ : ℂ)) = w - 1 + starRingEnd ℂ (ρ : ℂ) := by ring
  rw [hsub]

private lemma summable_zetaZero_stechkinKernel {w : ℂ} (hw : 1 < w.re) :
    Summable (fun ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport ↦
      (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) * Complex.stechkinKernel w (ρ : ℂ)) := by
  have ha := Nat.ExplicitPrimeAbundancy.summable_zetaZeroMult_mul_re_inv_sub hw
  have hb := summable_zetaZero_refl_inv_sub hw
  refine (ha.add hb).congr fun ρ ↦ ?_
  rw [Complex.stechkinKernel_def, Complex.add_re, mul_add]

private lemma tsum_zetaZero_re_inv_sub_eq_half_kernel {w : ℂ} (hw : 1 < w.re) :
    ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) * ((w - (ρ : ℂ))⁻¹).re =
      (1 / 2 : ℝ) * ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) * Complex.stechkinKernel w (ρ : ℂ) := by
  have ha := Nat.ExplicitPrimeAbundancy.summable_zetaZeroMult_mul_re_inv_sub hw
  have hb := summable_zetaZero_refl_inv_sub hw
  have hrefl : ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
          ((w - 1 + starRingEnd ℂ (ρ : ℂ))⁻¹).re =
      ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) * ((w - (ρ : ℂ))⁻¹).re := by
    rw [← zetaZeroEquiv.tsum_eq (fun ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport ↦
      (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) * ((w - (ρ : ℂ))⁻¹).re)]
    refine tsum_congr fun ρ ↦ ?_
    dsimp only [zetaZeroEquiv]
    change (Nat.ExplicitPrimeAbundancy.zetaZeroMult (ρ : ℂ) : ℝ) *
        ((w - 1 + starRingEnd ℂ (ρ : ℂ))⁻¹).re =
      (Nat.ExplicitPrimeAbundancy.zetaZeroMult (1 - starRingEnd ℂ (ρ : ℂ)) : ℝ) *
        ((w - (1 - starRingEnd ℂ (ρ : ℂ)))⁻¹).re
    rw [Nat.ExplicitPrimeAbundancy.zetaZeroMult_one_sub,
      Nat.ExplicitPrimeAbundancy.zetaZeroMult_conj]
    have hsub : w - (1 - starRingEnd ℂ (ρ : ℂ)) = w - 1 + starRingEnd ℂ (ρ : ℂ) := by ring
    rw [hsub]
  have hcongr : ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) * Complex.stechkinKernel w (ρ : ℂ) =
      ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
        ((Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) * ((w - (ρ : ℂ))⁻¹).re +
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
            ((w - 1 + starRingEnd ℂ (ρ : ℂ))⁻¹).re) :=
    tsum_congr fun ρ ↦ by rw [Complex.stechkinKernel_def, Complex.add_re, mul_add]
  rw [hcongr, ha.tsum_add hb, hrefl]
  ring

private lemma zeta_zeros_stechkin_nonneg {σ : ℝ} (hσ : 1 < σ) (m : ℕ) (t : ℝ) :
    0 ≤ (∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
          ((((σ : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I - (ρ : ℂ))⁻¹).re)) -
      (1 / Real.sqrt 5) *
        ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
          (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
            ((((Real.stechkinSigma₁ σ : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I -
              (ρ : ℂ))⁻¹).re) := by
  have hcast : ∀ u : ℝ,
      (u : ℂ) + (m : ℂ) * (t : ℂ) * Complex.I =
        (u : ℂ) + (((m : ℝ) * t : ℝ) : ℂ) * Complex.I := fun u ↦ by push_cast; ring
  rw [hcast σ, hcast (Real.stechkinSigma₁ σ)]
  set y : ℝ := (m : ℝ) * t
  set s : ℂ := (σ : ℂ) + (y : ℂ) * Complex.I
  set s₁ : ℂ := (Real.stechkinSigma₁ σ : ℂ) + (y : ℂ) * Complex.I
  have hs : 1 < s.re := by simp [s, hσ]
  have hs₁ : 1 < s₁.re := by
    have hre1 : s₁.re = Real.stechkinSigma₁ σ := by simp [s₁]
    rw [hre1]; exact hσ.trans (Real.lt_stechkinSigma₁ σ)
  rw [tsum_zetaZero_re_inv_sub_eq_half_kernel hs, tsum_zetaZero_re_inv_sub_eq_half_kernel hs₁]
  have hka := summable_zetaZero_stechkinKernel hs
  have hkb := (summable_zetaZero_stechkinKernel hs₁).mul_left (1 / Real.sqrt 5)
  have hts :
      (∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) * Complex.stechkinKernel s (ρ : ℂ)) -
      (1 / Real.sqrt 5) * (∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) * Complex.stechkinKernel s₁ (ρ : ℂ)) =
      ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
        (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
          (Complex.stechkinKernel s (ρ : ℂ) -
            (1 / Real.sqrt 5) * Complex.stechkinKernel s₁ (ρ : ℂ)) := by
    rw [← tsum_mul_left, ← hka.tsum_sub hkb]
    exact tsum_congr fun ρ ↦ by ring
  have hpos : 0 ≤ ∑' ρ : Nat.ExplicitPrimeAbundancy.zetaZeroSupport,
      (Nat.ExplicitPrimeAbundancy.zetaZeroMult ρ : ℝ) *
        (Complex.stechkinKernel s (ρ : ℂ) -
          (1 / Real.sqrt 5) * Complex.stechkinKernel s₁ (ρ : ℂ)) := by
    refine tsum_nonneg fun ρ ↦ mul_nonneg (Nat.cast_nonneg _) ?_
    have hmem := Nat.ExplicitPrimeAbundancy.mem_zetaZeroSupport_iff.mp ρ.2
    have hstrip := Nat.ExplicitPrimeAbundancy.re_pos_and_lt_one_of_zetaEntireCompletion_eq_zero
      hmem
    exact stechkin_lemma_a hσ hstrip.1.le hstrip.2.le
  rw [mul_left_comm (1 / Real.sqrt 5) (1 / 2 : ℝ), ← mul_sub, hts]
  exact mul_nonneg (by norm_num) hpos

private lemma stechkinKappa_mul_log_pi_half_ge :
    (0.55278640 : ℝ) * 1.1447298 / 2 ≤ Real.stechkinKappa * Real.log Real.pi / 2 := by
  have hk := mul_le_mul stechkinKappa_bounds.1.le log_pi_bounds.1.le (by norm_num)
    Real.stechkinKappa_pos.le
  linarith

/-- Stechkin bound on `ζ(σ + 2it)` for `1 < σ < 1.15` and `|t| < 1`. -/
theorem zeta_stechkin_m2_lt {σ t : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < 1.15) (ht : |t| < 1) :
    -(logDeriv riemannZeta ((σ : ℂ) + (2 : ℂ) * (t : ℂ) * Complex.I)).re -
      (1 / Real.sqrt 5) *
        (-(logDeriv riemannZeta
          ((Real.stechkinSigma₁ σ : ℂ) + (2 : ℂ) * (t : ℂ) * Complex.I)).re) ≤
      (σ - 1) / ((σ - 1) ^ 2 + 4 * t ^ 2) - 0.219 := by
  have hid := zeta_stechkin_identity hσ₁ 2 t
  have hz := zeta_zeros_stechkin_nonneg hσ₁ 2 t
  have hs1_lo : Real.goldenRatio < Real.stechkinSigma₁ σ := Real.goldenRatio_lt_stechkinSigma₁ hσ₁
  have hs1_hi : Real.stechkinSigma₁ σ < 1.754 := stechkinSigma₁_lt_of_lt_115 (by linarith) hσ₂
  have ht_sq : t ^ 2 ≤ 1 ^ 2 := by nlinarith [sq_abs t, abs_nonneg t]
  have hlog : Real.log ((1.575 + 2 : ℝ) ^ 2 + 1 ^ 2) ≤ 2.62328357 := by
    have hu := log_lt_of_lt_two_pow_mul_exp (x := ((1.575 + 2 : ℝ) ^ 2 + 1 ^ 2))
      (r := (0.543842 : ℝ)) (by positivity) 3 (by norm_num) (by norm_num)
    linarith
  have hhd := half_digamma_shift_twice_small (u₁ := σ / 2 + 1)
    (u₂ := Real.stechkinSigma₁ σ / 2 + 1) (a₁ := 1.5) (b₁ := 1.575) (a₂ := 1.8090169)
    (b₂ := 1.877) (M := 1) (y := (2 : ℕ) * t / 2) (L := 2.62328357)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by linarith [goldenRatio_bounds.1])
    (by linarith) (by linarith [sqrt_five_bounds.1]) (by linarith [sqrt_five_bounds.1])
    (by have : ((2 : ℕ) : ℝ) * t / 2 = t := by norm_num
        rw [this]; exact ht_sq)
    hlog (by norm_num)
  have harg_m : ((2 : ℝ) * t) ^ 2 = 4 * t ^ 2 := by ring
  have hpole_s1 : (1.6180339 - 1 : ℝ) / (2.2360680 * (0.754 ^ 2 + 4)) ≤
      (1 / Real.sqrt 5) *
        ((Real.stechkinSigma₁ σ - 1) / ((Real.stechkinSigma₁ σ - 1) ^ 2 + 4 * t ^ 2)) := by
    have hnum : 1.6180339 - 1 ≤ Real.stechkinSigma₁ σ - 1 := by linarith [goldenRatio_bounds.1]
    have hden : (Real.stechkinSigma₁ σ - 1) ^ 2 + 4 * t ^ 2 ≤ 0.754 ^ 2 + 4 := by
      have hs1p : 0 ≤ Real.stechkinSigma₁ σ - 1 := by linarith [goldenRatio_bounds.1]
      nlinarith
    have h1 : (1.6180339 - 1 : ℝ) / (0.754 ^ 2 + 4) ≤
        (Real.stechkinSigma₁ σ - 1) / (0.754 ^ 2 + 4) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    have hpos_d : 0 < (Real.stechkinSigma₁ σ - 1) ^ 2 + 4 * t ^ 2 := by
      have hs1p : 0 < Real.stechkinSigma₁ σ - 1 := by linarith [goldenRatio_bounds.1]
      positivity
    have h2 : (Real.stechkinSigma₁ σ - 1) / (0.754 ^ 2 + 4) ≤
        (Real.stechkinSigma₁ σ - 1) / ((Real.stechkinSigma₁ σ - 1) ^ 2 + 4 * t ^ 2) :=
      div_le_div_of_nonneg_left (by linarith) hpos_d hden
    have hs5 : 1 / 2.2360680 ≤ 1 / Real.sqrt 5 :=
      (one_div_lt_one_div_of_lt (by positivity) sqrt_five_bounds.2).le
    have := mul_le_mul hs5 (h1.trans h2) (by positivity) (by positivity)
    linarith
  have hkap := stechkinKappa_mul_log_pi_half_ge
  push_cast at hid hhd
  rw [harg_m] at hid
  linarith [show -(1.6180339 - 1 : ℝ) / (2.2360680 * (0.754 ^ 2 + 4)) -
    0.55278640 * 1.1447298 / 2 +
    (1 / 2 : ℝ) *
      (-1.5 / (1.575 ^ 2 + 1 ^ 2) + (1 / 2.2360679) * (1.877 / (1.8090169 ^ 2 + 1 ^ 2))) +
    (1 / 2 : ℝ) * (-(1.5 + 1) / ((1.575 + 1) ^ 2 + 1 ^ 2) +
      (1 / 2.2360679) * ((1.877 + 1) / ((1.8090169 + 1) ^ 2 + 1 ^ 2))) +
    (1 / 2 : ℝ) *
      (0.55278641 * ((1 / 2) * 2.62328357 - (1.575 + 2) / (2 * ((1.575 + 2) ^ 2 + 1 ^ 2))) +
      1 / (1.4142135 * (1.5 + 2) ^ 2) +
      1 / (2.2360679 * 1.4142135 * (1.8090169 + 2) ^ 2)) ≤ -0.219 by norm_num]

/-- Stechkin bound on `ζ(σ + 2it)` for `1 < σ < 1.15` and `|t| ≥ 1`. -/
theorem zeta_stechkin_m2_ge {σ t : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < 1.15) (ht : 1 ≤ |t|) :
    -(logDeriv riemannZeta ((σ : ℂ) + (2 : ℂ) * (t : ℂ) * Complex.I)).re -
      (1 / Real.sqrt 5) *
        (-(logDeriv riemannZeta
          ((Real.stechkinSigma₁ σ : ℂ) + (2 : ℂ) * (t : ℂ) * Complex.I)).re) ≤
      (Real.stechkinKappa / 2) * Real.log |t| + 0.069 := by
  have hid := zeta_stechkin_identity hσ₁ 2 t
  have hz := zeta_zeros_stechkin_nonneg hσ₁ 2 t
  have hs1_lo : Real.goldenRatio < Real.stechkinSigma₁ σ := Real.goldenRatio_lt_stechkinSigma₁ hσ₁
  have hlog : Real.log (((1.575 : ℝ) + 1) ^ 2 + ((2 : ℝ) / 2) ^ 2) ≤ 2.03218938 := by
    have hu := log_lt_of_lt_two_pow_mul_exp (x := (((1.575 : ℝ) + 1) ^ 2 + ((2 : ℝ) / 2) ^ 2))
      (r := (0.645895 : ℝ)) (by positivity) 2 (by norm_num) (by norm_num)
    linarith
  have hhd := half_digamma_shift_once_large (u₁ := σ / 2 + 1)
    (u₂ := Real.stechkinSigma₁ σ / 2 + 1) (a₁ := 1.5) (b₁ := 1.575) (a₂ := 1.8090169)
    (m := 2) (t := t) (L := 2.03218938) (by norm_num) (by linarith) (by linarith) (by norm_num)
    (by linarith [goldenRatio_bounds.1])
    (by have := sqrt_five_bounds.1; nlinarith [stechkinSigma₁_lt_of_lt_115 (by linarith) hσ₂])
    (by norm_num) ht hlog (by norm_num)
  have hpole1 : (σ - 1) / ((σ - 1) ^ 2 + ((2 : ℝ) * t) ^ 2) ≤ 0.0375 := by
    have ht2 : 1 ≤ t ^ 2 := by nlinarith [sq_abs t]
    have hd : (4 : ℝ) ≤ (σ - 1) ^ 2 + ((2 : ℝ) * t) ^ 2 := by nlinarith [sq_nonneg (σ - 1)]
    exact (div_le_div_of_nonneg_left (by linarith) (by norm_num) hd).trans
      ((div_le_div_of_nonneg_right (by linarith : σ - 1 ≤ 0.15) (by norm_num)).trans
        (by norm_num))
  have hpole2 : 0 ≤ (1 / Real.sqrt 5) *
      ((Real.stechkinSigma₁ σ - 1) /
        ((Real.stechkinSigma₁ σ - 1) ^ 2 + ((2 : ℝ) * t) ^ 2)) := by
    have : 0 ≤ Real.stechkinSigma₁ σ - 1 := by linarith [goldenRatio_bounds.1]
    positivity
  have hkap := stechkinKappa_mul_log_pi_half_ge
  push_cast at hid hhd
  linarith [show (0.0375 : ℝ) - 0.55278640 * 1.1447298 / 2 +
    (1 / 2 : ℝ) * ((0.55278641 / 2) * 2.03218938 +
      1 / (1.4142135 * ((1.5 + 1) ^ 2 + ((2 : ℝ) / 2) ^ 2)) +
      1 / (2.2360679 * 1.4142135 * ((1.8090169 + 1) ^ 2 + ((2 : ℝ) / 2) ^ 2))) ≤ 0.069 by
    norm_num]

/-- Stechkin bound on `ζ(σ + 4it)` for `1 < σ < 1.15` and `|t| < 1`. -/
theorem zeta_stechkin_m4_lt {σ t : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < 1.15) (ht : |t| < 1) :
    -(logDeriv riemannZeta ((σ : ℂ) + (4 : ℂ) * (t : ℂ) * Complex.I)).re -
      (1 / Real.sqrt 5) *
        (-(logDeriv riemannZeta
          ((Real.stechkinSigma₁ σ : ℂ) + (4 : ℂ) * (t : ℂ) * Complex.I)).re) ≤
      (σ - 1) / ((σ - 1) ^ 2 + 16 * t ^ 2) - 0.054 := by
  have hid := zeta_stechkin_identity hσ₁ 4 t
  have hz := zeta_zeros_stechkin_nonneg hσ₁ 4 t
  have hs1_lo : Real.goldenRatio < Real.stechkinSigma₁ σ := Real.goldenRatio_lt_stechkinSigma₁ hσ₁
  have hs1_hi : Real.stechkinSigma₁ σ < 1.754 := stechkinSigma₁_lt_of_lt_115 (by linarith) hσ₂
  have ht_sq : t ^ 2 ≤ 1 := by nlinarith [sq_abs t, abs_nonneg t]
  have hlog : Real.log ((1.575 + 2 : ℝ) ^ 2 + 2 ^ 2) ≤ 2.82024476 := by
    have hu := log_lt_of_lt_two_pow_mul_exp (x := ((1.575 + 2 : ℝ) ^ 2 + 2 ^ 2))
      (r := (0.047656 : ℝ)) (by positivity) 4 (by norm_num) (by norm_num)
    linarith
  have hhd := half_digamma_shift_twice_small (u₁ := σ / 2 + 1)
    (u₂ := Real.stechkinSigma₁ σ / 2 + 1) (a₁ := 1.5) (b₁ := 1.575) (a₂ := 1.8090169)
    (b₂ := 1.877) (M := 2) (y := (4 : ℕ) * t / 2) (L := 2.82024476)
    (by norm_num) (by linarith) (by linarith) (by norm_num) (by linarith [goldenRatio_bounds.1])
    (by linarith) (by linarith [sqrt_five_bounds.1]) (by linarith [sqrt_five_bounds.1])
    (by have : (((4 : ℕ) : ℝ) * t / 2) ^ 2 = 4 * t ^ 2 := by ring
        rw [this]; linarith)
    hlog (by norm_num)
  have harg_m : ((4 : ℝ) * t) ^ 2 = 16 * t ^ 2 := by ring
  have hpole_s1 : (1.6180339 - 1 : ℝ) / (2.2360680 * (0.754 ^ 2 + 16)) ≤
      (1 / Real.sqrt 5) *
        ((Real.stechkinSigma₁ σ - 1) / ((Real.stechkinSigma₁ σ - 1) ^ 2 + 16 * t ^ 2)) := by
    have hnum : 1.6180339 - 1 ≤ Real.stechkinSigma₁ σ - 1 := by linarith [goldenRatio_bounds.1]
    have hden : (Real.stechkinSigma₁ σ - 1) ^ 2 + 16 * t ^ 2 ≤ 0.754 ^ 2 + 16 := by
      have hs1p : 0 ≤ Real.stechkinSigma₁ σ - 1 := by linarith [goldenRatio_bounds.1]
      nlinarith
    have h1 : (1.6180339 - 1 : ℝ) / (0.754 ^ 2 + 16) ≤
        (Real.stechkinSigma₁ σ - 1) / (0.754 ^ 2 + 16) :=
      div_le_div_of_nonneg_right hnum (by positivity)
    have hpos_d : 0 < (Real.stechkinSigma₁ σ - 1) ^ 2 + 16 * t ^ 2 := by
      have hs1p : 0 < Real.stechkinSigma₁ σ - 1 := by linarith [goldenRatio_bounds.1]
      positivity
    have h2 : (Real.stechkinSigma₁ σ - 1) / (0.754 ^ 2 + 16) ≤
        (Real.stechkinSigma₁ σ - 1) / ((Real.stechkinSigma₁ σ - 1) ^ 2 + 16 * t ^ 2) :=
      div_le_div_of_nonneg_left (by linarith) hpos_d hden
    have hs5 : 1 / 2.2360680 ≤ 1 / Real.sqrt 5 :=
      (one_div_lt_one_div_of_lt (by positivity) sqrt_five_bounds.2).le
    have := mul_le_mul hs5 (h1.trans h2) (by positivity) (by positivity)
    linarith
  have hkap := stechkinKappa_mul_log_pi_half_ge
  push_cast at hid hhd
  rw [harg_m] at hid
  linarith [show -(1.6180339 - 1 : ℝ) / (2.2360680 * (0.754 ^ 2 + 16)) -
    0.55278640 * 1.1447298 / 2 +
    (1 / 2 : ℝ) *
      (-1.5 / (1.575 ^ 2 + 2 ^ 2) + (1 / 2.2360679) * (1.877 / (1.8090169 ^ 2 + 2 ^ 2))) +
    (1 / 2 : ℝ) * (-(1.5 + 1) / ((1.575 + 1) ^ 2 + 2 ^ 2) +
      (1 / 2.2360679) * ((1.877 + 1) / ((1.8090169 + 1) ^ 2 + 2 ^ 2))) +
    (1 / 2 : ℝ) *
      (0.55278641 * ((1 / 2) * 2.82024476 - (1.575 + 2) / (2 * ((1.575 + 2) ^ 2 + 2 ^ 2))) +
      1 / (1.4142135 * (1.5 + 2) ^ 2) +
      1 / (2.2360679 * 1.4142135 * (1.8090169 + 2) ^ 2)) ≤ -0.054 by norm_num]

/-- Stechkin bound on `ζ(σ + 4it)` for `1 < σ < 1.15` and `|t| ≥ 1`. -/
theorem zeta_stechkin_m4_ge {σ t : ℝ} (hσ₁ : 1 < σ) (hσ₂ : σ < 1.15) (ht : 1 ≤ |t|) :
    -(logDeriv riemannZeta ((σ : ℂ) + (4 : ℂ) * (t : ℂ) * Complex.I)).re -
      (1 / Real.sqrt 5) *
        (-(logDeriv riemannZeta
          ((Real.stechkinSigma₁ σ : ℂ) + (4 : ℂ) * (t : ℂ) * Complex.I)).re) ≤
      (Real.stechkinKappa / 2) * Real.log |t| + 0.068 := by
  have hid := zeta_stechkin_identity hσ₁ 4 t
  have hz := zeta_zeros_stechkin_nonneg hσ₁ 4 t
  have hs1_lo : Real.goldenRatio < Real.stechkinSigma₁ σ := Real.goldenRatio_lt_stechkinSigma₁ hσ₁
  have hlog : Real.log (((1.575 : ℝ) + 1) ^ 2 + ((4 : ℝ) / 2) ^ 2) ≤ 2.36375857 := by
    have hu := log_lt_of_lt_two_pow_mul_exp (x := (((1.575 : ℝ) + 1) ^ 2 + ((4 : ℝ) / 2) ^ 2))
      (r := (0.284317 : ℝ)) (by positivity) 3 (by norm_num) (by norm_num)
    linarith
  have hhd := half_digamma_shift_once_large (u₁ := σ / 2 + 1)
    (u₂ := Real.stechkinSigma₁ σ / 2 + 1) (a₁ := 1.5) (b₁ := 1.575) (a₂ := 1.8090169)
    (m := 4) (t := t) (L := 2.36375857) (by norm_num) (by linarith) (by linarith) (by norm_num)
    (by linarith [goldenRatio_bounds.1])
    (by have := sqrt_five_bounds.1; nlinarith [stechkinSigma₁_lt_of_lt_115 (by linarith) hσ₂])
    (by norm_num) ht hlog (by norm_num)
  have hpole1 : (σ - 1) / ((σ - 1) ^ 2 + ((4 : ℝ) * t) ^ 2) ≤ 0.009375 := by
    have ht2 : 1 ≤ t ^ 2 := by nlinarith [sq_abs t]
    have hd : (16 : ℝ) ≤ (σ - 1) ^ 2 + ((4 : ℝ) * t) ^ 2 := by nlinarith [sq_nonneg (σ - 1)]
    exact (div_le_div_of_nonneg_left (by linarith) (by norm_num) hd).trans
      ((div_le_div_of_nonneg_right (by linarith : σ - 1 ≤ 0.15) (by norm_num)).trans
        (by norm_num))
  have hpole2 : 0 ≤ (1 / Real.sqrt 5) *
      ((Real.stechkinSigma₁ σ - 1) /
        ((Real.stechkinSigma₁ σ - 1) ^ 2 + ((4 : ℝ) * t) ^ 2)) := by
    have : 0 ≤ Real.stechkinSigma₁ σ - 1 := by linarith [goldenRatio_bounds.1]
    positivity
  have hkap := stechkinKappa_mul_log_pi_half_ge
  push_cast at hid hhd
  linarith [show (0.009375 : ℝ) - 0.55278640 * 1.1447298 / 2 +
    (1 / 2 : ℝ) * ((0.55278641 / 2) * 2.36375857 +
      1 / (1.4142135 * ((1.5 + 1) ^ 2 + ((4 : ℝ) / 2) ^ 2)) +
      1 / (2.2360679 * 1.4142135 * ((1.8090169 + 1) ^ 2 + ((4 : ℝ) / 2) ^ 2))) ≤ 0.068 by
    norm_num]

end Papers.arxiv_2509_20873
