module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, Florian Luca, "The
   Discriminant of the Characteristic Polynomial of the $k$th Fibonacci sequence is not a member
   of the $k$th Lucas sequence", arXiv:2504.02514, https://arxiv.org/abs/2504.02514. Original
   paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Diophantine.KGeneralizedFibonacci.TwoAdic
public import Papers.arxiv_2504_02514.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.Data.Nat.Multiplicity

/-!
# Section 6.5 Bounds: Quadratic Factorization and $2$-Adic Proximity

This module formalizes the algebraic, analytic, and $2$-adic valuation prerequisites of
Section 6.5 of Batte and Luca (`arXiv:2504.02514v1`) for solutions $(k, n)$ to
$L_n^{(k)} = \lvert\mathrm{Disc}(g_k)\rvert$ with $200 < k < 7 \cdot 10^{16}$ and
$3 \le n \bmod (k + 1) \le k$.

## Main declarations

- `Papers.arxiv_2504_02514.quadCongPoly`,
  `Papers.arxiv_2504_02514.quadCongPoly_def`,
  `Papers.arxiv_2504_02514.mul_kGenLucasCongFactor_eq_quad`,
  `Papers.arxiv_2504_02514.quadCongPoly_ne_zero`: reduced quadratic polynomial factor
  $3 r^2 + (10 m - 3) r + 8 m (m - 1)$ of $L(m, r)$ and its nonvanishing for $m \ge 8$.
- `Papers.arxiv_2504_02514.lemma_r_ge_three_of_bounds`: exact $2$-adic relation
  $r = k - (a - 1)$ with $k$ odd, $1 \le a$, $a - 1 \le 233$, and $a < 6 \log k + 2$.
- `Papers.arxiv_2504_02514.abs_k_sub_two_pow_lt_300`: power-of-two proximity
  $\lvert k - 2^m \rvert < 300$ with $8 \le m \le 55$.
- `Papers.arxiv_2504_02514.main_congruence_mod_two_pow`,
  `Papers.arxiv_2504_02514.padicValInt_kGenLucasCongFactor_sum_eq`,
  `Papers.arxiv_2504_02514.delta_and_d_bounds`: cleared-denominator congruence modulo $2^M$,
  $2$-adic valuation shift identities, and refined $(\delta, d)$ inequalities.

## Source correspondence

Formalizes the analytic and $2$-adic setup of Section 6.5 of Batte and Luca (`arXiv:2504.02514v1`,
`main.tex`, lines 587--721):
- Factorization and $2$-adic valuation bound for $L(m, r)$ (lines 591--655):
  `quadCongPoly`, `quadCongPoly_def`, `mul_kGenLucasCongFactor_eq_quad`, `quadCongPoly_ne_zero`,
  `lemma_r_ge_three_of_bounds`.
- Power-of-two proximity (lines 657--718): `abs_k_sub_two_pow_lt_300`.
- Congruence and $(\delta, d)$ bounds (lines 718--721): `main_congruence_mod_two_pow`,
  `delta_and_d_bounds`.

## Formalization Notes

In `main.tex` lines 674 and 720, the lower bound $m \ge 9$ is stated for $k > 200$, whereas for
$201 \le k \le 255$ one has $\log_2 k < 8$ so $m = 8$ is not excluded by $k > 200$ alone.
Accordingly, `abs_k_sub_two_pow_lt_300` proves the sharp bound $8 \le m \le 55$.
-/

public section

namespace Papers.arxiv_2504_02514

open PaperLib

/-! ### Quadratic Factorization of `Int.kGenLucasCongFactor` -/

/-- The reduced quadratic polynomial factor
$Q(m, r) = 3 r^2 + (10 m - 3) r + 8 m (m - 1)$ obtained by canceling $(r + 1)$ from the cubic
factor of $m (m - 1) (r + 1) L(m, r)$. -/
@[expose]
def quadCongPoly (m : ℕ) (r : ℤ) : ℤ :=
  3 * r ^ 2 + (10 * (m : ℤ) - 3) * r + 8 * (m : ℤ) * ((m : ℤ) - 1)

/-- Definitional unfolding lemma for `quadCongPoly`. -/
theorem quadCongPoly_def (m : ℕ) (r : ℤ) :
    quadCongPoly m r = 3 * r ^ 2 + (10 * (m : ℤ) - 3) * r + 8 * (m : ℤ) * ((m : ℤ) - 1) := by
  rfl

/-- Reduced polynomial-binomial factorization of `Int.kGenLucasCongFactor m r` after canceling
`(r : ℤ) + 1`:
`m * (m - 1) * L(m, r) = C(m + r - 2, m - 2) * quadCongPoly m r` for all `2 ≤ m`. -/
theorem mul_kGenLucasCongFactor_eq_quad {m r : ℕ} (hm : 2 ≤ m) :
    (m : ℤ) * ((m : ℤ) - 1) * Int.kGenLucasCongFactor m r =
      ((m + r - 2).choose (m - 2) : ℤ) * quadCongPoly m (r : ℤ) := by
  have hmul := Int.mul_kGenLucasCongFactor_eq (r := r) hm
  have hfac :
      3 * (r : ℤ) ^ 3 + 10 * (m : ℤ) * (r : ℤ) ^ 2 + 8 * (m : ℤ) ^ 2 * (r : ℤ) +
          2 * (m : ℤ) * (r : ℤ) - 3 * (r : ℤ) + 8 * (m : ℤ) ^ 2 - 8 * (m : ℤ) =
        ((r : ℤ) + 1) * quadCongPoly m (r : ℤ) := by
    rw [quadCongPoly_def]; ring
  apply mul_left_cancel₀ (by omega : (r : ℤ) + 1 ≠ 0)
  calc
    ((r : ℤ) + 1) * ((m : ℤ) * ((m : ℤ) - 1) * Int.kGenLucasCongFactor m r)
        = (m : ℤ) * ((m : ℤ) - 1) * ((r : ℤ) + 1) * Int.kGenLucasCongFactor m r := by ring
    _ = ((m + r - 2).choose (m - 2) : ℤ) * (((r : ℤ) + 1) * quadCongPoly m (r : ℤ)) := by
          rw [hmul, hfac]
    _ = ((r : ℤ) + 1) * (((m + r - 2).choose (m - 2) : ℤ) * quadCongPoly m (r : ℤ)) := by ring

private lemma not_sq_of_between {n s : ℤ} (h1 : s ^ 2 < n) (h2 : n < (s + 1) ^ 2) :
    ∀ x : ℤ, x ^ 2 ≠ n := by
  intro x hx
  rcases (by omega : |x| ≤ s ∨ s + 1 ≤ |x|) with h | h
  · have hsq : x ^ 2 ≤ s ^ 2 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
    omega
  · have hsq : (s + 1) ^ 2 ≤ x ^ 2 := by rw [← sq_abs x]; nlinarith [abs_nonneg x]
    omega

/-- Nonvanishing of `quadCongPoly m r` for all `8 ≤ m` and all integers `r : ℤ`. -/
theorem quadCongPoly_ne_zero {m : ℕ} (hm : 8 ≤ m) (r : ℤ) : quadCongPoly m r ≠ 0 := by
  intro h0
  have hsq : (6 * r + 10 * (m : ℤ) - 3) ^ 2 = 4 * (m : ℤ) ^ 2 + 36 * (m : ℤ) + 9 := by
    have h12 : 12 * quadCongPoly m r =
        (6 * r + 10 * (m : ℤ) - 3) ^ 2 - (4 * (m : ℤ) ^ 2 + 36 * (m : ℤ) + 9) := by
      rw [quadCongPoly_def]; ring
    linarith
  by_cases hm14 : 14 ≤ m
  · have hmZ : (14 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm14
    exact not_sq_of_between (s := 2 * (m : ℤ) + 8) (by nlinarith) (by nlinarith) _ hsq
  · interval_cases m
    · exact not_sq_of_between (s := 23) (by norm_num) (by norm_num) _ hsq
    · exact not_sq_of_between (s := 25) (by norm_num) (by norm_num) _ hsq
    · exact not_sq_of_between (s := 27) (by norm_num) (by norm_num) _ hsq
    · exact not_sq_of_between (s := 29) (by norm_num) (by norm_num) _ hsq
    · exact not_sq_of_between (s := 31) (by norm_num) (by norm_num) _ hsq
    · exact not_sq_of_between (s := 33) (by norm_num) (by norm_num) _ hsq

/-! ### Elementary Real Logarithm Bounds -/

private lemma log_two_gt : (0.693147 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
private lemma log_two_lt : Real.log 2 < (0.693148 : ℝ) := by linarith [Real.log_two_lt_d9]

private lemma log_k_div_log_two_gt {k : ℕ} (hk : 200 < k) :
    (7.5 : ℝ) < Real.log (k : ℝ) / Real.log 2 := by
  have hk_ge : (201 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog := Real.log_lt_log (by positivity)
    (by nlinarith : (2 : ℝ) ^ (15 : ℕ) < (k : ℝ) ^ (2 : ℕ))
  rw [Real.log_pow, Real.log_pow] at hlog; push_cast at hlog
  rw [lt_div_iff₀ (Real.log_pos one_lt_two)]; linarith

private lemma log_k_gt_five {k : ℕ} (hk : 200 < k) : (5.19 : ℝ) < Real.log (k : ℝ) := by
  have hdiv := (lt_div_iff₀ (Real.log_pos one_lt_two)).mp (log_k_div_log_two_gt hk)
  linarith [log_two_gt]

private lemma log_k_lt_linear {k : ℕ} (hk : 200 < k) : 35 * Real.log (k : ℝ) < (k : ℝ) := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge : (201 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hsub := Real.log_le_sub_one_of_pos (by positivity : 0 < (k : ℝ) / 200)
  rw [Real.log_div hk_pos.ne' (by norm_num : (200 : ℝ) ≠ 0)] at hsub
  have h200 : Real.log (200 : ℝ) < 8 * Real.log 2 := by
    have h := Real.log_lt_log (by norm_num) (by norm_num : (200 : ℝ) < (2 : ℝ) ^ (8 : ℕ))
    rwa [Real.log_pow, Nat.cast_ofNat] at h
  linarith [log_two_lt]

private lemma m_lt_three_log_k {k n : ℕ} (hk : 200 < k)
    (hn_hi : (n : ℝ) < (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 + 2.3) :
    ((n / (k + 1) : ℕ) : ℝ) < 3 * Real.log (k : ℝ) := by
  have hk_ge : (201 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlogk : (5.19 : ℝ) < Real.log (k : ℝ) := log_k_gt_five hk
  have hdiv : ((k : ℝ) - 2) * Real.log k / Real.log 2 < 1.45 * (k : ℝ) * Real.log k := by
    rw [div_lt_iff₀ (Real.log_pos one_lt_two)]
    have hprod : (0 : ℝ) < (k : ℝ) * Real.log k := by positivity
    nlinarith only [hprod, hlogk, log_two_gt]
  have hm_mul : ((n / (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) ≤ (n : ℝ) := by
    exact_mod_cast Nat.div_mul_le_self n (k + 1)
  nlinarith only [hm_mul, hn_hi, hdiv, hk_ge, hlogk]

/-! ### Valuation Bound and Exact $2$-Adic Relation (`3 ≤ r ≤ k`) -/

private lemma two_pow_padicValInt_kGenLucasCongFactor_lt_four_mul_cube {k m r : ℕ}
    (hk : 200 < k) (hr3 : 3 ≤ r) (hrk : r ≤ k) (hm_lt : (m : ℝ) < 3 * Real.log (k : ℝ)) :
    2 ^ padicValInt 2 (Int.kGenLucasCongFactor m r) < 4 * k ^ 3 := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hk3_ge : 200 * k ≤ k ^ 3 := by
    calc 200 * k ≤ (k * k) * k := Nat.mul_le_mul_right k (by nlinarith only [hk])
      _ = k ^ 3 := by ring
  rcases m with _ | _ | m'
  · have hval : padicValInt 2 (Int.kGenLucasCongFactor 0 r) = 0 := by
      rw [Int.kGenLucasCongFactor_zero_left]; exact padicValInt.eq_zero_of_not_dvd (by decide)
    rw [hval, pow_zero]; omega
  · rw [Int.kGenLucasCongFactor_one_left]
    have hnat : 2 ^ padicValInt 2 (3 * (r : ℤ) + 7) ≤ 3 * r + 7 := by
      have hdvd := Int.le_of_dvd (by omega) (padicValInt_dvd (p := 2) (3 * (r : ℤ) + 7))
      exact_mod_cast
        (by simpa using hdvd :
          ((2 ^ padicValInt 2 (3 * (r : ℤ) + 7) : ℕ) : ℤ) ≤ ((3 * r + 7 : ℕ) : ℤ))
    omega
  · set m := m' + 2
    have hm2 : 2 ≤ m := by omega
    have h11m : 11 * m < k := by
      exact_mod_cast (by linarith [log_k_lt_linear hk] : 11 * (m : ℝ) < k)
    set C : ℤ := ((m + r - 2).choose (m - 2) : ℤ); set Q : ℤ := quadCongPoly m (r : ℤ)
    have hC_pos : 0 < C := by
      dsimp [C]; exact_mod_cast Nat.choose_pos (by omega : m - 2 ≤ m + r - 2)
    have hmZ : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm2
    have hrZ : (3 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr3
    have hrkZ : (r : ℤ) ≤ (k : ℤ) := by exact_mod_cast hrk
    have h11mZ : 11 * (m : ℤ) < (k : ℤ) := by exact_mod_cast h11m
    have hQ_pos : 0 < Q := by dsimp [Q]; rw [quadCongPoly_def]; nlinarith only [hmZ, hrZ]
    have hden_ne : (m : ℤ) * ((m : ℤ) - 1) ≠ 0 := mul_ne_zero (by omega) (by omega)
    have hv_eq := padicValInt.mul (p := 2) hden_ne (Int.kGenLucasCongFactor_ne_zero m r)
    rw [mul_kGenLucasCongFactor_eq_quad hm2,
      padicValInt.mul (p := 2) hC_pos.ne' hQ_pos.ne'] at hv_eq
    have hv_den : 1 ≤ padicValInt 2 ((m : ℤ) * ((m : ℤ) - 1)) := by
      obtain ⟨t, ht⟩ := Int.even_mul_pred_self (m : ℤ)
      exact ((padicValInt_dvd_iff (p := 2) 1 _).mp
        ⟨t, by rw [ht]; ring⟩).resolve_left hden_ne
    have h2C_lt : (2 : ℤ) ^ padicValInt 2 C < 2 * (k : ℤ) := by
      dsimp [C]; have := Int.two_pow_padicValInt_choose_le hm2 hr3; omega
    have h2Q : (2 : ℤ) ^ padicValInt 2 Q ≤ Q := Int.le_of_dvd hQ_pos (padicValInt_dvd Q)
    have hQ_lt : Q < 4 * (k : ℤ) ^ 2 := by
      dsimp [Q]; rw [quadCongPoly_def]
      have h1 : (r : ℤ) ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith only [hrZ, hrkZ]
      have h2 : 11 * (m : ℤ) * (r : ℤ) ≤ (k : ℤ) ^ 2 := by nlinarith only [hmZ, hrZ, hrkZ, h11mZ]
      have h3 : 121 * (m : ℤ) ^ 2 ≤ (k : ℤ) ^ 2 := by nlinarith only [hmZ, h11mZ]
      nlinarith only [h1, h2, h3, hmZ, hrZ]
    have hpow_le : 2 * (2 : ℤ) ^ padicValInt 2 (Int.kGenLucasCongFactor m r) ≤
        (2 : ℤ) ^ padicValInt 2 C * (2 : ℤ) ^ padicValInt 2 Q := by
      rw [← pow_succ', ← pow_add]
      exact pow_right_mono₀ (by norm_num : (1 : ℤ) ≤ 2) (by omega)
    have h2C_pos : (0 : ℤ) < (2 : ℤ) ^ padicValInt 2 C := by positivity
    have h2Q_pos : (0 : ℤ) < (2 : ℤ) ^ padicValInt 2 Q := by positivity
    exact_mod_cast (by nlinarith only [hpow_le, h2C_lt, h2Q, hQ_lt, h2C_pos, h2Q_pos] :
      (2 : ℤ) ^ padicValInt 2 (Int.kGenLucasCongFactor m r) < 4 * (k : ℤ) ^ 3)

/-- For any solution `(k, n)` with `200 < k < 7 * 10^16`, upper bound
`n < k + (k - 2) * log k / log 2 + 2.3`, and `3 ≤ n % (k + 1)`, the integer `k` is odd and
`a := v_2(L(m, r))` satisfies `1 ≤ a`, `a - 1 ≤ 233`, `n % (k + 1) = k - (a - 1)`, and
`a < 6 * log k + 2`. -/
theorem lemma_r_ge_three_of_bounds {k n : ℕ} (hsol : IsMainSolution k n)
    (hk : 200 < k) (hk_lt : k < 7 * 10 ^ 16)
    (hn_hi : (n : ℝ) < (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 + 2.3)
    (hr3 : 3 ≤ n % (k + 1)) :
    Odd k ∧
      let a := padicValInt 2 (Int.kGenLucasCongFactor (n / (k + 1)) (n % (k + 1)))
      1 ≤ a ∧ a - 1 ≤ 233 ∧ n % (k + 1) = k - (a - 1) ∧ (a : ℝ) < 6 * Real.log k + 2 := by
  set m := n / (k + 1); set r := n % (k + 1)
  set a := padicValInt 2 (Int.kGenLucasCongFactor m r)
  have hrk : r ≤ k := Nat.le_of_lt_succ (Nat.mod_lt n (by omega))
  have hn_eq : n = r + m * (k + 1) := by
    rw [add_comm, mul_comm]; exact (Nat.div_add_mod n (k + 1)).symm
  have h2a_lt := two_pow_padicValInt_kGenLucasCongFactor_lt_four_mul_cube hk hr3 hrk
    (m_lt_three_log_k hk hn_hi)
  have ha_lt_real : (a : ℝ) < 6 * Real.log (k : ℝ) + 2 := by
    have hlog := Real.log_lt_log (by positivity)
      (by exact_mod_cast h2a_lt : (2 : ℝ) ^ a < 4 * (k : ℝ) ^ (3 : ℕ))
    rw [Real.log_pow, Real.log_mul (by norm_num) (by positivity), Real.log_pow,
      show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow] at hlog
    push_cast at hlog
    nlinarith only [hlog, log_k_gt_five hk, log_two_gt]
  have ha_lt_k : a < k := by
    have hk_ge : (201 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    exact_mod_cast (by linarith [log_k_lt_linear hk] : (a : ℝ) < (k : ℝ))
  have ha_lt_170 : a < 170 := by
    have hbound : 4 * k ^ 3 < 2 ^ 170 :=
      (Nat.mul_le_mul_left 4 (Nat.pow_le_pow_left hk_lt.le 3)).trans_lt (by norm_num)
    exact (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (h2a_lt.trans hbound)
  have hvL : padicValInt 2 (Int.kGenLucas k (n : ℤ)) = (r - 2) + a := by
    rw [hn_eq]; exact Int.padicValInt_kGenLucas_of_three_le_r hsol.two_le hr3 hrk ha_lt_k
  have hvD := lemma_disc_twoAdic hsol.two_le
  rw [← hsol.eq_kGenFibDiscrNum, hvL] at hvD
  have hodd_k : Odd k := by
    rcases Nat.even_or_odd k with hev | hodd
    · simp only [hev, ↓reduceIte] at hvD; omega
    · exact hodd
  simp only [Nat.not_even_iff_odd.mpr hodd_k, ↓reduceIte] at hvD
  exact ⟨hodd_k, by omega, by omega, by omega, ha_lt_real⟩

/-! ### Power-of-Two Proximity -/

private lemma m_ge_eight {k n : ℕ} (hk : 200 < k)
    (hn_lo : (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 - 0.1 < (n : ℝ)) :
    8 ≤ n / (k + 1) := by
  have hrk : n % (k + 1) ≤ k := Nat.le_of_lt_succ (Nat.mod_lt n (by omega))
  have hdm : (k + 1) * (n / (k + 1)) + n % (k + 1) = n := Nat.div_add_mod n (k + 1)
  have hn_le : (n : ℝ) ≤ (k : ℝ) + ((n / (k + 1) : ℕ) : ℝ) * ((k : ℝ) + 1) := by
    exact_mod_cast (by linarith : n ≤ k + (n / (k + 1)) * (k + 1))
  rw [mul_div_assoc] at hn_lo
  have hk_ge : (201 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hm_nat : 7 < n / (k + 1) := by
    exact_mod_cast (by nlinarith only [hn_lo, hn_le, hk_ge, log_k_div_log_two_gt hk] :
      (7 : ℝ) < ((n / (k + 1) : ℕ) : ℝ))
  omega

private lemma abs_k_sub_two_pow_of_log_bound {k m : ℕ} (hk : 200 < k) (hk_lt : k < 7 * 10 ^ 16)
    (hk_log : |(k : ℝ) * Real.log ((k : ℝ) / (2 : ℝ) ^ m)| < 7 * Real.log (k : ℝ)) :
    |(k : ℤ) - (2 : ℤ) ^ m| < 300 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  set ζ : ℝ := 7 * Real.log (k : ℝ) / (k : ℝ)
  have hζ_lt : ζ < 1 / 5 := by dsimp [ζ]; rw [div_lt_iff₀ hk_pos]; linarith [log_k_lt_linear hk]
  have h1ζ_pos : 0 < 1 - ζ := by linarith
  have habs_log : |Real.log ((2 : ℝ) ^ m / (k : ℝ))| < ζ := by
    have heq : Real.log ((2 : ℝ) ^ m / (k : ℝ)) = -Real.log ((k : ℝ) / (2 : ℝ) ^ m) := by
      rw [Real.log_div (by positivity) hk_pos.ne', Real.log_div hk_pos.ne' (by positivity)]; ring
    rw [heq, abs_neg]; rw [abs_mul, abs_of_pos hk_pos] at hk_log
    dsimp [ζ]; rwa [lt_div_iff₀ hk_pos, mul_comm]
  have hratio_lo : 1 - ζ < (2 : ℝ) ^ m / (k : ℝ) := by
    have hexp := Real.exp_lt_exp.mpr (abs_lt.mp habs_log).1
    rw [Real.exp_log (by positivity)] at hexp; linarith [Real.add_one_le_exp (-ζ)]
  have hratio_hi : (2 : ℝ) ^ m / (k : ℝ) < 1 / (1 - ζ) := by
    have hexp := Real.exp_lt_exp.mpr (abs_lt.mp habs_log).2
    rw [Real.exp_log (by positivity)] at hexp
    have hinv : Real.exp ζ ≤ 1 / (1 - ζ) := by
      rw [le_div_iff₀ h1ζ_pos]
      have hmul := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-ζ)) (Real.exp_pos ζ).le
      rw [← Real.exp_add, add_neg_cancel, Real.exp_zero] at hmul; linarith
    exact hexp.trans_le hinv
  have hlogk_lt_39 : Real.log (k : ℝ) < 39 := by
    have hk256 : k < 2 ^ 56 := hk_lt.trans (by norm_num)
    have h := Real.log_lt_log hk_pos (by exact_mod_cast hk256 : (k : ℝ) < (2 : ℝ) ^ (56 : ℕ))
    rw [Real.log_pow, Nat.cast_ofNat] at h; linarith [log_two_lt]
  have hkz : (k : ℝ) * ζ = 7 * Real.log (k : ℝ) := by dsimp [ζ]; field_simp
  have hdiff_hi : (2 : ℝ) ^ m - (k : ℝ) < 300 := by
    have hmul : (2 : ℝ) ^ m < (k : ℝ) / (1 - ζ) := by
      have := (div_lt_iff₀ hk_pos).mp hratio_hi
      linarith [show 1 / (1 - ζ) * (k : ℝ) = (k : ℝ) / (1 - ζ) by ring]
    have hsub : (k : ℝ) / (1 - ζ) - (k : ℝ) = 7 * Real.log (k : ℝ) / (1 - ζ) := by
      field_simp; linarith
    have hbound : 7 * Real.log (k : ℝ) / (1 - ζ) < 300 := by
      rw [div_lt_iff₀ h1ζ_pos]
      by_cases hk20 : k ≤ 2 ^ 20
      · have h := Real.log_le_log hk_pos (by exact_mod_cast hk20 : (k : ℝ) ≤ (2 : ℝ) ^ (20 : ℕ))
        rw [Real.log_pow, Nat.cast_ofNat] at h; linarith [log_two_lt, hζ_lt]
      · have hk20R : (1048576 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 1048576 < k)
        have hζ_tiny : ζ < 1 / 1000 := by dsimp [ζ]; rw [div_lt_iff₀ hk_pos]; linarith
        linarith
    linarith
  have hdiff_lo : (k : ℝ) - (2 : ℝ) ^ m < 300 := by
    have := (lt_div_iff₀ hk_pos).mp hratio_lo
    linarith [show (1 - ζ) * (k : ℝ) = (k : ℝ) - (k : ℝ) * ζ by ring]
  exact abs_lt.mpr ⟨by exact_mod_cast (by linarith : (-300 : ℝ) < (k : ℝ) - (2 : ℝ) ^ m),
    by exact_mod_cast hdiff_lo⟩

/-- Under the explicit growth bounds on `n` and `Γ₁`, any solution `(k, n)` with
`200 < k < 7 * 10^16` and `3 ≤ n % (k + 1)` satisfies `|k - 2^m| < 300` and `8 ≤ m ≤ 55`,
where `m = n / (k + 1)`. -/
theorem abs_k_sub_two_pow_lt_300 {k n : ℕ} (hsol : IsMainSolution k n)
    (hk : 200 < k) (hk_lt : k < 7 * 10 ^ 16)
    (hn_lo : (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 - 0.1 < (n : ℝ))
    (hn_hi : (n : ℝ) < (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 + 2.3)
    (hlog_gamma : |(k : ℝ) * Real.log k - ((n : ℝ) - k - 3) * Real.log 2 -
        Real.log (3 * ((k : ℝ) - 1) ^ 2)| < 146 / (2 : ℝ) ^ ((k : ℝ) / 2))
    (hr3 : 3 ≤ n % (k + 1)) :
    |(k : ℤ) - (2 : ℤ) ^ (n / (k + 1))| < 300 ∧ 8 ≤ n / (k + 1) ∧ n / (k + 1) ≤ 55 := by
  set m := n / (k + 1); set r := n % (k + 1)
  set a := padicValInt 2 (Int.kGenLucasCongFactor m r)
  obtain ⟨_, ha1, _, hr_eq, ha_lt⟩ := lemma_r_ge_three_of_bounds hsol hk hk_lt hn_hi hr3
  change 1 ≤ a at ha1; change r = k - (a - 1) at hr_eq
  change (a : ℝ) < 6 * Real.log k + 2 at ha_lt
  have hm8 : 8 ≤ m := m_ge_eight hk hn_lo
  have hm_lt : (m : ℝ) < 3 * Real.log (k : ℝ) := m_lt_three_log_k hk hn_hi
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge : (201 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hn_cast : (n : ℝ) - (k : ℝ) - 3 = (m : ℝ) * (k : ℝ) + (m : ℝ) - (a : ℝ) - 2 := by
    have hdm : m * (k + 1) + r = n := by rw [mul_comm]; exact Nat.div_add_mod n (k + 1)
    have hR : (n : ℝ) + (a : ℝ) = (m : ℝ) * ((k : ℝ) + 1) + (k : ℝ) + 1 := by
      exact_mod_cast (by omega : n + a = m * (k + 1) + k + 1)
    linarith
  have hlog_ratio :
      (k : ℝ) * Real.log ((k : ℝ) / (2 : ℝ) ^ m) =
        ((k : ℝ) * Real.log k - ((n : ℝ) - k - 3) * Real.log 2 -
            Real.log (3 * ((k : ℝ) - 1) ^ 2)) +
          ((m : ℝ) - (a : ℝ) - 2) * Real.log 2 + Real.log (3 * ((k : ℝ) - 1) ^ 2) := by
    rw [Real.log_div hk_pos.ne' (by positivity), Real.log_pow, hn_cast]; ring
  have hgamma_lt : 146 / (2 : ℝ) ^ ((k : ℝ) / 2) < 1 := by
    have hpow := Real.rpow_le_rpow_of_exponent_le one_le_two (by linarith : (8 : ℝ) ≤ (k : ℝ) / 2)
    rw [show (2 : ℝ) ^ (8 : ℝ) = 256 by norm_num] at hpow
    rw [div_lt_one (by linarith)]; linarith
  have habs_ma : |(m : ℝ) - (a : ℝ) - 2| < 6 * Real.log (k : ℝ) - 4 := by
    have hm8R : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
    have ha1R : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha1
    rw [abs_lt]; constructor <;> linarith [log_k_gt_five hk]
  have hlog3k : Real.log (3 * ((k : ℝ) - 1) ^ 2) < 2 + 2 * Real.log (k : ℝ) := by
    have h1 := Real.log_lt_log (by nlinarith only [hk_ge])
      (by nlinarith only [hk_ge] : 3 * ((k : ℝ) - 1) ^ 2 < 4 * (k : ℝ) ^ (2 : ℕ))
    have h2 : Real.log (4 * (k : ℝ) ^ (2 : ℕ)) = 2 * Real.log 2 + 2 * Real.log (k : ℝ) := by
      rw [Real.log_mul (by norm_num) (pow_pos hk_pos 2).ne',
        show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Real.log_pow]
      push_cast; ring
    linarith [log_two_lt]
  have hk_log_lt : |(k : ℝ) * Real.log ((k : ℝ) / (2 : ℝ) ^ m)| < 7 * Real.log (k : ℝ) := by
    set g := (k : ℝ) * Real.log k - ((n : ℝ) - k - 3) * Real.log 2 -
      Real.log (3 * ((k : ℝ) - 1) ^ 2)
    have htri : |(k : ℝ) * Real.log ((k : ℝ) / (2 : ℝ) ^ m)| ≤
        |g| + |((m : ℝ) - (a : ℝ) - 2) * Real.log 2| + |Real.log (3 * ((k : ℝ) - 1) ^ 2)| := by
      rw [hlog_ratio]
      linarith [abs_add_le (g + ((m : ℝ) - (a : ℝ) - 2) * Real.log 2)
        (Real.log (3 * ((k : ℝ) - 1) ^ 2)), abs_add_le g (((m : ℝ) - (a : ℝ) - 2) * Real.log 2)]
    have hma_abs : |((m : ℝ) - (a : ℝ) - 2) * Real.log 2| =
        |(m : ℝ) - (a : ℝ) - 2| * Real.log 2 := by
      rw [abs_mul, abs_of_pos (Real.log_pos one_lt_two)]
    have h3k_abs : |Real.log (3 * ((k : ℝ) - 1) ^ 2)| = Real.log (3 * ((k : ℝ) - 1) ^ 2) :=
      abs_of_nonneg (Real.log_nonneg (by nlinarith only [hk_ge]))
    rw [hma_abs, h3k_abs] at htri
    have hmul := mul_lt_mul_of_pos_right habs_ma (Real.log_pos one_lt_two)
    nlinarith only [htri, hlog_gamma, hgamma_lt, hmul, hlog3k, log_k_gt_five hk,
      log_two_lt, log_two_gt]
  have habs_int := abs_k_sub_two_pow_of_log_bound hk hk_lt hk_log_lt
  have hm55 : m ≤ 55 := by
    by_contra hm56; push Not at hm56
    have hpow : (2 : ℤ) ^ 56 ≤ (2 : ℤ) ^ m := pow_right_mono₀ (by norm_num) hm56
    have hk_bound : (k : ℤ) < 7 * 10 ^ 16 := by exact_mod_cast hk_lt
    have hlo := (abs_lt.mp habs_int).1
    omega
  exact ⟨habs_int, hm8, hm55⟩

/-! ### Exact $2$-Adic Congruence and Multiplicity Shift Identities -/

/-- Combinatorial product identity relating factorials, binomial coefficients, and shifted
products: `len ! * (len + r).choose len = ∏ j ∈ Finset.Icc 1 len, (r + j)`. -/
theorem factorial_mul_choose_eq_prod_add (r len : ℕ) :
    Nat.factorial len * (len + r).choose len = ∏ j ∈ Finset.Icc 1 len, (r + j) := by
  rw [← Nat.descFactorial_eq_factorial_mul_choose, Nat.descFactorial_eq_prod_range]
  refine Finset.prod_bij (fun i _ ↦ len - i)
    (fun i hi ↦ by simp only [Finset.mem_range, Finset.mem_Icc] at hi ⊢; omega)
    (fun i₁ hi₁ i₂ hi₂ h ↦ by simp only [Finset.mem_range] at hi₁ hi₂; omega)
    (fun j hj ↦ ⟨len - j, by simp only [Finset.mem_Icc, Finset.mem_range] at hj ⊢; omega,
      by simp only [Finset.mem_Icc] at hj; omega⟩)
    (fun i hi ↦ by simp only [Finset.mem_range] at hi; omega)

private lemma factorial_mul_kGenLucasCongFactor_eq {m r : ℕ} (hm : 2 ≤ m) :
    (Nat.factorial m : ℤ) * Int.kGenLucasCongFactor m r =
      (∏ j ∈ Finset.Icc 1 (m - 2), ((r : ℤ) + (j : ℤ))) * quadCongPoly m (r : ℤ) := by
  have hfac_m : (Nat.factorial m : ℤ) =
      (Nat.factorial (m - 2) : ℤ) * ((m : ℤ) * ((m : ℤ) - 1)) := by
    obtain ⟨s, rfl⟩ : ∃ s, m = s + 2 := ⟨m - 2, by omega⟩
    have hz : (Nat.factorial (s + 2) : ℤ) =
        ((s + 2 : ℕ) : ℤ) * ((s + 1 : ℕ) : ℤ) * (Nat.factorial s : ℤ) := by
      exact_mod_cast (by simp [Nat.factorial_succ]; ring :
        Nat.factorial (s + 2) = (s + 2) * (s + 1) * Nat.factorial s)
    push_cast at hz ⊢; linarith
  have hdesc := factorial_mul_choose_eq_prod_add r (m - 2)
  rw [show m - 2 + r = m + r - 2 by omega] at hdesc
  have hdescZ : (Nat.factorial (m - 2) : ℤ) * ((m + r - 2).choose (m - 2) : ℤ) =
      ∏ j ∈ Finset.Icc 1 (m - 2), ((r : ℤ) + (j : ℤ)) := by
    have h := congrArg (fun x : ℕ ↦ (x : ℤ)) hdesc; push_cast at h; exact h
  calc
    (Nat.factorial m : ℤ) * Int.kGenLucasCongFactor m r
        = (Nat.factorial (m - 2) : ℤ) *
            ((m : ℤ) * ((m : ℤ) - 1) * Int.kGenLucasCongFactor m r) := by rw [hfac_m]; ring
    _ = ((Nat.factorial (m - 2) : ℤ) * ((m + r - 2).choose (m - 2) : ℤ)) *
            quadCongPoly m (r : ℤ) := by rw [mul_kGenLucasCongFactor_eq_quad hm]; ring
    _ = (∏ j ∈ Finset.Icc 1 (m - 2), ((r : ℤ) + (j : ℤ))) * quadCongPoly m (r : ℤ) := by
          rw [hdescZ]

/-- Cleared-denominator congruence modulo `2^M` for `M ≤ k` deduced from `IsMainSolution k n`
when `200 < k < 7 * 10^16`, `3 ≤ n % (k + 1)`, and `2 ≤ n / (k + 1)`. -/
theorem main_congruence_mod_two_pow {k n M : ℕ} (hsol : IsMainSolution k n)
    (hk : 200 < k) (hk_lt : k < 7 * 10 ^ 16)
    (hn_hi : (n : ℝ) < (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 + 2.3)
    (hr3 : 3 ≤ n % (k + 1)) (hm2 : 2 ≤ n / (k + 1)) (hMk : M ≤ k) :
    let m := n / (k + 1)
    let r := n % (k + 1)
    let a := padicValInt 2 (Int.kGenLucasCongFactor m r)
    (-1 : ℤ) ^ m * ((k : ℤ) - 1) ^ 2 *
        (∏ j ∈ Finset.Icc 1 (m - 2), ((r : ℤ) + (j : ℤ))) * quadCongPoly m (r : ℤ) ≡
      (Nat.factorial m : ℤ) * (2 : ℤ) ^ (a + 2) *
        ((k : ℤ) ^ k - (((k + 1) / 2 : ℕ) : ℤ) ^ (k + 1)) [ZMOD (2 : ℤ) ^ M] := by
  set m := n / (k + 1); set r := n % (k + 1)
  set a := padicValInt 2 (Int.kGenLucasCongFactor m r)
  obtain ⟨hodd_k, ha1, _, hr_eq, _⟩ := lemma_r_ge_three_of_bounds hsol hk hk_lt hn_hi hr3
  change 1 ≤ a at ha1; change r = k - (a - 1) at hr_eq
  have hrk : r ≤ k := Nat.le_of_lt_succ (Nat.mod_lt n (by omega))
  have hn_eq : n = r + m * (k + 1) := by
    rw [add_comm, mul_comm]; exact (Nat.div_add_mod n (k + 1)).symm
  have hLcong : Int.kGenLucas k (n : ℤ) ≡
      (-1 : ℤ) ^ m * (2 : ℤ) ^ (r - 2) * Int.kGenLucasCongFactor m r
        [ZMOD (2 : ℤ) ^ (k + r - 2)] := by
    rw [show (n : ℤ) = ((r + m * (k + 1) : ℕ) : ℤ) by exact_mod_cast hn_eq]
    exact lemma_twoAdic_r_ge_three hsol.two_le hr3 hrk m
  have hmul_cong := Int.ModEq.mul_left (((k : ℤ) - 1) ^ 2) hLcong
  rw [hsol.mul_sub_one_sq_eq] at hmul_cong
  have hhalf : ((k : ℤ) + 1) = 2 * (((k + 1) / 2 : ℕ) : ℤ) := by
    obtain ⟨t, rfl⟩ := hodd_k
    rw [show (2 * t + 1 + 1) / 2 = t + 1 by omega]; push_cast; ring
  have hraw : (2 : ℤ) ^ (k + 1) * (k : ℤ) ^ k - ((k : ℤ) + 1) ^ (k + 1) =
      (2 : ℤ) ^ (r - 2) * ((2 : ℤ) ^ (a + 2) *
        ((k : ℤ) ^ k - (((k + 1) / 2 : ℕ) : ℤ) ^ (k + 1))) := by
    rw [hhalf, mul_pow, ← mul_sub, show k + 1 = (r - 2) + (a + 2) by omega, pow_add, mul_assoc]
  rw [hraw] at hmul_cong
  have hdiv_cong :
      (2 : ℤ) ^ (a + 2) * ((k : ℤ) ^ k - (((k + 1) / 2 : ℕ) : ℤ) ^ (k + 1)) ≡
        (-1 : ℤ) ^ m * ((k : ℤ) - 1) ^ 2 * Int.kGenLucasCongFactor m r [ZMOD (2 : ℤ) ^ k] := by
    rw [Int.modEq_iff_dvd] at hmul_cong ⊢
    obtain ⟨q, hq⟩ := hmul_cong
    rw [show k + r - 2 = (r - 2) + k by omega, pow_add] at hq
    refine ⟨q, mul_left_cancel₀ (pow_ne_zero (r - 2) (by norm_num : (2 : ℤ) ≠ 0)) ?_⟩
    linear_combination hq
  have hmul_fact := Int.ModEq.mul_left (Nat.factorial m : ℤ)
    ((hdiv_cong.symm).of_dvd (pow_dvd_pow (2 : ℤ) hMk))
  have hlhs_eq :
      (Nat.factorial m : ℤ) * ((-1 : ℤ) ^ m * ((k : ℤ) - 1) ^ 2 * Int.kGenLucasCongFactor m r) =
        (-1 : ℤ) ^ m * ((k : ℤ) - 1) ^ 2 *
          (∏ j ∈ Finset.Icc 1 (m - 2), ((r : ℤ) + (j : ℤ))) * quadCongPoly m (r : ℤ) := by
    rw [show (Nat.factorial m : ℤ) * ((-1 : ℤ) ^ m * ((k : ℤ) - 1) ^ 2 *
      Int.kGenLucasCongFactor m r) = (-1 : ℤ) ^ m * ((k : ℤ) - 1) ^ 2 *
      ((Nat.factorial m : ℤ) * Int.kGenLucasCongFactor m r) by ring,
      factorial_mul_kGenLucasCongFactor_eq hm2]; ring
  rwa [hlhs_eq, ← mul_assoc] at hmul_fact

/-- $2$-adic multiplicity invariance `multiplicity 2 (2^m + x) = multiplicity 2 x` whenever
`0 < x < 2^m`. -/
theorem multiplicity_two_add_pow_left {m x : ℕ} (hx0 : 0 < x) (hxm : x < 2 ^ m) :
    multiplicity 2 (2 ^ m + x) = multiplicity 2 x := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set v := multiplicity 2 x
  have hv_lt : v < m := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
    ((Nat.le_of_dvd hx0 (pow_multiplicity_dvd 2 x)).trans_lt hxm)
  have hge := (multiplicity_dvd_iff_le (by omega : 2 ^ m + x ≠ 0)).mp
    (dvd_add (Nat.pow_dvd_pow 2 hv_lt.le) (pow_multiplicity_dvd 2 x))
  have hlt : ¬ v + 1 ≤ multiplicity 2 (2 ^ m + x) := fun h ↦ by
    have hd := (multiplicity_dvd_iff_le (by omega : 2 ^ m + x ≠ 0)).mpr h
    have hle := (multiplicity_dvd_iff_le hx0.ne').mp
      ((Nat.dvd_add_right (Nat.pow_dvd_pow 2 hv_lt)).mp hd)
    omega
  omega

/-- $2$-adic multiplicity invariance `multiplicity 2 (2^m - x) = multiplicity 2 x` whenever
`0 < x < 2^m`. -/
theorem multiplicity_two_pow_sub {m x : ℕ} (hx0 : 0 < x) (hxm : x < 2 ^ m) :
    multiplicity 2 (2 ^ m - x) = multiplicity 2 x := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set v := multiplicity 2 x
  have hv_lt : v < m := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
    ((Nat.le_of_dvd hx0 (pow_multiplicity_dvd 2 x)).trans_lt hxm)
  have hge := (multiplicity_dvd_iff_le (by omega : 2 ^ m - x ≠ 0)).mp
    (Nat.dvd_sub (Nat.pow_dvd_pow 2 hv_lt.le) (pow_multiplicity_dvd 2 x))
  have hlt : ¬ v + 1 ≤ multiplicity 2 (2 ^ m - x) := fun h ↦ by
    have hd := (multiplicity_dvd_iff_le (by omega : 2 ^ m - x ≠ 0)).mpr h
    have hadd : 2 ^ (v + 1) ∣ (2 ^ m - x) + x := by
      rw [Nat.sub_add_cancel hxm.le]; exact Nat.pow_dvd_pow 2 hv_lt
    have hle := (multiplicity_dvd_iff_le hx0.ne').mp ((Nat.dvd_add_right hd).mp hadd)
    omega
  omega

/-- Divisibility transfers from an integer `b` to its absolute value `|b|`. -/
theorem int_dvd_abs {a b : ℤ} (h : a ∣ b) : a ∣ |b| := by
  rcases abs_choice b with h' | h' <;> simp [h', h]

/-- Congruence `a ≡ b [ZMOD 2^m]` with `b ≠ 0` and `|b| < 2^m` implies
`padicValInt 2 a = padicValInt 2 b`. -/
theorem padicValInt_two_of_modEq_two_pow {a b : ℤ} {m : ℕ}
    (hb : b ≠ 0) (hb_lt : |b| < (2 : ℤ) ^ m) (hmod : a ≡ b [ZMOD (2 : ℤ) ^ m]) :
    padicValInt 2 a = padicValInt 2 b := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  set v := padicValInt 2 b
  have hv_lt : v < m := (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp (by
    have h1 : (2 : ℤ) ^ v ≤ |b| :=
      Int.le_of_dvd (abs_pos.mpr hb) (int_dvd_abs (padicValInt_dvd (p := 2) b))
    exact_mod_cast h1.trans_lt hb_lt)
  have ha_ne : a ≠ 0 := by
    intro ha0; rw [ha0] at hmod
    have := Int.le_of_dvd (abs_pos.mpr hb) (int_dvd_abs (Int.modEq_zero_iff_dvd.mp hmod.symm))
    omega
  rw [Int.modEq_iff_dvd] at hmod
  have ha1 : (2 : ℤ) ^ v ∣ a := by
    simpa [sub_sub_cancel] using dvd_sub (padicValInt_dvd (p := 2) b)
      (dvd_trans (pow_dvd_pow (2 : ℤ) hv_lt.le) hmod)
  have hle : v ≤ padicValInt 2 a := by
    simpa [ha_ne] using (padicValInt_dvd_iff (p := 2) v a).mp ha1
  have hlt : ¬ v + 1 ≤ padicValInt 2 a := fun h ↦ by
    have hd := (padicValInt_dvd_iff (p := 2) (v + 1) a).mpr (Or.inr h)
    have hb2 : (2 : ℤ) ^ (v + 1) ∣ b := by
      simpa using dvd_add (dvd_trans (pow_dvd_pow (2 : ℤ) hv_lt) hmod) hd
    rcases (padicValInt_dvd_iff (p := 2) (v + 1) b).mp hb2 with rfl | hlt' <;> omega
  omega

/-- Periodicity of `quadCongPoly m` modulo `2^m` under shifting its second argument by `2^m`. -/
theorem quadCongPoly_modEq_shift (m : ℕ) (t : ℤ) :
    quadCongPoly m ((2 : ℤ) ^ m + t) ≡ quadCongPoly m t [ZMOD (2 : ℤ) ^ m] := by
  rw [quadCongPoly_def, quadCongPoly_def, Int.modEq_iff_dvd]
  exact ⟨-(3 * (2 : ℤ) ^ m + 6 * t + 10 * (m : ℤ) - 3), by ring⟩

/-- Additivity of `multiplicity 2` over a finite product of nonzero natural numbers. -/
theorem multiplicity_two_prod {S : Finset ℕ} {f : ℕ → ℕ} (hf : ∀ j ∈ S, f j ≠ 0) :
    multiplicity 2 (∏ j ∈ S, f j) = ∑ j ∈ S, multiplicity 2 (f j) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih =>
    have hfs : ∀ j ∈ s, f j ≠ 0 := fun j hj ↦ hf j (Finset.mem_insert_of_mem hj)
    rw [Finset.prod_insert hx, Finset.sum_insert hx,
      Nat.multiplicity_mul (hf x (Finset.mem_insert_self x s)) (Finset.prod_ne_zero_iff.mpr hfs),
      ih hfs]

/-- Exact $2$-adic valuation identity equating `v_2(m!) + v_2(L(m, r))` with
`(∑ j ∈ Icc 1 (m - 2), v_2(r + j)) + v_2(quadCongPoly m r)` for `2 ≤ m` and `1 ≤ r`. -/
theorem padicValInt_kGenLucasCongFactor_sum_eq {m r : ℕ} (hm : 2 ≤ m) (hr : 1 ≤ r) :
    multiplicity 2 (Nat.factorial m) + padicValInt 2 (Int.kGenLucasCongFactor m r) =
      (∑ j ∈ Finset.Icc 1 (m - 2), multiplicity 2 (r + j)) +
        padicValInt 2 (quadCongPoly m (r : ℤ)) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hQ_pos : 0 < quadCongPoly m (r : ℤ) := by
    rw [quadCongPoly_def]
    have hmZ : (2 : ℤ) ≤ (m : ℤ) := by exact_mod_cast hm
    have hrZ : (1 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
    nlinarith only [hmZ, hrZ]
  have hprod_nat : (∏ j ∈ Finset.Icc 1 (m - 2), ((r : ℤ) + (j : ℤ))) =
      ((∏ j ∈ Finset.Icc 1 (m - 2), (r + j) : ℕ) : ℤ) := by push_cast; rfl
  have hprod_ne : (∏ j ∈ Finset.Icc 1 (m - 2), (r + j)) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr (fun j _ ↦ by omega)
  have h1 := padicValInt.mul (p := 2)
    (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero m)) (Int.kGenLucasCongFactor_ne_zero m r)
  rw [factorial_mul_kGenLucasCongFactor_eq hm, hprod_nat,
    padicValInt.mul (p := 2) (Nat.cast_ne_zero.mpr hprod_ne) hQ_pos.ne',
    padicValInt.of_nat, padicValInt.of_nat, multiplicity_two_prod (fun j _ ↦ by omega)] at h1
  exact h1.symm

/-- Formula for the $2$-adic valuation of `n!` as `∑ j ∈ Finset.Icc 1 n, multiplicity 2 j`. -/
theorem multiplicity_two_factorial (n : ℕ) :
    multiplicity 2 (Nat.factorial n) = ∑ j ∈ Finset.Icc 1 n, multiplicity 2 j := by
  have hprod : Nat.factorial n = ∏ j ∈ Finset.Icc 1 n, j := by
    induction n with
    | zero => simp
    | succ n ih =>
      have hIcc : Finset.Icc 1 (n + 1) = insert (n + 1) (Finset.Icc 1 n) := by
        ext x; simp only [Finset.mem_Icc, Finset.mem_insert]; omega
      rw [Nat.factorial_succ, ih, hIcc, Finset.prod_insert (by simp)]
  rw [hprod]
  exact multiplicity_two_prod (fun j hj ↦ by simp only [Finset.mem_Icc] at hj; omega)

/-- Strict increase `v_2((m - 2)!) + 1 ≤ v_2(m!)` for all `2 ≤ m`. -/
theorem multiplicity_two_factorial_step {m : ℕ} (hm : 2 ≤ m) :
    multiplicity 2 (Nat.factorial (m - 2)) + 1 ≤ multiplicity 2 (Nat.factorial m) := by
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  obtain ⟨s, rfl⟩ : ∃ s, m = s + 2 := ⟨m - 2, by omega⟩
  rw [show s + 2 - 2 = s by omega,
    show Nat.factorial (s + 2) = ((s + 2) * (s + 1)) * Nat.factorial s by
      simp [Nat.factorial_succ]; ring,
    Nat.multiplicity_mul (by positivity) (Nat.factorial_ne_zero s)]
  obtain ⟨t, ht⟩ := Nat.even_mul_succ_self (s + 1)
  have hv1 : 1 ≤ multiplicity 2 ((s + 2) * (s + 1)) :=
    (multiplicity_dvd_iff_le (by positivity)).mp ⟨t, by linarith⟩
  omega

/-! ### Tighter Bounds on `d = a - 1` and `δ = k - 2^m` -/

private lemma log_ratio_bounds_of_sol {k n : ℕ} (hk : 200 < k)
    (hn_lo : (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 - 0.1 < (n : ℝ))
    (hn_hi : (n : ℝ) < (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 + 2.3)
    {d : ℕ} (hnd : n + d = (n / (k + 1)) * (k + 1) + k) :
    let m := n / (k + 1)
    let δ : ℤ := (k : ℤ) - (2 : ℤ) ^ m
    (3 * (m : ℝ) - (d : ℝ) - 2.3) * Real.log 2 < ((k : ℝ) - 2) * ((δ : ℝ) / (2 : ℝ) ^ m) ∧
    ((k : ℝ) - 2) * ((δ : ℝ) / (k : ℝ)) < (3 * (m : ℝ) - (d : ℝ) + 0.1) * Real.log 2 := by
  set m := n / (k + 1); set δ : ℤ := (k : ℤ) - (2 : ℤ) ^ m
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hk2_pos : 0 < (k : ℝ) - 2 := by
    have : (201 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
    linarith
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_shift : (n : ℝ) - (k : ℝ) = (m : ℝ) * ((k : ℝ) - 2) + (3 * (m : ℝ) - (d : ℝ)) := by
    have hR : (n : ℝ) + (d : ℝ) = (m : ℝ) * ((k : ℝ) + 1) + (k : ℝ) := by exact_mod_cast hnd
    linarith
  rw [mul_div_assoc] at hn_lo hn_hi
  have hdiv_eq : ((k : ℝ) - 2) * (Real.log k / Real.log 2 - (m : ℝ)) * Real.log 2 =
      ((k : ℝ) - 2) * Real.log ((k : ℝ) / (2 : ℝ) ^ m) := by
    rw [Real.log_div hk_pos.ne' h2m_pos.ne', Real.log_pow]; field_simp
  have hδR : (δ : ℝ) = (k : ℝ) - (2 : ℝ) ^ m := by dsimp [δ]; push_cast; rfl
  have hlog_le : Real.log ((k : ℝ) / (2 : ℝ) ^ m) ≤ (δ : ℝ) / (2 : ℝ) ^ m := by
    have h := Real.log_le_sub_one_of_pos (div_pos hk_pos h2m_pos)
    have : (k : ℝ) / (2 : ℝ) ^ m - 1 = (δ : ℝ) / (2 : ℝ) ^ m := by rw [hδR]; field_simp
    linarith
  have hlog_ge : (δ : ℝ) / (k : ℝ) ≤ Real.log ((k : ℝ) / (2 : ℝ) ^ m) := by
    have h := Real.log_le_sub_one_of_pos (div_pos h2m_pos hk_pos)
    have : Real.log ((2 : ℝ) ^ m / (k : ℝ)) = -Real.log ((k : ℝ) / (2 : ℝ) ^ m) := by
      rw [Real.log_div h2m_pos.ne' hk_pos.ne', Real.log_div hk_pos.ne' h2m_pos.ne']; ring
    have : (2 : ℝ) ^ m / (k : ℝ) - 1 = -((δ : ℝ) / (k : ℝ)) := by rw [hδR]; field_simp; ring
    linarith
  constructor
  · have h1 := mul_lt_mul_of_pos_right (by linarith :
      3 * (m : ℝ) - (d : ℝ) - 2.3 < ((k : ℝ) - 2) * (Real.log k / Real.log 2 - (m : ℝ))) hlog2_pos
    have h2 := mul_le_mul_of_nonneg_left hlog_le hk2_pos.le; linarith
  · have h1 := mul_lt_mul_of_pos_right (by linarith :
      ((k : ℝ) - 2) * (Real.log k / Real.log 2 - (m : ℝ)) < 3 * (m : ℝ) - (d : ℝ) + 0.1) hlog2_pos
    have h2 := mul_le_mul_of_nonneg_left hlog_ge hk2_pos.le; linarith

/-- Refined integer bounds on `d = a - 1` and `δ = k - 2^m` for solutions `(k, n)` with
`200 < k < 7 * 10^16` and `3 ≤ n % (k + 1)`, separated into the regimes `m ≤ 15` and
`16 ≤ m`. -/
theorem delta_and_d_bounds {k n : ℕ} (hsol : IsMainSolution k n)
    (hk : 200 < k) (hk_lt : k < 7 * 10 ^ 16)
    (hn_lo : (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 - 0.1 < (n : ℝ))
    (hn_hi : (n : ℝ) < (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 + 2.3)
    (hlog_gamma : |(k : ℝ) * Real.log k - ((n : ℝ) - k - 3) * Real.log 2 -
        Real.log (3 * ((k : ℝ) - 1) ^ 2)| < 146 / (2 : ℝ) ^ ((k : ℝ) / 2))
    (hr3 : 3 ≤ n % (k + 1)) :
    let m := n / (k + 1)
    let a := padicValInt 2 (Int.kGenLucasCongFactor m (n % (k + 1)))
    let d := a - 1
    let δ : ℤ := (k : ℤ) - (2 : ℤ) ^ m
    d ≤ 3 * m + 2 ∧ -3 ≤ δ ∧ δ ≤ 2 * (m : ℤ) + 6 ∧
      (m ≤ 15 → δ ≤ 2 * (m : ℤ) + 2 ∧
        69315 * (3 * (m : ℤ) - (d : ℤ)) - 285000 < 100000 * δ ∧
        100000 * δ < 69315 * (3 * (m : ℤ) - (d : ℤ)) + 40000) ∧
      (16 ≤ m →
        69315 * (3 * (m : ℤ) - (d : ℤ)) - 182000 < 100000 * δ ∧
        100000 * δ < 69315 * (3 * (m : ℤ) - (d : ℤ)) + 9000) := by
  set m := n / (k + 1); set r := n % (k + 1)
  set a := padicValInt 2 (Int.kGenLucasCongFactor m r); set d := a - 1
  set δ : ℤ := (k : ℤ) - (2 : ℤ) ^ m
  obtain ⟨_, ha1, _, hr_eq, _⟩ := lemma_r_ge_three_of_bounds hsol hk hk_lt hn_hi hr3
  change 1 ≤ a at ha1; change r = k - d at hr_eq
  obtain ⟨habs_δ, hm8, hm55⟩ :=
    abs_k_sub_two_pow_lt_300 hsol hk hk_lt hn_lo hn_hi hlog_gamma hr3
  change |δ| < 300 at habs_δ; change 8 ≤ m at hm8; change m ≤ 55 at hm55
  have hnd : n + d = m * (k + 1) + k := by
    have hdm : (k + 1) * m + r = n := Nat.div_add_mod n (k + 1)
    have hrd : r + d = k := by omega
    nlinarith only [hdm, hrd]
  obtain ⟨hlo_r, hhi_r⟩ := log_ratio_bounds_of_sol hk hn_lo hn_hi hnd
  change (3 * (m : ℝ) - (d : ℝ) - 2.3) * Real.log 2 <
    ((k : ℝ) - 2) * ((δ : ℝ) / (2 : ℝ) ^ m) at hlo_r
  change ((k : ℝ) - 2) * ((δ : ℝ) / (k : ℝ)) <
    (3 * (m : ℝ) - (d : ℝ) + 0.1) * Real.log 2 at hhi_r
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk_ge : (201 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2m_pos : (0 : ℝ) < (2 : ℝ) ^ m := by positivity
  have hδR : (δ : ℝ) = (k : ℝ) - (2 : ℝ) ^ m := by dsimp [δ]; push_cast; rfl
  have hδ_hi_rough : (δ : ℝ) < 2.11 * (m : ℝ) + 0.1 := by
    have h1 : (δ : ℝ) * (((k : ℝ) - 2) / (k : ℝ)) < (3 * (m : ℝ) + 0.1) * Real.log 2 := by
      have : ((k : ℝ) - 2) * ((δ : ℝ) / (k : ℝ)) = (δ : ℝ) * (((k : ℝ) - 2) / (k : ℝ)) := by ring
      nlinarith only [hhi_r, this, Nat.cast_nonneg (α := ℝ) d, log_two_gt]
    by_cases hδ0 : (δ : ℝ) ≤ 0
    · linarith [Nat.cast_nonneg (α := ℝ) m]
    · push Not at hδ0
      have hfrac : (199 / 201 : ℝ) ≤ ((k : ℝ) - 2) / (k : ℝ) := by
        rw [div_le_div_iff₀ (by norm_num) hk_pos]; linarith
      nlinarith only [h1, mul_le_mul_of_nonneg_left hfrac hδ0.le,
        Nat.cast_nonneg (α := ℝ) m, log_two_lt]
  have hδ_le_2m6 : δ ≤ 2 * (m : ℤ) + 6 := by
    have hm55R : (m : ℝ) ≤ 55 := by exact_mod_cast hm55
    have hZ : δ < 2 * (m : ℤ) + 7 := by
      exact_mod_cast (by push_cast; linarith : (δ : ℝ) < ((2 * (m : ℤ) + 7 : ℤ) : ℝ))
    omega
  have hδ_le_2m2 : m ≤ 15 → δ ≤ 2 * (m : ℤ) + 2 := fun hm15 ↦ by
    have hm15R : (m : ℝ) ≤ 15 := by exact_mod_cast hm15
    have hZ : δ < 2 * (m : ℤ) + 3 := by
      exact_mod_cast (by push_cast; linarith : (δ : ℝ) < ((2 * (m : ℤ) + 3 : ℤ) : ℝ))
    omega
  have hd_le : d ≤ 3 * m + 2 := by
    have h2a_lt := two_pow_padicValInt_kGenLucasCongFactor_lt_four_mul_cube hk hr3
      (Nat.le_of_lt_succ (Nat.mod_lt n (by omega))) (m_lt_three_log_k hk hn_hi)
    have h2m_ge : (256 : ℤ) ≤ (2 : ℤ) ^ m := by
      linarith [pow_right_mono₀ (by norm_num : (1 : ℤ) ≤ 2) hm8]
    have hk_nat : 2 * k < 3 * 2 ^ m := by
      exact_mod_cast (by dsimp [δ] at hδ_le_2m6; omega : 2 * (k : ℤ) < 3 * (2 : ℤ) ^ m)
    have h1 := Nat.pow_lt_pow_left hk_nat (by omega : 3 ≠ 0)
    rw [mul_pow, mul_pow, ← pow_mul, mul_comm m 3] at h1
    have hpow2 : 2 ^ (3 * m + 4) = 16 * 2 ^ (3 * m) := by rw [pow_add]; ring
    change 2 ^ a < 4 * k ^ 3 at h2a_lt
    have ha_lt : a < 3 * m + 4 :=
      (Nat.pow_lt_pow_iff_right (by omega : 1 < 2)).mp
        (by norm_num at h1; omega)
    omega
  have hδ_ge_neg3 : -3 ≤ δ := by
    by_contra hlt; push Not at hlt
    have hδ_neg : (δ : ℝ) < 0 := by exact_mod_cast (by omega : δ < 0)
    have h2m_256 : (256 : ℝ) ≤ (2 : ℝ) ^ m := by
      linarith [pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2) hm8]
    have hk2_r1 : (2 / 5 : ℝ) * (2 : ℝ) ^ m < (k : ℝ) - 2 := by
      by_cases hm8_eq : m = 8
      · rw [hm8_eq]; norm_num; linarith
      · have : (512 : ℝ) ≤ (2 : ℝ) ^ m := by
          linarith [pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2) (by omega : 9 ≤ m)]
        have : (-300 : ℝ) < (δ : ℝ) := by exact_mod_cast (abs_lt.mp habs_δ).1
        linarith
    have hd_R : (d : ℝ) ≤ 3 * (m : ℝ) + 2 := by exact_mod_cast hd_le
    have hlhs_gt : (-3 : ℝ) < ((k : ℝ) - 2) * ((δ : ℝ) / (2 : ℝ) ^ m) := by
      have : (-4.3 : ℝ) * Real.log 2 ≤ (3 * (m : ℝ) - (d : ℝ) - 2.3) * Real.log 2 := by
        nlinarith only [hd_R, log_two_gt]
      linarith [log_two_lt]
    have hstep : ∀ c : ℝ, c * (2 : ℝ) ^ m < (k : ℝ) - 2 → (-3 : ℝ) < c * (δ : ℝ) := fun c hc ↦ by
      have hmul := mul_lt_mul_of_neg_right hc (div_neg_of_neg_of_pos hδ_neg h2m_pos)
      have : (c * (2 : ℝ) ^ m) * ((δ : ℝ) / (2 : ℝ) ^ m) = c * (δ : ℝ) := by field_simp
      linarith
    have hstep1 := hstep (2 / 5) hk2_r1
    have hδ_ge7 : (-7 : ℝ) ≤ (δ : ℝ) := by
      have hZ : (-8 : ℤ) < δ := by exact_mod_cast (by linarith : (-8 : ℝ) < (δ : ℝ))
      exact_mod_cast (by omega : (-7 : ℤ) ≤ δ)
    have hstep2 := hstep (9 / 10) (by linarith)
    have : (δ : ℝ) ≤ -4 := by exact_mod_cast (by omega : δ ≤ -4)
    linarith
  have hX_approx : |((3 * (m : ℤ) - (d : ℤ) : ℤ) : ℝ) * (Real.log 2 - 0.69315)| < 0.002 := by
    have hX_abs : |((3 * (m : ℤ) - (d : ℤ) : ℤ) : ℝ)| ≤ 167 :=
      abs_le.mpr ⟨by exact_mod_cast (by omega : (-167 : ℤ) ≤ 3 * (m : ℤ) - (d : ℤ)),
        by exact_mod_cast (by omega : 3 * (m : ℤ) - (d : ℤ) ≤ 167)⟩
    have herr : |Real.log 2 - 0.69315| < 0.00001 := by
      rw [abs_lt]; constructor <;> linarith [log_two_gt, log_two_lt]
    rw [abs_mul]; nlinarith only [hX_abs, herr, abs_nonneg ((3 * (m : ℤ) - (d : ℤ) : ℤ) : ℝ)]
  have hX_lo : (3 * (m : ℝ) - (d : ℝ)) * 0.69315 - 0.002 <
      (3 * (m : ℝ) - (d : ℝ)) * Real.log 2 := by
    have := (abs_lt.mp hX_approx).1; push_cast at this; linarith
  have hX_hi : (3 * (m : ℝ) - (d : ℝ)) * Real.log 2 <
      (3 * (m : ℝ) - (d : ℝ)) * 0.69315 + 0.002 := by
    have := (abs_lt.mp hX_approx).2; push_cast at this; linarith
  have hrew_hi : ((k : ℝ) - 2) * ((δ : ℝ) / (2 : ℝ) ^ m) =
      (δ : ℝ) + (δ : ℝ) * ((δ : ℝ) - 2) / (2 : ℝ) ^ m := by
    rw [show (k : ℝ) - 2 = (2 : ℝ) ^ m + ((δ : ℝ) - 2) by linarith]; field_simp
  have hrew_lo : ((k : ℝ) - 2) * ((δ : ℝ) / (k : ℝ)) = (δ : ℝ) - 2 * (δ : ℝ) / (k : ℝ) := by
    field_simp
  have hδ_loR : (-3 : ℝ) ≤ (δ : ℝ) := by exact_mod_cast hδ_ge_neg3
  refine ⟨hd_le, hδ_ge_neg3, hδ_le_2m6, ?_, ?_⟩
  · intro hm15
    have hδ_le := hδ_le_2m2 hm15
    have herr_hi : (δ : ℝ) * ((δ : ℝ) - 2) / (2 : ℝ) ^ m < 1.2 := by
      rw [div_lt_iff₀ h2m_pos]
      have hδ_hiR : (δ : ℝ) ≤ 2 * (m : ℝ) + 2 := by exact_mod_cast hδ_le
      have hm0 : (8 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm8
      have hq : (δ : ℝ) * ((δ : ℝ) - 2) ≤ (2 * (m : ℝ) + 2) * (2 * (m : ℝ)) := by
        nlinarith only [hδ_loR, hδ_hiR, hm0]
      have hR : ((2 * m + 2) * (2 * m) * 5 : ℝ) < (6 * 2 ^ m : ℝ) := by
        exact_mod_cast (by interval_cases m <;> norm_num : (2 * m + 2) * (2 * m) * 5 < 6 * 2 ^ m)
      linarith
    have herr_lo : 2 * (δ : ℝ) / (k : ℝ) < 0.32 := by
      rw [div_lt_iff₀ hk_pos]; have : (δ : ℝ) ≤ 32 := by exact_mod_cast (by omega : δ ≤ 32)
      linarith
    have hlo_R : (3 * (m : ℝ) - (d : ℝ)) * 0.69315 - 2.85 < (δ : ℝ) := by linarith [log_two_lt]
    have hhi_R : (δ : ℝ) < (3 * (m : ℝ) - (d : ℝ)) * 0.69315 + 0.4 := by linarith [log_two_lt]
    refine ⟨hδ_le, ?_, ?_⟩
    · exact (by exact_mod_cast (by push_cast; linarith :
          ((69315 * (3 * (m : ℤ) - (d : ℤ)) - 285000 : ℤ) : ℝ) < ((100000 * δ : ℤ) : ℝ)) :
        69315 * (3 * (m : ℤ) - (d : ℤ)) - 285000 < 100000 * δ)
    · exact (by exact_mod_cast (by push_cast; linarith :
          ((100000 * δ : ℤ) : ℝ) < ((69315 * (3 * (m : ℤ) - (d : ℤ)) + 40000 : ℤ) : ℝ)) :
        100000 * δ < 69315 * (3 * (m : ℤ) - (d : ℤ)) + 40000)
  · intro hm16
    have h2m_ge : (65536 : ℝ) ≤ (2 : ℝ) ^ m := by
      linarith [pow_right_mono₀ (by norm_num : (1 : ℝ) ≤ 2) hm16]
    have hδ_hiR : (δ : ℝ) ≤ 116 := by exact_mod_cast (by omega : δ ≤ 116)
    have herr_hi : (δ : ℝ) * ((δ : ℝ) - 2) / (2 : ℝ) ^ m < 0.21 := by
      rw [div_lt_iff₀ h2m_pos]; nlinarith only [h2m_ge, hδ_loR, hδ_hiR]
    have herr_lo : 2 * (δ : ℝ) / (k : ℝ) < 0.01 := by rw [div_lt_iff₀ hk_pos]; linarith
    have hlo_R : (3 * (m : ℝ) - (d : ℝ)) * 0.69315 - 1.82 < (δ : ℝ) := by linarith [log_two_lt]
    have hhi_R : (δ : ℝ) < (3 * (m : ℝ) - (d : ℝ)) * 0.69315 + 0.09 := by linarith [log_two_lt]
    refine ⟨?_, ?_⟩
    · exact (by exact_mod_cast (by push_cast; linarith :
          ((69315 * (3 * (m : ℤ) - (d : ℤ)) - 182000 : ℤ) : ℝ) < ((100000 * δ : ℤ) : ℝ)) :
        69315 * (3 * (m : ℤ) - (d : ℤ)) - 182000 < 100000 * δ)
    · exact (by exact_mod_cast (by push_cast; linarith :
          ((100000 * δ : ℤ) : ℝ) < ((69315 * (3 * (m : ℤ) - (d : ℤ)) + 9000 : ℤ) : ℝ)) :
        100000 * δ < 69315 * (3 * (m : ℤ) - (d : ℤ)) + 9000)

end Papers.arxiv_2504_02514
