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

public import Papers.arxiv_2504_02514.Defs

import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Data.Nat.Prime.Basic

/-!
# Diophantine Equation $L_n^{(k)} = |\mathrm{Disc}(g_k)|$: The Cases $r = 1, 2$

This module formalizes Section 6.4 of Batte and Luca (`arXiv:2504.02514v1`), resolving the
Diophantine equation $L_n^{(k)} = \lvert\mathrm{Disc}(g_k)\rvert$ for $k > 200$ when
$n \equiv 1$ or $2 \pmod{k + 1}$.

## Main declarations

- `Papers.arxiv_2504_02514.alphaTwo`: integer parameter
  $\alpha_2(k, m, r) = (-1)^m (k - 1)^2 (4m + 1)$ for $r = 1$ and
  $(-1)^m (k - 1)^2 (4m^2 + 6m + 3)$ otherwise, with `alphaTwo_def`, `alphaTwo_r_eq_one`, and
  `alphaTwo_r_eq_two`.
- `Papers.arxiv_2504_02514.lemma_r_eq_one_or_two_of_bounds`: repaired $r \in \{1, 2\}$ bound
  showing that any solution with $k > 200$ and the upper bound on $n$ satisfies
  $\mathrm{Even}\,k$, $k < 7 \cdot 10^7$, and
  $2^{k - 1} \mid (k + 1)^{k + 1} + \alpha_2(k, m, r)$.
- `Papers.arxiv_2504_02514.errata_lem_ris12_sign_incompatible` and
  `Papers.arxiv_2504_02514.errata_lem_ris12_counterexample_four_six`: formal witnesses documenting
  the parity and sign discrepancies in the compiled statement of `\label{lem:ris12}`.
- `Papers.arxiv_2504_02514.no_solution_of_r_eq_one_or_two_of_bounds`: complete elimination of the
  cases $r \in \{1, 2\}$ for $k > 200$ under the two-sided logarithmic interval for $n$.

## Source correspondence

Formalizes Section 6.4 of Batte and Luca (`arXiv:2504.02514v1`,
`main.tex`, lines 513--583):
- Eq. `(6.9)` (`\label{eq:ABC}`, line 528): `alphaTwo`.
- Lemma 6.3 (`\label{lem:ris12}`, lines 562--570): `lemma_r_eq_one_or_two_of_bounds` (with parity
  and sign repaired; see `errata_lem_ris12_counterexample_four_six` and
  `errata_lem_ris12_sign_incompatible`).
- Finite elimination (`main.tex`, lines 572--583): `no_solution_of_r_eq_one_or_two_of_bounds`.

## Formalization Notes

In the compiled statement of `\label{lem:ris12}` (`arXiv:2504.02514v1`, `main.tex`, lines
562--570):
1. The lemma states "$k$ is odd", whereas line 517 of its own proof correctly notes that $L_n^{(k)}$
   is odd when $r \in \{1, 2\}$, forcing $k$ to be even.
2. The congruence `\eqref{eq:cong}` is stated as $2^{k - 1} \mid \alpha_1^{b_1} - \alpha_2$
   (repeated on line 580), whereas clearing denominators from
   $-(k + 1)^{k + 1} / (k - 1)^2 \equiv (-1)^m c(m, r) \pmod{2^{k - 1}}$ gives
   $2^{k - 1} \mid (k + 1)^{k + 1} + \alpha_2$. For even $k \ge 4$, the two signs are mutually
   incompatible modulo $2^{k - 1}$ (`errata_lem_ris12_sign_incompatible`), as illustrated explicitly
   at $(k, n) = (4, 6)$ (`errata_lem_ris12_counterexample_four_six`).
-/

public section

namespace Papers.arxiv_2504_02514

open PaperLib

/-! ### Definition of $\alpha_2(k, m, r)$ -/

/-- Auxiliary integer $\alpha_2(k, m, r)$ appearing in the $2$-adic congruence for $r \in \{1, 2\}$:
$(-1)^m (k - 1)^2 (4m + 1)$ when $r = 1$, and $(-1)^m (k - 1)^2 (4m^2 + 6m + 3)$ otherwise. -/
def alphaTwo (k m r : ℕ) : ℤ :=
  if r = 1 then
    (-1 : ℤ) ^ m * ((k : ℤ) - 1) ^ 2 * (4 * (m : ℤ) + 1)
  else
    (-1 : ℤ) ^ m * ((k : ℤ) - 1) ^ 2 * (4 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 3)

/-- Definitional unfolding of `alphaTwo`. -/
theorem alphaTwo_def (k m r : ℕ) :
    alphaTwo k m r =
      if r = 1 then
        (-1 : ℤ) ^ m * ((k : ℤ) - 1) ^ 2 * (4 * (m : ℤ) + 1)
      else
        (-1 : ℤ) ^ m * ((k : ℤ) - 1) ^ 2 * (4 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 3) := by
  rfl

/-- Evaluation of `alphaTwo` at $r = 1$. -/
@[simp]
theorem alphaTwo_r_eq_one (k m : ℕ) :
    alphaTwo k m 1 = (-1 : ℤ) ^ m * ((k : ℤ) - 1) ^ 2 * (4 * (m : ℤ) + 1) := by
  simp [alphaTwo_def]

/-- Evaluation of `alphaTwo` at $r = 2$. -/
@[simp]
theorem alphaTwo_r_eq_two (k m : ℕ) :
    alphaTwo k m 2 =
      (-1 : ℤ) ^ m * ((k : ℤ) - 1) ^ 2 * (4 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 3) := by
  simp [alphaTwo_def]

/-! ### Private Algebraic and Analytic Helpers for the Bugeaud--Laurent Bound -/

private lemma even_k_of_r_eq_one_or_two {k n : ℕ} (hsol : IsMainSolution k n)
    (hr : n % (k + 1) = 1 ∨ n % (k + 1) = 2) : Even k := by
  have hk2 : 2 ≤ k := hsol.two_le
  have hodd_L : Odd (Int.kGenLucas k (n : ℤ)) := by
    rw [Int.odd_kGenLucas_iff_mod hk2]
    rcases hr with h1 | h2
    · left; exact_mod_cast h1
    · right; exact_mod_cast h2
  have hodd_D : Odd (Int.kGenFibDiscrNum k) := hsol.eq_kGenFibDiscrNum ▸ hodd_L
  by_contra hnot_even
  have hvD : padicValInt 2 (Int.kGenFibDiscrNum k) = k - 1 := by
    simpa [hnot_even] using lemma_disc_twoAdic hk2
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hdvd : ((2 : ℤ) ^ (k - 1)) ∣ Int.kGenFibDiscrNum k :=
    (padicValInt_dvd_iff (k - 1) (Int.kGenFibDiscrNum k)).mpr (Or.inr hvD.ge)
  have h2dvd : (2 : ℤ) ∣ Int.kGenFibDiscrNum k :=
    dvd_trans (dvd_pow_self (2 : ℤ) (by omega)) hdvd
  obtain ⟨t, ht⟩ := hodd_D
  obtain ⟨q, hq⟩ := h2dvd
  omega

private lemma two_pow_dvd_add_alphaTwo {k n : ℕ} (hsol : IsMainSolution k n)
    (hr : n % (k + 1) = 1 ∨ n % (k + 1) = 2) :
    ((2 : ℤ) ^ (k - 1)) ∣
      ((k : ℤ) + 1) ^ (k + 1) + alphaTwo k (n / (k + 1)) (n % (k + 1)) := by
  have hk2 : 2 ≤ k := hsol.two_le
  set m : ℕ := n / (k + 1)
  set r : ℕ := n % (k + 1)
  have hn_eq : n = r + m * (k + 1) := by
    have hdm := Nat.mod_add_div n (k + 1)
    rw [mul_comm] at hdm
    exact hdm.symm
  have hmod_L :
      ((k : ℤ) - 1) ^ 2 * Int.kGenLucas k (n : ℤ) ≡ alphaTwo k m r [ZMOD (2 : ℤ) ^ (k - 1)] := by
    rcases hr with hr1 | hr2
    · rw [hr1, alphaTwo_r_eq_one]
      have hcong := lemma_twoAdic_r_eq_one hk2 m
      have hn1 : (n : ℤ) = ((1 + m * (k + 1) : ℕ) : ℤ) := by
        rw [hn_eq, hr1]
      rw [hn1]
      have hmul := hcong.mul_left (((k : ℤ) - 1) ^ 2)
      have hrhs :
          ((k : ℤ) - 1) ^ 2 * ((4 * (m : ℤ) + 1) * (-1 : ℤ) ^ m) =
            (-1 : ℤ) ^ m * ((k : ℤ) - 1) ^ 2 * (4 * (m : ℤ) + 1) := by ring
      rwa [hrhs] at hmul
    · rw [hr2, alphaTwo_r_eq_two]
      have hcong0 := lemma_twoAdic_r_eq_two hk2 m
      have hdvd_pow : ((2 : ℤ) ^ (k - 1)) ∣ ((2 : ℤ) ^ k) :=
        pow_dvd_pow (2 : ℤ) (Nat.sub_le k 1)
      have hcong : Int.kGenLucas k (2 + m * (k + 1) : ℕ) ≡
          (4 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 3) * (-1 : ℤ) ^ m [ZMOD (2 : ℤ) ^ (k - 1)] :=
        hcong0.of_dvd hdvd_pow
      have hn2 : (n : ℤ) = ((2 + m * (k + 1) : ℕ) : ℤ) := by
        rw [hn_eq, hr2]
      rw [hn2]
      have hmul := hcong.mul_left (((k : ℤ) - 1) ^ 2)
      have hrhs :
          ((k : ℤ) - 1) ^ 2 * ((4 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 3) * (-1 : ℤ) ^ m) =
            (-1 : ℤ) ^ m * ((k : ℤ) - 1) ^ 2 * (4 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 3) := by ring
      rwa [hrhs] at hmul
  have hid := hsol.mul_sub_one_sq_eq
  rw [hid] at hmod_L
  have hsub : ((2 : ℤ) ^ (k - 1)) ∣
      (alphaTwo k m r - ((2 : ℤ) ^ (k + 1) * (k : ℤ) ^ k - ((k : ℤ) + 1) ^ (k + 1))) :=
    hmod_L.dvd
  have hpow_dvd : ((2 : ℤ) ^ (k - 1)) ∣ ((2 : ℤ) ^ (k + 1) * (k : ℤ) ^ k) :=
    dvd_mul_of_dvd_left (pow_dvd_pow (2 : ℤ) (by omega)) _
  have hsum : ((2 : ℤ) ^ (k - 1)) ∣
      ((alphaTwo k m r - ((2 : ℤ) ^ (k + 1) * (k : ℤ) ^ k - ((k : ℤ) + 1) ^ (k + 1))) +
        (2 : ℤ) ^ (k + 1) * (k : ℤ) ^ k) :=
    dvd_add hsub hpow_dvd
  have hring :
      (alphaTwo k m r - ((2 : ℤ) ^ (k + 1) * (k : ℤ) ^ k - ((k : ℤ) + 1) ^ (k + 1))) +
          (2 : ℤ) ^ (k + 1) * (k : ℤ) ^ k =
        ((k : ℤ) + 1) ^ (k + 1) + alphaTwo k m r := by ring
  rwa [hring] at hsum

private lemma odd_alphaTwo {k m r : ℕ} (heven : Even k) :
    ¬ (2 : ℤ) ∣ alphaTwo k m r := by
  obtain ⟨t, rfl⟩ := heven
  have hpow : (-1 : ℤ) ^ m = 1 ∨ (-1 : ℤ) ^ m = -1 := neg_one_pow_eq_or ℤ m
  rw [alphaTwo_def]
  split_ifs
  · rcases hpow with h | h <;> rw [h]
    · have hring : 1 * (((t + t : ℕ) : ℤ) - 1) ^ 2 * (4 * (m : ℤ) + 1) =
          2 * (2 * ((t : ℤ) ^ 2 - (t : ℤ)) * (4 * (m : ℤ) + 1) + 2 * (m : ℤ)) + 1 := by
        push_cast; ring
      rw [hring]; omega
    · have hring : (-1) * (((t + t : ℕ) : ℤ) - 1) ^ 2 * (4 * (m : ℤ) + 1) =
          2 * (-(2 * ((t : ℤ) ^ 2 - (t : ℤ)) * (4 * (m : ℤ) + 1) + 2 * (m : ℤ) + 1)) + 1 := by
        push_cast; ring
      rw [hring]; omega
  · rcases hpow with h | h <;> rw [h]
    · have hring : 1 * (((t + t : ℕ) : ℤ) - 1) ^ 2 * (4 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 3) =
          2 * (2 * ((t : ℤ) ^ 2 - (t : ℤ)) * (4 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 3) +
            (2 * (m : ℤ) ^ 2 + 3 * (m : ℤ) + 1)) + 1 := by push_cast; ring
      rw [hring]; omega
    · have hring : (-1) * (((t + t : ℕ) : ℤ) - 1) ^ 2 * (4 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 3) =
          2 * (-(2 * ((t : ℤ) ^ 2 - (t : ℤ)) * (4 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 3) +
            (2 * (m : ℤ) ^ 2 + 3 * (m : ℤ) + 2))) + 1 := by push_cast; ring
      rw [hring]; omega

private lemma abs_alphaTwo_eq (k m r : ℕ) :
    |alphaTwo k m r| =
      if r = 1 then
        ((k : ℤ) - 1) ^ 2 * (4 * (m : ℤ) + 1)
      else
        ((k : ℤ) - 1) ^ 2 * (4 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 3) := by
  rw [alphaTwo_def]
  split_ifs
  · rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)]
  · rw [abs_mul, abs_mul, abs_pow, abs_neg, abs_one, one_pow, one_mul,
      abs_of_nonneg (sq_nonneg _), abs_of_nonneg (by positivity)]

private lemma isMulIndepPair_k_add_one_alphaTwo {k m r : ℕ} (hk : 4 ≤ k) (heven : Even k) :
    Rat.IsMulIndepPair (((k : ℤ) + 1 : ℤ) : ℚ) ((alphaTwo k m r : ℤ) : ℚ) := by
  have hk1_ne : k - 1 ≠ 1 := by omega
  obtain ⟨p, hp_prime, hp_dvd⟩ := Nat.exists_prime_and_dvd hk1_ne
  have hp_odd : p ≠ 2 := by
    intro hp2
    subst hp2
    obtain ⟨t, rfl⟩ := heven
    omega
  have hp_dvd_a2 : p ∣ (alphaTwo k m r).natAbs := by
    have hZ : (p : ℤ) ∣ ((k : ℤ) - 1) := by
      have : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
      rw [← this]
      exact Int.natCast_dvd_natCast.mpr hp_dvd
    have hZ2 : (p : ℤ) ∣ ((k : ℤ) - 1) ^ 2 := dvd_pow hZ (by decide)
    have hZa : (p : ℤ) ∣ alphaTwo k m r := by
      rw [alphaTwo_def]
      split_ifs
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hZ2 _) _
      · exact dvd_mul_of_dvd_left (dvd_mul_of_dvd_right hZ2 _) _
    exact Int.natCast_dvd.mp hZa
  have hp_ndvd_k1 : ¬ p ∣ (((k : ℤ) + 1).natAbs) := by
    intro hd
    have hd' : p ∣ k + 1 := by
      have hna : ((k : ℤ) + 1).natAbs = k + 1 := by omega
      rwa [hna] at hd
    have h2 : p ∣ (k + 1) - (k - 1) := Nat.dvd_sub hd' hp_dvd
    have hsub : (k + 1) - (k - 1) = 2 := by omega
    rw [hsub] at h2
    have := (Nat.prime_dvd_prime_iff_eq hp_prime Nat.prime_two).mp h2
    exact hp_odd this
  have ha_ne : ((k : ℤ) + 1) ≠ 0 := by omega
  have ha1 : |((k : ℤ) + 1)| ≠ 1 := by
    rw [abs_of_nonneg (by omega)]; omega
  have habs_a2 : 9 ≤ |alphaTwo k m r| := by
    rw [abs_alphaTwo_eq]
    have hsq : (9 : ℤ) ≤ ((k : ℤ) - 1) ^ 2 := by nlinarith
    split_ifs
    · have hc : (1 : ℤ) ≤ 4 * (m : ℤ) + 1 := by omega
      nlinarith
    · have hc : (3 : ℤ) ≤ 4 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 3 := by nlinarith
      nlinarith
  have hb_ne : alphaTwo k m r ≠ 0 := by
    intro h0; rw [h0, abs_zero] at habs_a2; omega
  have hb1 : |alphaTwo k m r| ≠ 1 := by omega
  exact Rat.isMulIndepPair_intCast_of_exists_prime_dvd ha_ne hb_ne ha1 hb1
    ⟨p, hp_prime, Or.inr ⟨hp_dvd_a2, hp_ndvd_k1⟩⟩

private lemma k_add_one_pow_add_alphaTwo_ne_zero {k m r : ℕ} (hk : 4 ≤ k) (heven : Even k) :
    ((k : ℤ) + 1) ^ (k + 1) + alphaTwo k m r ≠ 0 := by
  have hind := isMulIndepPair_k_add_one_alphaTwo (m := m) (r := r) hk heven
  have hind' : Rat.IsMulIndepPair (((k : ℤ) + 1 : ℤ) : ℚ) ((-alphaTwo k m r : ℤ) : ℚ) := by
    rw [Int.cast_neg, Rat.isMulIndepPair_neg_right_iff]
    exact hind
  have hq := hind'.pow_sub_pow_ne_zero (b₁ := k + 1) (by omega) 1
  intro h0
  apply hq
  have hcast : (((((k : ℤ) + 1) ^ (k + 1) + alphaTwo k m r : ℤ) : ℚ)) = 0 := by
    exact_mod_cast h0
  push_cast at hcast
  simpa [pow_one, sub_neg_eq_add] using hcast

private lemma real_log_le_div_eight {x : ℝ} (hx : 200 ≤ x) :
    Real.log x ≤ x / 8 := by
  have hx_pos : 0 < x := by linarith
  have hexp : x < Real.exp (x / 8) := by
    have hsum := Real.sum_le_exp_of_nonneg (x := x / 8) (by linarith) 3
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
      Nat.cast_one, pow_zero, pow_one, zero_add, div_one] at hsum
    nlinarith
  exact (Real.log_le_iff_le_exp hx_pos).mpr hexp.le

private lemma abs_alphaTwo_lt_k_pow_four {k n : ℕ} (hk : 200 < k)
    (hn_hi : (n : ℝ) < (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 + 2.3) :
    |(alphaTwo k (n / (k + 1)) (n % (k + 1)) : ℝ)| < (k : ℝ) ^ (4 : ℕ) := by
  set m : ℕ := n / (k + 1)
  set r : ℕ := n % (k + 1)
  have hkR : (201 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2_lo : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogk_le : Real.log (k : ℝ) ≤ (k : ℝ) / 8 := real_log_le_div_eight (by linarith)
  have hm_mul : (m : ℝ) * ((k : ℝ) + 1) ≤ (n : ℝ) := by
    have : m * (k + 1) ≤ n := Nat.div_mul_le_self n (k + 1)
    exact_mod_cast this
  have hdiv_le : ((k : ℝ) - 2) * Real.log (k : ℝ) / Real.log 2 ≤
      ((k : ℝ) - 2) * ((k : ℝ) / 8) / 0.693 := by
    have hnum : ((k : ℝ) - 2) * Real.log (k : ℝ) ≤ ((k : ℝ) - 2) * ((k : ℝ) / 8) :=
      mul_le_mul_of_nonneg_left hlogk_le (by linarith)
    have h1 : ((k : ℝ) - 2) * Real.log (k : ℝ) / Real.log 2 ≤
        ((k : ℝ) - 2) * ((k : ℝ) / 8) / Real.log 2 :=
      div_le_div_of_nonneg_right hnum (by linarith)
    have hnn : 0 ≤ ((k : ℝ) - 2) * ((k : ℝ) / 8) := by nlinarith
    exact h1.trans (div_le_div_of_nonneg_left hnn (by norm_num) hlog2_lo.le)
  have hm_lt : (m : ℝ) < (k : ℝ) / 4 := by
    have h1 : (m : ℝ) * ((k : ℝ) + 1) < (k : ℝ) + ((k : ℝ) - 2) * ((k : ℝ) / 8) / 0.693 + 2.3 :=
      lt_of_le_of_lt hm_mul (lt_of_lt_of_le hn_hi (by linarith))
    have h2 : (k : ℝ) + ((k : ℝ) - 2) * ((k : ℝ) / 8) / 0.693 + 2.3 <
        ((k : ℝ) / 4) * ((k : ℝ) + 1) := by
      have hdiff : ((k : ℝ) / 4) * ((k : ℝ) + 1) -
          ((k : ℝ) + ((k : ℝ) - 2) * ((k : ℝ) / 8) / 0.693 + 2.3) =
          (0.25 - 1 / (8 * 0.693)) * (k : ℝ) ^ 2 + (1 / (4 * 0.693) - 0.75) * (k : ℝ) - 2.3 := by
        ring
      have hpos : 0 < (0.25 - 1 / (8 * 0.693)) * (k : ℝ) ^ 2 +
          (1 / (4 * 0.693) - 0.75) * (k : ℝ) - 2.3 := by nlinarith
      linarith
    have h3 : (m : ℝ) * ((k : ℝ) + 1) < ((k : ℝ) / 4) * ((k : ℝ) + 1) := h1.trans h2
    exact lt_of_mul_lt_mul_right h3 (by linarith)
  have hcast_abs : |(alphaTwo k m r : ℝ)| = ((|alphaTwo k m r| : ℤ) : ℝ) :=
    (Int.cast_abs (a := alphaTwo k m r)).symm
  rw [hcast_abs, abs_alphaTwo_eq]
  have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
  have hc_lt : 4 * (m : ℝ) ^ 2 + 6 * (m : ℝ) + 3 < (k : ℝ) ^ 2 := by nlinarith
  have hsq_lt : ((k : ℝ) - 1) ^ 2 < (k : ℝ) ^ 2 := by nlinarith
  split_ifs
  · push_cast
    have hc1 : 4 * (m : ℝ) + 1 ≤ 4 * (m : ℝ) ^ 2 + 6 * (m : ℝ) + 3 := by nlinarith
    have hc1_lt : 4 * (m : ℝ) + 1 < (k : ℝ) ^ 2 := hc1.trans_lt hc_lt
    have hmul : ((k : ℝ) - 1) ^ 2 * (4 * (m : ℝ) + 1) < (k : ℝ) ^ 2 * (k : ℝ) ^ 2 :=
      mul_lt_mul'' hsq_lt hc1_lt (sq_nonneg _) (by positivity)
    linarith [show (k : ℝ) ^ 2 * (k : ℝ) ^ 2 = (k : ℝ) ^ (4 : ℕ) by ring]
  · push_cast
    have hmul : ((k : ℝ) - 1) ^ 2 * (4 * (m : ℝ) ^ 2 + 6 * (m : ℝ) + 3) <
        (k : ℝ) ^ 2 * (k : ℝ) ^ 2 :=
      mul_lt_mul'' hsq_lt hc_lt (sq_nonneg _) (by positivity)
    linarith [show (k : ℝ) ^ 2 * (k : ℝ) ^ 2 = (k : ℝ) ^ (4 : ℕ) by ring]

private lemma bugeaudLaurent_rhs_lt_k_sub_one {k : ℕ} (hk : 7 * 10 ^ 7 ≤ k) :
    Real.bugeaudLaurentRHS 2 1 ((k : ℝ) + 1) ((k : ℝ) ^ (4 : ℕ)) (k + 1) 1 < (k : ℝ) - 1 := by
  have hkR : (70000000 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) + 1 := by linarith
  have hlog2_lo : (0.69314718 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < (0.69314719 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  -- Lower bound on log(7 * 10^7) via 2^26 < 7 * 10^7
  have hlog_k0_lo : (18 : ℝ) < Real.log (70000000 : ℝ) := by
    have h26 : ((2 : ℝ) ^ (26 : ℕ)) < 70000000 := by norm_num
    have hlog26 : Real.log ((2 : ℝ) ^ (26 : ℕ)) < Real.log (70000000 : ℝ) :=
      Real.log_lt_log (by positivity) h26
    rw [Real.log_pow] at hlog26
    norm_num at hlog26
    linarith
  -- Upper bound on log(7 * 10^7) via 7 * 10^7 / 2^26 = 1 + 2891136 / 67108864
  have hlog_k0_hi : Real.log (70000000 : ℝ) < (18.07 : ℝ) := by
    have heq : (70000000 : ℝ) = (2 : ℝ) ^ (26 : ℕ) * ((70000000 : ℝ) / (2 : ℝ) ^ (26 : ℕ)) := by
      ring
    rw [heq, Real.log_mul (by positivity) (by positivity), Real.log_pow]
    have hsub := Real.log_le_sub_one_of_pos (x := (70000000 : ℝ) / (2 : ℝ) ^ (26 : ℕ))
      (by positivity)
    norm_num at hsub ⊢
    linarith
  -- Introduce y = log(k / 70000000) >= 0 so k = 70000000 * exp y
  set y : ℝ := Real.log ((k : ℝ) / 70000000)
  have hy_nn : 0 ≤ y := Real.log_nonneg (by linarith)
  have hlogk_eq : Real.log (k : ℝ) = Real.log (70000000 : ℝ) + y := by
    have hy_eq : y = Real.log (k : ℝ) - Real.log (70000000 : ℝ) :=
      Real.log_div hk_pos.ne' (by norm_num)
    linarith
  have hlogk_lo : (18 : ℝ) < Real.log (k : ℝ) := by linarith
  have hlogk_hi : Real.log (k : ℝ) < 18.07 + y := by linarith
  have hlogk1_hi : Real.log ((k : ℝ) + 1) < 18.1 + y := by
    have hdiv : ((k : ℝ) + 1) = (k : ℝ) * (1 + 1 / (k : ℝ)) := by field_simp
    rw [hdiv, Real.log_mul hk_pos.ne' (by positivity)]
    have h1 : Real.log (1 + 1 / (k : ℝ)) ≤ 1 / (k : ℝ) := by
      linarith [Real.log_le_sub_one_of_pos (x := 1 + 1 / (k : ℝ)) (by positivity)]
    have h2 : 1 / (k : ℝ) < 0.03 := by
      rw [div_lt_iff₀ hk_pos]; linarith
    linarith
  have hlogk1_lo : (18 : ℝ) < Real.log ((k : ℝ) + 1) :=
    hlogk_lo.trans (Real.log_lt_log hk_pos (by linarith))
  -- Upper bound on b' = (k + 1) / (4 * log k) + 1 / log(k + 1) < k / 70
  have hlogA2_eq : Real.log ((k : ℝ) ^ (4 : ℕ)) = 4 * Real.log (k : ℝ) := by
    rw [Real.log_pow]; norm_num
  have hbp_lt : Real.bugeaudLaurentCoeffBound (k + 1) 1 ((k : ℝ) + 1) ((k : ℝ) ^ (4 : ℕ)) <
      (k : ℝ) / 70 := by
    rw [Real.bugeaudLaurentCoeffBound_def, hlogA2_eq]
    push_cast
    have ht1 : ((k : ℝ) + 1) / (4 * Real.log (k : ℝ)) < ((k : ℝ) + 1) / 72 := by
      exact div_lt_div_of_pos_left (by linarith) (by norm_num) (by linarith)
    have ht2 : (1 : ℝ) / Real.log ((k : ℝ) + 1) < 1 / 18 := by
      exact div_lt_div_of_pos_left one_pos (by norm_num) hlogk1_lo
    linarith
  have hbp_pos : 0 < Real.bugeaudLaurentCoeffBound (k + 1) 1 ((k : ℝ) + 1) ((k : ℝ) ^ (4 : ℕ)) := by
    apply Real.bugeaudLaurentCoeffBound_pos (Or.inl (by omega))
    · linarith
    · have : (1 : ℝ) ^ (4 : ℕ) < (k : ℝ) ^ (4 : ℕ) :=
        pow_lt_pow_left₀ (by linarith) zero_le_one (by decide)
      simpa using this
  -- Upper bound on log b' + log(log 2) + 0.4 < 14 + y
  have hlog_1e6_lt : Real.log (1000000 : ℝ) < 13.87 := by
    have h20 : (1000000 : ℝ) < (2 : ℝ) ^ (20 : ℕ) := by norm_num
    have hlt := Real.log_lt_log (by norm_num) h20
    rw [Real.log_pow] at hlt
    norm_num at hlt
    linarith
  have hlog_log2_lt : Real.log (Real.log 2) < -0.3 := by
    linarith [Real.log_le_sub_one_of_pos hlog2_pos]
  have hlog_bp_lt :
      Real.log (Real.bugeaudLaurentCoeffBound (k + 1) 1 ((k : ℝ) + 1) ((k : ℝ) ^ (4 : ℕ))) +
        Real.log (Real.log 2) + 0.4 < 14 + y := by
    have h1 : Real.log (Real.bugeaudLaurentCoeffBound (k + 1) 1 ((k : ℝ) + 1)
          ((k : ℝ) ^ (4 : ℕ))) < Real.log ((k : ℝ) / 70) :=
      Real.log_lt_log hbp_pos hbp_lt
    have h2 : (k : ℝ) / 70 = 1000000 * ((k : ℝ) / 70000000) := by ring
    rw [h2, Real.log_mul (by norm_num) (by positivity)] at h1
    linarith
  have hB_lt : Real.bugeaudLaurentLogBound 2 (k + 1) 1 ((k : ℝ) + 1) ((k : ℝ) ^ (4 : ℕ)) <
      14 + y := by
    rw [Real.bugeaudLaurentLogBound_def]
    simp only [Nat.cast_ofNat]
    exact max_lt hlog_bp_lt (max_lt (by linarith) (by linarith))
  have hB_nn : 0 ≤ Real.bugeaudLaurentLogBound 2 (k + 1) 1 ((k : ℝ) + 1) ((k : ℝ) ^ (4 : ℕ)) :=
    (Real.bugeaudLaurentLogBound_pos 2 (k + 1) 1 ((k : ℝ) + 1) ((k : ℝ) ^ (4 : ℕ))).le
  -- Bound the constant 48 * 4 / (log 2)^4 < 832
  have hconst_lt : 24 * (2 : ℝ) * (1 : ℝ) / (((2 : ℝ) - 1) * (Real.log 2) ^ 4) * 4 < 832 := by
    have hlog2_4 : (0.2308 : ℝ) < (Real.log 2) ^ 4 := by
      have h1 : (0.69314718 : ℝ) ^ 4 < (Real.log 2) ^ 4 :=
        pow_lt_pow_left₀ hlog2_lo (by norm_num) (by decide)
      norm_num at h1
      linarith
    have hpow_pos : 0 < (Real.log 2) ^ 4 := pow_pos hlog2_pos 4
    have hsimp : 24 * (2 : ℝ) * (1 : ℝ) / (((2 : ℝ) - 1) * (Real.log 2) ^ 4) * 4 =
        192 / (Real.log 2) ^ 4 := by ring
    rw [hsimp, div_lt_iff₀ hpow_pos]
    linarith
  -- Combine into RHS < 832 * (14 + y)^2 * (18.1 + y)^2
  have hrhs_lt :
      Real.bugeaudLaurentRHS 2 1 ((k : ℝ) + 1) ((k : ℝ) ^ (4 : ℕ)) (k + 1) 1 <
        832 * (14 + y) ^ 2 * (18.1 + y) ^ 2 := by
    rw [Real.bugeaudLaurentRHS_def, hlogA2_eq]
    simp only [Nat.cast_ofNat, Nat.cast_one]
    have hB2_lt : (Real.bugeaudLaurentLogBound 2 (k + 1) 1 ((k : ℝ) + 1)
          ((k : ℝ) ^ (4 : ℕ))) ^ 2 < (14 + y) ^ 2 :=
      pow_lt_pow_left₀ hB_lt hB_nn (by decide)
    have hL_lt : Real.log ((k : ℝ) + 1) * Real.log (k : ℝ) < (18.1 + y) ^ 2 := by
      have h1 : Real.log (k : ℝ) < 18.1 + y := by linarith
      have hmul := mul_lt_mul'' hlogk1_hi h1 (by linarith) (by linarith)
      linarith [show (18.1 + y) * (18.1 + y) = (18.1 + y) ^ 2 by ring]
    have hconst_pos :
        0 < 24 * (2 : ℝ) * (1 : ℝ) / (((2 : ℝ) - 1) * (Real.log 2) ^ 4) * 4 := by positivity
    have hrearr :
        24 * (2 : ℝ) * (1 : ℝ) / (((2 : ℝ) - 1) * (Real.log 2) ^ 4) *
            (Real.bugeaudLaurentLogBound 2 (k + 1) 1 ((k : ℝ) + 1) ((k : ℝ) ^ (4 : ℕ))) ^ 2 *
            Real.log ((k : ℝ) + 1) * (4 * Real.log (k : ℝ)) =
          (24 * (2 : ℝ) * (1 : ℝ) / (((2 : ℝ) - 1) * (Real.log 2) ^ 4) * 4) *
            ((Real.bugeaudLaurentLogBound 2 (k + 1) 1 ((k : ℝ) + 1) ((k : ℝ) ^ (4 : ℕ))) ^ 2 *
              (Real.log ((k : ℝ) + 1) * Real.log (k : ℝ))) := by ring
    rw [hrearr]
    have hprod_lt :
        (Real.bugeaudLaurentLogBound 2 (k + 1) 1 ((k : ℝ) + 1) ((k : ℝ) ^ (4 : ℕ))) ^ 2 *
            (Real.log ((k : ℝ) + 1) * Real.log (k : ℝ)) <
          (14 + y) ^ 2 * (18.1 + y) ^ 2 :=
      mul_lt_mul'' hB2_lt hL_lt (sq_nonneg _) (by nlinarith)
    have hfinal := mul_lt_mul'' hconst_lt hprod_lt hconst_pos.le (by positivity)
    linarith [show 832 * ((14 + y) ^ 2 * (18.1 + y) ^ 2) =
      832 * (14 + y) ^ 2 * (18.1 + y) ^ 2 by ring]
  -- Compare 832 * (14 + y)^2 * (18.1 + y)^2 < 70000000 * exp y - 1 = k - 1 via degree-4 Taylor sum
  have hexp_eq : (k : ℝ) = 70000000 * Real.exp y := by
    rw [Real.exp_log (by positivity)]
    ring
  have htaylor : 1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24 ≤ Real.exp y := by
    have hsum := Real.sum_le_exp_of_nonneg hy_nn 5
    simp only [Finset.sum_range_succ, Finset.sum_range_zero, Nat.factorial,
      Nat.cast_one, pow_zero, pow_one, zero_add, div_one] at hsum
    linarith
  have hpoly : 832 * (14 + y) ^ 2 * (18.1 + y) ^ 2 <
      70000000 * (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24) - 1 := by
    have hdiff :
        (70000000 * (1 + y + y ^ 2 / 2 + y ^ 3 / 6 + y ^ 4 / 24) - 1) -
            832 * (14 + y) ^ 2 * (18.1 + y) ^ 2 =
          16575981.08 + 56464791.04 * y + 33721041.28 * y ^ 2 +
            (35000000 / 3 - 53414.4) * y ^ 3 + (8750000 / 3 - 832) * y ^ 4 := by ring
    have hpos : 0 < 16575981.08 + 56464791.04 * y + 33721041.28 * y ^ 2 +
        (35000000 / 3 - 53414.4) * y ^ 3 + (8750000 / 3 - 832) * y ^ 4 := by positivity
    linarith
  linarith

/-! ### Repaired Bound and $2$-Adic Divisibility for $r \in \{1, 2\}$ -/

/-- If $(k, n)$ solves $L_n^{(k)} = \lvert\mathrm{Disc}(g_k)\rvert$ with $k > 200$,
$n < k + (k - 2) \log k / \log 2 + 2.3$, and $n \equiv 1$ or $2 \pmod{k + 1}$, then $k$ is even,
$k < 7 \cdot 10^7$, and $2^{k - 1} \mid (k + 1)^{k + 1} + \alpha_2(k, m, r)$, where
$m = \lfloor n / (k + 1) \rfloor$ and $r = n \bmod (k + 1)$. -/
theorem lemma_r_eq_one_or_two_of_bounds {k n : ℕ} (hsol : IsMainSolution k n) (hk : 200 < k)
    (hn_hi : (n : ℝ) < (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 + 2.3)
    (hr : n % (k + 1) = 1 ∨ n % (k + 1) = 2) :
    Even k ∧ k < 7 * 10 ^ 7 ∧
      ((2 : ℤ) ^ (k - 1)) ∣
        ((k : ℤ) + 1) ^ (k + 1) + alphaTwo k (n / (k + 1)) (n % (k + 1)) := by
  have heven : Even k := even_k_of_r_eq_one_or_two hsol hr
  have hdvd : ((2 : ℤ) ^ (k - 1)) ∣
      ((k : ℤ) + 1) ^ (k + 1) + alphaTwo k (n / (k + 1)) (n % (k + 1)) :=
    two_pow_dvd_add_alphaTwo hsol hr
  refine ⟨heven, ?_, hdvd⟩
  by_contra hge
  push Not at hge
  set m : ℕ := n / (k + 1)
  set r : ℕ := n % (k + 1)
  have hne : ((k : ℤ) + 1) ^ (k + 1) + alphaTwo k m r ≠ 0 :=
    k_add_one_pow_add_alphaTwo_ne_zero (by omega) heven
  have : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hval_ge : k - 1 ≤ padicValInt 2 (((k : ℤ) + 1) ^ (k + 1) + alphaTwo k m r) :=
    ((padicValInt_dvd_iff (k - 1) _).mp hdvd).resolve_left hne
  have hval_geR : (k : ℝ) - 1 ≤
      (padicValInt 2 (((k : ℤ) + 1) ^ (k + 1) + alphaTwo k m r) : ℝ) := by
    have hcast : ((k - 1 : ℕ) : ℝ) ≤
        (padicValInt 2 (((k : ℤ) + 1) ^ (k + 1) + alphaTwo k m r) : ℝ) := by
      exact_mod_cast hval_ge
    rwa [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one] at hcast
  have hodd1 : ¬ (2 : ℤ) ∣ ((k : ℤ) + 1) := by
    obtain ⟨t, rfl⟩ := heven; omega
  have hodd2 : ¬ (2 : ℤ) ∣ alphaTwo k m r := odd_alphaTwo heven
  have hindep : Rat.IsMulIndepPair (((k : ℤ) + 1 : ℤ) : ℚ) ((alphaTwo k m r : ℤ) : ℚ) :=
    isMulIndepPair_k_add_one_alphaTwo (by omega) heven
  have hkR : (200 : ℝ) < (k : ℝ) := by exact_mod_cast hk
  have hA1_gt : (1 : ℝ) < (k : ℝ) + 1 := by linarith
  have hA2_gt : (1 : ℝ) < (k : ℝ) ^ (4 : ℕ) := by
    have hpow := pow_lt_pow_left₀ (by linarith : (1 : ℝ) < (k : ℝ)) zero_le_one (by decide : 4 ≠ 0)
    simpa using hpow
  have hA1 : max (Real.log |(((k : ℤ) + 1 : ℤ) : ℝ)|) (Real.log 2) ≤
      Real.log ((k : ℝ) + 1) := by
    have habs : |(((k : ℤ) + 1 : ℤ) : ℝ)| = (k : ℝ) + 1 := by
      push_cast; exact abs_of_pos (by positivity)
    rw [habs]
    exact max_le le_rfl (Real.log_le_log zero_lt_two (by linarith))
  have hA2 : max (Real.log |((alphaTwo k m r : ℤ) : ℝ)|) (Real.log 2) ≤
      Real.log ((k : ℝ) ^ (4 : ℕ)) := by
    have hlt := abs_alphaTwo_lt_k_pow_four hk hn_hi
    have hpos : 0 < |(alphaTwo k m r : ℝ)| := by
      have ha_ne : alphaTwo k m r ≠ 0 := by
        intro h0; apply hodd2; rw [h0]; exact dvd_zero 2
      exact abs_pos.mpr (Int.cast_ne_zero.mpr ha_ne)
    refine max_le (Real.log_le_log hpos hlt.le) (Real.log_le_log zero_lt_two ?_)
    have hsq : (4 : ℝ) ≤ (k : ℝ) ^ 2 := by nlinarith
    have h4 : (16 : ℝ) ≤ ((k : ℝ) ^ 2) ^ 2 := by nlinarith
    linarith [show (k : ℝ) ^ (4 : ℕ) = ((k : ℝ) ^ 2) ^ 2 by ring]
  have hBL := Int.bugeaudLaurent_twoAdic_add_g_one ((k : ℤ) + 1) (alphaTwo k m r) (k + 1) 1
    ((k : ℝ) + 1) ((k : ℝ) ^ (4 : ℕ)) hodd1 hodd2 hindep (by omega) le_rfl hA1_gt hA2_gt hA1 hA2
  rw [pow_one] at hBL
  have hlt := bugeaudLaurent_rhs_lt_k_sub_one hge
  linarith

/-! ### Formal Witnesses for the Parity and Sign Discrepancies -/

/-- For every even $k \ge 4$, $m \in \mathbb{N}$, and $r \in \{1, 2\}$, the divisibility
$2^{k - 1} \mid (k + 1)^{k + 1} + \alpha_2(k, m, r)$ strictly excludes
$2^{k - 1} \mid (k + 1)^{k + 1} - \alpha_2(k, m, r)$: their difference $2 \alpha_2(k, m, r)$ has
$2$-adic valuation $1 < 3 \le k - 1$ since $\alpha_2(k, m, r)$ is odd for $r \in \{1, 2\}$. -/
theorem errata_lem_ris12_sign_incompatible {k m r : ℕ} (hk : 4 ≤ k) (heven : Even k)
    (hr : r = 1 ∨ r = 2)
    (hplus : ((2 : ℤ) ^ (k - 1)) ∣ ((k : ℤ) + 1) ^ (k + 1) + alphaTwo k m r) :
    ¬ (((2 : ℤ) ^ (k - 1)) ∣ ((k : ℤ) + 1) ^ (k + 1) - alphaTwo k m r) := by
  intro hminus
  have hdiff : ((2 : ℤ) ^ (k - 1)) ∣
      (((k : ℤ) + 1) ^ (k + 1) + alphaTwo k m r) -
        (((k : ℤ) + 1) ^ (k + 1) - alphaTwo k m r) :=
    dvd_sub hplus hminus
  have hring : (((k : ℤ) + 1) ^ (k + 1) + alphaTwo k m r) -
      (((k : ℤ) + 1) ^ (k + 1) - alphaTwo k m r) = 2 * alphaTwo k m r := by ring
  rw [hring] at hdiff
  have h4 : (4 : ℤ) ∣ 2 * alphaTwo k m r :=
    dvd_trans (show (4 : ℤ) ∣ (2 : ℤ) ^ (k - 1) from
      pow_dvd_pow (2 : ℤ) (by omega : 2 ≤ k - 1)) hdiff
  have h2_a2 : (2 : ℤ) ∣ alphaTwo k m r := by
    obtain ⟨q, hq⟩ := h4
    exact ⟨q, by omega⟩
  rcases hr with rfl | rfl
  · exact odd_alphaTwo (m := m) (r := 1) heven h2_a2
  · exact odd_alphaTwo (m := m) (r := 2) heven h2_a2

private lemma kGenLucas_four_six : Int.kGenLucas 4 6 = 43 := by
  have h1 : Int.kGenLucas 4 1 = 1 := Int.kGenLucas_one (by decide)
  have h5 : Int.kGenLucas 4 5 = 22 := by
    have := Int.kGenLucas_succ_self (k := 4) (by decide)
    norm_num at this
    exact this
  have h6 := Int.kGenLucas_eq_two_mul_pred_sub (k := 4) (by decide) 6
  norm_num [h1, h5] at h6
  exact h6

private lemma kGenFibDiscrNum_four : Int.kGenFibDiscrNum 4 = 563 := by
  have h := Int.mul_kGenFibDiscrNum_eq (k := 4) (by decide)
  rw [Int.kGenFibDiscrRawNum_def] at h
  norm_num at h
  linarith

/-- Explicit witness $(k, n) = (4, 6)$ demonstrating that $k = 4$ is even,
$L_6^{(4)} = 43 \equiv 563 = \Delta_4 \pmod{2^{4 - 1}}$, $6 \equiv 1 \pmod{5}$,
$2^3 \mid 5^5 + \alpha_2(4, 1, 1) = 3080$, and
$2^3 \nmid 5^5 - \alpha_2(4, 1, 1) = 3170$. -/
theorem errata_lem_ris12_counterexample_four_six :
    Even 4 ∧
      Int.kGenLucas 4 6 ≡ Int.kGenFibDiscrNum 4 [ZMOD (2 : ℤ) ^ (4 - 1)] ∧
      (6 : ℕ) % (4 + 1) = 1 ∧
      ((2 : ℤ) ^ (4 - 1)) ∣ ((4 : ℤ) + 1) ^ (4 + 1) + alphaTwo 4 (6 / 5) 1 ∧
      ¬ (((2 : ℤ) ^ (4 - 1)) ∣ ((4 : ℤ) + 1) ^ (4 + 1) - alphaTwo 4 (6 / 5) 1) := by
  refine ⟨⟨2, rfl⟩, ?_, rfl, ?_, ?_⟩
  · rw [kGenLucas_four_six, kGenFibDiscrNum_four]
    decide
  · rw [show (6 : ℕ) / 5 = 1 by decide, alphaTwo_r_eq_one]
    norm_num
  · rw [show (6 : ℕ) / 5 = 1 by decide, alphaTwo_r_eq_one]
    norm_num

/-! ### Exact Elimination of $r \in \{1, 2\}$ for $k > 200$ -/

private lemma m_bounds_of_r_eq_one_or_two {k n : ℕ} (hk : 200 < k) (hk_hi : k < 7 * 10 ^ 7)
    (hn_lo : (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 - 0.1 < (n : ℝ))
    (hn_hi : (n : ℝ) < (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 + 2.3)
    (hr : n % (k + 1) = 1 ∨ n % (k + 1) = 2) :
    9 ≤ n / (k + 1) ∧ n / (k + 1) ≤ 27 := by
  set m : ℕ := n / (k + 1)
  set r : ℕ := n % (k + 1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_eq : (n : ℝ) = (r : ℝ) + (m : ℝ) * ((k : ℝ) + 1) := by
    have : n = r + m * (k + 1) := by
      have hdm := Nat.mod_add_div n (k + 1); rw [mul_comm] at hdm; exact hdm.symm
    exact_mod_cast this
  have hr_lo : (1 : ℝ) ≤ (r : ℝ) := by
    rcases hr with h | h <;> rw [h] <;> norm_num
  have hr_hi : (r : ℝ) ≤ 2 := by
    rcases hr with h | h <;> rw [h] <;> norm_num
  have hkR : (201 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  constructor
  · by_contra hm_lt
    push Not at hm_lt
    have hm8 : (m : ℝ) ≤ 8 := by exact_mod_cast Nat.lt_succ_iff.mp hm_lt
    have hlog_lo : (15 : ℝ) / 2 < Real.log (k : ℝ) / Real.log 2 := by
      have h215 : ((2 : ℝ) ^ (15 : ℕ)) < (k : ℝ) ^ (2 : ℕ) := by nlinarith
      have hlt := Real.log_lt_log (by positivity) h215
      rw [Real.log_pow, Real.log_pow] at hlt
      norm_num at hlt
      rw [div_lt_div_iff₀ two_pos hlog2_pos]
      linarith
    have hmul_lo : ((k : ℝ) - 2) * (15 / 2) < ((k : ℝ) - 2) * Real.log (k : ℝ) / Real.log 2 := by
      rw [mul_div_assoc]
      exact mul_lt_mul_of_pos_left hlog_lo (by linarith)
    nlinarith
  · by_contra hm_gt
    push Not at hm_gt
    have hm28 : (28 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_gt
    have hlog_hi : Real.log (k : ℝ) / Real.log 2 < 27 := by
      have h227 : (k : ℝ) < (2 : ℝ) ^ (27 : ℕ) := by
        have : k < 2 ^ 27 := by omega
        exact_mod_cast this
      have hlt := Real.log_lt_log (by linarith) h227
      rw [Real.log_pow] at hlt
      norm_num at hlt
      rwa [div_lt_iff₀ hlog2_pos]
    have hmul_hi : ((k : ℝ) - 2) * Real.log (k : ℝ) / Real.log 2 < ((k : ℝ) - 2) * 27 := by
      rw [mul_div_assoc]
      exact mul_lt_mul_of_pos_left hlog_hi (by linarith)
    nlinarith

private lemma two_pow_pred_lt_k_lt_two_pow {k n : ℕ} (hk : 200 < k)
    (hm_lo : 9 ≤ n / (k + 1)) (hm_hi : n / (k + 1) ≤ 27)
    (hn_lo : (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 - 0.1 < (n : ℝ))
    (hn_hi : (n : ℝ) < (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 + 2.3)
    (hr : n % (k + 1) = 1 ∨ n % (k + 1) = 2) :
    2 ^ (n / (k + 1) - 1) < k ∧ k < 2 ^ (n / (k + 1)) := by
  set m : ℕ := n / (k + 1)
  set r : ℕ := n % (k + 1)
  have hlog2_pos : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hn_eq : (n : ℝ) = (r : ℝ) + (m : ℝ) * ((k : ℝ) + 1) := by
    have : n = r + m * (k + 1) := by
      have hdm := Nat.mod_add_div n (k + 1); rw [mul_comm] at hdm; exact hdm.symm
    exact_mod_cast this
  have hr_lo : (1 : ℝ) ≤ (r : ℝ) := by
    rcases hr with h | h <;> rw [h] <;> norm_num
  have hr_hi : (r : ℝ) ≤ 2 := by
    rcases hr with h | h <;> rw [h] <;> norm_num
  have hkR : (201 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hmR_lo : (9 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
  have hmR_hi : (m : ℝ) ≤ 27 := by exact_mod_cast hm_hi
  have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by linarith
  -- Show (m - 1) < log k / log 2 < m
  have hlo : ((m - 1 : ℕ) : ℝ) < Real.log (k : ℝ) / Real.log 2 := by
    rw [Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    have hmul : ((m : ℝ) - 1) * ((k : ℝ) - 2) <
        ((k : ℝ) - 2) * Real.log (k : ℝ) / Real.log 2 := by
      nlinarith
    rw [mul_div_assoc] at hmul
    exact lt_of_mul_lt_mul_left (by linarith) hk2_pos.le
  have hhi : Real.log (k : ℝ) / Real.log 2 < (m : ℝ) := by
    have hmul : ((k : ℝ) - 2) * Real.log (k : ℝ) / Real.log 2 < (m : ℝ) * ((k : ℝ) - 2) := by
      nlinarith
    rw [mul_div_assoc] at hmul
    exact lt_of_mul_lt_mul_left (by linarith) hk2_pos.le
  constructor
  · have hlog : Real.log ((2 : ℝ) ^ (m - 1)) < Real.log (k : ℝ) := by
      rw [Real.log_pow]
      exact (lt_div_iff₀ hlog2_pos).mp hlo
    have hR : (2 : ℝ) ^ (m - 1) < (k : ℝ) :=
      (Real.log_lt_log_iff (by positivity) (by linarith)).mp hlog
    exact_mod_cast hR
  · have hlog : Real.log (k : ℝ) < Real.log ((2 : ℝ) ^ m) := by
      rw [Real.log_pow]
      exact (div_lt_iff₀ hlog2_pos).mp hhi
    have hR : (k : ℝ) < (2 : ℝ) ^ m :=
      (Real.log_lt_log_iff (by linarith) (by positivity)).mp hlog
    exact_mod_cast hR

private lemma delta_int_bounds {k n d : ℕ} (hk : 200 < k)
    (hm_lo : 9 ≤ n / (k + 1)) (hm_hi : n / (k + 1) ≤ 27)
    (hk_eq : k = 2 ^ (n / (k + 1) - 1) + d) (hd_pos : 0 < d)
    (hn_lo : (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 - 0.1 < (n : ℝ))
    (hn_hi : (n : ℝ) < (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 + 2.3)
    (hr : n % (k + 1) = 1 ∨ n % (k + 1) = 2) :
    (30 * (n / (k + 1)) + 10 * (n % (k + 1)) - 43) * 693 * 2 ^ (n / (k + 1) - 1) <
        10000 * d * (2 ^ (n / (k + 1) - 1) + d - 2) ∧
      10000 * d * (2 ^ (n / (k + 1) - 1) + d - 2) <
        (30 * (n / (k + 1)) + 10 * (n % (k + 1)) - 19) * 694 *
          (2 ^ (n / (k + 1) - 1) + d) := by
  set m : ℕ := n / (k + 1)
  set r : ℕ := n % (k + 1)
  set B : ℕ := 2 ^ (m - 1)
  have hB_pos : (0 : ℝ) < (B : ℝ) := by positivity
  have hk_pos : (0 : ℝ) < (k : ℝ) := by exact_mod_cast (by omega : 0 < k)
  have hk2_pos : (0 : ℝ) < (k : ℝ) - 2 := by
    have : (200 : ℝ) < (k : ℝ) := by exact_mod_cast hk
    linarith
  have hk_eqR : (k : ℝ) = (B : ℝ) + (d : ℝ) := by exact_mod_cast hk_eq
  have hn_eq : (n : ℝ) = (r : ℝ) + (m : ℝ) * ((k : ℝ) + 1) := by
    have : n = r + m * (k + 1) := by
      have hdm := Nat.mod_add_div n (k + 1); rw [mul_comm] at hdm; exact hdm.symm
    exact_mod_cast this
  have hlog2_lo : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < (0.694 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog2_pos : 0 < Real.log 2 := by linarith
  -- log(k / B) = log k - (m - 1) * log 2
  have hlog_div : Real.log ((k : ℝ) / (B : ℝ)) = Real.log (k : ℝ) - ((m : ℝ) - 1) * Real.log 2 := by
    rw [Real.log_div hk_pos.ne' hB_pos.ne']
    have hlogB : Real.log (B : ℝ) = ((m : ℝ) - 1) * Real.log 2 := by
      have hBcast : (B : ℝ) = (2 : ℝ) ^ (m - 1) := by push_cast [B]; rfl
      rw [hBcast, Real.log_pow, Nat.cast_sub (by omega : 1 ≤ m), Nat.cast_one]
    rw [hlogB]
  -- Two-sided inequality on (k - 2) * log(k / B)
  have hmid_lo : (3 * (m : ℝ) + (r : ℝ) - 4.3) * Real.log 2 <
      ((k : ℝ) - 2) * Real.log ((k : ℝ) / (B : ℝ)) := by
    rw [hlog_div]
    have h1 : (3 * (m : ℝ) + (r : ℝ) - 4.3) * Real.log 2 <
        ((k : ℝ) - 2) * (Real.log (k : ℝ) / Real.log 2 - ((m : ℝ) - 1)) * Real.log 2 := by
      have h2 : 3 * (m : ℝ) + (r : ℝ) - 4.3 <
          ((k : ℝ) - 2) * (Real.log (k : ℝ) / Real.log 2 - ((m : ℝ) - 1)) := by
        have : ((k : ℝ) - 2) * (Real.log (k : ℝ) / Real.log 2) =
            ((k : ℝ) - 2) * Real.log (k : ℝ) / Real.log 2 := by ring
        nlinarith
      exact mul_lt_mul_of_pos_right h2 hlog2_pos
    have hring :
        ((k : ℝ) - 2) * (Real.log (k : ℝ) / Real.log 2 - ((m : ℝ) - 1)) * Real.log 2 =
          ((k : ℝ) - 2) * (Real.log (k : ℝ) - ((m : ℝ) - 1) * Real.log 2) := by
      field_simp
    rwa [hring] at h1
  have hmid_hi : ((k : ℝ) - 2) * Real.log ((k : ℝ) / (B : ℝ)) <
      (3 * (m : ℝ) + (r : ℝ) - 1.9) * Real.log 2 := by
    rw [hlog_div]
    have h1 : ((k : ℝ) - 2) * (Real.log (k : ℝ) / Real.log 2 - ((m : ℝ) - 1)) * Real.log 2 <
        (3 * (m : ℝ) + (r : ℝ) - 1.9) * Real.log 2 := by
      have h2 : ((k : ℝ) - 2) * (Real.log (k : ℝ) / Real.log 2 - ((m : ℝ) - 1)) <
          3 * (m : ℝ) + (r : ℝ) - 1.9 := by
        have : ((k : ℝ) - 2) * (Real.log (k : ℝ) / Real.log 2) =
            ((k : ℝ) - 2) * Real.log (k : ℝ) / Real.log 2 := by ring
        nlinarith
      exact mul_lt_mul_of_pos_right h2 hlog2_pos
    have hring :
        ((k : ℝ) - 2) * (Real.log (k : ℝ) / Real.log 2 - ((m : ℝ) - 1)) * Real.log 2 =
          ((k : ℝ) - 2) * (Real.log (k : ℝ) - ((m : ℝ) - 1) * Real.log 2) := by
      field_simp
    rwa [hring] at h1
  -- Elementary bounds: d / k <= log(k / B) <= d / B
  have hlog_ub : Real.log ((k : ℝ) / (B : ℝ)) ≤ (d : ℝ) / (B : ℝ) := by
    have h1 := Real.log_le_sub_one_of_pos (x := (k : ℝ) / (B : ℝ)) (by positivity)
    have h2 : (k : ℝ) / (B : ℝ) - 1 = (d : ℝ) / (B : ℝ) := by
      rw [hk_eqR]; field_simp; ring
    linarith
  have hlog_lb : (d : ℝ) / (k : ℝ) ≤ Real.log ((k : ℝ) / (B : ℝ)) := by
    have h1 := Real.log_le_sub_one_of_pos (x := (B : ℝ) / (k : ℝ)) (by positivity)
    have hneg : Real.log ((B : ℝ) / (k : ℝ)) = -Real.log ((k : ℝ) / (B : ℝ)) := by
      rw [Real.log_div hB_pos.ne' hk_pos.ne', Real.log_div hk_pos.ne' hB_pos.ne']; ring
    have h2 : 1 - (B : ℝ) / (k : ℝ) = (d : ℝ) / (k : ℝ) := by
      rw [hk_eqR]; field_simp; ring
    linarith
  have hr_pos : (1 : ℝ) ≤ (r : ℝ) := by
    rcases hr with h | h <;> rw [h] <;> norm_num
  have hmR_lo : (9 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm_lo
  have h3m_pos : 0 < 3 * (m : ℝ) + (r : ℝ) - 4.3 := by linarith
  have h3m2_pos : 0 < 3 * (m : ℝ) + (r : ℝ) - 1.9 := by linarith
  have hB2_ge : 2 ≤ B + d := by omega
  constructor
  · have hR1 : (3 * (m : ℝ) + (r : ℝ) - 4.3) * 0.693 <
        ((k : ℝ) - 2) * ((d : ℝ) / (B : ℝ)) := by
      have ha : (3 * (m : ℝ) + (r : ℝ) - 4.3) * 0.693 <
          (3 * (m : ℝ) + (r : ℝ) - 4.3) * Real.log 2 :=
        mul_lt_mul_of_pos_left hlog2_lo h3m_pos
      have hb : ((k : ℝ) - 2) * Real.log ((k : ℝ) / (B : ℝ)) ≤
          ((k : ℝ) - 2) * ((d : ℝ) / (B : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_ub hk2_pos.le
      linarith
    have hR2 : (3 * (m : ℝ) + (r : ℝ) - 4.3) * 0.693 * (B : ℝ) <
        ((k : ℝ) - 2) * (d : ℝ) := by
      have := mul_lt_mul_of_pos_right hR1 hB_pos
      have hcancel : ((k : ℝ) - 2) * ((d : ℝ) / (B : ℝ)) * (B : ℝ) =
          ((k : ℝ) - 2) * (d : ℝ) := by field_simp
      linarith
    have hR3 : ((30 * (m : ℝ) + 10 * (r : ℝ) - 43) * 693 * (B : ℝ)) <
        10000 * (d : ℝ) * ((B : ℝ) + (d : ℝ) - 2) := by
      rw [hk_eqR] at hR2
      linarith
    have hcast :
        (((30 * m + 10 * r - 43) * 693 * B : ℕ) : ℝ) <
          ((10000 * d * (B + d - 2) : ℕ) : ℝ) := by
      have h1 : 43 ≤ 30 * m + 10 * r := by omega
      push_cast [Nat.cast_sub h1, Nat.cast_sub hB2_ge]
      linarith
    exact_mod_cast hcast
  · have hR1 : ((k : ℝ) - 2) * ((d : ℝ) / (k : ℝ)) <
        (3 * (m : ℝ) + (r : ℝ) - 1.9) * 0.694 := by
      have ha : ((k : ℝ) - 2) * ((d : ℝ) / (k : ℝ)) ≤
          ((k : ℝ) - 2) * Real.log ((k : ℝ) / (B : ℝ)) :=
        mul_le_mul_of_nonneg_left hlog_lb hk2_pos.le
      have hb : (3 * (m : ℝ) + (r : ℝ) - 1.9) * Real.log 2 <
          (3 * (m : ℝ) + (r : ℝ) - 1.9) * 0.694 :=
        mul_lt_mul_of_pos_left hlog2_hi h3m2_pos
      linarith
    have hR2 : ((k : ℝ) - 2) * (d : ℝ) <
        (3 * (m : ℝ) + (r : ℝ) - 1.9) * 0.694 * (k : ℝ) := by
      have := mul_lt_mul_of_pos_right hR1 hk_pos
      have hcancel : ((k : ℝ) - 2) * ((d : ℝ) / (k : ℝ)) * (k : ℝ) =
          ((k : ℝ) - 2) * (d : ℝ) := by field_simp
      linarith
    have hR3 : 10000 * (d : ℝ) * ((B : ℝ) + (d : ℝ) - 2) <
        (30 * (m : ℝ) + 10 * (r : ℝ) - 19) * 694 * ((B : ℝ) + (d : ℝ)) := by
      rw [hk_eqR] at hR2
      linarith
    have hcast :
        ((10000 * d * (B + d - 2) : ℕ) : ℝ) <
          (((30 * m + 10 * r - 19) * 694 * (B + d) : ℕ) : ℝ) := by
      have h1 : 19 ≤ 30 * m + 10 * r := by omega
      push_cast [Nat.cast_sub h1, Nat.cast_sub hB2_ge]
      linarith
    exact_mod_cast hcast

private lemma four_mul_le_two_pow {m : ℕ} (hm : 9 ≤ m) :
    4 * m * (m + 1) ≤ 2 * 2 ^ (m - 1) := by
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hm
  induction t with
  | zero => decide
  | succ t ih =>
    have hih : 4 * (9 + t) * (9 + t + 1) ≤ 2 * 2 ^ (9 + t - 1) := ih (by omega)
    have hpow : 2 ^ (9 + (t + 1) - 1) = 2 * 2 ^ (9 + t - 1) := by
      rw [show 9 + (t + 1) - 1 = (9 + t - 1) + 1 by omega, pow_succ']
    rw [hpow]
    nlinarith

private lemma delta_in_three_values {m r d : ℕ} (hm_lo : 9 ≤ m) (hm_hi : m ≤ 27)
    (hr : r = 1 ∨ r = 2) (hd_even : Even d) (hd_pos : 0 < d) (hd_lt : d < 2 ^ (m - 1))
    (hlo : (30 * m + 10 * r - 43) * 693 * 2 ^ (m - 1) <
      10000 * d * (2 ^ (m - 1) + d - 2))
    (hhi : 10000 * d * (2 ^ (m - 1) + d - 2) <
      (30 * m + 10 * r - 19) * 694 * (2 ^ (m - 1) + d)) :
    d = 2 * m - 2 ∨ d = 2 * m ∨ d = 2 * m + 2 := by
  set B : ℕ := 2 ^ (m - 1)
  have hB_pos : 0 < B := Nat.pos_of_ne_zero (by positivity)
  have hd_le : d ≤ 2 * m + 2 := by
    have hstep1 : (d - 1) * (B + d) ≤ d * (B + d - 2) := by
      zify [show 1 ≤ d by omega, show 2 ≤ B + d by omega]
      nlinarith
    have hmul : 10000 * (d - 1) * (B + d) < (30 * m + 10 * r - 19) * 694 * (B + d) := by
      calc 10000 * (d - 1) * (B + d)
          = 10000 * ((d - 1) * (B + d)) := by ring
        _ ≤ 10000 * (d * (B + d - 2)) := Nat.mul_le_mul_left 10000 hstep1
        _ = 10000 * d * (B + d - 2) := by ring
        _ < (30 * m + 10 * r - 19) * 694 * (B + d) := hhi
    have hlt : 10000 * (d - 1) < (30 * m + 10 * r - 19) * 694 :=
      Nat.lt_of_mul_lt_mul_right hmul
    obtain ⟨u, rfl⟩ := hd_even
    omega
  have hd_ge : 2 * m - 2 ≤ d := by
    have hquad : d * (d - 2) ≤ 2 * B := by
      have h1 : d * (d - 2) ≤ (2 * m + 2) * (2 * m) :=
        Nat.mul_le_mul hd_le (by omega)
      have h2 : (2 * m + 2) * (2 * m) = 4 * m * (m + 1) := by ring
      exact h1.trans (h2.le.trans (four_mul_le_two_pow hm_lo))
    have hstep2 : d * (B + d - 2) ≤ (d + 2) * B := by
      zify [show 2 ≤ B + d by omega, show 2 ≤ d by
        obtain ⟨u, hu⟩ := hd_even; omega] at hquad ⊢
      nlinarith
    have hmul : (30 * m + 10 * r - 43) * 693 * B < 10000 * (d + 2) * B := by
      calc (30 * m + 10 * r - 43) * 693 * B
          < 10000 * d * (B + d - 2) := hlo
        _ = 10000 * (d * (B + d - 2)) := by ring
        _ ≤ 10000 * ((d + 2) * B) := Nat.mul_le_mul_left 10000 hstep2
        _ = 10000 * (d + 2) * B := by ring
    have hlt : (30 * m + 10 * r - 43) * 693 < 10000 * (d + 2) :=
      Nat.lt_of_mul_lt_mul_right hmul
    obtain ⟨u, rfl⟩ := hd_even
    omega
  obtain ⟨u, rfl⟩ := hd_even
  omega

private lemma odd_pow_64_modEq_one {a : ℤ} (hodd : Odd a) :
    a ^ 64 ≡ 1 [ZMOD 256] := by
  have h8 : (8 : ℤ) ∣ a ^ 2 - 1 := by
    obtain ⟨t, rfl⟩ := hodd
    have hring : (2 * t + 1) ^ 2 - 1 = 4 * (t * (t + 1)) := by ring
    rw [hring]
    have h2 : (2 : ℤ) ∣ t * (t + 1) := by
      rcases Int.even_or_odd t with ⟨u, hu⟩ | ⟨u, hu⟩
      · exact ⟨u * (t + 1), by rw [hu]; ring⟩
      · exact ⟨t * (u + 1), by rw [hu]; ring⟩
    obtain ⟨q, hq⟩ := h2
    exact ⟨q, by rw [hq]; ring⟩
  have hstep : ∀ {n : ℕ} {x : ℤ}, 2 ≤ n → ((2 : ℤ) ^ n) ∣ (x - 1) →
      ((2 : ℤ) ^ (n + 1)) ∣ (x ^ 2 - 1) := by
    intro n x hn hd
    obtain ⟨q, hq⟩ := hd
    have hx : x = 1 + (2 : ℤ) ^ n * q := by linarith
    have h2 : (2 : ℤ) ∣ (x + 1) := by
      rw [hx]
      have h2n : (2 : ℤ) ∣ (2 : ℤ) ^ n := dvd_pow_self (2 : ℤ) (by omega)
      obtain ⟨r, hr⟩ := h2n
      exact ⟨1 + r * q, by rw [hr]; ring⟩
    obtain ⟨s, hs⟩ := h2
    refine ⟨q * s, ?_⟩
    calc x ^ 2 - 1 = (x - 1) * (x + 1) := by ring
      _ = ((2 : ℤ) ^ n * q) * (2 * s) := by rw [hq, hs]
      _ = (2 : ℤ) ^ (n + 1) * (q * s) := by rw [pow_succ]; ring
  have h16 : ((2 : ℤ) ^ 4) ∣ ((a ^ 2) ^ 2 - 1) := hstep (n := 3) (by decide) h8
  have h32 : ((2 : ℤ) ^ 5) ∣ (((a ^ 2) ^ 2) ^ 2 - 1) := hstep (n := 4) (by decide) h16
  have h64 : ((2 : ℤ) ^ 6) ∣ ((((a ^ 2) ^ 2) ^ 2) ^ 2 - 1) := hstep (n := 5) (by decide) h32
  have h128 : ((2 : ℤ) ^ 7) ∣ (((((a ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 - 1) :=
    hstep (n := 6) (by decide) h64
  have h256 : ((2 : ℤ) ^ 8) ∣ ((((((a ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 - 1) :=
    hstep (n := 7) (by decide) h128
  have hpow : ((((((a ^ 2) ^ 2) ^ 2) ^ 2) ^ 2) ^ 2 : ℤ) = a ^ 64 := by ring
  rw [hpow] at h256
  exact (Int.modEq_iff_dvd.mpr (by simpa using h256)).symm

private lemma modEq_256_of_add_two_pow {m r d : ℕ} (hm : 9 ≤ m) (hd_even : Even d) :
    (((2 ^ (m - 1) + d : ℕ) : ℤ) + 1) ^ (2 ^ (m - 1) + d + 1) +
        alphaTwo (2 ^ (m - 1) + d) m r ≡
      ((d : ℤ) + 1) ^ (d + 1) + alphaTwo d m r [ZMOD 256] := by
  have h256_dvd : 256 ∣ 2 ^ (m - 1) := by
    have : 2 ^ 8 ∣ 2 ^ (m - 1) := Nat.pow_dvd_pow 2 (by omega)
    simpa using this
  obtain ⟨q, hq⟩ := h256_dvd
  have hbase : (((2 ^ (m - 1) + d : ℕ) : ℤ) + 1) ≡ ((d : ℤ) + 1) [ZMOD 256] := by
    rw [hq, Int.modEq_iff_dvd]
    refine ⟨-(q : ℤ), ?_⟩
    push_cast
    ring
  have hpow1 : (((2 ^ (m - 1) + d : ℕ) : ℤ) + 1) ^ (2 ^ (m - 1) + d + 1) ≡
      ((d : ℤ) + 1) ^ (2 ^ (m - 1) + d + 1) [ZMOD 256] :=
    hbase.pow _
  have hodd : Odd ((d : ℤ) + 1) := by
    obtain ⟨t, rfl⟩ := hd_even
    exact ⟨(t : ℤ), by push_cast; ring⟩
  have hpow2 : ((d : ℤ) + 1) ^ (2 ^ (m - 1) + d + 1) ≡ ((d : ℤ) + 1) ^ (d + 1) [ZMOD 256] := by
    have hexp : 2 ^ (m - 1) + d + 1 = 64 * (4 * q) + (d + 1) := by omega
    rw [hexp, pow_add, pow_mul]
    have h1 := ((odd_pow_64_modEq_one hodd).pow (4 * q)).mul_right (((d : ℤ) + 1) ^ (d + 1))
    simpa using h1
  have hsub : (((2 ^ (m - 1) + d : ℕ) : ℤ) - 1) ≡ ((d : ℤ) - 1) [ZMOD 256] := by
    rw [hq, Int.modEq_iff_dvd]
    refine ⟨-(q : ℤ), ?_⟩
    push_cast
    ring
  have ha2 : alphaTwo (2 ^ (m - 1) + d) m r ≡ alphaTwo d m r [ZMOD 256] := by
    rw [alphaTwo_def, alphaTwo_def]
    split_ifs
    · exact ((hsub.pow 2).mul_left _).mul_right _
    · exact ((hsub.pow 2).mul_left _).mul_right _
  exact (hpow1.trans hpow2).add ha2

private def powMod256 (a : ℕ) : ℕ → ℕ
  | 0 => 1
  | e + 1 => (powMod256 a e * a) % 256

private lemma powMod256_modEq (a e : ℕ) :
    (powMod256 a e : ℤ) ≡ (a : ℤ) ^ e [ZMOD 256] := by
  induction e with
  | zero => simp [powMod256, Int.ModEq]
  | succ e ih =>
    simp only [powMod256, pow_succ]
    have hmod : (((powMod256 a e * a) % 256 : ℕ) : ℤ) ≡
        ((powMod256 a e : ℤ) * (a : ℤ)) [ZMOD 256] := by
      rw [Int.natCast_emod]
      exact Int.mod_modEq _ 256
    exact hmod.trans (ih.mul_right (a : ℤ))

private def checkCandidateMod256 (i : Fin 19) (j : Fin 2) (s : Fin 3) : Bool :=
  let m : ℕ := 9 + i.1
  let r : ℕ := 1 + j.1
  let d : ℕ := 2 * m - 2 + 2 * s.1
  let B : ℕ := 2 ^ (m - 1)
  let inLo : Bool := decide ((30 * m + 10 * r - 43) * 693 * B < 10000 * d * (B + d - 2))
  let inHi : Bool := decide (10000 * d * (B + d - 2) < (30 * m + 10 * r - 19) * 694 * (B + d))
  let p : ℤ := (powMod256 (d + 1) (d + 1) : ℤ)
  let a2 : ℤ :=
    if r = 1 then
      (-1 : ℤ) ^ m * ((d : ℤ) - 1) ^ 2 * (4 * (m : ℤ) + 1)
    else
      (-1 : ℤ) ^ m * ((d : ℤ) - 1) ^ 2 * (4 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 3)
  !(inLo && inHi && decide ((p + a2) % 256 = 0))

private lemma checkCandidateMod256_true :
    ∀ i : Fin 19, ∀ j : Fin 2, ∀ s : Fin 3, checkCandidateMod256 i j s = true := by
  decide

private lemma checkCandidateMod256_elim {m r d : ℕ} (hm_lo : 9 ≤ m) (hm_hi : m ≤ 27)
    (hr : r = 1 ∨ r = 2) (hd_cases : d = 2 * m - 2 ∨ d = 2 * m ∨ d = 2 * m + 2)
    (hlo : (30 * m + 10 * r - 43) * 693 * 2 ^ (m - 1) <
      10000 * d * (2 ^ (m - 1) + d - 2))
    (hhi : 10000 * d * (2 ^ (m - 1) + d - 2) <
      (30 * m + 10 * r - 19) * 694 * (2 ^ (m - 1) + d))
    (hrem : ((powMod256 (d + 1) (d + 1) : ℤ) + alphaTwo d m r) % 256 = 0) : False := by
  let i : Fin 19 := ⟨m - 9, by omega⟩
  let j : Fin 2 := ⟨r - 1, by omega⟩
  let s : Fin 3 := ⟨(d - (2 * m - 2)) / 2, by rcases hd_cases with h | h | h <;> omega⟩
  have hi : 9 + i.1 = m := by dsimp [i]; omega
  have hj : 1 + j.1 = r := by dsimp [j]; omega
  have hs : 2 * (9 + i.1) - 2 + 2 * s.1 = d := by
    rw [hi]; dsimp [s]; rcases hd_cases with h | h | h <;> omega
  have hcheck := checkCandidateMod256_true i j s
  dsimp only [checkCandidateMod256] at hcheck
  rw [hs, hi, hj, ← alphaTwo_def] at hcheck
  simp only [Bool.not_eq_true', Bool.and_eq_false_iff, decide_eq_false_iff_not] at hcheck
  rcases hcheck with (h | h) | h
  · exact h hlo
  · exact h hhi
  · exact h hrem

/-- There is no solution $(k, n)$ to $L_n^{(k)} = \lvert\mathrm{Disc}(g_k)\rvert$ with $k > 200$,
$k + (k - 2) \log k / \log 2 - 0.1 < n < k + (k - 2) \log k / \log 2 + 2.3$, and
$n \equiv 1$ or $2 \pmod{k + 1}$. -/
theorem no_solution_of_r_eq_one_or_two_of_bounds {k n : ℕ} (hsol : IsMainSolution k n)
    (hk : 200 < k)
    (hn_lo : (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 - 0.1 < (n : ℝ))
    (hn_hi : (n : ℝ) < (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 + 2.3)
    (hr : n % (k + 1) = 1 ∨ n % (k + 1) = 2) : False := by
  obtain ⟨heven, hk_hi, hdvd_full⟩ := lemma_r_eq_one_or_two_of_bounds hsol hk hn_hi hr
  set m : ℕ := n / (k + 1)
  set r : ℕ := n % (k + 1)
  obtain ⟨hm_lo, hm_hi⟩ := m_bounds_of_r_eq_one_or_two hk hk_hi hn_lo hn_hi hr
  obtain ⟨hB_lt, hk_lt_2m⟩ := two_pow_pred_lt_k_lt_two_pow hk hm_lo hm_hi hn_lo hn_hi hr
  set B : ℕ := 2 ^ (m - 1)
  set d : ℕ := k - B
  have hk_eq : k = B + d := by omega
  have hd_pos : 0 < d := by omega
  have hd_lt : d < B := by
    have h2m : 2 ^ m = 2 * B := by
      have hm1 : m = (m - 1) + 1 := by omega
      calc 2 ^ m = 2 ^ ((m - 1) + 1) := by rw [← hm1]
        _ = 2 * 2 ^ (m - 1) := pow_succ' 2 (m - 1)
        _ = 2 * B := rfl
    have hk_lt_2B : k < 2 * B := h2m ▸ hk_lt_2m
    omega
  have hd_even : Even d := by
    have hB_even : Even B := by
      refine ⟨2 ^ (m - 2), ?_⟩
      rw [show B = 2 ^ (m - 1) from rfl, show m - 1 = (m - 2) + 1 by omega, pow_succ', two_mul]
    obtain ⟨a, ha⟩ := heven
    obtain ⟨b, hb⟩ := hB_even
    refine ⟨a - b, ?_⟩
    omega
  obtain ⟨hlo, hhi⟩ := delta_int_bounds hk hm_lo hm_hi hk_eq hd_pos hn_lo hn_hi hr
  have hd_cases := delta_in_three_values hm_lo hm_hi hr hd_even hd_pos hd_lt hlo hhi
  -- Extract divisibility by 256 from 2^(k-1) | (k+1)^(k+1) + alphaTwo k m r
  have hdvd_256 : (256 : ℤ) ∣ ((k : ℤ) + 1) ^ (k + 1) + alphaTwo k m r := by
    have h8 : (256 : ℤ) ∣ (2 : ℤ) ^ (k - 1) := by
      have : (2 : ℤ) ^ 8 ∣ (2 : ℤ) ^ (k - 1) := pow_dvd_pow (2 : ℤ) (by omega)
      simpa using this
    exact dvd_trans h8 hdvd_full
  have hmod_red : ((k : ℤ) + 1) ^ (k + 1) + alphaTwo k m r ≡
      (powMod256 (d + 1) (d + 1) : ℤ) + alphaTwo d m r [ZMOD 256] := by
    have h1 := modEq_256_of_add_two_pow (r := r) hm_lo hd_even
    rw [← hk_eq] at h1
    have h2 := (powMod256_modEq (d + 1) (d + 1)).symm.add_right (alphaTwo d m r)
    have hcast : (((d + 1 : ℕ) : ℤ) ^ (d + 1)) = ((d : ℤ) + 1) ^ (d + 1) := by push_cast; rfl
    rw [hcast] at h2
    exact h1.trans h2
  have hdvd_red : (256 : ℤ) ∣ (powMod256 (d + 1) (d + 1) : ℤ) + alphaTwo d m r := by
    have h0 : ((k : ℤ) + 1) ^ (k + 1) + alphaTwo k m r ≡ 0 [ZMOD 256] :=
      Int.modEq_zero_iff_dvd.mpr hdvd_256
    exact Int.modEq_zero_iff_dvd.mp (hmod_red.symm.trans h0)
  have hrem_zero : ((powMod256 (d + 1) (d + 1) : ℤ) + alphaTwo d m r) % 256 = 0 :=
    Int.emod_eq_zero_of_dvd hdvd_red
  exact checkCandidateMod256_elim hm_lo hm_hi hr hd_cases hlo hhi hrem_zero

end Papers.arxiv_2504_02514
