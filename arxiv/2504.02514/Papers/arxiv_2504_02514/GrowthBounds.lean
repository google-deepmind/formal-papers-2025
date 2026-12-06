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
public import Papers.arxiv_2504_02514.SmallK
public import Mathlib.Analysis.SpecialFunctions.Pow.Real

import PaperLib.NumberTheory.Diophantine.KGeneralizedFibonacci.Binet
import PaperLib.NumberTheory.Diophantine.KGeneralizedFibonacci.Roots
import Mathlib.Analysis.Complex.ExponentialBounds

/-!
# Growth Bounds on $n$ and Proximity Estimates for $\Gamma$

This module formalizes Section 6.1 (Lemma 6.1) and the exponential/logarithmic proximity
estimates of Section 6.2 (Eq. `(6.3)`) of Batte and Luca (`arXiv:2504.02514v1`) under standard
Lean axioms.

## Main declarations

- `Papers.arxiv_2504_02514.log_one_sub_gt`: elementary bound $-2x < \log(1 - x)$ for
  $0 < x < 1/2$.
- `Papers.arxiv_2504_02514.fifteen_mul_sq_lt_two_pow`: exponential dominance $15m^2 < 2^m$
  for $m \ge 11$.
- `Papers.arxiv_2504_02514.lemma_n_bounds`: $200 < k$ and
  $k + (k - 2) \log k / \log 2 - 0.1 < n < k + (k - 2) \log k / \log 2 + 2.3$.
- `Papers.arxiv_2504_02514.exists_sign_abs_gamma_lt`: exponential proximity
  $\lvert\Gamma\rvert < 73 / 2^{k/2}$ for $\varepsilon \in \{1, -1\}$.
- `Papers.arxiv_2504_02514.abs_log_gamma_lt`: logarithmic proximity
  $\lvert k \log k - (n - k - 3) \log 2 - \log(3(k - 1)^2)\rvert < 146 / 2^{k/2}$.

## Source correspondence

Formalizes Section 6.1 and Section 6.2 of Batte and Luca (`arXiv:2504.02514v1`,
`main.tex`):
- Lemma 6.1 (`\label{lem:n}`, lines 339--413): `lemma_n_bounds`.
- Eq. `(6.3)` (`\label{g1}`, lines 422--455): `exists_sign_abs_gamma_lt`, `abs_log_gamma_lt`.

## Formalization Notes

None in the sections covered by this module.
-/

public section

namespace Papers.arxiv_2504_02514

open PaperLib

/-! ### Section 6.1: Bounding $n$ in Terms of $k$ -/

/-- Elementary logarithmic lower bound $-2x < \log(1 - x)$ for $0 < x < 1/2$. -/
theorem log_one_sub_gt {x : ℝ} (hx0 : 0 < x) (hx1 : x < 1 / 2) :
    -2 * x < Real.log (1 - x) := by
  have h1x : 0 < 1 - x := by linarith
  have hlog := Real.log_le_sub_one_of_pos (inv_pos.mpr h1x)
  rw [Real.log_inv] at hlog
  have hlt : (1 - x)⁻¹ - 1 < 2 * x := by
    rw [show (1 - x)⁻¹ - 1 = x / (1 - x) by field_simp [h1x.ne']; ring, div_lt_iff₀ h1x]
    nlinarith
  linarith

/-- Exponential dominance $15 m^2 < 2^m$ for all $m \ge 11$. -/
theorem fifteen_mul_sq_lt_two_pow {m : ℕ} (hm : 11 ≤ m) : 15 * m ^ 2 < 2 ^ m := by
  induction m, hm using Nat.le_induction with
  | base => decide
  | succ r hr ih =>
    have hpow : 2 ^ (r + 1) = 2 * 2 ^ r := pow_succ' 2 r
    have hsq : (r + 1) ^ 2 ≤ 2 * r ^ 2 := by nlinarith
    nlinarith

private lemma fifty_sq_lt_two_pow {k : ℕ} (hk : 200 < k) :
    50 * (k : ℝ) ^ 2 < (2 : ℝ) ^ (k - 2) := by
  have hsq : ∀ m : ℕ, 20 ≤ m → m ^ 2 < 2 ^ (m - 10) := fun m hm ↦ by
    induction m, hm using Nat.le_induction with
    | base => decide
    | succ r hr ih =>
      have hpow : 2 ^ (r + 1 - 10) = 2 * 2 ^ (r - 10) := by
        rw [show r + 1 - 10 = (r - 10) + 1 by omega, pow_succ']
      have : (r + 1) ^ 2 ≤ 2 * r ^ 2 := by nlinarith
      nlinarith
  have h1 := hsq k (by omega)
  have hpow : 2 ^ (k - 2) = 256 * 2 ^ (k - 10) := by
    rw [show k - 2 = 8 + (k - 10) by omega, pow_add]; norm_num
  exact_mod_cast (show 50 * k ^ 2 < 2 ^ (k - 2) by omega)

private lemma n_lt_upper_of_sol {k n : ℕ} (hsol : IsMainSolution k n) (hk200 : 200 < k) :
    (n : ℝ) < (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 + 2.3 := by
  have hk2 := hsol.two_le
  have hkr : (201 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk200
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hlog2_lo : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_hi : Real.log 2 < (0.694 : ℝ) := by linarith [Real.log_two_lt_d9]
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have hn2 : 2 ≤ n := two_le_n_of_solution hsol (by omega)
  have h2k_gt := fifty_sq_lt_two_pow hk200
  set α : ℝ := Real.kGenFibDomRoot k
  have hα_pos : 0 < α := Real.kGenFibDomRoot_pos hk2
  have hL_lt : (Int.kGenLucas k (n : ℤ) : ℝ) <
      (2 : ℝ) ^ (k + 1) * (k : ℝ) ^ k / ((k : ℝ) - 1) ^ 2 := by
    rw [hsol.cast_real_eq]
    have hpos : (0 : ℝ) < ((k : ℝ) + 1) ^ (k + 1) := by positivity
    exact div_lt_div_of_pos_right (by linarith) (sq_pos_of_pos hk1_pos)
  have hbin : α ^ ((n : ℝ) - 1) ≤ (Int.kGenLucas k (n : ℤ) : ℝ) := by
    rw [show (n : ℝ) - 1 = ((n - 1 : ℕ) : ℝ) by rw [Nat.cast_sub (by omega), Nat.cast_one],
      Real.rpow_natCast]
    exact Real.kGenFibDomRoot_pow_pred_le_kGenLucas hk2 (by omega)
  have hlog_lt :=
    Real.log_lt_log (Real.rpow_pos_of_pos hα_pos _) (lt_of_le_of_lt hbin hL_lt)
  rw [Real.log_rpow hα_pos, Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow, Real.log_pow]
    at hlog_lt
  set N : ℝ := ((k + 1 : ℕ) : ℝ) * Real.log 2 + (k : ℝ) * Real.log (k : ℝ) -
      (2 : ℕ) * Real.log ((k : ℝ) - 1)
  have hN_pos : 0 < N := by
    dsimp only [N]; push_cast
    have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith)
    nlinarith [Real.log_lt_log hk1_pos (show (k : ℝ) - 1 < (k : ℝ) by linarith)]
  set x : ℝ := 1 / ((2 : ℝ) ^ (k - 1) * Real.log 2)
  have h2km1 : (2 : ℝ) ^ (k - 1) = 2 * (2 : ℝ) ^ (k - 2) := by
    conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega]
    exact pow_succ' 2 (k - 2)
  have hx_lt : x < 1 / 2 := by
    dsimp only [x]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have hlogα_lo : Real.log 2 * (1 - x) < Real.log α := by
    have h1x : (2 : ℝ)⁻¹ ^ k < 1 / 2 :=
      (pow_le_pow_of_le_one (by positivity) (by norm_num) (by omega : 2 ≤ k)).trans_lt
        (by norm_num)
    have h1 := Real.log_lt_log (by linarith) (Real.kGenFibDomRoot_mem_Ioo hk2).1
    rw [Real.log_mul (by norm_num) (by linarith)] at h1
    have hsub := log_one_sub_gt (by positivity) h1x
    have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
      conv_lhs => rw [show k = (k - 1) + 1 by omega]
      exact pow_succ' 2 (k - 1)
    have h2eq : 2 * ((2 : ℝ)⁻¹ ^ k) = ((2 : ℝ) ^ (k - 1))⁻¹ := by
      rw [inv_pow, h2k]; field_simp
    have hrhs : Real.log 2 * (1 - x) = Real.log 2 - ((2 : ℝ) ^ (k - 1))⁻¹ := by
      dsimp only [x]; field_simp [hlog2_pos.ne']
    linarith
  have hnm1 : (n : ℝ) - 1 < (N / Real.log 2) * (1 + 2 * x) := by
    have hlogα_pos : 0 < Real.log α := Real.log_pos (Real.one_lt_kGenFibDomRoot hk2)
    have h1 : (n : ℝ) - 1 < N / (Real.log 2 * (1 - x)) :=
      ((lt_div_iff₀ hlogα_pos).mpr hlog_lt).trans
        (div_lt_div_of_pos_left hN_pos (mul_pos hlog2_pos (by linarith)) hlogα_lo)
    rw [div_mul_eq_div_div, div_eq_mul_inv] at h1
    have hinv : (1 - x)⁻¹ < 1 + 2 * x := by
      rw [inv_lt_iff_one_lt_mul₀ (by linarith)]; nlinarith [show 0 < x by positivity]
    exact h1.trans (mul_lt_mul_of_pos_left hinv (div_pos hN_pos hlog2_pos))
  have herr : (N / Real.log 2) * (2 * x) < 0.1 := by
    have hN_lt : N < 2 * (k : ℝ) ^ 2 := by
      dsimp only [N]; push_cast
      have hlk : Real.log (k : ℝ) < (k : ℝ) := by linarith [Real.log_le_sub_one_of_pos hk_pos]
      have hlkm1 : 0 ≤ Real.log ((k : ℝ) - 1) := Real.log_nonneg (by linarith)
      nlinarith
    rw [show 2 * x = 1 / ((2 : ℝ) ^ (k - 2) * Real.log 2) by
      dsimp only [x]; rw [h2km1]; field_simp [hlog2_pos.ne'], div_mul_div_comm, mul_one,
      div_lt_iff₀ (by positivity)]
    have hsq2 : (0.48 : ℝ) < Real.log 2 * Real.log 2 := by nlinarith
    have hmul := mul_lt_mul_of_pos_left hsq2 (show (0 : ℝ) < (2 : ℝ) ^ (k - 2) by positivity)
    have h1 : 2 * (k : ℝ) ^ 2 < 0.1 * ((2 : ℝ) ^ (k - 2) * 0.48) := by linarith
    have h2 : 0.1 * ((2 : ℝ) ^ (k - 2) * 0.48) <
        0.1 * (Real.log 2 * ((2 : ℝ) ^ (k - 2) * Real.log 2)) := by
      rw [show Real.log 2 * ((2 : ℝ) ^ (k - 2) * Real.log 2) =
        (2 : ℝ) ^ (k - 2) * (Real.log 2 * Real.log 2) by ring]
      linarith
    linarith
  have hlogkm1 : Real.log (k : ℝ) - 2 / (k : ℝ) < Real.log ((k : ℝ) - 1) := by
    have h1k : 1 / (k : ℝ) < 1 / 2 := by rw [div_lt_div_iff₀ hk_pos (by norm_num)]; linarith
    rw [show (k : ℝ) - 1 = (k : ℝ) * (1 - 1 / (k : ℝ)) by field_simp [hk_pos.ne'],
      Real.log_mul hk_pos.ne' (by linarith)]
    have hsub := log_one_sub_gt (x := 1 / (k : ℝ)) (by positivity) h1k
    linarith [show -2 * (1 / (k : ℝ)) = -(2 / (k : ℝ)) by ring]
  have h4k : 4 / ((k : ℝ) * Real.log 2) < 0.2 := by
    rw [div_lt_iff₀ (mul_pos hk_pos hlog2_pos)]; nlinarith
  have hN_div : N / Real.log 2 < (k : ℝ) + 1 + ((k : ℝ) - 2) * Real.log (k : ℝ) / Real.log 2 +
      4 / ((k : ℝ) * Real.log 2) := by
    have hnum : N <
        ((k : ℝ) + 1) * Real.log 2 + ((k : ℝ) - 2) * Real.log (k : ℝ) + 4 / (k : ℝ) := by
      dsimp only [N]; push_cast
      linarith [show 2 * (2 / (k : ℝ)) = 4 / (k : ℝ) by ring]
    have hdiv := div_lt_div_of_pos_right hnum hlog2_pos
    have hrew :
        (((k : ℝ) + 1) * Real.log 2 + ((k : ℝ) - 2) * Real.log (k : ℝ) + 4 / (k : ℝ)) /
            Real.log 2 =
          (k : ℝ) + 1 + ((k : ℝ) - 2) * Real.log (k : ℝ) / Real.log 2 +
            4 / ((k : ℝ) * Real.log 2) := by
      field_simp [hk_pos.ne', hlog2_pos.ne']
    linarith
  have hsplit : (N / Real.log 2) * (1 + 2 * x) =
      N / Real.log 2 + (N / Real.log 2) * (2 * x) := by ring
  linarith

private lemma n_gt_lower_of_sol {k n : ℕ} (hsol : IsMainSolution k n) (hk200 : 200 < k) :
    (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 - 0.1 < (n : ℝ) := by
  have hk2 := hsol.two_le
  have hkr : (201 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk200
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have hlog2_lo : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith
  have hn2 : 2 ≤ n := two_le_n_of_solution hsol (by omega)
  have h2k_gt := fifty_sq_lt_two_pow hk200
  have h2np1 : (Int.kGenLucas k (n : ℤ) : ℝ) < (2 : ℝ) ^ (n + 1) := by
    have h1 := Real.kGenLucas_le_two_mul_kGenFibDomRoot_pow hk2 n
    have h2 := pow_lt_pow_left₀ (Real.kGenFibDomRoot_lt_two hk2)
      (Real.kGenFibDomRoot_pos hk2).le (by omega : n ≠ 0)
    rw [pow_succ']; linarith
  rw [hsol.cast_real_eq] at h2np1
  have hfactor :
      ((2 : ℝ) ^ (k + 1) * (k : ℝ) ^ k - ((k : ℝ) + 1) ^ (k + 1)) / ((k : ℝ) - 1) ^ 2 =
        ((2 : ℝ) ^ (k + 1) * (k : ℝ) ^ k / ((k : ℝ) - 1) ^ 2) *
          (1 - ((k : ℝ) + 1) ^ (k + 1) / ((2 : ℝ) ^ (k + 1) * (k : ℝ) ^ k)) := by
    have h1 : ((k : ℝ) - 1) ^ 2 ≠ 0 := (sq_pos_of_pos hk1_pos).ne'
    have h2 : (2 : ℝ) ^ (k + 1) * (k : ℝ) ^ k ≠ 0 := by positivity
    field_simp [h1, h2]
  set y : ℝ := ((k : ℝ) + 1) / (2 : ℝ) ^ (k - 1)
  have hterm_lt : ((k : ℝ) + 1) ^ (k + 1) / ((2 : ℝ) ^ (k + 1) * (k : ℝ) ^ k) < y := by
    have h4 := one_add_inv_pow_lt_four (k := k) (by omega)
    rw [show 1 + 1 / (k : ℝ) = ((k : ℝ) + 1) / (k : ℝ) by field_simp [hk_pos.ne'], div_pow]
      at h4
    rw [pow_succ, show (2 : ℝ) ^ (k + 1) = 4 * (2 : ℝ) ^ (k - 1) by
      rw [show k + 1 = 2 + (k - 1) by omega, pow_add]; norm_num]
    calc ((k : ℝ) + 1) ^ k * ((k : ℝ) + 1) / (4 * (2 : ℝ) ^ (k - 1) * (k : ℝ) ^ k)
        = (((k : ℝ) + 1) ^ k / (k : ℝ) ^ k) * (((k : ℝ) + 1) / (4 * (2 : ℝ) ^ (k - 1))) := by
          ring
      _ < 4 * (((k : ℝ) + 1) / (4 * (2 : ℝ) ^ (k - 1))) :=
          mul_lt_mul_of_pos_right h4 (by positivity)
      _ = y := by dsimp only [y]; ring
  have h2km1 : (2 : ℝ) ^ (k - 1) = 2 * (2 : ℝ) ^ (k - 2) := by
    conv_lhs => rw [show k - 1 = (k - 2) + 1 by omega]
    exact pow_succ' 2 (k - 2)
  have hy_lt : y < 1 / 2 := by
    dsimp only [y]; rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; nlinarith
  have h1my_pos : 0 < 1 - y := by linarith
  have hmain_lt : ((2 : ℝ) ^ (k + 1) * (k : ℝ) ^ k / ((k : ℝ) - 1) ^ 2) * (1 - y) <
      (2 : ℝ) ^ (n + 1) := by
    rw [hfactor] at h2np1
    exact (mul_lt_mul_of_pos_left (by linarith) (by positivity)).trans h2np1
  have hlog_lt := Real.log_lt_log (by positivity) hmain_lt
  rw [Real.log_mul (by positivity) h1my_pos.ne', Real.log_div (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow, Real.log_pow, Real.log_pow] at hlog_lt
  have hlog1my := log_one_sub_gt (show 0 < y by positivity) hy_lt
  have hy_err : 2 * y / Real.log 2 < 0.1 := by
    dsimp only [y]
    rw [div_lt_iff₀ hlog2_pos, h2km1,
      show 2 * (((k : ℝ) + 1) / (2 * (2 : ℝ) ^ (k - 2))) = ((k : ℝ) + 1) / (2 : ℝ) ^ (k - 2) by
        ring, div_lt_iff₀ (by positivity)]
    nlinarith
  have hdiv := div_lt_div_of_pos_right hlog_lt hlog2_pos
  have h1 : (((k + 1 : ℕ) : ℝ) * Real.log 2 + (k : ℝ) * Real.log (k : ℝ) -
      (2 : ℕ) * Real.log ((k : ℝ) - 1) + Real.log (1 - y)) / Real.log 2 =
      ((k : ℝ) + 1) + ((k : ℝ) * Real.log (k : ℝ) - 2 * Real.log ((k : ℝ) - 1)) / Real.log 2 +
        Real.log (1 - y) / Real.log 2 := by push_cast; field_simp [hlog2_pos.ne']; ring
  have h2 : (((n + 1 : ℕ) : ℝ) * Real.log 2) / Real.log 2 = (n : ℝ) + 1 := by
    push_cast; field_simp [hlog2_pos.ne']
  have h3 : -(2 * y / Real.log 2) < Real.log (1 - y) / Real.log 2 := by
    rw [← neg_div]; exact div_lt_div_of_pos_right (by linarith) hlog2_pos
  have hkm2 : ((k : ℝ) - 2) * Real.log (k : ℝ) / Real.log 2 <
      ((k : ℝ) * Real.log (k : ℝ) - 2 * Real.log ((k : ℝ) - 1)) / Real.log 2 := by
    have hlt := Real.log_lt_log hk1_pos (show (k : ℝ) - 1 < (k : ℝ) by linarith)
    exact div_lt_div_of_pos_right (by linarith) hlog2_pos
  linarith

/-- **Lemma 6.1**: Every solution $(k, n)$ to
$L_n^{(k)} = \lvert\mathrm{Disc}(g_k)\rvert$ with $k \ge 2$ and $n \ge 0$ satisfies $k > 200$ and
\[
  k + \frac{(k - 2)\log k}{\log 2} - 0.1 < n < k + \frac{(k - 2)\log k}{\log 2} + 2.3.
\] -/
theorem lemma_n_bounds {k n : ℕ} (hsol : IsMainSolution k n) :
    200 < k ∧
      (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 - 0.1 < (n : ℝ) ∧
      (n : ℝ) < (k : ℝ) + ((k : ℝ) - 2) * Real.log k / Real.log 2 + 2.3 := by
  have hk200 : 200 < k := by
    by_contra hle; exact no_solution_of_k_le_200 hsol (by omega)
  exact ⟨hk200, n_gt_lower_of_sol hsol hk200, n_lt_upper_of_sol hsol hk200⟩

/-! ### Section 6.2: Exponential and Logarithmic Proximity Estimates -/

private lemma n_lt_two_rpow_half {k n : ℕ} (hsol : IsMainSolution k n) (hk : 200 < k) :
    (n : ℝ) < (2 : ℝ) ^ ((k : ℝ) / 2) := by
  have ⟨_, _, hn_hi⟩ := lemma_n_bounds hsol
  have hkr : (201 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2_lo : (0.693 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
  have hlogk_lt : Real.log (k : ℝ) < (k : ℝ) := by
    linarith [Real.log_le_sub_one_of_pos (show (0 : ℝ) < (k : ℝ) by linarith)]
  have hn_sq : (n : ℝ) < 3 * (k : ℝ) ^ 2 := by
    have : ((k : ℝ) - 2) * Real.log (k : ℝ) / Real.log 2 < 2 * (k : ℝ) ^ 2 := by
      rw [div_lt_iff₀ (by linarith)]; nlinarith
    nlinarith
  set m := k / 2
  have h3k2 : 3 * k ^ 2 < 2 ^ m :=
    (show 3 * k ^ 2 ≤ 15 * m ^ 2 by nlinarith [show k ≤ 2 * m + 1 by omega]).trans_lt
      (fifteen_mul_sq_lt_two_pow (by omega))
  have hm2 : 2 * m ≤ k := Nat.mul_div_le k 2
  have hm2R : (2 : ℝ) * (m : ℝ) ≤ (k : ℝ) := by exact_mod_cast hm2
  have hpow_le : ((2 ^ m : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := by
    rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
  have h3k2R : 3 * (k : ℝ) ^ 2 < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast h3k2
  linarith

/-- **Exponential proximity**: For any solution $(k, n)$ with $k > 200$, there
exists $\varepsilon \in \{1, -1\}$ such that
\[
  \left\lvert \left( (3(k-1)^2)^{-1} \cdot 2^{k - n + 3} \cdot k^k \right)^\varepsilon - 1
  \right\rvert < \frac{73}{2^{k/2}}.
\] -/
theorem exists_sign_abs_gamma_lt {k n : ℕ} (hsol : IsMainSolution k n) (hk : 200 < k) :
    ∃ ε : ℤ, (ε = 1 ∨ ε = -1) ∧
      |(((3 * ((k : ℝ) - 1) ^ 2)⁻¹ * (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 3) *
        (k : ℝ) ^ k) ^ ε) - 1| < 73 / (2 : ℝ) ^ ((k : ℝ) / 2) := by
  have hk2 := hsol.two_le
  have hkr : (201 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  have ⟨_, hn_lo, _⟩ := lemma_n_bounds hsol
  have hbin1 :=
    Real.abs_kGenLucas_sub_binet_lt_three_halves hk2 (by omega : 2 - (k : ℤ) ≤ (n : ℤ))
  have hbin2 := Real.abs_kGenLucas_binet_sub_three_mul_two_zpow_lt hk2
    (by omega : 2 - (k : ℤ) ≤ (n : ℤ)) (by simpa using n_lt_two_rpow_half hsol hk)
  set S : ℝ := (2 : ℝ) ^ ((k : ℝ) / 2)
  have hS_pos : 0 < S := Real.rpow_pos_of_pos two_pos _
  have h32_2n : 3 * (2 : ℝ) ^ ((n : ℤ) - 2) * (36 / S) = (2 : ℝ) ^ (n : ℤ) * (27 / S) := by
    rw [zpow_sub₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; norm_num; ring
  have h32_lt : (3 / 2 : ℝ) < (2 : ℝ) ^ (n : ℤ) * (27 / S) := by
    have hlog2_pos : (0 : ℝ) < Real.log 2 := by linarith [Real.log_two_gt_d9]
    have hnk2 : (k : ℝ) / 2 < (n : ℝ) := by
      have : 0 < ((k : ℝ) - 2) * Real.log (k : ℝ) / Real.log 2 :=
        div_pos (mul_pos (by linarith) (Real.log_pos (by linarith))) hlog2_pos
      linarith
    have hS_lt : S < (2 : ℝ) ^ (n : ℤ) := by
      rw [← Real.rpow_intCast]
      exact Real.rpow_lt_rpow_of_exponent_lt (by norm_num) (by simpa using hnk2)
    have : (27 : ℝ) < (2 : ℝ) ^ (n : ℤ) * (27 / S) := by
      rw [mul_div_assoc', lt_div_iff₀ hS_pos]; linarith
    linarith
  set A : ℝ := (2 : ℝ) ^ (k + 1) * (k : ℝ) ^ k / ((k : ℝ) - 1) ^ 2
  set B : ℝ := 3 * (2 : ℝ) ^ ((n : ℤ) - 2)
  have hA_pos : 0 < A := by positivity
  have hB_pos : 0 < B := mul_pos (by norm_num) (zpow_pos two_pos _)
  have hAB_diff : |A - B| < (2 : ℝ) ^ ((n : ℤ) + 1) * (27 / S) +
      ((k : ℝ) + 1) ^ (k + 1) / ((k : ℝ) - 1) ^ 2 := by
    have hL_sub : |(Int.kGenLucas k (n : ℤ) : ℝ) - B| < (2 : ℝ) ^ ((n : ℤ) + 1) * (27 / S) := by
      have htri := abs_sub_le (Int.kGenLucas k (n : ℤ) : ℝ)
        (Real.kGenFibWeight k (Real.kGenFibDomRoot k) *
          (2 * Real.kGenFibDomRoot k - 1) * Real.kGenFibDomRoot k ^ ((n : ℤ) - 1)) B
      rw [zpow_add_one₀ (two_ne_zero : (2 : ℝ) ≠ 0)]; linarith
    have hA_sub : A - B = ((Int.kGenLucas k (n : ℤ) : ℝ) - B) +
        ((k : ℝ) + 1) ^ (k + 1) / ((k : ℝ) - 1) ^ 2 := by
      rw [hsol.cast_real_eq, sub_div]; dsimp only [A]; ring
    rw [hA_sub]
    have htri := abs_add_le ((Int.kGenLucas k (n : ℤ) : ℝ) - B)
      (((k : ℝ) + 1) ^ (k + 1) / ((k : ℝ) - 1) ^ 2)
    have hpos : (0 : ℝ) < ((k : ℝ) + 1) ^ (k + 1) / ((k : ℝ) - 1) ^ 2 := by positivity
    rw [abs_of_pos hpos] at htri
    linarith
  have hratio : A / B = (3 * ((k : ℝ) - 1) ^ 2)⁻¹ * (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 3) *
      (k : ℝ) ^ k := by
    dsimp only [A, B]
    have hpow : (2 : ℝ) ^ (k + 1) / (2 : ℝ) ^ ((n : ℤ) - 2) =
        (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 3) := by
      rw [← zpow_natCast (2 : ℝ) (k + 1), ← zpow_sub₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
      congr 1; push_cast; ring
    have h1 : ((k : ℝ) - 1) ^ 2 ≠ 0 := (sq_pos_of_pos hk1_pos).ne'
    have h2 : (2 : ℝ) ^ ((n : ℤ) - 2) ≠ 0 := (zpow_pos two_pos _).ne'
    rw [← hpow]; field_simp [h1, h2]
  have hmax_bd : |A - B| / max A B < 73 / S := by
    have h1 : |A - B| / max A B <
        ((2 : ℝ) ^ ((n : ℤ) + 1) * (27 / S)) / max A B +
          (((k : ℝ) + 1) ^ (k + 1) / ((k : ℝ) - 1) ^ 2) / max A B := by
      rw [← add_div]; exact div_lt_div_of_pos_right hAB_diff (lt_max_of_lt_left hA_pos)
    have ht1 : ((2 : ℝ) ^ ((n : ℤ) + 1) * (27 / S)) / max A B ≤ 72 / S := by
      refine (div_le_div_of_nonneg_left (by positivity) hB_pos (le_max_right A B)).trans_eq ?_
      dsimp only [B]
      rw [show (n : ℤ) + 1 = ((n : ℤ) - 2) + 3 by ring, zpow_add₀ (two_ne_zero : (2 : ℝ) ≠ 0)]
      have h2ne : (2 : ℝ) ^ ((n : ℤ) - 2) ≠ 0 := (zpow_pos two_pos _).ne'
      field_simp [h2ne, hS_pos.ne']; ring
    have ht2 : (((k : ℝ) + 1) ^ (k + 1) / ((k : ℝ) - 1) ^ 2) / max A B < 1 / S := by
      have hleA := div_le_div_of_nonneg_left
        (by positivity : (0 : ℝ) ≤ ((k : ℝ) + 1) ^ (k + 1) / ((k : ℝ) - 1) ^ 2)
        hA_pos (le_max_left A B)
      have h4 := one_add_inv_pow_lt_four (k := k) (by omega)
      rw [show 1 + 1 / (k : ℝ) = ((k : ℝ) + 1) / (k : ℝ) by field_simp [hk_pos.ne'], div_pow]
        at h4
      have hsimp : (((k : ℝ) + 1) ^ (k + 1) / ((k : ℝ) - 1) ^ 2) / A =
          (((k : ℝ) + 1) ^ k / (k : ℝ) ^ k) *
            (((k : ℝ) + 1) / (4 * (2 : ℝ) ^ (k - 1))) := by
        dsimp only [A]
        rw [pow_succ, show (2 : ℝ) ^ (k + 1) = 4 * (2 : ℝ) ^ (k - 1) by
          rw [show k + 1 = 2 + (k - 1) by omega, pow_add]; norm_num]
        have h1ne : ((k : ℝ) - 1) ^ 2 ≠ 0 := (sq_pos_of_pos hk1_pos).ne'
        field_simp [h1ne]
      have hlt : (((k : ℝ) + 1) ^ (k + 1) / ((k : ℝ) - 1) ^ 2) / A <
          ((k : ℝ) + 1) / (2 : ℝ) ^ (k - 1) := by
        rw [hsimp]
        calc (((k : ℝ) + 1) ^ k / (k : ℝ) ^ k) *
              (((k : ℝ) + 1) / (4 * (2 : ℝ) ^ (k - 1)))
            < 4 * (((k : ℝ) + 1) / (4 * (2 : ℝ) ^ (k - 1))) :=
              mul_lt_mul_of_pos_right h4 (by positivity)
          _ = ((k : ℝ) + 1) / (2 : ℝ) ^ (k - 1) := by ring
      have hk1_lt : ((k : ℝ) + 1) / (2 : ℝ) ^ (k - 1) < 1 / S := by
        rw [div_lt_div_iff₀ (by positivity) hS_pos, one_mul]
        have hmul : (2 : ℝ) ^ ((k : ℝ) / 2 - 1) * S = (2 : ℝ) ^ (k - 1) := by
          dsimp only [S]; rw [← Real.rpow_add two_pos, ← Real.rpow_natCast]
          congr 1; rw [Nat.cast_sub (by omega : 1 ≤ k), Nat.cast_one]; ring
        rw [← hmul]
        apply mul_lt_mul_of_pos_right _ hS_pos
        set m := k / 2 - 1
        have h1 : k + 1 < 2 ^ m := by
          have := fifteen_mul_sq_lt_two_pow (by omega : 11 ≤ m)
          nlinarith [show k ≤ 2 * m + 3 by omega]
        have hm_le : 2 * (m + 1) ≤ k := by dsimp [m]; omega
        have hm_leR : (2 : ℝ) * ((m : ℝ) + 1) ≤ (k : ℝ) := by exact_mod_cast hm_le
        have h2 : ((2 ^ m : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2 - 1) := by
          rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
          exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by linarith)
        have h1R : (k : ℝ) + 1 < ((2 ^ m : ℕ) : ℝ) := by exact_mod_cast h1
        linarith
      exact (hleA.trans_lt hlt).trans hk1_lt
    linarith [show (72 : ℝ) / S + 1 / S = 73 / S by ring]
  by_cases hAB : A ≤ B
  · refine ⟨1, Or.inl rfl, ?_⟩
    rw [zpow_one, ← hratio, show A / B - 1 = (A - B) / B by field_simp [hB_pos.ne'],
      abs_div, abs_of_pos hB_pos]
    rwa [max_eq_right hAB] at hmax_bd
  · refine ⟨-1, Or.inr rfl, ?_⟩
    rw [zpow_neg_one, ← hratio, inv_div,
      show B / A - 1 = -(A - B) / A by field_simp [hA_pos.ne']; ring,
      abs_div, abs_neg, abs_of_pos hA_pos]
    rwa [max_eq_left (le_of_not_ge hAB)] at hmax_bd

/-- **Logarithmic proximity**: For any solution $(k, n)$ with $k > 200$,
\[
  \lvert k \log k - (n - k - 3) \log 2 - \log(3(k - 1)^2) \rvert < \frac{146}{2^{k/2}}.
\] -/
theorem abs_log_gamma_lt {k n : ℕ} (hsol : IsMainSolution k n) (hk : 200 < k) :
    |(k : ℝ) * Real.log k - ((n : ℝ) - k - 3) * Real.log 2 -
        Real.log (3 * ((k : ℝ) - 1) ^ 2)| <
      146 / (2 : ℝ) ^ ((k : ℝ) / 2) := by
  obtain ⟨ε, hε, hΓ⟩ := exists_sign_abs_gamma_lt hsol hk
  set X : ℝ :=
    (3 * ((k : ℝ) - 1) ^ 2)⁻¹ * (2 : ℝ) ^ ((k : ℤ) - (n : ℤ) + 3) * (k : ℝ) ^ k
  have hkr : (201 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk_pos : (0 : ℝ) < (k : ℝ) := by linarith
  have hk1_pos : (0 : ℝ) < (k : ℝ) - 1 := by linarith
  set δ : ℝ := 73 / (2 : ℝ) ^ ((k : ℝ) / 2)
  have hδ_lt : δ < 1 / 2 := by
    have h8 : ((2 ^ 8 : ℕ) : ℝ) ≤ (2 : ℝ) ^ ((k : ℝ) / 2) := by
      rw [Nat.cast_pow, Nat.cast_ofNat, ← Real.rpow_natCast]
      exact Real.rpow_le_rpow_of_exponent_le (by norm_num) (by norm_num; linarith)
    norm_num at h8
    dsimp only [δ]
    rw [div_lt_div_iff₀ (Real.rpow_pos_of_pos two_pos _) (by norm_num)]
    linarith
  have hlog : |Real.log (X ^ ε)| < 2 * δ := by
    have ⟨hl, hr⟩ := abs_lt.mp hΓ
    have hδ_pos : 0 < δ := lt_of_le_of_lt (abs_nonneg _) hΓ
    have hX_pos : 0 < X ^ ε := by linarith
    refine abs_lt.mpr ⟨?_, by linarith [Real.log_le_sub_one_of_pos hX_pos]⟩
    by_cases hx1 : X ^ ε < 1
    · have h := log_one_sub_gt (show 0 < 1 - X ^ ε by linarith) (by linarith)
      rw [show 1 - (1 - X ^ ε) = X ^ ε by ring] at h; linarith
    · linarith [Real.log_nonneg (show 1 ≤ X ^ ε by linarith)]
  have hlog_eq : |Real.log (X ^ ε)| = |Real.log X| := by
    rcases hε with rfl | rfl <;> simp [Real.log_inv]
  rw [hlog_eq] at hlog
  have hlogX : Real.log X =
      (k : ℝ) * Real.log (k : ℝ) - ((n : ℝ) - (k : ℝ) - 3) * Real.log 2 -
        Real.log (3 * ((k : ℝ) - 1) ^ 2) := by
    dsimp only [X]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity),
      Real.log_inv, Real.log_zpow, Real.log_pow]
    push_cast; ring
  rw [hlogX] at hlog
  linarith [show 2 * δ = 146 / (2 : ℝ) ^ ((k : ℝ) / 2) by dsimp only [δ]; ring]

end Papers.arxiv_2504_02514
