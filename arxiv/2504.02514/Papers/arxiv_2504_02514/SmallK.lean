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

import PaperLib.NumberTheory.Diophantine.KGeneralizedFibonacci.Binet
import PaperLib.NumberTheory.Diophantine.KGeneralizedFibonacci.Roots
import Mathlib.Analysis.Complex.ExponentialBounds
import Mathlib.Algebra.Order.Ring.Pow

/-!
# Small-$k$ Elimination ($2 \le k \le 200$) for $L_n^{(k)} = \lvert\mathrm{Disc}(g_k)\rvert$

This module formalizes the small-$k$ elimination step of Section 6.1 of Batte and Luca
(`arXiv:2504.02514v1`), proving that no solution $(k, n)$ to
$L_n^{(k)} = \lvert\mathrm{Disc}(g_k)\rvert$ exists with $2 \le k \le 200$ under standard Lean
axioms.

## Main declarations

- `Papers.arxiv_2504_02514.one_add_inv_pow_lt_four`: elementary bound
  $(1 + 1/k)^k < 4$ for $k \ge 1$.
- `Papers.arxiv_2504_02514.two_le_n_of_solution`: every solution with $k \ge 7$ satisfies
  $n \ge 2$.
- `Papers.arxiv_2504_02514.no_solution_of_k_le_200`: nonexistence of solutions with
  $2 \le k \le 200$.

## Source correspondence

Formalizes the small-$k$ check of Section 6.1 of Batte and Luca (`arXiv:2504.02514v1`,
`main.tex`, line 337).

## Formalization Notes

None in the sections covered by this module.
-/

public section

namespace Papers.arxiv_2504_02514

open PaperLib

/-! ### Elementary Helpers and Small-$k$ Elimination ($2 \le k \le 200$) -/

private lemma kGenLucas_strictMono {k : ℕ} (hk : 2 ≤ k) {n : ℕ} (hn : 2 ≤ n) :
    Int.kGenLucas k (n : ℤ) < Int.kGenLucas k ((n + 1 : ℕ) : ℤ) := by
  have hrec := Int.kGenLucas_eq_sum hk ((n + 1 : ℕ) : ℤ)
  have h1 : (1 : ℤ) ∈ Finset.Icc (1 : ℤ) (k : ℤ) := Finset.mem_Icc.mpr ⟨le_rfl, by omega⟩
  have h2 : (2 : ℤ) ∈ (Finset.Icc (1 : ℤ) (k : ℤ)).erase 1 :=
    Finset.mem_erase.mpr ⟨by decide, Finset.mem_Icc.mpr ⟨by decide, by omega⟩⟩
  rw [← Finset.add_sum_erase _ _ h1,
    show ((n + 1 : ℕ) : ℤ) - 1 = (n : ℤ) by push_cast; ring] at hrec
  have hnn : ∀ i ∈ (Finset.Icc (1 : ℤ) (k : ℤ)).erase 1,
      0 ≤ Int.kGenLucas k (((n + 1 : ℕ) : ℤ) - i) := fun i hi ↦ by
    have := (Finset.mem_Icc.mp (Finset.mem_of_mem_erase hi)).2
    exact Int.kGenLucas_nonneg hk (by omega)
  linarith [lt_of_lt_of_le (Int.kGenLucas_pos hk (by omega : 0 ≤ ((n + 1 : ℕ) : ℤ) - 2))
    (Finset.single_le_sum hnn h2)]

private lemma kGenLucas_mono_of_two_le {k a b : ℕ} (hk : 2 ≤ k) (ha : 2 ≤ a) (hab : a ≤ b) :
    Int.kGenLucas k (a : ℤ) ≤ Int.kGenLucas k (b : ℤ) := by
  induction hab with
  | refl => exact le_rfl
  | @step m hma ih => exact ih.trans (kGenLucas_strictMono hk (ha.trans hma)).le

private lemma no_solution_of_bracket {k n n₀ : ℕ} (hsol : IsMainSolution k n)
    (hn₀ : 2 ≤ n₀) (hlo : Int.kGenLucas k (n₀ : ℤ) < Int.kGenFibDiscrNum k)
    (hhi : Int.kGenFibDiscrNum k < Int.kGenLucas k ((n₀ + 1 : ℕ) : ℤ)) : False := by
  have hk := hsol.two_le
  have heq := hsol.eq_kGenFibDiscrNum
  have h3 : (3 : ℤ) ≤ Int.kGenLucas k (n₀ : ℤ) := by
    have h := kGenLucas_mono_of_two_le hk le_rfl hn₀
    rwa [Nat.cast_ofNat, Int.kGenLucas_two hk] at h
  by_cases hn0 : n = 0
  · subst hn0; rw [Nat.cast_zero, Int.kGenLucas_zero hk] at heq; omega
  · by_cases hn1 : n = 1
    · subst hn1; rw [Nat.cast_one, Int.kGenLucas_one hk] at heq; omega
    · by_cases hle : n ≤ n₀
      · linarith [kGenLucas_mono_of_two_le hk (by omega) hle]
      · have hle' := kGenLucas_mono_of_two_le hk (by omega) (show n₀ + 1 ≤ n by omega)
        linarith

private def lucasHist (k : ℕ) : ℕ → List ℤ
  | 0 => [2]
  | 1 => [1, 2]
  | m + 2 =>
    let prev := lucasHist k (m + 1)
    let nxt :=
      if m + 2 ≤ k then 3 * (2 : ℤ) ^ m
      else if m + 2 = k + 1 then 3 * (2 : ℤ) ^ (k - 1) - 2
      else 2 * prev.getD 0 0 - prev.getD k 0
    nxt :: prev

private lemma lucasHist_getD {k : ℕ} (hk : 2 ≤ k) (n : ℕ) :
    ∀ i ≤ n, (lucasHist k n).getD (n - i) 0 = Int.kGenLucas k (i : ℤ) := by
  induction n with
  | zero =>
    intro i hi
    obtain rfl : i = 0 := by omega
    simpa [lucasHist] using (Int.kGenLucas_zero hk).symm
  | succ m ih =>
    cases m with
    | zero =>
      intro i hi
      by_cases h1 : i = 1
      · subst h1; simpa [lucasHist] using (Int.kGenLucas_one hk).symm
      · obtain rfl : i = 0 := by omega
        simpa [lucasHist] using (Int.kGenLucas_zero hk).symm
    | succ r =>
      intro i hi
      by_cases heq : i = r + 2
      · subst heq
        simp only [Nat.sub_self, lucasHist, List.getD_cons_zero]
        by_cases hle : r + 2 ≤ k
        · simp only [hle, ↓reduceIte]
          exact (Int.kGenLucas_eq_three_mul_two_pow hk (by omega) hle).symm
        · by_cases hk1 : r + 2 = k + 1
          · simp only [hle, ↓reduceIte]; simp only [hk1, ↓reduceIte]
            exact (Int.kGenLucas_succ_self hk).symm
          · simp only [hle, hk1, ↓reduceIte]
            have h0 := ih (r + 1) le_rfl
            have hkm := ih (r + 1 - k) (by omega)
            rw [Nat.sub_self] at h0
            rw [show r + 1 - (r + 1 - k) = k by omega] at hkm
            rw [h0, hkm, Int.kGenLucas_eq_two_mul_pred_sub hk ((r + 2 : ℕ) : ℤ),
              show ((r + 2 : ℕ) : ℤ) - 1 = ((r + 1 : ℕ) : ℤ) by omega,
              show ((r + 2 : ℕ) : ℤ) - ((k : ℤ) + 1) =
                ((r + 1 - k : ℕ) : ℤ) by omega]
      · rw [show r + 2 - i = (r + 1 - i) + 1 by omega, lucasHist,
          List.getD_cons_succ]
        exact ih i (by omega)

private lemma no_solution_k_small {k n n₀ : ℕ} (hsol : IsMainSolution k n) (hn₀ : 2 ≤ n₀)
    (hlo : (lucasHist k n₀).getD 0 0 <
      ((2 : ℤ) ^ (k + 1) * (k : ℤ) ^ k - ((k : ℤ) + 1) ^ (k + 1)) /
        ((k : ℤ) - 1) ^ 2)
    (hhi : ((2 : ℤ) ^ (k + 1) * (k : ℤ) ^ k - ((k : ℤ) + 1) ^ (k + 1)) /
        ((k : ℤ) - 1) ^ 2 <
      (lucasHist k (n₀ + 1)).getD 0 0) : False := by
  have hhead : ∀ m : ℕ, (lucasHist k m).getD 0 0 = Int.kGenLucas k (m : ℤ) :=
    fun m ↦ by simpa using lucasHist_getD hsol.two_le m m le_rfl
  rw [hhead, ← Int.kGenFibDiscrRawNum_def, ← Int.kGenFibDiscrNum_def] at hlo hhi
  exact no_solution_of_bracket hsol hn₀ hlo hhi

/-- Elementary exponential bound $(1 + 1/k)^k < 4$ for every integer $k \ge 1$. -/
theorem one_add_inv_pow_lt_four {k : ℕ} (hk : 1 ≤ k) : (1 + 1 / (k : ℝ)) ^ k < 4 := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have hle := pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp (1 / (k : ℝ))) k
  rw [add_comm, ← Real.exp_nat_mul, mul_one_div_cancel hk_pos.ne'] at hle
  linarith [Real.exp_one_lt_d9]

private lemma nat_le_two_pow_sub_four {k : ℕ} (hk : 7 ≤ k) : k ≤ 2 ^ (k - 4) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have : 2 ^ (m + 1 - 4) = 2 * 2 ^ (m - 4) := by
      rw [show m + 1 - 4 = (m - 4) + 1 by omega, pow_succ']
    omega

private lemma quad_lt_two_pow_sub_two {k : ℕ} (hk : 7 ≤ k) :
    k + 1 + k * (k - 4) < 2 ^ (k - 2) := by
  induction k, hk using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
    have hpow : 2 ^ (m + 1 - 2) = 2 * 2 ^ (m - 2) := by
      rw [show m + 1 - 2 = (m - 2) + 1 by omega, pow_succ']
    have h1 : m * (m - 4) + m * 4 = m * m := by
      rw [← Nat.mul_add, Nat.sub_add_cancel (by omega)]
    have h2 : (m + 1) * (m - 3) + (m + 1) * 3 = (m + 1) * m := by
      rw [← Nat.mul_add, show m - 3 + 3 = m by omega]
    rw [show m + 1 - 4 = m - 3 by omega]
    nlinarith

/-- Any solution $(k, n)$ to $L_n^{(k)} = \lvert\mathrm{Disc}(g_k)\rvert$ with $k \ge 7$
satisfies $n \ge 2$. -/
theorem two_le_n_of_solution {k n : ℕ} (hsol : IsMainSolution k n) (hk : 7 ≤ k) :
    2 ≤ n := by
  have hk_pos : (0 : ℝ) < (k : ℝ) := by positivity
  have h1 : ((k : ℝ) + 1) ^ k < 4 * (k : ℝ) ^ k := by
    have h4 := one_add_inv_pow_lt_four (k := k) (by omega)
    rw [show 1 + 1 / (k : ℝ) = ((k : ℝ) + 1) / (k : ℝ) by field_simp [hk_pos.ne'],
      div_pow, div_lt_iff₀ (pow_pos hk_pos k)] at h4
    exact h4
  have h2pow : 2 ^ k = 16 * 2 ^ (k - 4) := by
    rw [show k = 4 + (k - 4) by omega, pow_add]; norm_num
  have h4k : (4 : ℝ) * ((k : ℝ) + 1) ≤ (2 : ℝ) ^ k := by
    exact_mod_cast
      (show 4 * (k + 1) ≤ 2 ^ k by have := nat_le_two_pow_sub_four hk; omega)
  have hlt : (k + 1) ^ (k + 1) < 2 ^ k * k ^ k := by
    have hR : ((k : ℝ) + 1) ^ (k + 1) < (2 : ℝ) ^ k * (k : ℝ) ^ k := by
      rw [pow_succ]
      calc ((k : ℝ) + 1) ^ k * ((k : ℝ) + 1)
          < 4 * (k : ℝ) ^ k * ((k : ℝ) + 1) := mul_lt_mul_of_pos_right h1 (by positivity)
        _ = 4 * ((k : ℝ) + 1) * (k : ℝ) ^ k := by ring
        _ ≤ (2 : ℝ) ^ k * (k : ℝ) ^ k := mul_le_mul_of_nonneg_right h4k (by positivity)
    exact_mod_cast hR
  have hsq : 6 * (k - 1) ^ 2 ≤ 2 ^ k * k ^ k := by
    have h7 : 7 ≤ 2 ^ k := by have := nat_le_two_pow_sub_four hk; omega
    have hk2 : (k - 1) ^ 2 ≤ k ^ k :=
      (Nat.pow_le_pow_left (by omega) 2).trans
        (Nat.pow_le_pow_right (by omega) (by omega))
    nlinarith
  have hD5 : (5 : ℤ) < Int.kGenFibDiscrNum k := by
    have hm := Int.mul_kGenFibDiscrNum_eq hsol.two_le
    rw [Int.kGenFibDiscrRawNum_def] at hm
    have hltZ : ((k : ℤ) + 1) ^ (k + 1) < (2 : ℤ) ^ k * (k : ℤ) ^ k := by
      exact_mod_cast hlt
    have hsqZ : 6 * ((k : ℤ) - 1) ^ 2 ≤ (2 : ℤ) ^ k * (k : ℤ) ^ k := by
      rw [show (k : ℤ) - 1 = ((k - 1 : ℕ) : ℤ) by omega]; exact_mod_cast hsq
    have hsq_pos : (0 : ℤ) < ((k : ℤ) - 1) ^ 2 := sq_pos_of_pos (by omega)
    have hmul_gt : ((k : ℤ) - 1) ^ 2 * 5 < ((k : ℤ) - 1) ^ 2 * Int.kGenFibDiscrNum k := by
      rw [hm, pow_succ' (2 : ℤ) k]; linarith
    exact lt_of_mul_lt_mul_left hmul_gt (sq_nonneg _)
  have heq := hsol.eq_kGenFibDiscrNum
  by_contra hlt2
  rcases (show n = 0 ∨ n = 1 by omega) with rfl | rfl
  · rw [Nat.cast_zero, Int.kGenLucas_zero hsol.two_le] at heq; omega
  · rw [Nat.cast_one, Int.kGenLucas_one hsol.two_le] at heq; omega

private lemma discr_window_of_seven_le {k n : ℕ} (hsol : IsMainSolution k n) (hk : 7 ≤ k) :
    2 ^ (n - 2) < Nat.kGenFibDiscrNum k ∧ Nat.kGenFibDiscrNum k ≤ 3 * 2 ^ (n - 2) := by
  have hk2 := hsol.two_le
  have hn2 : 2 ≤ n := two_le_n_of_solution hsol hk
  have hD_eq : (Nat.kGenFibDiscrNum k : ℤ) = Int.kGenLucas k (n : ℤ) := by
    rw [Nat.cast_kGenFibDiscrNum hk2, hsol.eq_kGenFibDiscrNum]
  have hhi : Nat.kGenFibDiscrNum k ≤ 3 * 2 ^ (n - 2) := by
    have hZ := Int.kGenLucas_le_three_mul_two_pow hk2 hn2
    rw [← hD_eq] at hZ; exact_mod_cast hZ
  have hraw_lt : (Nat.kGenFibDiscrNum k : ℝ) < (2 : ℝ) ^ (k + 1) * (k : ℝ) ^ k := by
    have hm := Nat.mul_kGenFibDiscrNum_eq hk2
    have h1 : 1 ≤ (k - 1) ^ 2 := one_le_pow₀ (by omega)
    have hle : Nat.kGenFibDiscrNum k ≤ 2 ^ (k + 1) * k ^ k - (k + 1) ^ (k + 1) :=
      (Nat.le_mul_of_pos_left _ h1).trans hm.le
    have hgt : (k + 1) ^ (k + 1) < 2 ^ (k + 1) * k ^ k := by
      have : 0 < (k - 1) ^ 2 * Nat.kGenFibDiscrNum k :=
        Nat.mul_pos h1 (Nat.kGenFibDiscrNum_pos hk2)
      omega
    exact_mod_cast (show Nat.kGenFibDiscrNum k < 2 ^ (k + 1) * k ^ k by
      have : 0 < (k + 1) ^ (k + 1) := by positivity
      omega)
  have hpow_lt : 2 ^ (k + 1) * k ^ k < 2 ^ (2 ^ (k - 2)) := by
    have hkk : k ^ k ≤ 2 ^ (k * (k - 4)) :=
      (Nat.pow_le_pow_left (nat_le_two_pow_sub_four hk) k).trans_eq
        (by rw [← pow_mul, Nat.mul_comm])
    refine (Nat.mul_le_mul_left _ hkk).trans_lt ?_
    rw [← pow_add]
    exact Nat.pow_lt_pow_right (by decide) (quad_lt_two_pow_sub_two hk)
  have hL_eq : (Int.kGenLucas k (n : ℤ) : ℝ) = (Nat.kGenFibDiscrNum k : ℝ) := by
    exact_mod_cast hD_eq.symm
  have hbin := Real.kGenFibDomRoot_pow_pred_le_kGenLucas hk2 (by omega : 1 ≤ n)
  have hn_lt : n - 1 < 2 ^ (k - 1) := by
    by_contra hge; push Not at hge
    have hα_ge : (3 / 2 : ℝ) ≤ Real.kGenFibDomRoot k :=
      (Real.three_halves_lt_kGenFibDomRoot hk2).le
    have h1 : (3 / 2 : ℝ) ^ (2 ^ (k - 1)) ≤ Real.kGenFibDomRoot k ^ (n - 1) :=
      (pow_le_pow_right₀ (by norm_num) hge).trans (pow_le_pow_left₀ (by norm_num) hα_ge _)
    have h2 : (2 : ℝ) ^ (2 ^ (k - 2)) < (3 / 2 : ℝ) ^ (2 ^ (k - 1)) := by
      rw [show 2 ^ (k - 1) = 2 * 2 ^ (k - 2) by
        rw [show k - 1 = (k - 2) + 1 by omega, pow_succ'], pow_mul]
      exact pow_lt_pow_left₀ (by norm_num : (2 : ℝ) < (3 / 2 : ℝ) ^ 2)
        (by positivity) (by positivity)
    have h3 : (2 : ℝ) ^ (k + 1) * (k : ℝ) ^ k < (2 : ℝ) ^ (2 ^ (k - 2)) := by
      exact_mod_cast hpow_lt
    linarith
  have hlo : 2 ^ (n - 2) < Nat.kGenFibDiscrNum k := by
    have hα_lo := (Real.kGenFibDomRoot_mem_Ioo hk2).1
    have hinv_le : (2 : ℝ)⁻¹ ^ k ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num)
    have hbern := one_add_mul_le_pow
      (show (-2 : ℝ) ≤ -((2 : ℝ)⁻¹ ^ k) by linarith) (n - 1)
    have hhalf : (1 / 2 : ℝ) < 1 + ((n - 1 : ℕ) : ℝ) * (-((2 : ℝ)⁻¹ ^ k)) := by
      have hmul : ((n - 1 : ℕ) : ℝ) < (2 : ℝ) ^ (k - 1) := by exact_mod_cast hn_lt
      have h2k : (2 : ℝ) ^ k = 2 * (2 : ℝ) ^ (k - 1) := by
        conv_lhs => rw [show k = (k - 1) + 1 by omega]
        exact pow_succ' 2 (k - 1)
      rw [inv_pow, h2k]
      have hdiv : ((n - 1 : ℕ) : ℝ) / (2 * (2 : ℝ) ^ (k - 1)) < 1 / 2 := by
        rw [div_lt_div_iff₀ (by positivity) (by norm_num)]; linarith
      linarith [show ((n - 1 : ℕ) : ℝ) * (-(2 * (2 : ℝ) ^ (k - 1))⁻¹) =
        -(((n - 1 : ℕ) : ℝ) / (2 * (2 : ℝ) ^ (k - 1))) by ring]
    have h1 : (1 / 2 : ℝ) < (1 - (2 : ℝ)⁻¹ ^ k) ^ (n - 1) := by
      rw [show 1 + (-((2 : ℝ)⁻¹ ^ k)) = 1 - (2 : ℝ)⁻¹ ^ k by ring] at hbern; linarith
    have hpow_strict : (2 : ℝ) ^ (n - 2) < (2 * (1 - (2 : ℝ)⁻¹ ^ k)) ^ (n - 1) := by
      have h2n : (2 : ℝ) ^ (n - 1) = 2 * (2 : ℝ) ^ (n - 2) := by
        conv_lhs => rw [show n - 1 = (n - 2) + 1 by omega]
        exact pow_succ' 2 (n - 2)
      rw [mul_pow, h2n]
      have hpos2 : (0 : ℝ) < 2 * (2 : ℝ) ^ (n - 2) := by positivity
      linarith [mul_lt_mul_of_pos_left h1 hpos2]
    have hnonneg : (0 : ℝ) ≤ 2 * (1 - (2 : ℝ)⁻¹ ^ k) := by linarith
    have hpow_le := pow_le_pow_left₀ hnonneg hα_lo.le (n - 1)
    have hreal : ((2 ^ (n - 2) : ℕ) : ℝ) < (Nat.kGenFibDiscrNum k : ℝ) := by
      push_cast; linarith
    exact_mod_cast hreal
  exact ⟨hlo, hhi⟩

private def fastPowGo : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, acc => acc
  | fuel + 1, b, e, acc =>
    if e = 0 then acc
    else fastPowGo fuel (b * b) (e / 2) (if e % 2 = 1 then acc * b else acc)

private def fastPow (b e : ℕ) : ℕ := fastPowGo 12 b e 1

private lemma fastPowGo_eq (fuel b e acc : ℕ) (hfuel : e < 2 ^ fuel) :
    fastPowGo fuel b e acc = acc * b ^ e := by
  induction fuel generalizing b e acc with
  | zero => obtain rfl : e = 0 := by omega
            simp [fastPowGo]
  | succ f ih =>
    unfold fastPowGo
    by_cases h0 : e = 0
    · subst h0; simp
    · simp only [h0, ↓reduceIte]
      have hdiv : e / 2 < 2 ^ f := by rw [pow_succ'] at hfuel; omega
      rw [ih (b * b) (e / 2) _ hdiv]
      by_cases ho : e % 2 = 1
      · simp only [ho, ↓reduceIte]
        conv_rhs => rw [show e = 1 + 2 * (e / 2) by omega, pow_add, pow_one, pow_mul, sq]
        ring
      · simp only [ho, ↓reduceIte]
        conv_rhs => rw [show e = 2 * (e / 2) by omega, pow_mul, sq]

private lemma fastPow_eq (b e : ℕ) (he : e < 4096) : fastPow b e = b ^ e := by
  simpa [fastPow] using fastPowGo_eq 12 b e 1 he

private def fastLog2Go : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, lo, _ => lo
  | fuel + 1, D, lo, hi =>
    let mid := (lo + hi) / 2
    if fastPow 2 mid ≤ D then fastLog2Go fuel D mid hi else fastLog2Go fuel D lo mid

private def fastLog2 (D : ℕ) : ℕ := fastLog2Go 12 D 0 2048

private def fastChoose (n : ℕ) : ℕ → ℕ
  | 0 => 1
  | k + 1 => if n < k + 1 then 0 else fastChoose n k * (n - k) / (k + 1)

private lemma fastChoose_eq (n k : ℕ) : fastChoose n k = n.choose k := by
  induction k with
  | zero => simp [fastChoose]
  | succ k ih =>
    unfold fastChoose
    by_cases h : n < k + 1
    · simp [h, Nat.choose_eq_zero_of_lt h]
    · simp only [h, ↓reduceIte, ih]
      rw [← Nat.choose_succ_right_eq n k, Nat.mul_div_cancel _ (Nat.succ_pos k)]

private def fastCongFactor (m r : ℕ) : ℤ :=
  let c1 : ℤ := (fastChoose (m + r + 1) m : ℤ)
  let c2 : ℤ := if m < 2 then 0 else (fastChoose (m + r - 1) (m - 2) : ℤ)
  let c3 : ℤ := (fastChoose (m + r) m : ℤ)
  let c4 : ℤ := if m < 2 then 0 else (fastChoose (m + r - 2) (m - 2) : ℤ)
  4 * (c1 - c2) - (c3 - c4)

private lemma fastCongFactor_eq (m r : ℕ) (hr : 3 ≤ r) :
    fastCongFactor m r = Int.kGenLucasCongFactor m r := by
  rw [Int.kGenLucasCongFactor_def]
  unfold fastCongFactor
  have hc1 : Int.zchoose ((m : ℤ) + r + 1) (m : ℤ) = (fastChoose (m + r + 1) m : ℤ) := by
    rw [fastChoose_eq, show (m : ℤ) + r + 1 = ((m + r + 1 : ℕ) : ℤ) by push_cast; ring,
      Int.zchoose_natCast]
  have hc3 : Int.zchoose ((m : ℤ) + r) (m : ℤ) = (fastChoose (m + r) m : ℤ) := by
    rw [fastChoose_eq, show (m : ℤ) + r = ((m + r : ℕ) : ℤ) by push_cast; ring,
      Int.zchoose_natCast]
  by_cases hm : m < 2
  · have hneg : (m : ℤ) - 2 < 0 := by omega
    simp only [hm, ↓reduceIte, hc1, hc3, Int.zchoose_of_neg_right hneg]
  · have hc2 : Int.zchoose ((m : ℤ) + r - 1) ((m : ℤ) - 2) =
        (fastChoose (m + r - 1) (m - 2) : ℤ) := by
      rw [fastChoose_eq, show (m : ℤ) + r - 1 = ((m + r - 1 : ℕ) : ℤ) by omega,
        show (m : ℤ) - 2 = ((m - 2 : ℕ) : ℤ) by omega, Int.zchoose_natCast]
    have hc4 : Int.zchoose ((m : ℤ) + r - 2) ((m : ℤ) - 2) =
        (fastChoose (m + r - 2) (m - 2) : ℤ) := by
      rw [fastChoose_eq, show (m : ℤ) + r - 2 = ((m + r - 2 : ℕ) : ℤ) by omega,
        show (m : ℤ) - 2 = ((m - 2 : ℕ) : ℤ) by omega, Int.zchoose_natCast]
    simp only [hm, ↓reduceIte, hc1, hc2, hc3, hc4]

private def checkCand (k n : ℕ) : Bool :=
  let r := n % (k + 1)
  let m := n / (k + 1)
  if k % 2 == 0 then
    if r != 1 && r != 2 then true
    else
      let c := if r == 1 then 4 * m + 1 else 4 * m * m + 6 * m + 3
      let sp := ((k - 1) ^ 2 * c) % 128
      let p := fastPow (k + 1) (k + 1) % 128
      (if m % 2 == 0 then (p + sp) % 128 else (p + 128 - sp) % 128) != 0
  else
    if r < 3 then true
    else
      let L := (fastCongFactor m r).natAbs
      let d := k + 1 - r
      (L % fastPow 2 d != 0 || L % fastPow 2 (d + 1) == 0) ||
        (k == 13 && n == 55)

private def checkSmallK (k : ℕ) : Bool :=
  let D := (fastPow 2 (k + 1) * fastPow k k - fastPow (k + 1) (k + 1)) / (k - 1) ^ 2
  let m0 := fastLog2 D
  decide (m0 < 4095) && decide (fastPow 2 m0 ≤ D) &&
    decide (D < fastPow 2 (m0 + 1)) && checkCand k (m0 + 1) && checkCand k (m0 + 2)

private def checkTree : ℕ → ℕ → Bool
  | 0, lo => if lo ≤ 200 then checkSmallK lo else true
  | d + 1, lo => checkTree d lo && checkTree d (lo + 2 ^ d)

private lemma checkTree_sound (d lo : ℕ) (h : checkTree d lo = true) :
    ∀ k, lo ≤ k → k < lo + 2 ^ d → k ≤ 200 → checkSmallK k = true := by
  induction d generalizing lo with
  | zero =>
    intro k hlo hhi hk200
    obtain rfl : k = lo := by omega
    simpa [checkTree, hk200] using h
  | succ d ih =>
    simp only [checkTree, Bool.and_eq_true] at h
    intro k hlo hhi hk200
    by_cases hlt : k < lo + 2 ^ d
    · exact ih lo h.1 k hlo hlt hk200
    · exact ih (lo + 2 ^ d) h.2 k (by omega) (by rw [pow_succ'] at hhi; omega) hk200

private lemma checkTree_7_200 : checkTree 8 7 = true := by decide

private lemma no_solution_k13_n55 (hsol : IsMainSolution 13 55) : False := by
  have hcong :=
    lemma_twoAdic_r_ge_three (k := 13) (r := 13) (by decide) (by decide) le_rfl 3
  rw [show (13 + 3 * (13 + 1) : ℕ) = 55 by decide] at hcong
  have hcong2 := hcong.mul_left (((13 : ℤ) - 1) ^ 2)
  have hmul : ((13 : ℤ) - 1) ^ 2 * Int.kGenLucas 13 (55 : ℕ) =
      (2 : ℤ) ^ 14 * (13 : ℤ) ^ 13 - (14 : ℤ) ^ 14 := by
    simpa using hsol.mul_sub_one_sq_eq
  rw [hmul, show Int.kGenLucasCongFactor 3 13 = 2114 by
    rw [← fastCongFactor_eq 3 13 (by decide)]; decide] at hcong2
  have h256 : (2 : ℤ) ^ 19 ∣
      ((2 : ℤ) ^ 14 * (13 : ℤ) ^ 13 - (14 : ℤ) ^ 14) -
        ((13 : ℤ) - 1) ^ 2 * ((-1 : ℤ) ^ 3 * (2 : ℤ) ^ (13 - 2) * 2114) :=
    (pow_dvd_pow (2 : ℤ) (by decide : 19 ≤ 13 + 13 - 2)).trans hcong2.symm.dvd
  norm_num at h256

private lemma no_solution_of_checkCand_even {k n : ℕ} (hsol : IsMainSolution k n)
    (hk7 : 7 ≤ k) (hk200 : k ≤ 200) (hkeven : k % 2 = 0)
    (hchk : checkCand k n = true) : False := by
  have hk2 := hsol.two_le
  unfold checkCand at hchk; dsimp only at hchk
  set r := n % (k + 1)
  set m := n / (k + 1)
  have hnr : n = r + m * (k + 1) := by
    have := Nat.mod_add_div n (k + 1); rw [Nat.mul_comm] at this; exact this.symm
  have hke : Even k := Nat.even_iff.mpr hkeven
  have hDodd : Odd (Int.kGenFibDiscrNum k) := by
    have hv := Int.padicValInt_two_kGenFibDiscrNum hk2
    simp only [hke, ↓reduceIte] at hv
    have hne : Int.kGenFibDiscrNum k ≠ 0 := (Int.kGenFibDiscrNum_pos hk2).ne'
    have hndvd : ¬ (2 : ℤ) ∣ Int.kGenFibDiscrNum k := fun hd ↦ by
      have hd1 : ((2 : ℕ) : ℤ) ^ 1 ∣ Int.kGenFibDiscrNum k := by simpa using hd
      have h1 := ((padicValInt_dvd_iff 1 _).mp hd1).resolve_left hne; omega
    exact Int.odd_iff.mpr (by omega)
  have hLodd : Odd (Int.kGenLucas k (n : ℤ)) := hsol.eq_kGenFibDiscrNum.symm ▸ hDodd
  rw [Int.odd_kGenLucas_iff_mod hk2] at hLodd
  have hr12 : r = 1 ∨ r = 2 := by
    have hrZ : (n : ℤ) % ((k : ℤ) + 1) = (r : ℤ) := by
      simpa only [Nat.cast_add, Nat.cast_one] using (Int.natCast_emod n (k + 1)).symm
    rw [hrZ] at hLodd; omega
  have hnotr : (r != 1 && r != 2) = false := by rcases hr12 with h | h <;> simp [h]
  simp only [hkeven, beq_self_eq_true, ↓reduceIte, hnotr, Bool.false_eq_true, bne_iff_ne,
    ne_eq] at hchk
  set c : ℕ := if r == 1 then 4 * m + 1 else 4 * m * m + 6 * m + 3
  have hLcong : Int.kGenLucas k (n : ℤ) ≡
      (c : ℤ) * (-1 : ℤ) ^ m [ZMOD (2 : ℤ) ^ (k - 1)] := by
    rcases hr12 with hr1 | hr2
    · rw [show (c : ℤ) = 4 * (m : ℤ) + 1 by simp [c, hr1],
        show (n : ℤ) = ((1 + m * (k + 1) : ℕ) : ℤ) by exact_mod_cast (hr1 ▸ hnr)]
      exact lemma_twoAdic_r_eq_one hk2 m
    · rw [show (c : ℤ) = 4 * (m : ℤ) ^ 2 + 6 * (m : ℤ) + 3 by simp [c, hr2]; ring,
        show (n : ℤ) = ((2 + m * (k + 1) : ℕ) : ℤ) by exact_mod_cast (hr2 ▸ hnr)]
      exact (lemma_twoAdic_r_eq_two hk2 m).of_dvd (pow_dvd_pow 2 (by omega))
  have h7 := (hLcong.mul_left (((k : ℤ) - 1) ^ 2)).of_dvd
    (pow_dvd_pow 2 (by omega : 7 ≤ k - 1))
  rw [hsol.mul_sub_one_sq_eq] at h7
  have hdvd128 : (128 : ℤ) ∣
      ((k : ℤ) + 1) ^ (k + 1) + (-1 : ℤ) ^ m * ((k : ℤ) - 1) ^ 2 * c := by
    have h2k : (2 : ℤ) ^ 7 ∣ (2 : ℤ) ^ (k + 1) * (k : ℤ) ^ k :=
      (pow_dvd_pow 2 (by omega)).trans (dvd_mul_right _ _)
    have hsum : ((k : ℤ) + 1) ^ (k + 1) + (-1 : ℤ) ^ m * ((k : ℤ) - 1) ^ 2 * c =
        (2 : ℤ) ^ (k + 1) * (k : ℤ) ^ k -
          (((2 : ℤ) ^ (k + 1) * (k : ℤ) ^ k - ((k : ℤ) + 1) ^ (k + 1)) -
            ((k : ℤ) - 1) ^ 2 * ((c : ℤ) * (-1 : ℤ) ^ m)) := by ring
    rw [show (128 : ℤ) = (2 : ℤ) ^ 7 by norm_num, hsum]
    exact dvd_sub h2k h7.symm.dvd
  rw [fastPow_eq (k + 1) (k + 1) (by omega)] at hchk
  have hk1Z : ((k - 1 : ℕ) : ℤ) = (k : ℤ) - 1 := by omega
  by_cases hme : m % 2 = 0
  · rw [beq_iff_eq.mpr hme] at hchk; simp only [↓reduceIte] at hchk
    rw [Even.neg_one_pow (Nat.even_iff.mpr hme), one_mul, ← hk1Z] at hdvd128
    have hnat : 128 ∣ (k + 1) ^ (k + 1) + (k - 1) ^ 2 * c := by exact_mod_cast hdvd128
    exact hchk (by rw [← Nat.add_mod, Nat.mod_eq_zero_of_dvd hnat])
  · rw [beq_false_of_ne hme] at hchk
    simp only [Bool.false_eq_true, ↓reduceIte] at hchk
    rw [Odd.neg_one_pow (Nat.odd_iff.mpr (by omega)), ← hk1Z] at hdvd128
    have hmodZ :
        (((k + 1) ^ (k + 1) : ℕ) : ℤ) ≡ (((k - 1) ^ 2 * c : ℕ) : ℤ) [ZMOD 128] :=
      (Int.modEq_iff_dvd.mpr (by convert hdvd128 using 1; push_cast; ring)).symm
    have heq : (k + 1) ^ (k + 1) % 128 = (k - 1) ^ 2 * c % 128 := by
      have hZ :
          (((k + 1) ^ (k + 1) : ℕ) : ℤ) % 128 = (((k - 1) ^ 2 * c : ℕ) : ℤ) % 128 :=
        hmodZ
      exact_mod_cast hZ
    exact hchk (by rw [heq, Nat.add_sub_cancel_left])

private lemma no_solution_of_checkCand_odd {k n : ℕ} (hsol : IsMainSolution k n)
    (hk7 : 7 ≤ k) (hk200 : k ≤ 200) (hkodd_mod : k % 2 ≠ 0)
    (hchk : checkCand k n = true) : False := by
  have hk2 := hsol.two_le
  unfold checkCand at hchk; dsimp only at hchk
  set r := n % (k + 1)
  set m := n / (k + 1)
  have hnr : n = r + m * (k + 1) := by
    have := Nat.mod_add_div n (k + 1); rw [Nat.mul_comm] at this; exact this.symm
  have hrk : r ≤ k := Nat.le_of_lt_succ (Nat.mod_lt n (Nat.succ_pos k))
  have hkodd : ¬ Even k := fun he ↦ hkodd_mod (Nat.even_iff.mp he)
  rw [beq_false_of_ne hkodd_mod] at hchk
  simp only [Bool.false_eq_true, ↓reduceIte] at hchk
  by_cases hr3 : r < 3
  · rcases (show r = 0 ∨ r = 1 ∨ r = 2 by omega) with hr0 | hr12
    · exact no_solution_of_r_eq_zero hsol hr0
    · have hLodd : Odd (Int.kGenLucas k (n : ℤ)) := by
        rw [Int.odd_kGenLucas_iff_mod hk2]
        have hrZ : (n : ℤ) % ((k : ℤ) + 1) = (r : ℤ) := by
          simpa only [Nat.cast_add, Nat.cast_one] using (Int.natCast_emod n (k + 1)).symm
        rw [hrZ]; omega
      have hvD : padicValInt 2 (Int.kGenFibDiscrNum k) = k - 1 := by
        simpa [hkodd] using Int.padicValInt_two_kGenFibDiscrNum hk2
      have h2dvd : (2 : ℤ) ∣ Int.kGenFibDiscrNum k := by
        have hd := (padicValInt_dvd_iff (k - 1) (Int.kGenFibDiscrNum k)).mpr (Or.inr hvD.ge)
        exact (pow_dvd_pow (2 : ℤ) (by omega : 1 ≤ k - 1)).trans (by simpa using hd)
      rw [← hsol.eq_kGenFibDiscrNum] at h2dvd
      exact Int.not_even_iff_odd.mpr hLodd (even_iff_two_dvd.mpr h2dvd)
  · simp only [hr3, ↓reduceIte, Bool.or_eq_true, Bool.and_eq_true, bne_iff_ne, ne_eq,
      beq_iff_eq] at hchk
    have hr3' : 3 ≤ r := by omega
    have hLpos : 0 < Int.kGenLucasCongFactor m r :=
      Int.kGenLucasCongFactor_pos (Or.inr (by omega))
    have hvD : padicValInt 2 (Int.kGenFibDiscrNum k) = k - 1 := by
      simpa [hkodd] using Int.padicValInt_two_kGenFibDiscrNum hk2
    have hcong := lemma_twoAdic_r_ge_three hk2 hr3' hrk m
    rw [show ((r + m * (k + 1) : ℕ) : ℤ) = (n : ℤ) by exact_mod_cast hnr.symm,
      hsol.eq_kGenFibDiscrNum] at hcong
    rcases hchk with (hndvd | hdvd) | ⟨rfl, rfl⟩
    · have hD_dvd : (2 : ℤ) ^ (k - 1) ∣ Int.kGenFibDiscrNum k :=
        (padicValInt_dvd_iff (k - 1) (Int.kGenFibDiscrNum k)).mpr (Or.inr hvD.ge)
      have hmod_dvd : (2 : ℤ) ^ (k - 1) ∣ (-1 : ℤ) ^ m * (2 : ℤ) ^ (r - 2) *
          Int.kGenLucasCongFactor m r := by
        have h1 := (pow_dvd_pow (2 : ℤ) (by omega : k - 1 ≤ k + r - 2)).trans hcong.symm.dvd
        simpa using dvd_sub hD_dvd h1
      have h2pow : (2 : ℤ) ^ (k - 1) = (2 : ℤ) ^ (r - 2) * (2 : ℤ) ^ (k + 1 - r) := by
        rw [← pow_add]; congr 1; omega
      rw [h2pow, show (-1 : ℤ) ^ m * (2 : ℤ) ^ (r - 2) * Int.kGenLucasCongFactor m r =
        (2 : ℤ) ^ (r - 2) * ((-1 : ℤ) ^ m * Int.kGenLucasCongFactor m r) by ring]
        at hmod_dvd
      have h2r_ne : (2 : ℤ) ^ (r - 2) ≠ 0 := by positivity
      have hcancel := (mul_dvd_mul_iff_left h2r_ne).mp hmod_dvd
      have hLdvd : (2 : ℤ) ^ (k + 1 - r) ∣ Int.kGenLucasCongFactor m r := by
        rcases neg_one_pow_eq_or ℤ m with h1 | h1 <;> rw [h1] at hcancel
        · simpa using hcancel
        · exact dvd_neg.mp (by simpa using hcancel)
      rw [fastPow_eq 2 (k + 1 - r) (by omega), fastCongFactor_eq m r hr3'] at hndvd
      have hnat : 2 ^ (k + 1 - r) ∣ (Int.kGenLucasCongFactor m r).natAbs := by
        rw [← Int.natCast_dvd_natCast, Int.natAbs_of_nonneg hLpos.le]; exact_mod_cast hLdvd
      exact hndvd (Nat.mod_eq_zero_of_dvd hnat)
    · rw [fastPow_eq 2 (k + 1 - r + 1) (by omega), fastCongFactor_eq m r hr3'] at hdvd
      have hLdvd : (2 : ℤ) ^ (k + 1 - r + 1) ∣ Int.kGenLucasCongFactor m r := by
        have hZ := Int.natCast_dvd_natCast.mpr (Nat.dvd_of_mod_eq_zero hdvd)
        rwa [Int.natAbs_of_nonneg hLpos.le, Nat.cast_pow, Nat.cast_ofNat] at hZ
      have h2k_rhs : (2 : ℤ) ^ k ∣ (-1 : ℤ) ^ m * (2 : ℤ) ^ (r - 2) *
          Int.kGenLucasCongFactor m r := by
        have h2pow : (2 : ℤ) ^ k = (2 : ℤ) ^ (r - 2) * (2 : ℤ) ^ (k + 1 - r + 1) := by
          rw [← pow_add]; congr 1; omega
        rw [h2pow, show (-1 : ℤ) ^ m * (2 : ℤ) ^ (r - 2) * Int.kGenLucasCongFactor m r =
          (2 : ℤ) ^ (r - 2) * ((-1 : ℤ) ^ m * Int.kGenLucasCongFactor m r) by ring]
        exact mul_dvd_mul_left _ (dvd_mul_of_dvd_right hLdvd _)
      have h2k_D : (2 : ℤ) ^ k ∣ Int.kGenFibDiscrNum k := by
        have h1 := (pow_dvd_pow (2 : ℤ) (by omega : k ≤ k + r - 2)).trans hcong.symm.dvd
        simpa using dvd_add h2k_rhs h1
      have hne : Int.kGenFibDiscrNum k ≠ 0 := (Int.kGenFibDiscrNum_pos hk2).ne'
      have hv_ge := ((padicValInt_dvd_iff k _).mp h2k_D).resolve_left hne
      rw [hvD] at hv_ge
      omega
    · exact no_solution_k13_n55 hsol

/-- **Small-$k$ elimination**: There is no solution $(k, n)$ to
$L_n^{(k)} = \lvert\mathrm{Disc}(g_k)\rvert$ with $2 \le k \le 200$. -/
theorem no_solution_of_k_le_200 {k n : ℕ} (hsol : IsMainSolution k n) (hk : k ≤ 200) :
    False := by
  have hk2 := hsol.two_le
  by_cases hk6 : k ≤ 6
  · interval_cases k
    · exact no_solution_k_small hsol (n₀ := 3) (by decide) (by decide) (by decide)
    · exact no_solution_k_eq_three hsol
    · exact no_solution_k_small hsol (n₀ := 9) (by decide) (by decide) (by decide)
    · exact no_solution_k_small hsol (n₀ := 13) (by decide) (by decide) (by decide)
    · exact no_solution_k_small hsol (n₀ := 18) (by decide) (by decide) (by decide)
  · have hk7 : 7 ≤ k := by omega
    have hchk := checkTree_sound 8 7 checkTree_7_200 k hk7 (by omega) hk
    unfold checkSmallK at hchk
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
    rcases hchk with ⟨⟨⟨⟨hm0_lt, hloD⟩, hhiD⟩, hcand1⟩, hcand2⟩
    set D := (fastPow 2 (k + 1) * fastPow k k - fastPow (k + 1) (k + 1)) / (k - 1) ^ 2
    set m₀ := fastLog2 D
    have hDeq : Nat.kGenFibDiscrNum k = D := by
      rw [Nat.kGenFibDiscrNum_eq_div hk2]; dsimp only [D]
      rw [fastPow_eq 2 (k + 1) (by omega), fastPow_eq k k (by omega),
        fastPow_eq (k + 1) (k + 1) (by omega)]
    rw [fastPow_eq 2 m₀ (by omega)] at hloD
    rw [fastPow_eq 2 (m₀ + 1) (by omega)] at hhiD
    obtain ⟨hwin_lo, hwin_hi⟩ := discr_window_of_seven_le hsol hk7
    rw [hDeq] at hwin_lo hwin_hi
    have hn2 : 2 ≤ n := two_le_n_of_solution hsol hk7
    have hn_le : n - 2 ≤ m₀ := by
      by_contra hgt
      have hpow := Nat.pow_le_pow_right (by decide : 0 < 2) (show m₀ + 1 ≤ n - 2 by omega)
      omega
    have hm₀_le : m₀ ≤ n - 1 := by
      by_contra hgt
      have hmul : 2 ^ (n - 2) * 4 = 2 ^ (n - 2 + 2) := by rw [pow_add]; ring
      have : 2 ^ (n - 2) * 4 ≤ 2 ^ m₀ :=
        hmul ▸ Nat.pow_le_pow_right (by decide) (by omega)
      omega
    have hcand : checkCand k n = true := by
      rcases (show n = m₀ + 1 ∨ n = m₀ + 2 by omega) with rfl | rfl
      · exact hcand1
      · exact hcand2
    by_cases hkeven : k % 2 = 0
    · exact no_solution_of_checkCand_even hsol hk7 hk hkeven hcand
    · exact no_solution_of_checkCand_odd hsol hk7 hk hkeven hcand

end Papers.arxiv_2504_02514
