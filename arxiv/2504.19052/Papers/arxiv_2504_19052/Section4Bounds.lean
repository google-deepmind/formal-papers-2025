module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Herbert Batte, "On the Largest Prime factor
   of the k-generalized Pell numbers", arXiv:2504.19052 (v1), https://arxiv.org/abs/2504.19052.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical statements
   and proofs translated and formalized in Lean 4; no endorsement by the original authors is
   implied. See README.md.
-/

public import Papers.arxiv_2504_19052.HeightsAndMatveev
public import Papers.arxiv_2504_19052.KPellIdentities

import Mathlib.Analysis.Complex.ExponentialBounds
import Papers.arxiv_2504_19052.Section3Bounds
import Papers.arxiv_2504_19052.SmartAndGuzman
import Papers.arxiv_2504_19052.SmoothFibonacci

/-!
# Section 4 Bounds, Lemma 4.1, and Linear-Form Estimates

Formalizes Section 4.2 (`main.tex` lines 588–726) of Herbert Batte,
*"On the Largest Prime factor of the $k$-generalized Pell numbers"* (`arXiv:2504.19052v1`).

## Main declarations

- `absLogHeight₁_kPellBinetCoeff_le_sharp`: sharp $O(\log k)$ Weil height bound for $f_k(\alpha)$.
- `n_lt_sharp_of_sevenSmooth`, `lemma_4_1_a`: sharp $s = 4$ Matveev bound and Lemma 4.1(a).
- `sum_exponents_le_two_pow_104_of_le_20`, `sum_exponents_le_two_pow_122_of_le_100`,
  `sum_exponents_le_two_pow_138_of_le_400`, `sum_exponents_le_two_pow_148_of_le_1181`,
  `sum_exponents_le_two_pow_156_of_le_2500`, `sum_exponents_le_two_pow_180_of_le_8775`,
  `sum_exponents_le_two_pow_10_of_n_le_480`: dyadic exponent-sum bucket bounds.
- `lemma_4_1_b`, `sum_exponents_le_two_pow_750_of_gt_2500`: Lemma 4.1(b) and $a+b+c+d \le 2^{750}$.
- `abs_tau1_lt`, `abs_tau1_div_log_alpha_lt`, `abs_tau2_lt`, `abs_tau2_div_log_phi_lt`,
  `abs_tau2_div_log_phi_lt_sharp`: linear-form upper bounds for $\tau_1$ and $\tau_2$.

## Source correspondence

From `main.tex` (`arXiv:2504.19052v1`), Section 4.2 (lines 588–726):
Lemma 4.1 (`\label{lem4.1p}`) and linear forms $\tau_1$, $\tau_2$
(`\eqref{eq4.1p}`–`\eqref{eq4.3p}`).

## Formalization notes

None.
-/

public section

namespace Papers.arxiv_2504_19052

open Int Finset Real
open scoped IntermediateField

section Helpers

private def vec6 {T : Type*} (x0 x1 x2 x3 x4 x5 : T) : Fin 6 → T
  | ⟨0, _⟩ => x0 | ⟨1, _⟩ => x1 | ⟨2, _⟩ => x2
  | ⟨3, _⟩ => x3 | ⟨4, _⟩ => x4 | ⟨5, _⟩ => x5

private lemma isIntegral_rat_kPellRoot {k : ℕ} (hk : 2 ≤ k) :
    IsIntegral ℚ (Int.kPellRoot k) :=
  ⟨(Int.kPellCharPoly k).map (algebraMap ℤ ℚ), (Int.monic_kPellCharPoly k).map _,
    by rw [← Polynomial.aeval_def, Polynomial.aeval_map_algebraMap, Int.aeval_kPellRoot hk]⟩

private lemma nth_prime_fin4_eq (i : Fin 4) :
    Nat.nth Nat.Prime i.1 = (![2, 3, 5, 7] : Fin 4 → ℕ) i := by
  fin_cases i <;> first | exact Nat.nth_prime_zero_eq_two | exact Nat.nth_prime_one_eq_three |
    exact Nat.nth_prime_two_eq_five | exact Nat.nth_prime_three_eq_seven

private lemma sevenSmoothProd_eq (a b c d : ℕ) :
    (∏ i : Fin 4, ((![2, 3, 5, 7] : Fin 4 → ℕ) i : ℤ) ^ (![a, b, c, d] : Fin 4 → ℕ) i) =
      (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
  rw [Fin.prod_univ_four]; simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val]
  norm_num

private lemma sevenSmoothProd_nth_eq (a b c d : ℕ) :
    (∏ i : Fin 4, (Nat.nth Nat.Prime i.1 : ℤ) ^ (![a, b, c, d] : Fin 4 → ℕ) i) =
      (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d := by
  simp_rw [nth_prime_fin4_eq]; exact sevenSmoothProd_eq a b c d

private lemma sum_exponents_lt_mul_n {k n a b c d : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n)
    (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    (a + b + c + d : ℝ) < 1.4 * (n : ℝ) := by
  have h := sum_prime_exponents_lt hk hn (p := ![2, 3, 5, 7]) (β := ![a, b, c, d])
    (fun i ↦ by fin_cases i <;> decide) ((sevenSmoothProd_eq a b c d).trans hprod.symm)
  simp only [Fin.sum_univ_four, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val] at h
  linarith only [h]

private lemma log_lt_mul_log_two (x r : ℝ) (p q : ℕ) (hx : 0 < x) (hq : 0 < q)
    (hr : (p : ℝ) / (q : ℝ) ≤ r) (hpow : x ^ q < (2 : ℝ) ^ p) :
    Real.log x < r * Real.log 2 := by
  have hlog := Real.log_lt_log (pow_pos hx q) hpow
  rw [Real.log_pow, Real.log_pow] at hlog
  have hdiv : Real.log x < ((p : ℝ) / (q : ℝ)) * Real.log 2 := by
    rw [div_mul_eq_mul_div, lt_div_iff₀ (Nat.cast_pos.mpr hq)]; linarith only [hlog]
  exact hdiv.trans_le (mul_le_mul_of_nonneg_right hr (Real.log_pos one_lt_two).le)

private lemma log_seven_lt : Real.log 7 < 1947 / 1000 := by
  have hlog := Real.log_lt_log (by positivity) (by norm_num : (7 : ℝ) ^ 5 < 3 ^ 3 * 5 ^ 4)
  rw [Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow,
    Real.log_pow] at hlog
  push_cast at hlog; linarith only [hlog, Real.log_three_lt_d9, Real.log_five_lt_d9]

private lemma log_kPellRoot_gt {k : ℕ} (hk : 2 ≤ k) :
    (88 / 100 : ℝ) < Real.log (Int.kPellRoot k) := by
  have hb := Real.exp_bound (x := (22 / 25 : ℝ)) (by norm_num) (n := 6) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb
  norm_num [Nat.factorial] at hb
  have hsqrt2 : (1414 / 1000 : ℝ) < Real.sqrt 2 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  have h1 : (88 / 100 : ℝ) < Real.log (1 + Real.sqrt 2) := by
    rw [show (88 / 100 : ℝ) = 22 / 25 by norm_num, Real.lt_log_iff_exp_lt (by positivity)]
    linarith only [(abs_le.mp hb).2, hsqrt2]
  exact h1.trans_le (Real.log_le_log (by positivity) (Int.one_add_sqrt_two_le_kPellRoot hk))

private lemma log_goldenRatio_gt : (481 / 1000 : ℝ) < Real.log Real.goldenRatio := by
  have hb := Real.exp_bound (x := (481 / 1000 : ℝ)) (by norm_num) (n := 5) (by decide)
  simp only [Finset.sum_range_succ, Finset.sum_range_zero] at hb
  norm_num [Nat.factorial] at hb
  have hsqrt5 : (2236 / 1000 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
  rw [Real.lt_log_iff_exp_lt Real.goldenRatio_pos, Real.goldenRatio]
  linarith only [(abs_le.mp hb).2, hsqrt5]

private lemma abs_lt_mul_of_abs_exp_sub_one_lt {τ δ m : ℝ}
    (hδ_pos : 0 < δ) (hm : 1 ≤ m) (hlow : 1 / m ≤ 1 - δ) (hexp : |Real.exp τ - 1| < δ) :
    |τ| < m * δ := by
  rcases le_or_gt 0 τ with hτ | hτ
  · rw [abs_of_nonneg hτ]
    have h1 : τ ≤ |Real.exp τ - 1| :=
      (by linarith only [Real.add_one_le_exp τ] : τ ≤ Real.exp τ - 1).trans (le_abs_self _)
    nlinarith only [h1, hexp, hm, hδ_pos]
  · have hsub : 1 - Real.exp τ < δ := by
      rwa [abs_of_neg (sub_neg.mpr (Real.exp_lt_one_iff.mpr hτ)), neg_sub] at hexp
    have hexp_pos : 0 < Real.exp τ := Real.exp_pos τ
    have hneg_eq : Real.exp (-τ) - 1 = (1 - Real.exp τ) / Real.exp τ := by
      rw [Real.exp_neg]; field_simp [hexp_pos.ne']
    have hdiv_lt : (1 - Real.exp τ) / Real.exp τ < m * δ := by
      rw [div_lt_iff₀ hexp_pos]
      calc 1 - Real.exp τ < δ := hsub
        _ = (m * δ) * (1 / m) := by field_simp [(by linarith only [hm] : m ≠ 0)]
        _ < (m * δ) * Real.exp τ :=
          mul_lt_mul_of_pos_left (by linarith only [hlow, hsub]) (by positivity)
    rw [abs_of_neg hτ]; linarith only [Real.add_one_le_exp (-τ), hneg_eq, hdiv_lt]

private lemma abs_div_lt_of_abs_lt {τ d L A B : ℝ}
    (hτ : |τ| < A) (hd : L < d) (hL : 0 < L) (hA : A < B * L) (hB : 0 ≤ B) : |τ / d| < B := by
  rw [abs_div, abs_of_pos (hL.trans hd), div_lt_iff₀ (hL.trans hd)]
  exact hτ.trans (hA.trans_le (mul_le_mul_of_nonneg_left hd.le hB))

private lemma kPellHk_le {k : ℕ} (hk : 2 ≤ k) :
    3 * Real.log 2 + Real.log ((k : ℝ) + 1) + Real.log ((2 * k - 1 : ℕ) : ℝ) +
      Real.log (k : ℝ) + 2 / (k : ℝ) ≤ 5 * Real.log 2 + 3 * Real.log (k : ℝ) + 1 := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have h2k1 : ((2 * k - 1 : ℕ) : ℝ) ≤ 2 * (k : ℝ) := by
    rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]; linarith only [hk_r]
  have hk1 : Real.log ((k : ℝ) + 1) ≤ Real.log 2 + Real.log (k : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (by positivity) (by linarith only [hk_r])
  have h2k1_log : Real.log ((2 * k - 1 : ℕ) : ℝ) ≤ Real.log 2 + Real.log (k : ℝ) := by
    rw [← Real.log_mul (by norm_num) (by positivity)]
    exact Real.log_le_log (Nat.cast_pos.mpr (by omega)) h2k1
  have h2k : 2 / (k : ℝ) ≤ 1 := by rw [div_le_one (by positivity)]; exact hk_r
  linarith only [hk1, h2k1_log, h2k]

private lemma kPellHk_nonneg {k : ℕ} (hk : 2 ≤ k) :
    0 ≤ 3 * Real.log 2 + Real.log ((k : ℝ) + 1) + Real.log ((2 * k - 1 : ℕ) : ℝ) +
      Real.log (k : ℝ) + 2 / (k : ℝ) := by
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have := (Real.log_pos one_lt_two).le
  have := Real.log_nonneg (by linarith only [hk_r] : (1 : ℝ) ≤ (k : ℝ) + 1)
  have := Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ 2 * k - 1))
  have := Real.log_nonneg (by linarith only [hk_r] : (1 : ℝ) ≤ (k : ℝ))
  positivity

end Helpers

section SharpBinetHeight

/-- Sharp logarithmic Weil height bound for the dominant $k$-Pell Binet coefficient:
for every $k \ge 2$,
$h(f_k(\alpha(k))) \le 3\log 2 + \log(k + 1) + \log(2k - 1) + \log k + 2(\log\alpha(k)) / k$. -/
theorem absLogHeight₁_kPellBinetCoeff_le_sharp {k : ℕ} (hk : 2 ≤ k) :
    NumberField.absLogHeight₁ (Int.kPellBinetCoeff k (Int.kPellRoot k)) ≤
      3 * Real.log 2 + Real.log ((k : ℝ) + 1) + Real.log ((2 * k - 1 : ℕ) : ℝ) +
        Real.log (k : ℝ) + 2 * (Real.log (Int.kPellRoot k) / (k : ℝ)) := by
  set α := Int.kPellRoot k
  have hα_alg : IsAlgebraic ℚ α := (isIntegral_rat_kPellRoot hk).isAlgebraic
  have hα_sub_ne : α - 1 ≠ 0 := sub_ne_zero.mpr (Int.one_lt_kPellRoot hk).ne'
  set D : ℝ := ((k : ℝ) + 1) * α ^ 2 - 3 * (k : ℝ) * α + ((k : ℝ) - 1)
  have hquot : D / (α - 1) =
      (((k + 1 : ℕ) : ℝ) * α - ((2 * k - 1 : ℕ) : ℝ)) - (k : ℝ) / (α - 1) := by
    have h2k : ((2 * k - 1 : ℕ) : ℝ) = 2 * (k : ℝ) - 1 := by
      rw [Nat.cast_sub (by omega), Nat.cast_mul, Nat.cast_ofNat, Nat.cast_one]
    rw [eq_sub_iff_add_eq, ← add_div, div_eq_iff hα_sub_ne, Nat.cast_add, Nat.cast_one, h2k]
    dsimp [D]; ring
  rw [Int.kPellBinetCoeff_def]
  change NumberField.absLogHeight₁ ((α - 1) / D) ≤ _
  rw [← NumberField.absLogHeight₁_inv ((α - 1) / D), inv_div, hquot]
  have hk1_alg : IsAlgebraic ℚ ((k + 1 : ℕ) : ℝ) := isAlgebraic_natCast (k + 1)
  have h2k1_alg : IsAlgebraic ℚ ((2 * k - 1 : ℕ) : ℝ) := isAlgebraic_natCast (2 * k - 1)
  have hk_alg : IsAlgebraic ℚ (k : ℝ) := isAlgebraic_natCast k
  have hα1_alg : IsAlgebraic ℚ (α - 1) := hα_alg.sub isAlgebraic_one
  have hterm1 : NumberField.absLogHeight₁ (((k + 1 : ℕ) : ℝ) * α - ((2 * k - 1 : ℕ) : ℝ)) ≤
      Real.log 2 + Real.log ((k : ℝ) + 1) + NumberField.absLogHeight₁ α +
        Real.log ((2 * k - 1 : ℕ) : ℝ) := by
    have hsub := NumberField.absLogHeight₁_sub_le (hk1_alg.mul hα_alg) h2k1_alg
    have hmul := NumberField.absLogHeight₁_mul_le hk1_alg hα_alg
    rw [NumberField.absLogHeight₁_natCast] at hsub
    rw [NumberField.absLogHeight₁_natCast, Nat.cast_add, Nat.cast_one] at hmul
    rw [Nat.cast_add, Nat.cast_one] at hsub ⊢; linarith only [hsub, hmul]
  have hterm2 : NumberField.absLogHeight₁ ((k : ℝ) / (α - 1)) ≤
      Real.log (k : ℝ) + Real.log 2 + NumberField.absLogHeight₁ α := by
    have hdiv := absLogHeight₁_div_le hk_alg hα1_alg
    have hsub := NumberField.absLogHeight₁_sub_le hα_alg isAlgebraic_one
    rw [NumberField.absLogHeight₁_natCast] at hdiv
    rw [NumberField.absLogHeight₁_one, add_zero] at hsub; linarith only [hdiv, hsub]
  have hk_div_alg : IsAlgebraic ℚ ((k : ℝ) / (α - 1)) := by
    rw [div_eq_mul_inv]; exact hk_alg.mul hα1_alg.inv
  have htop := NumberField.absLogHeight₁_sub_le ((hk1_alg.mul hα_alg).sub h2k1_alg) hk_div_alg
  rw [absLogHeight₁_kPellRoot_eq hk] at hterm1 hterm2; linarith only [htop, hterm1, hterm2]

end SharpBinetHeight

section SharpMatveevAndLemma41a

private lemma log_kPellRoot_lt_one {k : ℕ} (hk : 2 ≤ k) : Real.log (Int.kPellRoot k) < 1 := by
  have hφ2_lt_e : Real.goldenRatio ^ 2 < Real.exp 1 := by
    rw [Real.goldenRatio_sq, Real.goldenRatio]
    have hsqrt5 : Real.sqrt 5 < 224 / 100 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith only [hsqrt5, Real.exp_one_gt_d9]
  exact (Real.log_lt_iff_lt_exp (Int.kPellRoot_pos hk)).mpr
    ((Int.kPellRoot_lt_goldenRatio_sq hk).trans hφ2_lt_e)

/-- Sharp $s = 4$ Matveev upper bound on $n / \log n$ when $P_n^{(k)} = 2^a 3^b 5^c 7^d$:
for $k \ge 2$ and $n \ge 4$,
$n / \log n < 5 \cdot 10^{17} k^7 (1 + \log k)
(3\log 2 + \log(k+1) + \log(2k-1) + \log k + 2/k)$. -/
theorem n_lt_sharp_of_sevenSmooth {k n a b c d : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n)
    (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    (n : ℝ) / Real.log (n : ℝ) <
      5 * 10 ^ 17 * (k : ℝ) ^ 7 * (1 + Real.log (k : ℝ)) *
        (3 * Real.log 2 + Real.log ((k : ℝ) + 1) + Real.log ((2 * k - 1 : ℕ) : ℝ) +
          Real.log (k : ℝ) + 2 / (k : ℝ)) := by
  set α := Int.kPellRoot k; set γ₀ := Int.kPellBinetCoeff k α
  let E : IntermediateField ℚ ℝ := ℚ⟮α⟯
  have : FiniteDimensional ℚ E :=
    IntermediateField.adjoin.finiteDimensional (isIntegral_rat_kPellRoot hk)
  have hdeg : Module.finrank ℚ E = k := finrank_adjoin_kPellRoot hk
  have hα_pos : 0 < α := Int.kPellRoot_pos hk
  have hγ₀_pos : 0 < γ₀ := Int.kPellBinetCoeff_kPellRoot_pos hk
  have hα_mem : α ∈ E := IntermediateField.mem_adjoin_simple_self ℚ α
  have hγ₀_mem : γ₀ ∈ E := by
    dsimp [γ₀]; rw [Int.kPellBinetCoeff_def]
    refine E.div_mem (E.sub_mem hα_mem E.one_mem) (E.add_mem (E.sub_mem (E.mul_mem
      (E.add_mem (E.natCast_mem k) E.one_mem) (E.pow_mem hα_mem 2))
      (E.mul_mem (E.mul_mem (E.natCast_mem 3) (E.natCast_mem k)) hα_mem))
      (E.sub_mem (E.natCast_mem k) E.one_mem))
  set Hk : ℝ := 3 * Real.log 2 + Real.log ((k : ℝ) + 1) + Real.log ((2 * k - 1 : ℕ) : ℝ) +
    Real.log (k : ℝ) + 2 / (k : ℝ)
  let p4 : Fin 4 → ℕ := ![2, 3, 5, 7]; let β4 : Fin 4 → ℕ := ![a, b, c, d]
  let γ : Fin 6 → ℝ := vec6 2 3 5 7 α γ₀
  let bVec : Fin 6 → ℤ := vec6 a b c d (-(n : ℤ)) (-1)
  let A : Fin 6 → ℝ := vec6 ((k : ℝ) * Real.log 2) ((k : ℝ) * Real.log 3)
    ((k : ℝ) * Real.log 5) ((k : ℝ) * Real.log 7) 1 ((k : ℝ) * Hk)
  have hprod4 : (Int.kPellStdSeq k n : ℤ) = ∏ i : Fin 4, (p4 i : ℤ) ^ β4 i :=
    hprod.trans (sevenSmoothProd_eq a b c d).symm
  have hγ_mem : ∀ i : Fin 6, γ i ∈ E := fun i ↦ by
    fin_cases i <;> dsimp only [γ, vec6] <;>
      first | exact E.natCast_mem _ | exact hα_mem | exact hγ₀_mem
  have hγ_pos : ∀ i : Fin 6, 0 < γ i := fun i ↦ by
    fin_cases i <;> dsimp only [γ, vec6] <;> first | exact hα_pos | exact hγ₀_pos | norm_num
  have hΓ_prod : (∏ i : Fin 6, γ i ^ bVec i) =
      (∏ i : Fin 4, (p4 i : ℝ) ^ β4 i) * α ^ (-(n : ℤ)) * γ₀ ^ (-1 : ℤ) := by
    rw [Fin.prod_univ_six, Fin.prod_univ_four]; dsimp only [γ, bVec, vec6, p4, β4]
    simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val, zpow_natCast]; ring
  have hΓ_ne : (∏ i : Fin 6, γ i ^ bVec i) - 1 ≠ 0 := by
    rw [hΓ_prod]; exact kPell_gamma1_ne_zero hk n p4 β4
  have hsum_lt := sum_exponents_lt_mul_n hk hn hprod
  have hn_real : (4 : ℝ) ≤ (n : ℝ) := by exact_mod_cast hn
  have hB : ∀ i : Fin 6, |(bVec i : ℝ)| ≤ 1.4 * (n : ℝ) := by
    have ha : (0 : ℝ) ≤ a := by positivity
    have hb : (0 : ℝ) ≤ b := by positivity
    have hc : (0 : ℝ) ≤ c := by positivity
    have hd : (0 : ℝ) ≤ d := by positivity
    intro i; fin_cases i <;> dsimp only [bVec, vec6]
    · rw [Int.cast_natCast, abs_of_nonneg ha]; linarith only [hsum_lt, hb, hc, hd]
    · rw [Int.cast_natCast, abs_of_nonneg hb]; linarith only [hsum_lt, ha, hc, hd]
    · rw [Int.cast_natCast, abs_of_nonneg hc]; linarith only [hsum_lt, ha, hb, hd]
    · rw [Int.cast_natCast, abs_of_nonneg hd]; linarith only [hsum_lt, ha, hb, hc]
    · rw [Int.cast_neg, Int.cast_natCast, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]
      linarith only [hn_real]
    · norm_num; linarith only [hn_real]
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2_gt := Real.log_two_gt_d9
  have hlogk_ge : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hk_real
  have hlog_nat : ∀ m : ℕ, 2 ≤ m →
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (m : ℝ))
        (max |Real.log (m : ℝ)| 0.16) ≤ (k : ℝ) * Real.log (m : ℝ) := fun m hm ↦ by
    have hlogm_ge := Real.log_le_log (by norm_num) (by exact_mod_cast hm : (2 : ℝ) ≤ m)
    have hlogm_pos : 0 < Real.log (m : ℝ) := by linarith only [hlogm_ge, hlog2_gt]
    rw [hdeg, NumberField.absLogHeight₁_natCast, abs_of_pos hlogm_pos]
    exact max_le le_rfl (max_le (le_mul_of_one_le_left hlogm_pos.le (by linarith only [hk_real]))
      (by nlinarith only [hk_real, hlogm_ge, hlog2_gt]))
  have hlogα_lt1 : Real.log α < 1 := log_kPellRoot_lt_one hk
  have hHk_ge : 3 * Real.log 2 ≤ Hk := by
    have h1 := Real.log_nonneg (by linarith only [hk_real] : (1 : ℝ) ≤ (k : ℝ) + 1)
    have h2 := Real.log_nonneg (Nat.one_le_cast.mpr (by omega : 1 ≤ 2 * k - 1))
    have h3 := Real.log_nonneg (by linarith only [hk_real] : (1 : ℝ) ≤ (k : ℝ))
    have h4 : (0 : ℝ) ≤ 2 / (k : ℝ) := by positivity
    dsimp [Hk]; linarith only [h1, h2, h3, h4]
  have hHk_nn : 0 ≤ Hk := by linarith only [hHk_ge, hlog2_gt]
  have hA : ∀ i : Fin 6,
      max ((Module.finrank ℚ E : ℝ) * NumberField.absLogHeight₁ (γ i))
        (max |Real.log (γ i)| 0.16) ≤ A i := fun i ↦ by
    fin_cases i <;> dsimp only [γ, A, vec6] <;> try exact hlog_nat _ (by decide)
    · rw [hdeg, absLogHeight₁_kPellRoot_eq hk,
        mul_div_cancel₀ _ (Nat.cast_ne_zero.mpr (by omega)),
        abs_of_pos (Real.log_pos (Int.one_lt_kPellRoot hk))]
      exact max_le hlogα_lt1.le (max_le hlogα_lt1.le (by norm_num))
    · rw [hdeg]
      have hht_le : NumberField.absLogHeight₁ γ₀ ≤ Hk := by
        have h1 := absLogHeight₁_kPellBinetCoeff_le_sharp hk
        have h2 : 2 * (Real.log α / (k : ℝ)) ≤ 2 / (k : ℝ) := by
          rw [mul_div_assoc']; exact div_le_div_of_nonneg_right (by linarith only [hlogα_lt1])
            (by positivity)
        dsimp [Hk]; linarith only [h1, h2]
      have hlog_γ₀ : |Real.log γ₀| ≤ (k : ℝ) * Hk := by
        rw [abs_of_neg (Real.log_neg hγ₀_pos
          (by linarith only [Int.kPellBinetCoeff_kPellRoot_lt hk]))]
        have hinv : -Real.log γ₀ < 2 * Real.log 2 := by
          rw [← Real.log_inv]
          have h4 : γ₀⁻¹ < (2 : ℝ) ^ (2 : ℕ) := (inv_lt_comm₀ hγ₀_pos (by norm_num)).mpr
            (by linarith only [Int.kPellBinetCoeff_kPellRoot_gt hk])
          simpa [Real.log_pow] using Real.log_lt_log (inv_pos.mpr hγ₀_pos) h4
        exact (calc -Real.log γ₀ < 3 * Real.log 2 := by linarith only [hinv, hlog2_gt]
          _ ≤ Hk := hHk_ge
          _ ≤ (k : ℝ) * Hk := le_mul_of_one_le_left hHk_nn (by linarith only [hk_real])).le
      have h016 : (0.16 : ℝ) ≤ (k : ℝ) * Hk :=
        (by linarith only [hlog2_gt] : (0.16 : ℝ) ≤ 2 * (3 * Real.log 2)).trans
          (mul_le_mul hk_real hHk_ge (by positivity) (by positivity))
      exact max_le (mul_le_mul_of_nonneg_left hht_le (by positivity)) (max_le hlog_γ₀ h016)
  have hmat := log_abs_prod_zpow_sub_one_gt_of_mem E hγ_mem hγ_pos hΓ_ne hB hA
  have hprod_A : (∏ i : Fin 6, A i) =
      (k : ℝ) ^ 5 * (Real.log 2 * Real.log 3 * Real.log 5 * Real.log 7) * Hk := by
    rw [Fin.prod_univ_six]; dsimp only [A, vec6]; ring
  rw [hdeg, show (6 : ℕ) + 3 = 9 by rfl, hprod_A] at hmat
  have hlog_upper : Real.log |(∏ i : Fin 6, γ i ^ bVec i) - 1| <
      1 - (88 / 100 : ℝ) * (n : ℝ) := by
    have h1 := Real.log_lt_log (abs_pos.mpr hΓ_ne) (hΓ_prod ▸ abs_kPell_gamma1_lt hk hprod4)
    rw [Real.log_div (by norm_num) (pow_ne_zero n hα_pos.ne'), Real.log_pow] at h1
    have hlog182 : Real.log (1.82 : ℝ) < 1 :=
      (Real.log_lt_iff_lt_exp (by norm_num)).mpr (by linarith only [Real.exp_one_gt_d9])
    have hlogα_mul : (88 / 100 : ℝ) * (n : ℝ) < (n : ℝ) * Real.log α := by
      nlinarith only [log_kPellRoot_gt hk, hn_real]
    linarith only [h1, hlog182, hlogα_mul]
  have hlogn_ge : 2 * Real.log 2 ≤ Real.log (n : ℝ) := by
    have h := Real.log_le_log (by norm_num) hn_real
    rwa [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow, Nat.cast_ofNat] at h
  have hlogn_pos : 0 < Real.log (n : ℝ) := by linarith only [hlogn_ge, hlog2_gt]
  have h1_logB : 1 + Real.log (1.4 * (n : ℝ)) ≤ 1.98 * Real.log (n : ℝ) := by
    rw [Real.log_mul (by norm_num) (by positivity)]
    have hlog14 : Real.log (1.4 : ℝ) < 0.35 := by
      have h := Real.log_lt_log (by norm_num) (by norm_num : (1.4 : ℝ) ^ (2 : ℕ) < 2)
      rw [Real.log_pow, Nat.cast_ofNat] at h; linarith only [h, Real.log_two_lt_d9]
    nlinarith only [hlog14, hlogn_ge, hlog2_gt]
  have h6_rpow : (6 : ℝ) ^ (4.5 : ℝ) ≤ 1296 * 2.45 := by
    rw [show (4.5 : ℝ) = (4 : ℕ) + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 6), Real.rpow_natCast, ← Real.sqrt_eq_rpow]
    have hsqrt6 : Real.sqrt 6 < 2.45 := by rw [Real.sqrt_lt' (by norm_num)]; norm_num
    linarith only [hsqrt6]
  have hcore : (6 : ℝ) ^ (4.5 : ℝ) * (1 + Real.log (1.4 * (n : ℝ))) *
      (Real.log 2 * Real.log 3 * Real.log 5 * Real.log 7) ≤
      (1296 * 2.45) * (1.98 * Real.log (n : ℝ)) * (0.6932 * 1.0987 * 1.6095 * 1.947) := by
    have := Real.log_two_lt_d9; have := Real.log_three_lt_d9
    have := Real.log_five_lt_d9; have := log_seven_lt
    have := Real.log_nonneg (by linarith only [hn_real] : (1 : ℝ) ≤ 1.4 * (n : ℝ))
    have := (Real.log_pos one_lt_two).le; have := (Real.log_pos (by norm_num : (1 : ℝ) < 3)).le
    have := (Real.log_pos (by norm_num : (1 : ℝ) < 5)).le
    have := (Real.log_pos (by norm_num : (1 : ℝ) < 7)).le
    have hlp : Real.log 2 * Real.log 3 * Real.log 5 * Real.log 7 ≤
        0.6932 * 1.0987 * 1.6095 * 1.947 := by gcongr <;> linarith
    gcongr
  set R : ℝ := (k : ℝ) ^ 7 * (1 + Real.log (k : ℝ)) * Hk * Real.log (n : ℝ)
  have hR_lb : (600 : ℝ) ≤ R := by
    have hk7 : (128 : ℝ) ≤ (k : ℝ) ^ 7 :=
      (by norm_num : (128 : ℝ) = 2 ^ 7).le.trans (pow_le_pow_left₀ (by norm_num) hk_real 7)
    have h1k : (1.69 : ℝ) ≤ 1 + Real.log (k : ℝ) := by linarith only [hlogk_ge, hlog2_gt]
    have hHk2 : (2.07 : ℝ) ≤ Hk := by linarith only [hHk_ge, hlog2_gt]
    have hln : (1.38 : ℝ) ≤ Real.log (n : ℝ) := by linarith only [hlogn_ge, hlog2_gt]
    calc (600 : ℝ) ≤ 128 * 1.69 * 2.07 * 1.38 := by norm_num
      _ ≤ R := by dsimp [R]; gcongr
  have hR_pos : 0 < R := by linarith only [hR_lb]
  have h1_logk_nn : 0 ≤ 1 + Real.log (k : ℝ) := by linarith only [hlogk_ge, hlog2_gt]
  have hcoeff : (1.4 * 30 ^ 9 * (1296 * 2.45) * 1.98 *
      (0.6932 * 1.0987 * 1.6095 * 1.947) : ℝ) < 4.14 * 10 ^ 17 := by norm_num
  have hmat_bound :
      1.4 * 30 ^ 9 * 6 ^ (4.5 : ℝ) * (k : ℝ) ^ 2 * (1 + Real.log (k : ℝ)) *
          (1 + Real.log (1.4 * (n : ℝ))) *
          ((k : ℝ) ^ 5 * (Real.log 2 * Real.log 3 * Real.log 5 * Real.log 7) * Hk) <
        (4.14 * 10 ^ 17) * R := by
    calc _ = (1.4 * 30 ^ 9 * (k : ℝ) ^ 2 * (1 + Real.log (k : ℝ)) * ((k : ℝ) ^ 5 * Hk)) *
          ((6 : ℝ) ^ (4.5 : ℝ) * (1 + Real.log (1.4 * (n : ℝ))) *
            (Real.log 2 * Real.log 3 * Real.log 5 * Real.log 7)) := by ring
      _ ≤ (1.4 * 30 ^ 9 * (k : ℝ) ^ 2 * (1 + Real.log (k : ℝ)) * ((k : ℝ) ^ 5 * Hk)) *
          ((1296 * 2.45) * (1.98 * Real.log (n : ℝ)) * (0.6932 * 1.0987 * 1.6095 * 1.947)) :=
          mul_le_mul_of_nonneg_left hcore (by positivity)
      _ = (1.4 * 30 ^ 9 * (1296 * 2.45) * 1.98 * (0.6932 * 1.0987 * 1.6095 * 1.947)) * R := by
          dsimp [R]; ring
      _ < (4.14 * 10 ^ 17) * R := mul_lt_mul_of_pos_right hcoeff hR_pos
  have hn_lt' : (n : ℝ) < 5 * 10 ^ 17 * R := by
    have : (88 / 100 : ℝ) * (n : ℝ) < (88 / 100 : ℝ) * (5 * 10 ^ 17 * R) := by
      linarith only [hmat, hlog_upper, hmat_bound, hR_lb]
    linarith only [this]
  rw [div_lt_iff₀ hlogn_pos]
  linarith only [hn_lt', show 5 * 10 ^ 17 * R = 5 * 10 ^ 17 * (k : ℝ) ^ 7 *
    (1 + Real.log (k : ℝ)) * Hk * Real.log (n : ℝ) by dsimp [R]; ring]

/-- Lemma 4.1(a): if $\mathcal{P}(P_n^{(k)}) \le 7$, $k \ge 2$, and $n \ge 4$, then
$n < 2.3 \cdot 10^{23} k^7 (\log k)^3$. -/
theorem lemma_4_1_a {k n : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n)
    (hP : maxPrimeFacConv (Int.kPellStdSeq k n) ≤ 7) :
    (n : ℝ) < 2.3 * 10 ^ 23 * (k : ℝ) ^ 7 * (Real.log (k : ℝ)) ^ 3 := by
  have hpos : 1 ≤ Int.kPellStdSeq k n := kPellStdSeq_pos (by omega)
  obtain ⟨a, b, c, d, hprod⟩ := (maxPrimeFacConv_le_seven_iff_exists_sevenSmooth hpos).mp hP
  have hdiv := n_lt_sharp_of_sevenSmooth hk hn hprod
  have hk_real : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2_gt := Real.log_two_gt_d9; have hlog2_lt := Real.log_two_lt_d9
  have hlogk_ge : Real.log 2 ≤ Real.log (k : ℝ) := Real.log_le_log (by norm_num) hk_real
  have hlogk_pos : 0 < Real.log (k : ℝ) := by linarith only [hlogk_ge, hlog2_gt]
  set Hk : ℝ := 3 * Real.log 2 + Real.log ((k : ℝ) + 1) + Real.log ((2 * k - 1 : ℕ) : ℝ) +
    Real.log (k : ℝ) + 2 / (k : ℝ)
  set T : ℝ := 1.2 * 10 ^ 19 * (k : ℝ) ^ 7 * (Real.log (k : ℝ)) ^ 2
  have hdiv_T : (n : ℝ) / Real.log (n : ℝ) < T := by
    have h1 : 1 + Real.log (k : ℝ) ≤ 2.45 * Real.log (k : ℝ) := by
      nlinarith only [hlogk_ge, hlog2_gt]
    have h2 : Hk ≤ 9.45 * Real.log (k : ℝ) := by
      dsimp [Hk]; linarith only [kPellHk_le hk, hlogk_ge, hlog2_gt]
    have hprod_le : (1 + Real.log (k : ℝ)) * Hk ≤ 24 * (Real.log (k : ℝ)) ^ 2 :=
      (mul_le_mul h1 h2 (kPellHk_nonneg hk) (by positivity)).trans
        (by nlinarith only [sq_nonneg (Real.log (k : ℝ))])
    have h5e17 : 5 * 10 ^ 17 * (k : ℝ) ^ 7 * ((1 + Real.log (k : ℝ)) * Hk) ≤ T := by
      calc _ ≤ 5 * 10 ^ 17 * (k : ℝ) ^ 7 * (24 * (Real.log (k : ℝ)) ^ 2) :=
            mul_le_mul_of_nonneg_left hprod_le (by positivity)
        _ = T := by dsimp [T]; ring
    linarith only [hdiv, h5e17]
  have hT_gt4 : 4 < T := by
    have hk7 : (128 : ℝ) ≤ (k : ℝ) ^ 7 :=
      (by norm_num : (128 : ℝ) = 2 ^ 7).le.trans (pow_le_pow_left₀ (by norm_num) hk_real 7)
    have hlk2 : (0.69 : ℝ) ^ 2 ≤ (Real.log (k : ℝ)) ^ 2 :=
      pow_le_pow_left₀ (by norm_num) (by linarith only [hlogk_ge, hlog2_gt]) 2
    calc (4 : ℝ) < 1.2 * 10 ^ 19 * 128 * 0.69 ^ 2 := by norm_num
      _ ≤ T := by dsimp [T]; gcongr
  have hguz := lt_two_mul_log_of_div_log_lt hT_gt4 (by exact_mod_cast (by omega : 1 < n)) hdiv_T
  have hlogT_lt : Real.log T < 75 * Real.log (k : ℝ) := by
    have hlog_c : Real.log (1.2 * 10 ^ 19 : ℝ) < 45 := by
      have h := log_lt_mul_log_two (1.2 * 10 ^ 19 : ℝ) 64 64 1 (by positivity) one_pos
        (by norm_num) (by norm_num)
      linarith only [h, hlog2_lt]
    have hlog_logk := Real.log_le_sub_one_of_pos hlogk_pos
    have hlogT_eq : Real.log T =
        Real.log (1.2 * 10 ^ 19 : ℝ) + 7 * Real.log (k : ℝ) + 2 * Real.log (Real.log (k : ℝ)) := by
      dsimp [T]; rw [Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]; push_cast; ring
    rw [hlogT_eq]; nlinarith only [hlog_c, hlog_logk, hlogk_ge, hlog2_gt]
  have hmul := mul_lt_mul_of_pos_left hlogT_lt (by linarith only [hT_gt4] : 0 < 2 * T)
  have hpos_rhs : 0 < (k : ℝ) ^ 7 * (Real.log (k : ℝ)) ^ 3 := by positivity
  calc (n : ℝ) < 2 * T * Real.log T := hguz
    _ < 2 * T * (75 * Real.log (k : ℝ)) := hmul
    _ = 1.8 * 10 ^ 21 * (k : ℝ) ^ 7 * (Real.log (k : ℝ)) ^ 3 := by dsimp [T]; ring
    _ < 2.3 * 10 ^ 23 * (k : ℝ) ^ 7 * (Real.log (k : ℝ)) ^ 3 := by nlinarith only [hpos_rhs]

private lemma n_lt_of_sevenSmooth_of_le_K {k n a b c d K m mT : ℕ}
    (hk : 2 ≤ k) (hkK : k ≤ K) (hn : 4 ≤ n) (hmT : 0 < mT)
    (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d)
    (hKm : (K : ℝ) ^ 4 < (2 : ℝ) ^ m)
    (hT_pow :
      let logK_ub : ℝ := (m : ℝ) * 0.6932 / 4
      5 * 10 ^ 17 * (K : ℝ) ^ 7 * (1 + logK_ub) * (5 * 0.6932 + 3 * logK_ub + 1) < (2 : ℝ) ^ mT) :
    (n : ℝ) <
      2 * (5 * 10 ^ 17 * (K : ℝ) ^ 7 * (1 + (m : ℝ) * 0.6932 / 4) *
          (5 * 0.6932 + 3 * ((m : ℝ) * 0.6932 / 4) + 1)) * ((mT : ℝ) * 0.6932) := by
  have hkK_r : (k : ℝ) ≤ (K : ℝ) := by exact_mod_cast hkK
  have hk_r : (2 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hK_r : (2 : ℝ) ≤ (K : ℝ) := hk_r.trans hkK_r
  have hlog2_lt : Real.log 2 < 0.6932 := by linarith only [Real.log_two_lt_d9]
  have hlogK_ub : Real.log (K : ℝ) < (m : ℝ) * 0.6932 / 4 := by
    have h := log_lt_mul_log_two (K : ℝ) ((m : ℝ) / 4) m 4 (by positivity) (by decide) le_rfl hKm
    nlinarith only [h, hlog2_lt, (by positivity : (0 : ℝ) ≤ (m : ℝ) / 4)]
  have hlogk_lt : Real.log (k : ℝ) ≤ (m : ℝ) * 0.6932 / 4 :=
    (Real.log_le_log (by positivity) hkK_r).trans hlogK_ub.le
  have hHk_lt : 3 * Real.log 2 + Real.log ((k : ℝ) + 1) + Real.log ((2 * k - 1 : ℕ) : ℝ) +
      Real.log (k : ℝ) + 2 / (k : ℝ) ≤ 5 * 0.6932 + 3 * ((m : ℝ) * 0.6932 / 4) + 1 := by
    linarith only [kPellHk_le hk, hlog2_lt, hlogk_lt]
  set T_ub : ℝ := 5 * 10 ^ 17 * (K : ℝ) ^ 7 * (1 + (m : ℝ) * 0.6932 / 4) *
    (5 * 0.6932 + 3 * ((m : ℝ) * 0.6932 / 4) + 1)
  have hk7_le : (k : ℝ) ^ 7 ≤ (K : ℝ) ^ 7 := pow_le_pow_left₀ (by positivity) hkK_r 7
  have h1_logk_nn : 0 ≤ 1 + Real.log (k : ℝ) := by
    linarith only [Real.log_nonneg (by linarith only [hk_r] : (1 : ℝ) ≤ (k : ℝ))]
  have hHk_nn := kPellHk_nonneg hk
  have hdiv_Tub : (n : ℝ) / Real.log (n : ℝ) < T_ub :=
    (n_lt_sharp_of_sevenSmooth hk hn hprod).trans_le (by dsimp [T_ub]; gcongr)
  have hTub_gt4 : 4 < T_ub := by
    have hK7 := (by norm_num : (128 : ℝ) = 2 ^ 7).le.trans (pow_le_pow_left₀ (by norm_num) hK_r 7)
    have hm_nn : (0 : ℝ) ≤ (m : ℝ) * 0.6932 / 4 := by positivity
    have h1 : (1 : ℝ) ≤ 1 + (m : ℝ) * 0.6932 / 4 := by linarith only [hm_nn]
    have h2 : (1 : ℝ) ≤ 5 * 0.6932 + 3 * ((m : ℝ) * 0.6932 / 4) + 1 := by linarith only [hm_nn]
    calc (4 : ℝ) < 5 * 10 ^ 17 * 128 * 1 * 1 := by norm_num
      _ ≤ T_ub := by dsimp [T_ub]; gcongr
  have hTub_pos : 0 < T_ub := by linarith only [hTub_gt4]
  have hguz := lt_two_mul_log_of_div_log_lt hTub_gt4 (by exact_mod_cast (by omega : 1 < n)) hdiv_Tub
  have hlogT : Real.log T_ub < (mT : ℝ) * 0.6932 := by
    have h := log_lt_mul_log_two T_ub (mT : ℝ) mT 1 hTub_pos one_pos (by simp)
      (by simpa only [pow_one] using hT_pow)
    exact h.trans (mul_lt_mul_of_pos_left hlog2_lt (by exact_mod_cast hmT))
  exact hguz.trans (mul_lt_mul_of_pos_left hlogT (by linarith only [hTub_pos]))

private lemma sum_exponents_le_two_pow_of_le {k n a b c d K m mT M : ℕ}
    (hk : 2 ≤ k) (hkK : k ≤ K) (hn : 4 ≤ n) (hmT : 0 < mT)
    (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d)
    (hKm : (K : ℝ) ^ 4 < (2 : ℝ) ^ m)
    (hT_pow :
      let logK_ub : ℝ := (m : ℝ) * 0.6932 / 4
      5 * 10 ^ 17 * (K : ℝ) ^ 7 * (1 + logK_ub) * (5 * 0.6932 + 3 * logK_ub + 1) < (2 : ℝ) ^ mT)
    (hM :
      let logK_ub : ℝ := (m : ℝ) * 0.6932 / 4
      let T_ub : ℝ := 5 * 10 ^ 17 * (K : ℝ) ^ 7 * (1 + logK_ub) * (5 * 0.6932 + 3 * logK_ub + 1)
      1.4 * (2 * T_ub * ((mT : ℝ) * 0.6932)) ≤ (2 : ℝ) ^ M) :
    (a + b + c + d : ℝ) ≤ (2 : ℝ) ^ M := by
  have hn_lt := n_lt_of_sevenSmooth_of_le_K hk hkK hn hmT hprod hKm hT_pow
  have hsum := sum_exponents_lt_mul_n hk hn hprod
  linarith only [hsum, hn_lt, hM]

/-- Exponent-sum bucket bound for $k \le 20$: $a + b + c + d \le 2^{104}$. -/
theorem sum_exponents_le_two_pow_104_of_le_20 {k n a b c d : ℕ} (hk : 2 ≤ k) (hk20 : k ≤ 20)
    (hn : 4 ≤ n) (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    (a + b + c + d : ℝ) ≤ (2 : ℝ) ^ 104 :=
  sum_exponents_le_two_pow_of_le hk hk20 hn (by decide) hprod (m := 18) (mT := 95) (M := 104)
    (by norm_num) (by norm_num) (by norm_num)

/-- Exponent-sum bucket bound for $k \le 100$: $a + b + c + d \le 2^{122}$. -/
theorem sum_exponents_le_two_pow_122_of_le_100 {k n a b c d : ℕ} (hk : 2 ≤ k) (hk100 : k ≤ 100)
    (hn : 4 ≤ n) (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    (a + b + c + d : ℝ) ≤ (2 : ℝ) ^ 122 :=
  sum_exponents_le_two_pow_of_le hk hk100 hn (by decide) hprod (m := 27) (mT := 113) (M := 122)
    (by norm_num) (by norm_num) (by norm_num)

/-- Exponent-sum bucket bound for $k \le 400$: $a + b + c + d \le 2^{138}$. -/
theorem sum_exponents_le_two_pow_138_of_le_400 {k n a b c d : ℕ} (hk : 2 ≤ k) (hk400 : k ≤ 400)
    (hn : 4 ≤ n) (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    (a + b + c + d : ℝ) ≤ (2 : ℝ) ^ 138 :=
  sum_exponents_le_two_pow_of_le hk hk400 hn (by decide) hprod (m := 35) (mT := 127) (M := 138)
    (by norm_num) (by norm_num) (by norm_num)

/-- Exponent-sum bucket bound for $k \le 1181$: $a + b + c + d \le 2^{148}$. -/
theorem sum_exponents_le_two_pow_148_of_le_1181 {k n a b c d : ℕ} (hk : 2 ≤ k) (hk1181 : k ≤ 1181)
    (hn : 4 ≤ n) (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    (a + b + c + d : ℝ) ≤ (2 : ℝ) ^ 148 :=
  sum_exponents_le_two_pow_of_le hk hk1181 hn (by decide) hprod (m := 41) (mT := 138) (M := 148)
    (by norm_num) (by norm_num) (by norm_num)

/-- Exponent-sum bucket bound for $k \le 2500$: $a + b + c + d \le 2^{156}$. -/
theorem sum_exponents_le_two_pow_156_of_le_2500 {k n a b c d : ℕ} (hk : 2 ≤ k) (hk2500 : k ≤ 2500)
    (hn : 4 ≤ n) (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    (a + b + c + d : ℝ) ≤ (2 : ℝ) ^ 156 :=
  sum_exponents_le_two_pow_of_le hk hk2500 hn (by decide) hprod (m := 46) (mT := 146) (M := 156)
    (by norm_num) (by norm_num) (by norm_num)

/-- Exponent-sum bucket bound for $k \le 8775$: $a + b + c + d \le 2^{180}$. -/
theorem sum_exponents_le_two_pow_180_of_le_8775 {k n a b c d : ℕ} (hk : 2 ≤ k) (hk8775 : k ≤ 8775)
    (hn : 4 ≤ n) (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    (a + b + c + d : ℝ) ≤ (2 : ℝ) ^ 180 :=
  sum_exponents_le_two_pow_of_le hk hk8775 hn (by decide) hprod (m := 53) (mT := 159) (M := 180)
    (by norm_num) (by norm_num) (by norm_num)

/-- Exponent-sum bucket bound for $n \le 480$: $a + b + c + d \le 2^{10}$. -/
theorem sum_exponents_le_two_pow_10_of_n_le_480 {k n a b c d : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n)
    (hn480 : n ≤ 480) (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    (a + b + c + d : ℝ) ≤ (2 : ℝ) ^ 10 := by
  have hsum := sum_exponents_lt_mul_n hk hn hprod
  have hn_r : (n : ℝ) ≤ 480 := by exact_mod_cast hn480
  linarith only [hsum, hn_r, show (1.4 : ℝ) * 480 ≤ (2 : ℝ) ^ 10 by norm_num]

end SharpMatveevAndLemma41a

section Lemma41b

private lemma n_lt_goldenRatio_rpow_of_gt_2500 {k n : ℕ} (hk : 2500 < k) (hn : 4 ≤ n)
    (hP : maxPrimeFacConv (Int.kPellStdSeq k n) ≤ 7) :
    (n : ℝ) < Real.goldenRatio ^ ((k : ℝ) / 2) := by
  have hn_lt := lemma_4_1_a (by omega) hn hP
  have hk_r : (2501 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hlog2_lt : Real.log 2 < 0.6932 := by linarith only [Real.log_two_lt_d9]
  have hlog_c : Real.log (2.3 * 10 ^ 23 : ℝ) < 55 := by
    have h := log_lt_mul_log_two (2.3 * 10 ^ 23 : ℝ) 79 79 1 (by positivity) one_pos
      (by norm_num) (by norm_num)
    linarith only [h, hlog2_lt]
  have hlogk_pos : 0 < Real.log (k : ℝ) := Real.log_pos (by linarith only [hk_r])
  have hlogk_ub : Real.log (k : ℝ) ≤ (k : ℝ) / 2500 + 8 := by
    have hlog2500 : Real.log (2500 : ℝ) < 9 := by
      have h := log_lt_mul_log_two (2500 : ℝ) 12 12 1 (by norm_num) one_pos
        (by norm_num) (by norm_num)
      linarith only [h, hlog2_lt]
    have hdiv_le := Real.log_le_sub_one_of_pos (by positivity : 0 < (k : ℝ) / 2500)
    rw [Real.log_div (by positivity) (by norm_num)] at hdiv_le; linarith only [hdiv_le, hlog2500]
  have hlog_logk := Real.log_le_sub_one_of_pos hlogk_pos
  have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlog_n : Real.log (n : ℝ) <
      Real.log (2.3 * 10 ^ 23 : ℝ) + 7 * Real.log (k : ℝ) + 3 * Real.log (Real.log (k : ℝ)) := by
    have h := Real.log_lt_log hn_pos hn_lt
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow] at h
    push_cast at h; exact h
  have hphi : (k : ℝ) / 2 * (481 / 1000 : ℝ) < ((k : ℝ) / 2) * Real.log Real.goldenRatio :=
    mul_lt_mul_of_pos_left log_goldenRatio_gt (by positivity)
  have hlog_rhs : Real.log (n : ℝ) < ((k : ℝ) / 2) * Real.log Real.goldenRatio := by
    linarith only [hlog_n, hlog_c, hlog_logk, hlogk_ub, hk_r, hphi]
  rw [← Real.log_rpow Real.goldenRatio_pos] at hlog_rhs
  exact (Real.log_lt_log_iff hn_pos (Real.rpow_pos_of_pos Real.goldenRatio_pos _)).mp hlog_rhs

/-- Lemma 4.1(b): if $\mathcal{P}(P_n^{(k)}) \le 7$, $k > 2500$, and $n \ge 4$, then
$k < 1.2 \cdot 10^{28}$ and $n < 2.5 \cdot 10^{225}$. -/
theorem lemma_4_1_b {k n : ℕ} (hk : 2500 < k) (hn : 4 ≤ n)
    (hP : maxPrimeFacConv (Int.kPellStdSeq k n) ≤ 7) :
    (k : ℝ) < 1.2 * 10 ^ 28 ∧ (n : ℝ) < 2.5 * 10 ^ 225 := by
  have hk2 : 2 ≤ k := by omega
  have hn_lt_phi := n_lt_goldenRatio_rpow_of_gt_2500 hk hn hP
  have hn_gt := add_one_lt_of_maxPrimeFacConv_le_seven hn hP
  have hmin : min (2 * (n : ℝ)) ((k : ℝ) / 2) = (k : ℝ) / 2 := by
    apply min_eq_right
    have : (k : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hn_gt
    linarith only [this]
  obtain ⟨β, hprod⟩ := exists_prime_factorization_of_maxPrimeFacConv_le (k := k) (n := n) (s := 4)
    (by omega) (by decide)
    (by simpa only [show (4 - 1 : ℕ) = 3 from rfl, Nat.nth_prime_three_eq_seven] using hP)
  have hk_raw := k_lt_of_min_eq_k_div_two hk2 hn (by decide : 2 ≤ 4) (by omega : 4 < k)
    hn_lt_phi hmin hprod
  have hlog4_lt : Real.log (4 : ℝ) < 1.3863 := by
    have h4 : Real.log (4 : ℝ) = 2 * Real.log 2 := by
      rw [show (4 : ℝ) = (2 : ℝ) ^ (2 : ℕ) by norm_num, Real.log_pow]; norm_num
    linarith only [h4, Real.log_two_lt_d9]
  have h4_rpow : (4 : ℝ) ^ (6.5 : ℝ) = 8192 := by
    rw [show (6.5 : ℝ) = (6 : ℕ) + (1 / 2 : ℝ) by norm_num,
      Real.rpow_add (by norm_num : (0 : ℝ) < 4), Real.rpow_natCast, ← Real.sqrt_eq_rpow,
      show (4 : ℝ) = 2 ^ 2 by norm_num, Real.sqrt_sq (by norm_num)]
    norm_num
  have hlog4_pos : 0 ≤ Real.log (4 : ℝ) := Real.log_nonneg (by norm_num)
  have hk_lt : (k : ℝ) < 1.2 * 10 ^ 28 := by
    rw [Nat.cast_ofNat, h4_rpow] at hk_raw
    have hmul : 1.3 * 10 ^ 15 * 8192 * (120 * Real.log 4) ^ 4 * Real.log 4 <
        1.3 * 10 ^ 15 * 8192 * (120 * (1.3863 : ℝ)) ^ 4 * 1.3863 := by gcongr
    linarith only [hk_raw, hmul,
      show (1.3 * 10 ^ 15 * 8192 * (120 * (1.3863 : ℝ)) ^ 4 * 1.3863 : ℝ) < 1.2 * 10 ^ 28 by
        norm_num]
  have hlogk_lt : Real.log (k : ℝ) < 65.161 := by
    have h1 := Real.log_lt_log (by positivity : (0 : ℝ) < (k : ℝ)) hk_lt
    have h2 := log_lt_mul_log_two (1.2 * 10 ^ 28 : ℝ) 94 94 1 (by positivity) one_pos
      (by norm_num) (by norm_num)
    linarith only [h1, h2, Real.log_two_lt_d9]
  have hn_a := lemma_4_1_a hk2 hn hP
  have hlogk_nn : 0 ≤ Real.log (k : ℝ) := Real.log_nonneg (Nat.one_le_cast.mpr (by omega))
  have hn_lt : (n : ℝ) < 2.5 * 10 ^ 225 := by
    have hmul : 2.3 * 10 ^ 23 * (k : ℝ) ^ 7 * (Real.log (k : ℝ)) ^ 3 <
        2.3 * 10 ^ 23 * (1.2 * 10 ^ 28 : ℝ) ^ 7 * (65.161 : ℝ) ^ 3 := by gcongr
    have hcoeff : (2.3 * (1.2 : ℝ) ^ 7 * (65.161 : ℝ) ^ 3 : ℝ) < 2.5 * 10 ^ 6 := by norm_num
    have hbound := mul_lt_mul_of_pos_right hcoeff (by positivity : (0 : ℝ) < (10 : ℝ) ^ 219)
    linarith only [hn_a, hmul, hbound,
      show 2.3 * 10 ^ 23 * (1.2 * 10 ^ 28 : ℝ) ^ 7 * (65.161 : ℝ) ^ 3 =
        (2.3 * (1.2 : ℝ) ^ 7 * (65.161 : ℝ) ^ 3) * (10 : ℝ) ^ 219 by ring,
      show (2.5 * 10 ^ 6 : ℝ) * (10 : ℝ) ^ 219 = 2.5 * 10 ^ 225 by ring]
  exact ⟨hk_lt, hn_lt⟩

/-- Exponent-sum bound for $k > 2500$: $a + b + c + d \le 2^{750}$. -/
theorem sum_exponents_le_two_pow_750_of_gt_2500 {k n a b c d : ℕ}
    (hk : 2500 < k) (hn : 4 ≤ n)
    (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    (a + b + c + d : ℝ) ≤ (2 : ℝ) ^ 750 := by
  have hpos : 1 ≤ Int.kPellStdSeq k n := kPellStdSeq_pos (by omega)
  have hP : maxPrimeFacConv (Int.kPellStdSeq k n) ≤ 7 :=
    (maxPrimeFacConv_le_seven_iff_exists_sevenSmooth hpos).mpr ⟨a, b, c, d, hprod⟩
  have hn_lt := (lemma_4_1_b hk hn hP).2
  have hsum := sum_exponents_lt_mul_n (by omega) hn hprod
  have h14 : 1.4 * (n : ℝ) < 3.5 * (10 : ℝ) ^ 225 := by
    calc 1.4 * (n : ℝ) < 1.4 * (2.5 * (10 : ℝ) ^ 225) := by linarith only [hn_lt]
      _ = 3.5 * (10 : ℝ) ^ 225 := by ring
  have hpow : (3.5 : ℝ) * (10 : ℝ) ^ 225 < (2 : ℝ) ^ 750 := by
    have h1 : (3.5 : ℝ) < (11 / 10 : ℝ) ^ 15 := by norm_num
    have h2 : ((11 / 10 : ℝ) * (10 : ℝ) ^ 15) ^ 15 < ((2 : ℝ) ^ 50) ^ 15 :=
      pow_lt_pow_left₀ (by norm_num) (by positivity) (by decide)
    calc (3.5 : ℝ) * (10 : ℝ) ^ 225 < (11 / 10 : ℝ) ^ 15 * ((10 : ℝ) ^ 15) ^ 15 := by
          rw [← pow_mul]; gcongr
      _ = ((11 / 10 : ℝ) * (10 : ℝ) ^ 15) ^ 15 := by rw [mul_pow]
      _ < ((2 : ℝ) ^ 50) ^ 15 := h2
      _ = (2 : ℝ) ^ 750 := by rw [← pow_mul]
  exact (hsum.trans (h14.trans hpow)).le

end Lemma41b

section LinearFormBounds

private lemma exp_tau1_sub_one_eq {k n a b c d : ℕ} (hk : 2 ≤ k) :
    Real.exp ((a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 +
        (d : ℝ) * Real.log 7 - (n : ℝ) * Real.log (Int.kPellRoot k) -
        Real.log (Int.kPellBinetCoeff k (Int.kPellRoot k))) - 1 =
      (∏ i : Fin 4, (Nat.nth Nat.Prime i.1 : ℝ) ^ (![a, b, c, d] : Fin 4 → ℕ) i) *
        Int.kPellRoot k ^ (-(n : ℤ)) *
        (Int.kPellBinetCoeff k (Int.kPellRoot k)) ^ (-1 : ℤ) - 1 := by
  have hα_pos : 0 < Int.kPellRoot k := Int.kPellRoot_pos hk
  have hf_pos : 0 < Int.kPellBinetCoeff k (Int.kPellRoot k) :=
    Int.kPellBinetCoeff_kPellRoot_pos hk
  simp_rw [nth_prime_fin4_eq]; rw [Real.exp_sub, Real.exp_sub]
  simp only [Real.exp_add, Real.exp_nat_mul]
  rw [Real.exp_log (by norm_num), Real.exp_log (by norm_num), Real.exp_log (by norm_num),
    Real.exp_log (by norm_num), Real.exp_log hα_pos, Real.exp_log hf_pos, Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zpow_neg, zpow_natCast, zpow_one, div_eq_mul_inv]; ring

private lemma exp_tau2_sub_one_eq (a b c d n : ℕ) :
    Real.exp ((a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 +
        (d : ℝ) * Real.log 7 + Real.log ((10 : ℝ) / (5 - Real.sqrt 5)) -
        2 * (n : ℝ) * Real.log Real.goldenRatio) - 1 =
      (∏ i : Fin 4, (Nat.nth Nat.Prime i.1 : ℝ) ^ (![a, b, c, d] : Fin 4 → ℕ) i) *
        ((10 : ℝ) / (5 - Real.sqrt 5)) * Real.goldenRatio ^ (-(2 * (n : ℤ))) - 1 := by
  have hc_pos : 0 < (10 : ℝ) / (5 - Real.sqrt 5) := by
    rw [ten_div_five_sub_sqrt_five_eq]; linarith only [Real.goldenRatio_pos]
  have h2n : 2 * (n : ℝ) * Real.log Real.goldenRatio =
      ((2 * n : ℕ) : ℝ) * Real.log Real.goldenRatio := by push_cast; ring
  simp_rw [nth_prime_fin4_eq]; rw [h2n, Real.exp_sub]
  simp only [Real.exp_add, Real.exp_nat_mul]
  rw [Real.exp_log (by norm_num), Real.exp_log (by norm_num), Real.exp_log (by norm_num),
    Real.exp_log (by norm_num), Real.exp_log hc_pos, Real.exp_log Real.goldenRatio_pos,
    Fin.prod_univ_four]
  simp only [Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val,
    zpow_neg, show (2 * (n : ℤ)) = ((2 * n : ℕ) : ℤ) by push_cast; ring, zpow_natCast,
    div_eq_mul_inv]; ring

/-- Upper bound $|\tau_1| < 4 / \alpha(k)^n$ for $k \ge 2$ and $n \ge 4$ whenever
$P_n^{(k)} = 2^a 3^b 5^c 7^d$. -/
theorem abs_tau1_lt {k n a b c d : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n)
    (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    |(a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 +
        (d : ℝ) * Real.log 7 - (n : ℝ) * Real.log (Int.kPellRoot k) -
        Real.log (Int.kPellBinetCoeff k (Int.kPellRoot k))| < 4 / Int.kPellRoot k ^ n := by
  have hprod_nth : (Int.kPellStdSeq k n : ℤ) =
      ∏ i : Fin 4, (Nat.nth Nat.Prime i.1 : ℤ) ^ (![a, b, c, d] : Fin 4 → ℕ) i :=
    hprod.trans (sevenSmoothProd_nth_eq a b c d).symm
  have hexp := abs_kPell_gamma1_lt hk hprod_nth
  rw [← exp_tau1_sub_one_eq hk] at hexp
  have hα_pos : 0 < Int.kPellRoot k := Int.kPellRoot_pos hk
  have hα_pow_ge : (16 : ℝ) ≤ Int.kPellRoot k ^ n :=
    (by norm_num : (16 : ℝ) = 2 ^ 4).le.trans ((pow_le_pow_right₀ (by norm_num) hn).trans
      (pow_le_pow_left₀ (by norm_num) (Int.two_lt_kPellRoot hk).le n))
  have hlow : (1 / 2 : ℝ) ≤ 1 - 1.82 / Int.kPellRoot k ^ n := by
    linarith only [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 1.82) (by norm_num) hα_pow_ge]
  have hbound := abs_lt_mul_of_abs_exp_sub_one_lt
    (by positivity : 0 < 1.82 / Int.kPellRoot k ^ n) (by norm_num : (1 : ℝ) ≤ 2) hlow hexp
  have h2_lt : 2 * (1.82 / Int.kPellRoot k ^ n) < 4 / Int.kPellRoot k ^ n := by
    rw [mul_div_assoc']; exact div_lt_div_of_pos_right (by norm_num) (pow_pos hα_pos n)
  exact hbound.trans h2_lt

/-- Normalized upper bound $|\tau_1 / \log \alpha(k)| < 5 / \alpha(k)^n$ for $k \ge 2$ and
$n \ge 4$ whenever $P_n^{(k)} = 2^a 3^b 5^c 7^d$. -/
theorem abs_tau1_div_log_alpha_lt {k n a b c d : ℕ} (hk : 2 ≤ k) (hn : 4 ≤ n)
    (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    |((a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 +
        (d : ℝ) * Real.log 7 - (n : ℝ) * Real.log (Int.kPellRoot k) -
        Real.log (Int.kPellBinetCoeff k (Int.kPellRoot k))) /
        Real.log (Int.kPellRoot k)| < 5 / Int.kPellRoot k ^ n := by
  have hα_pos := Int.kPellRoot_pos hk
  refine abs_div_lt_of_abs_lt (abs_tau1_lt hk hn hprod) (log_kPellRoot_gt hk) (by norm_num) ?_
    (by positivity)
  calc 4 / Int.kPellRoot k ^ n < (5 * (88 / 100 : ℝ)) / Int.kPellRoot k ^ n :=
      div_lt_div_of_pos_right (by norm_num) (pow_pos hα_pos n)
    _ = 5 / Int.kPellRoot k ^ n * (88 / 100) := by ring

/-- Upper bound $|\tau_2| < 66 / \varphi^{k / 2}$ for $k > 2500$ and $n \ge 4$ whenever
$P_n^{(k)} = 2^a 3^b 5^c 7^d$. -/
theorem abs_tau2_lt {k n a b c d : ℕ} (hk : 2500 < k) (hn : 4 ≤ n)
    (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    |(a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 +
        (d : ℝ) * Real.log 7 + Real.log ((10 : ℝ) / (5 - Real.sqrt 5)) -
        2 * (n : ℝ) * Real.log Real.goldenRatio| < 66 / Real.goldenRatio ^ ((k : ℝ) / 2) := by
  have hpos : 1 ≤ Int.kPellStdSeq k n := kPellStdSeq_pos (by omega)
  have hP : maxPrimeFacConv (Int.kPellStdSeq k n) ≤ 7 :=
    (maxPrimeFacConv_le_seven_iff_exists_sevenSmooth hpos).mpr ⟨a, b, c, d, hprod⟩
  have hn_lt_phi := n_lt_goldenRatio_rpow_of_gt_2500 hk hn hP
  have hprod_nth : (Int.kPellStdSeq k n : ℤ) =
      ∏ i : Fin 4, (Nat.nth Nat.Prime i.1 : ℤ) ^ (![a, b, c, d] : Fin 4 → ℕ) i :=
    hprod.trans (sevenSmoothProd_nth_eq a b c d).symm
  have hexp := abs_kPell_gamma2_lt (by omega) hn hn_lt_phi hprod_nth
  have hn_gt := add_one_lt_of_kPellStdSeq_eq_sevenSmooth hn hprod
  have hmin : min (2 * (n : ℝ)) ((k : ℝ) / 2) = (k : ℝ) / 2 := by
    apply min_eq_right
    have : (k : ℝ) + 1 < (n : ℝ) := by exact_mod_cast hn_gt
    linarith only [this]
  rw [hmin, ← exp_tau2_sub_one_eq] at hexp
  have hφ_gt : (1.6 : ℝ) < Real.goldenRatio := by
    have hsqrt5 : (2.2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    rw [Real.goldenRatio]; linarith only [hsqrt5]
  have hφ_pow_gt : (132 : ℝ) ≤ Real.goldenRatio ^ ((k : ℝ) / 2) := by
    have hk_r : (12 : ℝ) ≤ (k : ℝ) / 2 := by
      have : (2501 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
      linarith only [this]
    calc (132 : ℝ) ≤ (1.6 : ℝ) ^ (12 : ℕ) := by norm_num
      _ ≤ Real.goldenRatio ^ (12 : ℕ) := pow_le_pow_left₀ (by norm_num) hφ_gt.le 12
      _ = Real.goldenRatio ^ ((12 : ℕ) : ℝ) := (Real.rpow_natCast _ 12).symm
      _ ≤ Real.goldenRatio ^ ((k : ℝ) / 2) :=
          Real.rpow_le_rpow_of_exponent_le Real.one_lt_goldenRatio.le (by simpa using hk_r)
  have hφ_rpow_pos : 0 < Real.goldenRatio ^ ((k : ℝ) / 2) :=
    Real.rpow_pos_of_pos Real.goldenRatio_pos _
  have hlow : (1 / (3 / 2) : ℝ) ≤ 1 - 44 / Real.goldenRatio ^ ((k : ℝ) / 2) := by
    linarith only [div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 44) (by norm_num) hφ_pow_gt]
  have hbound := abs_lt_mul_of_abs_exp_sub_one_lt
    (by positivity : 0 < 44 / Real.goldenRatio ^ ((k : ℝ) / 2))
    (by norm_num : (1 : ℝ) ≤ 3 / 2) hlow hexp
  nlinarith only [hbound, show (3 / 2 : ℝ) * (44 / Real.goldenRatio ^ ((k : ℝ) / 2)) =
    66 / Real.goldenRatio ^ ((k : ℝ) / 2) by ring]

/-- Normalized upper bound $|\tau_2 / \log \varphi| < 140 / \varphi^{k / 2}$ for $k > 2500$
and $n \ge 4$ whenever $P_n^{(k)} = 2^a 3^b 5^c 7^d$. -/
theorem abs_tau2_div_log_phi_lt {k n a b c d : ℕ} (hk : 2500 < k) (hn : 4 ≤ n)
    (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    |((a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 +
        (d : ℝ) * Real.log 7 + Real.log ((10 : ℝ) / (5 - Real.sqrt 5)) -
        2 * (n : ℝ) * Real.log Real.goldenRatio) /
        Real.log Real.goldenRatio| < 140 / Real.goldenRatio ^ ((k : ℝ) / 2) := by
  have hφ_rpow_pos : 0 < Real.goldenRatio ^ ((k : ℝ) / 2) :=
    Real.rpow_pos_of_pos Real.goldenRatio_pos _
  refine abs_div_lt_of_abs_lt (abs_tau2_lt hk hn hprod) log_goldenRatio_gt (by norm_num) ?_
    (by positivity)
  calc 66 / Real.goldenRatio ^ ((k : ℝ) / 2)
      < (140 * (481 / 1000 : ℝ)) / Real.goldenRatio ^ ((k : ℝ) / 2) :=
      div_lt_div_of_pos_right (by norm_num) hφ_rpow_pos
    _ = 140 / Real.goldenRatio ^ ((k : ℝ) / 2) * (481 / 1000) := by ring

/-- Sharp normalized upper bound $|\tau_2 / \log \varphi| < 16 n / \varphi^{k - 2}$ for
$500 \le k \le 2500$ and $n \ge 4$ whenever $P_n^{(k)} = 2^a 3^b 5^c 7^d$. -/
theorem abs_tau2_div_log_phi_lt_sharp {k n a b c d : ℕ}
    (hk500 : 500 ≤ k) (hk2500 : k ≤ 2500) (hn : 4 ≤ n)
    (hprod : Int.kPellStdSeq k n = (2 : ℤ) ^ a * 3 ^ b * 5 ^ c * 7 ^ d) :
    |((a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 + (c : ℝ) * Real.log 5 +
        (d : ℝ) * Real.log 7 + Real.log ((10 : ℝ) / (5 - Real.sqrt 5)) -
        2 * (n : ℝ) * Real.log Real.goldenRatio) /
        Real.log Real.goldenRatio| < 16 * (n : ℝ) / Real.goldenRatio ^ (k - 2) := by
  have hn_lt_2500 := n_lt_of_sevenSmooth_of_le_K (by omega) hk2500 hn (by decide) hprod
    (m := 46) (mT := 146) (by norm_num) (by norm_num)
  have hn_lt_2pow : (n : ℝ) < (2 : ℝ) ^ 156 := hn_lt_2500.trans (by norm_num)
  have h4_lt_φ3 : (2 : ℝ) ^ 2 < Real.goldenRatio ^ 3 := by
    have hsqrt5 : (2 : ℝ) < Real.sqrt 5 := by rw [Real.lt_sqrt (by norm_num)]; norm_num
    have hφ3 : Real.goldenRatio ^ 3 = 2 + Real.sqrt 5 := by
      calc Real.goldenRatio ^ 3 = Real.goldenRatio * Real.goldenRatio ^ 2 := by ring
        _ = Real.goldenRatio * (Real.goldenRatio + 1) := by rw [Real.goldenRatio_sq]
        _ = Real.goldenRatio ^ 2 + Real.goldenRatio := by ring
        _ = 2 * Real.goldenRatio + 1 := by rw [Real.goldenRatio_sq]; ring
        _ = 2 + Real.sqrt 5 := by rw [Real.goldenRatio]; ring
    linarith only [hsqrt5, hφ3]
  have h700n_lt : 700 * (n : ℝ) < Real.goldenRatio ^ (k - 2) := by
    have h700 : (700 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
    calc 700 * (n : ℝ) < (2 : ℝ) ^ 10 * (2 : ℝ) ^ 156 := by nlinarith only [h700, hn_lt_2pow]
      _ = (2 : ℝ) ^ 166 := by rw [← pow_add]
      _ ≤ (2 : ℝ) ^ 332 := pow_le_pow_right₀ (by norm_num) (by decide)
      _ = ((2 : ℝ) ^ 2) ^ 166 := by rw [← pow_mul]
      _ < (Real.goldenRatio ^ 3) ^ 166 := pow_lt_pow_left₀ h4_lt_φ3 (by norm_num) (by decide)
      _ = Real.goldenRatio ^ 498 := by rw [← pow_mul]
      _ ≤ Real.goldenRatio ^ (k - 2) := pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega)
  have hprod_nth : (Int.kPellStdSeq k n : ℤ) =
      ∏ i : Fin 4, (Nat.nth Nat.Prime i.1 : ℤ) ^ (![a, b, c, d] : Fin 4 → ℕ) i :=
    hprod.trans (sevenSmoothProd_nth_eq a b c d).symm
  have hexp := abs_kPell_gamma2_lt_sharp (by omega) hn (by linarith only [h700n_lt]) hprod_nth
  rw [← exp_tau2_sub_one_eq] at hexp
  have hn_gt := add_one_lt_of_kPellStdSeq_eq_sevenSmooth hn hprod
  have hφ_k2_pos : 0 < Real.goldenRatio ^ (k - 2) := pow_pos Real.goldenRatio_pos _
  have h2n_pow : Real.goldenRatio ^ (k - 2) ≤ Real.goldenRatio ^ (2 * n) :=
    pow_le_pow_right₀ Real.one_lt_goldenRatio.le (by omega)
  have hexp_7n : |Real.exp ((a : ℝ) * Real.log 2 + (b : ℝ) * Real.log 3 +
      (c : ℝ) * Real.log 5 + (d : ℝ) * Real.log 7 + Real.log ((10 : ℝ) / (5 - Real.sqrt 5)) -
      2 * (n : ℝ) * Real.log Real.goldenRatio) - 1| <
      7 * (n : ℝ) / Real.goldenRatio ^ (k - 2) := by
    have h5k : 5 * (k : ℝ) ≤ 5 * (n : ℝ) - 10 := by
      have : (k : ℝ) + 2 ≤ (n : ℝ) := by exact_mod_cast hn_gt
      linarith only [this]
    have h2div := div_le_div_of_nonneg_left (by norm_num : (0 : ℝ) ≤ 2) hφ_k2_pos h2n_pow
    have hdiv_lt : (2 * (n : ℝ) + 5 * (k : ℝ) + 2) / Real.goldenRatio ^ (k - 2) <
        7 * (n : ℝ) / Real.goldenRatio ^ (k - 2) :=
      div_lt_div_of_pos_right (by linarith only [h5k]) hφ_k2_pos
    linarith only [hexp, h2div, hdiv_lt,
      show (2 * (n : ℝ) + 5 * (k : ℝ)) / Real.goldenRatio ^ (k - 2) +
        2 / Real.goldenRatio ^ (k - 2) =
        (2 * (n : ℝ) + 5 * (k : ℝ) + 2) / Real.goldenRatio ^ (k - 2) by ring]
  have hn_r_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
  have hlow : (1 / (100 / 99) : ℝ) ≤ 1 - 7 * (n : ℝ) / Real.goldenRatio ^ (k - 2) := by
    have hdiv : 7 * (n : ℝ) / Real.goldenRatio ^ (k - 2) < 1 / 100 := by
      rw [div_lt_iff₀ hφ_k2_pos]; linarith only [h700n_lt]
    linarith only [hdiv]
  have hτ := abs_lt_mul_of_abs_exp_sub_one_lt
    (by positivity : 0 < 7 * (n : ℝ) / Real.goldenRatio ^ (k - 2))
    (by norm_num : (1 : ℝ) ≤ 100 / 99) hlow hexp_7n
  refine abs_div_lt_of_abs_lt hτ log_goldenRatio_gt (by norm_num) ?_ (by positivity)
  calc (100 / 99 : ℝ) * (7 * (n : ℝ) / Real.goldenRatio ^ (k - 2))
      = (700 / 99 : ℝ) * ((n : ℝ) / Real.goldenRatio ^ (k - 2)) := by ring
    _ < (16 * (481 / 1000) : ℝ) * ((n : ℝ) / Real.goldenRatio ^ (k - 2)) :=
      mul_lt_mul_of_pos_right (by norm_num) (by positivity)
    _ = 16 * (n : ℝ) / Real.goldenRatio ^ (k - 2) * (481 / 1000) := by ring

end LinearFormBounds

end Papers.arxiv_2504_19052
