module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Pei Gao, Qiyu Yang, "An improved upper
   bound for the distribution of iterated Euler totient functions", arXiv:2506.23882 (v2),
   https://arxiv.org/abs/2506.23882. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Analytic.IteratedLogAbel
public import PaperLib.NumberTheory.ArithmeticFunction.IteratedTotient
public import PaperLib.NumberTheory.ArithmeticFunction.TotientSum

/-!
# Iterated Totient Counting Set, Abel Summation Remark, and Asymptotic Counterexample

This module formalizes the iterated-totient upper counting set $\mathcal{T}_k(c, x)$,
the background Euler-product identities, the unconditional Abel-summation analysis for $k = 0$,
and the general-$k$ Abel transfer and sharpness analysis for Remark 1 of Pei Gao and Qiyu Yang,
*An improved upper bound for the distribution of iterated Euler totient functions*
(`arXiv:2506.23882v2`), in Lean under standard Lean axioms.

## Main declarations

- `Papers.arxiv_2506_23882.totientIterateGeSet`,
  `Papers.arxiv_2506_23882.totientIterateGeCount`,
  `Papers.arxiv_2506_23882.totientIterateGeSet_def`,
  `Papers.arxiv_2506_23882.mem_totientIterateGeSet`,
  `Papers.arxiv_2506_23882.totientIterateGeCount_def`,
  `Papers.arxiv_2506_23882.totientIterateGeSet_of_lt_one`,
  `Papers.arxiv_2506_23882.totientIterateGeCount_of_lt_one`,
  `Papers.arxiv_2506_23882.totientIterateGeCount_mono_x`,
  `Papers.arxiv_2506_23882.totientIterateGeCount_antitone_c`,
  `Papers.arxiv_2506_23882.totientIterateGeCount_antitone_k`,
  `Papers.arxiv_2506_23882.totientIterateGeCount_le_floor`:
  counting set $\{1 \le n \le x : \varphi^{[k+1]}(n) \ge c n\}$ and its monotonicity/bound API.
- `Papers.arxiv_2506_23882.totientIterateGeCount_two_fifths_five`,
  `Papers.arxiv_2506_23882.totient_iterate_two_pow`,
  `Papers.arxiv_2506_23882.mem_totientIterateGeSet_two_pow`: concrete evaluation at
  $(k, c, x) = (1, 2/5, 5)$ and infinite $2^m$ family witnesses.
- `Papers.arxiv_2506_23882.totient_euler_product_of_pos`,
  `Papers.arxiv_2506_23882.totient_iterate_succ_euler_product`: Euler product identities
  bridging to `Nat.cast_totient_eq_mul_prod` and `Nat.cast_totient_iterate_succ_eq_mul_prod`.
- `Papers.arxiv_2506_23882.exists_abs_sum_div_totient_sub_le_sq_log`,
  `Papers.arxiv_2506_23882.exists_abs_sum_div_totient_sub_iterLog_le`,
  `Papers.arxiv_2506_23882.exists_card_filter_totient_ge_le_abel_zero`: unconditional $k = 0$
  reciprocal-totient asymptotic and counting bound.
- `Papers.arxiv_2506_23882.isLittleO_sum_div_sub_of_isLittleO_iterLog`,
  `Papers.arxiv_2506_23882.not_abel_iterLog_strong_err_of_tendsto_asymptotic`,
  `Papers.arxiv_2506_23882.isLittleO_rpow_log_neg_inv_iterLog_three`: general-$k$ Abel transfer
  from $(1 + o(1))$ partial-sum asymptotics, counterexample showing the stronger
  iterated-logarithm remainder does not follow from the $(1 + o(1))$ asymptotic alone, and
  comparison of $(\log x)^{-\alpha}$ against $(\log_3 x)^{-m}$.

## Source correspondence

`Eulertotient-v5.tex` (`arXiv:2506.23882v2`):
- Section 1.1: `Papers.arxiv_2506_23882.totient_euler_product_of_pos`,
  `Papers.arxiv_2506_23882.totient_iterate_succ_euler_product`.
- Section 1.2 (Remark 1, `k = 0` unconditional case):
  `Papers.arxiv_2506_23882.exists_abs_sum_div_totient_sub_le_sq_log`,
  `Papers.arxiv_2506_23882.exists_abs_sum_div_totient_sub_iterLog_le`,
  `Papers.arxiv_2506_23882.exists_card_filter_totient_ge_le_abel_zero`.
- Section 1.2 (Remark 1, `\label{2011}` and `\label{upperbounddirectly}`, general $k$):
  `Papers.arxiv_2506_23882.isLittleO_sum_div_sub_of_isLittleO_iterLog`,
  `Papers.arxiv_2506_23882.not_abel_iterLog_strong_err_of_tendsto_asymptotic`.
- Section 1.2 (Remark 1, comparison with `\label{1967k=1}`):
  `Papers.arxiv_2506_23882.isLittleO_rpow_log_neg_inv_iterLog_three`.

## Formalization Notes

Statement discrepancy in Remark 1 (`\eqref{upperbounddirectly}`, `arXiv:2506.23882v2`): the remark
writes that Pollack's asymptotic `\eqref{2011}`,
$\sum_{n \le x} \varphi^{[k+1]}(n) \sim \alpha\, x^2 / (\log_3 x)^k$ as $x \to \infty$,
yields by Abel summation the error bound
$\sum_{n \le x} \varphi^{[k+1]}(n) / n =
2\alpha\, x / (\log_3 x)^k + O(x / ((\log_3 x)^{k+1} \log_2 x \log x))$.
In general, a $(1 + o(1))$ partial-sum asymptotic gives only an $o(x / (\log_3 x)^k)$ remainder
(`Papers.arxiv_2506_23882.isLittleO_sum_div_sub_of_isLittleO_iterLog`) and does not force the
stronger $O(x / ((\log_3 x)^{k+1} \log_2 x \log x))$ error bound without a stronger quantitative
remainder hypothesis on $\sum_{n \le t} \varphi^{[k+1]}(n)$
(`Papers.arxiv_2506_23882.not_abel_iterLog_strong_err_of_tendsto_asymptotic`). At $k = 0$, the
stronger remainder holds unconditionally from Mertens--Walfisz partial-sum bounds
(`Papers.arxiv_2506_23882.exists_abs_sum_div_totient_sub_iterLog_le`).
-/

public section

open Filter Finset MeasureTheory
open scoped Topology

namespace Papers.arxiv_2506_23882

open Nat

section CountingSet

/-- The finite set of positive integers `n ≤ x` satisfying `c * n ≤ φ^[k + 1](n)`. -/
@[expose] noncomputable def totientIterateGeSet (k : ℕ) (c x : ℝ) : Finset ℕ :=
  (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ c * (n : ℝ) ≤ (Nat.totient^[k + 1] n : ℝ))

/-- The cardinality of `totientIterateGeSet k c x`. -/
@[expose] noncomputable def totientIterateGeCount (k : ℕ) (c x : ℝ) : ℕ :=
  (totientIterateGeSet k c x).card

/-- Definitional equality for `totientIterateGeSet`. -/
theorem totientIterateGeSet_def (k : ℕ) (c x : ℝ) :
    totientIterateGeSet k c x =
      (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ c * (n : ℝ) ≤ (Nat.totient^[k + 1] n : ℝ)) :=
  rfl

@[simp, grind =]
theorem mem_totientIterateGeSet {k : ℕ} {c x : ℝ} {n : ℕ} :
    n ∈ totientIterateGeSet k c x ↔
      1 ≤ n ∧ n ≤ ⌊x⌋₊ ∧ c * (n : ℝ) ≤ (Nat.totient^[k + 1] n : ℝ) := by
  rw [totientIterateGeSet_def, Finset.mem_filter, Finset.mem_Icc, and_assoc]

/-- Definitional equality for `totientIterateGeCount`. -/
theorem totientIterateGeCount_def (k : ℕ) (c x : ℝ) :
    totientIterateGeCount k c x = (totientIterateGeSet k c x).card :=
  rfl

@[simp]
theorem totientIterateGeSet_of_lt_one {k : ℕ} {c x : ℝ} (hx : x < 1) :
    totientIterateGeSet k c x = ∅ := by
  ext n
  simp only [mem_totientIterateGeSet, Nat.floor_eq_zero.mpr hx, Finset.notMem_empty, iff_false,
    not_and]
  intro hn1 hn0
  omega

@[simp]
theorem totientIterateGeCount_of_lt_one {k : ℕ} {c x : ℝ} (hx : x < 1) :
    totientIterateGeCount k c x = 0 := by
  rw [totientIterateGeCount_def, totientIterateGeSet_of_lt_one hx, Finset.card_empty]

/-- Monotonicity of `totientIterateGeCount k c x` in the upper cutoff `x`. -/
theorem totientIterateGeCount_mono_x {k : ℕ} {c x y : ℝ} (hxy : x ≤ y) :
    totientIterateGeCount k c x ≤ totientIterateGeCount k c y := by
  refine Finset.card_le_card fun n hn ↦ ?_
  rcases mem_totientIterateGeSet.mp hn with ⟨hn1, hnx, hge⟩
  exact mem_totientIterateGeSet.mpr ⟨hn1, hnx.trans (Nat.floor_mono hxy), hge⟩

/-- Antitonicity of `totientIterateGeCount k c x` in the ratio threshold `c`. -/
theorem totientIterateGeCount_antitone_c {k : ℕ} {c₁ c₂ x : ℝ} (hc : c₁ ≤ c₂) :
    totientIterateGeCount k c₂ x ≤ totientIterateGeCount k c₁ x := by
  refine Finset.card_le_card fun n hn ↦ ?_
  rcases mem_totientIterateGeSet.mp hn with ⟨hn1, hnx, hge⟩
  have hle : c₁ * (n : ℝ) ≤ c₂ * (n : ℝ) := mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg n)
  exact mem_totientIterateGeSet.mpr ⟨hn1, hnx, hle.trans hge⟩

/-- Antitonicity of `totientIterateGeCount k c x` in the iteration depth `k`. -/
theorem totientIterateGeCount_antitone_k {j k : ℕ} {c x : ℝ} (hjk : j ≤ k) :
    totientIterateGeCount k c x ≤ totientIterateGeCount j c x := by
  refine Finset.card_le_card fun n hn ↦ ?_
  rcases mem_totientIterateGeSet.mp hn with ⟨hn1, hnx, hge⟩
  have hle : (Nat.totient^[k + 1] n : ℝ) ≤ (Nat.totient^[j + 1] n : ℝ) := by
    exact_mod_cast Nat.totient_iterate_le_of_le (Nat.succ_le_succ hjk) n
  exact mem_totientIterateGeSet.mpr ⟨hn1, hnx, hge.trans hle⟩

/-- Trivial upper bound `totientIterateGeCount k c x ≤ ⌊x⌋₊`. -/
theorem totientIterateGeCount_le_floor (k : ℕ) (c x : ℝ) :
    totientIterateGeCount k c x ≤ ⌊x⌋₊ := by
  rw [totientIterateGeCount_def, totientIterateGeSet_def]
  exact (Finset.card_filter_le _ _).trans (by simp only [Nat.card_Icc, Nat.add_sub_cancel, le_rfl])

end CountingSet

section WitnessesAndEulerProducts

/-- Exact evaluation `totientIterateGeCount 1 (2 / 5) 5 = 3`, corresponding to `{1, 2, 5}`. -/
theorem totientIterateGeCount_two_fifths_five :
    totientIterateGeCount 1 (2 / 5 : ℝ) 5 = 3 := by
  have hset : totientIterateGeSet 1 (2 / 5 : ℝ) 5 = {1, 2, 5} := by
    have hfl : ⌊(5 : ℝ)⌋₊ = 5 := by norm_num
    ext n
    rw [mem_totientIterateGeSet, hfl]
    simp only [Finset.mem_insert, Finset.mem_singleton]
    constructor
    · rintro ⟨hn1, hn5, hge⟩
      rcases (by omega : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5) with
        rfl | rfl | rfl | rfl | rfl
      · exact Or.inl rfl
      · exact Or.inr (Or.inl rfl)
      · have hv : Nat.totient^[2] 3 = 1 := by decide
        exfalso
        rw [hv] at hge
        norm_num at hge
      · have hv : Nat.totient^[2] 4 = 1 := by decide
        exfalso
        rw [hv] at hge
        norm_num at hge
      · exact Or.inr (Or.inr rfl)
    · rintro (rfl | rfl | rfl)
      · have hv : Nat.totient^[2] 1 = 1 := by decide
        refine ⟨le_rfl, by omega, ?_⟩
        rw [hv]
        norm_num
      · have hv : Nat.totient^[2] 2 = 1 := by decide
        refine ⟨by omega, by omega, ?_⟩
        rw [hv]
        norm_num
      · have hv : Nat.totient^[2] 5 = 2 := by decide
        refine ⟨by omega, by omega, ?_⟩
        rw [hv]
        norm_num
  rw [totientIterateGeCount_def, hset]
  decide

/-- Exact evaluation of iterated totients on powers of `2`:
`Nat.totient^[k + 1] (2 ^ m) = 2 ^ (m - (k + 1))` whenever `k + 1 ≤ m`. -/
theorem totient_iterate_two_pow (k m : ℕ) (hm : k + 1 ≤ m) :
    Nat.totient^[k + 1] (2 ^ m) = 2 ^ (m - (k + 1)) := by
  have hgen : ∀ j : ℕ, j ≤ m → Nat.totient^[j] (2 ^ m) = 2 ^ (m - j) := by
    intro j hj
    induction j with
    | zero => simp
    | succ j ih =>
      rw [Function.iterate_succ_apply', ih (by omega),
        Nat.totient_prime_pow Nat.prime_two (by omega : 0 < m - j)]
      simp [show m - j - 1 = m - (j + 1) by omega]
  exact hgen (k + 1) hm

/-- Membership of `2 ^ m` in `totientIterateGeSet k c x` whenever `k + 1 ≤ m`,
`c ≤ 1 / 2 ^ (k + 1)`, and `2 ^ m ≤ x`. -/
theorem mem_totientIterateGeSet_two_pow {k m : ℕ} {c x : ℝ} (hm : k + 1 ≤ m)
    (hc : c ≤ 1 / (2 : ℝ) ^ (k + 1)) (hx : (2 ^ m : ℝ) ≤ x) :
    2 ^ m ∈ totientIterateGeSet k c x := by
  refine mem_totientIterateGeSet.mpr ⟨Nat.one_le_pow m 2 zero_lt_two,
    Nat.le_floor (by exact_mod_cast hx), ?_⟩
  rw [totient_iterate_two_pow k m hm]
  have hpow : (2 : ℝ) ^ m = (2 : ℝ) ^ (m - (k + 1)) * (2 : ℝ) ^ (k + 1) := by
    rw [← pow_add, Nat.sub_add_cancel hm]
  have hmul : c * ((2 ^ m : ℕ) : ℝ) ≤ (1 / (2 : ℝ) ^ (k + 1)) * ((2 ^ m : ℕ) : ℝ) :=
    mul_le_mul_of_nonneg_right hc (Nat.cast_nonneg _)
  have hcast : ((2 ^ m : ℕ) : ℝ) = (2 : ℝ) ^ m := by push_cast; rfl
  have hcast_sub : ((2 ^ (m - (k + 1)) : ℕ) : ℝ) = (2 : ℝ) ^ (m - (k + 1)) := by
    push_cast; rfl
  rw [hcast] at hmul
  rw [hcast_sub]
  calc c * ((2 ^ m : ℕ) : ℝ)
      = c * (2 : ℝ) ^ m := by rw [hcast]
    _ ≤ (1 / (2 : ℝ) ^ (k + 1)) * (2 : ℝ) ^ m := hmul
    _ = (2 : ℝ) ^ (m - (k + 1)) := by
        rw [hpow]
        field_simp

/-- Euler product identity for positive integers `n > 0`: `0 < n.totient` and
`(n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - 1 / p)`. -/
theorem totient_euler_product_of_pos {n : ℕ} (hn : 0 < n) :
    0 < n.totient ∧ (n.totient : ℝ) = (n : ℝ) * ∏ p ∈ n.primeFactors, (1 - 1 / (p : ℝ)) :=
  ⟨Nat.totient_pos.mpr hn, Nat.cast_totient_eq_mul_prod n⟩

/-- Iterated Euler product identity
`(Nat.totient^[k + 1] n : ℝ) =
  (Nat.totient^[k] n : ℝ) * ∏ p ∈ (Nat.totient^[k] n).primeFactors, (1 - 1 / p)`. -/
theorem totient_iterate_succ_euler_product (k n : ℕ) :
    (Nat.totient^[k + 1] n : ℝ) =
      (Nat.totient^[k] n : ℝ) *
        ∏ p ∈ (Nat.totient^[k] n).primeFactors, (1 - 1 / (p : ℝ)) :=
  Nat.cast_totient_iterate_succ_eq_mul_prod k n

end WitnessesAndEulerProducts

section AbelZeroCase

private lemma iterExp_three_one_lt_four_one_local : Real.iterExp 3 1 < Real.iterExp 4 1 := by
  rw [show (4 : ℕ) = 3 + 1 by rfl, Real.iterExp_add]
  exact Real.iterExp_strictMono 3 (Real.lt_iterExp_self (m := 1) le_rfl 1)

private lemma two_lt_iterExp_four_one : (2 : ℝ) < Real.iterExp 4 1 := by
  have hexp1 : (2 : ℝ) ≤ Real.iterExp 1 1 := by
    rw [Real.iterExp_succ, Real.iterExp_zero]
    linarith [Real.add_one_le_exp (1 : ℝ)]
  have h14 : Real.iterExp 1 1 < Real.iterExp 4 1 := by
    rw [show (4 : ℕ) = 1 + 3 by rfl, Real.iterExp_add]
    exact Real.iterExp_strictMono 1 (Real.lt_iterExp_self (m := 3) (by omega) 1)
  exact hexp1.trans_lt h14

private lemma exists_abs_sum_totient_sub_le_mul_log :
    ∃ E > 0, ∀ t : ℝ, 2 ≤ t →
      |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (n.totient : ℝ)) - 3 / Real.pi ^ 2 * t ^ 2| ≤
        E * t * Real.log t := by
  obtain ⟨C₀, hC₀, hT⟩ := exists_abs_totientPartialSum_sub_le
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let E : ℝ := C₀ + (6 / Real.pi ^ 2) / Real.log 2
  have hE : 0 < E := by positivity [Real.pi_pos]
  refine ⟨E, hE, fun t ht ↦ ?_⟩
  have hfl2 : 2 ≤ ⌊t⌋₊ := Nat.le_floor ht
  have ht_pos : 0 < t := by linarith
  have hfl_pos : (0 : ℝ) < (⌊t⌋₊ : ℝ) := by exact_mod_cast (by omega : 0 < ⌊t⌋₊)
  have hfl_le : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht_pos.le
  have ht_lt : t < (⌊t⌋₊ : ℝ) + 1 := Nat.lt_floor_add_one t
  have hlog_le : Real.log (⌊t⌋₊ : ℝ) ≤ Real.log t := Real.log_le_log hfl_pos hfl_le
  have hlog_nn : 0 ≤ Real.log (⌊t⌋₊ : ℝ) :=
    Real.log_nonneg (by exact_mod_cast (by omega : 1 ≤ ⌊t⌋₊))
  have hlog_t2 : Real.log 2 ≤ Real.log t := Real.log_le_log (by norm_num) ht
  have h1 : |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (n.totient : ℝ)) -
        3 / Real.pi ^ 2 * (⌊t⌋₊ : ℝ) ^ 2| ≤ C₀ * t * Real.log t := by
    have hTfl := hT ⌊t⌋₊ hfl2
    rw [totientPartialSum_def, Nat.cast_sum] at hTfl
    calc |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (n.totient : ℝ)) - 3 / Real.pi ^ 2 * (⌊t⌋₊ : ℝ) ^ 2|
        ≤ C₀ * (⌊t⌋₊ : ℝ) * Real.log (⌊t⌋₊ : ℝ) := hTfl
      _ ≤ C₀ * t * Real.log t := by gcongr
  have h2 : |3 / Real.pi ^ 2 * (⌊t⌋₊ : ℝ) ^ 2 - 3 / Real.pi ^ 2 * t ^ 2| ≤
      (6 / Real.pi ^ 2) / Real.log 2 * t * Real.log t := by
    have hdiff : 3 / Real.pi ^ 2 * (⌊t⌋₊ : ℝ) ^ 2 - 3 / Real.pi ^ 2 * t ^ 2 =
        -(3 / Real.pi ^ 2 * (t - (⌊t⌋₊ : ℝ)) * (t + (⌊t⌋₊ : ℝ))) := by ring
    have hpi_nn : 0 ≤ 3 / Real.pi ^ 2 := by positivity
    have htm_nn : 0 ≤ t - (⌊t⌋₊ : ℝ) := sub_nonneg.mpr hfl_le
    have htm_le : t - (⌊t⌋₊ : ℝ) ≤ 1 := by linarith
    have htp_nn : 0 ≤ t + (⌊t⌋₊ : ℝ) := by linarith
    have htp_le : t + (⌊t⌋₊ : ℝ) ≤ 2 * t := by linarith
    rw [hdiff, abs_neg, abs_of_nonneg (mul_nonneg (mul_nonneg hpi_nn htm_nn) htp_nn)]
    have hmul1 : 3 / Real.pi ^ 2 * (t - (⌊t⌋₊ : ℝ)) * (t + (⌊t⌋₊ : ℝ)) ≤
        3 / Real.pi ^ 2 * 1 * (2 * t) := by gcongr
    have h1_le : 1 ≤ Real.log t / Real.log 2 := (one_le_div hlog2).mpr hlog_t2
    calc 3 / Real.pi ^ 2 * (t - (⌊t⌋₊ : ℝ)) * (t + (⌊t⌋₊ : ℝ))
        ≤ 3 / Real.pi ^ 2 * 1 * (2 * t) := hmul1
      _ = (6 / Real.pi ^ 2) * t * 1 := by ring
      _ ≤ (6 / Real.pi ^ 2) * t * (Real.log t / Real.log 2) := by gcongr
      _ = (6 / Real.pi ^ 2) / Real.log 2 * t * Real.log t := by ring
  have htri := abs_sub_le
    (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (n.totient : ℝ))
    (3 / Real.pi ^ 2 * (⌊t⌋₊ : ℝ) ^ 2)
    (3 / Real.pi ^ 2 * t ^ 2)
  calc |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (n.totient : ℝ)) - 3 / Real.pi ^ 2 * t ^ 2|
      ≤ C₀ * t * Real.log t + (6 / Real.pi ^ 2) / Real.log 2 * t * Real.log t := by linarith
    _ = E * t * Real.log t := by dsimp [E]; ring

private lemma integrableOn_sum_Icc_div_sq (f : ℕ → ℝ) {a x : ℝ} (ha : 0 < a) (hax : a ≤ x) :
    IntervalIntegrable (fun t : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n) / t ^ 2) volume a x := by
  have hcon_g : ContinuousOn (fun t : ℝ ↦ 1 / t ^ 2) (Set.Icc a x) := fun t ht ↦
    (continuousAt_const.div (continuousAt_id.pow 2)
      (pow_ne_zero 2 (ha.trans_le ht.1).ne')).continuousWithinAt
  have hint_on := integrableOn_mul_sum_Icc (m := 1) f ha.le hcon_g.integrableOn_Icc
  rw [intervalIntegrable_iff_integrableOn_Icc_of_le hax]
  refine hint_on.congr_fun (fun t _ ↦ ?_) measurableSet_Icc
  ring

/-- Unconditional quadratic-logarithmic error bound for $\sum_{1 \le n \le x} \varphi(n) / n$:
there exists `C > 0` such that `|∑_{1 ≤ n ≤ x} φ(n) / n - (6 / π ^ 2) * x| ≤ C * (log x) ^ 2`
for all `x ≥ 2`. -/
theorem exists_abs_sum_div_totient_sub_le_sq_log :
    ∃ C > 0, ∀ x : ℝ, 2 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.totient : ℝ) / (n : ℝ)) - 6 / Real.pi ^ 2 * x| ≤
        C * (Real.log x) ^ 2 := by
  obtain ⟨E, hE, hS_err⟩ := exists_abs_sum_totient_sub_le_mul_log
  let f : ℕ → ℝ := fun n ↦ (n.totient : ℝ)
  let S : ℝ → ℝ := fun t ↦ ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n
  let R : ℝ → ℝ := fun t ↦ S t - 3 / Real.pi ^ 2 * t ^ 2
  let K₀ : ℝ := (∑ n ∈ Finset.Icc 1 2, f n / (n : ℝ)) - S 2 / 2 - 6 / Real.pi ^ 2
  have hlog2 : 0 < Real.log 2 := Real.log_pos (by norm_num)
  let C : ℝ := |K₀| / (Real.log 2) ^ 2 + E / Real.log 2 + E / 2 + 1
  have hC : 0 < C := by positivity
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hf0 : f 0 = 0 := by simp [f]
  have habel := Real.sum_Ioc_div_eq_abel f hf0 (a := 2) (b := x) (by norm_num) hx
  have hfl2 : ⌊(2 : ℝ)⌋₊ = 2 := by norm_num
  have hsplit_sum : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℝ) =
      (∑ n ∈ Finset.Icc 1 2, f n / (n : ℝ)) +
        ∑ n ∈ Finset.Ioc ⌊(2 : ℝ)⌋₊ ⌊x⌋₊, f n / (n : ℝ) := by
    have hflx : 2 ≤ ⌊x⌋₊ := Nat.le_floor hx
    have hdisj : Disjoint (Finset.Icc 1 2) (Finset.Ioc 2 ⌊x⌋₊) :=
      Finset.disjoint_left.mpr fun n h1 h2 ↦
        by linarith [(Finset.mem_Icc.mp h1).2, (Finset.mem_Ioc.mp h2).1]
    have hunion : Finset.Icc 1 ⌊x⌋₊ = Finset.Icc 1 2 ∪ Finset.Ioc 2 ⌊x⌋₊ := by
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      omega
    rw [hfl2, hunion, Finset.sum_union hdisj]
  have hS_int : IntervalIntegrable (fun t : ℝ ↦ S t / t ^ 2) volume 2 x :=
    integrableOn_sum_Icc_div_sq f (by norm_num) hx
  have hM_int : IntervalIntegrable (fun _ : ℝ ↦ 3 / Real.pi ^ 2) volume 2 x :=
    intervalIntegrable_const
  have hR_int : IntervalIntegrable (fun t : ℝ ↦ R t / t ^ 2) volume 2 x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
    have h1 := ((intervalIntegrable_iff_integrableOn_Icc_of_le hx).mp hS_int).sub
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hx).mp hM_int)
    refine h1.congr_fun (fun t ht ↦ ?_) measurableSet_Icc
    have ht0 : t ≠ 0 := (by linarith [ht.1] : (0 : ℝ) < t).ne'
    dsimp [R, S]
    field_simp [ht0]
  have h_int_split : (∫ t in (2 : ℝ)..x, S t / t ^ 2) =
      3 / Real.pi ^ 2 * x - 6 / Real.pi ^ 2 + ∫ t in (2 : ℝ)..x, R t / t ^ 2 := by
    have heq : (∫ t in (2 : ℝ)..x, S t / t ^ 2) =
        ∫ t in (2 : ℝ)..x, (3 / Real.pi ^ 2 + R t / t ^ 2) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hx] at ht
      have ht0 : t ≠ 0 := (by linarith [ht.1] : (0 : ℝ) < t).ne'
      dsimp [R, S]
      field_simp [ht0]
      ring
    rw [heq, intervalIntegral.integral_add hM_int hR_int, intervalIntegral.integral_const,
      smul_eq_mul]
    ring
  have h_diff_eq : (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℝ)) - 6 / Real.pi ^ 2 * x =
      K₀ + R x / x + ∫ t in (2 : ℝ)..x, R t / t ^ 2 := by
    have hx0 : x ≠ 0 := (by linarith : (0 : ℝ) < x).ne'
    have hSx : S x / x = 3 / Real.pi ^ 2 * x + R x / x := by
      dsimp [R, S]
      field_simp [hx0]
      ring
    rw [hsplit_sum, habel]
    change ((∑ n ∈ Finset.Icc 1 2, f n / (n : ℝ)) +
        (S x / x - S 2 / 2 + ∫ t in (2 : ℝ)..x, S t / t ^ 2)) - 6 / Real.pi ^ 2 * x = _
    rw [hSx, h_int_split]
    dsimp [K₀]
    ring
  have hlogx : Real.log 2 ≤ Real.log x := Real.log_le_log (by norm_num) hx
  have hK0_bd : |K₀| ≤ (|K₀| / (Real.log 2) ^ 2) * (Real.log x) ^ 2 := by
    have hsq : (Real.log 2) ^ 2 ≤ (Real.log x) ^ 2 :=
      pow_le_pow_left₀ hlog2.le hlogx 2
    calc |K₀| = (|K₀| / (Real.log 2) ^ 2) * (Real.log 2) ^ 2 := by
          field_simp [hlog2.ne']
      _ ≤ (|K₀| / (Real.log 2) ^ 2) * (Real.log x) ^ 2 := by gcongr
  have hRx_bd : |R x / x| ≤ (E / Real.log 2) * (Real.log x) ^ 2 := by
    have hx_pos : 0 < x := by linarith
    have h1_le : 1 ≤ Real.log x / Real.log 2 := (one_le_div hlog2).mpr hlogx
    rw [abs_div, abs_of_pos hx_pos]
    calc |R x| / x
        ≤ (E * x * Real.log x) / x := div_le_div_of_nonneg_right (hS_err x hx) hx_pos.le
      _ = E * Real.log x := by field_simp [hx_pos.ne']
      _ = E * 1 * Real.log x := by ring
      _ ≤ E * (Real.log x / Real.log 2) * Real.log x := by gcongr; linarith
      _ = (E / Real.log 2) * (Real.log x) ^ 2 := by ring
  have hRint_bd : |∫ t in (2 : ℝ)..x, R t / t ^ 2| ≤ (E / 2) * (Real.log x) ^ 2 := by
    have hcon_bd : ContinuousOn (fun t : ℝ ↦ E * (Real.log t / t)) (Set.Icc 2 x) := by
      intro t ht
      have ht0 : t ≠ 0 := (by linarith [ht.1] : (0 : ℝ) < t).ne'
      exact (continuousAt_const.mul ((Real.hasDerivAt_log ht0).continuousAt.div
        continuousAt_id ht0)).continuousWithinAt
    have hint_bd : IntervalIntegrable (fun t : ℝ ↦ E * (Real.log t / t)) volume 2 x := by
      rw [intervalIntegrable_iff_integrableOn_Icc_of_le hx]
      exact hcon_bd.integrableOn_Icc
    have hpt : ∀ t ∈ Set.Icc (2 : ℝ) x, |R t / t ^ 2| ≤ E * (Real.log t / t) := by
      intro t ht
      have ht_pos : 0 < t := by linarith [ht.1]
      rw [abs_div, abs_of_pos (sq_pos_of_pos ht_pos)]
      calc |R t| / t ^ 2
          ≤ (E * t * Real.log t) / t ^ 2 :=
            div_le_div_of_nonneg_right (hS_err t ht.1) (by positivity)
        _ = E * (Real.log t / t) := by field_simp [ht_pos.ne']
    have hmono := intervalIntegral.integral_mono_on hx hR_int.abs hint_bd hpt
    have hderiv : ∀ t ∈ Set.uIcc (2 : ℝ) x,
        HasDerivAt (fun u : ℝ ↦ E * ((Real.log u) ^ 2 / 2)) (E * (Real.log t / t)) t := by
      intro t ht
      rw [Set.uIcc_of_le hx] at ht
      have ht0 : t ≠ 0 := (by linarith [ht.1] : (0 : ℝ) < t).ne'
      have hd := (((Real.hasDerivAt_log ht0).pow 2).div_const 2).const_mul E
      convert hd using 1
      field_simp [ht0]
      ring
    have hint_eq := intervalIntegral.integral_eq_sub_of_hasDerivAt hderiv hint_bd
    have h1 := (intervalIntegral.abs_integral_le_integral_abs hx).trans hmono
    rw [hint_eq] at h1
    have hlog2_sq_nn : 0 ≤ (Real.log 2) ^ 2 / 2 := by positivity
    calc |∫ t in (2 : ℝ)..x, R t / t ^ 2|
        ≤ E * ((Real.log x) ^ 2 / 2) - E * ((Real.log 2) ^ 2 / 2) := h1
      _ ≤ E * ((Real.log x) ^ 2 / 2) := by linarith [mul_nonneg hE.le hlog2_sq_nn]
      _ = (E / 2) * (Real.log x) ^ 2 := by ring
  change |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℝ)) - 6 / Real.pi ^ 2 * x| ≤
    C * (Real.log x) ^ 2
  rw [h_diff_eq]
  have htri1 := abs_add_le (K₀ + R x / x) (∫ t in (2 : ℝ)..x, R t / t ^ 2)
  have htri2 := abs_add_le K₀ (R x / x)
  have hlogx_sq_nn : 0 ≤ (Real.log x) ^ 2 := sq_nonneg _
  calc |K₀ + R x / x + ∫ t in (2 : ℝ)..x, R t / t ^ 2|
      ≤ |K₀| + |R x / x| + |∫ t in (2 : ℝ)..x, R t / t ^ 2| := by linarith
    _ ≤ (|K₀| / (Real.log 2) ^ 2 + E / Real.log 2 + E / 2) * (Real.log x) ^ 2 := by linarith
    _ ≤ C * (Real.log x) ^ 2 := by
        dsimp [C]
        nlinarith

/-- Unconditional iterated-logarithm error bound for $\sum_{1 \le n \le x} \varphi(n) / n$:
there exists `C > 0` such that
`|∑_{1 ≤ n ≤ x} φ(n) / n - (6 / π ^ 2) * x| ≤ C * x / (iterLog 3 x * iterLog 2 x * log x)`
for all `x ≥ iterExp 4 1`. -/
theorem exists_abs_sum_div_totient_sub_iterLog_le :
    ∃ C > 0, ∀ x : ℝ, Real.iterExp 4 1 ≤ x →
      |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.totient : ℝ) / (n : ℝ)) - 6 / Real.pi ^ 2 * x| ≤
        C * x / (Real.iterLog 3 x * Real.iterLog 2 x * Real.log x) := by
  obtain ⟨E₀, hE₀, hS_err⟩ := exists_abs_sum_totient_sub_le_mul_log
  have hdec := Real.tendsto_pow_log_div_rpow_atTop 4 zero_lt_one
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hdec.eventually (gt_mem_nhds zero_lt_one))
  let x₀ : ℝ := max (Real.iterExp 4 1) X₁
  let M : ℝ := max 1 ((Real.log x₀) ^ 4)
  have hM_ge1 : 1 ≤ M := le_max_left _ _
  have hM_nn : 0 ≤ M := zero_le_one.trans hM_ge1
  let E : ℝ := E₀ * M
  have hE : 0 ≤ E := mul_nonneg hE₀.le hM_nn
  have ha3 : Real.iterExp 3 1 < Real.iterExp 4 1 := iterExp_three_one_lt_four_one_local
  have hf_bd : ∀ t : ℝ, Real.iterExp 4 1 ≤ t →
      |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (n.totient : ℝ)) -
          (3 / Real.pi ^ 2) * t ^ 2 / (Real.iterLog 3 t) ^ 0| ≤
        E * t ^ 2 / ((Real.iterLog 3 t) ^ (0 + 1) * Real.iterLog 2 t * Real.log t) := by
    intro t ht
    have ht2 : 2 ≤ t := two_lt_iterExp_four_one.le.trans ht
    have ht_pos : 0 < t := by linarith
    have ht1 : 1 ≤ t := by linarith
    have hl1 : 1 ≤ Real.log t := Real.one_le_log_of_iterExp_one_le (by omega) ht
    have hl2 : 1 ≤ Real.iterLog 2 t := Real.one_le_iterLog_of_iterExp_one_le (j := 2) (by omega) ht
    have hl3 : 1 ≤ Real.iterLog 3 t := Real.one_le_iterLog_of_iterExp_one_le (j := 3) (by omega) ht
    have hexp1_lt : Real.exp 1 < t := by
      have h14 : Real.iterExp 1 1 < Real.iterExp 4 1 := by
        rw [show (4 : ℕ) = 1 + 3 by rfl, Real.iterExp_add]
        exact Real.iterExp_strictMono 1 (Real.lt_iterExp_self (m := 3) (by omega) 1)
      rw [Real.iterExp_succ, Real.iterExp_zero] at h14
      exact h14.trans_le ht
    have hl2_le : Real.iterLog 2 t ≤ Real.log t := Real.iterLog_two_le_log (by linarith)
    have hl3_le : Real.iterLog 3 t ≤ Real.log t := Real.iterLog_three_le_log hexp1_lt
    have hpow_le_t : (Real.log t) ^ 4 ≤ M * t := by
      by_cases hle : t ≤ x₀
      · have hlog_mono : Real.log t ≤ Real.log x₀ := Real.log_le_log ht_pos hle
        have hpow_mono : (Real.log t) ^ 4 ≤ (Real.log x₀) ^ 4 :=
          pow_le_pow_left₀ (by linarith) hlog_mono 4
        exact hpow_mono.trans ((le_max_right _ _).trans (le_mul_of_one_le_right hM_nn ht1))
      · have hX : X₁ ≤ t := (le_max_right _ _).trans (not_le.mp hle).le
        have hlt := hX₁ t hX
        rw [Real.rpow_one] at hlt
        have hpow_lt : (Real.log t) ^ 4 < t := (div_lt_one ht_pos).mp hlt
        exact hpow_lt.le.trans (le_mul_of_one_le_left ht_pos.le hM_ge1)
    have hprod_le : Real.iterLog 3 t * Real.iterLog 2 t * (Real.log t) ^ 2 ≤ M * t := by
      have hmul : Real.iterLog 3 t * Real.iterLog 2 t ≤ Real.log t * Real.log t :=
        mul_le_mul hl3_le hl2_le (by linarith) (by linarith)
      have hmul2 : Real.iterLog 3 t * Real.iterLog 2 t * (Real.log t) ^ 2 ≤
          Real.log t * Real.log t * (Real.log t) ^ 2 :=
        mul_le_mul_of_nonneg_right hmul (sq_nonneg _)
      have hpow4 : Real.log t * Real.log t * (Real.log t) ^ 2 = (Real.log t) ^ 4 := by ring
      linarith
    have hden_pos : 0 < Real.iterLog 3 t * Real.iterLog 2 t * Real.log t := by positivity
    have hlog_bound : E₀ * t * Real.log t ≤
        E * t ^ 2 / (Real.iterLog 3 t * Real.iterLog 2 t * Real.log t) := by
      rw [le_div_iff₀ hden_pos]
      calc E₀ * t * Real.log t * (Real.iterLog 3 t * Real.iterLog 2 t * Real.log t)
          = E₀ * t * (Real.iterLog 3 t * Real.iterLog 2 t * (Real.log t) ^ 2) := by ring
        _ ≤ E₀ * t * (M * t) := by gcongr
        _ = E * t ^ 2 := by dsimp [E]; ring
    simpa only [pow_zero, div_one, zero_add, pow_one] using (hS_err t ht2).trans hlog_bound
  obtain ⟨C, hC, hbd⟩ := Real.exists_abs_sum_div_sub_abel_iterLog_le
    (fun n ↦ (n.totient : ℝ)) (by simp) (k := 0) (α := 3 / Real.pi ^ 2)
    (a := Real.iterExp 4 1) ha3 hE hf_bd
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have h1 := hbd x (max_le hx hx)
  have hpi_eq : 2 * (3 / Real.pi ^ 2) * x / (Real.iterLog 3 x) ^ 0 = 6 / Real.pi ^ 2 * x := by
    simp only [pow_zero, div_one]
    ring
  simpa only [hpi_eq, zero_add, pow_one] using h1

/-- Unconditional `k = 0` counting upper bound: for `c > 0`, there exists `C > 0` such that for
all `x ≥ Real.iterExp 4 1`,
`#\{1 ≤ n ≤ x : c * n ≤ φ(n)\} ≤ (6 / π ^ 2) * (x / c) +`
`C * (x / (c * iterLog 3 x * iterLog 2 x * log x))`. -/
theorem exists_card_filter_totient_ge_le_abel_zero {c : ℝ} (hc : 0 < c) :
    ∃ C > 0, ∀ x : ℝ, Real.iterExp 4 1 ≤ x →
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ c * (n : ℝ) ≤ (n.totient : ℝ))).card : ℝ) ≤
        6 / Real.pi ^ 2 * (x / c) +
          C * (x / (c * Real.iterLog 3 x * Real.iterLog 2 x * Real.log x)) := by
  obtain ⟨C, hC, hbd⟩ := exists_abs_sum_div_totient_sub_iterLog_le
  refine ⟨C, hC, fun x hx ↦ ?_⟩
  have hcard_le :
      (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ c * (n : ℝ) ≤ (n.totient : ℝ))).card : ℝ) ≤
        (1 / c) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.totient : ℝ) / (n : ℝ) := by
    have hsum1 :
        (((Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ c * (n : ℝ) ≤ (n.totient : ℝ))).card : ℝ) =
          ∑ _n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ c * (n : ℝ) ≤ (n.totient : ℝ)),
            (1 : ℝ) := by
      simp
    have hsum2 :
        (∑ _n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ c * (n : ℝ) ≤ (n.totient : ℝ)), (1 : ℝ)) ≤
          ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ c * (n : ℝ) ≤ (n.totient : ℝ)),
            (1 / c) * ((n.totient : ℝ) / (n : ℝ)) := by
      refine Finset.sum_le_sum fun n hn ↦ ?_
      rcases Finset.mem_filter.mp hn with ⟨hn_icc, hge⟩
      have hn_pos : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (Finset.mem_Icc.mp hn_icc).1
      have hcn_pos : 0 < c * (n : ℝ) := mul_pos hc hn_pos
      calc (1 : ℝ) = (c * (n : ℝ)) / (c * (n : ℝ)) := (div_self hcn_pos.ne').symm
        _ ≤ (n.totient : ℝ) / (c * (n : ℝ)) := div_le_div_of_nonneg_right hge hcn_pos.le
        _ = (1 / c) * ((n.totient : ℝ) / (n : ℝ)) := by ring
    have hsum3 :
        ∑ n ∈ (Finset.Icc 1 ⌊x⌋₊).filter (fun n : ℕ ↦ c * (n : ℝ) ≤ (n.totient : ℝ)),
            (1 / c) * ((n.totient : ℝ) / (n : ℝ)) ≤
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (1 / c) * ((n.totient : ℝ) / (n : ℝ)) :=
      Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _) fun _ _ _ ↦ by positivity
    rw [hsum1]
    exact (hsum2.trans hsum3).trans_eq (Finset.mul_sum _ _ _).symm
  have hsum_ub : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.totient : ℝ) / (n : ℝ) ≤
      6 / Real.pi ^ 2 * x + C * x / (Real.iterLog 3 x * Real.iterLog 2 x * Real.log x) := by
    linarith [(abs_le.mp (hbd x hx)).2]
  have hmul : (1 / c) * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, (n.totient : ℝ) / (n : ℝ) ≤
      (1 / c) * (6 / Real.pi ^ 2 * x +
        C * x / (Real.iterLog 3 x * Real.iterLog 2 x * Real.log x)) :=
    mul_le_mul_of_nonneg_left hsum_ub (by positivity)
  have hrhs : (1 / c) * (6 / Real.pi ^ 2 * x +
        C * x / (Real.iterLog 3 x * Real.iterLog 2 x * Real.log x)) =
      6 / Real.pi ^ 2 * (x / c) +
        C * (x / (c * Real.iterLog 3 x * Real.iterLog 2 x * Real.log x)) := by
    ring
  exact hcard_le.trans (hmul.trans_eq hrhs)

end AbelZeroCase

open Real

section GeneralKAbelAndErratum

private lemma iterLog_four_domain_bounds {x : ℝ} (hx : iterExp 4 1 ≤ x) :
    iterExp 3 1 < x ∧ 0 < x ∧ 1 ≤ x ∧ 1 ≤ Real.log x ∧ 1 ≤ iterLog 2 x ∧ 1 ≤ iterLog 3 x ∧
      iterLog 3 x ≤ Real.log x := by
  have h34 : iterExp 3 1 < iterExp 4 1 := by
    rw [show (4 : ℕ) = 3 + 1 by rfl, iterExp_add]
    exact iterExp_strictMono 3 (lt_iterExp_self (m := 1) le_rfl 1)
  have h14 : iterExp 1 1 < iterExp 4 1 := by
    rw [show (4 : ℕ) = 1 + 3 by rfl, iterExp_add]
    exact iterExp_strictMono 1 (lt_iterExp_self (m := 3) (by omega) 1)
  have hexp1_lt : Real.exp 1 < x := by
    rw [iterExp_succ, iterExp_zero] at h14
    exact h14.trans_le hx
  exact ⟨h34.trans_le hx, (iterExp_pos (by omega) 1).trans_le hx,
    (le_iterExp_self 4 1).trans hx,
    one_le_log_of_iterExp_one_le (by omega) hx,
    one_le_iterLog_of_iterExp_one_le (j := 2) (by omega) hx,
    one_le_iterLog_of_iterExp_one_le (j := 3) (by omega) hx,
    iterLog_three_le_log hexp1_lt⟩

private lemma abel_iterLog_decomp (f : ℕ → ℝ) (hf0 : f 0 = 0) (k : ℕ) (α : ℝ)
    {a x : ℝ} (ha4 : iterExp 4 1 ≤ a) (hax : a ≤ x) :
    let S : ℝ → ℝ := fun t ↦ ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n
    let R : ℝ → ℝ := fun t ↦ S t - α * t ^ 2 / (iterLog 3 t) ^ k
    IntervalIntegrable (fun t : ℝ ↦ R t / t ^ 2) volume a x ∧
      (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℝ)) - 2 * α * x / (iterLog 3 x) ^ k =
        ((∑ n ∈ Finset.Icc 1 ⌊a⌋₊, f n / (n : ℝ)) - S a / a) +
          (R x / x) +
          (α * ((∫ t in a..x, 1 / (iterLog 3 t) ^ k) - x / (iterLog 3 x) ^ k)) +
          (∫ t in a..x, R t / t ^ 2) := by
  intro S R
  obtain ⟨ha3, ha_pos, _, _, _, _, _⟩ := iterLog_four_domain_bounds ha4
  have ha0 : iterExp 3 0 < a := (iterExp_strictMono 3 zero_lt_one).trans ha3
  have hx_pos : 0 < x := ha_pos.trans_le hax
  have hsplit_sum : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℝ) =
      (∑ n ∈ Finset.Icc 1 ⌊a⌋₊, f n / (n : ℝ)) + ∑ n ∈ Finset.Ioc ⌊a⌋₊ ⌊x⌋₊, f n / (n : ℝ) := by
    have hdisj : Disjoint (Finset.Icc 1 ⌊a⌋₊) (Finset.Ioc ⌊a⌋₊ ⌊x⌋₊) :=
      Finset.disjoint_left.mpr fun n h1 h2 ↦
        by linarith [(Finset.mem_Icc.mp h1).2, (Finset.mem_Ioc.mp h2).1]
    have hunion : Finset.Icc 1 ⌊x⌋₊ = Finset.Icc 1 ⌊a⌋₊ ∪ Finset.Ioc ⌊a⌋₊ ⌊x⌋₊ := by
      have hfloor := Nat.floor_mono hax
      ext n
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_Ioc]
      omega
    rw [hunion, Finset.sum_union hdisj]
  have habel := sum_Ioc_div_eq_abel f hf0 ha_pos hax
  have hS_int : IntervalIntegrable (fun t : ℝ ↦ S t / t ^ 2) volume a x := by
    have hcon_g : ContinuousOn (fun t : ℝ ↦ 1 / t ^ 2) (Set.Icc a x) := fun t ht ↦
      (continuousAt_const.div (continuousAt_id.pow 2)
        (pow_ne_zero 2 (ha_pos.trans_le ht.1).ne')).continuousWithinAt
    have hint_on := integrableOn_mul_sum_Icc (m := 1) f ha_pos.le hcon_g.integrableOn_Icc
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hax]
    refine hint_on.congr_fun (fun t _ ↦ ?_) measurableSet_Icc
    dsimp [S]
    ring
  have hM_int : IntervalIntegrable (fun t : ℝ ↦ α / (iterLog 3 t) ^ k) volume a x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hax]
    have h1 := ((intervalIntegrable_iff_integrableOn_Icc_of_le hax).mp
      ((intervalIntegrable_inv_iterLog_three_pow k ha0 hax).const_mul α))
    refine h1.congr_fun (fun t _ ↦ ?_) measurableSet_Icc
    dsimp only
    ring
  have hR_int : IntervalIntegrable (fun t : ℝ ↦ R t / t ^ 2) volume a x := by
    rw [intervalIntegrable_iff_integrableOn_Icc_of_le hax]
    have h1 : IntegrableOn (fun t : ℝ ↦ S t / t ^ 2 - α / (iterLog 3 t) ^ k) (Set.Icc a x) :=
      ((intervalIntegrable_iff_integrableOn_Icc_of_le hax).mp hS_int).sub
        ((intervalIntegrable_iff_integrableOn_Icc_of_le hax).mp hM_int)
    refine h1.congr_fun (fun t ht ↦ ?_) measurableSet_Icc
    have ht0 : t ≠ 0 := (ha_pos.trans_le ht.1).ne'
    dsimp [R, S]
    field_simp [ht0]
  have h_int_split : (∫ t in a..x, S t / t ^ 2) =
      α * (∫ t in a..x, 1 / (iterLog 3 t) ^ k) + (∫ t in a..x, R t / t ^ 2) := by
    have heq : (∫ t in a..x, S t / t ^ 2) =
        ∫ t in a..x, (α / (iterLog 3 t) ^ k + R t / t ^ 2) := by
      refine intervalIntegral.integral_congr fun t ht ↦ ?_
      rw [Set.uIcc_of_le hax] at ht
      have ht0 : t ≠ 0 := (ha_pos.trans_le ht.1).ne'
      dsimp [R, S]
      field_simp [ht0]
      ring
    rw [heq, intervalIntegral.integral_add hM_int hR_int]
    congr 1
    rw [← intervalIntegral.integral_const_mul]
    refine intervalIntegral.integral_congr fun t _ ↦ ?_
    ring
  refine ⟨hR_int, ?_⟩
  have hSx : S x / x = α * x / (iterLog 3 x) ^ k + R x / x := by
    dsimp [R, S]
    field_simp [hx_pos.ne']
    ring
  rw [hsplit_sum, habel]
  change ((∑ n ∈ Finset.Icc 1 ⌊a⌋₊, f n / (n : ℝ)) +
      (S x / x - S a / a + ∫ t in a..x, S t / t ^ 2)) - 2 * α * x / (iterLog 3 x) ^ k = _
  rw [hSx, h_int_split]
  ring

/-- General-`k` Abel transfer under a `(1 + o(1))` partial-sum asymptotic:
if `∑_{1 ≤ n ≤ t} f(n) - α * t ^ 2 / (iterLog 3 t) ^ k = o(t ^ 2 / (iterLog 3 t) ^ k)`,
then `∑_{1 ≤ n ≤ x} f(n) / n - 2 * α * x / (iterLog 3 x) ^ k = o(x / (iterLog 3 x) ^ k)`. -/
theorem isLittleO_sum_div_sub_of_isLittleO_iterLog (f : ℕ → ℝ) (hf0 : f 0 = 0)
    (k : ℕ) (α : ℝ)
    (hf : (fun t : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n) - α * t ^ 2 / (iterLog 3 t) ^ k)
      =o[Filter.atTop] (fun t : ℝ ↦ t ^ 2 / (iterLog 3 t) ^ k)) :
    (fun x : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℝ)) - 2 * α * x / (iterLog 3 x) ^ k)
      =o[Filter.atTop] (fun x : ℝ ↦ x / (iterLog 3 x) ^ k) := by
  rw [Asymptotics.isLittleO_iff] at hf ⊢
  intro ε hε
  obtain ⟨a₁, ha₁⟩ := eventually_atTop.mp (hf (by positivity : (0 : ℝ) < ε / 8))
  let a : ℝ := max a₁ (iterExp 4 1)
  have ha4 : iterExp 4 1 ≤ a := le_max_right _ _
  have ha3 : iterExp 3 1 < a := (iterLog_four_domain_bounds ha4).1
  have ha_pos : 0 < a := (iterLog_four_domain_bounds ha4).2.1
  have ha0 : iterExp 3 0 < a := (iterExp_strictMono 3 zero_lt_one).trans ha3
  obtain ⟨C_ibp, hC_ibp, hibp⟩ := exists_abs_integral_inv_iterLog_three_pow_sub_le k ha3
  let S : ℝ → ℝ := fun t ↦ ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n
  let R : ℝ → ℝ := fun t ↦ S t - α * t ^ 2 / (iterLog 3 t) ^ k
  let K₀ : ℝ := (∑ n ∈ Finset.Icc 1 ⌊a⌋₊, f n / (n : ℝ)) - S a / a
  have hK0_bd_pos : 0 < (ε / 4) / (|K₀| + 1) := by positivity
  obtain ⟨X_log, hX_log⟩ := eventually_atTop.mp
    ((tendsto_pow_log_div_rpow_atTop k zero_lt_one).eventually (gt_mem_nhds hK0_bd_pos))
  let L_req : ℝ := max 1 (max C_ibp (4 * (|α| + 1) * C_ibp / ε))
  obtain ⟨X_1, hX_1⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually (eventually_gt_atTop L_req))
  let X₀ : ℝ := max a (max X_log X_1)
  refine eventually_atTop.mpr ⟨X₀, fun x hx ↦ ?_⟩
  have hax : a ≤ x := (le_max_left _ _).trans hx
  have hx4 : iterExp 4 1 ≤ x := ha4.trans hax
  obtain ⟨_, hx_pos, hx1, hl1x, hl2x, hl3x, hl3_le_log⟩ := iterLog_four_domain_bounds hx4
  have hR_bound : ∀ t : ℝ, a ≤ t → |R t| ≤ (ε / 8) * (t ^ 2 / (iterLog 3 t) ^ k) := by
    intro t ht
    have ht4 : iterExp 4 1 ≤ t := ha4.trans ht
    have htl3 : 1 ≤ iterLog 3 t := (iterLog_four_domain_bounds ht4).2.2.2.2.2.1
    have hmain_nn : 0 ≤ t ^ 2 / (iterLog 3 t) ^ k := by positivity
    have ha_t := ha₁ t ((le_max_left _ _).trans ht)
    have hnorm : ‖t ^ 2 / (iterLog 3 t) ^ k‖ = t ^ 2 / (iterLog 3 t) ^ k := by
      rw [Real.norm_eq_abs, abs_of_nonneg hmain_nn]
    rw [Real.norm_eq_abs, hnorm] at ha_t
    exact ha_t
  obtain ⟨hR_int, h_diff_eq⟩ := abel_iterLog_decomp f hf0 k α ha4 hax
  have hterm_pos : 0 < x / (iterLog 3 x) ^ k := by positivity
  have hK0_bd : |K₀| ≤ (ε / 4) * (x / (iterLog 3 x) ^ k) := by
    have hX := hX_log x ((le_max_left _ _).trans ((le_max_right _ _).trans hx))
    rw [Real.rpow_one] at hX
    have hpow_le : (iterLog 3 x) ^ k ≤ (Real.log x) ^ k :=
      pow_le_pow_left₀ (by linarith) hl3_le_log k
    have hdiv_lt : (iterLog 3 x) ^ k / x < (ε / 4) / (|K₀| + 1) :=
      (div_le_div_of_nonneg_right hpow_le hx_pos.le).trans_lt hX
    have hmul_le : |K₀| * ((iterLog 3 x) ^ k / x) ≤ (|K₀| + 1) * ((ε / 4) / (|K₀| + 1)) := by
      have h1 : |K₀| ≤ |K₀| + 1 := le_add_of_nonneg_right zero_le_one
      have h2 : 0 ≤ (iterLog 3 x) ^ k / x := by positivity
      exact mul_le_mul h1 hdiv_lt.le h2 (by positivity)
    have hcancel : (|K₀| + 1) * ((ε / 4) / (|K₀| + 1)) = ε / 4 := by
      have hne : |K₀| + 1 ≠ 0 := by positivity
      field_simp [hne]
    rw [hcancel] at hmul_le
    have hl3_pow_pos : 0 < (iterLog 3 x) ^ k := by positivity
    calc |K₀| = (|K₀| * ((iterLog 3 x) ^ k / x)) * (x / (iterLog 3 x) ^ k) := by
          field_simp [hx_pos.ne', hl3_pow_pos.ne']
      _ ≤ (ε / 4) * (x / (iterLog 3 x) ^ k) := mul_le_mul_of_nonneg_right hmul_le hterm_pos.le
  have hRx_bd : |R x / x| ≤ (ε / 8) * (x / (iterLog 3 x) ^ k) := by
    rw [abs_div, abs_of_pos hx_pos]
    calc |R x| / x
        ≤ ((ε / 8) * (x ^ 2 / (iterLog 3 x) ^ k)) / x :=
          div_le_div_of_nonneg_right (hR_bound x hax) hx_pos.le
      _ = (ε / 8) * (x / (iterLog 3 x) ^ k) := by
          field_simp [hx_pos.ne']
  have hibp_x := hibp x (max_le hax hx4)
  have hlog_gt : L_req < Real.log x :=
    hX_1 x ((le_max_right _ _).trans ((le_max_right _ _).trans hx))
  have hprod_ge : 1 ≤ iterLog 3 x * iterLog 2 x := by nlinarith
  have hden_ge : Real.log x ≤ iterLog 3 x * iterLog 2 x * Real.log x := by
    calc Real.log x = 1 * Real.log x := (one_mul _).symm
      _ ≤ (iterLog 3 x * iterLog 2 x) * Real.log x := by gcongr
  have hpow_eq : C_ibp * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) =
      (C_ibp / (iterLog 3 x * iterLog 2 x * Real.log x)) * (x / (iterLog 3 x) ^ k) := by
    rw [pow_succ]; ring
  have hibp_bd :
      |α * ((∫ t in a..x, 1 / (iterLog 3 t) ^ k) - x / (iterLog 3 x) ^ k)| ≤
        (ε / 4) * (x / (iterLog 3 x) ^ k) := by
    have h1 : 4 * (|α| + 1) * C_ibp / ε < Real.log x :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans_lt hlog_gt
    have h2 : |α| * C_ibp / Real.log x ≤ ε / 4 := by
      rw [div_le_iff₀ (by linarith)]
      have hmul : (ε / 4) * (4 * (|α| + 1) * C_ibp / ε) ≤ (ε / 4) * Real.log x :=
        mul_le_mul_of_nonneg_left h1.le (by positivity)
      have heq : (ε / 4) * (4 * (|α| + 1) * C_ibp / ε) = (|α| + 1) * C_ibp := by
        field_simp [hε.ne']
      rw [heq] at hmul
      nlinarith [hC_ibp]
    rw [abs_mul]
    calc |α| * |(∫ t in a..x, 1 / (iterLog 3 t) ^ k) - x / (iterLog 3 x) ^ k|
        ≤ |α| * (C_ibp * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x)) :=
          mul_le_mul_of_nonneg_left hibp_x (abs_nonneg α)
      _ = (|α| * C_ibp / (iterLog 3 x * iterLog 2 x * Real.log x)) * (x / (iterLog 3 x) ^ k) := by
          rw [hpow_eq]; ring
      _ ≤ (|α| * C_ibp / Real.log x) * (x / (iterLog 3 x) ^ k) := by
          gcongr
      _ ≤ (ε / 4) * (x / (iterLog 3 x) ^ k) := mul_le_mul_of_nonneg_right h2 hterm_pos.le
  have hRint_bd : |∫ t in a..x, R t / t ^ 2| ≤ (ε / 4) * (x / (iterLog 3 x) ^ k) := by
    have hint_inv : IntervalIntegrable (fun t : ℝ ↦ (ε / 8) * (1 / (iterLog 3 t) ^ k))
        volume a x :=
      (intervalIntegrable_inv_iterLog_three_pow k ha0 hax).const_mul (ε / 8)
    have hpt : ∀ t ∈ Set.Icc a x,
        |R t / t ^ 2| ≤ (ε / 8) * (1 / (iterLog 3 t) ^ k) := by
      intro t ht
      have ht_pos : 0 < t := ha_pos.trans_le ht.1
      rw [abs_div, abs_of_pos (sq_pos_of_pos ht_pos)]
      calc |R t| / t ^ 2
          ≤ ((ε / 8) * (t ^ 2 / (iterLog 3 t) ^ k)) / t ^ 2 :=
            div_le_div_of_nonneg_right (hR_bound t ht.1) (sq_nonneg t)
        _ = (ε / 8) * (1 / (iterLog 3 t) ^ k) := by field_simp [ht_pos.ne']
    have hmono := intervalIntegral.integral_mono_on hax hR_int.abs hint_inv hpt
    rw [intervalIntegral.integral_const_mul] at hmono
    have h1 := (intervalIntegral.abs_integral_le_integral_abs hax).trans hmono
    have hCibp_le_log : C_ibp ≤ Real.log x :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans hlog_gt.le
    have hibp_int_ub : ∫ t in a..x, 1 / (iterLog 3 t) ^ k ≤ 2 * (x / (iterLog 3 x) ^ k) := by
      have hub1 : ∫ t in a..x, 1 / (iterLog 3 t) ^ k ≤
          x / (iterLog 3 x) ^ k +
            C_ibp * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by
        linarith [(abs_le.mp hibp_x).2]
      have hfrac_le : C_ibp / (iterLog 3 x * iterLog 2 x * Real.log x) ≤ 1 := by
        rw [div_le_one (by positivity)]
        exact hCibp_le_log.trans hden_ge
      calc ∫ t in a..x, 1 / (iterLog 3 t) ^ k
          ≤ x / (iterLog 3 x) ^ k +
              (C_ibp / (iterLog 3 x * iterLog 2 x * Real.log x)) * (x / (iterLog 3 x) ^ k) := by
              linarith [hpow_eq]
        _ ≤ x / (iterLog 3 x) ^ k + 1 * (x / (iterLog 3 x) ^ k) := by gcongr
        _ = 2 * (x / (iterLog 3 x) ^ k) := by ring
    calc |∫ t in a..x, R t / t ^ 2|
        ≤ (ε / 8) * ∫ t in a..x, 1 / (iterLog 3 t) ^ k := h1
      _ ≤ (ε / 8) * (2 * (x / (iterLog 3 x) ^ k)) :=
          mul_le_mul_of_nonneg_left hibp_int_ub (by positivity)
      _ = (ε / 4) * (x / (iterLog 3 x) ^ k) := by ring
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_pos hterm_pos, h_diff_eq]
  have htri1 := abs_add_le
    (K₀ + R x / x + α * ((∫ t in a..x, 1 / (iterLog 3 t) ^ k) - x / (iterLog 3 x) ^ k))
    (∫ t in a..x, R t / t ^ 2)
  have htri2 := abs_add_le
    (K₀ + R x / x)
    (α * ((∫ t in a..x, 1 / (iterLog 3 t) ^ k) - x / (iterLog 3 x) ^ k))
  have htri3 := abs_add_le K₀ (R x / x)
  calc |K₀ + R x / x + α * ((∫ t in a..x, 1 / (iterLog 3 t) ^ k) - x / (iterLog 3 x) ^ k) +
          ∫ t in a..x, R t / t ^ 2|
      ≤ |K₀| + |R x / x| +
          |α * ((∫ t in a..x, 1 / (iterLog 3 t) ^ k) - x / (iterLog 3 x) ^ k)| +
          |∫ t in a..x, R t / t ^ 2| := by linarith
    _ ≤ (ε / 4) * (x / (iterLog 3 x) ^ k) + (ε / 8) * (x / (iterLog 3 x) ^ k) +
          (ε / 4) * (x / (iterLog 3 x) ^ k) + (ε / 4) * (x / (iterLog 3 x) ^ k) := by linarith
    _ = (7 / 8) * (ε * (x / (iterLog 3 x) ^ k)) := by ring
    _ ≤ 1 * (ε * (x / (iterLog 3 x) ^ k)) :=
        mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hε.le hterm_pos.le)
    _ = ε * (x / (iterLog 3 x) ^ k) := one_mul _

private noncomputable def stepDiff (m N₀ : ℕ) (n : ℕ) : ℝ :=
  if n = 0 then 0
  else (if n < N₀ then 0 else (n : ℝ) ^ 2 / (iterLog 3 n) ^ m) -
    (if n - 1 < N₀ then 0 else ((n - 1 : ℕ) : ℝ) ^ 2 / (iterLog 3 (n - 1 : ℕ)) ^ m)

private lemma hasDerivAt_stepDiff_model (m : ℕ) {t : ℝ} (ht : iterExp 3 0 < t) :
    HasDerivAt (fun u : ℝ ↦ u ^ 2 / (iterLog 3 u) ^ m)
      (2 * t / (iterLog 3 t) ^ m -
        (m : ℝ) * t / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (m + 1))) t := by
  have ht0 : t ≠ 0 := (iterLog_pos_of_iterExp_zero_lt (j := 0) (k := 3) (by omega) ht).ne'
  have hl1 : Real.log t ≠ 0 :=
    (iterLog_pos_of_iterExp_zero_lt (j := 1) (k := 3) (by omega) ht).ne'
  have hl2 : iterLog 2 t ≠ 0 :=
    (iterLog_pos_of_iterExp_zero_lt (j := 2) (k := 3) (by omega) ht).ne'
  have hl3 : iterLog 3 t ≠ 0 :=
    (iterLog_pos_of_iterExp_zero_lt (j := 3) (k := 3) (by omega) ht).ne'
  have hmul := (hasDerivAt_pow 2 t).mul (hasDerivAt_inv_iterLog_three_pow (k := m) ht)
  have hG_eq : (fun u : ℝ ↦ u ^ 2 / (iterLog 3 u) ^ m) =ᶠ[𝓝 t]
      ((fun u : ℝ ↦ u ^ 2) * fun u : ℝ ↦ 1 / (iterLog 3 u) ^ m) :=
    Eventually.of_forall fun u ↦ div_eq_mul_one_div (u ^ 2) ((iterLog 3 u) ^ m)
  refine (hmul.congr_of_eventuallyEq hG_eq).congr_deriv ?_
  field_simp [ht0, hl1, hl2, hl3]
  ring

private lemma stepDiff_nonneg (m N₀ : ℕ)
    (hN₀ : max ⌈iterExp 4 1⌉₊ (⌈Real.exp (m : ℝ)⌉₊ + 2) ≤ N₀) (n : ℕ) :
    0 ≤ stepDiff m N₀ n := by
  let G : ℝ → ℝ := fun t ↦ t ^ 2 / (iterLog 3 t) ^ m
  let G' : ℝ → ℝ := fun t ↦
    2 * t / (iterLog 3 t) ^ m -
      (m : ℝ) * t / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (m + 1))
  let gNat : ℕ → ℝ := fun k ↦ if k < N₀ then 0 else G (k : ℝ)
  have hN0_ge4 : iterExp 4 1 ≤ (N₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hN₀)
  have h30_lt_41 : iterExp 3 0 < iterExp 4 1 :=
    (iterExp_strictMono 3 zero_lt_one).trans (iterLog_four_domain_bounds le_rfl).1
  change 0 ≤ if n = 0 then 0 else gNat n - gNat (n - 1)
  rcases eq_or_ne n 0 with rfl | hn0
  · simp
  · simp only [hn0, ↓reduceIte]
    by_cases hlt : n < N₀
    · have hlt1 : n - 1 < N₀ := by omega
      simp [gNat, hlt, hlt1]
    · have hge : N₀ ≤ n := not_lt.mp hlt
      rcases eq_or_lt_of_le hge with rfl | hN0_lt
      · have hlt1 : N₀ - 1 < N₀ := by omega
        have hnot : ¬ N₀ < N₀ := lt_irrefl N₀
        simp only [gNat, hlt1, ↓reduceIte, hnot, sub_zero]
        have hl3 : 1 ≤ iterLog 3 (N₀ : ℝ) := (iterLog_four_domain_bounds hN0_ge4).2.2.2.2.2.1
        have hl3_pos : 0 < iterLog 3 (N₀ : ℝ) := by linarith
        exact div_nonneg (sq_nonneg _) (pow_nonneg hl3_pos.le _)
      · have hm_ge : N₀ ≤ n - 1 := by omega
        have hnot1 : ¬ n < N₀ := by omega
        have hnot2 : ¬ n - 1 < N₀ := by omega
        simp only [gNat, hnot1, ↓reduceIte, hnot2]
        have hm_ge4 : iterExp 4 1 ≤ ((n - 1 : ℕ) : ℝ) := hN0_ge4.trans (by exact_mod_cast hm_ge)
        have hm_lt_n : ((n - 1 : ℕ) : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : n - 1 < n)
        have hcont : ContinuousOn G (Set.Icc ((n - 1 : ℕ) : ℝ) (n : ℝ)) := fun t ht ↦
          (hasDerivAt_stepDiff_model m
            (h30_lt_41.trans_le (hm_ge4.trans ht.1))).continuousAt.continuousWithinAt
        have hdiff : ∀ t ∈ Set.Ioo ((n - 1 : ℕ) : ℝ) (n : ℝ), HasDerivAt G (G' t) t :=
          fun t ht ↦ hasDerivAt_stepDiff_model m (h30_lt_41.trans_le (hm_ge4.trans ht.1.le))
        obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope G G' hm_lt_n hcont hdiff
        have hc4 : iterExp 4 1 ≤ c := hm_ge4.trans hc_mem.1.le
        obtain ⟨_, hc_pos, _, hl1c, hl2c, hl3c, _⟩ := iterLog_four_domain_bounds hc4
        have h_exp_lt : Real.exp (m : ℝ) < ((n - 1 : ℕ) : ℝ) := by
          have hc1 : Real.exp (m : ℝ) ≤ (⌈Real.exp (m : ℝ)⌉₊ : ℝ) := Nat.le_ceil _
          have hceil_lt : ⌈Real.exp (m : ℝ)⌉₊ < n - 1 := by
            have : ⌈Real.exp (m : ℝ)⌉₊ + 2 ≤ N₀ := (le_max_right _ _).trans hN₀
            omega
          exact hc1.trans_lt (by exact_mod_cast hceil_lt)
        have hm_lt_log : (m : ℝ) < Real.log c := by
          rw [← Real.log_exp (m : ℝ)]
          exact Real.log_lt_log (Real.exp_pos _) (h_exp_lt.trans hc_mem.1)
        have hnum_nn : 0 ≤ 2 * Real.log c * iterLog 2 c * iterLog 3 c - (m : ℝ) := by
          have h1 : 2 * Real.log c ≤ 2 * Real.log c * iterLog 2 c * iterLog 3 c := by
            calc 2 * Real.log c = 2 * Real.log c * 1 * 1 := by ring
              _ ≤ 2 * Real.log c * iterLog 2 c * iterLog 3 c := by gcongr
          have hm_nn : (0 : ℝ) ≤ (m : ℝ) := Nat.cast_nonneg m
          linarith
        have hGc_nn : 0 ≤ G' c := by
          have hl1_ne : Real.log c ≠ 0 := by linarith
          have hl2_ne : iterLog 2 c ≠ 0 := by linarith
          have hl3_ne : iterLog 3 c ≠ 0 := by linarith
          have heq : G' c = (2 * Real.log c * iterLog 2 c * iterLog 3 c - (m : ℝ)) * c /
              (Real.log c * iterLog 2 c * (iterLog 3 c) ^ (m + 1)) := by
            dsimp [G']
            rw [sub_mul, sub_div]
            congr 1
            rw [pow_succ]
            have hden : Real.log c * iterLog 2 c * iterLog 3 c ≠ 0 :=
              mul_ne_zero (mul_ne_zero hl1_ne hl2_ne) hl3_ne
            calc 2 * c / (iterLog 3 c) ^ m
                = (2 * c) * (Real.log c * iterLog 2 c * iterLog 3 c) /
                    ((iterLog 3 c) ^ m * (Real.log c * iterLog 2 c * iterLog 3 c)) :=
                    (mul_div_mul_right _ _ hden).symm
              _ = 2 * Real.log c * iterLog 2 c * iterLog 3 c * c /
                    (Real.log c * iterLog 2 c * ((iterLog 3 c) ^ m * iterLog 3 c)) := by ring
          rw [heq]
          exact div_nonneg (mul_nonneg hnum_nn hc_pos.le) (by positivity)
        have hsub_eq : G (n : ℝ) - G ((n - 1 : ℕ) : ℝ) =
            G' c * ((n : ℝ) - ((n - 1 : ℕ) : ℝ)) :=
          ((eq_div_iff (sub_pos.mpr hm_lt_n).ne').mp hc_eq).symm
        rw [hsub_eq]
        exact mul_nonneg hGc_nn (sub_pos.mpr hm_lt_n).le

private lemma sum_Icc_stepDiff (m N₀ : ℕ) (hN₀ : 0 < N₀) (M : ℕ) :
    ∑ n ∈ Finset.Icc 1 M, stepDiff m N₀ n =
      if M < N₀ then 0 else (M : ℝ) ^ 2 / (iterLog 3 M) ^ m := by
  induction M with
  | zero => simp [hN₀]
  | succ k ih =>
    have hdisj : Disjoint (Finset.Icc 1 k) {k + 1} :=
      Finset.disjoint_singleton_right.mpr (fun h ↦ by linarith [(Finset.mem_Icc.mp h).2])
    have hunion : Finset.Icc 1 (k + 1) = Finset.Icc 1 k ∪ {k + 1} := by
      ext j
      simp only [Finset.mem_Icc, Finset.mem_union, Finset.mem_singleton]
      omega
    rw [hunion, Finset.sum_union hdisj, Finset.sum_singleton, ih]
    simp only [stepDiff, Nat.add_eq_zero_iff, one_ne_zero, and_false, ↓reduceIte,
      Nat.add_sub_cancel]
    ring

private lemma stepDiff_spec (m N₀ : ℕ)
    (hN₀ : max ⌈iterExp 4 1⌉₊ (⌈Real.exp (m : ℝ)⌉₊ + 2) ≤ N₀) :
    stepDiff m N₀ 0 = 0 ∧
      (∀ n : ℕ, 0 ≤ stepDiff m N₀ n) ∧
      ∃ a E : ℝ, iterExp 3 1 < a ∧ iterExp 4 1 ≤ a ∧ 0 ≤ E ∧
        ∀ t : ℝ, a ≤ t →
          |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, stepDiff m N₀ n) - t ^ 2 / (iterLog 3 t) ^ m| ≤
            E * t ^ 2 / ((iterLog 3 t) ^ (m + 1) * iterLog 2 t * Real.log t) := by
  let G : ℝ → ℝ := fun t ↦ t ^ 2 / (iterLog 3 t) ^ m
  let G' : ℝ → ℝ := fun t ↦
    2 * t / (iterLog 3 t) ^ m -
      (m : ℝ) * t / (Real.log t * iterLog 2 t * (iterLog 3 t) ^ (m + 1))
  have hf0 : stepDiff m N₀ 0 = 0 := by simp [stepDiff]
  have hN0_ge4 : iterExp 4 1 ≤ (N₀ : ℝ) :=
    (Nat.le_ceil _).trans (by exact_mod_cast (le_max_left _ _).trans hN₀)
  have hN0_pos : 0 < N₀ := by
    have h2 : 2 ≤ ⌈Real.exp (m : ℝ)⌉₊ + 2 := Nat.le_add_left 2 _
    exact lt_of_lt_of_le (by omega) (h2.trans ((le_max_right _ _).trans hN₀))
  have h30_lt_41 : iterExp 3 0 < iterExp 4 1 :=
    (iterExp_strictMono 3 zero_lt_one).trans (iterLog_four_domain_bounds le_rfl).1
  have hdec := tendsto_pow_log_div_rpow_atTop (m + 3) zero_lt_one
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp (hdec.eventually (gt_mem_nhds zero_lt_one))
  let a : ℝ := max (N₀ : ℝ) X₁
  have ha4 : iterExp 4 1 ≤ a := hN0_ge4.trans (le_max_left _ _)
  have ha3 : iterExp 3 1 < a := (iterLog_four_domain_bounds ha4).1
  let E : ℝ := (2 : ℝ) + (m : ℝ)
  have hE_nn : 0 ≤ E := by positivity
  refine ⟨hf0, stepDiff_nonneg m N₀ hN₀, a, E, ha3, ha4, hE_nn, fun t ht ↦ ?_⟩
  rw [sum_Icc_stepDiff m N₀ hN0_pos]
  have ht_ge_N0 : (N₀ : ℝ) ≤ t := (le_max_left _ _).trans ht
  have ht_ge_X1 : X₁ ≤ t := (le_max_right _ _).trans ht
  have hm_ge_N0 : N₀ ≤ ⌊t⌋₊ := Nat.le_floor ht_ge_N0
  have hnot_lt : ¬ ⌊t⌋₊ < N₀ := by omega
  simp only [hnot_lt, ↓reduceIte]
  change |G (⌊t⌋₊ : ℝ) - G t| ≤
    E * t ^ 2 / ((iterLog 3 t) ^ (m + 1) * iterLog 2 t * Real.log t)
  have ht4 : iterExp 4 1 ≤ t := ha4.trans ht
  obtain ⟨_, ht_pos, _, hl1t, hl2t, hl3t, hl3_le_log⟩ := iterLog_four_domain_bounds ht4
  have ht1 : 1 < t := (lt_iterExp_self (m := 4) (by omega) 1).trans_le ht4
  have hl2_le_log : iterLog 2 t ≤ Real.log t := iterLog_two_le_log ht1
  have hdent_pos : 0 < (iterLog 3 t) ^ (m + 1) * iterLog 2 t * Real.log t := by positivity
  have h_abs_le : |G (⌊t⌋₊ : ℝ) - G t| ≤ E * t := by
    have hm_le_t : (⌊t⌋₊ : ℝ) ≤ t := Nat.floor_le ht_pos.le
    rcases eq_or_lt_of_le hm_le_t with hmeq | hmlt
    · rw [hmeq, sub_self, abs_zero]
      exact mul_nonneg hE_nn ht_pos.le
    · have hm_ge4 : iterExp 4 1 ≤ (⌊t⌋₊ : ℝ) := hN0_ge4.trans (by exact_mod_cast hm_ge_N0)
      have hcont : ContinuousOn G (Set.Icc (⌊t⌋₊ : ℝ) t) := fun u hu ↦
        (hasDerivAt_stepDiff_model m
          (h30_lt_41.trans_le (hm_ge4.trans hu.1))).continuousAt.continuousWithinAt
      have hdiff : ∀ u ∈ Set.Ioo (⌊t⌋₊ : ℝ) t, HasDerivAt G (G' u) u := fun u hu ↦
        hasDerivAt_stepDiff_model m (h30_lt_41.trans_le (hm_ge4.trans hu.1.le))
      obtain ⟨c, hc_mem, hc_eq⟩ := exists_hasDerivAt_eq_slope G G' hmlt hcont hdiff
      have hsub : G (⌊t⌋₊ : ℝ) - G t = -(G' c * (t - (⌊t⌋₊ : ℝ))) := by
        have h1 := ((eq_div_iff (sub_pos.mpr hmlt).ne').mp hc_eq).symm
        linarith
      have hc4 : iterExp 4 1 ≤ c := hm_ge4.trans hc_mem.1.le
      have hc_le_t : c ≤ t := hc_mem.2.le
      obtain ⟨_, hc_pos, _, hl1c, hl2c, hl3c, _⟩ := iterLog_four_domain_bounds hc4
      have hGc_abs : |G' c| ≤ E * t := by
        have hterm1 : |2 * c / (iterLog 3 c) ^ m| ≤ 2 * t := by
          rw [abs_of_nonneg (div_nonneg (by positivity) (pow_nonneg (zero_le_one.trans hl3c) _))]
          exact (_root_.div_le_self (by positivity) (one_le_pow₀ hl3c)).trans (by linarith)
        have hterm2 : |(m : ℝ) * c / (Real.log c * iterLog 2 c * (iterLog 3 c) ^ (m + 1))| ≤
            (m : ℝ) * t := by
          rw [abs_of_nonneg (div_nonneg (by positivity) (by positivity))]
          have h12c : 1 ≤ Real.log c * iterLog 2 c := by nlinarith
          have hpow3c : 1 ≤ (iterLog 3 c) ^ (m + 1) := one_le_pow₀ hl3c
          have hden1 : 1 ≤ Real.log c * iterLog 2 c * (iterLog 3 c) ^ (m + 1) := by nlinarith
          exact (_root_.div_le_self (by positivity) hden1).trans
            (mul_le_mul_of_nonneg_left hc_le_t (Nat.cast_nonneg m))
        calc |G' c|
            = |2 * c / (iterLog 3 c) ^ m -
                (m : ℝ) * c / (Real.log c * iterLog 2 c * (iterLog 3 c) ^ (m + 1))| := rfl
          _ ≤ |2 * c / (iterLog 3 c) ^ m| +
                |(m : ℝ) * c / (Real.log c * iterLog 2 c * (iterLog 3 c) ^ (m + 1))| :=
              abs_sub _ _
          _ ≤ 2 * t + (m : ℝ) * t := add_le_add hterm1 hterm2
          _ = E * t := by dsimp [E]; ring
      have htm : 0 ≤ t - (⌊t⌋₊ : ℝ) ∧ t - (⌊t⌋₊ : ℝ) ≤ 1 := by
        have := Nat.lt_floor_add_one t
        exact ⟨sub_nonneg.mpr hm_le_t, by linarith⟩
      rw [hsub, abs_neg, abs_mul, abs_of_nonneg htm.1]
      exact (mul_le_of_le_one_right (abs_nonneg _) htm.2).trans hGc_abs
  have hden_le_pow :
      (iterLog 3 t) ^ (m + 1) * iterLog 2 t * Real.log t ≤ (Real.log t) ^ (m + 3) := by
    have hpow3 : (iterLog 3 t) ^ (m + 1) ≤ (Real.log t) ^ (m + 1) :=
      pow_le_pow_left₀ (by linarith) hl3_le_log (m + 1)
    have hmul12 : (iterLog 3 t) ^ (m + 1) * iterLog 2 t ≤ (Real.log t) ^ (m + 1) * Real.log t :=
      mul_le_mul hpow3 hl2_le_log (by linarith) (pow_nonneg (by linarith) _)
    calc (iterLog 3 t) ^ (m + 1) * iterLog 2 t * Real.log t
        ≤ (Real.log t) ^ (m + 1) * Real.log t * Real.log t :=
          mul_le_mul_of_nonneg_right hmul12 (by linarith)
      _ = (Real.log t) ^ (m + 3) := by ring
  have hX := hX₁ t ht_ge_X1
  rw [Real.rpow_one] at hX
  have hpow_lt_t : (Real.log t) ^ (m + 3) < t := (div_lt_one ht_pos).mp hX
  have ht_dom : t ≤ t ^ 2 / ((iterLog 3 t) ^ (m + 1) * iterLog 2 t * Real.log t) := by
    rw [le_div_iff₀ hdent_pos]
    calc t * ((iterLog 3 t) ^ (m + 1) * iterLog 2 t * Real.log t)
        ≤ t * t := mul_le_mul_of_nonneg_left (hden_le_pow.trans hpow_lt_t.le) ht_pos.le
      _ = t ^ 2 := by ring
  calc |G (⌊t⌋₊ : ℝ) - G t|
      ≤ E * t := h_abs_le
    _ ≤ E * (t ^ 2 / ((iterLog 3 t) ^ (m + 1) * iterLog 2 t * Real.log t)) :=
        mul_le_mul_of_nonneg_left ht_dom hE_nn
    _ = E * t ^ 2 / ((iterLog 3 t) ^ (m + 1) * iterLog 2 t * Real.log t) := by ring

private lemma stepDiff_comb_isLittleO (k N₀ : ℕ) {α a₁ E₁ a₂ E₂ : ℝ} (hα : 0 < α)
    (ha₁_4 : iterExp 4 1 ≤ a₁) (hE₁ : 0 ≤ E₁) (hE₂ : 0 ≤ E₂)
    (hfk_bd : ∀ t : ℝ, a₁ ≤ t →
      |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, stepDiff k N₀ n) - t ^ 2 / (iterLog 3 t) ^ k| ≤
        E₁ * t ^ 2 / ((iterLog 3 t) ^ (k + 1) * iterLog 2 t * Real.log t))
    (hfk1_bd : ∀ t : ℝ, a₂ ≤ t →
      |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, stepDiff (k + 1) N₀ n) - t ^ 2 / (iterLog 3 t) ^ (k + 1)| ≤
        E₂ * t ^ 2 / ((iterLog 3 t) ^ (k + 1 + 1) * iterLog 2 t * Real.log t)) :
    (fun t : ℝ ↦
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (α * stepDiff k N₀ n + stepDiff (k + 1) N₀ n)) -
        α * t ^ 2 / (iterLog 3 t) ^ k) =o[Filter.atTop]
      (fun t : ℝ ↦ t ^ 2 / (iterLog 3 t) ^ k) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  let M : ℝ := α * E₁ + 1 + E₂
  have hM : 0 < M := by positivity
  have htend : Tendsto (iterLog 3) atTop atTop := by
    change Tendsto (fun x : ℝ ↦ Real.log (Real.log (Real.log x))) atTop atTop
    exact Real.tendsto_log_atTop.comp (Real.tendsto_log_atTop.comp Real.tendsto_log_atTop)
  obtain ⟨X_l, hX_l⟩ := eventually_atTop.mp
    (htend.eventually (eventually_gt_atTop (M / ε)))
  refine eventually_atTop.mpr ⟨max (max a₁ a₂) X_l, fun t ht ↦ ?_⟩
  have ht_a₁ : a₁ ≤ t := (le_max_left _ _).trans ((le_max_left _ _).trans ht)
  have ht_a₂ : a₂ ≤ t := (le_max_right _ _).trans ((le_max_left _ _).trans ht)
  have ht4 : iterExp 4 1 ≤ t := ha₁_4.trans ht_a₁
  obtain ⟨_, ht_pos, _, hl1t, hl2t, hl3t, _⟩ := iterLog_four_domain_bounds ht4
  have hsum_eq :
      (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (α * stepDiff k N₀ n + stepDiff (k + 1) N₀ n)) -
        α * t ^ 2 / (iterLog 3 t) ^ k =
      α * ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, stepDiff k N₀ n) - t ^ 2 / (iterLog 3 t) ^ k) +
        t ^ 2 / (iterLog 3 t) ^ (k + 1) +
        ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, stepDiff (k + 1) N₀ n) - t ^ 2 / (iterLog 3 t) ^ (k + 1)) := by
    have hlin :
        ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, (α * stepDiff k N₀ n + stepDiff (k + 1) N₀ n) =
        α * (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, stepDiff k N₀ n) +
          ∑ n ∈ Finset.Icc 1 ⌊t⌋₊, stepDiff (k + 1) N₀ n := by
      simp only [Finset.sum_add_distrib, Finset.mul_sum]
    rw [hlin]
    ring
  have h1 := hfk_bd t ht_a₁
  have h2 := hfk1_bd t ht_a₂
  have hdiv1 : t ^ 2 / ((iterLog 3 t) ^ (k + 1) * iterLog 2 t * Real.log t) ≤
      (1 / iterLog 3 t) * (t ^ 2 / (iterLog 3 t) ^ k) := by
    have h12 : 1 ≤ iterLog 2 t * Real.log t := by nlinarith
    have heq1 : (1 / iterLog 3 t) * (t ^ 2 / (iterLog 3 t) ^ k) =
        t ^ 2 / ((iterLog 3 t) ^ (k + 1) * 1) := by
      rw [pow_succ]; ring
    rw [heq1]
    refine div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) ?_
    calc (iterLog 3 t) ^ (k + 1) * 1 ≤ (iterLog 3 t) ^ (k + 1) * (iterLog 2 t * Real.log t) :=
          mul_le_mul_of_nonneg_left h12 (by positivity)
      _ = (iterLog 3 t) ^ (k + 1) * iterLog 2 t * Real.log t := by ring
  have hdiv2 : t ^ 2 / ((iterLog 3 t) ^ (k + 1 + 1) * iterLog 2 t * Real.log t) ≤
      (1 / iterLog 3 t) * (t ^ 2 / (iterLog 3 t) ^ k) := by
    have h23 : 1 ≤ iterLog 3 t * iterLog 2 t := by nlinarith
    have h123 : 1 ≤ iterLog 3 t * iterLog 2 t * Real.log t := by nlinarith
    have heq1 : (1 / iterLog 3 t) * (t ^ 2 / (iterLog 3 t) ^ k) =
        t ^ 2 / ((iterLog 3 t) ^ (k + 1) * 1) := by
      rw [pow_succ]; ring
    rw [heq1]
    refine div_le_div_of_nonneg_left (sq_nonneg t) (by positivity) ?_
    calc (iterLog 3 t) ^ (k + 1) * 1
        ≤ (iterLog 3 t) ^ (k + 1) * (iterLog 3 t * iterLog 2 t * Real.log t) :=
          mul_le_mul_of_nonneg_left h123 (by positivity)
      _ = (iterLog 3 t) ^ (k + 1 + 1) * iterLog 2 t * Real.log t := by
          rw [pow_succ (iterLog 3 t) (k + 1)]; ring
  have hmid_eq : t ^ 2 / (iterLog 3 t) ^ (k + 1) =
      (1 / iterLog 3 t) * (t ^ 2 / (iterLog 3 t) ^ k) := by
    rw [pow_succ]; ring
  have htri := abs_add_le
    (α * ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, stepDiff k N₀ n) - t ^ 2 / (iterLog 3 t) ^ k) +
      t ^ 2 / (iterLog 3 t) ^ (k + 1))
    ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, stepDiff (k + 1) N₀ n) - t ^ 2 / (iterLog 3 t) ^ (k + 1))
  have htri2 := abs_add_le
    (α * ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, stepDiff k N₀ n) - t ^ 2 / (iterLog 3 t) ^ k))
    (t ^ 2 / (iterLog 3 t) ^ (k + 1))
  have hmain_nn : 0 ≤ t ^ 2 / (iterLog 3 t) ^ k := by positivity
  have hmid_nn : 0 ≤ t ^ 2 / (iterLog 3 t) ^ (k + 1) := by positivity
  have hM_div : M / iterLog 3 t ≤ ε := by
    have hgt := hX_l t ((le_max_right _ _).trans ht)
    rw [div_le_iff₀ (by linarith)]
    have hmul := (div_lt_iff₀ hε).mp hgt
    linarith
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg hmain_nn, hsum_eq]
  calc |α * ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, stepDiff k N₀ n) - t ^ 2 / (iterLog 3 t) ^ k) +
          t ^ 2 / (iterLog 3 t) ^ (k + 1) +
          ((∑ n ∈ Finset.Icc 1 ⌊t⌋₊, stepDiff (k + 1) N₀ n) -
            t ^ 2 / (iterLog 3 t) ^ (k + 1))|
      ≤ α * |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, stepDiff k N₀ n) - t ^ 2 / (iterLog 3 t) ^ k| +
          t ^ 2 / (iterLog 3 t) ^ (k + 1) +
          |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, stepDiff (k + 1) N₀ n) -
            t ^ 2 / (iterLog 3 t) ^ (k + 1)| := by
          rw [abs_mul, abs_of_pos hα, abs_of_nonneg hmid_nn] at htri2
          linarith
    _ ≤ α * (E₁ * ((1 / iterLog 3 t) * (t ^ 2 / (iterLog 3 t) ^ k))) +
          (1 / iterLog 3 t) * (t ^ 2 / (iterLog 3 t) ^ k) +
          E₂ * ((1 / iterLog 3 t) * (t ^ 2 / (iterLog 3 t) ^ k)) := by
          have ha1 : α * |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, stepDiff k N₀ n) -
                t ^ 2 / (iterLog 3 t) ^ k| ≤
              α * (E₁ * ((1 / iterLog 3 t) * (t ^ 2 / (iterLog 3 t) ^ k))) := by
            refine mul_le_mul_of_nonneg_left (h1.trans ?_) hα.le
            calc E₁ * t ^ 2 / ((iterLog 3 t) ^ (k + 1) * iterLog 2 t * Real.log t)
                = E₁ * (t ^ 2 / ((iterLog 3 t) ^ (k + 1) * iterLog 2 t * Real.log t)) := by ring
              _ ≤ E₁ * ((1 / iterLog 3 t) * (t ^ 2 / (iterLog 3 t) ^ k)) :=
                  mul_le_mul_of_nonneg_left hdiv1 hE₁
          have ha2 : |(∑ n ∈ Finset.Icc 1 ⌊t⌋₊, stepDiff (k + 1) N₀ n) -
                t ^ 2 / (iterLog 3 t) ^ (k + 1)| ≤
              E₂ * ((1 / iterLog 3 t) * (t ^ 2 / (iterLog 3 t) ^ k)) := by
            refine h2.trans ?_
            calc E₂ * t ^ 2 / ((iterLog 3 t) ^ (k + 1 + 1) * iterLog 2 t * Real.log t)
                = E₂ * (t ^ 2 / ((iterLog 3 t) ^ (k + 1 + 1) * iterLog 2 t * Real.log t)) := by
                    ring
              _ ≤ E₂ * ((1 / iterLog 3 t) * (t ^ 2 / (iterLog 3 t) ^ k)) :=
                  mul_le_mul_of_nonneg_left hdiv2 hE₂
          linarith
    _ = (M / iterLog 3 t) * (t ^ 2 / (iterLog 3 t) ^ k) := by dsimp [M]; ring
    _ ≤ ε * (t ^ 2 / (iterLog 3 t) ^ k) := mul_le_mul_of_nonneg_right hM_div hmain_nn

/-- Counterexample showing that a `(1 + o(1))` partial-sum asymptotic
`∑_{1 ≤ n ≤ t} f(n) ~ α * t ^ 2 / (iterLog 3 t) ^ k` (`α > 0`, `f ≥ 0`, `f 0 = 0`) does not imply
the stronger remainder bound `O(x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * log x))` for
`∑_{1 ≤ n ≤ x} f(n) / n`. -/
theorem not_abel_iterLog_strong_err_of_tendsto_asymptotic (k : ℕ) {α : ℝ} (hα : 0 < α) :
    ∃ f : ℕ → ℝ, f 0 = 0 ∧ (∀ n, 0 ≤ f n) ∧
      ((fun t : ℝ ↦ (∑ n ∈ Finset.Icc 1 ⌊t⌋₊, f n) - α * t ^ 2 / (iterLog 3 t) ^ k)
        =o[Filter.atTop] (fun t : ℝ ↦ t ^ 2 / (iterLog 3 t) ^ k)) ∧
      ∀ C : ℝ, ∀ x₀ : ℝ, ∃ x ≥ x₀, iterExp 3 1 < x ∧
        C * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) <
          |(∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℝ)) - 2 * α * x / (iterLog 3 x) ^ k| := by
  let N₀ : ℕ := max ⌈iterExp 4 1⌉₊ (⌈Real.exp (k + 1 : ℝ)⌉₊ + 2)
  have hN₀_k : max ⌈iterExp 4 1⌉₊ (⌈Real.exp (k : ℝ)⌉₊ + 2) ≤ N₀ := by
    refine max_le (le_max_left _ _) ?_
    have hexp : Real.exp (k : ℝ) ≤ Real.exp (k + 1 : ℝ) :=
      Real.exp_le_exp.mpr (by linarith)
    have hceil : ⌈Real.exp (k : ℝ)⌉₊ ≤ ⌈Real.exp (k + 1 : ℝ)⌉₊ := Nat.ceil_mono hexp
    exact (Nat.add_le_add_right hceil 2).trans (le_max_right _ _)
  have hN₀_k1 : max ⌈iterExp 4 1⌉₊ (⌈Real.exp ((k + 1 : ℕ) : ℝ)⌉₊ + 2) ≤ N₀ :=
    le_of_eq (by dsimp [N₀]; push_cast; rfl)
  obtain ⟨fk0, fk_nn, a₁, E₁, ha₁_3, ha₁_4, hE₁, hfk_bd⟩ := stepDiff_spec k N₀ hN₀_k
  obtain ⟨fk1_0, fk1_nn, a₂, E₂, ha₂_3, ha₂_4, hE₂, hfk1_bd⟩ := stepDiff_spec (k + 1) N₀ hN₀_k1
  let f : ℕ → ℝ := fun n ↦ α * stepDiff k N₀ n + stepDiff (k + 1) N₀ n
  have hf0 : f 0 = 0 := by simp [f, fk0, fk1_0]
  have hf_nn : ∀ n, 0 ≤ f n := fun n ↦ add_nonneg (mul_nonneg hα.le (fk_nn n)) (fk1_nn n)
  have hf_littleO := stepDiff_comb_isLittleO k N₀ hα ha₁_4 hE₁ hE₂ hfk_bd hfk1_bd
  obtain ⟨C₁, hC₁, hbd₁⟩ := exists_abs_sum_div_sub_abel_iterLog_le
    (stepDiff k N₀) fk0 (k := k) (α := 1) (a := a₁) ha₁_3 hE₁ (by simpa using hfk_bd)
  obtain ⟨C₂, hC₂, hbd₂⟩ := exists_abs_sum_div_sub_abel_iterLog_le
    (stepDiff (k + 1) N₀) fk1_0 (k := k + 1) (α := 1) (a := a₂) ha₂_3 hE₂ (by simpa using hfk1_bd)
  refine ⟨f, hf0, hf_nn, hf_littleO, fun C x₀ ↦ ?_⟩
  let A : ℝ := max (max a₁ (iterExp 4 1)) (max a₂ (iterExp 4 1))
  obtain ⟨X_log, hX_log⟩ := eventually_atTop.mp
    (Real.tendsto_log_atTop.eventually (eventually_gt_atTop ((C + α * C₁ + C₂) / 2)))
  let x : ℝ := max x₀ (max A X_log)
  refine ⟨x, le_max_left _ _, ?_, ?_⟩
  · have hx4 : iterExp 4 1 ≤ x :=
      (le_max_right _ _).trans
        ((le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _)))
    exact (iterLog_four_domain_bounds hx4).1
  · have hxA₁ : max a₁ (iterExp 4 1) ≤ x :=
      (le_max_left _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hxA₂ : max a₂ (iterExp 4 1) ≤ x :=
      (le_max_right _ _).trans ((le_max_left _ _).trans (le_max_right _ _))
    have hx4 : iterExp 4 1 ≤ x := (le_max_right _ _).trans hxA₁
    obtain ⟨_, hx_pos, _, hl1x, hl2x, hl3x, _⟩ := iterLog_four_domain_bounds hx4
    have hlog_gt : (C + α * C₁ + C₂) / 2 < Real.log x :=
      hX_log x ((le_max_right _ _).trans (le_max_right _ _))
    have h1 := hbd₁ x hxA₁
    have h2 := hbd₂ x hxA₂
    have h1_lo : 2 * x / (iterLog 3 x) ^ k -
          C₁ * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) ≤
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, stepDiff k N₀ n / (n : ℝ) := by
      simp only [mul_one] at h1
      linarith [(abs_le.mp h1).1]
    have h2_lo : 2 * x / (iterLog 3 x) ^ (k + 1) -
          C₂ * x / ((iterLog 3 x) ^ (k + 1 + 1) * iterLog 2 x * Real.log x) ≤
        ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, stepDiff (k + 1) N₀ n / (n : ℝ) := by
      simp only [mul_one] at h2
      linarith [(abs_le.mp h2).1]
    have hsum_lin : ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℝ) =
        α * (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, stepDiff k N₀ n / (n : ℝ)) +
          ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, stepDiff (k + 1) N₀ n / (n : ℝ) := by
      have heq : ∀ n : ℕ, f n / (n : ℝ) =
          α * (stepDiff k N₀ n / (n : ℝ)) + stepDiff (k + 1) N₀ n / (n : ℝ) := by
        intro n
        dsimp [f]
        ring
      simp_rw [heq, Finset.sum_add_distrib, Finset.mul_sum]
    have herr2_le : C₂ * x / ((iterLog 3 x) ^ (k + 1 + 1) * iterLog 2 x * Real.log x) ≤
        C₂ * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by
      refine div_le_div_of_nonneg_left (mul_nonneg hC₂.le hx_pos.le) (by positivity) ?_
      have hpow_le : (iterLog 3 x) ^ (k + 1) ≤ (iterLog 3 x) ^ (k + 1 + 1) := by
        rw [pow_succ]
        exact le_mul_of_one_le_right (by positivity) hl3x
      gcongr
    have hden_pos : 0 < (iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x := by positivity
    have hdiff_lb : (2 * iterLog 2 x * Real.log x - (α * C₁ + C₂)) * x /
          ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) ≤
        (∑ n ∈ Finset.Icc 1 ⌊x⌋₊, f n / (n : ℝ)) - 2 * α * x / (iterLog 3 x) ^ k := by
      have hmul1 : α * (2 * x / (iterLog 3 x) ^ k) -
            α * (C₁ * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x)) ≤
          α * ∑ n ∈ Finset.Icc 1 ⌊x⌋₊, stepDiff k N₀ n / (n : ℝ) := by
        simpa only [mul_sub] using mul_le_mul_of_nonneg_left h1_lo hα.le
      have hmul2 : α * (2 * x / (iterLog 3 x) ^ k) = 2 * α * x / (iterLog 3 x) ^ k := by ring
      rw [hsum_lin]
      have halg : (2 * iterLog 2 x * Real.log x - (α * C₁ + C₂)) * x /
            ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) =
          2 * x / (iterLog 3 x) ^ (k + 1) -
            α * (C₁ * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x)) -
            C₂ * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by
        field_simp [(by linarith : iterLog 2 x ≠ 0), (by linarith : Real.log x ≠ 0),
          (by linarith : iterLog 3 x ≠ 0)]
        ring
      rw [halg]
      linarith
    have hcoeff_lt : C < 2 * iterLog 2 x * Real.log x - (α * C₁ + C₂) := by
      have h2log : 2 * Real.log x ≤ 2 * iterLog 2 x * Real.log x := by
        calc 2 * Real.log x = 2 * 1 * Real.log x := by ring
          _ ≤ 2 * iterLog 2 x * Real.log x := by gcongr
      linarith
    have hstrict : C * x / ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) <
        (2 * iterLog 2 x * Real.log x - (α * C₁ + C₂)) * x /
          ((iterLog 3 x) ^ (k + 1) * iterLog 2 x * Real.log x) := by
      rw [mul_div_assoc, mul_div_assoc]
      exact mul_lt_mul_of_pos_right hcoeff_lt (div_pos hx_pos hden_pos)
    exact (hstrict.trans_le hdiff_lb).trans_le (le_abs_self _)

/-- Power-logarithmic decay dominates iterated-logarithmic decay: for any `α > 0` and `m : ℕ`,
`(Real.log x) ^ (-α) = o(1 / (iterLog 3 x) ^ m)` as `x → ∞`. -/
theorem isLittleO_rpow_log_neg_inv_iterLog_three {α : ℝ} (hα : 0 < α) (m : ℕ) :
    (fun x : ℝ ↦ (Real.log x) ^ (-α)) =o[Filter.atTop] (fun x : ℝ ↦ 1 / (iterLog 3 x) ^ m) := by
  rw [Asymptotics.isLittleO_iff]
  intro ε hε
  obtain ⟨X₁, hX₁⟩ := eventually_atTop.mp
    ((tendsto_iterLog_three_pow_div_log_rpow m hα).eventually (gt_mem_nhds hε))
  refine eventually_atTop.mpr ⟨max (iterExp 4 1) X₁, fun x hx ↦ ?_⟩
  have hx4 : iterExp 4 1 ≤ x := (le_max_left _ _).trans hx
  obtain ⟨_, _, _, hl1x, _, hl3x, _⟩ := iterLog_four_domain_bounds hx4
  have hlog_pos : 0 < Real.log x := by linarith
  have hl3_pos : 0 < iterLog 3 x := by linarith
  have hl3_pow_pos : 0 < (iterLog 3 x) ^ m := pow_pos hl3_pos m
  have hrpow_pos : 0 < (Real.log x) ^ α := Real.rpow_pos_of_pos hlog_pos α
  have hlt := hX₁ x ((le_max_right _ _).trans hx)
  have hle : (iterLog 3 x) ^ m / (Real.log x) ^ α ≤ ε := hlt.le
  have hinv_le : ((Real.log x) ^ α)⁻¹ ≤ ε * ((iterLog 3 x) ^ m)⁻¹ := by
    calc ((Real.log x) ^ α)⁻¹
        = ((iterLog 3 x) ^ m / (Real.log x) ^ α) * ((iterLog 3 x) ^ m)⁻¹ := by
          field_simp [hl3_pow_pos.ne', hrpow_pos.ne']
      _ ≤ ε * ((iterLog 3 x) ^ m)⁻¹ := mul_le_mul_of_nonneg_right hle (by positivity)
  rw [Real.norm_eq_abs, Real.norm_eq_abs, Real.rpow_neg hlog_pos.le, one_div,
    abs_of_pos (inv_pos.mpr hrpow_pos), abs_of_pos (inv_pos.mpr hl3_pow_pos)]
  exact hinv_le

end GeneralKAbelAndErratum

end Papers.arxiv_2506_23882
