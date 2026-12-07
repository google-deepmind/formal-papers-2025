module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Jiaqi Wang, Rong Ma, "On a kind of
   generalized multi-harmonic sums", arXiv:2511.23308v2, https://arxiv.org/abs/2511.23308.
   Copyright (c) 2025 Jiaqi Wang, Rong Ma, licensed under Creative Commons Attribution 4.0
   International (CC BY 4.0, https://creativecommons.org/licenses/by/4.0/), provided without
   warranties (Section 5 of CC BY 4.0; see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Papers.arxiv_2511_23308.InclusionExclusion

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Main Multi-Prime Congruences, Corollaries, Agreements, and Counterexamples

Assembles the main multi-prime congruences modulo $p_1^{r_1}$ and modulo $p_1$ for all $n \ge 1$
and all distinct odd primes (`theorem_two_repaired`, `theorem_two_subset_repaired`,
`theorem_one_repaired`, `theorem_one_subset_repaired`), establishes agreement with all three
interpretations of the printed right-hand side for $n \le 2$ (`theorem_two_paper_agree_of_le_two`,
`theorem_one_paper_agree_of_le_two`), proves concrete counterexamples at $n = 3$
(`theorem_one_paper_counterexample`, `theorem_two_paper_counterexample`), derives the prime-power
and two-prime specializations (`corollary_one`, `zhao_congruence`, `corollary_two`), and exhibits
joint non-vacuity witnesses on composite multi-prime inputs (`joint_nonvacuity_witness_two_primes`,
`joint_nonvacuity_witness_three_primes`), for Jiaqi Wang and Rong Ma, *On a kind of generalized
multiharmonic sums* (`arXiv:2511.23308v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_23308.theorem_two_repaired`
* `Papers.arxiv_2511_23308.theorem_two_subset_repaired`
* `Papers.arxiv_2511_23308.theorem_one_repaired`
* `Papers.arxiv_2511_23308.theorem_one_subset_repaired`
* `Papers.arxiv_2511_23308.theorem_two_paper_agree_of_le_two`
* `Papers.arxiv_2511_23308.theorem_one_paper_agree_of_le_two`
* `Papers.arxiv_2511_23308.theorem_one_paper_counterexample`
* `Papers.arxiv_2511_23308.theorem_two_paper_counterexample`
* `Papers.arxiv_2511_23308.corollary_one`
* `Papers.arxiv_2511_23308.zhao_congruence`
* `Papers.arxiv_2511_23308.corollary_two`
* `Papers.arxiv_2511_23308.joint_nonvacuity_witness_two_primes`
* `Papers.arxiv_2511_23308.joint_nonvacuity_witness_three_primes`

## Source correspondence

* `main__3_.tex` Section 1, Eq. (1.1) (`\label{PNT:weak}`, lines 210–213, Zhao 2007):
  `zhao_congruence`.
* `main__3_.tex` Section 1, Theorem 1 (`\label{thm1}`, Eq. (1.7), lines 252–261) and Section 3
  (lines 527–591): `theorem_one_repaired`, `theorem_one_subset_repaired`,
  `theorem_one_paper_agree_of_le_two`, `theorem_one_paper_counterexample`.
* `main__3_.tex` Section 1, Theorem 2 (Eq. (1.8), lines 263–272) and Section 3 (lines 527–591):
  `theorem_two_repaired`, `theorem_two_subset_repaired`, `theorem_two_paper_agree_of_le_two`,
  `theorem_two_paper_counterexample`.
* `main__3_.tex` Section 1, Corollary 1 (Eq. (1.9), lines 274–281, Wang–Cai 2014):
  `corollary_one`.
* `main__3_.tex` Section 1, Corollary 2 (Eq. (1.10), lines 282–290, Cai 2016): `corollary_two`.
-/

namespace Papers.arxiv_2511_23308

open scoped BigOperators

public section

/-! ### Section A: Repaired Multi-Prime Congruences -/

/-- For any $n \ge 1$, distinct odd primes $p_1, \dots, p_n$, and positive integers
$r_1, \dots, r_n \ge 1$,
$$Z(p_1^{r_1} \cdots p_n^{r_n}) \equiv
  -2 p_1^{r_1 - 1} \left(\prod_{i=2}^n p_i^{r_i}\right) B_{p_1 - 3}
  \prod_{i=2}^n \left(1 - \frac{2}{p_i}\right)\left(1 - \frac{1}{p_i^3}\right)
  \pmod{p_1^{r_1}}.$$ -/
theorem theorem_two_repaired {n : ℕ} (hn : 1 ≤ n) {p r : Fin n → ℕ}
    (hp_prime : ∀ i, (p i).Prime) (hp_odd : ∀ i, Odd (p i)) (hp_inj : Function.Injective p)
    (hr_pos : ∀ i, 1 ≤ r i) :
    Rat.QModEq ((p ⟨0, hn⟩) ^ (r ⟨0, hn⟩)) (zSum (∏ i : Fin n, p i ^ r i))
      (sieveRhs hn p r) := by
  classical
  let ι := {q : Fin n // q ∈ otherIndices n hn}
  set p₁ := p ⟨0, hn⟩
  set r₁ := r ⟨0, hn⟩
  set K := ∏ q ∈ otherIndices n hn, p q ^ r q
  have hp₁ : p₁.Prime := hp_prime ⟨0, hn⟩
  have hodd₁ : Odd p₁ := hp_odd ⟨0, hn⟩
  have hr₁ : 1 ≤ r₁ := hr_pos ⟨0, hn⟩
  have hp0 : ∀ i, p i ≠ 0 := fun i ↦ (hp_prime i).ne_zero
  have hgInj : Function.Injective (fun q : ι ↦ p q.1) := fun a b hEq ↦
    Subtype.ext (hp_inj hEq)
  have hTerm : ∀ f : ι → Fin 5,
      Rat.QModEq (p₁ ^ r₁)
        (((∏ q : ι, sieveWt (f q)) /
          ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 4), p q.1 : ℕ) : ℚ) ^ 3) *
          divZSum
            (p₁ ^ r₁ * (K / ∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 4), p q.1))
            p₁
            (∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 1), p q.1)
            (∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 2), p q.1)
            (∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 3), p q.1))
        (-2 * (p₁ : ℚ) ^ (r₁ - 1) * (K : ℚ) * bernoulli (p₁ - 3) *
          ((∏ q : ι, sieveWt (f q)) /
            ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 4), p q.1 : ℕ) : ℚ) ^ 4 *
            (((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 1), p q.1 : ℕ) : ℚ) ^ 2 *
              ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 2), p q.1 : ℕ) : ℚ) ^ 2 +
              ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 2), p q.1 : ℕ) : ℚ) ^ 2 *
              ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 3), p q.1 : ℕ) : ℚ) ^ 2 +
              ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 3), p q.1 : ℕ) : ℚ) ^ 2 *
              ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 1), p q.1 : ℕ) : ℚ) ^ 2) /
            (3 * (((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 1), p q.1 : ℕ) : ℚ) *
              ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 2), p q.1 : ℕ) : ℚ) *
              ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 3), p q.1 : ℕ) : ℚ)) ^ 3))) := by
    intro f
    set D₀ := ∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 4), p q.1
    set d₁ := ∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 1), p q.1
    set d₂ := ∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 2), p q.1
    set d₃ := ∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 3), p q.1
    have hd₁ : 0 < d₁ := Finset.prod_pos fun q _ ↦ (hp_prime q.1).pos
    have hd₂ : 0 < d₂ := Finset.prod_pos fun q _ ↦ (hp_prime q.1).pos
    have hd₃ : 0 < d₃ := Finset.prod_pos fun q _ ↦ (hp_prime q.1).pos
    have hD₀ : 0 < D₀ := Finset.prod_pos fun q _ ↦ (hp_prime q.1).pos
    have h12 : d₁.Coprime d₂ := prod_filter_disjoint_coprime _ _
      (Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ by simp_all)
      (fun q ↦ hp_prime q.1) hgInj
    have h23 : d₂.Coprime d₃ := prod_filter_disjoint_coprime _ _
      (Finset.disjoint_filter.mpr fun _ _ h2 h3 ↦ by simp_all)
      (fun q ↦ hp_prime q.1) hgInj
    have h13 : d₁.Coprime d₃ := prod_filter_disjoint_coprime _ _
      (Finset.disjoint_filter.mpr fun _ _ h1 h3 ↦ by simp_all)
      (fun q ↦ hp_prime q.1) hgInj
    have hD0C : D₀.Coprime p₁ := Nat.Coprime.prod_left fun q _ ↦
      (Nat.coprime_primes (hp_prime q.1) hp₁).mpr (hp_inj.ne (mem_otherIndices.mp q.2))
    have hc₁ : d₁.Coprime p₁ := Nat.Coprime.prod_left fun q _ ↦
      (Nat.coprime_primes (hp_prime q.1) hp₁).mpr (hp_inj.ne (mem_otherIndices.mp q.2))
    have hc₂ : d₂.Coprime p₁ := Nat.Coprime.prod_left fun q _ ↦
      (Nat.coprime_primes (hp_prime q.1) hp₁).mpr (hp_inj.ne (mem_otherIndices.mp q.2))
    have hc₃ : d₃.Coprime p₁ := Nat.Coprime.prod_left fun q _ ↦
      (Nat.coprime_primes (hp_prime q.1) hp₁).mpr (hp_inj.ne (mem_otherIndices.mp q.2))
    have hAllDvd : D₀ * (d₁ * d₂ * d₃) ∣ K := by
      let S := Finset.univ.filter (fun q : ι ↦ f q = 4) ∪
        (Finset.univ.filter (fun q : ι ↦ f q = 1) ∪
          (Finset.univ.filter (fun q : ι ↦ f q = 2) ∪
            Finset.univ.filter (fun q : ι ↦ f q = 3)))
      have hProdEq : D₀ * (d₁ * d₂ * d₃) = ∏ q ∈ S, p q.1 := by
        rw [mul_assoc d₁ d₂ d₃]
        dsimp only [S, D₀, d₁, d₂, d₃]
        have hd41 : Disjoint (Finset.univ.filter (fun q : ι ↦ f q = 4))
            (Finset.univ.filter (fun q : ι ↦ f q = 1)) :=
          Finset.disjoint_filter.mpr fun _ _ h4 h1 ↦ absurd (h4.symm.trans h1) (by decide)
        have hd42 : Disjoint (Finset.univ.filter (fun q : ι ↦ f q = 4))
            (Finset.univ.filter (fun q : ι ↦ f q = 2)) :=
          Finset.disjoint_filter.mpr fun _ _ h4 h2 ↦ absurd (h4.symm.trans h2) (by decide)
        have hd43 : Disjoint (Finset.univ.filter (fun q : ι ↦ f q = 4))
            (Finset.univ.filter (fun q : ι ↦ f q = 3)) :=
          Finset.disjoint_filter.mpr fun _ _ h4 h3 ↦ absurd (h4.symm.trans h3) (by decide)
        have hd12 : Disjoint (Finset.univ.filter (fun q : ι ↦ f q = 1))
            (Finset.univ.filter (fun q : ι ↦ f q = 2)) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h2 ↦ absurd (h1.symm.trans h2) (by decide)
        have hd13 : Disjoint (Finset.univ.filter (fun q : ι ↦ f q = 1))
            (Finset.univ.filter (fun q : ι ↦ f q = 3)) :=
          Finset.disjoint_filter.mpr fun _ _ h1 h3 ↦ absurd (h1.symm.trans h3) (by decide)
        have hd23 : Disjoint (Finset.univ.filter (fun q : ι ↦ f q = 2))
            (Finset.univ.filter (fun q : ι ↦ f q = 3)) :=
          Finset.disjoint_filter.mpr fun _ _ h2 h3 ↦ absurd (h2.symm.trans h3) (by decide)
        rw [Finset.prod_union (Finset.disjoint_union_right.mpr
            ⟨hd41, Finset.disjoint_union_right.mpr ⟨hd42, hd43⟩⟩),
          Finset.prod_union (Finset.disjoint_union_right.mpr ⟨hd12, hd13⟩),
          Finset.prod_union hd23]
      rw [hProdEq]
      refine dvd_trans ?_ (Finset.prod_dvd_prod_of_dvd _ _ fun q _ ↦
        dvd_pow_self _ (Nat.ne_of_gt (hr_pos q)))
      rw [← Finset.prod_coe_sort (otherIndices n hn) p]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.subset_univ _)
    have hD0dvdK : D₀ ∣ K := dvd_trans (dvd_mul_right D₀ _) hAllDvd
    have hKdvd : d₁ * d₂ * d₃ ∣ K / D₀ := (Nat.dvd_div_iff_mul_dvd hD0dvdK).mpr hAllDvd
    have hBase := divZSum_pow_modEq_bernoulli hp₁ hodd₁ hr₁ hd₁ hd₂ hd₃ h12 h23 h13
      hc₁ hc₂ hc₃ hKdvd
    have hWtInt : Rat.IsModIntegral (p₁ ^ r₁)
        ((∏ q : ι, sieveWt (f q)) / (D₀ : ℚ) ^ 3) := by
      have hNumInt : Rat.IsModIntegral (p₁ ^ r₁) (∏ q : ι, sieveWt (f q)) :=
        Rat.isModIntegral_prod _ _ fun q _ ↦ isModIntegral_sieveWt (p₁ ^ r₁) (f q)
      rw [show ((D₀ : ℚ) ^ 3) = (((D₀ ^ 3 : ℕ) : ℚ)) by push_cast; rfl]
      exact hNumInt.div_natCast (pow_ne_zero 3 hD₀.ne') ((hD0C.pow_left 3).pow_right r₁)
    have hScaled := hBase.mul_left hWtInt
    have hEqR : ((∏ q : ι, sieveWt (f q)) / (D₀ : ℚ) ^ 3) *
          (-2 * (p₁ : ℚ) ^ (r₁ - 1) * ((K / D₀ : ℕ) : ℚ) *
            (((d₁ : ℚ) ^ 2 * (d₂ : ℚ) ^ 2 + (d₂ : ℚ) ^ 2 * (d₃ : ℚ) ^ 2 +
              (d₃ : ℚ) ^ 2 * (d₁ : ℚ) ^ 2) /
              (3 * ((d₁ : ℚ) * (d₂ : ℚ) * (d₃ : ℚ)) ^ 3)) *
            bernoulli (p₁ - 3)) =
        -2 * (p₁ : ℚ) ^ (r₁ - 1) * (K : ℚ) * bernoulli (p₁ - 3) *
          ((∏ q : ι, sieveWt (f q)) / (D₀ : ℚ) ^ 4 *
            ((d₁ : ℚ) ^ 2 * (d₂ : ℚ) ^ 2 + (d₂ : ℚ) ^ 2 * (d₃ : ℚ) ^ 2 +
              (d₃ : ℚ) ^ 2 * (d₁ : ℚ) ^ 2) /
            (3 * ((d₁ : ℚ) * (d₂ : ℚ) * (d₃ : ℚ)) ^ 3)) := by
      have hKCast : ((K / D₀ : ℕ) : ℚ) = (K : ℚ) / (D₀ : ℚ) := by
        rw [Nat.cast_div hD0dvdK (Nat.cast_ne_zero.mpr hD₀.ne')]
      have hD0Q : (D₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hD₀.ne'
      rw [hKCast]; field_simp [hD0Q]
    rwa [hEqR] at hScaled
  have hSumMod := Rat.QModEq.sum (Finset.univ : Finset (ι → Fin 5)) fun f _ ↦ hTerm f
  rw [← sieve_exact_zSum hn hp_prime hp_inj hr_pos] at hSumMod
  have hRhsEq : (∑ f : ι → Fin 5, -2 * (p₁ : ℚ) ^ (r₁ - 1) * (K : ℚ) * bernoulli (p₁ - 3) *
        ((∏ q : ι, sieveWt (f q)) /
          ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 4), p q.1 : ℕ) : ℚ) ^ 4 *
          (((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 1), p q.1 : ℕ) : ℚ) ^ 2 *
            ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 2), p q.1 : ℕ) : ℚ) ^ 2 +
            ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 2), p q.1 : ℕ) : ℚ) ^ 2 *
            ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 3), p q.1 : ℕ) : ℚ) ^ 2 +
            ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 3), p q.1 : ℕ) : ℚ) ^ 2 *
            ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 1), p q.1 : ℕ) : ℚ) ^ 2) /
          (3 * (((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 1), p q.1 : ℕ) : ℚ) *
            ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 2), p q.1 : ℕ) : ℚ) *
            ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 3), p q.1 : ℕ) : ℚ)) ^ 3))) =
      sieveRhs hn p r := by
    rw [← Finset.mul_sum, ← prod_localSieveFactor_eq_triple_sum hn hp0, sieveRhs_def]
    push_cast [K]; rfl
  rwa [hRhsEq] at hSumMod

/-- Subset-expanded form of the multi-prime power congruence for any $n \ge 1$, distinct odd
primes $p_1, \dots, p_n$, and positive integers $r_1, \dots, r_n \ge 1$, stated with the
alternating nonempty-subset sum `sieveSubsetRhs`. -/
theorem theorem_two_subset_repaired {n : ℕ} (hn : 1 ≤ n) {p r : Fin n → ℕ}
    (hp_prime : ∀ i, (p i).Prime) (hp_odd : ∀ i, Odd (p i)) (hp_inj : Function.Injective p)
    (hr_pos : ∀ i, 1 ≤ r i) :
    Rat.QModEq ((p ⟨0, hn⟩) ^ (r ⟨0, hn⟩)) (zSum (∏ i : Fin n, p i ^ r i))
      (sieveSubsetRhs hn p r) := by
  rw [sieveSubsetRhs_eq_sieveRhs hn r fun i ↦ (hp_prime i).ne_zero]
  exact theorem_two_repaired hn hp_prime hp_odd hp_inj hr_pos

/-- For any $n \ge 1$ and distinct odd primes $p_1, \dots, p_n$,
$$Z(p_1 \cdots p_n) \equiv
  -2 \left(\prod_{i=2}^n p_i\right) B_{p_1 - 3}
  \prod_{i=2}^n \left(1 - \frac{2}{p_i}\right)\left(1 - \frac{1}{p_i^3}\right)
  \pmod{p_1}.$$ -/
theorem theorem_one_repaired {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℕ}
    (hp_prime : ∀ i, (p i).Prime) (hp_odd : ∀ i, Odd (p i)) (hp_inj : Function.Injective p) :
    Rat.QModEq (p ⟨0, hn⟩) (zSum (∏ i : Fin n, p i)) (sieveSquarefreeRhs hn p) := by
  have h := theorem_two_repaired hn hp_prime hp_odd hp_inj (r := fun _ ↦ 1) (fun _ ↦ le_rfl)
  simpa [pow_one, sieveSquarefreeRhs_def] using h

/-- Subset-expanded form of the squarefree multi-prime congruence for any $n \ge 1$ and distinct
odd primes $p_1, \dots, p_n$, stated with `sieveSubsetRhs hn p (fun _ ↦ 1)`. -/
theorem theorem_one_subset_repaired {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℕ}
    (hp_prime : ∀ i, (p i).Prime) (hp_odd : ∀ i, Odd (p i)) (hp_inj : Function.Injective p) :
    Rat.QModEq (p ⟨0, hn⟩) (zSum (∏ i : Fin n, p i))
      (sieveSubsetRhs hn p (fun _ ↦ 1)) := by
  have h := theorem_two_subset_repaired hn hp_prime hp_odd hp_inj (r := fun _ ↦ 1)
    (fun _ ↦ le_rfl)
  simpa [pow_one] using h

/-! ### Section B: Agreements ($n \le 2$), Counterexamples ($n = 3$), and Corollaries -/

/-- For $1 \le n \le 2$, distinct odd primes $p_1, \dots, p_n$, and positive integers
$r_1, \dots, r_n \ge 1$, $Z(p_1^{r_1} \cdots p_n^{r_n})$ satisfies the congruence modulo
$p_1^{r_1}$ against all three readings (`paperSubsetRhs`, `paperOrderedRhs`, and
`paperFullOrderedRhs`) of the printed right-hand side. -/
theorem theorem_two_paper_agree_of_le_two {n : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 2) {p r : Fin n → ℕ}
    (hp_prime : ∀ i, (p i).Prime) (hp_odd : ∀ i, Odd (p i)) (hp_inj : Function.Injective p)
    (hr_pos : ∀ i, 1 ≤ r i) :
    Rat.QModEq ((p ⟨0, hn⟩) ^ (r ⟨0, hn⟩)) (zSum (∏ i : Fin n, p i ^ r i))
        (paperSubsetRhs hn p r) ∧
      Rat.QModEq ((p ⟨0, hn⟩) ^ (r ⟨0, hn⟩)) (zSum (∏ i : Fin n, p i ^ r i))
        (paperOrderedRhs hn p r) ∧
      Rat.QModEq ((p ⟨0, hn⟩) ^ (r ⟨0, hn⟩)) (zSum (∏ i : Fin n, p i ^ r i))
        (paperFullOrderedRhs hn p r) := by
  have hp0 : ∀ i, p i ≠ 0 := fun i ↦ (hp_prime i).ne_zero
  have h := theorem_two_repaired hn hp_prime hp_odd hp_inj hr_pos
  refine ⟨?_, ?_, ?_⟩
  · rwa [paperSubsetRhs_eq_sieveRhs_of_le_two hn hn2 r hp0]
  · rwa [paperOrderedRhs_eq_sieveRhs_of_le_two hn hn2 r hp0]
  · rwa [paperFullOrderedRhs_eq_sieveRhs_of_le_two hn hn2 r hp0]

/-- For $1 \le n \le 2$ and distinct odd primes $p_1, \dots, p_n$, $Z(p_1 \cdots p_n)$ satisfies
the congruence modulo $p_1$ against all three readings (`paperSubsetRhs`, `paperOrderedRhs`, and
`paperFullOrderedRhs`) of the printed right-hand side. -/
theorem theorem_one_paper_agree_of_le_two {n : ℕ} (hn : 1 ≤ n) (hn2 : n ≤ 2) {p : Fin n → ℕ}
    (hp_prime : ∀ i, (p i).Prime) (hp_odd : ∀ i, Odd (p i)) (hp_inj : Function.Injective p) :
    Rat.QModEq (p ⟨0, hn⟩) (zSum (∏ i : Fin n, p i))
        (paperSubsetRhs hn p (fun _ ↦ 1)) ∧
      Rat.QModEq (p ⟨0, hn⟩) (zSum (∏ i : Fin n, p i))
        (paperOrderedRhs hn p (fun _ ↦ 1)) ∧
      Rat.QModEq (p ⟨0, hn⟩) (zSum (∏ i : Fin n, p i))
        (paperFullOrderedRhs hn p (fun _ ↦ 1)) := by
  have h := theorem_two_paper_agree_of_le_two hn hn2 hp_prime hp_odd hp_inj (r := fun _ ↦ 1)
    (fun _ ↦ le_rfl)
  simpa [pow_one] using h

/-- Concrete counterexample at $n = 3$ with distinct odd primes $(p_1, p_2, p_3) = (5, 3, 7)$
($N = 105$): $Z(105) \equiv -\frac{4940}{3087} \equiv 0 \pmod{5}$, whereas `paperSubsetRhs` and
`paperOrderedRhs` evaluate to $-\frac{8332}{9261} \equiv 3 \not\equiv 0 \pmod{5}$ and
`paperFullOrderedRhs` evaluates to $-\frac{43537}{27783} \equiv 1 \not\equiv 0 \pmod{5}$. -/
theorem theorem_one_paper_counterexample :
    let p : Fin 3 → ℕ := ![5, 3, 7]
    (∀ i, (p i).Prime) ∧ (∀ i, Odd (p i)) ∧ Function.Injective p ∧
      Rat.QModEq 5 (zSum (∏ i : Fin 3, p i)) 0 ∧
      ¬ Rat.QModEq 5 (zSum (∏ i : Fin 3, p i))
        (paperSubsetRhs (by decide : 1 ≤ 3) p (fun _ ↦ 1)) ∧
      ¬ Rat.QModEq 5 (zSum (∏ i : Fin 3, p i))
        (paperOrderedRhs (by decide : 1 ≤ 3) p (fun _ ↦ 1)) ∧
      ¬ Rat.QModEq 5 (zSum (∏ i : Fin 3, p i))
        (paperFullOrderedRhs (by decide : 1 ≤ 3) p (fun _ ↦ 1)) := by
  intro p
  have hp_prime : ∀ i, (p i).Prime := fun i ↦ by fin_cases i <;> decide
  have hp_odd : ∀ i, Odd (p i) := fun i ↦ by fin_cases i <;> decide
  have hp_inj : Function.Injective p := by
    intro a b hab
    fin_cases a <;> fin_cases b <;> simp [p] at hab ⊢
  have hTrue := theorem_one_repaired (by decide : 1 ≤ 3) hp_prime hp_odd hp_inj
  have hValS : sieveSquarefreeRhs (by decide : 1 ≤ 3) p = -4940 / 3087 := by
    rw [sieveSquarefreeRhs_eq]
    have hE : (Finset.univ : Finset (Fin 3)).erase ⟨0, by decide⟩ = {1, 2} := by decide
    rw [hE, Finset.prod_insert (by decide), Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_singleton,
      show (⟨0, by decide⟩ : Fin 3) = 0 from rfl]
    simp only [p, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      localSieveFactor_def]
    rw [show (5 : ℕ) - 3 = 2 by decide, bernoulli_two]
    norm_num
  have hPow : ((Finset.univ : Finset (Fin 3)).erase ⟨0, by decide⟩).powerset.filter
      (·.Nonempty) = {{1}, {2}, {1, 2}} := by decide
  have hE0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have hValP : paperSubsetRhs (by decide : 1 ≤ 3) p (fun _ ↦ 1) = -8332 / 9261 := by
    rw [paperSubsetRhs_def, hPow, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, hE0,
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [p, Finset.card_singleton, Finset.prod_singleton,
      show ({1, 2} : Finset (Fin 3)).card = 2 by decide,
      Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, pow_one]
    rw [show (5 : ℕ) - 3 = 2 by decide, bernoulli_two]
    norm_num
  have hValF : paperFullOrderedRhs (by decide : 1 ≤ 3) p (fun _ ↦ 1) = -43537 / 27783 := by
    rw [paperFullOrderedRhs_def, hPow, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, hE0,
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [p, Finset.card_singleton, Finset.prod_singleton,
      show ({1, 2} : Finset (Fin 3)).card = 2 by decide,
      show (1 : ℕ).factorial = 1 by decide, show (2 : ℕ).factorial = 2 by decide,
      Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two, pow_one]
    rw [show (5 : ℕ) - 3 = 2 by decide, bernoulli_two]
    norm_num
  have hS0 : Rat.QModEq 5 (-4940 / 3087 : ℚ) 0 := by norm_num [Rat.qModEq_iff]
  have hZ0 : Rat.QModEq 5 (zSum (∏ i : Fin 3, p i)) 0 := by
    rw [hValS] at hTrue
    exact hTrue.trans hS0
  have hSP : ¬ Rat.QModEq 5 (0 : ℚ) (-8332 / 9261) := by norm_num [Rat.qModEq_iff]
  have hSF : ¬ Rat.QModEq 5 (0 : ℚ) (-43537 / 27783) := by norm_num [Rat.qModEq_iff]
  have hNeSub : ¬ Rat.QModEq 5 (zSum (∏ i : Fin 3, p i))
      (paperSubsetRhs (by decide : 1 ≤ 3) p (fun _ ↦ 1)) := by
    intro hC
    exact hSP ((hZ0.symm.trans hC).trans (by rw [hValP]))
  have hNeOrd : ¬ Rat.QModEq 5 (zSum (∏ i : Fin 3, p i))
      (paperOrderedRhs (by decide : 1 ≤ 3) p (fun _ ↦ 1)) := by
    rw [paperOrderedRhs_eq_paperSubsetRhs_of_le_three (by decide) (by decide)]
    exact hNeSub
  have hNeFull : ¬ Rat.QModEq 5 (zSum (∏ i : Fin 3, p i))
      (paperFullOrderedRhs (by decide : 1 ≤ 3) p (fun _ ↦ 1)) := by
    intro hC
    exact hSF ((hZ0.symm.trans hC).trans (by rw [hValF]))
  exact ⟨hp_prime, hp_odd, hp_inj, hZ0, hNeSub, hNeOrd, hNeFull⟩

/-- Concrete counterexample at $n = 3$ with distinct odd primes $(p_1, p_2, p_3) = (5, 3, 7)$ and
exponents $(r_1, r_2, r_3) = (2, 1, 1)$ ($N = 525$):
$Z(525) \equiv -\frac{24700}{3087} \equiv 0 \pmod{25}$, whereas `paperSubsetRhs` and
`paperOrderedRhs` evaluate to $-\frac{41660}{9261} \equiv 15 \not\equiv 0 \pmod{25}$ and
`paperFullOrderedRhs` evaluates to $-\frac{217685}{27783} \equiv 5 \not\equiv 0 \pmod{25}$. -/
theorem theorem_two_paper_counterexample :
    let p : Fin 3 → ℕ := ![5, 3, 7]
    let r : Fin 3 → ℕ := ![2, 1, 1]
    (∀ i, (p i).Prime) ∧ (∀ i, Odd (p i)) ∧ Function.Injective p ∧ (∀ i, 1 ≤ r i) ∧
      Rat.QModEq (5 ^ 2) (zSum (∏ i : Fin 3, p i ^ r i)) 0 ∧
      ¬ Rat.QModEq (5 ^ 2) (zSum (∏ i : Fin 3, p i ^ r i))
        (paperSubsetRhs (by decide : 1 ≤ 3) p r) ∧
      ¬ Rat.QModEq (5 ^ 2) (zSum (∏ i : Fin 3, p i ^ r i))
        (paperOrderedRhs (by decide : 1 ≤ 3) p r) ∧
      ¬ Rat.QModEq (5 ^ 2) (zSum (∏ i : Fin 3, p i ^ r i))
        (paperFullOrderedRhs (by decide : 1 ≤ 3) p r) := by
  intro p r
  have hp_prime : ∀ i, (p i).Prime := fun i ↦ by fin_cases i <;> decide
  have hp_odd : ∀ i, Odd (p i) := fun i ↦ by fin_cases i <;> decide
  have hp_inj : Function.Injective p := by
    intro a b hab; fin_cases a <;> fin_cases b <;> simp [p] at hab ⊢
  have hr_pos : ∀ i, 1 ≤ r i := fun i ↦ by fin_cases i <;> decide
  have hTrue := theorem_two_repaired (by decide : 1 ≤ 3) hp_prime hp_odd hp_inj hr_pos
  have hValS : sieveRhs (by decide : 1 ≤ 3) p r = -24700 / 3087 := by
    rw [sieveRhs_def]
    have hE : (Finset.univ : Finset (Fin 3)).erase ⟨0, by decide⟩ = {1, 2} := by decide
    rw [hE, Finset.prod_insert (by decide), Finset.prod_singleton,
      Finset.prod_insert (by decide), Finset.prod_singleton,
      show (⟨0, by decide⟩ : Fin 3) = 0 from rfl]
    simp only [p, r, Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two,
      localSieveFactor_def]
    rw [show (5 : ℕ) - 3 = 2 by decide, bernoulli_two]
    norm_num
  have hPow : ((Finset.univ : Finset (Fin 3)).erase ⟨0, by decide⟩).powerset.filter
      (·.Nonempty) = {{1}, {2}, {1, 2}} := by decide
  have hE0 : (Finset.univ : Finset (Fin 3)).erase 0 = {1, 2} := by decide
  have hValP : paperSubsetRhs (by decide : 1 ≤ 3) p r = -41660 / 9261 := by
    rw [paperSubsetRhs_def, hPow, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, hE0,
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [p, r, Finset.card_singleton, Finset.prod_singleton,
      show ({1, 2} : Finset (Fin 3)).card = 2 by decide,
      Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    rw [show (5 : ℕ) - 3 = 2 by decide, bernoulli_two]
    norm_num
  have hValF : paperFullOrderedRhs (by decide : 1 ≤ 3) p r = -217685 / 27783 := by
    rw [paperFullOrderedRhs_def, hPow, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, Finset.sum_insert (by decide), Finset.sum_insert (by decide),
      Finset.sum_singleton, show (⟨0, by decide⟩ : Fin 3) = 0 from rfl, hE0,
      Finset.prod_insert (by decide), Finset.prod_singleton]
    simp only [p, r, Finset.card_singleton, Finset.prod_singleton,
      show ({1, 2} : Finset (Fin 3)).card = 2 by decide,
      show (1 : ℕ).factorial = 1 by decide, show (2 : ℕ).factorial = 2 by decide,
      Finset.prod_insert (by decide : (1 : Fin 3) ∉ ({2} : Finset (Fin 3))),
      Matrix.cons_val_zero, Matrix.cons_val_one, Matrix.cons_val_two]
    rw [show (5 : ℕ) - 3 = 2 by decide, bernoulli_two]
    norm_num
  have hModEq25 : p ⟨0, by decide⟩ ^ r ⟨0, by decide⟩ = 5 ^ 2 := rfl
  have hS0 : Rat.QModEq (5 ^ 2) (-24700 / 3087 : ℚ) 0 := by norm_num [Rat.qModEq_iff]
  have hZ0 : Rat.QModEq (5 ^ 2) (zSum (∏ i : Fin 3, p i ^ r i)) 0 := by
    rw [hModEq25, hValS] at hTrue
    exact hTrue.trans hS0
  have hSP : ¬ Rat.QModEq (5 ^ 2) (0 : ℚ) (-41660 / 9261) := by norm_num [Rat.qModEq_iff]
  have hSF : ¬ Rat.QModEq (5 ^ 2) (0 : ℚ) (-217685 / 27783) := by norm_num [Rat.qModEq_iff]
  have hNeSub : ¬ Rat.QModEq (5 ^ 2) (zSum (∏ i : Fin 3, p i ^ r i))
      (paperSubsetRhs (by decide : 1 ≤ 3) p r) := by
    intro hC
    exact hSP ((hZ0.symm.trans hC).trans (by rw [hValP]))
  have hNeOrd : ¬ Rat.QModEq (5 ^ 2) (zSum (∏ i : Fin 3, p i ^ r i))
      (paperOrderedRhs (by decide : 1 ≤ 3) p r) := by
    rw [paperOrderedRhs_eq_paperSubsetRhs_of_le_three (by decide) (by decide)]
    exact hNeSub
  have hNeFull : ¬ Rat.QModEq (5 ^ 2) (zSum (∏ i : Fin 3, p i ^ r i))
      (paperFullOrderedRhs (by decide : 1 ≤ 3) p r) := by
    intro hC
    exact hSF ((hZ0.symm.trans hC).trans (by rw [hValF]))
  exact ⟨hp_prime, hp_odd, hp_inj, hr_pos, hZ0, hNeSub, hNeOrd, hNeFull⟩

/-- For any odd prime $p$ and any integer $r \ge 1$,
$$Z(p^r) \equiv -2 p^{r - 1} B_{p - 3} \pmod{p^r}.$$ -/
theorem corollary_one {p r : ℕ} (hp : p.Prime) (hodd : Odd p) (hr : 1 ≤ r) :
    Rat.QModEq (p ^ r) (zSum (p ^ r)) (-2 * (p : ℚ) ^ (r - 1) * bernoulli (p - 3)) := by
  have h := theorem_two_repaired (by decide : 1 ≤ 1) (p := ![p]) (r := ![r])
    (fun i ↦ by fin_cases i; exact hp)
    (fun i ↦ by fin_cases i; exact hodd)
    (fun a b _ ↦ Subsingleton.elim a b)
    (fun i ↦ by fin_cases i; exact hr)
  simpa [sieveRhs_one] using h

/-- For any odd prime $p$,
$$Z(p) \equiv -2 B_{p - 3} \pmod{p}.$$ -/
theorem zhao_congruence {p : ℕ} (hp : p.Prime) (hodd : Odd p) :
    Rat.QModEq p (zSum p) (-2 * bernoulli (p - 3)) := by
  simpa [pow_one] using corollary_one hp hodd (le_refl 1)

/-- For any distinct odd primes $p_1, p_2$ and positive integers $r_1, r_2 \ge 1$,
$$Z(p_1^{r_1} p_2^{r_2}) \equiv 2 (2 - p_2)\left(1 - \frac{1}{p_2^3}\right)
  p_1^{r_1 - 1} p_2^{r_2 - 1} B_{p_1 - 3} \pmod{p_1^{r_1}}.$$ -/
theorem corollary_two {p₁ p₂ r₁ r₂ : ℕ} (hp₁ : p₁.Prime) (hodd₁ : Odd p₁)
    (hp₂ : p₂.Prime) (hodd₂ : Odd p₂) (hne : p₁ ≠ p₂) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) :
    Rat.QModEq (p₁ ^ r₁) (zSum (p₁ ^ r₁ * p₂ ^ r₂))
      (2 * (2 - (p₂ : ℚ)) * (1 - 1 / (p₂ : ℚ) ^ 3) * (p₁ : ℚ) ^ (r₁ - 1) *
        (p₂ : ℚ) ^ (r₂ - 1) * bernoulli (p₁ - 3)) := by
  have hp_inj : Function.Injective ![p₁, p₂] := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [hne, hne.symm] at hab ⊢
  have h := theorem_two_repaired (by decide : 1 ≤ 2) (p := ![p₁, p₂]) (r := ![r₁, r₂])
    (fun i ↦ by fin_cases i <;> assumption)
    (fun i ↦ by fin_cases i <;> assumption)
    hp_inj
    (fun i ↦ by fin_cases i <;> assumption)
  have hProd : (∏ i : Fin 2, ![p₁, p₂] i ^ ![r₁, r₂] i) = p₁ ^ r₁ * p₂ ^ r₂ := by
    rw [Fin.prod_univ_two]; rfl
  rw [hProd, sieveRhs_two_eq p₁ r₁ hp₂.ne_zero hr₂] at h
  exact h

/-! ### Section C: Joint Intended-Domain Non-Vacuity Witnesses -/

/-- Non-degenerate composite two-prime witness ($p = ![5, 3], r = ![2, 1], N = 75$) jointly
satisfying the hypotheses of `theorem_two_repaired`, `corollary_two`, and
`corollary_two_via_st_bridge`. -/
theorem joint_nonvacuity_witness_two_primes :
    let p : Fin 2 → ℕ := ![5, 3]
    let r : Fin 2 → ℕ := ![2, 1]
    (∀ i, (p i).Prime) ∧ (∀ i, Odd (p i)) ∧ Function.Injective p ∧ (∀ i, 1 ≤ r i) ∧
      Rat.QModEq (5 ^ 2) (zSum (5 ^ 2 * 3 ^ 1))
        (2 * (2 - (3 : ℚ)) * (1 - 1 / (3 : ℚ) ^ 3) * (5 : ℚ) ^ (2 - 1) *
          (3 : ℚ) ^ (1 - 1) * bernoulli (5 - 3)) := by
  intro p r
  exact ⟨fun i ↦ by fin_cases i <;> decide,
    fun i ↦ by fin_cases i <;> decide,
    fun a b hab ↦ by fin_cases a <;> fin_cases b <;> simp [p] at hab ⊢,
    fun i ↦ by fin_cases i <;> decide,
    corollary_two (by decide) (by decide) (by decide) (by decide) (by decide) (by decide) le_rfl⟩

/-- Non-degenerate composite three-prime witness ($p = ![5, 3, 7], r = ![2, 1, 1], N = 525$)
jointly satisfying all hypotheses of `theorem_two_repaired` and `theorem_one_repaired`. -/
theorem joint_nonvacuity_witness_three_primes :
    let p : Fin 3 → ℕ := ![5, 3, 7]
    let r : Fin 3 → ℕ := ![2, 1, 1]
    (∀ i, (p i).Prime) ∧ (∀ i, Odd (p i)) ∧ Function.Injective p ∧ (∀ i, 1 ≤ r i) ∧
      Rat.QModEq (5 ^ 2) (zSum (∏ i : Fin 3, p i ^ r i))
        (sieveRhs (by decide : 1 ≤ 3) p r) ∧
      Rat.QModEq 5 (zSum (∏ i : Fin 3, p i))
        (sieveSquarefreeRhs (by decide : 1 ≤ 3) p) := by
  intro p r
  have hp_prime : ∀ i, (p i).Prime := fun i ↦ by fin_cases i <;> decide
  have hp_odd : ∀ i, Odd (p i) := fun i ↦ by fin_cases i <;> decide
  have hp_inj : Function.Injective p := fun a b hab ↦ by
    fin_cases a <;> fin_cases b <;> simp [p] at hab ⊢
  have hr_pos : ∀ i, 1 ≤ r i := fun i ↦ by fin_cases i <;> decide
  refine ⟨hp_prime, hp_odd, hp_inj, hr_pos, ?_, ?_⟩
  · have h2 := theorem_two_repaired (by decide : 1 ≤ 3) hp_prime hp_odd hp_inj hr_pos
    change Rat.QModEq (5 ^ 2) (zSum (∏ i : Fin 3, p i ^ r i))
      (sieveRhs (by decide : 1 ≤ 3) p r) at h2
    exact h2
  · have h1 := theorem_one_repaired (by decide : 1 ≤ 3) hp_prime hp_odd hp_inj
    change Rat.QModEq 5 (zSum (∏ i : Fin 3, p i))
      (sieveSquarefreeRhs (by decide : 1 ≤ 3) p) at h1
    exact h1

end

end Papers.arxiv_2511_23308
