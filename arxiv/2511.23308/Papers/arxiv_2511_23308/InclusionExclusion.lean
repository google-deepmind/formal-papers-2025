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

public import PaperLib.NumberTheory.Supercongruence.Wolstenholme
public import Papers.arxiv_2511_23308.Defs
public import Papers.arxiv_2511_23308.DoubleHarmonicLift
public import Papers.arxiv_2511_23308.Floor
public import Papers.arxiv_2511_23308.TripleLift
public import Papers.arxiv_2511_23308.WeightedTriples

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Ring

/-!
# Five-Choice Inclusion-Exclusion Sieve and Two-Prime Reduction

Formalizes the inclusion-exclusion sieve over auxiliary prime factors $p_2, \dots, p_n$
(`prod_localSieveFactor_eq_triple_sum` and `sieve_exact_zSum`), the two-prime inclusion-exclusion
identity (`restrictedZSum_sub_sieve_two_prime`), the congruence reduction to
$S(q, M/q; p_1) - T(q, M/q; p_1)$ modulo $p_1^{r_1}$ (`section_three_st_bridge`), and the direct
derivation of the two-prime congruence from `sSum_pow_modEq_bernoulli` and
`tSum_pow_modEq_bernoulli` (`corollary_two_via_st_bridge`), for Jiaqi Wang and Rong Ma, *On a kind
of generalized multiharmonic sums* (`arXiv:2511.23308v2`), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2511_23308.sieveWt`
* `Papers.arxiv_2511_23308.prod_localSieveFactor_eq_triple_sum`
* `Papers.arxiv_2511_23308.sieve_exact_zSum`
* `Papers.arxiv_2511_23308.restrictedZSum_sub_sieve_two_prime`
* `Papers.arxiv_2511_23308.section_three_st_bridge`
* `Papers.arxiv_2511_23308.corollary_two_via_st_bridge`

## Source correspondence

* `main__3_.tex` Section 3, Eq. (3.1) and the five-choice inclusion-exclusion sieve
  (lines 527–556): `sieveWt`, `prod_localSieveFactor_eq_triple_sum`, `sieve_exact_zSum`,
  `restrictedZSum_sub_sieve_two_prime`.
* `main__3_.tex` Section 3, Eqs. (3.2)–(3.3) and the reduction to $S(m, n; p_1) - T(m, n; p_1)$
  (lines 557–591): `section_three_st_bridge`, `corollary_two_via_st_bridge`.
-/

namespace Papers.arxiv_2511_23308

open scoped BigOperators

public section

/-! ### Section A: Five-Choice Inclusion-Exclusion Sieve -/

private lemma coprime_prod_of_prime_dvd_iff {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℕ}
    (hp_prime : ∀ i, (p i).Prime) {r : Fin n → ℕ} (hr_pos : ∀ i, 1 ≤ r i)
    {x : ℕ} :
    x.Coprime (∏ i : Fin n, p i ^ r i) ↔
      x.Coprime (p ⟨0, hn⟩) ∧ ∀ q ∈ otherIndices n hn, ¬ p q ∣ x := by
  constructor
  · intro hx
    refine ⟨?_, fun q _ hqd ↦ ?_⟩
    · refine hx.coprime_dvd_right ?_
      exact dvd_trans (dvd_pow_self _ (Nat.ne_of_gt (hr_pos ⟨0, hn⟩)))
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
    · have hqN : p q ∣ ∏ i : Fin n, p i ^ r i :=
        dvd_trans (dvd_pow_self _ (Nat.ne_of_gt (hr_pos q)))
          (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
      have hq1 : p q ∣ 1 := Nat.dvd_gcd hqd hqN |>.trans (by rw [hx.gcd_eq_one])
      exact (hp_prime q).ne_one (Nat.eq_one_of_dvd_one hq1)
  · rintro ⟨hx0, hOthers⟩
    refine Nat.Coprime.prod_right fun i _ ↦ ?_
    refine Nat.Coprime.pow_right (r i) ?_
    by_cases hi : i = ⟨0, hn⟩
    · subst hi; exact hx0
    · exact ((hp_prime i).coprime_iff_not_dvd.mpr
        (hOthers i (mem_otherIndices.mpr hi))).symm

private lemma indicator_coprime_triple {q i j k N : ℕ} (hqN : q ∣ N)
    (hSum : i + j + k = N) :
    (if q ∣ i ∨ q ∣ j ∨ q ∣ k then (0 : ℚ) else 1) =
      1 - (if q ∣ i then 1 else 0) - (if q ∣ j then 1 else 0) - (if q ∣ k then 1 else 0) +
        2 * (if q ∣ i ∧ q ∣ j ∧ q ∣ k then 1 else 0) := by
  have hij : q ∣ i → q ∣ j → q ∣ k := fun hi hj ↦ by
    have hk : k = N - (i + j) := by omega
    rw [hk]
    exact Nat.dvd_sub hqN (dvd_add hi hj)
  have hik : q ∣ i → q ∣ k → q ∣ j := fun hi hk ↦ by
    have hj : j = N - (i + k) := by omega
    rw [hj]
    exact Nat.dvd_sub hqN (dvd_add hi hk)
  have hjk : q ∣ j → q ∣ k → q ∣ i := fun hj hk ↦ by
    have hi : i = N - (j + k) := by omega
    rw [hi]
    exact Nat.dvd_sub hqN (dvd_add hj hk)
  by_cases hi : q ∣ i <;> by_cases hj : q ∣ j <;> by_cases hk : q ∣ k
  · simp [hi, hj, hk]; norm_num
  · exact absurd (hij hi hj) hk
  · exact absurd (hik hi hk) hj
  · simp [hi, hj, hk]
  · exact absurd (hjk hj hk) hi
  · simp [hi, hj, hk]
  · simp [hi, hj, hk]
  · simp [hi, hj, hk]

/-- Signed inclusion-exclusion weight `(1, -1, -1, -1, 2)` for the five local divisibility
branches on a triple `(i, j, k)` summing to a multiple of `q`. -/
def sieveWt (c : Fin 5) : ℚ :=
  match c with
  | 0 => 1
  | 1 => -1
  | 2 => -1
  | 3 => -1
  | 4 => 2

/-- Every inclusion-exclusion weight `sieveWt c` is $M$-integral for any modulus $M$. -/
theorem isModIntegral_sieveWt (M : ℕ) (c : Fin 5) :
    Rat.IsModIntegral M (sieveWt c) := by
  fin_cases c <;> simp [sieveWt]

private def sieveCond (q i j k : ℕ) (c : Fin 5) : Prop :=
  match c with
  | 0 => True
  | 1 => q ∣ i
  | 2 => q ∣ j
  | 3 => q ∣ k
  | 4 => q ∣ i ∧ q ∣ j ∧ q ∣ k

private instance instDecidableSieveCond (q i j k : ℕ) (c : Fin 5) :
    Decidable (sieveCond q i j k c) :=
  match c with
  | 0 => isTrue trivial
  | 1 => inferInstanceAs (Decidable (q ∣ i))
  | 2 => inferInstanceAs (Decidable (q ∣ j))
  | 3 => inferInstanceAs (Decidable (q ∣ k))
  | 4 => inferInstanceAs (Decidable (q ∣ i ∧ q ∣ j ∧ q ∣ k))

private lemma sum_fin5_sieveWt_eq (q i j k : ℕ) :
    (∑ c : Fin 5, if sieveCond q i j k c then sieveWt c else 0) =
      1 - (if q ∣ i then 1 else 0) - (if q ∣ j then 1 else 0) - (if q ∣ k then 1 else 0) +
        2 * (if q ∣ i ∧ q ∣ j ∧ q ∣ k then 1 else 0) := by
  rw [Fin.sum_univ_five]
  simp only [sieveCond, sieveWt, ↓reduceIte]
  by_cases hi : q ∣ i <;> by_cases hj : q ∣ j <;> by_cases hk : q ∣ k <;> simp [hi, hj, hk];
    ring

private lemma finset_prod_coprime_dvd_iff {ι : Type*} (s : Finset ι) {g : ι → ℕ}
    (hg_prime : ∀ a ∈ s, (g a).Prime) (hg_inj : Set.InjOn g s) {m : ℕ} :
    (∏ a ∈ s, g a) ∣ m ↔ ∀ a ∈ s, g a ∣ m := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha]
    have haP : (g a).Prime := hg_prime a (Finset.mem_insert_self a s)
    have hsP : ∀ b ∈ s, (g b).Prime := fun b hb ↦ hg_prime b (Finset.mem_insert_of_mem hb)
    have hsInj : Set.InjOn g s := hg_inj.mono (Finset.subset_insert a s)
    have haCop : (g a).Coprime (∏ b ∈ s, g b) := Nat.Coprime.prod_right fun b hb ↦
      (Nat.coprime_primes haP (hsP b hb)).mpr fun hEq ↦ ha
        (hg_inj (Finset.mem_insert_self a s) (Finset.mem_insert_of_mem hb) hEq ▸ hb)
    have hMulDvd : (g a * ∏ b ∈ s, g b) ∣ m ↔ g a ∣ m ∧ (∏ b ∈ s, g b) ∣ m :=
      ⟨fun h ↦ ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
        fun ⟨h1, h2⟩ ↦ haCop.mul_dvd_of_dvd_of_dvd h1 h2⟩
    rw [hMulDvd, ih hsP hsInj]
    constructor
    · rintro ⟨haD, hsD⟩ b hb
      rcases Finset.mem_insert.mp hb with rfl | hb'
      · exact haD
      · exact hsD b hb'
    · intro hAll
      exact ⟨hAll a (Finset.mem_insert_self a s),
        fun b hb ↦ hAll b (Finset.mem_insert_of_mem hb)⟩

/-- Products of distinct primes indexed by disjoint finite sets are coprime. -/
lemma prod_filter_disjoint_coprime {ι : Type*} (s₁ s₂ : Finset ι)
    (hDisj : Disjoint s₁ s₂)
    {g : ι → ℕ} (hg_prime : ∀ a, (g a).Prime) (hg_inj : Function.Injective g) :
    (∏ a ∈ s₁, g a).Coprime (∏ b ∈ s₂, g b) :=
  Nat.Coprime.prod_left fun a ha ↦ Nat.Coprime.prod_right fun b hb ↦
    (Nat.coprime_primes (hg_prime a) (hg_prime b)).mpr fun hEq ↦
      Finset.disjoint_left.mp hDisj ha (hg_inj hEq ▸ hb)

private lemma localSieveFactor_eq_sum_fin5 {q : ℕ} (hq : q ≠ 0) :
    localSieveFactor q =
      sieveWt 0 + sieveWt 1 / (q : ℚ) + sieveWt 2 / (q : ℚ) +
        sieveWt 3 / (q : ℚ) ^ 3 + sieveWt 4 / (q : ℚ) ^ 4 := by
  have hqQ : (q : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hq
  rw [localSieveFactor_def]
  simp only [sieveWt]
  field_simp [hqQ]; ring

/-- Expansion of $\prod_{q \in \{2, \dots, n\}} (1 - \frac{2}{p_q})(1 - \frac{1}{p_q^3})$ for
nonzero integers $p_1, \dots, p_n$ into the five-choice sum of symmetric rational triple weights. -/
theorem prod_localSieveFactor_eq_triple_sum {n : ℕ} (hn : 1 ≤ n) {p : Fin n → ℕ}
    (hp0 : ∀ i, p i ≠ 0) :
    (∏ q ∈ otherIndices n hn, localSieveFactor (p q)) =
      ∑ f : {q : Fin n // q ∈ otherIndices n hn} → Fin 5,
        (∏ q : {q : Fin n // q ∈ otherIndices n hn}, sieveWt (f q)) /
          ((∏ q ∈ Finset.univ.filter (fun q : {q : Fin n // q ∈ otherIndices n hn} ↦
            f q = 4), p q.1 : ℕ) : ℚ) ^ 4 *
          (((∏ q ∈ Finset.univ.filter (fun q : {q : Fin n // q ∈ otherIndices n hn} ↦
              f q = 1), p q.1 : ℕ) : ℚ) ^ 2 *
            ((∏ q ∈ Finset.univ.filter (fun q : {q : Fin n // q ∈ otherIndices n hn} ↦
              f q = 2), p q.1 : ℕ) : ℚ) ^ 2 +
            ((∏ q ∈ Finset.univ.filter (fun q : {q : Fin n // q ∈ otherIndices n hn} ↦
              f q = 2), p q.1 : ℕ) : ℚ) ^ 2 *
            ((∏ q ∈ Finset.univ.filter (fun q : {q : Fin n // q ∈ otherIndices n hn} ↦
              f q = 3), p q.1 : ℕ) : ℚ) ^ 2 +
            ((∏ q ∈ Finset.univ.filter (fun q : {q : Fin n // q ∈ otherIndices n hn} ↦
              f q = 3), p q.1 : ℕ) : ℚ) ^ 2 *
            ((∏ q ∈ Finset.univ.filter (fun q : {q : Fin n // q ∈ otherIndices n hn} ↦
              f q = 1), p q.1 : ℕ) : ℚ) ^ 2) /
          (3 * (((∏ q ∈ Finset.univ.filter (fun q : {q : Fin n // q ∈ otherIndices n hn} ↦
              f q = 1), p q.1 : ℕ) : ℚ) *
            ((∏ q ∈ Finset.univ.filter (fun q : {q : Fin n // q ∈ otherIndices n hn} ↦
              f q = 2), p q.1 : ℕ) : ℚ) *
            ((∏ q ∈ Finset.univ.filter (fun q : {q : Fin n // q ∈ otherIndices n hn} ↦
              f q = 3), p q.1 : ℕ) : ℚ)) ^ 3) := by
  classical
  let ι := {q : Fin n // q ∈ otherIndices n hn}
  let g1 : ι → Fin 5 → ℚ := fun q c ↦ match c with
    | 0 => sieveWt 0
    | 1 => sieveWt 1 / (p q.1 : ℚ)
    | 2 => sieveWt 2 / (p q.1 : ℚ)
    | 3 => sieveWt 3 / (p q.1 : ℚ) ^ 3
    | 4 => sieveWt 4 / (p q.1 : ℚ) ^ 4
  let g2 : ι → Fin 5 → ℚ := fun q c ↦ match c with
    | 0 => sieveWt 0
    | 1 => sieveWt 1 / (p q.1 : ℚ) ^ 3
    | 2 => sieveWt 2 / (p q.1 : ℚ)
    | 3 => sieveWt 3 / (p q.1 : ℚ)
    | 4 => sieveWt 4 / (p q.1 : ℚ) ^ 4
  let g3 : ι → Fin 5 → ℚ := fun q c ↦ match c with
    | 0 => sieveWt 0
    | 1 => sieveWt 1 / (p q.1 : ℚ)
    | 2 => sieveWt 2 / (p q.1 : ℚ) ^ 3
    | 3 => sieveWt 3 / (p q.1 : ℚ)
    | 4 => sieveWt 4 / (p q.1 : ℚ) ^ 4
  have hL : ∀ (g : ι → Fin 5 → ℚ),
      (∀ q : ι, ∑ c : Fin 5, g q c = localSieveFactor (p q.1)) →
      (∏ q ∈ otherIndices n hn, localSieveFactor (p q)) =
        ∑ f : ι → Fin 5, ∏ q : ι, g q (f q) := by
    intro g hg
    rw [← Finset.prod_attach (otherIndices n hn) (fun q ↦ localSieveFactor (p q))]
    change (∏ q : ι, localSieveFactor (p q.1)) = _
    rw [Finset.prod_congr rfl fun q _ ↦ (hg q).symm, Fintype.prod_sum]
  have hg1 : ∀ q : ι, ∑ c : Fin 5, g1 q c = localSieveFactor (p q.1) := fun q ↦ by
    rw [Fin.sum_univ_five, localSieveFactor_eq_sum_fin5 (hp0 q.1)]
  have hg2 : ∀ q : ι, ∑ c : Fin 5, g2 q c = localSieveFactor (p q.1) := fun q ↦ by
    have hqQ : (p q.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp0 q.1)
    rw [Fin.sum_univ_five, localSieveFactor_def]; simp only [g2, sieveWt]; field_simp [hqQ]; ring
  have hg3 : ∀ q : ι, ∑ c : Fin 5, g3 q c = localSieveFactor (p q.1) := fun q ↦ by
    have hqQ : (p q.1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (hp0 q.1)
    rw [Fin.sum_univ_five, localSieveFactor_def]; simp only [g3, sieveWt]; field_simp [hqQ]; ring
  have h1 := hL g1 hg1
  have h2 := hL g2 hg2
  have h3 := hL g3 hg3
  have hSum3 : 3 * (∏ q ∈ otherIndices n hn, localSieveFactor (p q)) =
      ∑ f : ι → Fin 5, ((∏ q : ι, g1 q (f q)) + (∏ q : ι, g2 q (f q)) +
        (∏ q : ι, g3 q (f q))) := by
    rw [Finset.sum_add_distrib, Finset.sum_add_distrib, ← h1, ← h2, ← h3]; ring
  have hTerm : ∀ f : ι → Fin 5,
      ((∏ q : ι, g1 q (f q)) + (∏ q : ι, g2 q (f q)) + (∏ q : ι, g3 q (f q))) / 3 =
        (∏ q : ι, sieveWt (f q)) /
          ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 4), p q.1 : ℕ) : ℚ) ^ 4 *
          (((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 1), p q.1 : ℕ) : ℚ) ^ 2 *
            ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 2), p q.1 : ℕ) : ℚ) ^ 2 +
            ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 2), p q.1 : ℕ) : ℚ) ^ 2 *
            ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 3), p q.1 : ℕ) : ℚ) ^ 2 +
            ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 3), p q.1 : ℕ) : ℚ) ^ 2 *
            ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 1), p q.1 : ℕ) : ℚ) ^ 2) /
          (3 * (((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 1), p q.1 : ℕ) : ℚ) *
            ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 2), p q.1 : ℕ) : ℚ) *
            ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 3), p q.1 : ℕ) : ℚ)) ^ 3) := by
    intro f
    set d0 : ℚ := ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 4), p q.1 : ℕ) : ℚ)
    set d1 : ℚ := ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 1), p q.1 : ℕ) : ℚ)
    set d2 : ℚ := ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 2), p q.1 : ℕ) : ℚ)
    set d3 : ℚ := ((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 3), p q.1 : ℕ) : ℚ)
    have hd0 : d0 ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun q _ ↦ hp0 q.1)
    have hd1 : d1 ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun q _ ↦ hp0 q.1)
    have hd2 : d2 ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun q _ ↦ hp0 q.1)
    have hd3 : d3 ≠ 0 := Nat.cast_ne_zero.mpr (Finset.prod_ne_zero_iff.mpr fun q _ ↦ hp0 q.1)
    have hFactor : ∀ (e0 e1 e2 e3 : ℕ) (g : ι → Fin 5 → ℚ),
        (∀ q : ι, g q (f q) = sieveWt (f q) *
          match f q with
          | 0 => 1
          | 1 => ((p q.1 : ℚ) ^ e1)⁻¹
          | 2 => ((p q.1 : ℚ) ^ e2)⁻¹
          | 3 => ((p q.1 : ℚ) ^ e3)⁻¹
          | 4 => ((p q.1 : ℚ) ^ e0)⁻¹) →
        ∏ q : ι, g q (f q) =
          (∏ q : ι, sieveWt (f q)) * (d0 ^ e0 * d1 ^ e1 * d2 ^ e2 * d3 ^ e3)⁻¹ := by
      intro e0 e1 e2 e3 g hg
      rw [Finset.prod_congr rfl fun q _ ↦ hg q, Finset.prod_mul_distrib]
      congr 1
      have hSplit : ∀ c : Fin 5, ∀ e : ℕ,
          (∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = c), ((p q.1 : ℚ) ^ e)⁻¹) =
            (((∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = c), p q.1 : ℕ) : ℚ) ^ e)⁻¹ := by
        intro c e
        rw [Nat.cast_prod, ← Finset.prod_pow, ← Finset.prod_inv_distrib]
      have hPart : (∏ q : ι, match f q with
            | 0 => (1 : ℚ)
            | 1 => ((p q.1 : ℚ) ^ e1)⁻¹
            | 2 => ((p q.1 : ℚ) ^ e2)⁻¹
            | 3 => ((p q.1 : ℚ) ^ e3)⁻¹
            | 4 => ((p q.1 : ℚ) ^ e0)⁻¹) =
          (∏ c : Fin 5, ∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = c),
            match c with
            | 0 => (1 : ℚ)
            | 1 => ((p q.1 : ℚ) ^ e1)⁻¹
            | 2 => ((p q.1 : ℚ) ^ e2)⁻¹
            | 3 => ((p q.1 : ℚ) ^ e3)⁻¹
            | 4 => ((p q.1 : ℚ) ^ e0)⁻¹) := by
        rw [← Finset.prod_fiberwise_of_maps_to (g := f) (t := Finset.univ)
          (fun q _ ↦ Finset.mem_univ (f q))]
        refine Finset.prod_congr rfl fun c _ ↦ Finset.prod_congr rfl fun q hq ↦ ?_
        rw [(Finset.mem_filter.mp hq).2]
      rw [hPart, Fin.prod_univ_five]
      simp only [Finset.prod_const_one, one_mul, hSplit 1 e1, hSplit 2 e2, hSplit 3 e3, hSplit 4 e0]
      dsimp only [d0, d1, d2, d3]; ring
    have hf1 := hFactor 4 1 1 3 g1 fun q ↦ by
      generalize f q = c; fin_cases c <;> simp [g1, div_eq_mul_inv]
    have hf2 := hFactor 4 3 1 1 g2 fun q ↦ by
      generalize f q = c; fin_cases c <;> simp [g2, div_eq_mul_inv]
    have hf3 := hFactor 4 1 3 1 g3 fun q ↦ by
      generalize f q = c; fin_cases c <;> simp [g3, div_eq_mul_inv]
    rw [hf1, hf2, hf3]
    field_simp [hd0, hd1, hd2, hd3]
  calc ∏ q ∈ otherIndices n hn, localSieveFactor (p q)
      = (3 * ∏ q ∈ otherIndices n hn, localSieveFactor (p q)) / 3 := by ring
    _ = (∑ f : ι → Fin 5,
          ((∏ q : ι, g1 q (f q)) + (∏ q : ι, g2 q (f q)) + (∏ q : ι, g3 q (f q)))) / 3 := by
        rw [hSum3]
    _ = ∑ f : ι → Fin 5,
          ((∏ q : ι, g1 q (f q)) + (∏ q : ι, g2 q (f q)) + (∏ q : ι, g3 q (f q))) / 3 := by
        rw [Finset.sum_div]
    _ = _ := Finset.sum_congr rfl fun f _ ↦ hTerm f

/-- Exact inclusion-exclusion decomposition of `zSum (∏ i, p i ^ r i)` for distinct primes
$p_1, \dots, p_n$ and exponents $r_i \ge 1$ into five-choice `divZSum` terms. -/
theorem sieve_exact_zSum {n : ℕ} (hn : 1 ≤ n) {p r : Fin n → ℕ}
    (hp_prime : ∀ i, (p i).Prime) (hp_inj : Function.Injective p) (hr_pos : ∀ i, 1 ≤ r i) :
    zSum (∏ i : Fin n, p i ^ r i) =
      ∑ f : {q : Fin n // q ∈ otherIndices n hn} → Fin 5,
        ((∏ q : {q : Fin n // q ∈ otherIndices n hn}, sieveWt (f q)) /
          ((∏ q ∈ Finset.univ.filter (fun q : {q : Fin n // q ∈ otherIndices n hn} ↦
            f q = 4), p q.1 : ℕ) : ℚ) ^ 3) *
          divZSum
            (p ⟨0, hn⟩ ^ r ⟨0, hn⟩ *
              ((∏ q ∈ otherIndices n hn, p q ^ r q) /
                (∏ q ∈ Finset.univ.filter (fun q : {q : Fin n // q ∈ otherIndices n hn} ↦
                  f q = 4), p q.1)))
            (p ⟨0, hn⟩)
            (∏ q ∈ Finset.univ.filter (fun q : {q : Fin n // q ∈ otherIndices n hn} ↦
              f q = 1), p q.1)
            (∏ q ∈ Finset.univ.filter (fun q : {q : Fin n // q ∈ otherIndices n hn} ↦
              f q = 2), p q.1)
            (∏ q ∈ Finset.univ.filter (fun q : {q : Fin n // q ∈ otherIndices n hn} ↦
              f q = 3), p q.1) := by
  classical
  let ι := {q : Fin n // q ∈ otherIndices n hn}
  set p₁ := p ⟨0, hn⟩
  set r₁ := r ⟨0, hn⟩
  set K := ∏ q ∈ otherIndices n hn, p q ^ r q
  set N := ∏ i : Fin n, p i ^ r i
  have hNK : N = p₁ ^ r₁ * K := by
    rw [show N = ∏ i ∈ Finset.univ, p i ^ r i from rfl,
      ← Finset.mul_prod_erase _ _ (Finset.mem_univ (⟨0, hn⟩ : Fin n))]
    rfl
  have hD0_dvd_K : ∀ f : ι → Fin 5,
      (∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 4), p q.1) ∣ K := by
    intro f
    have hSub : (∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 4), p q.1) ∣
        ∏ q ∈ otherIndices n hn, p q := by
      rw [← Finset.prod_attach (otherIndices n hn) p]
      exact Finset.prod_dvd_prod_of_subset _ _ _ (Finset.filter_subset _ _)
    refine dvd_trans hSub ?_
    exact Finset.prod_dvd_prod_of_dvd _ _ fun q _ ↦
      dvd_pow_self _ (Nat.ne_of_gt (hr_pos q))
  have hZSplit : zSum N = ∑ t ∈ restrictedZTriples N p₁,
      ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹ *
        ∏ q ∈ otherIndices n hn,
          (1 - (if p q ∣ t.1 then 1 else 0) - (if p q ∣ t.2.1 then 1 else 0) -
            (if p q ∣ t.2.2 then 1 else 0) +
            2 * (if p q ∣ t.1 ∧ p q ∣ t.2.1 ∧ p q ∣ t.2.2 then 1 else 0)) := by
    rw [zSum_def]
    have hFilter : (restrictedZTriples N p₁).filter
        (fun t ↦ ∀ q ∈ otherIndices n hn, ¬ p q ∣ t.1 ∧ ¬ p q ∣ t.2.1 ∧ ¬ p q ∣ t.2.2) =
        zTriples N := by
      ext ⟨i, j, k⟩
      rw [Finset.mem_filter, zTriples_def, mem_restrictedZTriples, mem_restrictedZTriples]
      constructor
      · rintro ⟨⟨hi, hj, hk, hSum, ci, cj, ck⟩, hAll⟩
        refine ⟨hi, hj, hk, hSum,
          (coprime_prod_of_prime_dvd_iff hn hp_prime hr_pos).mpr ⟨ci, fun q hq ↦ (hAll q hq).1⟩,
          (coprime_prod_of_prime_dvd_iff hn hp_prime hr_pos).mpr ⟨cj, fun q hq ↦ (hAll q hq).2.1⟩,
          (coprime_prod_of_prime_dvd_iff hn hp_prime hr_pos).mpr
            ⟨ck, fun q hq ↦ (hAll q hq).2.2⟩⟩
      · rintro ⟨hi, hj, hk, hSum, ci, cj, ck⟩
        exact ⟨⟨hi, hj, hk, hSum,
          (coprime_prod_of_prime_dvd_iff hn hp_prime hr_pos).mp ci |>.1,
          (coprime_prod_of_prime_dvd_iff hn hp_prime hr_pos).mp cj |>.1,
          (coprime_prod_of_prime_dvd_iff hn hp_prime hr_pos).mp ck |>.1⟩,
          fun q hq ↦ ⟨(coprime_prod_of_prime_dvd_iff hn hp_prime hr_pos).mp ci |>.2 q hq,
            (coprime_prod_of_prime_dvd_iff hn hp_prime hr_pos).mp cj |>.2 q hq,
            (coprime_prod_of_prime_dvd_iff hn hp_prime hr_pos).mp ck |>.2 q hq⟩⟩
    rw [← hFilter, Finset.sum_filter]
    refine Finset.sum_congr rfl fun t ht ↦ ?_
    have hSum := (mem_restrictedZTriples.mp ht).2.2.2.1
    have hProd : (∏ q ∈ otherIndices n hn,
          (1 - (if p q ∣ t.1 then 1 else 0) - (if p q ∣ t.2.1 then 1 else 0) -
            (if p q ∣ t.2.2 then 1 else 0) +
            2 * (if p q ∣ t.1 ∧ p q ∣ t.2.1 ∧ p q ∣ t.2.2 then 1 else 0))) =
        ∏ q ∈ otherIndices n hn, if p q ∣ t.1 ∨ p q ∣ t.2.1 ∨ p q ∣ t.2.2 then (0 : ℚ) else 1 := by
      refine Finset.prod_congr rfl fun q hq ↦ ?_
      have hqN : p q ∣ N := dvd_trans (dvd_pow_self _ (Nat.ne_of_gt (hr_pos q)))
        (Finset.dvd_prod_of_mem _ (Finset.mem_univ _))
      exact (indicator_coprime_triple hqN hSum).symm
    rw [hProd]
    split_ifs with hAll
    · have hOne : (∏ q ∈ otherIndices n hn,
          if p q ∣ t.1 ∨ p q ∣ t.2.1 ∨ p q ∣ t.2.2 then (0 : ℚ) else 1) = 1 :=
        Finset.prod_eq_one fun q hq ↦ by
          have ⟨h1, h2, h3⟩ := hAll q hq
          simp [h1, h2, h3]
      rw [hOne, mul_one]
    · push Not at hAll
      obtain ⟨q, hq, hOr⟩ := hAll
      have hZero : (∏ q ∈ otherIndices n hn,
          if p q ∣ t.1 ∨ p q ∣ t.2.1 ∨ p q ∣ t.2.2 then (0 : ℚ) else 1) = 0 :=
        Finset.prod_eq_zero hq (by
          by_cases h1 : p q ∣ t.1 <;> by_cases h2 : p q ∣ t.2.1 <;>
            by_cases h3 : p q ∣ t.2.2 <;> simp_all)
      rw [hZero, mul_zero]
  rw [hZSplit]
  have hExpand : ∀ t ∈ restrictedZTriples N p₁,
      ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹ *
        (∏ q ∈ otherIndices n hn,
          (1 - (if p q ∣ t.1 then 1 else 0) - (if p q ∣ t.2.1 then 1 else 0) -
            (if p q ∣ t.2.2 then 1 else 0) +
            2 * (if p q ∣ t.1 ∧ p q ∣ t.2.1 ∧ p q ∣ t.2.2 then 1 else 0))) =
      ∑ f : ι → Fin 5,
        (∏ q : ι, sieveWt (f q)) *
          (if ∀ q : ι, sieveCond (p q.1) t.1 t.2.1 t.2.2 (f q)
            then ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹ else 0) := by
    intro t _
    rw [← Finset.prod_coe_sort (otherIndices n hn)
      (fun q ↦ 1 - (if p q ∣ t.1 then (1 : ℚ) else 0) - (if p q ∣ t.2.1 then 1 else 0) -
        (if p q ∣ t.2.2 then 1 else 0) +
        2 * (if p q ∣ t.1 ∧ p q ∣ t.2.1 ∧ p q ∣ t.2.2 then 1 else 0))]
    have hP : (∏ q : ι, (1 - (if p q.1 ∣ t.1 then (1 : ℚ) else 0) -
          (if p q.1 ∣ t.2.1 then 1 else 0) - (if p q.1 ∣ t.2.2 then 1 else 0) +
          2 * (if p q.1 ∣ t.1 ∧ p q.1 ∣ t.2.1 ∧ p q.1 ∣ t.2.2 then 1 else 0))) =
        ∑ f : ι → Fin 5,
          ∏ q : ι, (if sieveCond (p q.1) t.1 t.2.1 t.2.2 (f q) then sieveWt (f q) else 0) := by
      rw [Finset.prod_congr rfl fun q _ ↦ (sum_fin5_sieveWt_eq (p q.1) t.1 t.2.1 t.2.2).symm,
        Fintype.prod_sum]
    rw [hP, Finset.mul_sum]
    refine Finset.sum_congr rfl fun f _ ↦ ?_
    split_ifs with hCond
    · rw [Finset.prod_congr rfl fun q _ ↦ by
        split_ifs with hq
        · rfl
        · exact absurd (hCond q) hq]
      ring
    · push Not at hCond
      obtain ⟨q₀, hq₀⟩ := hCond
      rw [Finset.prod_eq_zero (Finset.mem_univ q₀) (by simp only [hq₀, ↓reduceIte]),
        mul_zero, mul_zero]
  rw [Finset.sum_congr rfl hExpand, Finset.sum_comm]
  refine Finset.sum_congr rfl fun f _ ↦ ?_
  rw [← Finset.mul_sum, ← Finset.sum_filter]
  set D₀ : ℕ := ∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 4), p q.1
  set d₁ : ℕ := ∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 1), p q.1
  set d₂ : ℕ := ∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 2), p q.1
  set d₃ : ℕ := ∏ q ∈ Finset.univ.filter (fun q : ι ↦ f q = 3), p q.1
  have hD0Pos : 0 < D₀ := Finset.prod_pos fun q _ ↦ (hp_prime q.1).pos
  have hD0Cop : D₀.Coprime p₁ := Nat.Coprime.prod_left fun q _ ↦
    (Nat.coprime_primes (hp_prime q.1) (hp_prime ⟨0, hn⟩)).mpr
      (hp_inj.ne (mem_otherIndices.mp q.2))
  have hgInj : Function.Injective (fun q : ι ↦ p q.1) := fun a b hEq ↦
    Subtype.ext (hp_inj hEq)
  have hFiltIff : ∀ t : ℕ × ℕ × ℕ,
      (∀ q : ι, sieveCond (p q.1) t.1 t.2.1 t.2.2 (f q)) ↔
        (D₀ * d₁ ∣ t.1 ∧ D₀ * d₂ ∣ t.2.1 ∧ D₀ * d₃ ∣ t.2.2) := fun t ↦ by
    have hpAll : ∀ s : Finset ι, ∀ q ∈ s, (p q.1).Prime := fun _ q _ ↦ hp_prime q.1
    have hInjS : ∀ s : Finset ι, Set.InjOn (fun q : ι ↦ p q.1) s :=
      fun _ ↦ hgInj.injOn
    have hD0C1 : D₀.Coprime d₁ := prod_filter_disjoint_coprime _ _
      (Finset.disjoint_filter.mpr fun _ _ h4 h1 ↦ absurd (h4.symm.trans h1) (by decide))
      (fun q ↦ hp_prime q.1) hgInj
    have hD0C2 : D₀.Coprime d₂ := prod_filter_disjoint_coprime _ _
      (Finset.disjoint_filter.mpr fun _ _ h4 h2 ↦ absurd (h4.symm.trans h2) (by decide))
      (fun q ↦ hp_prime q.1) hgInj
    have hD0C3 : D₀.Coprime d₃ := prod_filter_disjoint_coprime _ _
      (Finset.disjoint_filter.mpr fun _ _ h4 h3 ↦ absurd (h4.symm.trans h3) (by decide))
      (fun q ↦ hp_prime q.1) hgInj
    have hMulIff : ∀ {a b m : ℕ}, a.Coprime b → (a * b ∣ m ↔ a ∣ m ∧ b ∣ m) :=
      fun hc ↦ ⟨fun h ↦ ⟨dvd_trans (dvd_mul_right _ _) h, dvd_trans (dvd_mul_left _ _) h⟩,
        fun ⟨h1, h2⟩ ↦ hc.mul_dvd_of_dvd_of_dvd h1 h2⟩
    rw [hMulIff hD0C1, hMulIff hD0C2, hMulIff hD0C3]
    dsimp only [D₀, d₁, d₂, d₃]
    rw [finset_prod_coprime_dvd_iff _ (hpAll _) (hInjS _),
      finset_prod_coprime_dvd_iff _ (hpAll _) (hInjS _),
      finset_prod_coprime_dvd_iff _ (hpAll _) (hInjS _),
      finset_prod_coprime_dvd_iff _ (hpAll _) (hInjS _),
      finset_prod_coprime_dvd_iff _ (hpAll _) (hInjS _),
      finset_prod_coprime_dvd_iff _ (hpAll _) (hInjS _)]
    simp only [Finset.mem_filter, Finset.mem_univ, true_and]
    constructor
    · intro hAll
      refine ⟨⟨fun q h4 ↦ by have h := hAll q; rw [h4] at h; exact h.1,
          fun q h1 ↦ by have h := hAll q; rwa [h1] at h⟩,
        ⟨fun q h4 ↦ by have h := hAll q; rw [h4] at h; exact h.2.1,
          fun q h2 ↦ by have h := hAll q; rwa [h2] at h⟩,
        ⟨fun q h4 ↦ by have h := hAll q; rw [h4] at h; exact h.2.2,
          fun q h3 ↦ by have h := hAll q; rwa [h3] at h⟩⟩
    · rintro ⟨⟨h41, h1⟩, ⟨h42, h2⟩, ⟨h43, h3⟩⟩ q
      match hfq : f q with
      | 0 => trivial
      | 1 => exact h1 q hfq
      | 2 => exact h2 q hfq
      | 3 => exact h3 q hfq
      | 4 => exact ⟨h41 q hfq, h42 q hfq, h43 q hfq⟩
  have hDivK : N / D₀ = p₁ ^ r₁ * (K / D₀) := by
    rw [hNK, Nat.mul_div_assoc _ (hD0_dvd_K f)]
  have hBijSum : (∑ t ∈ (restrictedZTriples N p₁).filter
        (fun t ↦ ∀ q : ι, sieveCond (p q.1) t.1 t.2.1 t.2.2 (f q)),
        ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹) =
      ((D₀ : ℚ) ^ 3)⁻¹ * divZSum (p₁ ^ r₁ * (K / D₀)) p₁ d₁ d₂ d₃ := by
    rw [divZSum_def, Finset.mul_sum, ← hDivK]
    refine Finset.sum_bij'
      (fun t _ ↦ (t.1 / D₀, t.2.1 / D₀, t.2.2 / D₀))
      (fun u _ ↦ (D₀ * u.1, D₀ * u.2.1, D₀ * u.2.2))
      (fun t ht ↦ ?_) (fun u hu ↦ ?_) (fun t ht ↦ ?_) (fun u hu ↦ ?_) (fun t ht ↦ ?_)
    · rw [Finset.mem_filter, mem_restrictedZTriples, hFiltIff] at ht
      obtain ⟨⟨ht1, ht2, ht3, hSum, c1, c2, c3⟩, ⟨⟨x1, hx1⟩, ⟨x2, hx2⟩, ⟨x3, hx3⟩⟩⟩ := ht
      have hdvd1 : D₀ ∣ t.1 := ⟨d₁ * x1, by rw [hx1, mul_assoc]⟩
      have hdvd2 : D₀ ∣ t.2.1 := ⟨d₂ * x2, by rw [hx2, mul_assoc]⟩
      have hdvd3 : D₀ ∣ t.2.2 := ⟨d₃ * x3, by rw [hx3, mul_assoc]⟩
      rw [mem_divZTriples]
      refine ⟨Nat.div_pos (Nat.le_of_dvd ht1 hdvd1) hD0Pos,
        Nat.div_pos (Nat.le_of_dvd ht2 hdvd2) hD0Pos,
        Nat.div_pos (Nat.le_of_dvd ht3 hdvd3) hD0Pos, ?_,
        c1.coprime_dvd_left (Nat.div_dvd_of_dvd hdvd1),
        c2.coprime_dvd_left (Nat.div_dvd_of_dvd hdvd2),
        c3.coprime_dvd_left (Nat.div_dvd_of_dvd hdvd3),
        ⟨x1, by rw [hx1, mul_assoc, Nat.mul_div_cancel_left _ hD0Pos]⟩,
        ⟨x2, by rw [hx2, mul_assoc, Nat.mul_div_cancel_left _ hD0Pos]⟩,
        ⟨x3, by rw [hx3, mul_assoc, Nat.mul_div_cancel_left _ hD0Pos]⟩⟩
      rw [← Nat.mul_right_inj hD0Pos.ne', mul_add, mul_add,
        Nat.mul_div_cancel' hdvd1, Nat.mul_div_cancel' hdvd2, Nat.mul_div_cancel' hdvd3, hSum,
        Nat.mul_div_cancel' (hNK ▸ dvd_mul_of_dvd_right (hD0_dvd_K f) _)]
    · rw [mem_divZTriples] at hu
      obtain ⟨hu1, hu2, hu3, hSum, cu1, cu2, cu3, ⟨a, ha⟩, ⟨b, hb⟩, ⟨c, hc⟩⟩ := hu
      rw [Finset.mem_filter, mem_restrictedZTriples, hFiltIff]
      refine ⟨⟨Nat.mul_pos hD0Pos hu1, Nat.mul_pos hD0Pos hu2, Nat.mul_pos hD0Pos hu3, ?_,
        hD0Cop.mul_left cu1, hD0Cop.mul_left cu2, hD0Cop.mul_left cu3⟩,
        ⟨a, by rw [ha]; ring⟩, ⟨b, by rw [hb]; ring⟩, ⟨c, by rw [hc]; ring⟩⟩
      calc D₀ * u.1 + D₀ * u.2.1 + D₀ * u.2.2
          = D₀ * (u.1 + u.2.1 + u.2.2) := by ring
        _ = D₀ * (N / D₀) := by rw [hSum]
        _ = N := Nat.mul_div_cancel' (hNK ▸ dvd_mul_of_dvd_right (hD0_dvd_K f) _)
    · rw [Finset.mem_filter, hFiltIff] at ht
      obtain ⟨_, d1t, d2t, d3t⟩ := ht
      ext <;> dsimp only <;>
        exact Nat.mul_div_cancel' (dvd_trans (dvd_mul_right D₀ _) (by assumption))
    · ext <;> dsimp only <;> exact Nat.mul_div_cancel_left _ hD0Pos
    · rw [Finset.mem_filter, hFiltIff] at ht
      obtain ⟨_, d1t, d2t, d3t⟩ := ht
      have h1 : t.1 = D₀ * (t.1 / D₀) :=
        (Nat.mul_div_cancel' (dvd_trans (dvd_mul_right D₀ _) d1t)).symm
      have h2 : t.2.1 = D₀ * (t.2.1 / D₀) :=
        (Nat.mul_div_cancel' (dvd_trans (dvd_mul_right D₀ _) d2t)).symm
      have h3 : t.2.2 = D₀ * (t.2.2 / D₀) :=
        (Nat.mul_div_cancel' (dvd_trans (dvd_mul_right D₀ _) d3t)).symm
      conv_lhs => rw [h1, h2, h3]
      push_cast; ring
  rw [hBijSum, div_eq_mul_inv, mul_assoc]

/-! ### Section B: Single-Prime Inclusion-Exclusion and `S - T` Reduction -/

/-- Exact inclusion-exclusion identity for a prime divisor $q \mid M$ with $p_1 \mid M$ and
$\gcd(q, p_1) = 1$, expressing the complement of the $q$-coprime part of `restrictedZSum M p₁` in
terms of the inner reciprocal sum and `restrictedZSum (M / q) p₁`. -/
theorem restrictedZSum_sub_sieve_two_prime {M p₁ q : ℕ} (hp : p₁.Prime) (hpM : p₁ ∣ M)
    (hq : q.Prime) (hqM : q ∣ M) (hqCop : q.Coprime p₁) :
    restrictedZSum M p₁ -
      ∑ t ∈ (restrictedZTriples M p₁).filter
          (fun t ↦ ¬ q ∣ t.1 ∧ ¬ q ∣ t.2.1 ∧ ¬ q ∣ t.2.2),
        ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹ =
      3 * ∑ a ∈ coprimeIoo (M / q) p₁, ((M - a * q : ℕ) : ℚ)⁻¹ *
        ∑ i ∈ (Finset.Ioo 0 (a * q)).filter
          (fun i ↦ i.Coprime p₁ ∧ (a * q - i).Coprime p₁),
          ((i : ℚ) * ((a * q - i : ℕ) : ℚ))⁻¹ -
      2 * ((q : ℚ) ^ 3)⁻¹ * restrictedZSum (M / q) p₁ := by
  obtain ⟨K, rfl⟩ := hqM
  have hDivK : (q * K) / q = K := Nat.mul_div_cancel_left K hq.pos
  rw [hDivK]
  have hInd : ∀ t ∈ restrictedZTriples (q * K) p₁,
      (if ¬ (¬ q ∣ t.1 ∧ ¬ q ∣ t.2.1 ∧ ¬ q ∣ t.2.2) then (1 : ℚ) else 0) =
        (if q ∣ t.1 then 1 else 0) + (if q ∣ t.2.1 then 1 else 0) +
          (if q ∣ t.2.2 then 1 else 0) -
          2 * (if q ∣ t.1 ∧ q ∣ t.2.1 ∧ q ∣ t.2.2 then 1 else 0) := by
    intro t ht
    have hSum := (mem_restrictedZTriples.mp ht).2.2.2.1
    have hI := indicator_coprime_triple (dvd_mul_right q K) hSum
    by_cases h1 : q ∣ t.1 <;> by_cases h2 : q ∣ t.2.1 <;> by_cases h3 : q ∣ t.2.2 <;>
      simp_all; linarith
  have hSub : restrictedZSum (q * K) p₁ -
      ∑ t ∈ (restrictedZTriples (q * K) p₁).filter
          (fun t ↦ ¬ q ∣ t.1 ∧ ¬ q ∣ t.2.1 ∧ ¬ q ∣ t.2.2),
        ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹ =
      ∑ t ∈ restrictedZTriples (q * K) p₁,
        (if ¬ (¬ q ∣ t.1 ∧ ¬ q ∣ t.2.1 ∧ ¬ q ∣ t.2.2) then (1 : ℚ) else 0) *
          ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹ := by
    have hSplit : ∀ t : ℕ × ℕ × ℕ,
        ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹ =
          (if ¬ (¬ q ∣ t.1 ∧ ¬ q ∣ t.2.1 ∧ ¬ q ∣ t.2.2) then (1 : ℚ) else 0) *
            ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹ +
          (if ¬ q ∣ t.1 ∧ ¬ q ∣ t.2.1 ∧ ¬ q ∣ t.2.2
            then ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹ else 0) := fun t ↦ by
      split_ifs <;> ring
    have hFilt : (∑ t ∈ restrictedZTriples (q * K) p₁,
          if ¬ q ∣ t.1 ∧ ¬ q ∣ t.2.1 ∧ ¬ q ∣ t.2.2
            then ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹ else 0) =
        ∑ t ∈ (restrictedZTriples (q * K) p₁).filter
            (fun t ↦ ¬ q ∣ t.1 ∧ ¬ q ∣ t.2.1 ∧ ¬ q ∣ t.2.2),
          ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹ :=
      (Finset.sum_filter (fun (t : ℕ × ℕ × ℕ) ↦ ¬ q ∣ t.1 ∧ ¬ q ∣ t.2.1 ∧ ¬ q ∣ t.2.2)
        (fun (t : ℕ × ℕ × ℕ) ↦ ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹)).symm
    rw [restrictedZSum_def, Finset.sum_congr rfl fun t _ ↦ hSplit t, Finset.sum_add_distrib,
      hFilt, add_sub_cancel_right]
  rw [hSub, Finset.sum_congr rfl fun t ht ↦ by rw [hInd t ht]]
  simp only [sub_mul, add_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  have hSym12 : (∑ t ∈ restrictedZTriples (q * K) p₁,
        (if q ∣ t.2.1 then (1 : ℚ) else 0) * ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹) =
      ∑ t ∈ restrictedZTriples (q * K) p₁,
        (if q ∣ t.1 then (1 : ℚ) else 0) * ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹ :=
    Finset.sum_bij' (fun t _ ↦ (t.2.1, t.1, t.2.2)) (fun t _ ↦ (t.2.1, t.1, t.2.2))
      (fun t ht ↦ by
        obtain ⟨h1, h2, h3, hS, c1, c2, c3⟩ := mem_restrictedZTriples.mp ht
        exact mem_restrictedZTriples.mpr ⟨h2, h1, h3, by dsimp only; omega, c2, c1, c3⟩)
      (fun t ht ↦ by
        obtain ⟨h1, h2, h3, hS, c1, c2, c3⟩ := mem_restrictedZTriples.mp ht
        exact mem_restrictedZTriples.mpr ⟨h2, h1, h3, by dsimp only; omega, c2, c1, c3⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ by dsimp only; ring)
  have hSym13 : (∑ t ∈ restrictedZTriples (q * K) p₁,
        (if q ∣ t.2.2 then (1 : ℚ) else 0) * ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹) =
      ∑ t ∈ restrictedZTriples (q * K) p₁,
        (if q ∣ t.1 then (1 : ℚ) else 0) * ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹ :=
    Finset.sum_bij' (fun t _ ↦ (t.2.2, t.2.1, t.1)) (fun t _ ↦ (t.2.2, t.2.1, t.1))
      (fun t ht ↦ by
        obtain ⟨h1, h2, h3, hS, c1, c2, c3⟩ := mem_restrictedZTriples.mp ht
        exact mem_restrictedZTriples.mpr ⟨h3, h2, h1, by dsimp only; omega, c3, c2, c1⟩)
      (fun t ht ↦ by
        obtain ⟨h1, h2, h3, hS, c1, c2, c3⟩ := mem_restrictedZTriples.mp ht
        exact mem_restrictedZTriples.mpr ⟨h3, h2, h1, by dsimp only; omega, c3, c2, c1⟩)
      (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun _ _ ↦ by dsimp only; ring)
  rw [hSym12, hSym13]
  have hDvd3 : (∑ t ∈ restrictedZTriples (q * K) p₁,
        (if q ∣ t.1 then (1 : ℚ) else 0) * ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹) =
      ∑ a ∈ coprimeIoo K p₁, ((q * K - a * q : ℕ) : ℚ)⁻¹ *
        ∑ i ∈ (Finset.Ioo 0 (a * q)).filter
          (fun i ↦ i.Coprime p₁ ∧ (a * q - i).Coprime p₁),
          ((i : ℚ) * ((a * q - i : ℕ) : ℚ))⁻¹ := by
    have hSwap : (∑ t ∈ restrictedZTriples (q * K) p₁,
          (if q ∣ t.1 then (1 : ℚ) else 0) * ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹) =
        ∑ t ∈ (restrictedZTriples (q * K) p₁).filter (fun t ↦ q ∣ t.2.2),
          ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹ := by
      rw [Finset.sum_filter]
      refine Finset.sum_bij' (fun t _ ↦ (t.2.2, t.2.1, t.1)) (fun t _ ↦ (t.2.2, t.2.1, t.1))
        (fun t ht ↦ by
          obtain ⟨h1, h2, h3, hS, c1, c2, c3⟩ := mem_restrictedZTriples.mp ht
          exact mem_restrictedZTriples.mpr ⟨h3, h2, h1, by dsimp only; omega, c3, c2, c1⟩)
        (fun t ht ↦ by
          obtain ⟨h1, h2, h3, hS, c1, c2, c3⟩ := mem_restrictedZTriples.mp ht
          exact mem_restrictedZTriples.mpr ⟨h3, h2, h1, by dsimp only; omega, c3, c2, c1⟩)
        (fun _ _ ↦ rfl) (fun _ _ ↦ rfl) (fun t _ ↦ by dsimp only; split_ifs <;> ring)
    rw [hSwap]
    set inner : ℕ → Finset (ℕ × ℕ × ℕ) := fun a ↦
      ((Finset.Ioo 0 (a * q)).filter (fun i ↦ i.Coprime p₁ ∧ (a * q - i).Coprime p₁)).image
        fun i ↦ (i, a * q - i, q * K - a * q)
    have hBij : (restrictedZTriples (q * K) p₁).filter (fun t ↦ q ∣ t.2.2) =
        (coprimeIoo K p₁).biUnion inner := by
      ext ⟨i, j, k⟩
      rw [Finset.mem_filter, mem_restrictedZTriples, Finset.mem_biUnion]
      constructor
      · rintro ⟨⟨hi, hj, hk, hSum, ci, cj, ck⟩, ⟨b, haEq⟩⟩
        dsimp only at hi hj hk hSum ci cj ck haEq
        subst haEq
        have hbPos : 0 < b := Nat.pos_of_ne_zero fun h0 ↦ by simp [h0] at hk
        have hqbLt : q * b < q * K := by omega
        have hbLt : b < K := Nat.lt_of_mul_lt_mul_left hqbLt
        set a := K - b
        have haPos : 0 < a := Nat.sub_pos_of_lt hbLt
        have haLt : a < K := Nat.sub_lt (by omega) hbPos
        have haqEq : a * q = i + j := by
          have h1 : a * q = q * K - q * b := by rw [mul_comm a q, Nat.mul_sub_left_distrib]
          omega
        have hpK : p₁ ∣ K := hqCop.symm.dvd_of_dvd_mul_left hpM
        have haCop : a.Coprime p₁ := by
          refine (hp.coprime_iff_not_dvd.mpr fun hpa ↦ ?_).symm
          have hpb : p₁ ∣ b := (Nat.dvd_add_right hpa).mp (by rwa [Nat.sub_add_cancel hbLt.le])
          exact hp.coprime_iff_not_dvd.mp (ck.coprime_dvd_left (dvd_mul_left b q)).symm hpb
        refine ⟨a, mem_coprimeIoo.mpr ⟨haPos, haLt, haCop⟩, ?_⟩
        rw [Finset.mem_image]
        refine ⟨i, Finset.mem_filter.mpr ⟨Finset.mem_Ioo.mpr ⟨hi, by omega⟩, ci, ?_⟩, ?_⟩
        · rwa [show a * q - i = j by omega]
        · refine Prod.ext rfl (Prod.ext (by dsimp only; omega) ?_)
          dsimp only; rw [haqEq]; omega
      · rintro ⟨a, ha, hMem⟩
        rw [mem_coprimeIoo] at ha
        obtain ⟨i₀, hi₀, hEq⟩ := Finset.mem_image.mp hMem
        rw [Finset.mem_filter, Finset.mem_Ioo] at hi₀
        obtain ⟨e1, e23⟩ := Prod.ext_iff.mp hEq
        obtain ⟨e2, e3⟩ := Prod.ext_iff.mp e23
        dsimp only at e1 e2 e3
        subst e1; subst e2; subst e3
        have haqLt : a * q < q * K := by
          rw [mul_comm a q]; exact Nat.mul_lt_mul_left hq.pos |>.mpr ha.2.1
        have hSubC : (q * K - a * q).Coprime p₁ := by
          refine (hp.coprime_iff_not_dvd.mpr fun hpd ↦ ?_).symm
          have hpaq : p₁ ∣ a * q := (Nat.dvd_add_right hpd).mp
            (by rw [Nat.sub_add_cancel haqLt.le]; exact hpM)
          exact hp.coprime_iff_not_dvd.mp (ha.2.2.mul_left hqCop).symm hpaq
        refine ⟨⟨hi₀.1.1, Nat.sub_pos_of_lt hi₀.1.2, Nat.sub_pos_of_lt haqLt,
          ?_, hi₀.2.1, hi₀.2.2, hSubC⟩,
          ⟨K - a, by rw [Nat.mul_sub_left_distrib, mul_comm a q]⟩⟩
        dsimp only; omega
    have hDisj : Set.PairwiseDisjoint (coprimeIoo K p₁ : Set ℕ) inner := by
      intro a₁ _ a₂ _ hne
      dsimp [Function.onFun]
      rw [Finset.disjoint_left]
      intro t ht1 ht2
      obtain ⟨i₁, _, hEq1⟩ := Finset.mem_image.mp ht1
      obtain ⟨i₂, _, hEq2⟩ := Finset.mem_image.mp ht2
      have h3 := congrArg (·.2.2) (hEq1.trans hEq2.symm)
      dsimp only at h3
      have ha₁ : a₁ * q < q * K := by
        rw [mul_comm]; exact Nat.mul_lt_mul_left hq.pos |>.mpr (mem_coprimeIoo.mp ‹a₁ ∈ _›).2.1
      have ha₂ : a₂ * q < q * K := by
        rw [mul_comm]; exact Nat.mul_lt_mul_left hq.pos |>.mpr (mem_coprimeIoo.mp ‹a₂ ∈ _›).2.1
      have : a₁ * q = a₂ * q := by omega
      exact hne (Nat.eq_of_mul_eq_mul_right hq.pos this)
    rw [hBij, Finset.sum_biUnion hDisj]
    refine Finset.sum_congr rfl fun a _ ↦ ?_
    have hInj : Set.InjOn (fun i ↦ (i, a * q - i, q * K - a * q))
        ((Finset.Ioo 0 (a * q)).filter (fun i ↦ i.Coprime p₁ ∧ (a * q - i).Coprime p₁)) := by
      intro i₁ _ i₂ _ hEq; exact congrArg (·.1) hEq
    rw [Finset.sum_image (fun i₁ hi₁ i₂ hi₂ h ↦ hInj hi₁ hi₂ h), Finset.mul_sum]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    dsimp only; ring
  have hAll3 : (∑ t ∈ restrictedZTriples (q * K) p₁,
        (if q ∣ t.1 ∧ q ∣ t.2.1 ∧ q ∣ t.2.2 then (1 : ℚ) else 0) *
          ((t.1 : ℚ) * (t.2.1 : ℚ) * (t.2.2 : ℚ))⁻¹) =
      ((q : ℚ) ^ 3)⁻¹ * restrictedZSum K p₁ := by
    rw [Finset.sum_congr rfl fun t _ ↦ by rw [ite_mul, one_mul, zero_mul],
      ← Finset.sum_filter, restrictedZSum_def, Finset.mul_sum]
    refine Finset.sum_bij'
      (fun t _ ↦ (t.1 / q, t.2.1 / q, t.2.2 / q))
      (fun u _ ↦ (q * u.1, q * u.2.1, q * u.2.2))
      (fun t ht ↦ ?_) (fun u hu ↦ ?_) (fun t ht ↦ ?_) (fun u hu ↦ ?_) (fun t ht ↦ ?_)
    · rw [Finset.mem_filter, mem_restrictedZTriples] at ht
      obtain ⟨⟨h1, h2, h3, hS, c1, c2, c3⟩, dq1, dq2, dq3⟩ := ht
      rw [mem_restrictedZTriples]
      refine ⟨Nat.div_pos (Nat.le_of_dvd h1 dq1) hq.pos,
        Nat.div_pos (Nat.le_of_dvd h2 dq2) hq.pos,
        Nat.div_pos (Nat.le_of_dvd h3 dq3) hq.pos, ?_,
        c1.coprime_dvd_left (Nat.div_dvd_of_dvd dq1),
        c2.coprime_dvd_left (Nat.div_dvd_of_dvd dq2),
        c3.coprime_dvd_left (Nat.div_dvd_of_dvd dq3)⟩
      rw [← Nat.mul_right_inj hq.pos.ne', mul_add, mul_add,
        Nat.mul_div_cancel' dq1, Nat.mul_div_cancel' dq2, Nat.mul_div_cancel' dq3, hS]
    · rw [mem_restrictedZTriples] at hu
      obtain ⟨h1, h2, h3, hS, c1, c2, c3⟩ := hu
      rw [Finset.mem_filter, mem_restrictedZTriples]
      refine ⟨⟨Nat.mul_pos hq.pos h1, Nat.mul_pos hq.pos h2, Nat.mul_pos hq.pos h3,
        by calc q * u.1 + q * u.2.1 + q * u.2.2 = q * (u.1 + u.2.1 + u.2.2) := by ring
          _ = q * K := by rw [hS],
        hqCop.mul_left c1, hqCop.mul_left c2, hqCop.mul_left c3⟩,
        dvd_mul_right _ _, dvd_mul_right _ _, dvd_mul_right _ _⟩
    · rw [Finset.mem_filter] at ht
      obtain ⟨_, dq1, dq2, dq3⟩ := ht
      ext <;> dsimp only
      · exact Nat.mul_div_cancel' dq1
      · exact Nat.mul_div_cancel' dq2
      · exact Nat.mul_div_cancel' dq3
    · ext <;> dsimp only <;> exact Nat.mul_div_cancel_left _ hq.pos
    · rw [Finset.mem_filter] at ht
      obtain ⟨_, dq1, dq2, dq3⟩ := ht
      have e1 : t.1 = q * (t.1 / q) := (Nat.mul_div_cancel' dq1).symm
      have e2 : t.2.1 = q * (t.2.1 / q) := (Nat.mul_div_cancel' dq2).symm
      have e3 : t.2.2 = q * (t.2.2 / q) := (Nat.mul_div_cancel' dq3).symm
      conv_lhs => rw [e1, e2, e3]
      push_cast; ring
  have hMul2 : (∑ x ∈ restrictedZTriples (q * K) p₁,
        (2 * if q ∣ x.1 ∧ q ∣ x.2.1 ∧ q ∣ x.2.2 then (1 : ℚ) else 0) *
          ((x.1 : ℚ) * (x.2.1 : ℚ) * (x.2.2 : ℚ))⁻¹) =
      2 * ∑ x ∈ restrictedZTriples (q * K) p₁,
        (if q ∣ x.1 ∧ q ∣ x.2.1 ∧ q ∣ x.2.2 then (1 : ℚ) else 0) *
          ((x.1 : ℚ) * (x.2.1 : ℚ) * (x.2.2 : ℚ))⁻¹ := by
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun x _ ↦ by ring
  rw [hDvd3, hMul2, hAll3]; ring

private lemma modInt_natCast_pow_inv {M k : ℕ} (hk0 : k ≠ 0) (hkC : k.Coprime M) (s : ℕ) :
    Rat.IsModIntegral M (((k : ℚ) ^ s)⁻¹) := by
  have hInv : Rat.IsModIntegral M ((k : ℚ)⁻¹) := by
    simpa using (Rat.isModIntegral_one M).div_natCast hk0 hkC
  simpa [inv_pow] using hInv.pow s

/-- Congruence reduction of the inner coprime reciprocal sum for $M$ divisible by $p_1^{r_1}$ and
a prime $q \mid M$ coprime to $p_1$ modulo $p_1^{r_1}$ to
$-\frac{2}{q^2} \bigl(S(q, M/q; p_1) - T(q, M/q; p_1)\bigr)$. -/
theorem section_three_st_bridge {M p₁ q r₁ : ℕ} (hp : p₁.Prime) (hr₁ : 1 ≤ r₁)
    (hpM : p₁ ^ r₁ ∣ M) (hq : q.Prime) (hqM : q ∣ M) (hqCop : q.Coprime p₁) :
    Rat.QModEq (p₁ ^ r₁)
      (∑ a ∈ coprimeIoo (M / q) p₁, ((M - a * q : ℕ) : ℚ)⁻¹ *
        ∑ i ∈ (Finset.Ioo 0 (a * q)).filter
          (fun i ↦ i.Coprime p₁ ∧ (a * q - i).Coprime p₁),
          ((i : ℚ) * ((a * q - i : ℕ) : ℚ))⁻¹)
      ((-2 / (q : ℚ) ^ 2) * (sSum q (M / q) p₁ - tSum q (M / q) p₁)) := by
  have : NeZero (p₁ ^ r₁) := ⟨pow_ne_zero r₁ hp.ne_zero⟩
  obtain ⟨K, rfl⟩ := hqM
  have hDivK : (q * K) / q = K := Nat.mul_div_cancel_left K hq.pos
  rw [hDivK]
  have hpPowK : p₁ ^ r₁ ∣ K := (hqCop.pow_right r₁).symm.dvd_of_dvd_mul_left hpM
  have hIntL : Rat.IsModIntegral (p₁ ^ r₁)
      (∑ a ∈ coprimeIoo K p₁, ((q * K - a * q : ℕ) : ℚ)⁻¹ *
        ∑ i ∈ (Finset.Ioo 0 (a * q)).filter
          (fun i ↦ i.Coprime p₁ ∧ (a * q - i).Coprime p₁),
          ((i : ℚ) * ((a * q - i : ℕ) : ℚ))⁻¹) := by
    refine Rat.isModIntegral_sum _ _ fun a ha ↦ ?_
    rw [mem_coprimeIoo] at ha
    have haqLt : a * q < q * K := by
      rw [mul_comm]; exact Nat.mul_lt_mul_left hq.pos |>.mpr ha.2.1
    have hSubCop : (q * K - a * q).Coprime (p₁ ^ r₁) := by
      refine Nat.Coprime.pow_right r₁ ?_
      refine (hp.coprime_iff_not_dvd.mpr fun hpd ↦ ?_).symm
      have hpPow1 : p₁ ∣ q * K := dvd_trans (dvd_pow_self _ (Nat.ne_of_gt hr₁)) hpM
      exact hp.coprime_iff_not_dvd.mp (ha.2.2.mul_left hqCop).symm
        ((Nat.dvd_add_right hpd).mp (by rw [Nat.sub_add_cancel haqLt.le]; exact hpPow1))
    refine ((modInt_natCast_pow_inv (Nat.sub_pos_of_lt haqLt).ne' hSubCop 1).congr
      (by simp)).mul (Rat.isModIntegral_sum _ _ fun i hi ↦ ?_)
    rw [Finset.mem_filter, Finset.mem_Ioo] at hi
    have hi0 : i ≠ 0 := hi.1.1.ne'
    have hj0 : a * q - i ≠ 0 := (Nat.sub_pos_of_lt hi.1.2).ne'
    simpa [Nat.cast_mul] using modInt_natCast_pow_inv (mul_ne_zero hi0 hj0)
      ((hi.2.1.mul_left hi.2.2).pow_right r₁) 1
  have hIntR : Rat.IsModIntegral (p₁ ^ r₁)
      ((-2 / (q : ℚ) ^ 2) * (sSum q K p₁ - tSum q K p₁)) := by
    have h2q : Rat.IsModIntegral (p₁ ^ r₁) (-2 / (q : ℚ) ^ 2) := by
      rw [show (-2 : ℚ) / (q : ℚ) ^ 2 = (-2 : ℚ) / (((q ^ 2 : ℕ) : ℚ)) by push_cast; rfl]
      exact (Rat.isModIntegral_natCast _ 2).neg.div_natCast (pow_ne_zero 2 hq.ne_zero)
        ((hqCop.pow_left 2).pow_right r₁)
    have hSInt : Rat.IsModIntegral (p₁ ^ r₁) (sSum q K p₁) :=
      (isModIntegral_sSum q K p₁).pow_right r₁
    have hTInt : Rat.IsModIntegral (p₁ ^ r₁) (tSum q K p₁) :=
      (isModIntegral_tSum hqCop).pow_right r₁
    exact h2q.mul (Rat.IsModIntegral.sub hSInt hTInt)
  rw [Rat.qModEq_iff_zmodOf_eq hIntL hIntR]
  have hModEq : ∀ a ∈ coprimeIoo K p₁,
      ((q * K - a * q : ℕ) : ZMod (p₁ ^ r₁))⁻¹ = -((a * q : ℕ) : ZMod (p₁ ^ r₁))⁻¹ := by
    intro a ha
    rw [mem_coprimeIoo] at ha
    have haqLt : a * q < q * K := by
      rw [mul_comm]; exact Nat.mul_lt_mul_left hq.pos |>.mpr ha.2.1
    have hZ : ((q * K - a * q : ℕ) : ZMod (p₁ ^ r₁)) = -((a * q : ℕ) : ZMod (p₁ ^ r₁)) := by
      rw [Nat.cast_sub haqLt.le, Nat.cast_mul q K,
        (ZMod.natCast_eq_zero_iff K (p₁ ^ r₁)).mpr hpPowK, mul_zero, zero_sub]
    rw [hZ]
    exact ZMod.inv_eq_of_mul_eq_one (p₁ ^ r₁) _ _ (by
      rw [neg_mul_neg, ZMod.mul_inv_of_unit _
        (isUnit_zmod_of_coprime ((ha.2.2.mul_left hqCop).pow_right r₁))])
  have hInnerEq : ∀ a ∈ coprimeIoo K p₁,
      (∑ i ∈ (Finset.Ioo 0 (a * q)).filter
          (fun i ↦ i.Coprime p₁ ∧ (a * q - i).Coprime p₁),
          ((i : ZMod (p₁ ^ r₁))⁻¹ * ((a * q - i : ℕ) : ZMod (p₁ ^ r₁))⁻¹)) =
        ((a * q : ℕ) : ZMod (p₁ ^ r₁))⁻¹ * (2 *
          (∑ i ∈ coprimeIoo (a * q) p₁, (i : ZMod (p₁ ^ r₁))⁻¹ -
            ∑ i ∈ (Finset.Ioo 0 (a * q)).filter (fun i ↦ i ≡ a * q [MOD p₁]),
              (i : ZMod (p₁ ^ r₁))⁻¹)) := by
    intro a ha
    rw [mem_coprimeIoo] at ha
    set S := (Finset.Ioo 0 (a * q)).filter (fun i ↦ i.Coprime p₁ ∧ (a * q - i).Coprime p₁)
    have hUnitAQ : IsUnit ((a * q : ℕ) : ZMod (p₁ ^ r₁)) :=
      isUnit_zmod_of_coprime ((ha.2.2.mul_left hqCop).pow_right r₁)
    have hSym : ∑ i ∈ S, (i : ZMod (p₁ ^ r₁))⁻¹ =
        ∑ i ∈ S, ((a * q - i : ℕ) : ZMod (p₁ ^ r₁))⁻¹ :=
      Finset.sum_bij' (fun i _ ↦ a * q - i) (fun j _ ↦ a * q - j)
        (fun i hi ↦ by
          rw [Finset.mem_filter, Finset.mem_Ioo] at hi ⊢
          refine ⟨⟨Nat.sub_pos_of_lt hi.1.2, Nat.sub_lt (by omega) hi.1.1⟩, hi.2.2, ?_⟩
          simpa [Nat.sub_sub_self hi.1.2.le] using hi.2.1)
        (fun j hj ↦ by
          rw [Finset.mem_filter, Finset.mem_Ioo] at hj ⊢
          refine ⟨⟨Nat.sub_pos_of_lt hj.1.2, Nat.sub_lt (by omega) hj.1.1⟩, hj.2.2, ?_⟩
          simpa [Nat.sub_sub_self hj.1.2.le] using hj.2.1)
        (fun i hi ↦ by
          rw [Finset.mem_filter, Finset.mem_Ioo] at hi
          exact Nat.sub_sub_self hi.1.2.le)
        (fun j hj ↦ by
          rw [Finset.mem_filter, Finset.mem_Ioo] at hj
          exact Nat.sub_sub_self hj.1.2.le)
        (fun i hi ↦ by
          rw [Finset.mem_filter, Finset.mem_Ioo] at hi
          rw [Nat.sub_sub_self hi.1.2.le])
    have hMulAQ : ((a * q : ℕ) : ZMod (p₁ ^ r₁)) *
          (∑ i ∈ S, (i : ZMod (p₁ ^ r₁))⁻¹ * ((a * q - i : ℕ) : ZMod (p₁ ^ r₁))⁻¹) =
        2 * ∑ i ∈ S, (i : ZMod (p₁ ^ r₁))⁻¹ := by
      rw [Finset.mul_sum]
      calc ∑ i ∈ S, ((a * q : ℕ) : ZMod (p₁ ^ r₁)) *
              ((i : ZMod (p₁ ^ r₁))⁻¹ * ((a * q - i : ℕ) : ZMod (p₁ ^ r₁))⁻¹)
          = ∑ i ∈ S, ((i : ZMod (p₁ ^ r₁)) + ((a * q - i : ℕ) : ZMod (p₁ ^ r₁))) *
              ((i : ZMod (p₁ ^ r₁))⁻¹ * ((a * q - i : ℕ) : ZMod (p₁ ^ r₁))⁻¹) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.mem_filter, Finset.mem_Ioo] at hi
            rw [← Nat.cast_add, Nat.add_sub_cancel' hi.1.2.le]
        _ = ∑ i ∈ S, (((a * q - i : ℕ) : ZMod (p₁ ^ r₁))⁻¹ + (i : ZMod (p₁ ^ r₁))⁻¹) := by
            refine Finset.sum_congr rfl fun i hi ↦ ?_
            rw [Finset.mem_filter, Finset.mem_Ioo] at hi
            have ui := isUnit_zmod_of_coprime (hi.2.1.pow_right r₁)
            have uj := isUnit_zmod_of_coprime (hi.2.2.pow_right r₁)
            calc ((i : ZMod (p₁ ^ r₁)) + ((a * q - i : ℕ) : ZMod (p₁ ^ r₁))) *
                  ((i : ZMod (p₁ ^ r₁))⁻¹ * ((a * q - i : ℕ) : ZMod (p₁ ^ r₁))⁻¹)
                = ((i : ZMod (p₁ ^ r₁)) * (i : ZMod (p₁ ^ r₁))⁻¹) *
                    ((a * q - i : ℕ) : ZMod (p₁ ^ r₁))⁻¹ +
                  (i : ZMod (p₁ ^ r₁))⁻¹ *
                    (((a * q - i : ℕ) : ZMod (p₁ ^ r₁)) *
                      ((a * q - i : ℕ) : ZMod (p₁ ^ r₁))⁻¹) := by ring
              _ = ((a * q - i : ℕ) : ZMod (p₁ ^ r₁))⁻¹ + (i : ZMod (p₁ ^ r₁))⁻¹ := by
                    rw [ZMod.mul_inv_of_unit _ ui, ZMod.mul_inv_of_unit _ uj, one_mul, mul_one]
        _ = ∑ i ∈ S, ((a * q - i : ℕ) : ZMod (p₁ ^ r₁))⁻¹ + ∑ i ∈ S, (i : ZMod (p₁ ^ r₁))⁻¹ :=
            Finset.sum_add_distrib
        _ = 2 * ∑ i ∈ S, (i : ZMod (p₁ ^ r₁))⁻¹ := by rw [← hSym]; ring
    have hSDiff : S = coprimeIoo (a * q) p₁ \
        (Finset.Ioo 0 (a * q)).filter (fun i ↦ i ≡ a * q [MOD p₁]) := by
      ext i
      simp only [S, Finset.mem_sdiff, Finset.mem_filter, Finset.mem_Ioo, mem_coprimeIoo]
      constructor
      · rintro ⟨⟨hi0, hiaq⟩, ci, cj⟩
        refine ⟨⟨hi0, hiaq, ci⟩, fun ⟨_, hMod⟩ ↦ ?_⟩
        have hdvd : p₁ ∣ a * q - i := (Nat.modEq_iff_dvd' hiaq.le).mp hMod
        exact hp.coprime_iff_not_dvd.mp cj.symm hdvd
      · rintro ⟨⟨hi0, hiaq, ci⟩, hNotMod⟩
        refine ⟨⟨hi0, hiaq⟩, ci, ?_⟩
        refine (hp.coprime_iff_not_dvd.mpr fun hdvd ↦ hNotMod ⟨⟨hi0, hiaq⟩, ?_⟩).symm
        exact (Nat.modEq_iff_dvd' hiaq.le).mpr hdvd
    have hSubSet : (Finset.Ioo 0 (a * q)).filter (fun i ↦ i ≡ a * q [MOD p₁]) ⊆
        coprimeIoo (a * q) p₁ := by
      intro i hi
      rw [Finset.mem_filter, Finset.mem_Ioo] at hi
      rw [mem_coprimeIoo]
      refine ⟨hi.1.1, hi.1.2, (hp.coprime_iff_not_dvd.mpr fun hpi ↦ ?_).symm⟩
      have hpd : p₁ ∣ a * q - i := (Nat.modEq_iff_dvd' hi.1.2.le).mp hi.2
      have haq : p₁ ∣ a * q := (Nat.sub_add_cancel hi.1.2.le) ▸ dvd_add hpd hpi
      exact hp.coprime_iff_not_dvd.mp (ha.2.2.mul_left hqCop).symm haq
    have hSumDiff : ∑ i ∈ S, (i : ZMod (p₁ ^ r₁))⁻¹ =
        ∑ i ∈ coprimeIoo (a * q) p₁, (i : ZMod (p₁ ^ r₁))⁻¹ -
          ∑ i ∈ (Finset.Ioo 0 (a * q)).filter (fun i ↦ i ≡ a * q [MOD p₁]),
            (i : ZMod (p₁ ^ r₁))⁻¹ := by
      rw [hSDiff, Finset.sum_sdiff_eq_sub hSubSet]
    calc ∑ i ∈ S, (i : ZMod (p₁ ^ r₁))⁻¹ * ((a * q - i : ℕ) : ZMod (p₁ ^ r₁))⁻¹
        = ((a * q : ℕ) : ZMod (p₁ ^ r₁))⁻¹ *
            (((a * q : ℕ) : ZMod (p₁ ^ r₁)) *
              ∑ i ∈ S, (i : ZMod (p₁ ^ r₁))⁻¹ * ((a * q - i : ℕ) : ZMod (p₁ ^ r₁))⁻¹) := by
          rw [← mul_assoc, ZMod.inv_mul_of_unit _ hUnitAQ, one_mul]
      _ = ((a * q : ℕ) : ZMod (p₁ ^ r₁))⁻¹ * (2 * ∑ i ∈ S, (i : ZMod (p₁ ^ r₁))⁻¹) := by
          rw [hMulAQ]
      _ = _ := by rw [hSumDiff]
  have hLHS : Rat.zmodOf (p₁ ^ r₁)
      (∑ a ∈ coprimeIoo K p₁, ((q * K - a * q : ℕ) : ℚ)⁻¹ *
        ∑ i ∈ (Finset.Ioo 0 (a * q)).filter
          (fun i ↦ i.Coprime p₁ ∧ (a * q - i).Coprime p₁),
          ((i : ℚ) * ((a * q - i : ℕ) : ℚ))⁻¹) =
      ∑ a ∈ coprimeIoo K p₁, -((a * q : ℕ) : ZMod (p₁ ^ r₁))⁻¹ *
        (((a * q : ℕ) : ZMod (p₁ ^ r₁))⁻¹ * (2 *
          (∑ i ∈ coprimeIoo (a * q) p₁, (i : ZMod (p₁ ^ r₁))⁻¹ -
            ∑ i ∈ (Finset.Ioo 0 (a * q)).filter (fun i ↦ i ≡ a * q [MOD p₁]),
              (i : ZMod (p₁ ^ r₁))⁻¹))) := by
    rw [Rat.zmodOf_sum]
    · refine Finset.sum_congr rfl fun a ha ↦ ?_
      have haM := mem_coprimeIoo.mp ha
      have haqLt : a * q < q * K := by
        rw [mul_comm]; exact Nat.mul_lt_mul_left hq.pos |>.mpr haM.2.1
      have hSubCop : (q * K - a * q).Coprime (p₁ ^ r₁) := by
        refine Nat.Coprime.pow_right r₁ ((hp.coprime_iff_not_dvd.mpr fun hpd ↦ ?_).symm)
        have hpPow1 : p₁ ∣ q * K := dvd_trans (dvd_pow_self _ (Nat.ne_of_gt hr₁)) hpM
        exact hp.coprime_iff_not_dvd.mp (haM.2.2.mul_left hqCop).symm
          ((Nat.dvd_add_right hpd).mp ((Nat.sub_add_cancel haqLt.le).symm ▸ hpPow1))
      have hIntA : Rat.IsModIntegral (p₁ ^ r₁) (((q * K - a * q : ℕ) : ℚ)⁻¹) := by
        simpa using (modInt_natCast_pow_inv (Nat.sub_pos_of_lt haqLt).ne' hSubCop 1)
      have hIntB : Rat.IsModIntegral (p₁ ^ r₁)
          (∑ i ∈ (Finset.Ioo 0 (a * q)).filter
            (fun i ↦ i.Coprime p₁ ∧ (a * q - i).Coprime p₁),
            ((i : ℚ) * ((a * q - i : ℕ) : ℚ))⁻¹) :=
        Rat.isModIntegral_sum _ _ fun i hi ↦ by
          rw [Finset.mem_filter, Finset.mem_Ioo] at hi
          simpa [Nat.cast_mul] using modInt_natCast_pow_inv
            (mul_ne_zero hi.1.1.ne' (Nat.sub_pos_of_lt hi.1.2).ne')
            ((hi.2.1.mul_left hi.2.2).pow_right r₁) 1
      rw [zmodOf_mul hIntA hIntB,
        show (((q * K - a * q : ℕ) : ℚ)⁻¹) = ((1 : ℤ) : ℚ) / ((q * K - a * q : ℕ) : ℚ) by simp,
        zmodOf_div_of_coprime (Nat.sub_pos_of_lt haqLt).ne' hSubCop, Int.cast_one, one_mul,
        hModEq a ha, Rat.zmodOf_sum]
      · rw [← hInnerEq a ha]
        congr 1; refine Finset.sum_congr rfl fun i hi ↦ ?_
        rw [Finset.mem_filter, Finset.mem_Ioo] at hi
        rw [show ((i : ℚ) * ((a * q - i : ℕ) : ℚ))⁻¹ =
            ((1 : ℤ) : ℚ) / ((i * (a * q - i) : ℕ) : ℚ) by push_cast; simp,
          zmodOf_div_of_coprime (mul_ne_zero hi.1.1.ne' (Nat.sub_pos_of_lt hi.1.2).ne')
            ((hi.2.1.mul_left hi.2.2).pow_right r₁),
          Int.cast_one, one_mul, Nat.cast_mul, mul_comm (i : ZMod (p₁ ^ r₁))]
        exact ZMod.inv_eq_of_mul_eq_one (p₁ ^ r₁) _ _ (by
          have ui := isUnit_zmod_of_coprime (hi.2.1.pow_right r₁)
          have uj := isUnit_zmod_of_coprime (hi.2.2.pow_right r₁)
          calc ((a * q - i : ℕ) : ZMod (p₁ ^ r₁)) * (i : ZMod (p₁ ^ r₁)) *
                ((i : ZMod (p₁ ^ r₁))⁻¹ * ((a * q - i : ℕ) : ZMod (p₁ ^ r₁))⁻¹)
              = ((i : ZMod (p₁ ^ r₁)) * (i : ZMod (p₁ ^ r₁))⁻¹) *
                (((a * q - i : ℕ) : ZMod (p₁ ^ r₁)) * ((a * q - i : ℕ) : ZMod (p₁ ^ r₁))⁻¹) := by
                  ring
            _ = 1 := by rw [ZMod.mul_inv_of_unit _ ui, ZMod.mul_inv_of_unit _ uj, one_mul])
      · intro i hi
        rw [Finset.mem_filter, Finset.mem_Ioo] at hi
        simpa [Nat.cast_mul] using modInt_natCast_pow_inv
          (mul_ne_zero hi.1.1.ne' (Nat.sub_pos_of_lt hi.1.2).ne')
          ((hi.2.1.mul_left hi.2.2).pow_right r₁) 1
    · intro a ha
      rw [mem_coprimeIoo] at ha
      have haqLt : a * q < q * K := by
        rw [mul_comm]; exact Nat.mul_lt_mul_left hq.pos |>.mpr ha.2.1
      have hSubCop : (q * K - a * q).Coprime (p₁ ^ r₁) := by
        refine Nat.Coprime.pow_right r₁ ((hp.coprime_iff_not_dvd.mpr fun hpd ↦ ?_).symm)
        have hpPow1 : p₁ ∣ q * K := dvd_trans (dvd_pow_self _ (Nat.ne_of_gt hr₁)) hpM
        exact hp.coprime_iff_not_dvd.mp (ha.2.2.mul_left hqCop).symm
          ((Nat.dvd_add_right hpd).mp (by rw [Nat.sub_add_cancel haqLt.le]; exact hpPow1))
      refine ((modInt_natCast_pow_inv (Nat.sub_pos_of_lt haqLt).ne' hSubCop 1).congr
        (by simp)).mul (Rat.isModIntegral_sum _ _ fun i hi ↦ ?_)
      rw [Finset.mem_filter, Finset.mem_Ioo] at hi
      simpa [Nat.cast_mul] using modInt_natCast_pow_inv
        (mul_ne_zero hi.1.1.ne' (Nat.sub_pos_of_lt hi.1.2).ne')
        ((hi.2.1.mul_left hi.2.2).pow_right r₁) 1
  have hpQ : ∀ r₀, r₀.Prime → r₀ ∣ p₁ ^ r₁ → r₀ = p₁ := fun r₀ hr₀ hrd ↦
    (hp.dvd_iff_eq hr₀.ne_one).mp (hr₀.dvd_of_dvd_pow hrd) |>.symm
  have hRHS : Rat.zmodOf (p₁ ^ r₁) ((-2 / (q : ℚ) ^ 2) * (sSum q K p₁ - tSum q K p₁)) =
      (-2 * ((q : ZMod (p₁ ^ r₁))⁻¹) ^ 2) *
        (Rat.zmodOf (p₁ ^ r₁) (sSum q K p₁) - Rat.zmodOf (p₁ ^ r₁) (tSum q K p₁)) := by
    have h2q : Rat.IsModIntegral (p₁ ^ r₁) (-2 / (q : ℚ) ^ 2) := by
      rw [show (-2 : ℚ) / (q : ℚ) ^ 2 = (-2 : ℚ) / (((q ^ 2 : ℕ) : ℚ)) by push_cast; rfl]
      exact (Rat.isModIntegral_natCast _ 2).neg.div_natCast (pow_ne_zero 2 hq.ne_zero)
        ((hqCop.pow_left 2).pow_right r₁)
    have hSInt : Rat.IsModIntegral (p₁ ^ r₁) (sSum q K p₁) :=
      (isModIntegral_sSum q K p₁).pow_right r₁
    have hTInt : Rat.IsModIntegral (p₁ ^ r₁) (tSum q K p₁) :=
      (isModIntegral_tSum hqCop).pow_right r₁
    rw [zmodOf_mul h2q (Rat.IsModIntegral.sub hSInt hTInt), zmodOf_sub hSInt hTInt,
      show (-2 : ℚ) / (q : ℚ) ^ 2 = ((-2 : ℤ) : ℚ) / ((q ^ 2 : ℕ) : ℚ) by push_cast; rfl,
      zmodOf_div_of_coprime (pow_ne_zero 2 hq.ne_zero) ((hqCop.pow_left 2).pow_right r₁)]
    push_cast
    have hInvSq : ((q : ZMod (p₁ ^ r₁)) ^ 2)⁻¹ = ((q : ZMod (p₁ ^ r₁))⁻¹) ^ 2 :=
      ZMod.inv_eq_of_mul_eq_one (p₁ ^ r₁) _ _ (by
        have uq := isUnit_zmod_of_coprime (hqCop.pow_right r₁)
        rw [← mul_pow, ZMod.mul_inv_of_unit _ uq, one_pow])
    rw [hInvSq]
  rw [hLHS, hRHS, zmodOf_sSum_eq hpQ, zmodOf_tSum_eq hp hqCop hpQ,
    mul_sub, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun a ha ↦ ?_
  rw [mem_coprimeIoo] at ha
  have ua := isUnit_zmod_of_coprime (ha.2.2.pow_right r₁)
  have uq := isUnit_zmod_of_coprime (hqCop.pow_right r₁)
  have hAQInv : ((a * q : ℕ) : ZMod (p₁ ^ r₁))⁻¹ =
      (a : ZMod (p₁ ^ r₁))⁻¹ * (q : ZMod (p₁ ^ r₁))⁻¹ :=
    ZMod.inv_eq_of_mul_eq_one (p₁ ^ r₁) _ _ (by
      push_cast
      calc (a : ZMod (p₁ ^ r₁)) * (q : ZMod (p₁ ^ r₁)) *
            ((a : ZMod (p₁ ^ r₁))⁻¹ * (q : ZMod (p₁ ^ r₁))⁻¹)
          = ((a : ZMod (p₁ ^ r₁)) * (a : ZMod (p₁ ^ r₁))⁻¹) *
            ((q : ZMod (p₁ ^ r₁)) * (q : ZMod (p₁ ^ r₁))⁻¹) := by ring
        _ = 1 := by rw [ZMod.mul_inv_of_unit _ ua, ZMod.mul_inv_of_unit _ uq, one_mul])
  rw [hAQInv]; ring

private lemma restrictedZSum_pow_mul_modEq {p₁ r₁ m : ℕ} (hp₁ : p₁.Prime) (hodd₁ : Odd p₁)
    (hr₁ : 1 ≤ r₁) :
    Rat.QModEq (p₁ ^ r₁) (restrictedZSum (p₁ ^ r₁ * m) p₁)
      (-2 * (p₁ : ℚ) ^ (r₁ - 1) * (m : ℚ) * bernoulli (p₁ - 3)) := by
  rw [← divZSum_one_one_one]
  have h := divZSum_pow_modEq_bernoulli hp₁ hodd₁ hr₁ zero_lt_one zero_lt_one zero_lt_one
    (Nat.coprime_one_left 1) (Nat.coprime_one_left 1) (Nat.coprime_one_left 1)
    (Nat.coprime_one_left p₁) (Nat.coprime_one_left p₁) (Nat.coprime_one_left p₁)
    (by simp : 1 * 1 * 1 ∣ m)
  exact h.congr rfl (by norm_num)

/-- Direct derivation of the two-prime congruence for a prime $p_1 \ge 5$, a prime $p_2 \ne p_1$,
and exponents $r_1, r_2 \ge 1$ via `restrictedZSum_sub_sieve_two_prime`, `section_three_st_bridge`,
`sSum_pow_modEq_bernoulli`, and `tSum_pow_modEq_bernoulli`:
$$Z(p_1^{r_1} p_2^{r_2}) \equiv 2 (2 - p_2)\left(1 - \frac{1}{p_2^3}\right)
  p_1^{r_1 - 1} p_2^{r_2 - 1} B_{p_1 - 3} \pmod{p_1^{r_1}}.$$ -/
theorem corollary_two_via_st_bridge {p₁ p₂ r₁ r₂ : ℕ} (hp₁ : p₁.Prime) (hp₁5 : 5 ≤ p₁)
    (hp₂ : p₂.Prime) (hne : p₁ ≠ p₂) (hr₁ : 1 ≤ r₁) (hr₂ : 1 ≤ r₂) :
    Rat.QModEq (p₁ ^ r₁) (zSum (p₁ ^ r₁ * p₂ ^ r₂))
      (2 * (2 - (p₂ : ℚ)) * (1 - 1 / (p₂ : ℚ) ^ 3) * (p₁ : ℚ) ^ (r₁ - 1) *
        (p₂ : ℚ) ^ (r₂ - 1) * bernoulli (p₁ - 3)) := by
  set M := p₁ ^ r₁ * p₂ ^ r₂
  set n₀ := p₂ ^ (r₂ - 1)
  have hp₁Odd : Odd p₁ := hp₁.odd_of_ne_two (by omega)
  have hp₂Cop : p₂.Coprime p₁ := (Nat.coprime_primes hp₂ hp₁).mpr hne.symm
  have hp₂Pow : p₂ ^ r₂ = n₀ * p₂ := by
    dsimp only [n₀]
    conv_lhs => rw [← Nat.sub_add_cancel hr₂, pow_succ]
  have hMDiv : M / p₂ = n₀ * p₁ ^ r₁ := by
    have hEq : M = (n₀ * p₁ ^ r₁) * p₂ := by dsimp only [M]; rw [hp₂Pow]; ring
    rw [hEq, Nat.mul_div_cancel _ hp₂.pos]
  have hp₁M : p₁ ∣ M := dvd_mul_of_dvd_left (dvd_pow_self p₁ (by omega)) _
  have hp₂M : p₂ ∣ M := dvd_mul_of_dvd_right (dvd_pow_self p₂ (by omega)) _
  have hCopIff : ∀ x : ℕ, x.Coprime M ↔ x.Coprime p₁ ∧ ¬ p₂ ∣ x := fun x ↦ by
    dsimp only [M]
    rw [Nat.coprime_mul_iff_right, Nat.coprime_pow_right_iff (by omega) x p₁,
      Nat.coprime_pow_right_iff (by omega) x p₂, Nat.coprime_comm.trans hp₂.coprime_iff_not_dvd]
  have hFiltEq : (restrictedZTriples M p₁).filter
      (fun t ↦ ¬ p₂ ∣ t.1 ∧ ¬ p₂ ∣ t.2.1 ∧ ¬ p₂ ∣ t.2.2) = zTriples M := by
    ext ⟨i, j, k⟩
    rw [Finset.mem_filter, zTriples_def, mem_restrictedZTriples, mem_restrictedZTriples]
    simp only [hCopIff]
    tauto
  have hSieve := restrictedZSum_sub_sieve_two_prime hp₁ hp₁M hp₂ hp₂M hp₂Cop
  rw [hFiltEq, ← zSum_def, hMDiv] at hSieve
  set innerSum := ∑ a ∈ coprimeIoo (n₀ * p₁ ^ r₁) p₁, ((M - a * p₂ : ℕ) : ℚ)⁻¹ *
    ∑ i ∈ (Finset.Ioo 0 (a * p₂)).filter
      (fun i ↦ i.Coprime p₁ ∧ (a * p₂ - i).Coprime p₁),
      ((i : ℚ) * ((a * p₂ - i : ℕ) : ℚ))⁻¹
  have hZSumEq : zSum M = restrictedZSum M p₁ +
      (2 * ((p₂ : ℚ) ^ 3)⁻¹) * restrictedZSum (n₀ * p₁ ^ r₁) p₁ - 3 * innerSum := by
    linarith
  have hZM := restrictedZSum_pow_mul_modEq (m := p₂ ^ r₂) hp₁ hp₁Odd hr₁
  have hZK : Rat.QModEq (p₁ ^ r₁) (restrictedZSum (n₀ * p₁ ^ r₁) p₁)
      (-2 * (p₁ : ℚ) ^ (r₁ - 1) * (n₀ : ℚ) * bernoulli (p₁ - 3)) := by
    rw [mul_comm n₀ (p₁ ^ r₁)]
    exact restrictedZSum_pow_mul_modEq hp₁ hp₁Odd hr₁
  have hInt2q3 : Rat.IsModIntegral (p₁ ^ r₁) (2 * ((p₂ : ℚ) ^ 3)⁻¹) :=
    (Rat.isModIntegral_natCast _ 2).mul
      (modInt_natCast_pow_inv hp₂.ne_zero (hp₂Cop.pow_right r₁) 3)
  have hScaledZK := hZK.mul_left hInt2q3
  have hBridge := section_three_st_bridge hp₁ hr₁ (dvd_mul_right (p₁ ^ r₁) (p₂ ^ r₂))
    hp₂ hp₂M hp₂Cop
  rw [hMDiv] at hBridge
  have hS := sSum_pow_modEq_bernoulli hp₁ hp₁5 n₀ p₂ hr₁
  have hT := tSum_pow_modEq_bernoulli hp₁ hp₁5 n₀ p₂ hp₂Cop hr₁
  have hIntNeg2q2 : Rat.IsModIntegral (p₁ ^ r₁) (-2 / (p₂ : ℚ) ^ 2) := by
    rw [show (-2 : ℚ) / (p₂ : ℚ) ^ 2 = (-2 : ℚ) / (((p₂ ^ 2 : ℕ) : ℚ)) by push_cast; rfl]
    exact (Rat.isModIntegral_natCast _ 2).neg.div_natCast
      (pow_ne_zero 2 hp₂.ne_zero) ((hp₂Cop.pow_left 2).pow_right r₁)
  have hInnerMod : Rat.QModEq (p₁ ^ r₁) (3 * innerSum)
      (3 * ((-2 / (p₂ : ℚ) ^ 2) *
        (((n₀ : ℚ) * (p₁ : ℚ) ^ (r₁ - 1) * (p₂ : ℚ) ^ 2 * bernoulli (p₁ - 3)) -
          ((n₀ : ℚ) * (((p₂ : ℚ) ^ 3 - (p₂ : ℚ)) / (3 * (p₂ : ℚ))) *
            (p₁ : ℚ) ^ (r₁ - 1) * bernoulli (p₁ - 3))))) :=
    (hBridge.trans ((hS.sub hT).mul_left hIntNeg2q2)).mul_left (Rat.isModIntegral_natCast _ 3)
  have hComb := (hZM.add hScaledZK).sub hInnerMod
  rw [← hZSumEq] at hComb
  refine hComb.congr rfl ?_
  have hp₂Q : (p₂ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr hp₂.ne_zero
  have hCastPow : ((p₂ ^ r₂ : ℕ) : ℚ) = (n₀ : ℚ) * (p₂ : ℚ) := by
    rw [hp₂Pow, Nat.cast_mul]
  rw [hCastPow]
  dsimp only [n₀]
  push_cast
  field_simp [hp₂Q]
  ring

end

end Papers.arxiv_2511_23308
