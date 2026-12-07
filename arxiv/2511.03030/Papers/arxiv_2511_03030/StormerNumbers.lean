module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Matthew Kroesche, Lance L. Littlejohn,
   Graeme Reinhart, "Carl Størmer and his Numbers", arXiv:2511.03030 (v3),
   https://arxiv.org/abs/2511.03030. Original paper copyright (c) 2026 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Papers.arxiv_2511_03030.Basic
public import PaperLib.NumberTheory.SmoothNumbers.StormerDensity
public import PaperLib.NumberTheory.EulerProduct.MeisselMertens
public import Mathlib.Data.Set.Card
public import Mathlib.SetTheory.Cardinal.Basic

import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.MaxPrimeFac
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.NumberTheory.Chebyshev
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Injectivity, Characterization, and Density of Størmer Numbers

This module formalizes the core structural theorems on Størmer numbers from Sections 2 and 3 of
`Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex` (`arXiv:2511.03030v3`), together
with bridges to `PaperLib` predicates `Nat.IsStormerNumber`, `Nat.stormerNumbers`,
`Nat.EverestHarmanStormerConjecture`, and `EulerProduct.mertensSecondSum`.

## Main declarations

- `Papers.arxiv_2511_03030.stormerPair_prime_unique`,
  `Papers.arxiv_2511_03030.stormerFun_injOn`,
  `Papers.arxiv_2511_03030.infinite_stormerSet`,
  `Papers.arxiv_2511_03030.card_stormerSet`: injectivity of the Størmer function `S` and
  countably infinite cardinality of `stormerSet`.
- `Papers.arxiv_2511_03030.odd_prime_dvd_sq_add_one_mod_four`,
  `Papers.arxiv_2511_03030.sq_add_one_factorization_odd_primes`,
  `Papers.arxiv_2511_03030.sq_add_one_erratum_one`: every odd prime factor of `x₀ ^ 2 + 1` is
  congruent to `1` modulo `4`, exact prime factorization for `1 < x₀`, and witness at `x₀ = 1`.
- `Papers.arxiv_2511_03030.mem_stormerSet_iff_maxPrimeFac`,
  `Papers.arxiv_2511_03030.stormerPair_prime_eq_maxPrimeFac`,
  `Papers.arxiv_2511_03030.mem_stormerSet_iff_getLast`: greatest-prime-factor characterization
  of Størmer numbers.
- `Papers.arxiv_2511_03030.conwayGuyStormerSet_eq_stormerNumbers`,
  `Papers.arxiv_2511_03030.stormerSet_eq_stormerNumbers_sdiff_one`: equivalence between
  Remark 2.1 and `Nat.stormerNumbers`.
- `Papers.arxiv_2511_03030.table2_omits_89`, `Papers.arxiv_2511_03030.table3_100_erratum`,
  `Papers.arxiv_2511_03030.not_tendsto_card_stormerFun_image_le_div_log_two`,
  `Papers.arxiv_2511_03030.heuristic_sq_mod_erratum`: formal erratum witnesses for Table 2,
  Table 3 (`N = 100`), the literal `p ≤ n` cutoff in Equation (3.1), and the Section 3 congruence
  misprint `x₀ ^ 2 ≡ 1 mod p`.
- `Papers.arxiv_2511_03030.tendsto_mertensSecondSum_sq_sub_primesBelow`: rigorous limit
  `log 2` for the Mertens reciprocal prime sum over `[2 * x, x ^ 2]`.

## Source correspondence

- `Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex`:
  - Section 2, Remark 2.1 (L196–198): `isConwayGuyCond_iff_isStormerNumber`,
    `mem_conwayGuyStormerSet_iff_isStormerNumber`, `conwayGuyStormerSet_eq_stormerNumbers`,
    `stormerSet_eq_stormerNumbers_sdiff_one`, `isConwayGuyCond_iff_mem_conwayGuyStormerSet`.
  - Section 2, Theorem 2.1 (L264–279): `stormerPair_prime_unique`,
    `stormerFun_injOn`, `infinite_isPrimeOneModFour`, `infinite_stormerSet`, `card_stormerSet`.
  - Section 2, Theorem 2.2 (L281–310): `odd_prime_dvd_sq_add_one_mod_four`,
    `odd_prime_dvd_sq_add_one_isPrimeOneModFour`, `two_factorization_sq_add_one_le_one`,
    `exists_odd_prime_dvd_sq_add_one`, `maxPrimeFac_sq_add_one_isPrimeOneModFour`,
    `sq_add_one_factorization_odd_primes`, `sq_add_one_erratum_one`.
  - Section 2, Theorem 2.3 (L314–340):
    `mem_stormerSet_iff_maxPrimeFac`, `stormerPair_prime_eq_maxPrimeFac`,
    `stormerFun_maxPrimeFac_of_le`, `maxPrimeFac_sq_add_one_eq_getLast`,
    `mem_stormerSet_iff_getLast`, `stormerPair_prime_eq_getLast`, `stormerFun_getLast_of_le`.
  - Section 2, Table 1, Table 2, & Examples (L194, L206–245, L341–357):
    `not_mem_stormerSet_three`, `stormerFun_113`, `mem_stormerSet_15`, `stormerFun_38921`,
    `mem_stormerSet_279`, `stormerFun_four_mul_sq_add_one`, `two_mul_mem_stormerSet_of_prime`,
    `stormerFun_157`, `stormerFun_353`, `stormerFun_233`, `mem_stormerSet_89`, `table2List`,
    `table2_omits_89` (complete Table 1, Table 2, and `N = 100` Table 3 certifications live in
    `Papers.arxiv_2511_03030.Tables`).
  - Section 3 (L359–400): `table3_100_erratum`, `stormerPair_bounds`, `heuristic_sq_mod_erratum`,
    `card_Icc_stormerNumbers_eq_card_Icc_stormerSet_add_one`,
    `everestHarman_conjecture_iff_stormerSet`, `everestHarman_conjecture_iff_tendsto_card_Icc`,
    `tendsto_primeCounting_div_atTop_zero`, `tendsto_card_stormer_prime_le_div_zero`,
    `tendsto_card_stormerFun_image_le_div_zero`,
    `not_tendsto_card_stormerFun_image_le_div_log_two`, `tendsto_log_log_sq_sub_log_log_two_mul`,
    `tendsto_mertensSecondSum_sq_sub_two_mul`, `tendsto_mertensSecondSum_sq_sub_primesBelow`,
    `tendsto_sum_primes_two_mul_le_sq`.
-/

public section

namespace Papers.arxiv_2511_03030

/-! ### Injectivity and Infinitude of Størmer Numbers -/

section Injectivity

/-- A Størmer number `x₀` determines its associated prime `p ≡ 1 [MOD 4]` uniquely. -/
theorem stormerPair_prime_unique {p₁ p₂ x₀ : ℕ}
    (h₁ : IsStormerPair p₁ x₀) (h₂ : IsStormerPair p₂ x₀) : p₁ = p₂ := by
  by_contra hne
  have hp1 : p₁.Prime := h₁.isPrimeOneModFour.prime
  have hp2 : p₂.Prime := h₂.isPrimeOneModFour.prime
  have hcop : Nat.Coprime p₁ p₂ := (Nat.coprime_primes hp1 hp2).mpr hne
  have hdvd : p₁ * p₂ ∣ x₀ ^ 2 + 1 :=
    hcop.mul_dvd_of_dvd_of_dvd h₁.dvd_sq_add_one h₂.dvd_sq_add_one
  have hle : p₁ * p₂ ≤ x₀ ^ 2 + 1 := Nat.le_of_dvd (Nat.succ_pos _) hdvd
  have h1 : 2 * x₀ + 1 ≤ p₁ := h₁.two_mul_add_one_le
  have h2 : 2 * x₀ + 1 ≤ p₂ := h₂.two_mul_add_one_le
  have hsq : (2 * x₀ + 1) * (2 * x₀ + 1) ≤ p₁ * p₂ := Nat.mul_le_mul h1 h2
  have hexp : (2 * x₀ + 1) * (2 * x₀ + 1) = 4 * x₀ ^ 2 + 4 * x₀ + 1 := by ring
  have hx0 : 0 < x₀ := by have := h₁.one_lt; omega
  omega

/-- The Størmer function `stormerFun` is injective on `{p : ℕ | IsPrimeOneModFour p}`. -/
theorem stormerFun_injOn : Set.InjOn stormerFun {p : ℕ | IsPrimeOneModFour p} := by
  intro p₁ hp₁ p₂ hp₂ heq
  have h₁ : IsStormerPair p₁ (stormerFun p₁) := stormerFun_spec hp₁
  have h₂ : IsStormerPair p₂ (stormerFun p₁) := by
    rw [heq]
    exact stormerFun_spec hp₂
  exact stormerPair_prime_unique h₁ h₂

/-- There are infinitely many primes congruent to `1` modulo `4`. -/
theorem infinite_isPrimeOneModFour : {p : ℕ | IsPrimeOneModFour p}.Infinite := by
  have hset : {p : ℕ | IsPrimeOneModFour p} = {p : ℕ | p.Prime ∧ p ≡ 1 [MOD 4]} := by
    ext p
    simp [isPrimeOneModFour_iff, Nat.ModEq]
  rw [hset]
  exact Nat.infinite_setOfPred_prime_modEq_one (k := 4) (by decide)

/-- The set `stormerSet` of Størmer numbers is infinite. -/
theorem infinite_stormerSet : stormerSet.Infinite := by
  refine (infinite_isPrimeOneModFour.image stormerFun_injOn).mono ?_
  rintro x ⟨p, hp, rfl⟩
  exact stormerFun_mem_stormerSet hp

/-- The set `stormerSet` has cardinality `ℵ₀`. -/
theorem card_stormerSet : Cardinal.mk stormerSet = Cardinal.aleph0 := by
  have : Infinite stormerSet := infinite_stormerSet.to_subtype
  exact Cardinal.mk_eq_aleph0 stormerSet

end Injectivity

/-! ### Odd Prime Factors of `x₀ ^ 2 + 1` -/

section OddPrimeFactors

/-- Every odd prime dividing `x₀ ^ 2 + 1` is congruent to `1` modulo `4`. -/
theorem odd_prime_dvd_sq_add_one_mod_four {x₀ p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p ∣ x₀ ^ 2 + 1) : p % 4 = 1 := by
  have hodd : p % 2 = 1 := (hp.eq_two_or_odd.resolve_left hp2)
  rcases (by omega : p % 4 = 1 ∨ p % 4 = 3) with h1 | h3
  · exact h1
  · exfalso
    have : Fact p.Prime := ⟨hp⟩
    have hz : ((x₀ ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    have hxsq : (x₀ : ZMod p) ^ 2 = -1 := by
      push_cast at hz
      exact eq_neg_of_add_eq_zero_left hz
    have hxn0 : (x₀ : ZMod p) ≠ 0 := by
      intro hx0
      rw [hx0, zero_pow two_ne_zero] at hxsq
      have h10 : ((1 : ℕ) : ZMod p) = 0 := by
        rw [Nat.cast_one, ← neg_zero, hxsq, neg_neg]
      have hd1 : p ∣ 1 := (ZMod.natCast_eq_zero_iff 1 p).mp h10
      exact hp.not_dvd_one hd1
    have hflt : (x₀ : ZMod p) ^ (p - 1) = 1 := ZMod.pow_card_sub_one_eq_one hxn0
    have hhalf : 2 * ((p - 1) / 2) = p - 1 := by omega
    have hodd_half : Odd ((p - 1) / 2) := Nat.odd_iff.mpr (by omega)
    have hpow : (x₀ : ZMod p) ^ (p - 1) = -1 := by
      rw [← hhalf, pow_mul, hxsq, hodd_half.neg_one_pow]
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      have h1eq : (1 : ZMod p) = -1 := hflt.symm.trans hpow
      calc ((2 : ℕ) : ZMod p) = (1 : ZMod p) + 1 := by norm_num
        _ = (1 : ZMod p) - (-1 : ZMod p) := by ring
        _ = 0 := by rw [← h1eq, sub_self]
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hd2
    have := hp.two_le
    omega

/-- Every odd prime dividing `x₀ ^ 2 + 1` satisfies `IsPrimeOneModFour`. -/
theorem odd_prime_dvd_sq_add_one_isPrimeOneModFour {x₀ p : ℕ}
    (hp : p.Prime) (hp2 : p ≠ 2) (hdvd : p ∣ x₀ ^ 2 + 1) : IsPrimeOneModFour p :=
  isPrimeOneModFour_iff.mpr ⟨hp, odd_prime_dvd_sq_add_one_mod_four hp hp2 hdvd⟩

/-- The `2`-adic valuation of `x₀ ^ 2 + 1` is at most `1`. -/
theorem two_factorization_sq_add_one_le_one (x₀ : ℕ) : (x₀ ^ 2 + 1).factorization 2 ≤ 1 := by
  have hmod : (x₀ ^ 2 + 1) % 4 ≠ 0 := by
    have hx : x₀ % 4 = 0 ∨ x₀ % 4 = 1 ∨ x₀ % 4 = 2 ∨ x₀ % 4 = 3 := by omega
    rcases hx with h | h | h | h <;> simp [Nat.add_mod, Nat.pow_mod, h]
  have hndvd : ¬ 2 ^ 2 ∣ x₀ ^ 2 + 1 := by
    intro hdvd
    exact hmod (Nat.mod_eq_zero_of_dvd hdvd)
  have hne : x₀ ^ 2 + 1 ≠ 0 := Nat.succ_ne_zero _
  by_contra hlt
  have h2 : 2 ≤ (x₀ ^ 2 + 1).factorization 2 := by omega
  exact hndvd ((Nat.prime_two.pow_dvd_iff_le_factorization hne).mpr h2)

/-- For `1 < x₀`, `x₀ ^ 2 + 1` admits at least one odd prime factor. -/
theorem exists_odd_prime_dvd_sq_add_one {x₀ : ℕ} (hx₀ : 1 < x₀) :
    ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ x₀ ^ 2 + 1 := by
  let n := x₀ ^ 2 + 1
  have hn0 : n ≠ 0 := Nat.succ_ne_zero _
  have hn5 : 5 ≤ n := by
    have hx2 : 2 ≤ x₀ := hx₀
    dsimp only [n]
    nlinarith
  let r := n.factorization 2
  have hr : r ≤ 1 := two_factorization_sq_add_one_le_one x₀
  have h2pow_dvd : 2 ^ r ∣ n := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mpr le_rfl
  have h2pow_le : 2 ^ r ≤ 2 := by
    calc 2 ^ r ≤ 2 ^ 1 := Nat.pow_le_pow_right (by decide) hr
      _ = 2 := by decide
  let m := n / 2 ^ r
  have hprod : 2 ^ r * m = n := Nat.mul_div_cancel' h2pow_dvd
  have hm1 : 1 < m := by nlinarith
  have hm_dvd : m ∣ n := ⟨2 ^ r, by rw [mul_comm, hprod]⟩
  refine ⟨m.minFac, Nat.minFac_prime (by omega), ?_, ?_⟩
  · intro hm2
    have h2dvd : 2 ∣ m := hm2 ▸ Nat.minFac_dvd m
    have h2r1 : 2 ^ (r + 1) ∣ n := by
      rcases h2dvd with ⟨k, hk⟩
      refine ⟨k, ?_⟩
      calc n = 2 ^ r * m := hprod.symm
        _ = 2 ^ r * (2 * k) := by rw [hk]
        _ = 2 ^ (r + 1) * k := by rw [pow_succ, mul_assoc]
    have hle : r + 1 ≤ r := (Nat.prime_two.pow_dvd_iff_le_factorization hn0).mp h2r1
    omega
  · exact (Nat.minFac_dvd m).trans hm_dvd

/-- For `1 < x₀`, the greatest prime factor of `x₀ ^ 2 + 1` is congruent to `1` modulo `4`. -/
theorem maxPrimeFac_sq_add_one_isPrimeOneModFour {x₀ : ℕ} (hx₀ : 1 < x₀) :
    IsPrimeOneModFour ((x₀ ^ 2 + 1).maxPrimeFac) := by
  have hn1 : 1 < x₀ ^ 2 + 1 := by nlinarith
  have hn0 : x₀ ^ 2 + 1 ≠ 0 := Nat.succ_ne_zero _
  obtain ⟨q, hq, hq2, hqdvd⟩ := exists_odd_prime_dvd_sq_add_one hx₀
  have hq3 : 3 ≤ q := by
    have := hq.two_le
    omega
  have hq_le : q ≤ (x₀ ^ 2 + 1).maxPrimeFac := Nat.le_maxPrimeFac hn0 hq hqdvd
  have hne2 : (x₀ ^ 2 + 1).maxPrimeFac ≠ 2 := by omega
  exact odd_prime_dvd_sq_add_one_isPrimeOneModFour
    (Nat.prime_maxPrimeFac_of_one_lt hn1) hne2 Nat.maxPrimeFac_dvd

/-- Explicit prime factorization of `x₀ ^ 2 + 1` into `2 ^ r` (`r ≤ 1`) and a nonempty strictly
increasing list of primes congruent to `1` modulo `4` with positive exponents. -/
theorem sq_add_one_factorization_odd_primes {x₀ : ℕ} (hx₀ : 1 < x₀) :
    ∃ ps : List ℕ, ps ≠ [] ∧ ps.SortedLT ∧ (∀ p ∈ ps, IsPrimeOneModFour p) ∧
      ∃ r : ℕ, r ≤ 1 ∧ ∃ es : List ℕ, es.length = ps.length ∧ (∀ e ∈ es, 1 ≤ e) ∧
        x₀ ^ 2 + 1 = 2 ^ r * (List.zipWith (· ^ ·) ps es).prod := by
  let n := x₀ ^ 2 + 1
  have hn0 : n ≠ 0 := Nat.succ_ne_zero _
  let S : Finset ℕ := n.primeFactors.erase 2
  let ps : List ℕ := S.sort (· ≤ ·)
  let r : ℕ := n.factorization 2
  let es : List ℕ := ps.map (fun p ↦ n.factorization p)
  obtain ⟨q, hq, hq2, hqdvd⟩ := exists_odd_prime_dvd_sq_add_one hx₀
  have hqS : q ∈ S := Finset.mem_erase.mpr ⟨hq2, Nat.mem_primeFactors.mpr ⟨hq, hqdvd, hn0⟩⟩
  have hps_ne : ps ≠ [] := by
    intro hnil
    have hqmem : q ∈ ps := (Finset.mem_sort (· ≤ ·)).mpr hqS
    rw [hnil] at hqmem
    exact List.not_mem_nil hqmem
  have hps_sort : ps.SortedLT := Finset.sortedLT_sort S
  have hps_mod : ∀ p ∈ ps, IsPrimeOneModFour p := by
    intro p hp
    have hpS : p ∈ S := (Finset.mem_sort (· ≤ ·)).mp hp
    have hp2 : p ≠ 2 := (Finset.mem_erase.mp hpS).1
    have hpf := Nat.mem_primeFactors.mp (Finset.mem_erase.mp hpS).2
    exact odd_prime_dvd_sq_add_one_isPrimeOneModFour hpf.1 hp2 hpf.2.1
  have hr : r ≤ 1 := two_factorization_sq_add_one_le_one x₀
  have hlen : es.length = ps.length := List.length_map _
  have hepos : ∀ e ∈ es, 1 ≤ e := by
    intro e he
    rw [List.mem_map] at he
    rcases he with ⟨p, hp, rfl⟩
    have hpS : p ∈ S := (Finset.mem_sort (· ≤ ·)).mp hp
    have hpf := Nat.mem_primeFactors.mp (Finset.mem_erase.mp hpS).2
    exact (hpf.1.dvd_iff_one_le_factorization hn0).mp hpf.2.1
  have hzip : List.zipWith (· ^ ·) ps es = ps.map (fun p ↦ p ^ n.factorization p) := by
    dsimp only [es]
    induction ps with
    | nil => rfl
    | cons a l ih => simp [List.zipWith_cons_cons, ih]
  have hprod_ps : (List.zipWith (· ^ ·) ps es).prod = ∏ p ∈ S, p ^ n.factorization p := by
    rw [hzip]
    have hperm := (Finset.sort_perm_toList S (· ≤ ·)).map (fun p ↦ p ^ n.factorization p)
    rw [hperm.prod_eq]
    exact Finset.prod_map_toList S (fun p ↦ p ^ n.factorization p)
  have hfac_n : n = 2 ^ r * (List.zipWith (· ^ ·) ps es).prod := by
    rw [hprod_ps]
    have hfull : ∏ p ∈ n.primeFactors, p ^ n.factorization p = n := by
      have h := Nat.prod_factorization_pow_eq_self hn0
      rw [Finsupp.prod, Nat.support_factorization] at h
      exact h
    by_cases h2mem : 2 ∈ n.primeFactors
    · have hmul := Finset.mul_prod_erase n.primeFactors (fun p ↦ p ^ n.factorization p) h2mem
      exact (hmul.trans hfull).symm
    · have hr0 : r = 0 := by
        dsimp only [r]
        rw [← Nat.support_factorization] at h2mem
        exact Finsupp.notMem_support_iff.mp h2mem
      have hS_eq : S = n.primeFactors := Finset.erase_eq_self.mpr h2mem
      rw [hr0, pow_zero, one_mul, hS_eq, hfull]
  exact ⟨ps, hps_ne, hps_sort, hps_mod, r, hr, es, hlen, hepos, hfac_n⟩

/-- Erratum witness for Equation (2.3) (L281–287) and Theorem 2.3 (L314–320): for `x₀ = 1`,
`x₀ ^ 2 + 1 = 2` has no odd prime divisors (`(1 ^ 2 + 1).maxPrimeFac = 2`,
`¬ IsPrimeOneModFour 2`), and `1 ∉ stormerSet` while `1 ∈ Nat.stormerNumbers`. -/
theorem sq_add_one_erratum_one :
    (1 ^ 2 + 1 : ℕ) = 2 ∧
      (¬ ∃ p : ℕ, p.Prime ∧ p ≠ 2 ∧ p ∣ 1 ^ 2 + 1) ∧
      ¬ IsPrimeOneModFour ((1 ^ 2 + 1 : ℕ).maxPrimeFac) ∧
      1 ∉ stormerSet ∧ 1 ∈ Nat.stormerNumbers := by
  refine ⟨rfl, ?_, ?_, one_not_mem_stormerSet, ?_⟩
  · rintro ⟨p, hp, hp2, hdvd⟩
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hdvd
    have := hp.two_le
    omega
  · have hle2 : (1 ^ 2 + 1 : ℕ).maxPrimeFac ≤ 2 :=
      Nat.le_of_dvd (by decide) Nat.maxPrimeFac_dvd
    intro h2
    have := h2.five_le
    omega
  · exact Nat.mem_stormerNumbers_iff.mpr Nat.isStormerNumber_one

end OddPrimeFactors

/-! ### Greatest-Prime-Factor Characterization (Main Theorem) -/

section MainTheorem

private lemma mem_dvd_zipWith_pow_prod {ps es : List ℕ}
    (hlen : es.length = ps.length) (hepos : ∀ e ∈ es, 1 ≤ e) {p : ℕ} (hp : p ∈ ps) :
    p ∣ (List.zipWith (· ^ ·) ps es).prod := by
  induction ps generalizing es with
  | nil => cases hp
  | cons a l ih =>
      cases es with
      | nil => simp at hlen
      | cons e es' =>
          simp only [List.length_cons, Nat.add_right_cancel_iff] at hlen
          rw [List.zipWith_cons_cons, List.prod_cons]
          rcases List.mem_cons.mp hp with rfl | hmem
          · have he1 : 1 ≤ e := hepos e List.mem_cons_self
            exact dvd_mul_of_dvd_left (dvd_pow_self p (by omega)) _
          · exact dvd_mul_of_dvd_right
              (ih hlen (fun x hx ↦ hepos x (List.mem_cons_of_mem _ hx)) hmem) _

private lemma mem_of_prime_dvd_zipWith_pow_prod {ps es : List ℕ} {q : ℕ}
    (hq : q.Prime) (hprime : ∀ p ∈ ps, p.Prime)
    (hdvd : q ∣ (List.zipWith (· ^ ·) ps es).prod) : q ∈ ps := by
  induction ps generalizing es with
  | nil =>
      cases es <;> simp only [List.zipWith_nil_left, List.prod_nil] at hdvd
      · exact absurd hdvd hq.not_dvd_one
      · exact absurd hdvd hq.not_dvd_one
  | cons a l ih =>
      cases es with
      | nil =>
          simp only [List.zipWith_nil_right, List.prod_nil] at hdvd
          exact absurd hdvd hq.not_dvd_one
      | cons e es' =>
          rw [List.zipWith_cons_cons, List.prod_cons] at hdvd
          rcases hq.dvd_mul.mp hdvd with hqa | hql
          · have ha : a.Prime := hprime a List.mem_cons_self
            have hdvd_a : q ∣ a := hq.dvd_of_dvd_pow hqa
            rcases (Nat.dvd_prime ha).mp hdvd_a with hq1 | rfl
            · exact absurd hq1 hq.ne_one
            · exact List.mem_cons_self
          · exact List.mem_cons_of_mem _
              (ih (fun p hp ↦ hprime p (List.mem_cons_of_mem _ hp)) hql)

private lemma le_getLast_of_sortedLT {l : List ℕ} (h : l.SortedLT) (hne : l ≠ [])
    {a : ℕ} (ha : a ∈ l) : a ≤ l.getLast hne :=
  h.sortedLE.pairwise.rel_getLast ha

private lemma one_lt_of_two_mul_add_one_le_maxPrimeFac {x₀ : ℕ} (hx₀ : 1 ≤ x₀)
    (hle : 2 * x₀ + 1 ≤ (x₀ ^ 2 + 1).maxPrimeFac) : 1 < x₀ := by
  by_contra h
  have hx1 : x₀ = 1 := by omega
  subst hx1
  have hle2 : (1 ^ 2 + 1 : ℕ).maxPrimeFac ≤ 2 :=
    Nat.le_of_dvd (by decide) Nat.maxPrimeFac_dvd
  omega

private lemma stormerPair_maxPrimeFac_of_le {x₀ : ℕ} (hx₀ : 1 ≤ x₀)
    (hle : 2 * x₀ + 1 ≤ (x₀ ^ 2 + 1).maxPrimeFac) :
    IsStormerPair ((x₀ ^ 2 + 1).maxPrimeFac) x₀ := by
  have hx1 : 1 < x₀ := one_lt_of_two_mul_add_one_le_maxPrimeFac hx₀ hle
  have hpm : IsPrimeOneModFour ((x₀ ^ 2 + 1).maxPrimeFac) :=
    maxPrimeFac_sq_add_one_isPrimeOneModFour hx1
  have h5 : 5 ≤ (x₀ ^ 2 + 1).maxPrimeFac := hpm.five_le
  have hmod : (x₀ ^ 2 + 1).maxPrimeFac % 4 = 1 := hpm.mod_four
  rw [isStormerPair_iff_half_dvd]
  exact ⟨hpm, hx1, by omega, Nat.maxPrimeFac_dvd⟩

/-- For every `x₀ : ℕ`, `x₀` is a Størmer number if and only if `1 ≤ x₀` and the greatest prime
factor of `x₀ ^ 2 + 1` is at least `2 * x₀ + 1` (the `1 ≤ x₀` guard excludes `x₀ = 0`, where
`(0 ^ 2 + 1).maxPrimeFac = 1 = 2 * 0 + 1`). -/
theorem mem_stormerSet_iff_maxPrimeFac {x₀ : ℕ} :
    x₀ ∈ stormerSet ↔ 1 ≤ x₀ ∧ 2 * x₀ + 1 ≤ (x₀ ^ 2 + 1).maxPrimeFac := by
  constructor
  · intro hx
    obtain ⟨p, hp⟩ := mem_stormerSet_iff.mp hx
    have hle : p ≤ (x₀ ^ 2 + 1).maxPrimeFac :=
      Nat.le_maxPrimeFac (Nat.succ_ne_zero _) hp.isPrimeOneModFour.prime hp.dvd_sq_add_one
    exact ⟨by have := hp.one_lt; omega, hp.two_mul_add_one_le.trans hle⟩
  · rintro ⟨hx₀, hle⟩
    exact mem_stormerSet_iff.mpr ⟨_, stormerPair_maxPrimeFac_of_le hx₀ hle⟩

/-- If `(p, x₀)` is a Størmer pair, then `p` is the greatest prime factor of `x₀ ^ 2 + 1`. -/
theorem stormerPair_prime_eq_maxPrimeFac {p x₀ : ℕ} (h : IsStormerPair p x₀) :
    p = (x₀ ^ 2 + 1).maxPrimeFac := by
  have hle : p ≤ (x₀ ^ 2 + 1).maxPrimeFac :=
    Nat.le_maxPrimeFac (Nat.succ_ne_zero _) h.isPrimeOneModFour.prime h.dvd_sq_add_one
  exact stormerPair_prime_unique h
    (stormerPair_maxPrimeFac_of_le (by have := h.one_lt; omega) (h.two_mul_add_one_le.trans hle))

/-- When `1 ≤ x₀` and `2 * x₀ + 1 ≤ (x₀ ^ 2 + 1).maxPrimeFac`, the Størmer function at
`(x₀ ^ 2 + 1).maxPrimeFac` takes the value `x₀`. -/
theorem stormerFun_maxPrimeFac_of_le {x₀ : ℕ} (hx₀ : 1 ≤ x₀)
    (hle : 2 * x₀ + 1 ≤ (x₀ ^ 2 + 1).maxPrimeFac) :
    stormerFun ((x₀ ^ 2 + 1).maxPrimeFac) = x₀ :=
  (stormerPair_maxPrimeFac_of_le hx₀ hle).stormerFun_eq

private lemma one_le_of_sq_add_one_eq_odd_primes {x₀ r : ℕ} {ps es : List ℕ}
    (hne : ps ≠ []) (hodd : ∀ p ∈ ps, p.Prime ∧ p ≠ 2)
    (hlen : es.length = ps.length) (hepos : ∀ e ∈ es, 1 ≤ e)
    (hfac : x₀ ^ 2 + 1 = 2 ^ r * (List.zipWith (· ^ ·) ps es).prod) : 1 ≤ x₀ := by
  by_contra h0
  have hz : x₀ = 0 := by omega
  subst hz
  have hq := hodd (ps.getLast hne) (List.getLast_mem hne)
  have hqdvd : ps.getLast hne ∣ 0 ^ 2 + 1 := by
    rw [hfac]
    exact dvd_mul_of_dvd_right (mem_dvd_zipWith_pow_prod hlen hepos (List.getLast_mem hne)) _
  exact hq.1.not_dvd_one hqdvd

/-- Given an ordered odd-prime factorization of `x₀ ^ 2 + 1`, its greatest odd prime factor
`ps.getLast hne` coincides with `(x₀ ^ 2 + 1).maxPrimeFac`. -/
theorem maxPrimeFac_sq_add_one_eq_getLast {x₀ r : ℕ} {ps es : List ℕ}
    (hne : ps ≠ []) (hsort : ps.SortedLT) (hodd : ∀ p ∈ ps, p.Prime ∧ p ≠ 2)
    (hlen : es.length = ps.length) (hepos : ∀ e ∈ es, 1 ≤ e)
    (hfac : x₀ ^ 2 + 1 = 2 ^ r * (List.zipWith (· ^ ·) ps es).prod) :
    (x₀ ^ 2 + 1).maxPrimeFac = ps.getLast hne := by
  let q := ps.getLast hne
  have hq_mem : q ∈ ps := List.getLast_mem hne
  have hq_odd := hodd q hq_mem
  have hq_dvd : q ∣ x₀ ^ 2 + 1 := by
    rw [hfac]
    exact dvd_mul_of_dvd_right (mem_dvd_zipWith_pow_prod hlen hepos hq_mem) _
  have hq_le : q ≤ (x₀ ^ 2 + 1).maxPrimeFac :=
    Nat.le_maxPrimeFac (Nat.succ_ne_zero _) hq_odd.1 hq_dvd
  have hq3 : 3 ≤ q := by
    have := hq_odd.1.two_le
    omega
  have hn1 : 1 < x₀ ^ 2 + 1 := by
    have hqd : q ≤ x₀ ^ 2 + 1 := Nat.le_of_dvd (Nat.succ_pos _) hq_dvd
    omega
  let m := (x₀ ^ 2 + 1).maxPrimeFac
  have hm_prime : m.Prime := Nat.prime_maxPrimeFac_of_one_lt hn1
  have hm_dvd : m ∣ x₀ ^ 2 + 1 := Nat.maxPrimeFac_dvd
  have hm_ne2 : m ≠ 2 := by omega
  have hm_ndvd2r : ¬ m ∣ 2 ^ r := by
    intro hdvd
    have hm2 : m ∣ 2 := hm_prime.dvd_of_dvd_pow hdvd
    rcases (Nat.dvd_prime Nat.prime_two).mp hm2 with h1 | h2
    · exact hm_prime.ne_one h1
    · exact hm_ne2 h2
  have hm_dvd_prod : m ∣ (List.zipWith (· ^ ·) ps es).prod := by
    rw [hfac] at hm_dvd
    exact (hm_prime.dvd_mul.mp hm_dvd).resolve_left hm_ndvd2r
  have hm_mem : m ∈ ps :=
    mem_of_prime_dvd_zipWith_pow_prod hm_prime (fun p hp ↦ (hodd p hp).1) hm_dvd_prod
  have hm_le : m ≤ q := le_getLast_of_sortedLT hsort hne hm_mem
  exact le_antisymm hm_le hq_le

/-- Ordered-prime-factorization characterization of `stormerSet`: `x₀ ∈ stormerSet` if and only
if the largest odd prime factor `ps.getLast hne` of `x₀ ^ 2 + 1` satisfies
`2 * x₀ + 1 ≤ ps.getLast hne`. -/
theorem mem_stormerSet_iff_getLast {x₀ r : ℕ} {ps es : List ℕ}
    (hne : ps ≠ []) (hsort : ps.SortedLT) (hodd : ∀ p ∈ ps, p.Prime ∧ p ≠ 2)
    (hlen : es.length = ps.length) (hepos : ∀ e ∈ es, 1 ≤ e)
    (hfac : x₀ ^ 2 + 1 = 2 ^ r * (List.zipWith (· ^ ·) ps es).prod) :
    x₀ ∈ stormerSet ↔ 2 * x₀ + 1 ≤ ps.getLast hne := by
  have hx₀ := one_le_of_sq_add_one_eq_odd_primes hne hodd hlen hepos hfac
  rw [mem_stormerSet_iff_maxPrimeFac,
    maxPrimeFac_sq_add_one_eq_getLast hne hsort hodd hlen hepos hfac]
  exact ⟨fun h ↦ h.2, fun h ↦ ⟨hx₀, h⟩⟩

/-- If `IsStormerPair p x₀` holds under an ordered odd-prime factorization of `x₀ ^ 2 + 1`, then
`p` equals `ps.getLast hne`. -/
theorem stormerPair_prime_eq_getLast {x₀ r p : ℕ} {ps es : List ℕ}
    (hpair : IsStormerPair p x₀) (hne : ps ≠ []) (hsort : ps.SortedLT)
    (hodd : ∀ q ∈ ps, q.Prime ∧ q ≠ 2) (hlen : es.length = ps.length)
    (hepos : ∀ e ∈ es, 1 ≤ e)
    (hfac : x₀ ^ 2 + 1 = 2 ^ r * (List.zipWith (· ^ ·) ps es).prod) :
    p = ps.getLast hne := by
  rw [stormerPair_prime_eq_maxPrimeFac hpair]
  exact maxPrimeFac_sq_add_one_eq_getLast hne hsort hodd hlen hepos hfac

/-- Under an ordered odd-prime factorization of `x₀ ^ 2 + 1` satisfying
`2 * x₀ + 1 ≤ ps.getLast hne`, `stormerFun (ps.getLast hne) = x₀`. -/
theorem stormerFun_getLast_of_le {x₀ r : ℕ} {ps es : List ℕ}
    (hne : ps ≠ []) (hsort : ps.SortedLT) (hodd : ∀ p ∈ ps, p.Prime ∧ p ≠ 2)
    (hlen : es.length = ps.length) (hepos : ∀ e ∈ es, 1 ≤ e)
    (hfac : x₀ ^ 2 + 1 = 2 ^ r * (List.zipWith (· ^ ·) ps es).prod)
    (hle : 2 * x₀ + 1 ≤ ps.getLast hne) :
    stormerFun (ps.getLast hne) = x₀ := by
  have hx₀ := one_le_of_sq_add_one_eq_odd_primes hne hodd hlen hepos hfac
  have heq := maxPrimeFac_sq_add_one_eq_getLast hne hsort hodd hlen hepos hfac
  rw [← heq]
  exact stormerFun_maxPrimeFac_of_le hx₀ (heq ▸ hle)

end MainTheorem

/-! ### Conway–Guy Equivalence and Canonical `PaperLib` Bridges -/

section Bridges

/-- The Conway–Guy largest-prime-factor condition `IsConwayGuyCond n` coincides with
`Nat.IsStormerNumber n`. -/
theorem isConwayGuyCond_iff_isStormerNumber (n : ℕ) :
    IsConwayGuyCond n ↔ Nat.IsStormerNumber n := by
  rw [isConwayGuyCond_iff, Nat.isStormerNumber_iff]
  constructor
  · rintro ⟨hn, p, hp, hdvd, hle, _⟩
    exact ⟨hn, p, hp, hdvd, hle⟩
  · rintro ⟨hn, p, hp, hdvd, hle⟩
    have hn1 : 1 < n ^ 2 + 1 := by nlinarith
    have hn0 : n ^ 2 + 1 ≠ 0 := Nat.succ_ne_zero _
    refine ⟨hn, (n ^ 2 + 1).maxPrimeFac, Nat.prime_maxPrimeFac_of_one_lt hn1,
      Nat.maxPrimeFac_dvd, ?_, ?_⟩
    · exact hle.trans (Nat.le_maxPrimeFac hn0 hp hdvd)
    · intro q hq hqdvd
      exact Nat.le_maxPrimeFac hn0 hq hqdvd

/-- Membership in `conwayGuyStormerSet` (`insert 1 stormerSet`) coincides with
`Nat.IsStormerNumber`. -/
theorem mem_conwayGuyStormerSet_iff_isStormerNumber (n : ℕ) :
    n ∈ conwayGuyStormerSet ↔ Nat.IsStormerNumber n := by
  rcases eq_or_ne n 1 with rfl | hn1
  · exact iff_of_true one_mem_conwayGuyStormerSet Nat.isStormerNumber_one
  · rw [mem_conwayGuyStormerSet_iff, or_iff_right hn1]
    constructor
    · intro hn
      obtain ⟨p, hp⟩ := mem_stormerSet_iff.mp hn
      rw [Nat.isStormerNumber_iff]
      refine ⟨by have := hp.one_lt; omega, p, hp.isPrimeOneModFour.prime, hp.dvd_sq_add_one, ?_⟩
      have := hp.two_mul_add_one_le
      omega
    · intro hn
      have hx1 : 1 < n := by
        have := hn.one_le
        omega
      have hmax : 2 * n ≤ (n ^ 2 + 1).maxPrimeFac :=
        (Nat.isStormerNumber_iff_two_mul_le_maxPrimeFac.mp hn).2
      have hpm : IsPrimeOneModFour ((n ^ 2 + 1).maxPrimeFac) :=
        maxPrimeFac_sq_add_one_isPrimeOneModFour hx1
      have hodd : (n ^ 2 + 1).maxPrimeFac % 2 = 1 := by
        have := hpm.mod_four
        omega
      have hne : (n ^ 2 + 1).maxPrimeFac ≠ 2 * n := by omega
      exact mem_stormerSet_iff_maxPrimeFac.mpr ⟨hx1.le, by omega⟩

/-- The Conway–Guy Størmer set `conwayGuyStormerSet` equals `Nat.stormerNumbers`. -/
theorem conwayGuyStormerSet_eq_stormerNumbers : conwayGuyStormerSet = Nat.stormerNumbers := by
  ext n
  rw [mem_conwayGuyStormerSet_iff_isStormerNumber, Nat.mem_stormerNumbers_iff]

/-- The paper's Størmer set `stormerSet` equals `Nat.stormerNumbers \ {1}`. -/
theorem stormerSet_eq_stormerNumbers_sdiff_one : stormerSet = Nat.stormerNumbers \ {1} := by
  rw [← conwayGuyStormerSet_eq_stormerNumbers, conwayGuyStormerSet_def]
  ext n
  simp only [Set.mem_sdiff, Set.mem_insert_iff, Set.mem_singleton_iff]
  constructor
  · intro hn
    exact ⟨Or.inr hn, fun h1 ↦ one_not_mem_stormerSet (h1 ▸ hn)⟩
  · rintro ⟨rfl | hn, hne⟩
    · exact absurd rfl hne
    · exact hn

/-- `IsConwayGuyCond n` holds if and only if `n ∈ conwayGuyStormerSet`. -/
theorem isConwayGuyCond_iff_mem_conwayGuyStormerSet (n : ℕ) :
    IsConwayGuyCond n ↔ n ∈ conwayGuyStormerSet :=
  (isConwayGuyCond_iff_isStormerNumber n).trans
    (mem_conwayGuyStormerSet_iff_isStormerNumber n).symm

end Bridges

/-! ### Arithmetic Examples and Parametric Family -/

section Examples

/-- `3` is not a Størmer number (`3 ^ 2 + 1 = 2 * 5` and `7 > 5`). -/
theorem not_mem_stormerSet_three : 3 ∉ stormerSet := by
  intro h
  have hmem : 3 ∈ Nat.stormerNumbers := by
    rw [← conwayGuyStormerSet_eq_stormerNumbers]
    exact mem_conwayGuyStormerSet_of_mem_stormerSet h
  exact Nat.not_isStormerNumber_three (Nat.mem_stormerNumbers_iff.mp hmem)

/-- `S(113) = 15`. -/
theorem stormerFun_113 : stormerFun 113 = 15 := by
  refine IsStormerPair.stormerFun_eq ?_
  rw [isStormerPair_iff_half_dvd]
  refine ⟨isPrimeOneModFour_iff.mpr ⟨?_, by decide⟩, by decide, by decide, by decide⟩
  norm_num

/-- `15` is a Størmer number. -/
theorem mem_stormerSet_15 : 15 ∈ stormerSet := by
  rw [mem_stormerSet_iff_stormerFun]
  refine ⟨113, isPrimeOneModFour_iff.mpr ⟨by norm_num, by decide⟩, stormerFun_113⟩

/-- `S(38921) = 279`. -/
theorem stormerFun_38921 : stormerFun 38921 = 279 := by
  refine IsStormerPair.stormerFun_eq ?_
  rw [isStormerPair_iff_half_dvd]
  refine ⟨isPrimeOneModFour_iff.mpr ⟨?_, by decide⟩, by decide, by decide, ⟨2, by norm_num⟩⟩
  norm_num

/-- `279` is a Størmer number. -/
theorem mem_stormerSet_279 : 279 ∈ stormerSet := by
  rw [mem_stormerSet_iff_stormerFun]
  refine ⟨38921, isPrimeOneModFour_iff.mpr ⟨by norm_num, by decide⟩, stormerFun_38921⟩

/-- Whenever `4 * n ^ 2 + 1` is prime with `1 ≤ n`, its Størmer number is `2 * n`. -/
theorem stormerFun_four_mul_sq_add_one {n : ℕ} (hn : 1 ≤ n) (hp : (4 * n ^ 2 + 1).Prime) :
    stormerFun (4 * n ^ 2 + 1) = 2 * n := by
  refine IsStormerPair.stormerFun_eq ?_
  rw [isStormerPair_iff_half_dvd]
  refine ⟨isPrimeOneModFour_iff.mpr ⟨hp, by omega⟩, by omega, ?_, ?_⟩
  · have hle : n ≤ n ^ 2 := by nlinarith
    omega
  · rw [show (2 * n) ^ 2 + 1 = 4 * n ^ 2 + 1 by ring]

/-- Whenever `4 * n ^ 2 + 1` is prime with `1 ≤ n`, `2 * n` is a Størmer number. -/
theorem two_mul_mem_stormerSet_of_prime {n : ℕ} (hn : 1 ≤ n) (hp : (4 * n ^ 2 + 1).Prime) :
    2 * n ∈ stormerSet := by
  rw [mem_stormerSet_iff_stormerFun]
  exact ⟨4 * n ^ 2 + 1, isPrimeOneModFour_iff.mpr ⟨hp, by omega⟩,
    stormerFun_four_mul_sq_add_one hn hp⟩

/-- `S(157) = 28`. -/
theorem stormerFun_157 : stormerFun 157 = 28 := by
  refine IsStormerPair.stormerFun_eq ?_
  rw [isStormerPair_iff_half_dvd]
  refine ⟨isPrimeOneModFour_iff.mpr ⟨?_, by decide⟩, by decide, by decide, ⟨5, by norm_num⟩⟩
  norm_num

/-- `S(353) = 42`. -/
theorem stormerFun_353 : stormerFun 353 = 42 := by
  refine IsStormerPair.stormerFun_eq ?_
  rw [isStormerPair_iff_half_dvd]
  refine ⟨isPrimeOneModFour_iff.mpr ⟨?_, by decide⟩, by decide, by decide, ⟨5, by norm_num⟩⟩
  norm_num

/-- `S(233) = 89`. -/
theorem stormerFun_233 : stormerFun 233 = 89 := by
  refine IsStormerPair.stormerFun_eq ?_
  rw [isStormerPair_iff_half_dvd]
  refine ⟨isPrimeOneModFour_iff.mpr ⟨?_, by decide⟩, by decide, by decide, ⟨34, by norm_num⟩⟩
  norm_num

/-- `89` is a Størmer number (`89 ^ 2 + 1 = 2 * 17 * 233`, Table 1 entry `(233, 89)`). -/
theorem mem_stormerSet_89 : 89 ∈ stormerSet := by
  rw [mem_stormerSet_iff_stormerFun]
  refine ⟨233, isPrimeOneModFour_iff.mpr ⟨by norm_num, by decide⟩, stormerFun_233⟩

/-- Literal list of the `75` integers printed in Table 2 (L229–241) of the source preprint. -/
def table2List : List ℕ :=
  [1, 2, 4, 5, 6, 9, 10, 11, 12, 14, 15, 16, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 33, 34,
    35, 36, 37, 39, 40, 42, 44, 45, 48, 49, 51, 52, 53, 54, 56, 58, 59, 60, 61, 62, 63, 64, 65,
    66, 67, 69, 71, 74, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 90, 92, 94, 95, 96, 97,
    101, 102, 103, 104, 106, 107]

/-- Definitional equality for `table2List`. -/
theorem table2List_def :
    table2List =
      [1, 2, 4, 5, 6, 9, 10, 11, 12, 14, 15, 16, 19, 20, 22, 23, 24, 25, 26, 27, 28, 29, 33, 34,
        35, 36, 37, 39, 40, 42, 44, 45, 48, 49, 51, 52, 53, 54, 56, 58, 59, 60, 61, 62, 63, 64,
        65, 66, 67, 69, 71, 74, 77, 78, 79, 80, 81, 82, 84, 85, 86, 87, 88, 90, 92, 94, 95, 96,
        97, 101, 102, 103, 104, 106, 107] := by
  rfl

/-- Erratum witness for Table 2 (L229–241): `89` is a Størmer number (with `S(233) = 89`), yet
`89` is omitted from `table2List`. -/
theorem table2_omits_89 :
    89 ∈ stormerSet ∧ 89 ∈ Nat.stormerNumbers ∧ 89 ∉ table2List := by
  refine ⟨mem_stormerSet_89, ?_, ?_⟩
  · rw [← conwayGuyStormerSet_eq_stormerNumbers]
    exact mem_conwayGuyStormerSet_of_mem_stormerSet mem_stormerSet_89
  · rw [table2List_def]
    decide

end Examples

/-! ### Prime Bounds, Everest–Harman Conjecture, Erratum Disproof, and Mertens Asymptotic -/

section DensityAndAsymptotics

/-- Any Størmer pair `(p, x₀)` satisfies `2 * x₀ + 1 ≤ p ≤ x₀ ^ 2 + 1`. -/
theorem stormerPair_bounds {p x₀ : ℕ} (h : IsStormerPair p x₀) :
    2 * x₀ + 1 ≤ p ∧ p ≤ x₀ ^ 2 + 1 :=
  ⟨h.two_mul_add_one_le, Nat.le_of_dvd (Nat.succ_pos _) h.dvd_sq_add_one⟩

/-- Erratum witness for Section 3 (L385): `L385` writes `x₀ ^ 2 ≡ 1 mod p` instead of
`x₀ ^ 2 ≡ -1 mod p`. For every Størmer pair `(p, x₀)`, `(x₀ : ZMod p) ^ 2 = -1` and
`(x₀ : ZMod p) ^ 2 ≠ 1` (witnessed concretely at `p = 5, x₀ = 2`). -/
theorem heuristic_sq_mod_erratum {p x₀ : ℕ} (h : IsStormerPair p x₀) :
    (x₀ : ZMod p) ^ 2 = -1 ∧ (x₀ : ZMod p) ^ 2 ≠ 1 ∧
      (2 : ZMod 5) ^ 2 = -1 ∧ (2 : ZMod 5) ^ 2 ≠ 1 := by
  have hsq : (x₀ : ZMod p) ^ 2 = -1 := (isStormerPair_def p x₀).mp h |>.2.2.2
  have hne : (x₀ : ZMod p) ^ 2 ≠ 1 := by
    intro h1
    have hneg : (-1 : ZMod p) = 1 := hsq.symm.trans h1
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      calc ((2 : ℕ) : ZMod p) = (1 : ZMod p) + 1 := by norm_num
        _ = (1 : ZMod p) - (-1 : ZMod p) := by ring
        _ = 0 := by rw [hneg, sub_self]
    have hd2 : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hd2
    have h5 := h.isPrimeOneModFour.five_le
    omega
  exact ⟨hsq, hne, by decide, by decide⟩

/-- The Everest–Harman conjecture is equivalent to `stormerSet` having asymptotic natural density
`Real.log 2`. -/
theorem everestHarman_conjecture_iff_stormerSet :
    Nat.EverestHarmanStormerConjecture ↔
      ProbabilityTheory.HasAsymptoticDensity stormerSet (Real.log 2) := by
  have hset : stormerSet = {n : ℕ | 1 < n ∧ Nat.IsStormerNumber n} := by
    rw [stormerSet_eq_stormerNumbers_sdiff_one]
    ext n
    simp only [Set.mem_sdiff, Nat.mem_stormerNumbers_iff, Set.mem_singleton_iff,
      Set.mem_ofPred_eq]
    exact ⟨fun ⟨hn, hne⟩ ↦ ⟨by have := hn.one_le; omega, hn⟩,
      fun ⟨hlt, hn⟩ ↦ ⟨hn, by omega⟩⟩
  rw [Nat.everestHarmanStormerConjecture_iff_one_lt, hset]

private lemma not_mem_stormerNumbers_of_prod_list (n : ℕ) (ps : List ℕ)
    (hprod : ps.prod = n ^ 2 + 1) (hprime : ∀ p ∈ ps, p.Prime ∧ p < 2 * n) :
    n ∉ Nat.stormerNumbers := by
  rw [Nat.mem_stormerNumbers_iff, Nat.isStormerNumber_iff]
  rintro ⟨_, p, hp, hdvd, hle⟩
  rw [← hprod] at hdvd
  have hex : ∃ q ∈ ps, p = q := by
    clear hprod
    induction ps with
    | nil =>
      rw [List.prod_nil] at hdvd
      exact absurd hdvd hp.not_dvd_one
    | cons a l ih =>
      rw [List.prod_cons] at hdvd
      rcases hp.dvd_mul.mp hdvd with hpa | hpl
      · have ha : a.Prime := (hprime a List.mem_cons_self).1
        rcases (Nat.dvd_prime ha).mp hpa with hp1 | rfl
        · exact absurd hp1 hp.ne_one
        · exact ⟨_, List.mem_cons_self, rfl⟩
      · obtain ⟨q, hq_mem, hpeq⟩ := ih (fun x hx ↦ hprime x (List.mem_cons_of_mem a hx)) hpl
        exact ⟨q, List.mem_cons_of_mem a hq_mem, hpeq⟩
  obtain ⟨q, hq_mem, rfl⟩ := hex
  have hlt := (hprime _ hq_mem).2
  omega

/-- Erratum witness for Table 3 (`N = 100`, L367): Table 3 reports `86` Størmer numbers among
`1..100`, whereas at least the `16` integers `3, 7, 8, 13, 17, 18, 21, 30, 31, 32, 38, 41, 43, 46,
47, 50` in `1..100` fail `Nat.IsStormerNumber`, so at most `84` (and hence not `86`) integers in
`Set.Icc 1 100` belong to `Nat.stormerNumbers` or `stormerSet`. -/
theorem table3_100_erratum :
    (Set.Icc 1 100 ∩ Nat.stormerNumbers).ncard ≤ 84 ∧
      (Set.Icc 1 100 ∩ Nat.stormerNumbers).ncard ≠ 86 ∧
      (Set.Icc 1 100 ∩ stormerSet).ncard ≤ 84 ∧
      (Set.Icc 1 100 ∩ stormerSet).ncard ≠ 86 := by
  have hn3 : 3 ∉ Nat.stormerNumbers :=
    not_mem_stormerNumbers_of_prod_list 3 [2, 5] (by norm_num) (by decide)
  have hn7 : 7 ∉ Nat.stormerNumbers :=
    not_mem_stormerNumbers_of_prod_list 7 [2, 5, 5] (by norm_num) (by decide)
  have hn8 : 8 ∉ Nat.stormerNumbers :=
    not_mem_stormerNumbers_of_prod_list 8 [5, 13] (by norm_num) (by decide)
  have hn13 : 13 ∉ Nat.stormerNumbers :=
    not_mem_stormerNumbers_of_prod_list 13 [2, 5, 17] (by norm_num) (by decide)
  have hn17 : 17 ∉ Nat.stormerNumbers :=
    not_mem_stormerNumbers_of_prod_list 17 [2, 5, 29] (by norm_num) (by decide)
  have hn18 : 18 ∉ Nat.stormerNumbers :=
    not_mem_stormerNumbers_of_prod_list 18 [5, 5, 13] (by norm_num) (by decide)
  have hn21 : 21 ∉ Nat.stormerNumbers :=
    not_mem_stormerNumbers_of_prod_list 21 [2, 13, 17] (by norm_num) (by decide)
  have hn30 : 30 ∉ Nat.stormerNumbers :=
    not_mem_stormerNumbers_of_prod_list 30 [17, 53] (by norm_num) (by decide)
  have hn31 : 31 ∉ Nat.stormerNumbers :=
    not_mem_stormerNumbers_of_prod_list 31 [2, 13, 37] (by norm_num) (by decide)
  have hn32 : 32 ∉ Nat.stormerNumbers :=
    not_mem_stormerNumbers_of_prod_list 32 [5, 5, 41] (by norm_num) (by decide)
  have hn38 : 38 ∉ Nat.stormerNumbers :=
    not_mem_stormerNumbers_of_prod_list 38 [5, 17, 17] (by norm_num) (by decide)
  have hn41 : 41 ∉ Nat.stormerNumbers :=
    not_mem_stormerNumbers_of_prod_list 41 [2, 29, 29] (by norm_num) (by decide)
  have hn43 : 43 ∉ Nat.stormerNumbers :=
    not_mem_stormerNumbers_of_prod_list 43 [2, 5, 5, 37] (by norm_num) (by decide)
  have hn46 : 46 ∉ Nat.stormerNumbers :=
    not_mem_stormerNumbers_of_prod_list 46 [29, 73] (by norm_num) (by decide)
  have hn47 : 47 ∉ Nat.stormerNumbers :=
    not_mem_stormerNumbers_of_prod_list 47 [2, 5, 13, 17] (by norm_num) (by decide)
  have hn50 : 50 ∉ Nat.stormerNumbers :=
    not_mem_stormerNumbers_of_prod_list 50 [41, 61] (by norm_num) (by decide)
  let bad : Finset ℕ := {3, 7, 8, 13, 17, 18, 21, 30, 31, 32, 38, 41, 43, 46, 47, 50}
  let good : Finset ℕ := Finset.Icc 1 100 \ bad
  have hgood_card : good.card = 84 := by decide
  have hsub1 : Set.Icc 1 100 ∩ Nat.stormerNumbers ⊆ (good : Set ℕ) := by
    intro n hn
    rw [Finset.mem_coe, Finset.mem_sdiff, Finset.mem_Icc]
    refine ⟨hn.1, fun hbad ↦ ?_⟩
    simp only [bad, Finset.mem_insert, Finset.mem_singleton] at hbad
    rcases hbad with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
        rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl <;>
      exact absurd hn.2 (by assumption)
  have hle1 : (Set.Icc 1 100 ∩ Nat.stormerNumbers).ncard ≤ 84 := by
    calc (Set.Icc 1 100 ∩ Nat.stormerNumbers).ncard
        ≤ (good : Set ℕ).ncard := Set.ncard_le_ncard hsub1 good.finite_toSet
      _ = good.card := Set.ncard_coe_finset good
      _ = 84 := hgood_card
  have hsub2 : Set.Icc 1 100 ∩ stormerSet ⊆ Set.Icc 1 100 ∩ Nat.stormerNumbers := by
    intro n hn
    refine ⟨hn.1, ?_⟩
    rw [stormerSet_eq_stormerNumbers_sdiff_one] at hn
    exact hn.2.1
  have hle2 : (Set.Icc 1 100 ∩ stormerSet).ncard ≤ 84 :=
    (Set.ncard_le_ncard hsub2 ((Set.finite_Icc 1 100).subset Set.inter_subset_left)).trans hle1
  exact ⟨hle1, by omega, hle2, by omega⟩

/-- For every `1 ≤ N`, the Conway–Guy count `(Set.Icc 1 N ∩ Nat.stormerNumbers).ncard` exceeds
the Definition 2.1 count `(Set.Icc 1 N ∩ stormerSet).ncard` by exactly `1` (corresponding to
`1 ∈ Nat.stormerNumbers \ stormerSet`). -/
theorem card_Icc_stormerNumbers_eq_card_Icc_stormerSet_add_one {N : ℕ} (hN : 1 ≤ N) :
    (Set.Icc 1 N ∩ Nat.stormerNumbers).ncard = (Set.Icc 1 N ∩ stormerSet).ncard + 1 := by
  have hfin_f : (Set.Icc 1 N ∩ stormerSet).Finite :=
    (Set.finite_Icc 1 N).subset Set.inter_subset_left
  have hsub : Set.Icc 1 N ∩ Nat.stormerNumbers = insert 1 (Set.Icc 1 N ∩ stormerSet) := by
    ext k
    simp only [Set.mem_insert_iff, Set.mem_inter_iff, Set.mem_Icc,
      Nat.mem_stormerNumbers_iff]
    have hiff : k ∈ stormerSet ↔ Nat.IsStormerNumber k ∧ k ≠ 1 := by
      rw [stormerSet_eq_stormerNumbers_sdiff_one]
      simp [Nat.mem_stormerNumbers_iff]
    constructor
    · rintro ⟨hk, hks⟩
      rcases eq_or_ne k 1 with rfl | hne
      · exact Or.inl rfl
      · exact Or.inr ⟨hk, hiff.mpr ⟨hks, hne⟩⟩
    · rintro (rfl | ⟨hk, hks⟩)
      · exact ⟨⟨le_rfl, hN⟩, Nat.isStormerNumber_one⟩
      · exact ⟨hk, (hiff.mp hks).1⟩
  have h1not : (1 : ℕ) ∉ Set.Icc 1 N ∩ stormerSet := fun h ↦ one_not_mem_stormerSet h.2
  rw [hsub, Set.ncard_insert_of_notMem h1not hfin_f]

/-- The Everest–Harman conjecture is equivalent to the proportion of elements of `stormerSet` in
`Set.Icc 1 N` converging to `Real.log 2` as `N → ∞`. -/
theorem everestHarman_conjecture_iff_tendsto_card_Icc :
    Nat.EverestHarmanStormerConjecture ↔
      Filter.Tendsto
        (fun N : ℕ ↦ ((Set.Icc 1 N ∩ stormerSet).ncard : ℝ) / (N : ℝ))
        Filter.atTop (nhds (Real.log 2)) := by
  classical
  rw [Nat.everestHarmanStormerConjecture_iff_tendsto_card_Icc]
  let f : ℕ → ℝ := fun N ↦ ((Set.Icc 1 N ∩ stormerSet).ncard : ℝ) / (N : ℝ)
  let g : ℕ → ℝ := fun N ↦ ((Set.Icc 1 N ∩ Nat.stormerNumbers).ncard : ℝ) / (N : ℝ)
  have hdiff : Filter.Tendsto (fun N : ℕ ↦ g N - f N) Filter.atTop (nhds 0) := by
    have hev : ∀ᶠ N : ℕ in Filter.atTop, g N - f N = 1 / (N : ℝ) := by
      filter_upwards [Filter.eventually_ge_atTop 1] with N hN
      have hcard := card_Icc_stormerNumbers_eq_card_Icc_stormerSet_add_one hN
      dsimp only [f, g]
      rw [hcard, Nat.cast_add, Nat.cast_one, add_div, add_sub_cancel_left]
    exact (tendsto_one_div_atTop_nhds_zero_nat :
      Filter.Tendsto (fun N : ℕ ↦ (1 : ℝ) / (N : ℝ)) Filter.atTop (nhds 0)).congr'
      (hev.mono fun _ h ↦ h.symm)
  constructor
  · intro hg
    have hg' : Filter.Tendsto g Filter.atTop (nhds (Real.log 2)) := hg
    have hf := hg'.sub hdiff
    rw [sub_zero] at hf
    exact hf.congr fun N ↦ by ring
  · intro hf
    have hf' : Filter.Tendsto f Filter.atTop (nhds (Real.log 2)) := hf
    have hg := hf'.add hdiff
    rw [add_zero] at hg
    exact hg.congr fun N ↦ by ring

/-- By Chebyshev's upper bound, the prime density `Nat.primeCounting n / n` converges to `0`. -/
theorem tendsto_primeCounting_div_atTop_zero :
    Filter.Tendsto (fun n : ℕ ↦ (Nat.primeCounting n : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
  have hpi_nat : ∀ᶠ n : ℕ in Filter.atTop,
      (Nat.primeCounting n : ℝ) ≤ (Real.log 4 + 1) * (n : ℝ) / Real.log (n : ℝ) := by
    have hcomp := (tendsto_natCast_atTop_atTop :
      Filter.Tendsto (Nat.cast : ℕ → ℝ) Filter.atTop Filter.atTop).eventually
      (Chebyshev.eventually_primeCounting_le zero_lt_one)
    filter_upwards [hcomp] with n hn
    simpa [Nat.floor_natCast] using hn
  have hbound : ∀ᶠ n : ℕ in Filter.atTop,
      (Nat.primeCounting n : ℝ) / (n : ℝ) ≤ (Real.log 4 + 1) / Real.log (n : ℝ) := by
    filter_upwards [hpi_nat, Filter.eventually_ge_atTop 2] with n hn hn2
    have hn0 : (0 : ℝ) < (n : ℝ) := by exact_mod_cast (by omega : 0 < n)
    have hlog0 : Real.log (n : ℝ) ≠ 0 := (Real.log_pos (by exact_mod_cast hn2)).ne'
    calc (Nat.primeCounting n : ℝ) / (n : ℝ)
        ≤ ((Real.log 4 + 1) * (n : ℝ) / Real.log (n : ℝ)) / (n : ℝ) :=
          div_le_div_of_nonneg_right hn hn0.le
      _ = (Real.log 4 + 1) / Real.log (n : ℝ) := by
          have : (n : ℝ) ≠ 0 := hn0.ne'
          field_simp
  have hrhs : Filter.Tendsto (fun n : ℕ ↦ (Real.log 4 + 1) / Real.log (n : ℝ))
      Filter.atTop (nhds 0) :=
    tendsto_const_nhds.div_atTop
      (Real.tendsto_log_atTop.comp tendsto_natCast_atTop_atTop)
  exact squeeze_zero' (Filter.Eventually.of_forall fun n ↦ by positivity) hbound hrhs

/-- The proportion of primes `p ≡ 1 [MOD 4]` with `p ≤ n` converges to `0` as `n → ∞`. -/
theorem tendsto_card_stormer_prime_le_div_zero :
    Filter.Tendsto
      (fun n : ℕ ↦
        (((Finset.Icc 1 n).filter (fun p ↦ IsPrimeOneModFour p)).card : ℝ) / (n : ℝ))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_) tendsto_primeCounting_div_atTop_zero
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  have hsub : (Finset.Icc 1 n).filter (fun p ↦ IsPrimeOneModFour p) ⊆ Nat.primesLE n := by
    intro p hp
    rw [Finset.mem_filter, Finset.mem_Icc] at hp
    exact Nat.mem_primesLE.mpr ⟨hp.1.2, hp.2.prime⟩
  have hcard : ((Finset.Icc 1 n).filter (fun p ↦ IsPrimeOneModFour p)).card ≤
      Nat.primeCounting n :=
    (Finset.card_le_card hsub).trans_eq (Nat.primesLE_card_eq_primeCounting n)
  exact_mod_cast hcard

/-- The proportion of Størmer numbers `S(p)` indexed by primes `p ≤ n` converges to `0` as
`n → ∞`. -/
theorem tendsto_card_stormerFun_image_le_div_zero :
    Filter.Tendsto
      (fun n : ℕ ↦
        ((((Finset.Icc 1 n).filter (fun p ↦ IsPrimeOneModFour p)).image stormerFun).card : ℝ) /
          (n : ℝ))
      Filter.atTop (nhds 0) := by
  refine squeeze_zero (fun n ↦ by positivity) (fun n ↦ ?_)
    tendsto_card_stormer_prime_le_div_zero
  refine div_le_div_of_nonneg_right ?_ (Nat.cast_nonneg n)
  exact_mod_cast Finset.card_image_le

/-- Disproof of the literal `p ≤ n` cutoff: `|{S(p) | p ≤ n}| / n` does not converge to
`Real.log 2` (it converges to `0`). -/
theorem not_tendsto_card_stormerFun_image_le_div_log_two :
    ¬ Filter.Tendsto
      (fun n : ℕ ↦
        ((((Finset.Icc 1 n).filter (fun p ↦ IsPrimeOneModFour p)).image stormerFun).card : ℝ) /
          (n : ℝ))
      Filter.atTop (nhds (Real.log 2)) := by
  intro hlim
  have h0 : Real.log 2 = 0 := tendsto_nhds_unique hlim tendsto_card_stormerFun_image_le_div_zero
  have hpos : 0 < Real.log 2 := Real.log_pos one_lt_two
  linarith

/-- Log-log asymptotic: `log (log (x ^ 2)) - log (log (2 * x)) → log 2` as `x → ∞`. -/
theorem tendsto_log_log_sq_sub_log_log_two_mul :
    Filter.Tendsto (fun x : ℝ ↦ Real.log (Real.log (x ^ 2)) - Real.log (Real.log (2 * x)))
      Filter.atTop (nhds (Real.log 2)) := by
  have hdiv_log : Filter.Tendsto (fun x : ℝ ↦ Real.log 2 / Real.log x + 1)
      Filter.atTop (nhds (0 + 1)) :=
    (tendsto_const_nhds.div_atTop Real.tendsto_log_atTop).add tendsto_const_nhds
  rw [zero_add] at hdiv_log
  have harg : Filter.Tendsto (fun x : ℝ ↦ 2 / (Real.log 2 / Real.log x + 1))
      Filter.atTop (nhds (2 / 1)) :=
    tendsto_const_nhds.div hdiv_log one_ne_zero
  rw [div_one] at harg
  have hlog : Filter.Tendsto (fun x : ℝ ↦ Real.log (2 / (Real.log 2 / Real.log x + 1)))
      Filter.atTop (nhds (Real.log 2)) :=
    (Real.continuousAt_log two_ne_zero).tendsto.comp harg
  refine hlog.congr' ?_
  filter_upwards [Filter.eventually_gt_atTop (1 : ℝ)] with x hx
  have hx0 : 0 < x := zero_lt_one.trans hx
  have hlogx : 0 < Real.log x := Real.log_pos hx
  have hlog2 : 0 < Real.log 2 := Real.log_pos one_lt_two
  have hsq : Real.log (x ^ 2) = 2 * Real.log x := by
    rw [Real.log_pow]
    norm_cast
  have hmul : Real.log (2 * x) = Real.log 2 + Real.log x :=
    Real.log_mul two_ne_zero hx0.ne'
  have hden : Real.log 2 + Real.log x ≠ 0 := (add_pos hlog2 hlogx).ne'
  have hnum : 2 * Real.log x ≠ 0 := (mul_pos two_pos hlogx).ne'
  rw [hsq, hmul, ← Real.log_div hnum hden]
  congr 1
  field_simp

/-- By Mertens' second estimate, `M₂(x ^ 2) - M₂(2 * x) → log 2` as `x → ∞`. -/
theorem tendsto_mertensSecondSum_sq_sub_two_mul :
    Filter.Tendsto
      (fun x : ℝ ↦ EulerProduct.mertensSecondSum (x ^ 2) - EulerProduct.mertensSecondSum (2 * x))
      Filter.atTop (nhds (Real.log 2)) := by
  have h1 : Filter.Tendsto
      (fun x : ℝ ↦ EulerProduct.mertensSecondSum (x ^ 2) - Real.log (Real.log (x ^ 2)))
      Filter.atTop (nhds EulerProduct.meisselMertensConstant) :=
    EulerProduct.tendsto_mertensSecondSum_sub_log_log.comp
      (Filter.tendsto_pow_atTop (by decide : 2 ≠ 0))
  have h2 : Filter.Tendsto
      (fun x : ℝ ↦ EulerProduct.mertensSecondSum (2 * x) - Real.log (Real.log (2 * x)))
      Filter.atTop (nhds EulerProduct.meisselMertensConstant) :=
    EulerProduct.tendsto_mertensSecondSum_sub_log_log.comp
      (Filter.tendsto_id.const_mul_atTop two_pos)
  have hsub := h1.sub h2
  rw [sub_self] at hsub
  have hsum := hsub.add tendsto_log_log_sq_sub_log_log_two_mul
  rw [zero_add] at hsum
  exact hsum.congr fun x ↦ by ring

private lemma primesBelow_ceil_subset_primesLE_floor {y : ℝ} (hy : 0 ≤ y) :
    Nat.primesBelow ⌈y⌉₊ ⊆ Nat.primesLE ⌊y⌋₊ := fun p hp ↦ by
  rw [Nat.mem_primesBelow, Nat.lt_ceil] at hp
  rw [Nat.mem_primesLE, Nat.le_floor_iff hy]
  exact ⟨hp.1.le, hp.2⟩

/-- The Mertens difference `M₂(x ^ 2) - ∑_{p < 2 * x} 1 / p` converges to `log 2` as `x → ∞`. -/
theorem tendsto_mertensSecondSum_sq_sub_primesBelow :
    Filter.Tendsto
      (fun x : ℝ ↦
        EulerProduct.mertensSecondSum (x ^ 2) - ∑ p ∈ Nat.primesBelow ⌈2 * x⌉₊, (1 / (p : ℝ)))
      Filter.atTop (nhds (Real.log 2)) := by
  have htail : Filter.Tendsto
      (fun x : ℝ ↦
        EulerProduct.mertensSecondSum (2 * x) - ∑ p ∈ Nat.primesBelow ⌈2 * x⌉₊, (1 / (p : ℝ)))
      Filter.atTop (nhds 0) := by
    have h0 : Filter.Tendsto (fun x : ℝ ↦ 1 / (2 * x)) Filter.atTop (nhds 0) :=
      tendsto_const_nhds.div_atTop (Filter.tendsto_id.const_mul_atTop two_pos)
    refine squeeze_zero' ?_ ?_ h0
    · filter_upwards [Filter.eventually_ge_atTop (0 : ℝ)] with x hx
      rw [EulerProduct.mertensSecondSum_eq]
      exact sub_nonneg.mpr (Finset.sum_le_sum_of_subset_of_nonneg
        (primesBelow_ceil_subset_primesLE_floor (by linarith)) fun _ _ _ ↦ by positivity)
    · filter_upwards [Filter.eventually_ge_atTop (1 : ℝ)] with x hx
      rw [EulerProduct.mertensSecondSum_eq]
      have hx2 : 0 ≤ 2 * x := by linarith
      have hsub := primesBelow_ceil_subset_primesLE_floor hx2
      rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]
      by_cases hne : (Nat.primesLE ⌊2 * x⌋₊ \ Nat.primesBelow ⌈2 * x⌉₊).Nonempty
      · obtain ⟨p, hp⟩ := hne
        have heq_real : ∀ q ∈ Nat.primesLE ⌊2 * x⌋₊ \ Nat.primesBelow ⌈2 * x⌉₊,
            (q : ℝ) = 2 * x := by
          intro q hq
          rw [Finset.mem_sdiff, Nat.mem_primesLE, Nat.mem_primesBelow, Nat.lt_ceil,
            Nat.le_floor_iff hx2] at hq
          by_contra hne_q
          have hlt : (q : ℝ) < 2 * x := lt_of_le_of_ne hq.1.1 hne_q
          exact hq.2 ⟨hlt, hq.1.2⟩
        have hsing : Nat.primesLE ⌊2 * x⌋₊ \ Nat.primesBelow ⌈2 * x⌉₊ = {p} :=
          Finset.eq_singleton_iff_unique_mem.mpr ⟨hp, fun q hq ↦ by
            exact_mod_cast (heq_real q hq).trans (heq_real p hp).symm⟩
        rw [hsing, Finset.sum_singleton, heq_real p hp]
      · rw [Finset.not_nonempty_iff_eq_empty.mp hne, Finset.sum_empty]
        positivity
  have hsum := tendsto_mertensSecondSum_sq_sub_two_mul.add htail
  rw [add_zero] at hsum
  exact hsum.congr fun x ↦ by ring

/-- The prime reciprocal sum over primes in `[2 * x, x ^ 2]` converges to `log 2` as `x → ∞`. -/
theorem tendsto_sum_primes_two_mul_le_sq :
    Filter.Tendsto
      (fun x : ℝ ↦ ∑ p ∈ Nat.primesLE ⌊x ^ 2⌋₊ \ Nat.primesBelow ⌈2 * x⌉₊, (1 / (p : ℝ)))
      Filter.atTop (nhds (Real.log 2)) := by
  refine tendsto_mertensSecondSum_sq_sub_primesBelow.congr' ?_
  filter_upwards [Filter.eventually_ge_atTop (2 : ℝ)] with x hx
  rw [EulerProduct.mertensSecondSum_eq]
  have hsub : Nat.primesBelow ⌈2 * x⌉₊ ⊆ Nat.primesLE ⌊x ^ 2⌋₊ := by
    intro p hp
    rw [Nat.mem_primesBelow, Nat.lt_ceil] at hp
    rw [Nat.mem_primesLE, Nat.le_floor_iff (sq_nonneg x)]
    have hx2 : 2 * x ≤ x ^ 2 := by nlinarith
    exact ⟨hp.1.le.trans hx2, hp.2⟩
  rw [← Finset.sum_sdiff hsub, add_sub_cancel_right]

end DensityAndAsymptotics

end Papers.arxiv_2511_03030
