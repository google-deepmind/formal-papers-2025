module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Satvik Beri, Joshua Zelinsky, "On near
   superperfect numbers, the Goormaghtigh conjecture, and Mertens' theorem", arXiv:2505.08160,
   https://arxiv.org/abs/2505.08160. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.ArithmeticFunction.NearPerfect
public import PaperLib.NumberTheory.Prime.Mersenne.Wagstaff
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import TauCeti.Data.Nat.ExactDivisor

import Mathlib.Tactic.NormNum.Prime
import TauCeti.NumberTheory.ArithmeticFunction.Sigma.Basic
import TauCeti.NumberTheory.SumPrimeReciprocals

/-!
# Definitions and Foundational Properties for Near Superperfect and Kalita–Saikia Numbers

Core predicates, arithmetic functions, introductory theorems, and concrete benchmarks for Satvik
Beri and Joshua Zelinsky, *On near superperfect numbers, the Goormaghtigh conjecture, and Mertens'
theorem* (`arXiv:2505.08160v1`).

## Main declarations

- Section 1 & Section 3 predicates and witnesses: `IsSuperperfect`, `IsNearSuperperfectWith`,
  `IsNearSuperperfect`, `IsDeficientSuperperfectWith`, `IsDeficientSuperperfect`,
  `IsDeficientPerfectWith`, `IsDeficientPerfect`, `IsNearOrDeficientSuperperfect`,
  `isNearSuperperfect_of_prime_two_pow_sub_one`, `isNearSuperperfect_mersenne`,
  `isNearSuperperfect_eight`, `isNearSuperperfect_twenty_one`,
  `isNearSuperperfect_five_hundred_twelve`, `not_isNearSuperperfect_one`,
  `not_isNearSuperperfect_prime_pow_of_prime_sigma`.
- Kalita–Saikia numbers: `IsKalitaSaikiaNumber`, `isKalitaSaikiaNumber_iff_dvd_not_dvd`,
  `isKalitaSaikiaNumber_iff_factorization`, `IsKalitaSaikiaNumber.even_factorization_of_odd`,
  `IsKalitaSaikiaNumber.mul_of_coprime`, `isKalitaSaikiaNumber_of_mem_initial_finset`,
  `NoOddKalitaSaikiaNearSuperperfectConjecture`.
- Norton and Kalita–Norton–Saikia functions: `nthPrimeOneIndexed`, `kalitaNortonSaikiaProd`,
  `exists_two_lt_kalitaNortonSaikiaProd`, `kalitaNortonSaikiaFn`, `nortonFn`, `kalitaSaikiaFn`,
  `kalitaSaikiaFourFn`, `kalitaNortonSaikiaFn_spec`, `kalitaNortonSaikiaFn_eq_iff`.
- OEIS A337343 & Section 4 variants: `prevOddPrime`, `prevOddPrime_spec`, `oeisA337343Fn`,
  `isMultiplicative_oeisA337343Fn`, `oeisA337343Fn_two_pow`, `oeisA337343Fn_odd_prime_pow`,
  `IsTypeIINearSuperperfectWith`, `IsTypeIINearSuperperfect`, `IsTypeIIDeficientSuperperfectWith`,
  `IsTypeIIDeficientSuperperfect`, `IsKNearSuperperfect`, `IsTypeIIKNearSuperperfect`,
  `IsHybridSuperperfect`, `hybridSuperperfectSet`.

## Source correspondence

`arXiv:2505.08160v1` (`main.tex`):
- Section 1 (lines 83–92): superperfect and near superperfect numbers, Mersenne and prime-power
  theorems, witnesses (`8`, `512`), and Kalita–Saikia numbers up to `1156`.
- Section 2 (`\label{Norton-Grun definition}`,
  `\label{Kalita and Saikia variant of Norton's function}`,
  `\label{conjecture that there no odd Kalita-Saikia near superperfect}`,
  `\label{Kalita and Saikia second variant of Norton's function}`,
  `\label{Kalita and Saikia generalform of Norton's function}`, line 282): `nortonFn`,
  `kalitaSaikiaFn`, `NoOddKalitaSaikiaNearSuperperfectConjecture`, `kalitaSaikiaFourFn`,
  `kalitaNortonSaikiaFn`, `oeisA337343Fn`.
- Section 3 (lines 297–304) & Section 4 (lines 367–408): `isNearSuperperfect_twenty_one`,
  `IsDeficientPerfect`, `IsDeficientSuperperfect`, `IsNearOrDeficientSuperperfect`, and
  Type II / $k$-near / $a$-$b$ hybrid superperfect numbers.

## Formalization notes

None.
-/

@[expose] public section

namespace Papers.arxiv_2505_08160

open Nat Filter Finset
open scoped ArithmeticFunction.sigma Topology

/-! ### 1. Superperfect, Near Superperfect, Deficient Superperfect, and Set `Q` -/

section SuperperfectPredicates

/-- A positive integer `n` is **superperfect** if `σ 1 (σ 1 n) = 2 * n`. -/
def IsSuperperfect (n : ℕ) : Prop := 0 < n ∧ σ 1 (σ 1 n) = 2 * n
theorem isSuperperfect_def (n : ℕ) : IsSuperperfect n = (0 < n ∧ σ 1 (σ 1 n) = 2 * n) := rfl
@[simp, grind =] theorem isSuperperfect_iff {n : ℕ} :
    IsSuperperfect n ↔ 0 < n ∧ σ 1 (σ 1 n) = 2 * n := Iff.rfl
/-- Computable decidability of `IsSuperperfect`. -/
scoped instance instDecidableIsSuperperfect (n : ℕ) : Decidable (IsSuperperfect n) :=
  decidable_of_iff' _ isSuperperfect_iff
/-- Every superperfect number is positive. -/
theorem IsSuperperfect.pos {n : ℕ} (h : IsSuperperfect n) : 0 < n := h.1

/-- A positive integer `n` is **near superperfect with omitted divisor `d`** if `d ∈ n.divisors`
and `2 * n + d = σ 1 (σ 1 n)`. -/
def IsNearSuperperfectWith (d n : ℕ) : Prop :=
  0 < n ∧ d ∈ n.divisors ∧ 2 * n + d = σ 1 (σ 1 n)
theorem isNearSuperperfectWith_def (d n : ℕ) :
    IsNearSuperperfectWith d n = (0 < n ∧ d ∈ n.divisors ∧ 2 * n + d = σ 1 (σ 1 n)) := rfl
@[simp, grind =] theorem isNearSuperperfectWith_iff {d n : ℕ} :
    IsNearSuperperfectWith d n ↔ 0 < n ∧ d ∈ n.divisors ∧ 2 * n + d = σ 1 (σ 1 n) := Iff.rfl
/-- Computable decidability of `IsNearSuperperfectWith`. -/
scoped instance instDecidableIsNearSuperperfectWith (d n : ℕ) :
    Decidable (IsNearSuperperfectWith d n) :=
  decidable_of_iff' _ isNearSuperperfectWith_iff

/-- A positive integer `n` is **near superperfect** if `2 * n + d = σ 1 (σ 1 n)` for some positive
divisor `d` of `n`. -/
def IsNearSuperperfect (n : ℕ) : Prop := ∃ d : ℕ, IsNearSuperperfectWith d n
theorem isNearSuperperfect_def (n : ℕ) :
    IsNearSuperperfect n = ∃ d : ℕ, IsNearSuperperfectWith d n := rfl
@[simp, grind =] theorem isNearSuperperfect_iff {n : ℕ} :
    IsNearSuperperfect n ↔ ∃ d : ℕ, IsNearSuperperfectWith d n := Iff.rfl
theorem isNearSuperperfect_iff_mem_divisors {n : ℕ} :
    IsNearSuperperfect n ↔ 0 < n ∧ ∃ d ∈ n.divisors, 2 * n + d = σ 1 (σ 1 n) :=
  ⟨fun ⟨d, hp, hd, heq⟩ ↦ ⟨hp, d, hd, heq⟩, fun ⟨hp, d, hd, heq⟩ ↦ ⟨d, hp, hd, heq⟩⟩
/-- Computable decidability of `IsNearSuperperfect` via `n.divisors`. -/
scoped instance instDecidableIsNearSuperperfect (n : ℕ) : Decidable (IsNearSuperperfect n) :=
  decidable_of_iff' _ isNearSuperperfect_iff_mem_divisors
/-- Every near superperfect number is positive. -/
theorem IsNearSuperperfect.pos {n : ℕ} (h : IsNearSuperperfect n) : 0 < n :=
  let ⟨_, hw⟩ := h; hw.1
/-- Characterization of `IsNearSuperperfect` in terms of divisibility `d ∣ n` with `0 < d`. -/
theorem isNearSuperperfect_iff_exists_dvd {n : ℕ} :
    IsNearSuperperfect n ↔ 0 < n ∧ ∃ d : ℕ, d ∣ n ∧ 0 < d ∧ 2 * n + d = σ 1 (σ 1 n) := by
  rw [isNearSuperperfect_iff_mem_divisors]
  refine and_congr_right fun hn ↦ ⟨fun ⟨d, hd, heq⟩ ↦ ⟨d, dvd_of_mem_divisors hd,
    pos_of_mem_divisors hd, heq⟩, fun ⟨d, hdvd, _, heq⟩ ↦
      ⟨d, mem_divisors.mpr ⟨hdvd, hn.ne'⟩, heq⟩⟩

/-- A positive integer `n` is **deficient superperfect with divisor `d`** if `d ∈ n.divisors` and
`σ 1 (σ 1 n) + d = 2 * n`. -/
def IsDeficientSuperperfectWith (d n : ℕ) : Prop :=
  0 < n ∧ d ∈ n.divisors ∧ σ 1 (σ 1 n) + d = 2 * n
theorem isDeficientSuperperfectWith_def (d n : ℕ) :
    IsDeficientSuperperfectWith d n = (0 < n ∧ d ∈ n.divisors ∧ σ 1 (σ 1 n) + d = 2 * n) := rfl
@[simp, grind =] theorem isDeficientSuperperfectWith_iff {d n : ℕ} :
    IsDeficientSuperperfectWith d n ↔ 0 < n ∧ d ∈ n.divisors ∧ σ 1 (σ 1 n) + d = 2 * n := Iff.rfl
/-- Computable decidability of `IsDeficientSuperperfectWith`. -/
scoped instance instDecidableIsDeficientSuperperfectWith (d n : ℕ) :
    Decidable (IsDeficientSuperperfectWith d n) :=
  decidable_of_iff' _ isDeficientSuperperfectWith_iff
/-- Integer-cast subtraction form `2 * n - d = σ 1 (σ 1 n)` of `IsDeficientSuperperfectWith`. -/
theorem isDeficientSuperperfectWith_iff_intCast {d n : ℕ} :
    IsDeficientSuperperfectWith d n ↔
      0 < n ∧ d ∈ n.divisors ∧ 2 * (n : ℤ) - (d : ℤ) = (σ 1 (σ 1 n) : ℤ) :=
  ⟨fun ⟨hp, hd, heq⟩ ↦ ⟨hp, hd, by omega⟩, fun ⟨hp, hd, heq⟩ ↦ ⟨hp, hd, by omega⟩⟩

/-- A positive integer `n` is **deficient superperfect** if `σ 1 (σ 1 n) + d = 2 * n` for some
positive divisor `d` of `n`. -/
def IsDeficientSuperperfect (n : ℕ) : Prop := ∃ d : ℕ, IsDeficientSuperperfectWith d n
theorem isDeficientSuperperfect_def (n : ℕ) :
    IsDeficientSuperperfect n = ∃ d : ℕ, IsDeficientSuperperfectWith d n := rfl
@[simp, grind =] theorem isDeficientSuperperfect_iff {n : ℕ} :
    IsDeficientSuperperfect n ↔ ∃ d : ℕ, IsDeficientSuperperfectWith d n := Iff.rfl
theorem isDeficientSuperperfect_iff_mem_divisors {n : ℕ} :
    IsDeficientSuperperfect n ↔ 0 < n ∧ ∃ d ∈ n.divisors, σ 1 (σ 1 n) + d = 2 * n :=
  ⟨fun ⟨d, hp, hd, heq⟩ ↦ ⟨hp, d, hd, heq⟩, fun ⟨hp, d, hd, heq⟩ ↦ ⟨d, hp, hd, heq⟩⟩
/-- Computable decidability of `IsDeficientSuperperfect` via `n.divisors`. -/
scoped instance instDecidableIsDeficientSuperperfect (n : ℕ) :
    Decidable (IsDeficientSuperperfect n) :=
  decidable_of_iff' _ isDeficientSuperperfect_iff_mem_divisors
/-- Every deficient superperfect number is positive. -/
theorem IsDeficientSuperperfect.pos {n : ℕ} (h : IsDeficientSuperperfect n) : 0 < n :=
  let ⟨_, hw⟩ := h; hw.1
/-- `1` is deficient superperfect with divisor `d = 1` (`σ 1 (σ 1 1) + 1 = 2`). -/
theorem isDeficientSuperperfect_one : IsDeficientSuperperfect 1 :=
  ⟨1, Nat.one_pos, by simp, by simp⟩

/-- A positive integer `n` is **deficient-perfect with divisor `d`** if `d ∈ n.divisors` and
`σ 1 n + d = 2 * n`. -/
def IsDeficientPerfectWith (d n : ℕ) : Prop := 0 < n ∧ d ∈ n.divisors ∧ σ 1 n + d = 2 * n
theorem isDeficientPerfectWith_def (d n : ℕ) :
    IsDeficientPerfectWith d n = (0 < n ∧ d ∈ n.divisors ∧ σ 1 n + d = 2 * n) := rfl
@[simp, grind =] theorem isDeficientPerfectWith_iff {d n : ℕ} :
    IsDeficientPerfectWith d n ↔ 0 < n ∧ d ∈ n.divisors ∧ σ 1 n + d = 2 * n := Iff.rfl
/-- Computable decidability of `IsDeficientPerfectWith`. -/
scoped instance instDecidableIsDeficientPerfectWith (d n : ℕ) :
    Decidable (IsDeficientPerfectWith d n) :=
  decidable_of_iff' _ isDeficientPerfectWith_iff

/-- A positive integer `n` is **deficient-perfect** if `σ 1 n + d = 2 * n` for some positive
divisor `d` of `n`. -/
def IsDeficientPerfect (n : ℕ) : Prop := ∃ d : ℕ, IsDeficientPerfectWith d n
theorem isDeficientPerfect_def (n : ℕ) :
    IsDeficientPerfect n = ∃ d : ℕ, IsDeficientPerfectWith d n := rfl
@[simp, grind =] theorem isDeficientPerfect_iff {n : ℕ} :
    IsDeficientPerfect n ↔ ∃ d : ℕ, IsDeficientPerfectWith d n := Iff.rfl
theorem isDeficientPerfect_iff_mem_divisors {n : ℕ} :
    IsDeficientPerfect n ↔ 0 < n ∧ ∃ d ∈ n.divisors, σ 1 n + d = 2 * n :=
  ⟨fun ⟨d, hp, hd, heq⟩ ↦ ⟨hp, d, hd, heq⟩, fun ⟨hp, d, hd, heq⟩ ↦ ⟨d, hp, hd, heq⟩⟩
/-- Computable decidability of `IsDeficientPerfect` via `n.divisors`. -/
scoped instance instDecidableIsDeficientPerfect (n : ℕ) : Decidable (IsDeficientPerfect n) :=
  decidable_of_iff' _ isDeficientPerfect_iff_mem_divisors
/-- Every deficient-perfect number is positive. -/
theorem IsDeficientPerfect.pos {n : ℕ} (h : IsDeficientPerfect n) : 0 < n :=
  let ⟨_, hw⟩ := h; hw.1

/-- Combined search predicate (`Q` in Section 3): `n` is either near superperfect or deficient
superperfect, i.e. `σ 1 (σ 1 n) = 2 * n ± d` for some positive divisor `d` of `n`. -/
def IsNearOrDeficientSuperperfect (n : ℕ) : Prop :=
  IsNearSuperperfect n ∨ IsDeficientSuperperfect n
theorem isNearOrDeficientSuperperfect_def (n : ℕ) :
    IsNearOrDeficientSuperperfect n = (IsNearSuperperfect n ∨ IsDeficientSuperperfect n) := rfl
@[simp, grind =] theorem isNearOrDeficientSuperperfect_iff {n : ℕ} :
    IsNearOrDeficientSuperperfect n ↔ IsNearSuperperfect n ∨ IsDeficientSuperperfect n := Iff.rfl
/-- Computable decidability of `IsNearOrDeficientSuperperfect`. -/
scoped instance instDecidableIsNearOrDeficientSuperperfect (n : ℕ) :
    Decidable (IsNearOrDeficientSuperperfect n) :=
  decidable_of_iff' _ isNearOrDeficientSuperperfect_iff
/-- Every near or deficient superperfect number is positive. -/
theorem IsNearOrDeficientSuperperfect.pos {n : ℕ} (h : IsNearOrDeficientSuperperfect n) : 0 < n :=
  h.elim IsNearSuperperfect.pos IsDeficientSuperperfect.pos

/-- Every near or deficient superperfect number `n` satisfies `σ 1 (σ 1 n) ≤ 3 * n`. -/
theorem IsNearOrDeficientSuperperfect.sigma_sigma_le_three_mul {n : ℕ}
    (h : IsNearOrDeficientSuperperfect n) : σ 1 (σ 1 n) ≤ 3 * n := by
  rcases h with ⟨d, hn, hd, heq⟩ | ⟨d, _, _, heq⟩
  · have hdle : d ≤ n := le_of_dvd hn (dvd_of_mem_divisors hd); omega
  · omega

/-- If `n` is odd and near or deficient superperfect, then `σ 1 (σ 1 n)` is odd. -/
theorem IsNearOrDeficientSuperperfect.odd_sigma_sigma_of_odd {n : ℕ} (ho : Odd n)
    (h : IsNearOrDeficientSuperperfect n) : Odd (σ 1 (σ 1 n)) := by
  rcases h with ⟨d, _, hd, heq⟩ | ⟨d, _, hd, heq⟩ <;>
    { have hdo : Odd d := ho.of_dvd_nat (dvd_of_mem_divisors hd); rw [odd_iff] at hdo ⊢; omega }

end SuperperfectPredicates

section IntroductoryResultsAndWitnesses

private lemma sigma_one_prime_eq {p : ℕ} (hp : p.Prime) : σ 1 p = p + 1 := by
  simpa using ArithmeticFunction.sigma_prime_pow_succ (j := 1) hp 0

private lemma sigma_one_prime_sq_eq {p : ℕ} (hp : p.Prime) : σ 1 (p ^ 2) = p * (p + 1) + 1 := by
  rw [show (2 : ℕ) = 1 + 1 from rfl, ArithmeticFunction.sigma_prime_pow_succ hp 1,
    pow_one, sigma_one_prime_eq hp]

private lemma pred_mul_sigma_one_pow_add_one {p : ℕ} (hp : p.Prime) (a : ℕ) :
    (p - 1) * σ 1 (p ^ a) + 1 = p ^ (a + 1) := by
  induction a with
  | zero => simp [hp.one_lt.le]
  | succ m ih =>
    rw [ArithmeticFunction.sigma_prime_pow_succ hp m, pow_one]
    calc (p - 1) * (p * σ 1 (p ^ m) + 1) + 1
        = p * ((p - 1) * σ 1 (p ^ m)) + ((p - 1) + 1) := by ring
      _ = p * ((p - 1) * σ 1 (p ^ m) + 1) := by rw [Nat.sub_add_cancel hp.one_lt.le]; ring
      _ = p * p ^ (m + 1) := by rw [ih]
      _ = p ^ (m + 2) := by ring

/-- Kalita and Saikia's Mersenne prime theorem: if `2 ^ q - 1` is prime, then `2 ^ q - 1` is near
superperfect (with omitted divisor `d = 1`). -/
theorem isNearSuperperfect_of_prime_two_pow_sub_one {q : ℕ} (hq : (2 ^ q - 1).Prime) :
    IsNearSuperperfect (2 ^ q - 1) := by
  refine ⟨1, hq.pos, one_mem_divisors.mpr hq.ne_zero, ?_⟩
  have hpow2 : 2 ≤ 2 ^ q := by have := hq.two_le; omega
  have hσ1 : σ 1 (2 ^ q - 1) = 2 ^ q := by rw [sigma_one_prime_eq hq]; omega
  rw [hσ1, sigma_one_two_pow_eq, pow_succ']; omega

/-- Every Mersenne prime `mersenne p` associated to a Mersenne prime exponent `p` is near
superperfect. -/
theorem isNearSuperperfect_mersenne {p : ℕ}
    (hp : PaperLib.Nat.IsMersennePrimeExponent p) : IsNearSuperperfect (mersenne p) := by
  have hpr : (2 ^ p - 1).Prime := by simpa only [mersenne] using hp.mersenne_prime
  simpa only [mersenne] using isNearSuperperfect_of_prime_two_pow_sub_one hpr

/-- `8 = 2 ^ 3` is near superperfect with omitted divisor `d = 8`. -/
theorem isNearSuperperfect_eight : IsNearSuperperfect 8 := by
  refine ⟨8, by norm_num, mem_divisors_self 8 (by norm_num), ?_⟩
  have h8 : σ 1 8 = 3 * 5 := by simpa using sigma_one_two_pow_eq 3
  have hcop : (3 : ℕ).Coprime 5 := by norm_num
  rw [h8, hcop.sigma_one_mul, sigma_one_prime_eq prime_three, sigma_one_prime_eq prime_five]

/-- `21 = 3 * 7` is near superperfect with omitted divisor `d = 21`. -/
theorem isNearSuperperfect_twenty_one : IsNearSuperperfect 21 := by
  refine ⟨21, by norm_num, mem_divisors_self 21 (by norm_num), ?_⟩
  have hcop : (3 : ℕ).Coprime 7 := by norm_num
  have h21 : σ 1 21 = 2 ^ 5 := by
    rw [show (21 : ℕ) = 3 * 7 by norm_num, hcop.sigma_one_mul,
      sigma_one_prime_eq prime_three, sigma_one_prime_eq prime_seven]; norm_num
  rw [h21, sigma_one_two_pow_eq]; norm_num

/-- `512 = 2 ^ 9` is near superperfect with omitted divisor `d = 512` (`σ 1 512 = 3 * 11 * 31`). -/
theorem isNearSuperperfect_five_hundred_twelve : IsNearSuperperfect 512 := by
  refine ⟨512, by norm_num, mem_divisors_self 512 (by norm_num), ?_⟩
  have h512 : σ 1 512 = 3 * (11 * 31) := by
    have := sigma_one_two_pow_eq 9; norm_num at this ⊢; exact this
  have hcop1 : (3 : ℕ).Coprime (11 * 31) := by norm_num
  have hcop2 : (11 : ℕ).Coprime 31 := by norm_num
  have hp11 : (11 : ℕ).Prime := by norm_num
  have hp31 : (31 : ℕ).Prime := by norm_num
  rw [h512, hcop1.sigma_one_mul, hcop2.sigma_one_mul, sigma_one_prime_eq prime_three,
    sigma_one_prime_eq hp11, sigma_one_prime_eq hp31]

/-- `1` is not near superperfect. -/
theorem not_isNearSuperperfect_one : ¬ IsNearSuperperfect 1 := by
  rintro ⟨d, _, hd, heq⟩
  have hd1 : d = 1 := le_antisymm (le_of_dvd Nat.one_pos (dvd_of_mem_divisors hd))
    (pos_of_mem_divisors hd)
  subst hd1; simp at heq

/-- Kalita and Saikia's prime-power theorem: if `p` is prime and `σ 1 (p ^ a)` is prime, then
`p ^ a` is not near superperfect. -/
theorem not_isNearSuperperfect_prime_pow_of_prime_sigma {p a : ℕ} (hp : p.Prime)
    (hσ : (σ 1 (p ^ a)).Prime) : ¬ IsNearSuperperfect (p ^ a) := by
  rintro ⟨d, _, hd, heq⟩
  have hd1 : 1 ≤ d := pos_of_mem_divisors hd
  rw [sigma_one_prime_eq hσ] at heq
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hp.two_le
  obtain ⟨e, rfl⟩ := Nat.exists_eq_add_of_le' hd1
  have hid := pred_mul_sigma_one_pow_add_one hp a
  rw [show k + 2 - 1 = k + 1 by omega, pow_succ',
    show σ 1 ((k + 2) ^ a) = 2 * (k + 2) ^ a + e by omega] at hid
  have : (k + 1) * (2 * (k + 2) ^ a + e) + 1 =
      (k + 2) * (k + 2) ^ a + (k * (k + 2) ^ a + (k + 1) * e + 1) := by ring
  omega

end IntroductoryResultsAndWitnesses

/-! ### 2. Kalita–Saikia Numbers and Conjecture 8 -/

section KalitaSaikiaNumbers

private lemma isExactDivisor_prime_pow_iff {n p a : ℕ} (hp : p.Prime) (ha : a ≠ 0) :
    TauCeti.Nat.IsExactDivisor (p ^ a) n ↔ p ^ a ∣ n ∧ ¬ p ^ (a + 1) ∣ n := by
  rw [TauCeti.Nat.isExactDivisor_iff, coprime_pow_left_iff (Nat.pos_of_ne_zero ha),
    hp.coprime_iff_not_dvd]
  exact and_congr_right fun hdvd ↦ not_congr ((Nat.dvd_div_iff_mul_dvd hdvd).trans
    (by rw [← pow_succ]))

/-- A positive integer `n` is a **Kalita–Saikia number** if `(σ 1 (p ^ a)).Prime` whenever `p` is
prime, `a ≠ 0`, and `p ^ a` is an exact divisor of `n` (`p ^ a ∥ n`). -/
def IsKalitaSaikiaNumber (n : ℕ) : Prop :=
  0 < n ∧ ∀ p a : ℕ, p.Prime → a ≠ 0 → TauCeti.Nat.IsExactDivisor (p ^ a) n → (σ 1 (p ^ a)).Prime
theorem isKalitaSaikiaNumber_def (n : ℕ) :
    IsKalitaSaikiaNumber n = (0 < n ∧ ∀ p a : ℕ, p.Prime → a ≠ 0 →
      TauCeti.Nat.IsExactDivisor (p ^ a) n → (σ 1 (p ^ a)).Prime) := rfl
@[simp, grind =] theorem isKalitaSaikiaNumber_iff {n : ℕ} :
    IsKalitaSaikiaNumber n ↔ 0 < n ∧ ∀ p a : ℕ, p.Prime → a ≠ 0 →
      TauCeti.Nat.IsExactDivisor (p ^ a) n → (σ 1 (p ^ a)).Prime := Iff.rfl
/-- Every Kalita–Saikia number is positive. -/
theorem IsKalitaSaikiaNumber.pos {n : ℕ} (h : IsKalitaSaikiaNumber n) : 0 < n := h.1

/-- Characterization of `Nat.IsKalitaSaikiaNumber` via `p ^ a ∣ n` and `¬ p ^ (a + 1) ∣ n`. -/
theorem isKalitaSaikiaNumber_iff_dvd_not_dvd {n : ℕ} :
    IsKalitaSaikiaNumber n ↔
      0 < n ∧ ∀ p a : ℕ, p.Prime → 1 ≤ a → p ^ a ∣ n → ¬ p ^ (a + 1) ∣ n →
        (σ 1 (p ^ a)).Prime := by
  rw [isKalitaSaikiaNumber_iff]
  refine and_congr_right fun _ ↦ ⟨fun h p a hp ha hd hnd ↦
    h p a hp (by omega) ((isExactDivisor_prime_pow_iff hp (by omega)).mpr ⟨hd, hnd⟩),
    fun h p a hp ha hex ↦
      let ⟨hd, hnd⟩ := (isExactDivisor_prime_pow_iff hp ha).mp hex
      h p a hp (by omega) hd hnd⟩

/-- Characterization of `Nat.IsKalitaSaikiaNumber` on `n.primeFactors` and `n.factorization`. -/
theorem isKalitaSaikiaNumber_iff_factorization {n : ℕ} :
    IsKalitaSaikiaNumber n ↔
      0 < n ∧ ∀ p ∈ n.primeFactors, (σ 1 (p ^ n.factorization p)).Prime := by
  rw [isKalitaSaikiaNumber_iff]
  refine and_congr_right fun hn ↦ ⟨fun h p hp ↦ ?_, fun h p a hp ha hex ↦ ?_⟩
  · exact h p (n.factorization p) (prime_of_mem_primeFactors hp)
      (Finsupp.mem_support_iff.mp (support_factorization n ▸ hp))
      TauCeti.Nat.isExactDivisor_primePow
  · have hfac := ((TauCeti.Nat.isExactDivisor_iff_factorization hn.ne').mp hex).2 p
    rw [hp.factorization_pow, Finsupp.single_eq_same] at hfac
    have ha_eq : a = n.factorization p := hfac.resolve_left ha; subst ha_eq
    exact h p (support_factorization n ▸ Finsupp.mem_support_iff.mpr ha)

/-- Computable decidability of `IsKalitaSaikiaNumber` via `n.primeFactors`. -/
scoped instance instDecidableIsKalitaSaikiaNumber (n : ℕ) : Decidable (IsKalitaSaikiaNumber n) :=
  decidable_of_iff' _ isKalitaSaikiaNumber_iff_factorization

private lemma sigma_one_odd_prime_pow_mod_two {p : ℕ} (hp : p.Prime) (ho : Odd p) (a : ℕ) :
    σ 1 (p ^ a) % 2 = (a + 1) % 2 := by
  induction a with
  | zero => simp
  | succ m ih =>
    rw [ArithmeticFunction.sigma_prime_pow_succ hp m, pow_one, Nat.add_mod, Nat.mul_mod,
      odd_iff.mp ho, ih]; omega

/-- Every prime factor `p` of an odd Kalita–Saikia number `n` appears with an even exponent
`n.factorization p ≥ 2`. -/
theorem IsKalitaSaikiaNumber.even_factorization_of_odd {n p : ℕ} (ho : Odd n)
    (hks : IsKalitaSaikiaNumber n) (hp : p ∈ n.primeFactors) :
    Even (n.factorization p) ∧ 2 ≤ n.factorization p := by
  have hp_pr : p.Prime := prime_of_mem_primeFactors hp
  have hp_odd : Odd p := ho.of_dvd_nat (dvd_of_mem_primeFactors hp)
  have hp3 : 3 ≤ p := by
    have := hp_pr.two_le; have : p ≠ 2 := fun h2 ↦ absurd (h2 ▸ hp_odd) (by decide); omega
  set a := n.factorization p
  have ha_ne : a ≠ 0 := Finsupp.mem_support_iff.mp (support_factorization n ▸ hp)
  have hσ_pr : (σ 1 (p ^ a)).Prime := (isKalitaSaikiaNumber_iff_factorization.mp hks).2 p hp
  obtain ⟨m, hm⟩ := Nat.exists_eq_succ_of_ne_zero ha_ne
  have hσ_gt2 : 2 < σ 1 (p ^ a) := by
    rw [hm, ArithmeticFunction.sigma_prime_pow_succ hp_pr m, pow_one]
    have := Nat.mul_le_mul hp3 (ArithmeticFunction.sigma_pos 1 _ (pow_ne_zero m hp_pr.ne_zero))
    omega
  have hσ_odd : Odd (σ 1 (p ^ a)) := hσ_pr.odd_of_ne_two hσ_gt2.ne'
  have hmod := sigma_one_odd_prime_pow_mod_two hp_pr hp_odd a
  rw [odd_iff] at hσ_odd; exact ⟨even_iff.mpr (by omega), by omega⟩

/-- `1` is a Kalita–Saikia number. -/
theorem isKalitaSaikiaNumber_one : IsKalitaSaikiaNumber 1 :=
  isKalitaSaikiaNumber_iff_factorization.mpr ⟨Nat.one_pos, by simp⟩

/-- A prime power `p ^ a` (`a ≠ 0`) with `(σ 1 (p ^ a)).Prime` is a Kalita–Saikia number. -/
theorem isKalitaSaikiaNumber_prime_pow {p a : ℕ} (hp : p.Prime) (ha : a ≠ 0)
    (hσ : (σ 1 (p ^ a)).Prime) : IsKalitaSaikiaNumber (p ^ a) := by
  rw [isKalitaSaikiaNumber_iff_factorization]
  refine ⟨pow_pos hp.pos a, fun q hq ↦ ?_⟩
  rw [primeFactors_prime_pow ha hp, mem_singleton] at hq
  subst hq; rwa [hp.factorization_pow, Finsupp.single_eq_same]

/-- Coprime Kalita–Saikia numbers are closed under multiplication. -/
theorem IsKalitaSaikiaNumber.mul_of_coprime {m n : ℕ} (hcop : m.Coprime n)
    (hm : IsKalitaSaikiaNumber m) (hn : IsKalitaSaikiaNumber n) :
    IsKalitaSaikiaNumber (m * n) := by
  rw [isKalitaSaikiaNumber_iff_factorization] at hm hn ⊢
  have hm0 : m ≠ 0 := hm.1.ne'; have hn0 : n ≠ 0 := hn.1.ne'
  refine ⟨mul_pos hm.1 hn.1, fun p hp ↦ ?_⟩
  rw [primeFactors_mul hm0 hn0, mem_union] at hp
  rw [factorization_mul hm0 hn0, Finsupp.add_apply]
  rcases hp with hpm | hpn
  · have hnd := (prime_of_mem_primeFactors hpm).coprime_iff_not_dvd.mp
      (hcop.coprime_dvd_left (dvd_of_mem_primeFactors hpm))
    rw [factorization_eq_zero_of_not_dvd hnd, add_zero]; exact hm.2 p hpm
  · have hnd := (prime_of_mem_primeFactors hpn).coprime_iff_not_dvd.mp
      (hcop.symm.coprime_dvd_left (dvd_of_mem_primeFactors hpn))
    rw [factorization_eq_zero_of_not_dvd hnd, zero_add]; exact hn.2 p hpn

/-- All `21` Kalita–Saikia numbers listed in Section 1 up to `1156` satisfy
`Nat.IsKalitaSaikiaNumber`. -/
theorem isKalitaSaikiaNumber_of_mem_initial_finset :
    ∀ n ∈ ({1, 2, 4, 9, 16, 18, 25, 36, 50, 64, 100, 144, 225, 289, 400, 450, 576, 578, 729,
      900, 1156} : Finset ℕ), IsKalitaSaikiaNumber n := by
  have h2 := isKalitaSaikiaNumber_prime_pow prime_two (a := 1) (by decide)
    (by rw [sigma_one_two_pow_eq 1]; norm_num)
  have h4 := isKalitaSaikiaNumber_prime_pow prime_two (a := 2) (by decide)
    (by rw [sigma_one_two_pow_eq 2]; norm_num)
  have h16 := isKalitaSaikiaNumber_prime_pow prime_two (a := 4) (by decide)
    (by rw [sigma_one_two_pow_eq 4]; norm_num)
  have h64 := isKalitaSaikiaNumber_prime_pow prime_two (a := 6) (by decide)
    (by rw [sigma_one_two_pow_eq 6]; norm_num)
  have h9 := isKalitaSaikiaNumber_prime_pow prime_three (a := 2) (by decide)
    (by rw [sigma_one_prime_sq_eq prime_three]; norm_num)
  have h25 := isKalitaSaikiaNumber_prime_pow prime_five (a := 2) (by decide)
    (by rw [sigma_one_prime_sq_eq prime_five]; norm_num)
  have h289 := isKalitaSaikiaNumber_prime_pow (by norm_num : (17 : ℕ).Prime) (a := 2) (by decide)
    (by rw [sigma_one_prime_sq_eq (by norm_num : (17 : ℕ).Prime)]; norm_num)
  have h729 := isKalitaSaikiaNumber_prime_pow prime_three (a := 6) (by decide)
    (by rw [show σ 1 (3 ^ 6) = 1093 by have := pred_mul_sigma_one_pow_add_one prime_three 6; omega]
        norm_num)
  have h225 := h9.mul_of_coprime (by norm_num) h25
  intro n hn; simp only [mem_insert, mem_singleton] at hn
  rcases hn with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl |
      rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  exacts [isKalitaSaikiaNumber_one, h2, h4, h9, h16, h2.mul_of_coprime (by norm_num) h9, h25,
    h4.mul_of_coprime (by norm_num) h9, h2.mul_of_coprime (by norm_num) h25, h64,
    h4.mul_of_coprime (by norm_num) h25, h16.mul_of_coprime (by norm_num) h9, h225, h289,
    h16.mul_of_coprime (by norm_num) h25, h2.mul_of_coprime (by norm_num) h225,
    h64.mul_of_coprime (by norm_num) h9, h2.mul_of_coprime (by norm_num) h289, h729,
    h4.mul_of_coprime (by norm_num) h225, h4.mul_of_coprime (by norm_num) h289]

/-- Beri and Zelinsky's conjecture that no odd Kalita–Saikia near superperfect number exists
(Satvik Beri and Joshua Zelinsky, *On near superperfect numbers, the Goormaghtigh conjecture, and
Mertens' theorem*, `arXiv:2505.08160v1`). -/
def NoOddKalitaSaikiaNearSuperperfectConjecture : Prop :=
  ¬ ∃ n : ℕ, Odd n ∧ IsKalitaSaikiaNumber n ∧ IsNearSuperperfect n
theorem noOddKalitaSaikiaNearSuperperfectConjecture_def :
    NoOddKalitaSaikiaNearSuperperfectConjecture =
      ¬ ∃ n : ℕ, Odd n ∧ IsKalitaSaikiaNumber n ∧ IsNearSuperperfect n := rfl
theorem noOddKalitaSaikiaNearSuperperfectConjecture_iff :
    NoOddKalitaSaikiaNearSuperperfectConjecture ↔
      ¬ ∃ n : ℕ, Odd n ∧ IsKalitaSaikiaNumber n ∧ IsNearSuperperfect n := Iff.rfl

end KalitaSaikiaNumbers

/-! ### 3. 1-Indexed Primes and Norton / Kalita–Saikia / Kalita–Norton–Saikia Functions -/

section NortonAndKalitaNortonSaikiaFunctions

/-- The `1`-indexed `r`-th prime number `P_r = Nat.nth Nat.Prime (r - 1)`, so `P_1 = 2`, `P_2 = 3`,
`P_3 = 5`, etc. -/
noncomputable def nthPrimeOneIndexed (r : ℕ) : ℕ := Nat.nth Nat.Prime (r - 1)
theorem nthPrimeOneIndexed_def (r : ℕ) : nthPrimeOneIndexed r = Nat.nth Nat.Prime (r - 1) := rfl

/-- For every `r ≥ 1`, `nthPrimeOneIndexed r` is prime. -/
theorem nthPrimeOneIndexed_prime {r : ℕ} (hr : 1 ≤ r) : (nthPrimeOneIndexed r).Prime := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le' hr; exact Nat.prime_nth_prime k

/-- Strict monotonicity of `nthPrimeOneIndexed` on `{r : ℕ | 1 ≤ r}`. -/
theorem nthPrimeOneIndexed_strictMonoOn : StrictMonoOn nthPrimeOneIndexed (Set.Ici 1) := by
  intro a ha b hb hab; simp only [Set.mem_Ici] at ha hb
  exact (Nat.nth_strictMono infinite_setOfPred_prime) (by omega : a - 1 < b - 1)

private lemma nthPrimeOneIndexed_eq_of_count {r p : ℕ} (hp : p.Prime)
    (hc : p.count Nat.Prime = r - 1) : nthPrimeOneIndexed r = p := by
  rw [nthPrimeOneIndexed, ← hc, Nat.nth_count hp]

@[simp] theorem nthPrimeOneIndexed_one : nthPrimeOneIndexed 1 = 2 :=
  nthPrimeOneIndexed_eq_of_count (by decide) (by decide)
@[simp] theorem nthPrimeOneIndexed_two : nthPrimeOneIndexed 2 = 3 :=
  nthPrimeOneIndexed_eq_of_count (by decide) (by decide)
@[simp] theorem nthPrimeOneIndexed_three : nthPrimeOneIndexed 3 = 5 :=
  nthPrimeOneIndexed_eq_of_count (by decide) (by decide)
@[simp] theorem nthPrimeOneIndexed_four : nthPrimeOneIndexed 4 = 7 :=
  nthPrimeOneIndexed_eq_of_count (by decide) (by decide)
@[simp] theorem nthPrimeOneIndexed_five : nthPrimeOneIndexed 5 = 11 :=
  nthPrimeOneIndexed_eq_of_count (by decide) (by decide)
@[simp] theorem nthPrimeOneIndexed_six : nthPrimeOneIndexed 6 = 13 :=
  nthPrimeOneIndexed_eq_of_count (by decide) (by decide)
@[simp] theorem nthPrimeOneIndexed_seven : nthPrimeOneIndexed 7 = 17 :=
  nthPrimeOneIndexed_eq_of_count (by decide) (by decide)
@[simp] theorem nthPrimeOneIndexed_eight : nthPrimeOneIndexed 8 = 19 :=
  nthPrimeOneIndexed_eq_of_count (by decide) (by decide)
@[simp] theorem nthPrimeOneIndexed_nine : nthPrimeOneIndexed 9 = 23 :=
  nthPrimeOneIndexed_eq_of_count (by decide) (by decide)

/-- The finite Kalita–Norton–Saikia prime product
`∏_{r = n}^{n + m - 1} (P_r / (P_r - 1) + c / P_r ^ α)`. -/
noncomputable def kalitaNortonSaikiaProd (α c : ℝ) (n m : ℕ) : ℝ :=
  ∏ r ∈ Finset.Ico n (n + m),
    ((nthPrimeOneIndexed r : ℝ) / ((nthPrimeOneIndexed r : ℝ) - 1) +
      c / (nthPrimeOneIndexed r : ℝ) ^ α)
theorem kalitaNortonSaikiaProd_def (α c : ℝ) (n m : ℕ) :
    kalitaNortonSaikiaProd α c n m =
      ∏ r ∈ Finset.Ico n (n + m),
        ((nthPrimeOneIndexed r : ℝ) / ((nthPrimeOneIndexed r : ℝ) - 1) +
          c / (nthPrimeOneIndexed r : ℝ) ^ α) := rfl

private lemma one_sub_inv_inv_eq_div_pred {p : ℕ} (hp : p.Prime) :
    (1 - (p : ℝ)⁻¹)⁻¹ = (p : ℝ) / ((p : ℝ) - 1) := by
  have hp0 : (p : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  field_simp [hp0]

/-- Divergence witness: for every `α : ℝ`, `c ≥ 0`, and `n ≥ 1`, there exists `m ≥ 1` such that
`2 < kalitaNortonSaikiaProd α c n m`. -/
theorem exists_two_lt_kalitaNortonSaikiaProd {α c : ℝ} {n : ℕ} (hn : 1 ≤ n) (hc : 0 ≤ c) :
    ∃ m : ℕ, 1 ≤ m ∧ 2 < kalitaNortonSaikiaProd α c n m := by
  let T : Finset ℕ := (Finset.Ico 1 n).image nthPrimeOneIndexed
  obtain ⟨N, hN⟩ := (tendsto_atTop.mp
    (tendsto_prod_primesLE_filter_notMem_one_sub_inv_inv_atTop T) 3).exists
  refine ⟨N + 1, by omega, ?_⟩
  let A : Finset ℕ := (primesLE N).filter (· ∉ T)
  let B : Finset ℕ := (Finset.Ico n (n + (N + 1))).image nthPrimeOneIndexed
  have hsub : A ⊆ B := fun p hp ↦ by
    simp only [A, mem_filter] at hp
    have hpr : p.Prime := prime_of_mem_primesLE hp.1
    have hpN : p ≤ N := le_of_mem_primesLE hp.1
    let r : ℕ := p.count Nat.Prime + 1
    have hr_eq : nthPrimeOneIndexed r = p := by
      simp only [nthPrimeOneIndexed, r, Nat.add_sub_cancel]; exact Nat.nth_count hpr
    have hr_ge : n ≤ r := by
      by_contra! hlt; exact hp.2 (mem_image.mpr ⟨r, mem_Ico.mpr ⟨by omega, hlt⟩, hr_eq⟩)
    have hcnt : p.count Nat.Prime ≤ p := by
      rw [Nat.count_eq_card_filter_range]; exact (card_filter_le _ _).trans (by simp)
    exact mem_image.mpr ⟨r, mem_Ico.mpr ⟨hr_ge, by omega⟩, hr_eq⟩
  have hprod1 : (∏ p ∈ A, (1 - (p : ℝ)⁻¹)⁻¹) ≤ ∏ q ∈ B, (1 - (q : ℝ)⁻¹)⁻¹ := by
    rw [show (∏ p ∈ A, (1 - (p : ℝ)⁻¹)⁻¹) = ∏ q ∈ B, if q ∈ A then (1 - (q : ℝ)⁻¹)⁻¹ else 1 by
      rw [← prod_filter, filter_mem_eq_inter, inter_eq_right.mpr hsub]]
    refine Finset.prod_le_prod₀ (fun q hq ↦ ?_) (fun q hq ↦ ?_)
    · obtain ⟨r, hr, rfl⟩ := mem_image.mp hq
      have hpr := nthPrimeOneIndexed_prime (hn.trans (mem_Ico.mp hr).1)
      have hp1 : (1 : ℝ) < (nthPrimeOneIndexed r : ℝ) := by exact_mod_cast hpr.one_lt
      split_ifs
      · rw [one_sub_inv_inv_eq_div_pred hpr]; exact div_nonneg (by linarith) (by linarith)
      · norm_num
    · obtain ⟨r, hr, rfl⟩ := mem_image.mp hq
      have hpr := nthPrimeOneIndexed_prime (hn.trans (mem_Ico.mp hr).1)
      have hp1 : (1 : ℝ) < (nthPrimeOneIndexed r : ℝ) := by exact_mod_cast hpr.one_lt
      split_ifs
      · exact le_rfl
      · rw [one_sub_inv_inv_eq_div_pred hpr, le_div_iff₀ (by linarith)]; linarith
  rw [prod_image (nthPrimeOneIndexed_strictMonoOn.injOn.mono fun r hr ↦
    Set.mem_Ici.mpr (hn.trans (mem_Ico.mp hr).1))] at hprod1
  have hprod2 : (∏ r ∈ Finset.Ico n (n + (N + 1)), (1 - (nthPrimeOneIndexed r : ℝ)⁻¹)⁻¹) ≤
      kalitaNortonSaikiaProd α c n (N + 1) := by
    refine Finset.prod_le_prod₀ (fun r hr ↦ ?_) (fun r hr ↦ ?_)
    · have hpr := nthPrimeOneIndexed_prime (hn.trans (mem_Ico.mp hr).1)
      have hp1 : (1 : ℝ) < (nthPrimeOneIndexed r : ℝ) := by exact_mod_cast hpr.one_lt
      rw [one_sub_inv_inv_eq_div_pred hpr]; exact div_nonneg (by linarith) (by linarith)
    · have hpr := nthPrimeOneIndexed_prime (hn.trans (mem_Ico.mp hr).1)
      rw [one_sub_inv_inv_eq_div_pred hpr]
      linarith [div_nonneg hc (Real.rpow_pos_of_pos (Nat.cast_pos.mpr hpr.pos) α).le]
  linarith

/-- The **Kalita–Norton–Saikia function** `KNS_{α, c}(n)`: the least `m ≥ 1` such that
`2 < kalitaNortonSaikiaProd α c n m`. -/
noncomputable def kalitaNortonSaikiaFn (α c : ℝ) (n : ℕ) : ℕ :=
  sInf {m : ℕ | 1 ≤ m ∧ 2 < kalitaNortonSaikiaProd α c n m}
theorem kalitaNortonSaikiaFn_def (α c : ℝ) (n : ℕ) :
    kalitaNortonSaikiaFn α c n = sInf {m : ℕ | 1 ≤ m ∧ 2 < kalitaNortonSaikiaProd α c n m} := rfl

/-- **Norton's function** `a(n) = KNS_{1, 0}(n)`. -/
noncomputable def nortonFn (n : ℕ) : ℕ := kalitaNortonSaikiaFn 1 0 n
theorem nortonFn_def (n : ℕ) : nortonFn n = kalitaNortonSaikiaFn 1 0 n := rfl

/-- Characterization of Norton's function `a(n)` as the least `m ≥ 1` with
`2 < ∏_{r = n}^{n + m - 1} P_r / (P_r - 1)`. -/
theorem nortonFn_eq_sInf (n : ℕ) :
    nortonFn n = sInf {m : ℕ | 1 ≤ m ∧ 2 < ∏ r ∈ Finset.Ico n (n + m),
      (nthPrimeOneIndexed r : ℝ) / ((nthPrimeOneIndexed r : ℝ) - 1)} := by
  simp only [nortonFn, kalitaNortonSaikiaFn, kalitaNortonSaikiaProd, zero_div, add_zero]

/-- The **Kalita–Saikia function** `KS(n) = KNS_{2, 1}(n)`. -/
noncomputable def kalitaSaikiaFn (n : ℕ) : ℕ := kalitaNortonSaikiaFn 2 1 n
theorem kalitaSaikiaFn_def (n : ℕ) : kalitaSaikiaFn n = kalitaNortonSaikiaFn 2 1 n := rfl

/-- The fourth-power **Kalita–Saikia function** `KS_4(n) = KNS_{4, 1}(n)`. -/
noncomputable def kalitaSaikiaFourFn (n : ℕ) : ℕ := kalitaNortonSaikiaFn 4 1 n
theorem kalitaSaikiaFourFn_def (n : ℕ) :
    kalitaSaikiaFourFn n = kalitaNortonSaikiaFn 4 1 n := rfl

/-- Minimality specification of `kalitaNortonSaikiaFn` for `n ≥ 1` and `c ≥ 0`. -/
theorem kalitaNortonSaikiaFn_spec {α c : ℝ} {n : ℕ} (hn : 1 ≤ n) (hc : 0 ≤ c) :
    1 ≤ kalitaNortonSaikiaFn α c n ∧
      2 < kalitaNortonSaikiaProd α c n (kalitaNortonSaikiaFn α c n) ∧
      ∀ m : ℕ, 1 ≤ m → m < kalitaNortonSaikiaFn α c n → kalitaNortonSaikiaProd α c n m ≤ 2 := by
  obtain ⟨w, hw⟩ := exists_two_lt_kalitaNortonSaikiaProd (α := α) hn hc
  have hmem := Nat.sInf_mem
    (show {m : ℕ | 1 ≤ m ∧ 2 < kalitaNortonSaikiaProd α c n m}.Nonempty from ⟨w, hw⟩)
  refine ⟨hmem.1, hmem.2, fun m hm1 hlt ↦ ?_⟩
  by_contra! hgt; exact hlt.not_ge (Nat.sInf_le ⟨hm1, hgt⟩)

/-- Exact characterization of `kalitaNortonSaikiaFn α c n = m` for `n ≥ 1` and `c ≥ 0`. -/
theorem kalitaNortonSaikiaFn_eq_iff {α c : ℝ} {n m : ℕ} (hn : 1 ≤ n) (hc : 0 ≤ c) :
    kalitaNortonSaikiaFn α c n = m ↔
      1 ≤ m ∧ 2 < kalitaNortonSaikiaProd α c n m ∧
        ∀ k : ℕ, 1 ≤ k → k < m → kalitaNortonSaikiaProd α c n k ≤ 2 := by
  refine ⟨fun h ↦ h ▸ kalitaNortonSaikiaFn_spec hn hc, fun ⟨hm1, hgt, hmin⟩ ↦ ?_⟩
  have hle : kalitaNortonSaikiaFn α c n ≤ m := Nat.sInf_le ⟨hm1, hgt⟩
  rcases lt_or_eq_of_le hle with hlt | heq
  · have hspec := kalitaNortonSaikiaFn_spec (α := α) hn hc
    linarith [hmin _ hspec.1 hlt, hspec.2.1]
  · exact heq

@[simp, grind =] theorem kalitaNortonSaikiaFn_one_zero (n : ℕ) :
    kalitaNortonSaikiaFn 1 0 n = nortonFn n := rfl
@[simp, grind =] theorem kalitaNortonSaikiaFn_two_one (n : ℕ) :
    kalitaNortonSaikiaFn 2 1 n = kalitaSaikiaFn n := rfl
@[simp, grind =] theorem kalitaNortonSaikiaFn_four_one (n : ℕ) :
    kalitaNortonSaikiaFn 4 1 n = kalitaSaikiaFourFn n := rfl

end NortonAndKalitaNortonSaikiaFunctions

/-! ### 4. OEIS A337343 Multiplicative Function `t(n)` -/

section OeisA337343

/-- For `p > 2`, `prevOddPrime p` is the largest prime strictly less than `p` (and `0` for
`p ≤ 2`). -/
def prevOddPrime (p : ℕ) : ℕ := ((Finset.range p).filter Nat.Prime).sup id
theorem prevOddPrime_def (p : ℕ) : prevOddPrime p = ((Finset.range p).filter Nat.Prime).sup id :=
  rfl

private lemma sup_id_mem_of_nonempty {S : Finset ℕ} (hS : S.Nonempty) : S.sup id ∈ S := by
  induction S using Finset.cons_induction with
  | empty => simp at hS
  | cons a T haT ih =>
    rw [sup_cons]
    rcases T.eq_empty_or_nonempty with rfl | hTne
    · simp
    · rcases le_total (id a) (T.sup id) with hle | hle
      · rw [sup_eq_right.mpr hle]; exact mem_cons_of_mem (ih hTne)
      · rw [sup_eq_left.mpr hle]; exact mem_cons_self a T

/-- For every `p > 2`, `prevOddPrime p` is the greatest prime strictly below `p`. -/
theorem prevOddPrime_spec {p : ℕ} (hp : 2 < p) :
    (prevOddPrime p).Prime ∧ prevOddPrime p < p ∧
      ∀ q : ℕ, q.Prime → q < p → q ≤ prevOddPrime p := by
  have hmem := sup_id_mem_of_nonempty (S := (Finset.range p).filter Nat.Prime)
    ⟨2, mem_filter.mpr ⟨mem_range.mpr hp, prime_two⟩⟩
  simp only [mem_filter, mem_range] at hmem
  exact ⟨hmem.2, hmem.1, fun q hq hqp ↦
    Finset.le_sup (f := id) (mem_filter.mpr ⟨mem_range.mpr hqp, hq⟩)⟩

/-- The multiplicative function `t : ArithmeticFunction ℕ` associated with OEIS A337343, mapping
`0 ↦ 0` and `n ≠ 0` to `∏ p ∈ n.primeFactors, if p = 2 then 1 else prevOddPrime p ^ v_p(n)`. -/
def oeisA337343Fn : ArithmeticFunction ℕ where
  toFun n :=
    if n = 0 then 0
    else ∏ p ∈ n.primeFactors, if p = 2 then 1 else (prevOddPrime p) ^ n.factorization p
  map_zero' := rfl

theorem oeisA337343Fn_def (n : ℕ) :
    oeisA337343Fn n =
      if n = 0 then 0
      else ∏ p ∈ n.primeFactors, if p = 2 then 1 else (prevOddPrime p) ^ n.factorization p := rfl

/-- Evaluation of `oeisA337343Fn` on a nonzero natural number `n`. -/
theorem oeisA337343Fn_apply_of_ne_zero {n : ℕ} (hn : n ≠ 0) :
    oeisA337343Fn n =
      ∏ p ∈ n.primeFactors, if p = 2 then 1 else (prevOddPrime p) ^ n.factorization p := by
  simp [oeisA337343Fn_def, hn]

@[simp, grind =] theorem oeisA337343Fn_one : oeisA337343Fn 1 = 1 := by simp [oeisA337343Fn_def]

/-- The arithmetic function `oeisA337343Fn` is multiplicative. -/
theorem isMultiplicative_oeisA337343Fn : oeisA337343Fn.IsMultiplicative := by
  refine ⟨oeisA337343Fn_one, fun {m n} hcop ↦ ?_⟩
  rcases eq_or_ne m 0 with rfl | hm0; · simp
  rcases eq_or_ne n 0 with rfl | hn0; · simp
  rw [oeisA337343Fn_apply_of_ne_zero (mul_ne_zero hm0 hn0), oeisA337343Fn_apply_of_ne_zero hm0,
    oeisA337343Fn_apply_of_ne_zero hn0, primeFactors_mul hm0 hn0,
    prod_union ((disjoint_primeFactors hm0 hn0).mpr hcop)]
  refine congr_arg₂ (· * ·) (prod_congr rfl fun p hp ↦ ?_) (prod_congr rfl fun p hp ↦ ?_)
  · rw [factorization_mul hm0 hn0, Finsupp.add_apply, factorization_eq_zero_of_not_dvd
      ((prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
        (hcop.coprime_dvd_left (dvd_of_mem_primeFactors hp))), add_zero]
  · rw [factorization_mul hm0 hn0, Finsupp.add_apply, factorization_eq_zero_of_not_dvd
      ((prime_of_mem_primeFactors hp).coprime_iff_not_dvd.mp
        (hcop.symm.coprime_dvd_left (dvd_of_mem_primeFactors hp))), zero_add]

/-- For every `m : ℕ`, `oeisA337343Fn (2 ^ m) = 1`. -/
@[simp, grind =] theorem oeisA337343Fn_two_pow (m : ℕ) : oeisA337343Fn (2 ^ m) = 1 := by
  rcases eq_or_ne m 0 with rfl | hm0; · simp
  rw [oeisA337343Fn_apply_of_ne_zero (pow_ne_zero m two_ne_zero),
    primeFactors_prime_pow hm0 prime_two, prod_singleton]; simp

/-- For every odd prime `p` (`p ≠ 2`) and exponent `e : ℕ`,
`oeisA337343Fn (p ^ e) = prevOddPrime p ^ e`. -/
theorem oeisA337343Fn_odd_prime_pow {p : ℕ} (hp : p.Prime) (hp2 : p ≠ 2) (e : ℕ) :
    oeisA337343Fn (p ^ e) = prevOddPrime p ^ e := by
  rcases eq_or_ne e 0 with rfl | he0; · simp
  rw [oeisA337343Fn_apply_of_ne_zero (pow_ne_zero e hp.ne_zero),
    primeFactors_prime_pow he0 hp, prod_singleton, hp.factorization_pow, Finsupp.single_eq_same]
  simp [hp2]

end OeisA337343

/-! ### 5. Type II, `k`-Near Superperfect, and `a`-`b` Hybrid Superperfect Numbers -/

section TypeIIAndHybridVariants

/-- A positive integer `n` is **Type II near superperfect with divisor `d`** if
`d ∈ (σ 1 n).divisors` and `2 * n + d = σ 1 (σ 1 n)`. -/
def IsTypeIINearSuperperfectWith (d n : ℕ) : Prop :=
  0 < n ∧ d ∈ (σ 1 n).divisors ∧ 2 * n + d = σ 1 (σ 1 n)
theorem isTypeIINearSuperperfectWith_def (d n : ℕ) :
    IsTypeIINearSuperperfectWith d n =
      (0 < n ∧ d ∈ (σ 1 n).divisors ∧ 2 * n + d = σ 1 (σ 1 n)) := rfl
@[simp, grind =] theorem isTypeIINearSuperperfectWith_iff {d n : ℕ} :
    IsTypeIINearSuperperfectWith d n ↔
      0 < n ∧ d ∈ (σ 1 n).divisors ∧ 2 * n + d = σ 1 (σ 1 n) := Iff.rfl
/-- Computable decidability of `IsTypeIINearSuperperfectWith`. -/
scoped instance instDecidableIsTypeIINearSuperperfectWith (d n : ℕ) :
    Decidable (IsTypeIINearSuperperfectWith d n) :=
  decidable_of_iff' _ isTypeIINearSuperperfectWith_iff

/-- A positive integer `n` is **Type II near superperfect** if `2 * n + d = σ 1 (σ 1 n)` for some
positive divisor `d` of `σ 1 n`. -/
def IsTypeIINearSuperperfect (n : ℕ) : Prop := ∃ d : ℕ, IsTypeIINearSuperperfectWith d n
theorem isTypeIINearSuperperfect_def (n : ℕ) :
    IsTypeIINearSuperperfect n = ∃ d : ℕ, IsTypeIINearSuperperfectWith d n := rfl
@[simp, grind =] theorem isTypeIINearSuperperfect_iff {n : ℕ} :
    IsTypeIINearSuperperfect n ↔ ∃ d : ℕ, IsTypeIINearSuperperfectWith d n := Iff.rfl
theorem isTypeIINearSuperperfect_iff_mem_divisors {n : ℕ} :
    IsTypeIINearSuperperfect n ↔ 0 < n ∧ ∃ d ∈ (σ 1 n).divisors, 2 * n + d = σ 1 (σ 1 n) :=
  ⟨fun ⟨d, hp, hd, heq⟩ ↦ ⟨hp, d, hd, heq⟩, fun ⟨hp, d, hd, heq⟩ ↦ ⟨d, hp, hd, heq⟩⟩
/-- Computable decidability of `IsTypeIINearSuperperfect` via `(σ 1 n).divisors`. -/
scoped instance instDecidableIsTypeIINearSuperperfect (n : ℕ) :
    Decidable (IsTypeIINearSuperperfect n) :=
  decidable_of_iff' _ isTypeIINearSuperperfect_iff_mem_divisors
/-- Every Type II near superperfect number is positive. -/
theorem IsTypeIINearSuperperfect.pos {n : ℕ} (h : IsTypeIINearSuperperfect n) : 0 < n :=
  let ⟨_, hw⟩ := h; hw.1

/-- A positive integer `n` is **Type II deficient superperfect with divisor `d`** if
`d ∈ (σ 1 n).divisors` and `σ 1 (σ 1 n) + d = 2 * n`. -/
def IsTypeIIDeficientSuperperfectWith (d n : ℕ) : Prop :=
  0 < n ∧ d ∈ (σ 1 n).divisors ∧ σ 1 (σ 1 n) + d = 2 * n
theorem isTypeIIDeficientSuperperfectWith_def (d n : ℕ) :
    IsTypeIIDeficientSuperperfectWith d n =
      (0 < n ∧ d ∈ (σ 1 n).divisors ∧ σ 1 (σ 1 n) + d = 2 * n) := rfl
@[simp, grind =] theorem isTypeIIDeficientSuperperfectWith_iff {d n : ℕ} :
    IsTypeIIDeficientSuperperfectWith d n ↔
      0 < n ∧ d ∈ (σ 1 n).divisors ∧ σ 1 (σ 1 n) + d = 2 * n := Iff.rfl
/-- Computable decidability of `IsTypeIIDeficientSuperperfectWith`. -/
scoped instance instDecidableIsTypeIIDeficientSuperperfectWith (d n : ℕ) :
    Decidable (IsTypeIIDeficientSuperperfectWith d n) :=
  decidable_of_iff' _ isTypeIIDeficientSuperperfectWith_iff

/-- A positive integer `n` is **Type II deficient superperfect** if `σ 1 (σ 1 n) + d = 2 * n` for
some positive divisor `d` of `σ 1 n`. -/
def IsTypeIIDeficientSuperperfect (n : ℕ) : Prop := ∃ d : ℕ, IsTypeIIDeficientSuperperfectWith d n
theorem isTypeIIDeficientSuperperfect_def (n : ℕ) :
    IsTypeIIDeficientSuperperfect n = ∃ d : ℕ, IsTypeIIDeficientSuperperfectWith d n := rfl
@[simp, grind =] theorem isTypeIIDeficientSuperperfect_iff {n : ℕ} :
    IsTypeIIDeficientSuperperfect n ↔ ∃ d : ℕ, IsTypeIIDeficientSuperperfectWith d n := Iff.rfl
theorem isTypeIIDeficientSuperperfect_iff_mem_divisors {n : ℕ} :
    IsTypeIIDeficientSuperperfect n ↔ 0 < n ∧ ∃ d ∈ (σ 1 n).divisors, σ 1 (σ 1 n) + d = 2 * n :=
  ⟨fun ⟨d, hp, hd, heq⟩ ↦ ⟨hp, d, hd, heq⟩, fun ⟨hp, d, hd, heq⟩ ↦ ⟨d, hp, hd, heq⟩⟩
/-- Computable decidability of `IsTypeIIDeficientSuperperfect` via `(σ 1 n).divisors`. -/
scoped instance instDecidableIsTypeIIDeficientSuperperfect (n : ℕ) :
    Decidable (IsTypeIIDeficientSuperperfect n) :=
  decidable_of_iff' _ isTypeIIDeficientSuperperfect_iff_mem_divisors
/-- Every Type II deficient superperfect number is positive. -/
theorem IsTypeIIDeficientSuperperfect.pos {n : ℕ} (h : IsTypeIIDeficientSuperperfect n) : 0 < n :=
  let ⟨_, hw⟩ := h; hw.1

/-- A positive integer `n` is **`k`-near superperfect** if `2 * n + ∑ d ∈ S, d = σ 1 (σ 1 n)` for
some `k`-element subset `S ⊆ n.divisors`. -/
def IsKNearSuperperfect (k n : ℕ) : Prop :=
  0 < n ∧ ∃ S ⊆ n.divisors, S.card = k ∧ 2 * n + ∑ d ∈ S, d = σ 1 (σ 1 n)
theorem isKNearSuperperfect_def (k n : ℕ) : IsKNearSuperperfect k n =
    (0 < n ∧ ∃ S ⊆ n.divisors, S.card = k ∧ 2 * n + ∑ d ∈ S, d = σ 1 (σ 1 n)) := rfl
@[simp, grind =] theorem isKNearSuperperfect_iff {k n : ℕ} : IsKNearSuperperfect k n ↔
    0 < n ∧ ∃ S ⊆ n.divisors, S.card = k ∧ 2 * n + ∑ d ∈ S, d = σ 1 (σ 1 n) := Iff.rfl
theorem isKNearSuperperfect_iff_mem_powersetCard {k n : ℕ} : IsKNearSuperperfect k n ↔
    0 < n ∧ ∃ S ∈ n.divisors.powersetCard k, 2 * n + ∑ d ∈ S, d = σ 1 (σ 1 n) :=
  ⟨fun ⟨hn, S, hsub, hcard, heq⟩ ↦ ⟨hn, S, mem_powersetCard.mpr ⟨hsub, hcard⟩, heq⟩,
   fun ⟨hn, S, hmem, heq⟩ ↦
    let ⟨hsub, hcard⟩ := mem_powersetCard.mp hmem; ⟨hn, S, hsub, hcard, heq⟩⟩
/-- Computable decidability of `IsKNearSuperperfect` via `n.divisors.powersetCard k`. -/
scoped instance instDecidableIsKNearSuperperfect (k n : ℕ) :
    Decidable (IsKNearSuperperfect k n) :=
  decidable_of_iff' _ isKNearSuperperfect_iff_mem_powersetCard

/-- A positive integer `n` is **Type II `k`-near superperfect** if
`2 * n + ∑ d ∈ S, d = σ 1 (σ 1 n)` for some `k`-element subset `S ⊆ (σ 1 n).divisors`. -/
def IsTypeIIKNearSuperperfect (k n : ℕ) : Prop :=
  0 < n ∧ ∃ S ⊆ (σ 1 n).divisors, S.card = k ∧ 2 * n + ∑ d ∈ S, d = σ 1 (σ 1 n)
theorem isTypeIIKNearSuperperfect_def (k n : ℕ) : IsTypeIIKNearSuperperfect k n =
    (0 < n ∧ ∃ S ⊆ (σ 1 n).divisors, S.card = k ∧ 2 * n + ∑ d ∈ S, d = σ 1 (σ 1 n)) := rfl
@[simp, grind =] theorem isTypeIIKNearSuperperfect_iff {k n : ℕ} : IsTypeIIKNearSuperperfect k n ↔
    0 < n ∧ ∃ S ⊆ (σ 1 n).divisors, S.card = k ∧ 2 * n + ∑ d ∈ S, d = σ 1 (σ 1 n) := Iff.rfl
theorem isTypeIIKNearSuperperfect_iff_mem_powersetCard {k n : ℕ} : IsTypeIIKNearSuperperfect k n ↔
    0 < n ∧ ∃ S ∈ (σ 1 n).divisors.powersetCard k, 2 * n + ∑ d ∈ S, d = σ 1 (σ 1 n) :=
  ⟨fun ⟨hn, S, hsub, hcard, heq⟩ ↦ ⟨hn, S, mem_powersetCard.mpr ⟨hsub, hcard⟩, heq⟩,
   fun ⟨hn, S, hmem, heq⟩ ↦
    let ⟨hsub, hcard⟩ := mem_powersetCard.mp hmem; ⟨hn, S, hsub, hcard, heq⟩⟩
/-- Computable decidability of `IsTypeIIKNearSuperperfect` via `(σ 1 n).divisors`. -/
scoped instance instDecidableIsTypeIIKNearSuperperfect (k n : ℕ) :
    Decidable (IsTypeIIKNearSuperperfect k n) :=
  decidable_of_iff' _ isTypeIIKNearSuperperfect_iff_mem_powersetCard

/-- A positive integer `n` is **`a`-`b` hybrid superperfect** if there exist `a` distinct signed
divisors `x_1, …, x_a` of `n` and `b` distinct signed divisors `y_1, …, y_b` of `σ 1 n` in `ℤ`
such that `2 * n + ∑ i, x i + ∑ j, y j = σ 1 (σ 1 n)`. -/
def IsHybridSuperperfect (a b n : ℕ) : Prop :=
  0 < n ∧ ∃ (x : Fin a → ℤ) (y : Fin b → ℤ), Function.Injective x ∧ Function.Injective y ∧
    (∀ i, x i ∣ (n : ℤ)) ∧ (∀ j, y j ∣ (σ 1 n : ℤ)) ∧
    2 * (n : ℤ) + ∑ i, x i + ∑ j, y j = (σ 1 (σ 1 n) : ℤ)
theorem isHybridSuperperfect_def (a b n : ℕ) :
    IsHybridSuperperfect a b n = (0 < n ∧ ∃ (x : Fin a → ℤ) (y : Fin b → ℤ),
      Function.Injective x ∧ Function.Injective y ∧ (∀ i, x i ∣ (n : ℤ)) ∧
      (∀ j, y j ∣ (σ 1 n : ℤ)) ∧ 2 * (n : ℤ) + ∑ i, x i + ∑ j, y j = (σ 1 (σ 1 n) : ℤ)) := rfl
@[simp, grind =] theorem isHybridSuperperfect_iff {a b n : ℕ} :
    IsHybridSuperperfect a b n ↔ 0 < n ∧ ∃ (x : Fin a → ℤ) (y : Fin b → ℤ),
      Function.Injective x ∧ Function.Injective y ∧ (∀ i, x i ∣ (n : ℤ)) ∧
      (∀ j, y j ∣ (σ 1 n : ℤ)) ∧ 2 * (n : ℤ) + ∑ i, x i + ∑ j, y j = (σ 1 (σ 1 n) : ℤ) := Iff.rfl

/-- The set `S_{a, b}` of `a`-`b` hybrid superperfect numbers. -/
def hybridSuperperfectSet (a b : ℕ) : Set ℕ := {n : ℕ | IsHybridSuperperfect a b n}
theorem hybridSuperperfectSet_def (a b : ℕ) :
    hybridSuperperfectSet a b = {n : ℕ | IsHybridSuperperfect a b n} := rfl
@[simp, grind =] theorem mem_hybridSuperperfectSet_iff {a b n : ℕ} :
    n ∈ hybridSuperperfectSet a b ↔ IsHybridSuperperfect a b n := Iff.rfl

end TypeIIAndHybridVariants

end Papers.arxiv_2505_08160
