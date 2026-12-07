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

public import Mathlib.Algebra.Ring.Parity
public import Mathlib.Data.Nat.Prime.Defs
public import Mathlib.Data.ZMod.Defs

import Mathlib.Data.Nat.Prime.Basic
import Mathlib.NumberTheory.SumTwoSquares
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify

/-!
# Fermat's Two Squares Theorem and Størmer Numbers: Core Definitions

This module establishes the foundational definitions and basic existence/uniqueness results for
Fermat's Two Squares Theorem and Størmer numbers from Sections 1 and 2 of
`Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex` (`arXiv:2511.03030v3`).

## Main declarations

- `Papers.arxiv_2511_03030.fermat_two_squares_iff`,
  `Papers.arxiv_2511_03030.fermat_two_squares_unique`: repaired Fermat's Two Squares Theorem
  with explicit `p = 2` and ordering guards, plus concrete counterexample lemmas for the
  unguarded statement.
- `Papers.arxiv_2511_03030.IsPrimeOneModFour`: primes `p ≡ 1 [MOD 4]`.
- `Papers.arxiv_2511_03030.IsStormerPair`, `Papers.arxiv_2511_03030.existsUnique_stormerPair`:
  Størmer pairs `(p, x₀)` and existence/uniqueness of the Størmer number of `p`.
- `Papers.arxiv_2511_03030.stormerFun`, `Papers.arxiv_2511_03030.stormerSet`: the Størmer
  function `S : ℙ_{4n+1} → ℕ` (totalized by `0` off `IsPrimeOneModFour`) and the set `𝕊`.
- `Papers.arxiv_2511_03030.conwayGuyStormerSet`,
  `Papers.arxiv_2511_03030.IsConwayGuyCond`: the Conway–Guy Størmer set `insert 1 𝕊` and its
  largest-prime-factor predicate.

## Source correspondence

- `Carl_Stormer_and_His_Numbers_with_author_names_07_01_25__1_.tex`:
  - Section 1, Theorem 1.1 (L88–95): `fermat_two_squares_iff`, `fermat_two_squares_unique`,
    `fermat_two_squares_two_unique`, `fermat_two_squares_erratum_two`,
    `fermat_two_squares_erratum_five`.
  - Section 2, Definition 2.1 (L181–192):
    `IsPrimeOneModFour`, `IsStormerPair`, `stormerFun`, `stormerSet`.
  - Section 2, Remark 2.1 (L196–198): `conwayGuyStormerSet`, `IsConwayGuyCond`.
  - Section 2, Remark 2.2 (L247–261):
    `not_exists_sq_eq_neg_one_of_mod_four_eq_three`,
    `two_least_residue_solutions_sq_eq_neg_one`, `stormer_eq_half_iff`,
    `stormer_lt_half_of_five_lt`.
-/

public section

namespace Papers.arxiv_2511_03030

/-! ### Fermat's Two Squares Theorem (Section 1) -/

section FermatTwoSquares

private lemma mod_four_ne_three_of_eq_sq_add_sq {p a b : ℕ}
    (h : p = a ^ 2 + b ^ 2) : p % 4 ≠ 3 := by
  intro h3
  have hmod : (a ^ 2 + b ^ 2) % 4 = 3 := by rw [← h, h3]
  have ha : a % 4 = 0 ∨ a % 4 = 1 ∨ a % 4 = 2 ∨ a % 4 = 3 := by omega
  have hb : b % 4 = 0 ∨ b % 4 = 1 ∨ b % 4 = 2 ∨ b % 4 = 3 := by omega
  rcases ha with ha | ha | ha | ha <;> rcases hb with hb | hb | hb | hb <;>
    simp [Nat.add_mod, Nat.pow_mod, ha, hb] at hmod

private lemma pos_of_prime_eq_sq_add_sq {p a b : ℕ} (hp : p.Prime)
    (h : p = a ^ 2 + b ^ 2) : 0 < a ∧ 0 < b := by
  constructor
  · by_contra ha
    have ha0 : a = 0 := by omega
    subst ha0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, zero_add] at h
    have hdvd : b ∣ p := ⟨b, by rw [h, sq]⟩
    rcases (Nat.dvd_prime hp).mp hdvd with hb1 | hbp
    · subst hb1
      simp only [one_pow] at h
      exact hp.ne_one h
    · have h1 : b * b = b * 1 := by rw [mul_one, ← sq, ← h, hbp]
      have hb1 : b = 1 := Nat.eq_of_mul_eq_mul_left (hbp ▸ hp.pos) h1
      exact hp.ne_one (hbp ▸ hb1)
  · by_contra hb
    have hb0 : b = 0 := by omega
    subst hb0
    simp only [ne_eq, OfNat.ofNat_ne_zero, not_false_eq_true, zero_pow, add_zero] at h
    have hdvd : a ∣ p := ⟨a, by rw [h, sq]⟩
    rcases (Nat.dvd_prime hp).mp hdvd with ha1 | hap
    · subst ha1
      simp only [one_pow] at h
      exact hp.ne_one h
    · have h1 : a * a = a * 1 := by rw [mul_one, ← sq, ← h, hap]
      have ha1 : a = 1 := Nat.eq_of_mul_eq_mul_left (hap ▸ hp.pos) h1
      exact hp.ne_one (hap ▸ ha1)

/-- **Fermat's Two Squares Theorem (existence and congruence characterization)**: a prime `p`
can be expressed as `a ^ 2 + b ^ 2` for positive integers `a, b` if and only if `p = 2` or
`p % 4 = 1`. -/
theorem fermat_two_squares_iff {p : ℕ} (hp : p.Prime) :
    (∃ a b : ℕ, 0 < a ∧ 0 < b ∧ p = a ^ 2 + b ^ 2) ↔ p = 2 ∨ p % 4 = 1 := by
  constructor
  · rintro ⟨a, b, _, _, h⟩
    have hne3 : p % 4 ≠ 3 := mod_four_ne_three_of_eq_sq_add_sq h
    rcases hp.eq_two_or_odd with rfl | hodd
    · exact Or.inl rfl
    · right
      omega
  · intro h
    rcases h with rfl | hmod1
    · exact ⟨1, 1, one_pos, one_pos, by norm_num⟩
    · have : Fact p.Prime := ⟨hp⟩
      obtain ⟨a, b, hab⟩ := Nat.Prime.sq_add_sq (p := p) (by omega)
      have hpos := pos_of_prime_eq_sq_add_sq hp hab.symm
      exact ⟨a, b, hpos.1, hpos.2, hab.symm⟩

/-- For a prime `p ≡ 1 [MOD 4]`, there exists a unique ordered pair `(a, b)` of positive integers
with `a < b` such that `p = a ^ 2 + b ^ 2`. -/
theorem fermat_two_squares_unique {p : ℕ} (hp : p.Prime) (hmod : p % 4 = 1) :
    ∃! ab : ℕ × ℕ, 0 < ab.1 ∧ ab.1 < ab.2 ∧ p = ab.1 ^ 2 + ab.2 ^ 2 := by
  obtain ⟨a, b, ha, hb, hab⟩ := (fermat_two_squares_iff hp).mpr (Or.inr hmod)
  have hne : a ≠ b := by
    rintro rfl
    omega
  have hex : ∃ ab : ℕ × ℕ, 0 < ab.1 ∧ ab.1 < ab.2 ∧ p = ab.1 ^ 2 + ab.2 ^ 2 := by
    rcases lt_or_gt_of_ne hne with hlt | hgt
    · exact ⟨(a, b), ha, hlt, hab⟩
    · exact ⟨(b, a), hb, hgt, by linarith⟩
  rcases hex with ⟨⟨a₁, b₁⟩, ha₁, hlt₁, hp₁⟩
  refine ⟨(a₁, b₁), ⟨ha₁, hlt₁, hp₁⟩, ?_⟩
  rintro ⟨a₂, b₂⟩ ⟨ha₂, hlt₂, hp₂⟩
  have h1z : (p : ℤ) = (a₁ : ℤ) ^ 2 + (b₁ : ℤ) ^ 2 := by exact_mod_cast hp₁
  have h2z : (p : ℤ) = (a₂ : ℤ) ^ 2 + (b₂ : ℤ) ^ 2 := by exact_mod_cast hp₂
  have hdiff : ((a₁ : ℤ) * b₂ - a₂ * b₁) * ((a₁ : ℤ) * b₂ + a₂ * b₁) =
      (p : ℤ) * (a₁ ^ 2 - a₂ ^ 2) := by
    calc ((a₁ : ℤ) * b₂ - a₂ * b₁) * ((a₁ : ℤ) * b₂ + a₂ * b₁)
        = (a₁ : ℤ) ^ 2 * ((a₂ : ℤ) ^ 2 + b₂ ^ 2 - a₂ ^ 2) -
            a₂ ^ 2 * ((a₁ : ℤ) ^ 2 + b₁ ^ 2 - a₁ ^ 2) := by ring
      _ = (a₁ : ℤ) ^ 2 * ((p : ℤ) - a₂ ^ 2) - a₂ ^ 2 * ((p : ℤ) - a₁ ^ 2) := by
        rw [← h2z, ← h1z]
      _ = (p : ℤ) * (a₁ ^ 2 - a₂ ^ 2) := by ring
  have hdvd : (p : ℤ) ∣ ((a₁ : ℤ) * b₂ - a₂ * b₁) * ((a₁ : ℤ) * b₂ + a₂ * b₁) :=
    ⟨a₁ ^ 2 - a₂ ^ 2, hdiff⟩
  have hp_int : Prime (p : ℤ) := Nat.prime_iff_prime_int.mp hp
  have h1pos : (0 : ℤ) < (a₁ : ℤ) * b₂ := by exact_mod_cast Nat.mul_pos ha₁ (lt_trans ha₂ hlt₂)
  have h2pos : (0 : ℤ) < (a₂ : ℤ) * b₁ := by exact_mod_cast Nat.mul_pos ha₂ (lt_trans ha₁ hlt₁)
  have hsum_pos : (0 : ℤ) < (a₁ : ℤ) * b₂ + a₂ * b₁ := add_pos h1pos h2pos
  have hsq_id : ((a₁ : ℤ) * b₂ + a₂ * b₁) ^ 2 + ((a₁ : ℤ) * a₂ - b₁ * b₂) ^ 2 = (p : ℤ) ^ 2 := by
    calc ((a₁ : ℤ) * b₂ + a₂ * b₁) ^ 2 + ((a₁ : ℤ) * a₂ - b₁ * b₂) ^ 2
        = ((a₁ : ℤ) ^ 2 + b₁ ^ 2) * ((a₂ : ℤ) ^ 2 + b₂ ^ 2) := by ring
      _ = (p : ℤ) ^ 2 := by rw [← h1z, ← h2z]; ring
  have hsum_le : (a₁ : ℤ) * b₂ + a₂ * b₁ ≤ p := by
    have hp_nonneg : (0 : ℤ) ≤ p := Int.natCast_nonneg p
    have hsq_le : ((a₁ : ℤ) * b₂ + a₂ * b₁) ^ 2 ≤ (p : ℤ) ^ 2 := by
      linarith [sq_nonneg ((a₁ : ℤ) * a₂ - b₁ * b₂)]
    exact le_of_sq_le_sq hsq_le hp_nonneg
  have hsum_ne : (a₁ : ℤ) * b₂ + a₂ * b₁ ≠ p := by
    intro heq
    have hprod_lt : a₁ * a₂ < b₁ * b₂ := Nat.mul_lt_mul'' hlt₁ hlt₂
    have hprod_ltz : (a₁ : ℤ) * a₂ < b₁ * b₂ := by exact_mod_cast hprod_lt
    have hsq0 : ((a₁ : ℤ) * a₂ - b₁ * b₂) ^ 2 = 0 := by
      rw [heq] at hsq_id
      linarith
    have hprod_eq : (a₁ : ℤ) * a₂ = b₁ * b₂ := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    linarith
  have hsum_lt : (a₁ : ℤ) * b₂ + a₂ * b₁ < p := lt_of_le_of_ne hsum_le hsum_ne
  have hnotdvd_sum : ¬ (p : ℤ) ∣ (a₁ : ℤ) * b₂ + a₂ * b₁ := by
    rintro ⟨k, hk⟩
    have hkp : k ≤ 0 ∨ 1 ≤ k := by omega
    rcases hkp with hk0 | hk1
    · have : (p : ℤ) * k ≤ 0 := mul_nonpos_of_nonneg_of_nonpos (Int.natCast_nonneg p) hk0
      linarith
    · have : (p : ℤ) ≤ (p : ℤ) * k := le_mul_of_one_le_right (Int.natCast_nonneg p) hk1
      linarith
  have hdvd_sub : (p : ℤ) ∣ (a₁ : ℤ) * b₂ - a₂ * b₁ :=
    (hp_int.dvd_or_dvd hdvd).resolve_right hnotdvd_sum
  have hsub_zero : (a₁ : ℤ) * b₂ - a₂ * b₁ = 0 := by
    by_contra hnz
    rcases hdvd_sub with ⟨k, hk⟩
    have hlt_abs : |(a₁ : ℤ) * b₂ - a₂ * b₁| < p := by
      rw [abs_lt]
      constructor <;> linarith
    have hk_ne : k ≠ 0 := fun hk0 ↦ hnz (by simp [hk, hk0])
    have hk_abs : 1 ≤ |k| := Int.one_le_abs hk_ne
    have hmul : (p : ℤ) ≤ |(a₁ : ℤ) * b₂ - a₂ * b₁| := by
      calc (p : ℤ) = (p : ℤ) * 1 := (mul_one _).symm
        _ ≤ (p : ℤ) * |k| := by gcongr
        _ = |(p : ℤ) * k| := by rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg p)]
        _ = |(a₁ : ℤ) * b₂ - a₂ * b₁| := by rw [← hk]
    linarith
  have hcross : a₁ * b₂ = a₂ * b₁ := by
    have : (a₁ : ℤ) * b₂ = a₂ * b₁ := sub_eq_zero.mp hsub_zero
    exact_mod_cast this
  have hsq_eq : (a₁ : ℤ) ^ 2 * p = (a₂ : ℤ) ^ 2 * p := by
    have hcross_z : (a₁ : ℤ) * b₂ = a₂ * b₁ := by exact_mod_cast hcross
    calc (a₁ : ℤ) ^ 2 * p = a₁ ^ 2 * ((a₂ : ℤ) ^ 2 + b₂ ^ 2) := by rw [h2z]
      _ = (a₁ : ℤ) ^ 2 * a₂ ^ 2 + (a₁ * b₂) ^ 2 := by ring
      _ = (a₁ : ℤ) ^ 2 * a₂ ^ 2 + (a₂ * b₁) ^ 2 := by rw [hcross_z]
      _ = (a₂ : ℤ) ^ 2 * (a₁ ^ 2 + b₁ ^ 2) := by ring
      _ = (a₂ : ℤ) ^ 2 * p := by rw [← h1z]
  have hsq_nat : a₁ ^ 2 * p = a₂ ^ 2 * p := by exact_mod_cast hsq_eq
  have ha_sq : a₁ ^ 2 = a₂ ^ 2 := Nat.eq_of_mul_eq_mul_right hp.pos hsq_nat
  have ha_eq : a₁ = a₂ := by nlinarith
  have hb_eq : b₁ = b₂ := by
    rw [ha_eq] at hcross
    exact (Nat.eq_of_mul_eq_mul_left ha₂ hcross).symm
  exact Prod.ext ha_eq.symm hb_eq.symm

/-- For `p = 2`, `(1, 1)` is the unique pair of positive integers whose squares sum to `2`. -/
theorem fermat_two_squares_two_unique :
    ∃! ab : ℕ × ℕ, 0 < ab.1 ∧ 0 < ab.2 ∧ 2 = ab.1 ^ 2 + ab.2 ^ 2 := by
  refine ⟨(1, 1), ⟨one_pos, one_pos, by norm_num⟩, ?_⟩
  rintro ⟨a, b⟩ ⟨ha, hb, hab⟩
  have ha2 : a < 2 := by nlinarith
  have hb2 : b < 2 := by nlinarith
  exact Prod.ext (by omega) (by omega)

/-- Erratum witness for the unguarded congruence clause in Fermat's Two Squares Theorem:
`p = 2` is a prime equal to `1 ^ 2 + 1 ^ 2`, yet `2 % 4 ≠ 1`. -/
theorem fermat_two_squares_erratum_two :
    Nat.Prime 2 ∧ 0 < (1 : ℕ) ∧ 2 = 1 ^ 2 + 1 ^ 2 ∧ 2 % 4 ≠ 1 := by
  decide

/-- Erratum witness for the unguarded uniqueness clause in Fermat's Two Squares Theorem:
for `p = 5`, both `(1, 2)` and `(2, 1)` are positive integer solutions of `5 = a ^ 2 + b ^ 2`. -/
theorem fermat_two_squares_erratum_five :
    Nat.Prime 5 ∧ (1, 2) ≠ (2, 1) ∧ 5 = 1 ^ 2 + 2 ^ 2 ∧ 5 = 2 ^ 2 + 1 ^ 2 := by
  decide

end FermatTwoSquares

/-! ### Primes congruent to 1 mod 4 and Størmer numbers (Definition 2.1, Remarks 2.1–2.2) -/

section StormerDefs

/-- Predicate expressing that `p` is a prime congruent to `1` modulo `4`
(equivalently `p = 4 * n + 1` for some positive integer `n`). -/
def IsPrimeOneModFour (p : ℕ) : Prop :=
  p.Prime ∧ p % 4 = 1

/-- Definitional unfolding of `IsPrimeOneModFour`. -/
theorem isPrimeOneModFour_def (p : ℕ) :
    IsPrimeOneModFour p ↔ p.Prime ∧ p % 4 = 1 := by
  rfl

/-- Characterization of `IsPrimeOneModFour`. -/
@[grind =]
theorem isPrimeOneModFour_iff {p : ℕ} :
    IsPrimeOneModFour p ↔ p.Prime ∧ p % 4 = 1 :=
  isPrimeOneModFour_def p

/-- Decidability instance for `IsPrimeOneModFour`. -/
instance instDecidableIsPrimeOneModFour (p : ℕ) : Decidable (IsPrimeOneModFour p) :=
  decidable_of_iff (p.Prime ∧ p % 4 = 1) isPrimeOneModFour_iff.symm

/-- A prime congruent to `1` mod `4` is prime. -/
theorem IsPrimeOneModFour.prime {p : ℕ} (hp : IsPrimeOneModFour p) : p.Prime :=
  (isPrimeOneModFour_def p).mp hp |>.1

/-- A prime congruent to `1` mod `4` satisfies `p % 4 = 1`. -/
theorem IsPrimeOneModFour.mod_four {p : ℕ} (hp : IsPrimeOneModFour p) : p % 4 = 1 :=
  (isPrimeOneModFour_def p).mp hp |>.2

/-- Every prime congruent to `1` mod `4` is at least `5`. -/
theorem IsPrimeOneModFour.five_le {p : ℕ} (hp : IsPrimeOneModFour p) : 5 ≤ p := by
  have h2 : 2 ≤ p := hp.prime.two_le
  have h4 : p % 4 = 1 := hp.mod_four
  omega

/-- Every prime congruent to `1` mod `4` is not `2`. -/
theorem IsPrimeOneModFour.ne_two {p : ℕ} (hp : IsPrimeOneModFour p) : p ≠ 2 := by
  have := hp.five_le
  omega

/-- Every prime congruent to `1` mod `4` is odd. -/
theorem IsPrimeOneModFour.odd {p : ℕ} (hp : IsPrimeOneModFour p) : Odd p :=
  hp.prime.odd_of_ne_two hp.ne_two

/-- Equivalence between `IsPrimeOneModFour p` and `p.Prime ∧ ∃ n > 0, p = 4 * n + 1`. -/
theorem isPrimeOneModFour_iff_four_mul_add_one {p : ℕ} :
    IsPrimeOneModFour p ↔ p.Prime ∧ ∃ n : ℕ, 0 < n ∧ p = 4 * n + 1 := by
  rw [isPrimeOneModFour_def]
  constructor
  · rintro ⟨hp, hmod⟩
    have h5 : 5 ≤ p := IsPrimeOneModFour.five_le ⟨hp, hmod⟩
    exact ⟨hp, p / 4, by omega, by omega⟩
  · rintro ⟨hp, _, _, rfl⟩
    exact ⟨hp, by omega⟩

/-- Predicate stating that `x₀` is the Størmer number for the prime `p ≡ 1 [MOD 4]`:
`1 < x₀`, `2 * x₀ + 1 ≤ p` (equivalently `x₀ ≤ (p - 1) / 2`), and `x₀ ^ 2 ≡ -1 [ZMOD p]`. -/
def IsStormerPair (p x₀ : ℕ) : Prop :=
  IsPrimeOneModFour p ∧ 1 < x₀ ∧ 2 * x₀ + 1 ≤ p ∧ (x₀ : ZMod p) ^ 2 = -1

/-- Definitional unfolding of `IsStormerPair`. -/
theorem isStormerPair_def (p x₀ : ℕ) :
    IsStormerPair p x₀ ↔
      IsPrimeOneModFour p ∧ 1 < x₀ ∧ 2 * x₀ + 1 ≤ p ∧ (x₀ : ZMod p) ^ 2 = -1 := by
  rfl

/-- Characterization of `IsStormerPair`. -/
@[grind =]
theorem isStormerPair_iff {p x₀ : ℕ} :
    IsStormerPair p x₀ ↔
      IsPrimeOneModFour p ∧ 1 < x₀ ∧ 2 * x₀ + 1 ≤ p ∧ (x₀ : ZMod p) ^ 2 = -1 :=
  isStormerPair_def p x₀

/-- Equivalent formulation of `IsStormerPair` using `x₀ ≤ (p - 1) / 2` and `p ∣ x₀ ^ 2 + 1`. -/
theorem isStormerPair_iff_half_dvd {p x₀ : ℕ} :
    IsStormerPair p x₀ ↔
      IsPrimeOneModFour p ∧ 1 < x₀ ∧ x₀ ≤ (p - 1) / 2 ∧ p ∣ x₀ ^ 2 + 1 := by
  rw [isStormerPair_iff]
  constructor
  · rintro ⟨hp, hx1, hle, hsq⟩
    have hmod : p % 4 = 1 := hp.mod_four
    have h5 : 5 ≤ p := hp.five_le
    refine ⟨hp, hx1, by omega, ?_⟩
    rw [← ZMod.natCast_eq_zero_iff]
    push_cast
    rw [hsq, neg_add_cancel]
  · rintro ⟨hp, hx1, hle, hdvd⟩
    have hmod : p % 4 = 1 := hp.mod_four
    have h5 : 5 ≤ p := hp.five_le
    refine ⟨hp, hx1, by omega, ?_⟩
    have hz : ((x₀ ^ 2 + 1 : ℕ) : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff _ _).mpr hdvd
    push_cast at hz
    exact eq_neg_of_add_eq_zero_left hz

/-- Any Størmer pair `(p, x₀)` satisfies `x₀ < p`. -/
theorem IsStormerPair.lt_prime {p x₀ : ℕ} (h : IsStormerPair p x₀) : x₀ < p := by
  have := (isStormerPair_def p x₀).mp h |>.2.2.1
  omega

/-- Any Størmer pair `(p, x₀)` satisfies `1 < x₀`. -/
theorem IsStormerPair.one_lt {p x₀ : ℕ} (h : IsStormerPair p x₀) : 1 < x₀ :=
  (isStormerPair_def p x₀).mp h |>.2.1

/-- Any Størmer pair `(p, x₀)` satisfies `2 * x₀ + 1 ≤ p`. -/
theorem IsStormerPair.two_mul_add_one_le {p x₀ : ℕ} (h : IsStormerPair p x₀) :
    2 * x₀ + 1 ≤ p :=
  (isStormerPair_def p x₀).mp h |>.2.2.1

/-- Any Størmer pair `(p, x₀)` satisfies `p ∣ x₀ ^ 2 + 1`. -/
theorem IsStormerPair.dvd_sq_add_one {p x₀ : ℕ} (h : IsStormerPair p x₀) :
    p ∣ x₀ ^ 2 + 1 :=
  (isStormerPair_iff_half_dvd.mp h).2.2.2

/-- Any Størmer pair `(p, x₀)` satisfies `IsPrimeOneModFour p`. -/
theorem IsStormerPair.isPrimeOneModFour {p x₀ : ℕ} (h : IsStormerPair p x₀) :
    IsPrimeOneModFour p :=
  (isStormerPair_def p x₀).mp h |>.1

/-- When `p` is a prime congruent to `3` mod `4`, `x ^ 2 = -1` has no solution in `ZMod p`. -/
theorem not_exists_sq_eq_neg_one_of_mod_four_eq_three {p : ℕ} (hp : p.Prime)
    (hmod : p % 4 = 3) : ¬ ∃ x : ZMod p, x ^ 2 = -1 := by
  have : Fact p.Prime := ⟨hp⟩
  rintro ⟨x, hx⟩
  have hsq : IsSquare (-1 : ZMod p) := ⟨x, by rw [← sq, hx]⟩
  exact (ZMod.exists_sq_eq_neg_one_iff (p := p)).mp hsq hmod

/-- Existence and uniqueness of the Størmer number for any prime `p ≡ 1 [MOD 4]`, together with
the exact description of the two least-residue solutions `x₀` and `p - x₀` of `x ^ 2 = -1`
in `ZMod p`. -/
theorem two_least_residue_solutions_sq_eq_neg_one {p : ℕ} (hp : IsPrimeOneModFour p) :
    ∃ x₀ : ℕ, IsStormerPair p x₀ ∧
      (∀ x : ZMod p, x ^ 2 = -1 ↔ x = (x₀ : ZMod p) ∨ x = ((p - x₀ : ℕ) : ZMod p)) ∧
      (x₀ : ZMod p) ≠ ((p - x₀ : ℕ) : ZMod p) ∧
      (p - 1) / 2 < p - x₀ ∧ p - x₀ < p := by
  have : Fact p.Prime := ⟨hp.prime⟩
  have : NeZero p := ⟨hp.prime.ne_zero⟩
  obtain ⟨r, hr⟩ := (ZMod.exists_sq_eq_neg_one_iff (p := p)).mpr (by have := hp.mod_four; omega)
  have hr_sq : r ^ 2 = -1 := by rw [← sq] at hr; exact hr.symm
  have hr0 : r.val ≠ 0 := by
    intro h0
    have hz : r = 0 := by rw [← ZMod.natCast_zmod_val r, h0]; simp
    rw [hz, zero_pow two_ne_zero] at hr_sq
    have h10 : (1 : ZMod p) = 0 := calc
      (1 : ZMod p) = -(-1 : ZMod p) := by ring
      _ = -(0 : ZMod p) := by rw [← hr_sq]
      _ = 0 := neg_zero
    have h5 : 5 ≤ p := hp.five_le
    have : Fact (1 < p) := ⟨by omega⟩
    have hval := congrArg ZMod.val h10
    simp at hval
  have hr1 : r.val ≠ 1 := by
    intro h1
    have ho : r = 1 := by rw [← ZMod.natCast_zmod_val r, h1]; simp
    rw [ho, one_pow] at hr_sq
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      rw [show ((2 : ℕ) : ZMod p) = 1 + 1 by norm_num]
      linear_combination hr_sq
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    have := hp.five_le
    omega
  have hr_sub1 : r.val ≠ p - 1 := by
    intro hp1
    have hneg : r = -1 := by
      rw [← ZMod.natCast_zmod_val r, hp1]
      have hpos : 1 ≤ p := hp.prime.pos
      rw [Nat.cast_sub hpos, ZMod.natCast_self, zero_sub, Nat.cast_one]
    rw [hneg, neg_one_sq] at hr_sq
    have h2 : ((2 : ℕ) : ZMod p) = 0 := by
      rw [show ((2 : ℕ) : ZMod p) = 1 + 1 by norm_num]
      linear_combination hr_sq
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp h2
    have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
    have := hp.five_le
    omega
  have hr_lt : r.val < p := ZMod.val_lt r
  have h5 : 5 ≤ p := hp.five_le
  have hmod : p % 4 = 1 := hp.mod_four
  let x₀ : ℕ := if 2 * r.val + 1 ≤ p then r.val else p - r.val
  have hx₀_pair : IsStormerPair p x₀ := by
    rw [isStormerPair_def]
    refine ⟨hp, ?_, ?_, ?_⟩
    · dsimp only [x₀]
      split_ifs <;> omega
    · dsimp only [x₀]
      split_ifs with h <;> omega
    · dsimp only [x₀]
      split_ifs with h
      · simpa only [ZMod.natCast_zmod_val] using hr_sq
      · have hle : r.val ≤ p := hr_lt.le
        rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub, ZMod.natCast_zmod_val, neg_sq]
        exact hr_sq
  have hcast_eq : ((p - x₀ : ℕ) : ZMod p) = -(x₀ : ZMod p) := by
    have hle : x₀ ≤ p := hx₀_pair.lt_prime.le
    rw [Nat.cast_sub hle, ZMod.natCast_self, zero_sub]
  refine ⟨x₀, hx₀_pair, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [hcast_eq]
    have hx₀_sq : (x₀ : ZMod p) ^ 2 = -1 := (isStormerPair_def p x₀).mp hx₀_pair |>.2.2.2
    constructor
    · intro hx
      have hmul : (x - (x₀ : ZMod p)) * (x + (x₀ : ZMod p)) = 0 := by
        linear_combination hx - hx₀_sq
      rcases mul_eq_zero.mp hmul with hsub | hadd
      · exact Or.inl (sub_eq_zero.mp hsub)
      · exact Or.inr (eq_neg_of_add_eq_zero_left hadd)
    · rintro (rfl | rfl)
      · exact hx₀_sq
      · rw [neg_sq]
        exact hx₀_sq
  · rw [hcast_eq]
    intro heq
    have h2 : (2 : ZMod p) * (x₀ : ZMod p) = 0 := by linear_combination heq
    have h2_ne : (2 : ZMod p) ≠ 0 := by
      intro hz
      have hz' : ((2 : ℕ) : ZMod p) = 0 := by simpa using hz
      have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp hz'
      have hle : p ≤ 2 := Nat.le_of_dvd (by decide) hd
      omega
    have hx₀_z : (x₀ : ZMod p) = 0 := (mul_eq_zero.mp h2).resolve_left h2_ne
    have hd : p ∣ x₀ := (ZMod.natCast_eq_zero_iff x₀ p).mp hx₀_z
    have hx₀_pos : 0 < x₀ := by have := hx₀_pair.one_lt; omega
    have hle : p ≤ x₀ := Nat.le_of_dvd hx₀_pos hd
    have hlt := hx₀_pair.lt_prime
    omega
  · have := hx₀_pair.two_mul_add_one_le
    omega
  · have := hx₀_pair.one_lt
    omega

/-- Existence and uniqueness of the Størmer number `x₀` for every prime `p ≡ 1 [MOD 4]`. -/
theorem existsUnique_stormerPair {p : ℕ} (hp : IsPrimeOneModFour p) :
    ∃! x₀ : ℕ, IsStormerPair p x₀ := by
  obtain ⟨x₀, hx₀, hsol, _, _, hlt⟩ := two_least_residue_solutions_sq_eq_neg_one hp
  refine ⟨x₀, hx₀, ?_⟩
  intro y hy
  have hy_sq : (y : ZMod p) ^ 2 = -1 := (isStormerPair_def p y).mp hy |>.2.2.2
  have hy_sol := (hsol (y : ZMod p)).mp hy_sq
  have hmod : p % 4 = 1 := hp.mod_four
  rcases hy_sol with heq | heq
  · have hcast : (y : ZMod p).val = (x₀ : ZMod p).val := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hy.lt_prime,
      Nat.mod_eq_of_lt hx₀.lt_prime] at hcast
    exact hcast
  · have hcast : (y : ZMod p).val = ((p - x₀ : ℕ) : ZMod p).val := congrArg ZMod.val heq
    rw [ZMod.val_natCast, ZMod.val_natCast, Nat.mod_eq_of_lt hy.lt_prime,
      Nat.mod_eq_of_lt hlt] at hcast
    have hy_le := hy.two_mul_add_one_le
    omega

/-- Characterization of when the Størmer number equals `(p - 1) / 2`: this holds if and only
if `p = 5` (and `x₀ = 2`). -/
theorem stormer_eq_half_iff {p x₀ : ℕ} (h : IsStormerPair p x₀) :
    x₀ = (p - 1) / 2 ↔ p = 5 ∧ x₀ = 2 := by
  constructor
  · intro heq
    have hp := h.isPrimeOneModFour
    have hmod : p % 4 = 1 := hp.mod_four
    have h5 : 5 ≤ p := hp.five_le
    have hx_eq : 2 * x₀ + 1 = p := by omega
    have hp_dvd : p ∣ x₀ ^ 2 + 1 := h.dvd_sq_add_one
    have hp_dvd4 : p ∣ 4 * (x₀ ^ 2 + 1) := dvd_mul_of_dvd_right hp_dvd 4
    have hid : 4 * (x₀ ^ 2 + 1) = (2 * x₀ + 1) * (2 * x₀ - 1) + 5 := by
      have hx1 : 1 < x₀ := h.one_lt
      zify [show 1 ≤ 2 * x₀ from by omega]
      ring
    rw [hid, hx_eq] at hp_dvd4
    have hp_dvd5 : p ∣ 5 := (Nat.dvd_add_right ⟨2 * x₀ - 1, rfl⟩).mp hp_dvd4
    have hp_le5 : p ≤ 5 := Nat.le_of_dvd (by decide) hp_dvd5
    have hp5 : p = 5 := by omega
    refine ⟨hp5, by omega⟩
  · rintro ⟨rfl, rfl⟩
    norm_num

/-- For any prime `p > 5` with `p ≡ 1 [MOD 4]`, its Størmer number satisfies the strict
inequality `1 < x₀ < (p - 1) / 2`. -/
theorem stormer_lt_half_of_five_lt {p x₀ : ℕ} (h : IsStormerPair p x₀) (hp5 : 5 < p) :
    x₀ < (p - 1) / 2 := by
  have hle : x₀ ≤ (p - 1) / 2 := (isStormerPair_iff_half_dvd.mp h).2.2.1
  have hne : x₀ ≠ (p - 1) / 2 := fun heq ↦ by
    have := (stormer_eq_half_iff h).mp heq
    omega
  omega

/-- The Størmer function `S : ℙ_{4n+1} → ℕ`, returning the unique Størmer number of `p` when
`IsPrimeOneModFour p` holds, and `0` otherwise. -/
noncomputable def stormerFun (p : ℕ) : ℕ :=
  @dite ℕ (IsPrimeOneModFour p) (Classical.propDecidable _)
    (fun h ↦ Classical.choose (existsUnique_stormerPair h)) (fun _ ↦ 0)

/-- Definitional formula for `stormerFun`. -/
theorem stormerFun_def (p : ℕ) :
    stormerFun p =
      @dite ℕ (IsPrimeOneModFour p) (Classical.propDecidable _)
        (fun h ↦ Classical.choose (existsUnique_stormerPair h)) (fun _ ↦ 0) := by
  rfl

/-- Off `IsPrimeOneModFour`, `stormerFun p` takes the totalized default value `0`. -/
theorem stormerFun_of_not_isPrimeOneModFour {p : ℕ} (hp : ¬ IsPrimeOneModFour p) :
    stormerFun p = 0 := by
  rw [stormerFun_def]
  split
  · next h => exact absurd h hp
  · rfl

/-- For every prime `p ≡ 1 [MOD 4]`, `(p, stormerFun p)` is a Størmer pair. -/
theorem stormerFun_spec {p : ℕ} (hp : IsPrimeOneModFour p) :
    IsStormerPair p (stormerFun p) := by
  rw [stormerFun_def]
  split
  · next h => exact (Classical.choose_spec (existsUnique_stormerPair h)).1
  · next h => exact absurd hp h

/-- Uniqueness characterization of `stormerFun`: for `IsPrimeOneModFour p`, `stormerFun p = x₀`
if and only if `IsStormerPair p x₀`. -/
theorem stormerFun_eq_iff {p x₀ : ℕ} (hp : IsPrimeOneModFour p) :
    stormerFun p = x₀ ↔ IsStormerPair p x₀ := by
  constructor
  · rintro rfl
    exact stormerFun_spec hp
  · intro hx₀
    rw [stormerFun_def]
    split
    · next h => exact ((Classical.choose_spec (existsUnique_stormerPair h)).2 x₀ hx₀).symm
    · next h => exact absurd hp h

/-- If `IsStormerPair p x₀`, then `stormerFun p = x₀`. -/
theorem IsStormerPair.stormerFun_eq {p x₀ : ℕ} (h : IsStormerPair p x₀) :
    stormerFun p = x₀ :=
  (stormerFun_eq_iff h.isPrimeOneModFour).mpr h

/-- For `p ≡ 1 [MOD 4]` prime, `1 < stormerFun p`. -/
theorem one_lt_stormerFun {p : ℕ} (hp : IsPrimeOneModFour p) : 1 < stormerFun p :=
  (stormerFun_spec hp).one_lt

/-- For `p ≡ 1 [MOD 4]` prime, `2 * stormerFun p + 1 ≤ p`. -/
theorem two_mul_stormerFun_add_one_le {p : ℕ} (hp : IsPrimeOneModFour p) :
    2 * stormerFun p + 1 ≤ p :=
  (stormerFun_spec hp).two_mul_add_one_le

/-- For `p ≡ 1 [MOD 4]` prime, `stormerFun p ≤ (p - 1) / 2`. -/
theorem stormerFun_le_half {p : ℕ} (hp : IsPrimeOneModFour p) :
    stormerFun p ≤ (p - 1) / 2 :=
  (isStormerPair_iff_half_dvd.mp (stormerFun_spec hp)).2.2.1

/-- For `p ≡ 1 [MOD 4]` prime, `p ∣ (stormerFun p) ^ 2 + 1`. -/
theorem stormerFun_sq_add_one_dvd {p : ℕ} (hp : IsPrimeOneModFour p) :
    p ∣ stormerFun p ^ 2 + 1 :=
  (stormerFun_spec hp).dvd_sq_add_one

/-- `S(5) = 2`. -/
@[simp, grind =]
theorem stormerFun_five : stormerFun 5 = 2 := by
  refine IsStormerPair.stormerFun_eq ?_
  rw [isStormerPair_iff_half_dvd]
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, by decide⟩

/-- `S(13) = 5`. -/
@[simp, grind =]
theorem stormerFun_thirteen : stormerFun 13 = 5 := by
  refine IsStormerPair.stormerFun_eq ?_
  rw [isStormerPair_iff_half_dvd]
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, by decide⟩

/-- `S(17) = 4`. -/
@[simp, grind =]
theorem stormerFun_seventeen : stormerFun 17 = 4 := by
  refine IsStormerPair.stormerFun_eq ?_
  rw [isStormerPair_iff_half_dvd]
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, by decide⟩

/-- `S(29) = 12`. -/
@[simp, grind =]
theorem stormerFun_twentyNine : stormerFun 29 = 12 := by
  refine IsStormerPair.stormerFun_eq ?_
  rw [isStormerPair_iff_half_dvd]
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, by decide⟩

/-- `S(37) = 6`. -/
@[simp, grind =]
theorem stormerFun_thirtySeven : stormerFun 37 = 6 := by
  refine IsStormerPair.stormerFun_eq ?_
  rw [isStormerPair_iff_half_dvd]
  refine ⟨⟨by decide, by decide⟩, by decide, by decide, by decide⟩

/-- The set `𝕊` of Størmer numbers under Definition 2.1: all `x₀ ∈ ℕ` such that
`IsStormerPair p x₀` for some prime `p ≡ 1 [MOD 4]`. -/
def stormerSet : Set ℕ :=
  {x₀ | ∃ p, IsStormerPair p x₀}

/-- Definitional unfolding of `stormerSet`. -/
theorem stormerSet_def : stormerSet = {x₀ | ∃ p, IsStormerPair p x₀} := by
  rfl

/-- Membership in `stormerSet`. -/
@[grind =]
theorem mem_stormerSet_iff {x₀ : ℕ} : x₀ ∈ stormerSet ↔ ∃ p, IsStormerPair p x₀ := by
  rw [stormerSet_def]
  rfl

/-- Membership in `stormerSet` expressed in terms of `stormerFun`. -/
theorem mem_stormerSet_iff_stormerFun {x₀ : ℕ} :
    x₀ ∈ stormerSet ↔ ∃ p, IsPrimeOneModFour p ∧ stormerFun p = x₀ := by
  rw [mem_stormerSet_iff]
  constructor
  · rintro ⟨p, hp⟩
    exact ⟨p, hp.isPrimeOneModFour, hp.stormerFun_eq⟩
  · rintro ⟨p, hp, rfl⟩
    exact ⟨p, stormerFun_spec hp⟩

/-- For every prime `p ≡ 1 [MOD 4]`, `stormerFun p` lies in `stormerSet`. -/
theorem stormerFun_mem_stormerSet {p : ℕ} (hp : IsPrimeOneModFour p) :
    stormerFun p ∈ stormerSet :=
  mem_stormerSet_iff.mpr ⟨p, stormerFun_spec hp⟩

/-- Under Definition 2.1, `0` is not a Størmer number. -/
theorem zero_not_mem_stormerSet : 0 ∉ stormerSet := by
  rw [mem_stormerSet_iff]
  rintro ⟨p, hp⟩
  have := hp.one_lt
  omega

/-- Under Definition 2.1, `1` is not a Størmer number. -/
theorem one_not_mem_stormerSet : 1 ∉ stormerSet := by
  rw [mem_stormerSet_iff]
  rintro ⟨p, hp⟩
  have := hp.one_lt
  omega

/-- The Conway–Guy Størmer set `insert 1 𝕊`, which includes `1` alongside all Størmer numbers
in `stormerSet`. -/
def conwayGuyStormerSet : Set ℕ :=
  insert 1 stormerSet

/-- Definitional unfolding of `conwayGuyStormerSet`. -/
theorem conwayGuyStormerSet_def : conwayGuyStormerSet = insert 1 stormerSet := by
  rfl

/-- Characterization of membership in `conwayGuyStormerSet`. -/
@[simp, grind =]
theorem mem_conwayGuyStormerSet_iff {n : ℕ} :
    n ∈ conwayGuyStormerSet ↔ n = 1 ∨ n ∈ stormerSet := by
  rw [conwayGuyStormerSet_def]
  rfl

/-- `1` belongs to `conwayGuyStormerSet`. -/
theorem one_mem_conwayGuyStormerSet : 1 ∈ conwayGuyStormerSet :=
  mem_conwayGuyStormerSet_iff.mpr (Or.inl rfl)

/-- Every element of `stormerSet` belongs to `conwayGuyStormerSet`. -/
theorem mem_conwayGuyStormerSet_of_mem_stormerSet {n : ℕ} (hn : n ∈ stormerSet) :
    n ∈ conwayGuyStormerSet :=
  mem_conwayGuyStormerSet_iff.mpr (Or.inr hn)

/-- Every element of `conwayGuyStormerSet` is positive (`1 ≤ n`). -/
theorem one_le_of_mem_conwayGuyStormerSet {n : ℕ} (hn : n ∈ conwayGuyStormerSet) : 1 ≤ n := by
  rcases mem_conwayGuyStormerSet_iff.mp hn with rfl | hmem
  · exact le_rfl
  · obtain ⟨p, hp⟩ := mem_stormerSet_iff.mp hmem
    have := hp.one_lt
    omega

/-- Conway and Guy's largest-prime-factor predicate: `n` is a positive integer whose largest
prime factor `p` of `n ^ 2 + 1` satisfies `p ≥ 2 * n`. -/
def IsConwayGuyCond (n : ℕ) : Prop :=
  1 ≤ n ∧ ∃ p, p.Prime ∧ p ∣ n ^ 2 + 1 ∧ 2 * n ≤ p ∧
    ∀ q, q.Prime → q ∣ n ^ 2 + 1 → q ≤ p

/-- Definitional unfolding of `IsConwayGuyCond`. -/
theorem isConwayGuyCond_def (n : ℕ) :
    IsConwayGuyCond n ↔
      1 ≤ n ∧ ∃ p, p.Prime ∧ p ∣ n ^ 2 + 1 ∧ 2 * n ≤ p ∧
        ∀ q, q.Prime → q ∣ n ^ 2 + 1 → q ≤ p := by
  rfl

/-- Characterization of `IsConwayGuyCond`. -/
@[grind =]
theorem isConwayGuyCond_iff {n : ℕ} :
    IsConwayGuyCond n ↔
      1 ≤ n ∧ ∃ p, p.Prime ∧ p ∣ n ^ 2 + 1 ∧ 2 * n ≤ p ∧
        ∀ q, q.Prime → q ∣ n ^ 2 + 1 → q ≤ p :=
  isConwayGuyCond_def n

/-- `1` satisfies the Conway–Guy condition (with `p = 2`). -/
theorem isConwayGuyCond_one : IsConwayGuyCond 1 := by
  rw [isConwayGuyCond_iff]
  refine ⟨le_rfl, 2, Nat.prime_two, by decide, by decide, ?_⟩
  intro q _ hq
  exact Nat.le_of_dvd (by decide) hq

end StormerDefs

end Papers.arxiv_2511_03030
