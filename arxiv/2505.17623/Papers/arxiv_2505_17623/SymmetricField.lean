module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Ali Rahimi, Babak H. Khalaj, Mohammad Ali
   Maddah-Ali, "\texttt{Range-Arithmetic}: Verifiable Deep Learning Inference on an Untrusted
   Party", arXiv:2505.17623, https://arxiv.org/abs/2505.17623. Original paper copyright (c) 2025
   the author(s), licensed under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/),
   provided without warranties (see https://creativecommons.org/licenses/by/4.0/legalcode).
   Modifications: mathematical statements and proofs translated and formalized in Lean 4; no
   endorsement by the original authors is implied. See README.md.
-/

public import Mathlib.Basic.Real.Basic
public import Mathlib.Data.Int.Interval
public import Mathlib.Data.Int.ModEq
public import Mathlib.Data.Nat.Size
public import Mathlib.Data.ZMod.ValMinAbs
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Symmetric Finite Fields, Fixed-Point Rounding, and Range-Arithmetic Correctness

Formalizes Section 2 (Definition 2.1), Section 2.1 (fixed-point arithmetic and the rounding
operator `R`), and Theorem 3.1 / Theorem B.1 of
`arXiv:2505.17623` (*Range-Arithmetic: Verifiable Deep Learning Inference on an Untrusted Party*).

## Main definitions

* `Papers.arxiv_2505_17623.symmetricResidueSet`: the symmetric complete residue system
  `{-(p - 1)/2, ..., (p - 1)/2}` for an odd prime `p > 2` (Definition 2.1, `main.tex:198-202`).
* `Papers.arxiv_2505_17623.symRep`: the canonical symmetric representative `ZMod.valMinAbs`
  mapping `ZMod p` bijectively onto `symmetricResidueSet p`.
* `Papers.arxiv_2505_17623.IsFixedPoint`: fixed-point integers with 1 sign bit, `t` integer
  bits, and `s` fractional bits (`-2^(t+s) ≤ a < 2^(t+s)`).
* `Papers.arxiv_2505_17623.roundOp`, `Papers.arxiv_2505_17623.roundErr`: the fixed-point
  rounding operator `R(x) = (x + 2^(s-1) - ((x + 2^(s-1)) mod 2^s)) / 2^s` and its discarded
  fractional remainder (`main.tex:247-250`).

## Main results

* `Papers.arxiv_2505_17623.symRep_mem_symmetricResidueSet`,
  `Papers.arxiv_2505_17623.symRepEquiv`: bijection between `ZMod p` and the symmetric residue
  system for primes `p > 2`.
* `Papers.arxiv_2505_17623.range_arithmetic_correctness`: Theorem 3.1 / Theorem B.1
  (`main.tex:392-404`, `main.tex:851-927`), proving that
  modular decomposition `a ≡ e₁ + 2^s * a'₁ (mod p)` together with the two range bounds
  `-2^(t+1) ≤ a'₁ < 2^(t+1)` and `-2^(s-1) ≤ e₁ < 2^(s-1)` uniquely forces `a'₁ = R(a)` and
  `e₁ = roundErr s a` whenever `p` is a prime with at least `t + s + 3` bits.
-/

public section

namespace Papers.arxiv_2505_17623

/-! ### Definition 2.1: Symmetric Finite Field -/

/-- The symmetric complete residue system `{-(p - 1)/2, ..., (p - 1)/2}` modulo an odd prime
`p > 2` (Definition 2.1, `main.tex:198-202`). -/
@[expose] def symmetricResidueSet (p : ℕ) : Finset ℤ :=
  Finset.Icc (-(((p - 1) / 2 : ℕ) : ℤ)) (((p - 1) / 2 : ℕ) : ℤ)

/-- The canonical symmetric representative in `ℤ` of an element of `ZMod p`, reusing Mathlib's
`ZMod.valMinAbs` (Definition 2.1, `main.tex:198-202`). -/
abbrev symRep {p : ℕ} (x : ZMod p) : ℤ :=
  ZMod.valMinAbs x

/-- Membership characterization for `symmetricResidueSet p`. -/
theorem mem_symmetricResidueSet_iff (p : ℕ) (z : ℤ) :
    z ∈ symmetricResidueSet p ↔ -(((p - 1) / 2 : ℕ) : ℤ) ≤ z ∧ z ≤ (((p - 1) / 2 : ℕ) : ℤ) :=
  Finset.mem_Icc

/-- Casting the symmetric representative `symRep x` back to `ZMod p` recovers `x`. -/
theorem coe_symRep {p : ℕ} (x : ZMod p) : (symRep x : ZMod p) = x :=
  ZMod.coe_valMinAbs x

/-- For any odd prime `p > 2`, `p` is odd and satisfies `2 * ((p - 1) / 2) + 1 = p`. -/
theorem odd_prime_half_eq {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    2 * ((p - 1) / 2) + 1 = p := by
  have hodd : Odd p := hp.odd_of_ne_two (by omega)
  obtain ⟨k, hk⟩ := hodd
  omega

/-- Every element of `ZMod p` for a prime `p > 2` has its symmetric representative in
`symmetricResidueSet p`. -/
theorem symRep_mem_symmetricResidueSet {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (x : ZMod p) :
    symRep x ∈ symmetricResidueSet p := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hIoc := ZMod.valMinAbs_mem_Ioc x
  have hhalf := odd_prime_half_eq hp hp2
  simp only [symRep, symmetricResidueSet, Finset.mem_Icc, Set.mem_Ioc] at hIoc ⊢
  omega

/-- Every integer in `symmetricResidueSet p` is recovered unchanged by `symRep` after casting to
`ZMod p`. -/
theorem symRep_intCast_of_mem {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) {z : ℤ}
    (hz : z ∈ symmetricResidueSet p) :
    symRep (z : ZMod p) = z := by
  have : NeZero p := ⟨hp.ne_zero⟩
  have hhalf := odd_prime_half_eq hp hp2
  simp only [symmetricResidueSet, Finset.mem_Icc] at hz
  rw [symRep, ZMod.valMinAbs_spec]
  refine ⟨rfl, ?_⟩
  simp only [Set.mem_Ioc]
  omega

/-- The symmetric residue set of an odd prime `p > 2` has cardinality `p`. -/
theorem card_symmetricResidueSet {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    (symmetricResidueSet p).card = p := by
  have hhalf := odd_prime_half_eq hp hp2
  rw [symmetricResidueSet, Int.card_Icc]
  omega

/-- For any odd prime `p > 2`, `symRep` is a bijection between `ZMod p` and the symmetric complete
residue system `{-(p - 1)/2, ..., (p - 1)/2}`. -/
def symRepEquiv {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) :
    ZMod p ≃ {z : ℤ // z ∈ symmetricResidueSet p} where
  toFun x := ⟨symRep x, symRep_mem_symmetricResidueSet hp hp2 x⟩
  invFun z := (z.val : ZMod p)
  left_inv x := ZMod.coe_valMinAbs x
  right_inv z := Subtype.ext (symRep_intCast_of_mem hp hp2 z.property)

/-- Negation commutes with `symRep` for any prime `p > 2`. -/
theorem symRep_neg {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) (x : ZMod p) :
    symRep (-x) = -symRep x := by
  have hhalf := odd_prime_half_eq hp hp2
  exact ZMod.valMinAbs_neg_of_ne_half (by omega)

/-- Symmetric representatives preserve addition modulo `p`. -/
theorem symRep_add_modEq {p : ℕ} (x y : ZMod p) :
    symRep (x + y) ≡ symRep x + symRep y [ZMOD (p : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_add, symRep, ZMod.coe_valMinAbs]

/-- Symmetric representatives preserve multiplication modulo `p`. -/
theorem symRep_mul_modEq {p : ℕ} (x y : ZMod p) :
    symRep (x * y) ≡ symRep x * symRep y [ZMOD (p : ℤ)] := by
  rw [← ZMod.intCast_eq_intCast_iff]
  simp only [Int.cast_mul, symRep, ZMod.coe_valMinAbs]

/-- An element of `ZMod p` is non-negative in the symmetric finite field iff its symmetric
representative satisfies `0 ≤ symRep x` and `symRep x ≤ (p - 1) / 2`. -/
theorem symRep_nonneg_of_natCast_le {p : ℕ} (hp : p.Prime) (hp2 : 2 < p) {n : ℕ}
    (hn : n ≤ (p - 1) / 2) :
    symRep (n : ZMod p) = (n : ℤ) := by
  have hmem : (n : ℤ) ∈ symmetricResidueSet p := by
    simp only [symmetricResidueSet, Finset.mem_Icc]
    omega
  simpa only [Int.cast_natCast] using symRep_intCast_of_mem hp hp2 hmem

/-! ### Section 2.1: Fixed-Point Arithmetic and Rounding Operator -/

/-- A signed fixed-point integer with 1 sign bit, `t` integer bits, and `s` fractional bits
(scaled by `2^s` as in Section 2.1, `main.tex:243-245`), lying in `[-2^(t+s), 2^(t+s))`. -/
@[expose] def IsFixedPoint (t s : ℕ) (a : ℤ) : Prop :=
  -(2 : ℤ) ^ (t + s) ≤ a ∧ a < (2 : ℤ) ^ (t + s)

/-- Characterization of `IsFixedPoint t s a`. -/
theorem isFixedPoint_iff (t s : ℕ) (a : ℤ) :
    IsFixedPoint t s a ↔ -(2 : ℤ) ^ (t + s) ≤ a ∧ a < (2 : ℤ) ^ (t + s) :=
  Iff.rfl

/-- The fixed-point rounding operator `R(x) = (x + 2^(s-1) - ((x + 2^(s-1)) mod 2^s)) / 2^s`
truncating `s` fractional bits and rounding to the nearest integer (`main.tex:247-250`). -/
@[expose] def roundOp (s : ℕ) (x : ℤ) : ℤ :=
  (x + (2 : ℤ) ^ (s - 1) - (x + (2 : ℤ) ^ (s - 1)) % (2 : ℤ) ^ s) / (2 : ℤ) ^ s

/-- The discarded fractional remainder `e = ((x + 2^(s-1)) mod 2^s) - 2^(s-1)` removed during
fixed-point rounding (`main.tex:387`, `main.tex:869`). -/
@[expose] def roundErr (s : ℕ) (x : ℤ) : ℤ :=
  (x + (2 : ℤ) ^ (s - 1)) % (2 : ℤ) ^ s - (2 : ℤ) ^ (s - 1)

/-- The binary bit-length condition "`p` has at least `k` bits" (`2^(k-1) ≤ p`), matching
`main.tex:911-913`. -/
theorem bitLength_ge_iff {p k : ℕ} (hk : 1 ≤ k) :
    k ≤ p.size ↔ 2 ^ (k - 1) ≤ p := by
  have h1 : k ≤ p.size ↔ k - 1 < p.size := by omega
  rw [h1, Nat.lt_size]

/-- The rounding operator `roundOp s x` equals Euclidean integer division `(x + 2^(s-1)) / 2^s`. -/
theorem roundOp_eq_ediv (s : ℕ) (x : ℤ) :
    roundOp s x = (x + (2 : ℤ) ^ (s - 1)) / (2 : ℤ) ^ s := by
  have hm : (0 : ℤ) < (2 : ℤ) ^ s := by positivity
  have hdiv := Int.emod_add_mul_ediv (x + (2 : ℤ) ^ (s - 1)) ((2 : ℤ) ^ s)
  have hnum : x + (2 : ℤ) ^ (s - 1) - (x + (2 : ℤ) ^ (s - 1)) % (2 : ℤ) ^ s =
      (2 : ℤ) ^ s * ((x + (2 : ℤ) ^ (s - 1)) / (2 : ℤ) ^ s) := by linarith
  rw [roundOp, hnum, Int.mul_ediv_cancel_left _ hm.ne']

/-- Exact integer decomposition `x = roundErr s x + 2^s * roundOp s x` (`main.tex:869`). -/
theorem roundOp_decomp (s : ℕ) (x : ℤ) :
    x = roundErr s x + (2 : ℤ) ^ s * roundOp s x := by
  rw [roundOp_eq_ediv, roundErr]
  have hdiv := Int.emod_add_mul_ediv (x + (2 : ℤ) ^ (s - 1)) ((2 : ℤ) ^ s)
  linarith

/-- For `1 ≤ s`, the discarded rounding remainder satisfies `-2^(s-1) ≤ roundErr s x < 2^(s-1)`. -/
theorem roundErr_bounds {s : ℕ} (hs : 1 ≤ s) (x : ℤ) :
    -(2 : ℤ) ^ (s - 1) ≤ roundErr s x ∧ roundErr s x < (2 : ℤ) ^ (s - 1) := by
  have hm : (0 : ℤ) < (2 : ℤ) ^ s := by positivity
  have htwo : (2 : ℤ) ^ s = 2 * (2 : ℤ) ^ (s - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    simp [pow_succ, mul_comm]
  have hmod_lo := Int.emod_nonneg (x + (2 : ℤ) ^ (s - 1)) hm.ne'
  have hmod_hi := Int.emod_lt_of_pos (x + (2 : ℤ) ^ (s - 1)) hm
  rw [roundErr]
  constructor <;> linarith

/-- The rounded value `roundOp s x` approximates `x / 2^s` to within `1 / 2` in `ℝ`. -/
theorem roundOp_nearest_int {s : ℕ} (hs : 1 ≤ s) (x : ℤ) :
    |((x : ℝ) / (2 : ℝ) ^ s) - (roundOp s x : ℝ)| ≤ 1 / 2 := by
  have hdecomp : (x : ℝ) = (roundErr s x : ℝ) + (2 : ℝ) ^ s * (roundOp s x : ℝ) := by
    exact_mod_cast roundOp_decomp s x
  have hpos : (0 : ℝ) < (2 : ℝ) ^ s := by positivity
  have hsub : (x : ℝ) / (2 : ℝ) ^ s - (roundOp s x : ℝ) = (roundErr s x : ℝ) / (2 : ℝ) ^ s := by
    rw [hdecomp, add_div, mul_div_cancel_left₀ _ hpos.ne', add_sub_cancel_right]
  have htwo : (2 : ℝ) ^ s = 2 * (2 : ℝ) ^ (s - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    simp [pow_succ, mul_comm]
  obtain ⟨hlo, hhi⟩ := roundErr_bounds hs x
  have hloR : -((2 : ℝ) ^ (s - 1)) ≤ (roundErr s x : ℝ) := by exact_mod_cast hlo
  have hhiR : (roundErr s x : ℝ) ≤ (2 : ℝ) ^ (s - 1) := by exact_mod_cast hhi.le
  rw [hsub, abs_div, abs_of_pos hpos, div_le_iff₀ hpos]
  rw [abs_le]
  constructor <;> linarith

/-- Any `(1 + t + s)`-bit fixed-point integer `a` rounds into `[-2^t, 2^t] ⊆ [-2^(t+1), 2^(t+1))`.
-/
theorem roundOp_bounds_of_isFixedPoint {t s : ℕ} (hs : 1 ≤ s) {a : ℤ} (ha : IsFixedPoint t s a) :
    -(2 : ℤ) ^ (t + 1) ≤ roundOp s a ∧ roundOp s a < (2 : ℤ) ^ (t + 1) := by
  have hdecomp := roundOp_decomp s a
  obtain ⟨helo, hehi⟩ := roundErr_bounds hs a
  have hpow : (2 : ℤ) ^ (t + s) = (2 : ℤ) ^ s * (2 : ℤ) ^ t := by rw [pow_add, mul_comm]
  have hpow1 : (2 : ℤ) ^ (t + 1) = 2 * (2 : ℤ) ^ t := by rw [pow_succ, mul_comm]
  have hpow_s : (2 : ℤ) ^ s = 2 * (2 : ℤ) ^ (s - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    simp [pow_succ, mul_comm]
  have hspos : (0 : ℤ) < (2 : ℤ) ^ s := by positivity
  have htpos : (0 : ℤ) < (2 : ℤ) ^ t := by positivity
  have hs1pos : (0 : ℤ) < (2 : ℤ) ^ (s - 1) := by positivity
  obtain ⟨halo, hahi⟩ := ha
  constructor
  · have hmul : (2 : ℤ) ^ s * (-(2 : ℤ) ^ (t + 1)) < (2 : ℤ) ^ s * roundOp s a := by
      nlinarith
    exact (lt_of_mul_lt_mul_left hmul hspos.le).le
  · have hmul : (2 : ℤ) ^ s * roundOp s a < (2 : ℤ) ^ s * (2 : ℤ) ^ (t + 1) := by
      nlinarith
    exact lt_of_mul_lt_mul_left hmul hspos.le

/-- Equivalence between a symmetric half-open range `[-2^k, 2^k)` and the shifted non-negative
`(k + 1)`-bit range `[0, 2^(k+1))` used by the aggregated range proofs in Algorithm 1
(`main.tex:445-455`). -/
theorem range_shift_iff (k : ℕ) (x : ℤ) :
    (-(2 : ℤ) ^ k ≤ x ∧ x < (2 : ℤ) ^ k) ↔
      (0 ≤ x + (2 : ℤ) ^ k ∧ x + (2 : ℤ) ^ k < (2 : ℤ) ^ (k + 1)) := by
  have hpow : (2 : ℤ) ^ (k + 1) = 2 * (2 : ℤ) ^ k := by rw [pow_succ, mul_comm]
  omega

/-! ### Theorem 3.1 / Theorem B.1 (`Range_arithmetic_correctness`) -/

/-- General form of Theorem 3.1 / Theorem B.1: if `a` satisfies `-2^(t+1) ≤ roundOp s a < 2^(t+1)`
and `p ≥ 2^(t+s+2)`, then any integers `a'₁, e₁` satisfying Conditions 1–3 of Theorem B.1
(`main.tex:851-862`) must equal `roundOp s a` and `roundErr s a`. -/
theorem range_arithmetic_correctness_of_roundOp_bounds {t s p : ℕ} (hs : 1 ≤ s)
    (hbits : 2 ^ (t + s + 2) ≤ p) {a a'₁ e₁ : ℤ}
    (hround : -(2 : ℤ) ^ (t + 1) ≤ roundOp s a ∧ roundOp s a < (2 : ℤ) ^ (t + 1))
    (hcond1 : a ≡ e₁ + (2 : ℤ) ^ s * a'₁ [ZMOD (p : ℤ)])
    (hcond2 : -(2 : ℤ) ^ (t + 1) ≤ a'₁ ∧ a'₁ < (2 : ℤ) ^ (t + 1))
    (hcond3 : -(2 : ℤ) ^ (s - 1) ≤ e₁ ∧ e₁ < (2 : ℤ) ^ (s - 1)) :
    a'₁ = roundOp s a ∧ e₁ = roundErr s a := by
  set a'₂ : ℤ := roundOp s a
  set e₂ : ℤ := roundErr s a
  have hdecomp : a = e₂ + (2 : ℤ) ^ s * a'₂ := roundOp_decomp s a
  obtain ⟨he₂_lo, he₂_hi⟩ := roundErr_bounds hs a
  -- Step 1: p divides (e₂ - e₁) + 2^s * (a'₂ - a'₁).
  have hmod : e₁ + (2 : ℤ) ^ s * a'₁ ≡ e₂ + (2 : ℤ) ^ s * a'₂ [ZMOD (p : ℤ)] := by
    rw [← hdecomp]
    exact hcond1.symm
  have hdvd : (p : ℤ) ∣ (e₂ - e₁) + (2 : ℤ) ^ s * (a'₂ - a'₁) := by
    have hsub := Int.modEq_iff_dvd.mp hmod
    convert hsub using 1
    ring
  -- Step 2: Bound |(e₂ - e₁) + 2^s * (a'₂ - a'₁)| ≤ 2^(t+s+2) - 1 < p.
  have ha_diff_lo : -(2 : ℤ) ^ (t + 2) + 1 ≤ a'₂ - a'₁ := by
    have : (2 : ℤ) ^ (t + 2) = 2 * (2 : ℤ) ^ (t + 1) := by rw [pow_succ, mul_comm]
    omega
  have ha_diff_hi : a'₂ - a'₁ ≤ (2 : ℤ) ^ (t + 2) - 1 := by
    have : (2 : ℤ) ^ (t + 2) = 2 * (2 : ℤ) ^ (t + 1) := by rw [pow_succ, mul_comm]
    omega
  have hs_pow : (2 : ℤ) ^ s = 2 * (2 : ℤ) ^ (s - 1) := by
    obtain ⟨k, rfl⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : s ≠ 0)
    simp [pow_succ, mul_comm]
  have he_diff_lo : -(2 : ℤ) ^ s + 1 ≤ e₂ - e₁ := by omega
  have he_diff_hi : e₂ - e₁ ≤ (2 : ℤ) ^ s - 1 := by omega
  have hs_pos : (0 : ℤ) < (2 : ℤ) ^ s := by positivity
  have hmul_lo : -(2 : ℤ) ^ (t + s + 2) + (2 : ℤ) ^ s ≤ (2 : ℤ) ^ s * (a'₂ - a'₁) := by
    have hpow : (2 : ℤ) ^ (t + s + 2) = (2 : ℤ) ^ s * (2 : ℤ) ^ (t + 2) := by
      rw [← pow_add]; congr 1; omega
    nlinarith
  have hmul_hi : (2 : ℤ) ^ s * (a'₂ - a'₁) ≤ (2 : ℤ) ^ (t + s + 2) - (2 : ℤ) ^ s := by
    have hpow : (2 : ℤ) ^ (t + s + 2) = (2 : ℤ) ^ s * (2 : ℤ) ^ (t + 2) := by
      rw [← pow_add]; congr 1; omega
    nlinarith
  have hcomb_lo : -(2 : ℤ) ^ (t + s + 2) + 1 ≤ (e₂ - e₁) + (2 : ℤ) ^ s * (a'₂ - a'₁) := by
    linarith
  have hcomb_hi : (e₂ - e₁) + (2 : ℤ) ^ s * (a'₂ - a'₁) ≤ (2 : ℤ) ^ (t + s + 2) - 1 := by
    linarith
  have hp_ge : (2 : ℤ) ^ (t + s + 2) ≤ (p : ℤ) := by exact_mod_cast hbits
  -- Step 3: Since p divides an integer strictly smaller than p in magnitude, it equals 0.
  have hzero : (e₂ - e₁) + (2 : ℤ) ^ s * (a'₂ - a'₁) = 0 := by
    obtain ⟨q, hq⟩ := hdvd
    have hq0 : q = 0 := by
      rcases lt_trichotomy q 0 with hlt | rfl | hgt
      · exfalso
        have : (p : ℤ) * q ≤ -(p : ℤ) := by nlinarith
        linarith
      · rfl
      · exfalso
        have : (p : ℤ) ≤ (p : ℤ) * q := by nlinarith
        linarith
    rw [hq, hq0, mul_zero]
  -- Step 4: Deduce e₁ = e₂ and a'₁ = a'₂ from 2^s ∣ (e₂ - e₁) and |e₂ - e₁| < 2^s.
  have ha_eq : a'₁ = a'₂ := by
    rcases lt_trichotomy a'₁ a'₂ with hlt | heq | hgt
    · exfalso
      have : (2 : ℤ) ^ s ≤ (2 : ℤ) ^ s * (a'₂ - a'₁) := by nlinarith
      linarith
    · exact heq
    · exfalso
      have : (2 : ℤ) ^ s * (a'₂ - a'₁) ≤ -(2 : ℤ) ^ s := by nlinarith
      linarith
  have he_eq : e₁ = e₂ := by
    rw [ha_eq, sub_self, mul_zero, add_zero] at hzero
    linarith
  exact ⟨ha_eq, he_eq⟩

/-- **Theorem 3.1 / Theorem B.1 (`main.tex:392-404`,
`main.tex:851-927`).** Let `a` be a fixed-point number with 1 sign bit, `t` integer bits, and
`s ≥ 1` fractional bits. Suppose the prover sends integers `a'₁` and `e₁` satisfying:
- Condition 1: `a ≡ e₁ + 2^s * a'₁ (mod p)` where `p` has at least `t + s + 3` bits (in particular
  any prime `p` with at least `t + s + 3` bits),
- Condition 2: `-2^(t+1) ≤ a'₁ < 2^(t+1)`,
- Condition 3: `-2^(s-1) ≤ e₁ < 2^(s-1)`.
Then `a'₁ = roundOp s a` (and `e₁ = roundErr s a`). -/
theorem range_arithmetic_correctness {t s p : ℕ} (hs : 1 ≤ s)
    (hbits : t + s + 3 ≤ p.size) {a a'₁ e₁ : ℤ} (ha : IsFixedPoint t s a)
    (hcond1 : a ≡ e₁ + (2 : ℤ) ^ s * a'₁ [ZMOD (p : ℤ)])
    (hcond2 : -(2 : ℤ) ^ (t + 1) ≤ a'₁ ∧ a'₁ < (2 : ℤ) ^ (t + 1))
    (hcond3 : -(2 : ℤ) ^ (s - 1) ≤ e₁ ∧ e₁ < (2 : ℤ) ^ (s - 1)) :
    a'₁ = roundOp s a ∧ e₁ = roundErr s a := by
  have hp_pow : 2 ^ (t + s + 2) ≤ p := by
    have h := (bitLength_ge_iff (by omega : 1 ≤ t + s + 3)).mp hbits
    simpa only [show t + s + 3 - 1 = t + s + 2 by omega] using h
  exact range_arithmetic_correctness_of_roundOp_bounds hs hp_pow
    (roundOp_bounds_of_isFixedPoint hs ha) hcond1 hcond2 hcond3

/-- Field-level corollary of Theorem 3.1 / Theorem B.1, expressing Condition 1 directly as an
equality in `ZMod p`. -/
theorem range_arithmetic_correctness_zmod {t s p : ℕ} (hs : 1 ≤ s)
    (hbits : t + s + 3 ≤ p.size) {a a'₁ e₁ : ℤ} (ha : IsFixedPoint t s a)
    (hcond1 : (a : ZMod p) = (e₁ : ZMod p) + ((2 : ℤ) ^ s : ZMod p) * (a'₁ : ZMod p))
    (hcond2 : -(2 : ℤ) ^ (t + 1) ≤ a'₁ ∧ a'₁ < (2 : ℤ) ^ (t + 1))
    (hcond3 : -(2 : ℤ) ^ (s - 1) ≤ e₁ ∧ e₁ < (2 : ℤ) ^ (s - 1)) :
    a'₁ = roundOp s a ∧ e₁ = roundErr s a := by
  have hmod : a ≡ e₁ + (2 : ℤ) ^ s * a'₁ [ZMOD (p : ℤ)] := by
    rw [← ZMod.intCast_eq_intCast_iff]
    simpa only [Int.cast_add, Int.cast_mul, Int.cast_pow, Int.cast_ofNat] using hcond1
  exact range_arithmetic_correctness hs hbits ha hmod hcond2 hcond3

/-- Completeness of Theorem 3.1 / Theorem B.1: for any fixed-point integer `a`, the honest values
`a' = roundOp s a` and `e = roundErr s a` satisfy all three verifier conditions
(`main.tex:869`). -/
theorem roundOp_satisfies_conditions {t s p : ℕ} (hs : 1 ≤ s) {a : ℤ} (ha : IsFixedPoint t s a) :
    (a ≡ roundErr s a + (2 : ℤ) ^ s * roundOp s a [ZMOD (p : ℤ)]) ∧
      (-(2 : ℤ) ^ (t + 1) ≤ roundOp s a ∧ roundOp s a < (2 : ℤ) ^ (t + 1)) ∧
      (-(2 : ℤ) ^ (s - 1) ≤ roundErr s a ∧ roundErr s a < (2 : ℤ) ^ (s - 1)) :=
  ⟨by rw [← roundOp_decomp s a], roundOp_bounds_of_isFixedPoint hs ha, roundErr_bounds hs a⟩

end Papers.arxiv_2505_17623
