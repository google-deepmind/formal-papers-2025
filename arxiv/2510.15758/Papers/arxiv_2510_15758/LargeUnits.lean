module
/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Natalia Hormazábal, Carlos
   Martínez-Ranero, "The Diophantine problem for addition and divisibility for rings of
   $S$-integers of quadratic imaginary extensions of $\mathbb{Q}$", arXiv:2510.15758 (v1),
   https://arxiv.org/abs/2510.15758. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import Mathlib.Analysis.Real.Sqrt
public import Mathlib.NumberTheory.NumberField.ClassNumber
public import Mathlib.NumberTheory.NumberField.Units.Basic
public import Mathlib.RingTheory.DedekindDomain.SInteger
public import Mathlib.RingTheory.Ideal.Norm.AbsNorm
public import Mathlib.RingTheory.RamificationInertia.Ramification
public import TauCeti.NumberTheory.NumberField.Quadratic.InfinitePlace
public import TauCeti.NumberTheory.NumberField.QuadraticAlgebra
public import TauCeti.RingTheory.DedekindDomain.SInteger.Basic
public import TauCeti.RingTheory.DedekindDomain.SInteger.Unit

import Mathlib.Data.Nat.Prime.Infinite
import Mathlib.NumberTheory.NumberField.ProductFormula
import Mathlib.RingTheory.Ideal.IsPrincipal
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.WorkedExamples.GaussianRationals.Ramification.Basic

/-!
# Abundance of Large `S`-Units in Imaginary Quadratic Fields

For a number field `K` and a set `S` of height-one prime ideals of `𝓞 K`, this module develops
the additive `𝔭`-adic valuation API on `K`, the archimedean absolute value and product formula on
imaginary quadratic extensions of `ℚ`, the existence of infinite-order `S`-units satisfying
congruence conditions modulo arbitrary nonzero `S`-integers, the bounded-pole denominator
clearing representation of nonzero `S`-integers, and the relative archimedean height comparison
between arbitrary nonzero `S`-integers and infinite-order `S`-units satisfying divisibility
conditions, proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_15758.ord`: additive `𝔭`-adic valuation on a number field `K`, positive on
  nonzero elements of `𝔭.asIdeal`, together with algebraic, ultrametric, `S`-integer, `S`-unit,
  and rational-prime ramification lemmas.
* `Papers.arxiv_2510_15758.archAbs`: archimedean modulus on `K`, coinciding on imaginary
  quadratic fields with the unique infinite place and satisfying the squared product formula
  `archAbs_sq_eq_finprod`.
* `Papers.arxiv_2510_15758.exists_infiniteOrder_unit_dvd_sub_one`: for nonempty `S` and any
  nonzero `x : S.integer K`, there exists `ε : (S.integer K)ˣ` of infinite order with
  `x ∣ (ε : S.integer K) - 1`.
* `Papers.arxiv_2510_15758.isOfFinOrder_sUnit_iff_pow_torsionOrder_eq_one` and
  `Papers.arxiv_2510_15758.finite_setOf_isOfFinOrder_sUnit`: characterization and finiteness
  of the torsion subgroup of `(S.integer K)ˣ`.
* `Papers.arxiv_2510_15758.keyLemmaConst`, `Papers.arxiv_2510_15758.IsKeyLemmaRepr`, and
  `Papers.arxiv_2510_15758.exists_isKeyLemmaRepr`: bounded-pole fractional representation
  `x = a / b` with `-(h_K : ℤ) < ord 𝔭 a` on `S`, `keyLemmaConst hS_fin < archAbs a`, and
  `0 < ord 𝔭 a → ord 𝔭 b = 0`.
* `Papers.arxiv_2510_15758.not_exists_literal_keyLemma_gaussian`: counterexample on
  `ℚ(i)` at `S = {(1 + i)}` and `x = (1 + i)⁻¹` to the literal `0 ≤ ord 𝔭 a → ord 𝔭 b = 0`
  side condition.
* `Papers.arxiv_2510_15758.exists_prime_gt_and_ord_eq_zero`: existence of rational primes
  exceeding any real bound and lying below no prime in a finite set `S`.
* `Papers.arxiv_2510_15758.max_le_max_sq_of_dvd_sub_one`: archimedean height domination
  `max (max (2 / C) |a|) |b| ≤ max (|u| ^ 2) (|v| ^ 2)` for `S`-units `ε = u / v` of infinite
  order with `x ± 1 ∣ ε - 1` and `q ∣ ε - 1`.

## Source correspondence

* Section 4, Lemma 4.1 (`main.tex` lines 250–255): `exists_infiniteOrder_unit_dvd_sub_one`.
* Section 4, Remark 4.2: `finite_setOf_isOfFinOrder_sUnit`,
  `isOfFinOrder_sUnit_iff_pow_torsionOrder_eq_one`, `not_isOfFinOrder_sUnit_iff`.
* Section 4, product formula recall (`main.tex` line 269): `archAbs_sq_eq_finprod`.
* Section 4, Lemma 4.3 (`main.tex` lines 273–287): `keyLemmaConst`, `IsKeyLemmaRepr`,
  `exists_isKeyLemmaRepr`, `exists_keyLemma_repr`.
* Section 4, choice of `q` (`main.tex` line 299) and Lemma 4.4 (`main.tex` lines 299–325):
  `exists_prime_gt_and_ord_eq_zero`, `two_div_keyLemmaConst_lt_max_archAbs`,
  `max_le_max_sq_of_dvd_sub_one`.

## Formalization notes

In `arXiv:2510.15758v1`, the final clause of Lemma 4.3 (`main.tex` line 274)
states that for every `𝔭 ∈ S`, if `v_𝔭(a) ≥ 0` then `v_𝔭(b) = 0`. In the proof's construction,
when `v_𝔭(x) < 0` and `𝔭^{-v_𝔭(x)}` is principal in `𝓞 K` (for instance whenever `h_K = 1`),
the maximal principal exponent `β_𝔭 ≤ -v_𝔭(x)` equals `-v_𝔭(x) > 0`, giving `v_𝔭(a) = 0 ≥ 0`
while `v_𝔭(b) = -v_𝔭(x) > 0`; indeed, on `K = ℚ(i)` (`h_K = 1`) with `S = {(1 + i)}` and
`x = (1 + i)⁻¹`, no representation `x = a / b` can simultaneously satisfy `v_𝔭(a) > -1` and
`v_𝔭(a) ≥ 0 → v_𝔭(b) = 0` (`not_exists_literal_keyLemma_gaussian`). As already reflected in
the case analysis of Lemma 4.4 (`main.tex` line 313) and Claim B of Section 5 (`main.tex`
lines 466–480), the intended condition satisfied by the construction and used downstream is the
strict-positivity implication `0 < v_𝔭(a) → v_𝔭(b) = 0` together with
`0 ≤ v_𝔭(x) → v_𝔭(b) = 0`, formalized in `IsKeyLemmaRepr` and `exists_isKeyLemmaRepr`.
-/

public section

open IsDedekindDomain NumberField Polynomial
open scoped NumberField nonZeroDivisors NNReal

namespace Papers.arxiv_2510_15758

section ValuationAPI

variable {K : Type*} [Field K] [NumberField K]

/-! ### Additive `𝔭`-adic valuation on a number field -/

/-- The additive `𝔭`-adic valuation on a number field `K`, normalized so that uniformizers of
`𝔭.asIdeal` have valuation `1` (and taking the default value `0` at `0`). All algebraic and order
lemmas guard nonzero arguments explicitly. -/
@[expose] noncomputable def ord (𝔭 : HeightOneSpectrum (𝓞 K)) (x : K) : ℤ :=
  -WithZero.log (𝔭.valuation K x)

theorem ord_def (𝔭 : HeightOneSpectrum (𝓞 K)) (x : K) :
    ord 𝔭 x = -WithZero.log (𝔭.valuation K x) := rfl

/-- For a unit `u : Kˣ`, `ord 𝔭 u` is minus the additive image of `𝔭.valuationOfNeZero u`. -/
theorem ord_unit_eq_neg_toAdd_valuationOfNeZero (𝔭 : HeightOneSpectrum (𝓞 K)) (u : Kˣ) :
    ord 𝔭 (u : K) = -Multiplicative.toAdd (𝔭.valuationOfNeZero u) := by
  rw [ord_def, ← HeightOneSpectrum.valuationOfNeZero_eq]; rfl

/-- For nonzero `x : K`, `ord 𝔭 x` equals `-Multiplicative.toAdd (𝔭.valuationOfNeZero _)`. -/
theorem ord_eq_neg_toAdd_valuationOfNeZero (𝔭 : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    ord 𝔭 x = -Multiplicative.toAdd (𝔭.valuationOfNeZero (Units.mk0 x hx)) :=
  ord_unit_eq_neg_toAdd_valuationOfNeZero 𝔭 (Units.mk0 x hx)

/-- The multiplicative `𝔭`-adic valuation of a nonzero element `x` is `WithZero.exp (-ord 𝔭 x)`. -/
theorem valuation_eq_exp_neg_ord (𝔭 : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    𝔭.valuation K x = WithZero.exp (-ord 𝔭 x) := by
  rw [ord_def, neg_neg, WithZero.exp_log ((Valuation.ne_zero_iff _).mpr hx)]

/-- `ord 𝔭 1 = 0`. -/
@[simp, grind =]
theorem ord_one (𝔭 : HeightOneSpectrum (𝓞 K)) : ord 𝔭 1 = 0 := by simp [ord_def]

/-- `ord 𝔭 (-x) = ord 𝔭 x`. -/
@[simp, grind =]
theorem ord_neg (𝔭 : HeightOneSpectrum (𝓞 K)) (x : K) : ord 𝔭 (-x) = ord 𝔭 x := by
  rw [ord_def, ord_def, Valuation.map_neg]

/-- Additivity of `ord` on products of nonzero elements. -/
theorem ord_mul (𝔭 : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ord 𝔭 (x * y) = ord 𝔭 x + ord 𝔭 y := by
  rw [ord_def, ord_def, ord_def, map_mul,
    WithZero.log_mul ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy)]
  omega

/-- Behavior of `ord` on quotients of nonzero elements. -/
theorem ord_div (𝔭 : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0) :
    ord 𝔭 (x / y) = ord 𝔭 x - ord 𝔭 y := by
  rw [ord_def, ord_def, ord_def, map_div₀,
    WithZero.log_div ((Valuation.ne_zero_iff _).mpr hx) ((Valuation.ne_zero_iff _).mpr hy)]
  omega

/-- Behavior of `ord` on inverses of nonzero elements. -/
theorem ord_inv (𝔭 : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) :
    ord 𝔭 x⁻¹ = -ord 𝔭 x := by
  rw [ord_eq_neg_toAdd_valuationOfNeZero 𝔭 (inv_ne_zero hx),
    ord_eq_neg_toAdd_valuationOfNeZero 𝔭 hx]
  have hmk : Units.mk0 x⁻¹ (inv_ne_zero hx) = (Units.mk0 x hx)⁻¹ := Units.ext rfl
  rw [hmk, map_inv, toAdd_inv, neg_neg]

/-- Behavior of `ord` on natural-number powers of a nonzero element. -/
theorem ord_pow (𝔭 : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) (n : ℕ) :
    ord 𝔭 (x ^ n) = n * ord 𝔭 x := by
  rw [ord_eq_neg_toAdd_valuationOfNeZero 𝔭 (pow_ne_zero n hx),
    ord_eq_neg_toAdd_valuationOfNeZero 𝔭 hx]
  have hmk : Units.mk0 (x ^ n) (pow_ne_zero n hx) = Units.mk0 x hx ^ n := Units.ext rfl
  rw [hmk, map_pow, toAdd_pow, nsmul_eq_mul]
  ring

/-- Behavior of `ord` on integer powers of a nonzero element. -/
theorem ord_zpow (𝔭 : HeightOneSpectrum (𝓞 K)) {x : K} (hx : x ≠ 0) (n : ℤ) :
    ord 𝔭 (x ^ n) = n * ord 𝔭 x := by
  rw [ord_eq_neg_toAdd_valuationOfNeZero 𝔭 (zpow_ne_zero n hx),
    ord_eq_neg_toAdd_valuationOfNeZero 𝔭 hx]
  have hmk : Units.mk0 (x ^ n) (zpow_ne_zero n hx) = Units.mk0 x hx ^ n := Units.ext (by simp)
  rw [hmk, map_zpow, toAdd_zpow, zsmul_eq_mul, Int.cast_id]
  ring

/-- Additivity of `ord` across a finite product of nonzero elements. -/
theorem ord_finset_prod {ι : Type*} (𝔭 : HeightOneSpectrum (𝓞 K)) (s : Finset ι) (f : ι → K)
    (hf : ∀ i ∈ s, f i ≠ 0) : ord 𝔭 (∏ i ∈ s, f i) = ∑ i ∈ s, ord 𝔭 (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    have ha_ne : f a ≠ 0 := hf a (Finset.mem_insert_self a s)
    have hs_ne : ∀ i ∈ s, f i ≠ 0 := fun i hi => hf i (Finset.mem_insert_of_mem hi)
    rw [Finset.prod_insert ha, Finset.sum_insert ha,
      ord_mul 𝔭 ha_ne (Finset.prod_ne_zero_iff.mpr hs_ne), ih hs_ne]

/-- For a nonzero algebraic integer `a : 𝓞 K`, `ord 𝔭 a` equals the multiplicity of `𝔭.asIdeal`
in `Ideal.span {a}`. -/
theorem ord_coe_ringOfIntegers_eq_multiplicity (𝔭 : HeightOneSpectrum (𝓞 K)) {a : 𝓞 K}
    (ha : a ≠ 0) : ord 𝔭 (a : K) = (multiplicity 𝔭.asIdeal (Ideal.span {a}) : ℤ) := by
  rw [ord_def, RingOfIntegers.coe_eq_algebraMap, 𝔭.valuation_of_algebraMap,
    𝔭.intValuation_eq_exp_neg_multiplicity ha, WithZero.log_exp, neg_neg]

/-- Every nonzero algebraic integer has nonnegative `𝔭`-adic valuation at every height-one prime. -/
theorem ord_nonneg_of_mem_ringOfIntegers (𝔭 : HeightOneSpectrum (𝓞 K)) {a : 𝓞 K} (ha : a ≠ 0) :
    0 ≤ ord 𝔭 (a : K) := by
  rw [ord_coe_ringOfIntegers_eq_multiplicity 𝔭 ha]; exact Nat.cast_nonneg _

/-- For a nonzero `a : 𝓞 K`, `0 < ord 𝔭 a` holds if and only if `a ∈ 𝔭.asIdeal`. -/
theorem ord_pos_iff_mem_asIdeal (𝔭 : HeightOneSpectrum (𝓞 K)) {a : 𝓞 K} (ha : a ≠ 0) :
    0 < ord 𝔭 (a : K) ↔ a ∈ 𝔭.asIdeal := by
  have haK : (a : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr ha
  rw [← 𝔭.valuation_lt_one_iff_mem (K := K),
    valuation_eq_exp_neg_ord 𝔭 haK, ← WithZero.exp_zero, WithZero.exp_lt_exp]
  omega

/-- For a nonzero `a : 𝓞 K`, `ord 𝔭 a = 0` holds if and only if `a ∉ 𝔭.asIdeal`. -/
theorem ord_eq_zero_iff_notMem_asIdeal (𝔭 : HeightOneSpectrum (𝓞 K)) {a : 𝓞 K} (ha : a ≠ 0) :
    ord 𝔭 (a : K) = 0 ↔ a ∉ 𝔭.asIdeal := by
  have h0 : 0 ≤ ord 𝔭 (a : K) := ord_nonneg_of_mem_ringOfIntegers 𝔭 ha
  rw [← ord_pos_iff_mem_asIdeal 𝔭 ha]; omega

/-- A nonzero element of `K` belongs to `S.integer K` if and only if `0 ≤ ord 𝔭 x` for every
`𝔭 ∉ S`. -/
theorem mem_sInteger_iff_ord_nonneg (S : Set (HeightOneSpectrum (𝓞 K))) {x : K} (hx : x ≠ 0) :
    x ∈ S.integer K ↔ ∀ 𝔭 ∉ S, 0 ≤ ord 𝔭 x := by
  rw [Set.mem_integer_iff]
  refine forall₂_congr fun 𝔭 _ => ?_
  rw [valuation_eq_exp_neg_ord 𝔭 hx, ← WithZero.exp_zero, WithZero.exp_le_exp]; omega

/-- A nonzero `S`-integer has nonnegative `𝔭`-adic valuation away from `S`. -/
theorem ord_nonneg_of_notMem {S : Set (HeightOneSpectrum (𝓞 K))} {x : S.integer K}
    (hx : (x : K) ≠ 0) {𝔭 : HeightOneSpectrum (𝓞 K)} (h𝔭 : 𝔭 ∉ S) :
    0 ≤ ord 𝔭 (x : K) :=
  (mem_sInteger_iff_ord_nonneg S hx).mp x.property 𝔭 h𝔭

/-- A unit of `K` lies in `S.unit K` if and only if `ord 𝔭 u = 0` for every `𝔭 ∉ S`. -/
theorem mem_sUnit_iff_ord_eq_zero (S : Set (HeightOneSpectrum (𝓞 K))) (u : Kˣ) :
    u ∈ S.unit K ↔ ∀ 𝔭 ∉ S, ord 𝔭 (u : K) = 0 := by
  rw [Set.mem_unit_iff]
  refine forall₂_congr fun 𝔭 _ => ?_
  rw [valuation_eq_exp_neg_ord 𝔭 u.ne_zero, WithZero.exp_eq_one, neg_eq_zero]

/-- An `S`-integer is a unit of `S.integer K` if and only if it is nonzero and has `ord 𝔭 x = 0`
at every prime `𝔭 ∉ S`. -/
theorem isUnit_sInteger_iff_ord_eq_zero (S : Set (HeightOneSpectrum (𝓞 K))) (x : S.integer K) :
    IsUnit x ↔ (x : K) ≠ 0 ∧ ∀ 𝔭 ∉ S, ord 𝔭 (x : K) = 0 := by
  constructor
  · rintro ⟨u, rfl⟩
    refine ⟨Subtype.coe_ne_coe.mpr u.ne_zero, ?_⟩
    have huS : ((Set.unitEquivUnitsInteger S K).symm u : Kˣ) ∈ S.unit K := Subtype.property _
    simpa using (mem_sUnit_iff_ord_eq_zero S _).mp huS
  · rintro ⟨hx0, hord⟩
    have huS : Units.mk0 (x : K) hx0 ∈ S.unit K := by
      rw [mem_sUnit_iff_ord_eq_zero]; simpa using hord
    exact ⟨Set.unitEquivUnitsInteger S K ⟨Units.mk0 (x : K) hx0, huS⟩, Subtype.ext rfl⟩

/-- Every unit of `S.integer K` has valuation `0` at every prime outside `S`. -/
theorem ord_sUnit_eq_zero_of_notMem {S : Set (HeightOneSpectrum (𝓞 K))} (u : (S.integer K)ˣ)
    {𝔭 : HeightOneSpectrum (𝓞 K)} (h𝔭 : 𝔭 ∉ S) : ord 𝔭 ((u : S.integer K) : K) = 0 :=
  ((isUnit_sInteger_iff_ord_eq_zero S (u : S.integer K)).mp u.isUnit).2 𝔭 h𝔭

/-- Divisibility between nonzero elements of `S.integer K` is equivalent to `ord 𝔭 x ≤ ord 𝔭 y`
at all primes `𝔭 ∉ S`. -/
theorem dvd_sInteger_iff_ord_le {S : Set (HeightOneSpectrum (𝓞 K))} {x y : S.integer K}
    (hx : x ≠ 0) (hy : y ≠ 0) : x ∣ y ↔ ∀ 𝔭 ∉ S, ord 𝔭 (x : K) ≤ ord 𝔭 (y : K) := by
  have hxK : (x : K) ≠ 0 := Subtype.coe_ne_coe.mpr hx
  have hyK : (y : K) ≠ 0 := Subtype.coe_ne_coe.mpr hy
  constructor
  · rintro ⟨c, rfl⟩ 𝔭 h𝔭
    have hcK : (c : K) ≠ 0 := Subtype.coe_ne_coe.mpr (right_ne_zero_of_mul hy)
    have h0 : 0 ≤ ord 𝔭 (c : K) := ord_nonneg_of_notMem hcK h𝔭
    have hmul : ord 𝔭 ((x * c : S.integer K) : K) = ord 𝔭 (x : K) + ord 𝔭 (c : K) :=
      ord_mul 𝔭 hxK hcK
    omega
  · intro hle
    have hq_ne : (y : K) / (x : K) ≠ 0 := div_ne_zero hyK hxK
    have hq_mem : (y : K) / (x : K) ∈ S.integer K := by
      rw [mem_sInteger_iff_ord_nonneg S hq_ne]
      intro 𝔭 h𝔭
      rw [ord_div 𝔭 hyK hxK]
      have := hle 𝔭 h𝔭; omega
    exact ⟨⟨(y : K) / (x : K), hq_mem⟩, Subtype.ext (mul_div_cancel₀ (y : K) hxK).symm⟩

/-- Two `S`-units with equal valuations on `S` differ by a unit of `𝓞 K`. -/
theorem exists_ringOfIntegers_unit_mul_eq_of_ord_eq {S : Set (HeightOneSpectrum (𝓞 K))}
    {u₁ u₂ : (S.integer K)ˣ}
    (h : ∀ 𝔭 ∈ S, ord 𝔭 ((u₁ : S.integer K) : K) = ord 𝔭 ((u₂ : S.integer K) : K)) :
    ∃ w : (𝓞 K)ˣ,
      (u₁ : S.integer K) = algebraMap (𝓞 K) (S.integer K) (w : 𝓞 K) * (u₂ : S.integer K) := by
  have hu₁ : ((u₁ : S.integer K) : K) ≠ 0 := Subtype.coe_ne_coe.mpr u₁.ne_zero
  have hu₂ : ((u₂ : S.integer K) : K) ≠ 0 := Subtype.coe_ne_coe.mpr u₂.ne_zero
  let q : Kˣ := Units.mk0 (((u₁ : S.integer K) : K) / ((u₂ : S.integer K) : K))
    (div_ne_zero hu₁ hu₂)
  have hq_empty : q ∈ (∅ : Set (HeightOneSpectrum (𝓞 K))).unit K := by
    rw [mem_sUnit_iff_ord_eq_zero]
    intro 𝔭 _
    change ord 𝔭 (((u₁ : S.integer K) : K) / ((u₂ : S.integer K) : K)) = 0
    rw [ord_div 𝔭 hu₁ hu₂]
    by_cases h𝔭 : 𝔭 ∈ S
    · have := h 𝔭 h𝔭; omega
    · rw [ord_sUnit_eq_zero_of_notMem u₁ h𝔭, ord_sUnit_eq_zero_of_notMem u₂ h𝔭, sub_self]
  obtain ⟨w, hw⟩ := (Set.mem_unit_empty_iff K).mp hq_empty
  refine ⟨w, Subtype.ext ?_⟩
  change ((u₁ : S.integer K) : K) = algebraMap (𝓞 K) K (w : 𝓞 K) * ((u₂ : S.integer K) : K)
  rw [hw]; exact (div_mul_cancel₀ _ hu₂).symm

/-- Ultrametric inequality for the additive valuation `ord` on sums of nonzero elements with
nonzero sum. -/
theorem ord_add_ge_min (𝔭 : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x + y ≠ 0) : min (ord 𝔭 x) (ord 𝔭 y) ≤ ord 𝔭 (x + y) := by
  have h := (𝔭.valuation K).map_add x y
  rw [valuation_eq_exp_neg_ord 𝔭 hxy, valuation_eq_exp_neg_ord 𝔭 hx,
    valuation_eq_exp_neg_ord 𝔭 hy, le_max_iff, WithZero.exp_le_exp, WithZero.exp_le_exp] at h
  omega

/-- Ultrametric inequality for `ord` on differences of nonzero elements with nonzero difference. -/
theorem ord_sub_ge_min (𝔭 : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hxy : x - y ≠ 0) : min (ord 𝔭 x) (ord 𝔭 y) ≤ ord 𝔭 (x - y) := by
  rw [sub_eq_add_neg] at hxy ⊢
  simpa [ord_neg] using ord_add_ge_min 𝔭 hx (neg_ne_zero.mpr hy) hxy

/-- Strict ultrametric equality for `ord`: if two nonzero elements have distinct `𝔭`-adic
valuations, their sum is nonzero and has valuation equal to the minimum. -/
theorem ord_add_eq_min_of_ne (𝔭 : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hne : ord 𝔭 x ≠ ord 𝔭 y) : x + y ≠ 0 ∧ ord 𝔭 (x + y) = min (ord 𝔭 x) (ord 𝔭 y) := by
  have hxy : x + y ≠ 0 := fun h0 => hne (by rw [eq_neg_of_add_eq_zero_left h0, ord_neg])
  refine ⟨hxy, ?_⟩
  have hge := ord_add_ge_min 𝔭 hx hy hxy
  rcases lt_or_gt_of_ne hne with hlt | hgt
  · have hx' : x = (x + y) + (-y) := by ring
    have h1 := ord_add_ge_min 𝔭 hxy (neg_ne_zero.mpr hy) (hx' ▸ hx)
    rw [← hx', ord_neg] at h1; omega
  · have hy' : y = (x + y) + (-x) := by ring
    have h1 := ord_add_ge_min 𝔭 hxy (neg_ne_zero.mpr hx) (hy' ▸ hy)
    rw [← hy', ord_neg] at h1; omega

/-- Strict ultrametric equality for `ord` on differences of nonzero elements with distinct
valuations. -/
theorem ord_sub_eq_min_of_ne (𝔭 : HeightOneSpectrum (𝓞 K)) {x y : K} (hx : x ≠ 0) (hy : y ≠ 0)
    (hne : ord 𝔭 x ≠ ord 𝔭 y) : x - y ≠ 0 ∧ ord 𝔭 (x - y) = min (ord 𝔭 x) (ord 𝔭 y) := by
  rw [sub_eq_add_neg]
  simpa [ord_neg] using ord_add_eq_min_of_ne 𝔭 hx (neg_ne_zero.mpr hy) (by simpa using hne)

omit [NumberField K] in
/-- A height-one prime `𝔭` of `𝓞 K` lies over the prime ideal `(p)` of `ℤ` generated by a rational
prime `p` if and only if `(p : 𝓞 K) ∈ 𝔭.asIdeal`. -/
theorem liesOver_span_iff_natCast_mem (𝔭 : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : Nat.Prime p) :
    𝔭.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) ↔ (p : 𝓞 K) ∈ 𝔭.asIdeal := by
  rw [Ideal.liesOver_iff, Ideal.under]
  constructor
  · intro h
    have hp_mem : (p : ℤ) ∈ Ideal.span {(p : ℤ)} := Ideal.mem_span_singleton_self _
    rw [h, Ideal.mem_comap] at hp_mem
    simpa using hp_mem
  · intro hp_mem
    have hp_max : (Ideal.span {(p : ℤ)}).IsMaximal :=
      PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
    have hle : Ideal.span {(p : ℤ)} ≤ 𝔭.asIdeal.comap (algebraMap ℤ (𝓞 K)) := by
      rw [Ideal.span_singleton_le_iff_mem, Ideal.mem_comap]; simpa using hp_mem
    exact hp_max.eq_of_le (𝔭.isPrime.comap (algebraMap ℤ (𝓞 K))).ne_top hle

/-- When `𝔭` lies over the rational prime `p`, `ord 𝔭 (p : K)` equals the ramification index
`𝔭.asIdeal.ramificationIdx ℤ`. -/
theorem ord_natCast_of_liesOver (𝔭 : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : Nat.Prime p)
    [𝔭.asIdeal.LiesOver (Ideal.span {(p : ℤ)})] :
    ord 𝔭 (p : K) = (𝔭.asIdeal.ramificationIdx ℤ : ℤ) := by
  have hpZ_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let v : HeightOneSpectrum ℤ :=
    ⟨Ideal.span {(p : ℤ)}, (Ideal.span_singleton_prime hpZ_ne).mpr (Nat.prime_iff_prime_int.mp hp),
      Ideal.span_singleton_eq_bot.not.mpr hpZ_ne⟩
  have _ : 𝔭.asIdeal.LiesOver v.asIdeal := ‹_›
  have hval := v.intValuation_liesOver 𝔭 (p : ℤ)
  rw [v.intValuation_singleton hpZ_ne rfl, ← WithZero.exp_nsmul, nsmul_eq_mul, mul_neg_one] at hval
  have hcast : (p : K) = algebraMap (𝓞 K) K (algebraMap ℤ (𝓞 K) (p : ℤ)) := by simp
  rw [ord_def, hcast, 𝔭.valuation_of_algebraMap, ← hval, WithZero.log_exp, neg_neg]

/-- When `𝔭` does not lie over the rational prime `p`, `ord 𝔭 (p : K) = 0`. -/
theorem ord_natCast_of_not_liesOver (𝔭 : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : Nat.Prime p)
    (h : ¬ 𝔭.asIdeal.LiesOver (Ideal.span {(p : ℤ)})) : ord 𝔭 (p : K) = 0 := by
  have hp_notMem : (p : 𝓞 K) ∉ 𝔭.asIdeal := mt (liesOver_span_iff_natCast_mem 𝔭 hp).mpr h
  simpa using (ord_eq_zero_iff_notMem_asIdeal 𝔭 (Nat.cast_ne_zero.mpr hp.ne_zero)).mpr hp_notMem

/-- Explicit formula for `ord 𝔭 (p : K)` of a rational prime `p` via `Ideal.ramificationIdx`. -/
theorem ord_natCast_prime (𝔭 : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : Nat.Prime p)
    [Decidable ((p : 𝓞 K) ∈ 𝔭.asIdeal)] :
    ord 𝔭 (p : K) = if (p : 𝓞 K) ∈ 𝔭.asIdeal then (𝔭.asIdeal.ramificationIdx ℤ : ℤ) else 0 := by
  split_ifs with hmem
  · have _ : 𝔭.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
      (liesOver_span_iff_natCast_mem 𝔭 hp).mpr hmem
    exact ord_natCast_of_liesOver 𝔭 hp
  · exact ord_natCast_of_not_liesOver 𝔭 hp (mt (liesOver_span_iff_natCast_mem 𝔭 hp).mp hmem)

/-- For a rational prime `p`, `ord 𝔭 (p : K) = 0` if and only if `(p : 𝓞 K) ∉ 𝔭.asIdeal`. -/
theorem ord_natCast_eq_zero_iff (𝔭 : HeightOneSpectrum (𝓞 K)) {p : ℕ} (hp : Nat.Prime p) :
    ord 𝔭 (p : K) = 0 ↔ (p : 𝓞 K) ∉ 𝔭.asIdeal := by
  simpa using ord_eq_zero_iff_notMem_asIdeal 𝔭 (Nat.cast_ne_zero.mpr hp.ne_zero : (p : 𝓞 K) ≠ 0)

/-! ### Archimedean modulus and product formula on imaginary quadratic fields -/

private theorem card_infinitePlace_eq_one [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) :
    Fintype.card (InfinitePlace K) = 1 := by
  rw [InfinitePlace.card_eq_nrRealPlaces_add_nrComplexPlaces,
    IsTotallyComplex.nrRealPlaces_eq_zero,
    InfinitePlace.nrComplexPlaces_eq_one_of_finrank_eq_two hK, zero_add]

private theorem subsingleton_infinitePlace [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) :
    Subsingleton (InfinitePlace K) :=
  Fintype.card_le_one_iff_subsingleton.mp (card_infinitePlace_eq_one hK).le

/-- The archimedean modulus on a number field `K`, defined as the supremum over its infinite places
`⨆ w : InfinitePlace K, w x`. On an imaginary quadratic field (`[IsTotallyComplex K]` with
`Module.finrank ℚ K = 2`), `InfinitePlace K` has cardinality `1`, so `archAbs x` coincides with the
unique infinite place `w x` and with `‖σ x‖` for every complex embedding `σ : K →+* ℂ`. -/
@[expose] noncomputable def archAbs (x : K) : ℝ :=
  ⨆ w : InfinitePlace K, w x

omit [NumberField K] in
theorem archAbs_def (x : K) : archAbs x = ⨆ w : InfinitePlace K, w x := rfl

private theorem bddAbove_range_infinitePlace (x : K) :
    BddAbove (Set.range fun w : InfinitePlace K => w x) :=
  (Set.finite_range _).bddAbove

/-- On an imaginary quadratic field, `archAbs x` agrees with `w x` for any `w : InfinitePlace K`. -/
theorem archAbs_eq_apply [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (w : InfinitePlace K) (x : K) : archAbs x = w x := by
  have hsub := subsingleton_infinitePlace hK
  have hconst : (fun w' : InfinitePlace K => w' x) = fun _ => w x :=
    funext fun w' => by rw [hsub.elim w' w]
  rw [archAbs_def, hconst, ciSup_const]

/-- On an imaginary quadratic field, `archAbs x` equals `‖σ x‖` for every complex embedding `σ`. -/
theorem archAbs_eq_norm [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) (σ : K →+* ℂ) (x : K) :
    archAbs x = ‖σ x‖ :=
  archAbs_eq_apply hK (InfinitePlace.mk σ) x

omit [NumberField K] in
/-- `archAbs 0 = 0`. -/
@[simp, grind =]
theorem archAbs_zero : archAbs (0 : K) = 0 := by simp [archAbs_def]

/-- `archAbs 1 = 1`. -/
@[simp, grind =]
theorem archAbs_one : archAbs (1 : K) = 1 := by simp [archAbs_def]

omit [NumberField K] in
/-- `archAbs (-x) = archAbs x`. -/
@[simp, grind =]
theorem archAbs_neg (x : K) : archAbs (-x) = archAbs x := by
  have h : (fun w : InfinitePlace K => w (-x)) = fun w => w x :=
    funext fun w => w.1.map_neg x
  rw [archAbs_def, archAbs_def, h]

/-- `archAbs x` is always nonnegative. -/
theorem archAbs_nonneg (x : K) : 0 ≤ archAbs x := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  exact (apply_nonneg w x).trans (le_ciSup (bddAbove_range_infinitePlace x) w)

/-- `archAbs` of a natural number cast is the natural number itself. -/
@[simp, grind =]
theorem archAbs_natCast (n : ℕ) : archAbs (n : K) = n := by
  have hconst : (fun w : InfinitePlace K => w (n : K)) = fun _ => (n : ℝ) := by
    funext w; rw [← InfinitePlace.norm_embedding_eq, map_natCast, Complex.norm_natCast]
  rw [archAbs_def, hconst, ciSup_const]

/-- `archAbs` of an integer cast is its real absolute value. -/
@[simp, grind =]
theorem archAbs_intCast (n : ℤ) : archAbs (n : K) = |(n : ℝ)| := by
  have hconst : (fun w : InfinitePlace K => w (n : K)) = fun _ => |(n : ℝ)| := by
    funext w; rw [← InfinitePlace.norm_embedding_eq, map_intCast, Complex.norm_intCast]
  rw [archAbs_def, hconst, ciSup_const]

/-- Triangle inequality for `archAbs`. -/
theorem archAbs_add_le (x y : K) : archAbs (x + y) ≤ archAbs x + archAbs y := by
  rw [archAbs_def]
  refine ciSup_le fun w => ?_
  have h1 : w (x + y) ≤ w x + w y := w.1.add_le x y
  have hx : w x ≤ archAbs x := le_ciSup (bddAbove_range_infinitePlace x) w
  have hy : w y ≤ archAbs y := le_ciSup (bddAbove_range_infinitePlace y) w
  linarith

/-- Triangle inequality for `archAbs` on differences. -/
theorem archAbs_sub_le (x y : K) : archAbs (x - y) ≤ archAbs x + archAbs y := by
  rw [sub_eq_add_neg, ← archAbs_neg y]; exact archAbs_add_le x (-y)

/-- On an imaginary quadratic field, `0 < archAbs x` holds if and only if `x ≠ 0`. -/
theorem archAbs_pos_iff [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) {x : K} :
    0 < archAbs x ↔ x ≠ 0 := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rw [archAbs_eq_apply hK w x, InfinitePlace.pos_iff]

/-- On an imaginary quadratic field, `archAbs` is multiplicative. -/
theorem archAbs_mul [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) (x y : K) :
    archAbs (x * y) = archAbs x * archAbs y := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rw [archAbs_eq_apply hK w, archAbs_eq_apply hK w, archAbs_eq_apply hK w, map_mul]

/-- On an imaginary quadratic field, `archAbs` preserves division. -/
theorem archAbs_div [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) (x y : K) :
    archAbs (x / y) = archAbs x / archAbs y := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rw [archAbs_eq_apply hK w, archAbs_eq_apply hK w, archAbs_eq_apply hK w, map_div₀]

/-- On an imaginary quadratic field, `archAbs` commutes with natural-number powers. -/
theorem archAbs_pow [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) (x : K) (n : ℕ) :
    archAbs (x ^ n) = archAbs x ^ n := by
  obtain ⟨w⟩ := (inferInstance : Nonempty (InfinitePlace K))
  rw [archAbs_eq_apply hK w, archAbs_eq_apply hK w, map_pow]

private theorem finitePlace_apply_eq_absNorm_zpow_neg_ord (𝔭 : HeightOneSpectrum (𝓞 K)) {a : K}
    (ha : a ≠ 0) :
    (FinitePlace.equivHeightOneSpectrum.symm 𝔭) a =
      ((Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (ord 𝔭 a))⁻¹ := by
  have hval_ne : 𝔭.valuation K a ≠ 0 := (Valuation.ne_zero_iff _).mpr ha
  rw [FinitePlace.equivHeightOneSpectrum_symm_apply, FinitePlace.norm_embedding',
    WithZeroMulInt.toNNReal_neg_apply _ hval_ne, NNReal.coe_zpow, NNReal.coe_natCast,
    ← zpow_neg, ord_def, neg_neg]

private theorem hasFiniteMulSupport_absNorm_zpow_ord {a : K} (ha : a ≠ 0) :
    (fun 𝔭 : HeightOneSpectrum (𝓞 K) =>
      (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (ord 𝔭 a)).HasFiniteMulSupport := by
  refine (HeightOneSpectrum.finite_setOfPred_valuation_ne_one ha).subset fun 𝔭 h𝔭 => ?_
  rw [Function.mem_mulSupport] at h𝔭
  rw [Set.mem_ofPred_eq, valuation_eq_exp_neg_ord 𝔭 ha, ne_eq, WithZero.exp_eq_one, neg_eq_zero]
  intro h0
  exact h𝔭 (by rw [h0, zpow_zero])

/-- **Product formula for imaginary quadratic fields**: for any nonzero `a : K`, the square of its
archimedean modulus equals the finite product over all height-one primes `𝔭` of `q_𝔭 ^ (ord 𝔭 a)`.
-/
theorem archAbs_sq_eq_finprod [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) {a : K}
    (ha : a ≠ 0) :
    (archAbs a) ^ 2 =
      ∏ᶠ 𝔭 : HeightOneSpectrum (𝓞 K), (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (ord 𝔭 a) := by
  have hprod := NumberField.prod_abs_eq_one ha
  obtain ⟨w₀⟩ := (inferInstance : Nonempty (InfinitePlace K))
  have hsub := subsingleton_infinitePlace hK
  have huniv : (Finset.univ : Finset (InfinitePlace K)) = {w₀} := by
    ext w; simp [hsub.elim w w₀]
  have hinf : (∏ w : InfinitePlace K, w a ^ w.mult) = (archAbs a) ^ 2 := by
    rw [huniv, Finset.prod_singleton, IsTotallyComplex.mult_eq, archAbs_eq_apply hK w₀ a]
  have hfin : (∏ᶠ w : FinitePlace K, w a) =
      (∏ᶠ 𝔭 : HeightOneSpectrum (𝓞 K), (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (ord 𝔭 a))⁻¹ := by
    rw [← finprod_comp_equiv FinitePlace.equivHeightOneSpectrum.symm]
    simp_rw [finitePlace_apply_eq_absNorm_zpow_neg_ord _ ha]
    exact finprod_inv_distrib _
  rw [hinf, hfin] at hprod
  exact eq_of_mul_inv_eq_one hprod

/-- Lower bound on `(archAbs a) ^ 2` for a nonzero `S`-integer `a` whose valuations on a finite set
`S` are bounded below by `m 𝔭`. -/
theorem archAbs_sq_ge_prod_of_mem_sInteger [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite)
    {a : K} (ha_mem : a ∈ S.integer K) (ha : a ≠ 0)
    {m : HeightOneSpectrum (𝓞 K) → ℤ} (hm : ∀ 𝔭 ∈ S, m 𝔭 ≤ ord 𝔭 a) :
    ∏ 𝔭 ∈ hS_fin.toFinset, (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (m 𝔭) ≤ (archAbs a) ^ 2 := by
  classical
  let f : HeightOneSpectrum (𝓞 K) → ℝ := fun 𝔭 => (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (ord 𝔭 a)
  have hf := hasFiniteMulSupport_absNorm_zpow_ord ha
  let F : Finset (HeightOneSpectrum (𝓞 K)) := hS_fin.toFinset ∪ hf.toFinset
  have hsupp : Function.mulSupport f ⊆ (F : Set (HeightOneSpectrum (𝓞 K))) := fun 𝔭 h𝔭 =>
    Finset.mem_coe.mpr (Finset.mem_union_right _ (hf.mem_toFinset.mpr h𝔭))
  have hprod_eq : (archAbs a) ^ 2 =
      (∏ 𝔭 ∈ hS_fin.toFinset, f 𝔭) * (∏ 𝔭 ∈ F \ hS_fin.toFinset, f 𝔭) := by
    rw [archAbs_sq_eq_finprod hK ha, finprod_eq_prod_of_mulSupport_subset f hsupp]
    have hF : F = hS_fin.toFinset ∪ (F \ hS_fin.toFinset) :=
      (Finset.union_sdiff_of_subset Finset.subset_union_left).symm
    conv_lhs => rw [hF]
    exact Finset.prod_union Finset.disjoint_sdiff
  have hrest_ge_one : 1 ≤ ∏ 𝔭 ∈ F \ hS_fin.toFinset, f 𝔭 := by
    refine Finset.one_le_prod₀ fun 𝔭 h𝔭 => ?_
    have hnotS : 𝔭 ∉ S := by
      have := (Finset.mem_sdiff.mp h𝔭).2; rwa [Set.Finite.mem_toFinset] at this
    have hord0 : 0 ≤ ord 𝔭 a := (mem_sInteger_iff_ord_nonneg S ha).mp ha_mem 𝔭 hnotS
    exact one_le_zpow₀ (le_of_lt (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭)) hord0
  have hS_le : ∏ 𝔭 ∈ hS_fin.toFinset, (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (m 𝔭) ≤
      ∏ 𝔭 ∈ hS_fin.toFinset, f 𝔭 := by
    refine Finset.prod_le_prod₀ (fun 𝔭 _ => zpow_nonneg (Nat.cast_nonneg _) _) fun 𝔭 h𝔭 => ?_
    exact zpow_le_zpow_right₀
      (le_of_lt (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭))
      (hm 𝔭 (hS_fin.mem_toFinset.mp h𝔭))
  have hS_nonneg : 0 ≤ ∏ 𝔭 ∈ hS_fin.toFinset, f 𝔭 :=
    Finset.prod_nonneg fun 𝔭 _ => zpow_nonneg (Nat.cast_nonneg _) _
  calc ∏ 𝔭 ∈ hS_fin.toFinset, (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (m 𝔭)
      ≤ ∏ 𝔭 ∈ hS_fin.toFinset, f 𝔭 := hS_le
    _ = (∏ 𝔭 ∈ hS_fin.toFinset, f 𝔭) * 1 := (mul_one _).symm
    _ ≤ (∏ 𝔭 ∈ hS_fin.toFinset, f 𝔭) * (∏ 𝔭 ∈ F \ hS_fin.toFinset, f 𝔭) :=
        mul_le_mul_of_nonneg_left hrest_ge_one hS_nonneg
    _ = (archAbs a) ^ 2 := hprod_eq.symm

/-- Strict lower bound on `(archAbs a) ^ 2` for a nonzero `S`-integer `a` when `S` is nonempty and
`m 𝔭 < ord 𝔭 a` holds strictly at every `𝔭 ∈ S`. -/
theorem archAbs_sq_gt_prod_of_mem_sInteger [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite) (hS_ne : S.Nonempty)
    {a : K} (ha_mem : a ∈ S.integer K) (ha : a ≠ 0)
    {m : HeightOneSpectrum (𝓞 K) → ℤ} (hm : ∀ 𝔭 ∈ S, m 𝔭 < ord 𝔭 a) :
    ∏ 𝔭 ∈ hS_fin.toFinset, (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (m 𝔭) < (archAbs a) ^ 2 := by
  have hlt : ∏ 𝔭 ∈ hS_fin.toFinset, (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (m 𝔭) <
      ∏ 𝔭 ∈ hS_fin.toFinset, (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (ord 𝔭 a) := by
    refine Finset.prod_lt_prod_of_nonempty₀ (fun 𝔭 _ => ?_) (fun 𝔭 h𝔭 => ?_)
      (hS_fin.toFinset_nonempty.mpr hS_ne)
    · exact zpow_pos
        (zero_lt_one.trans (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭)) _
    · exact zpow_lt_zpow_right₀ (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭)
        (hm 𝔭 (hS_fin.mem_toFinset.mp h𝔭))
  exact hlt.trans_le
    (archAbs_sq_ge_prod_of_mem_sInteger hK hS_fin ha_mem ha (fun _ _ => le_rfl))

/-! ### Existence of `S`-units of infinite order satisfying congruence conditions -/

private theorem isPrincipal_pow_card_classGroup (I : Ideal (𝓞 K)) :
    (I ^ Fintype.card (ClassGroup (𝓞 K))).IsPrincipal := by
  by_cases hI : I = ⊥
  · rw [hI, Ideal.bot_pow Fintype.card_ne_zero]; exact bot_isPrincipal
  · have hI0 : I ∈ (Ideal (𝓞 K))⁰ := mem_nonZeroDivisors_iff_ne_zero.mpr hI
    have hpow0 : I ^ Fintype.card (ClassGroup (𝓞 K)) ∈ (Ideal (𝓞 K))⁰ := pow_mem hI0 _
    rw [← ClassGroup.mk0_eq_one_iff hpow0]
    have hmk : (⟨I ^ Fintype.card (ClassGroup (𝓞 K)), hpow0⟩ : (Ideal (𝓞 K))⁰) =
        (⟨I, hI0⟩ : (Ideal (𝓞 K))⁰) ^ Fintype.card (ClassGroup (𝓞 K)) := Subtype.ext rfl
    rw [hmk, map_pow, pow_card_eq_one]

private theorem exists_span_singleton_eq_pow_card_classGroup {I : Ideal (𝓞 K)} (hI : I ≠ ⊥) :
    ∃ g : 𝓞 K, g ≠ 0 ∧ Ideal.span {g} = I ^ Fintype.card (ClassGroup (𝓞 K)) := by
  obtain ⟨⟨g, hg⟩⟩ := isPrincipal_pow_card_classGroup I
  rw [Ideal.submodule_span_eq] at hg
  have hg_ne : g ≠ 0 := by
    rintro rfl
    rw [Ideal.span_singleton_zero] at hg
    exact pow_ne_zero (Fintype.card (ClassGroup (𝓞 K))) hI hg
  exact ⟨g, hg_ne, hg.symm⟩

private theorem ord_of_span_eq_pow_self (𝔭 : HeightOneSpectrum (𝓞 K)) {g : 𝓞 K} (hg : g ≠ 0)
    {k : ℕ} (hspan : Ideal.span {g} = 𝔭.asIdeal ^ k) : ord 𝔭 (g : K) = (k : ℤ) := by
  rw [ord_coe_ringOfIntegers_eq_multiplicity 𝔭 hg, hspan,
    multiplicity_pow_self_of_prime 𝔭.prime k]

private theorem ord_of_span_eq_pow_of_ne {𝔭 𝔮 : HeightOneSpectrum (𝓞 K)} (hne : 𝔮 ≠ 𝔭)
    {g : 𝓞 K} (hg : g ≠ 0) {k : ℕ} (hspan : Ideal.span {g} = 𝔭.asIdeal ^ k) :
    ord 𝔮 (g : K) = 0 := by
  rw [ord_coe_ringOfIntegers_eq_multiplicity 𝔮 hg, hspan]
  have hndvd : ¬ 𝔮.asIdeal ∣ 𝔭.asIdeal ^ k := fun hdvd =>
    hne (HeightOneSpectrum.ext
      (𝔭.isMaximal.eq_of_le 𝔮.isPrime.ne_top
        (Ideal.le_of_dvd (𝔮.prime.dvd_of_dvd_pow hdvd))).symm)
  rw [multiplicity_eq_zero_of_not_dvd hndvd, Nat.cast_zero]

/-- **Existence of congruent `S`-units of infinite order**: if `S` is a nonempty set of height-one
primes of `𝓞 K`, then for every nonzero `S`-integer `x` there exists a unit `ε : (S.integer K)ˣ`
of infinite order such that `x ∣ (ε : S.integer K) - 1`. -/
theorem exists_infiniteOrder_unit_dvd_sub_one {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Nonempty) {x : S.integer K} (hx : x ≠ 0) :
    ∃ ε : (S.integer K)ˣ, ¬ IsOfFinOrder ε ∧ x ∣ (ε : S.integer K) - 1 := by
  classical
  obtain ⟨𝔭₀, h𝔭₀⟩ := hS
  obtain ⟨h_K, hh_def⟩ : ∃ h_K : ℕ, h_K = Fintype.card (ClassGroup (𝓞 K)) := ⟨_, rfl⟩
  have hh_pos : 0 < h_K := hh_def ▸ Fintype.card_pos
  obtain ⟨ε₀, hε₀_ne, hε₀_span⟩ := exists_span_singleton_eq_pow_card_classGroup 𝔭₀.ne_bot
  rw [← hh_def] at hε₀_span
  have hε₀_unit : IsUnit (algebraMap (𝓞 K) (S.integer K) ε₀) := by
    rw [isUnit_sInteger_iff_ord_eq_zero]
    refine ⟨RingOfIntegers.coe_ne_zero_iff.mpr hε₀_ne, fun 𝔮 h𝔮 => ?_⟩
    exact ord_of_span_eq_pow_of_ne (by rintro rfl; exact h𝔮 h𝔭₀) hε₀_ne hε₀_span
  let u₀ : (S.integer K)ˣ := hε₀_unit.unit
  have hu₀_coe : ((u₀ : S.integer K) : K) = (ε₀ : K) := rfl
  have hxK : (x : K) ≠ 0 := Subtype.coe_ne_coe.mpr hx
  have hsupp_fin : {𝔮 : HeightOneSpectrum (𝓞 K) | 𝔮 ∉ S ∧ 0 < ord 𝔮 (x : K)}.Finite := by
    refine (HeightOneSpectrum.finite_setOfPred_valuation_ne_one hxK).subset fun 𝔮 h𝔮 => ?_
    rw [Set.mem_ofPred_eq, valuation_eq_exp_neg_ord 𝔮 hxK, ne_eq, WithZero.exp_eq_one]
    have hpos : 0 < ord 𝔮 (x : K) := h𝔮.2
    omega
  obtain ⟨T, hT_def⟩ : ∃ T : Finset (HeightOneSpectrum (𝓞 K)), T = hsupp_fin.toFinset := ⟨_, rfl⟩
  obtain ⟨J, hJ_def⟩ : ∃ J : Ideal (𝓞 K),
      J = ∏ 𝔮 ∈ T, 𝔮.asIdeal ^ (ord 𝔮 (x : K)).toNat := ⟨_, rfl⟩
  have hJ_ne : J ≠ ⊥ := by
    rw [hJ_def]
    exact Finset.prod_ne_zero_iff.mpr fun 𝔮 _ => pow_ne_zero _ 𝔮.ne_bot
  obtain ⟨y, hy_ne, hy_span⟩ := exists_span_singleton_eq_pow_card_classGroup hJ_ne
  rw [← hh_def] at hy_span
  have hy_notMem : y ∉ 𝔭₀.asIdeal := by
    intro hy_mem
    have hdvd : 𝔭₀.asIdeal ∣ J ^ h_K := by rw [← hy_span, Ideal.dvd_span_singleton]; exact hy_mem
    have hdvdJ : 𝔭₀.asIdeal ∣ J := 𝔭₀.prime.dvd_of_dvd_pow hdvd
    rw [hJ_def] at hdvdJ
    obtain ⟨𝔮, h𝔮T, hdvdq⟩ := Prime.exists_mem_finset_dvd 𝔭₀.prime hdvdJ
    have heq : 𝔮.asIdeal = 𝔭₀.asIdeal :=
      𝔮.isMaximal.eq_of_le 𝔭₀.isPrime.ne_top (Ideal.le_of_dvd (𝔭₀.prime.dvd_of_dvd_pow hdvdq))
    rw [hT_def] at h𝔮T
    exact (hsupp_fin.mem_toFinset.mp h𝔮T).1 (HeightOneSpectrum.ext heq ▸ h𝔭₀)
  have hx_dvd_y : x ∣ algebraMap (𝓞 K) (S.integer K) y := by
    have hyS_ne : algebraMap (𝓞 K) (S.integer K) y ≠ 0 := fun h0 =>
      hy_ne (RingOfIntegers.coe_eq_zero_iff.mp (congrArg Subtype.val h0))
    rw [dvd_sInteger_iff_ord_le hx hyS_ne]
    intro 𝔮 h𝔮
    change ord 𝔮 (x : K) ≤ ord 𝔮 (y : K)
    by_cases hpos : 0 < ord 𝔮 (x : K)
    · have h𝔮T : 𝔮 ∈ T := by rw [hT_def]; exact hsupp_fin.mem_toFinset.mpr ⟨h𝔮, hpos⟩
      have hdvdJ : 𝔮.asIdeal ^ (ord 𝔮 (x : K)).toNat ∣ J := by
        rw [hJ_def]
        exact Finset.dvd_prod_of_mem
          (fun r : HeightOneSpectrum (𝓞 K) => r.asIdeal ^ (ord r (x : K)).toNat) h𝔮T
      have hdvd_y : 𝔮.asIdeal ^ (ord 𝔮 (x : K)).toNat ∣ Ideal.span {y} := by
        rw [hy_span]
        exact hdvdJ.trans (dvd_pow_self J hh_pos.ne')
      have hfm : FiniteMultiplicity 𝔮.asIdeal (Ideal.span {y}) :=
        FiniteMultiplicity.of_prime_left 𝔮.prime (Ideal.span_singleton_eq_bot.not.mpr hy_ne)
      have hle_mult := hfm.le_multiplicity_of_pow_dvd hdvd_y
      rw [ord_coe_ringOfIntegers_eq_multiplicity 𝔮 hy_ne]; omega
    · have h0 := ord_nonneg_of_mem_ringOfIntegers 𝔮 hy_ne; omega
  have hcoprime : Ideal.span {ε₀} ⊔ Ideal.span {y} = ⊤ := by
    by_contra hntop
    obtain ⟨𝔪, h𝔪_max, hle⟩ := Ideal.exists_le_maximal _ hntop
    have hε_mem : ε₀ ∈ 𝔪 := hle (Ideal.mem_sup_left (Ideal.mem_span_singleton_self ε₀))
    have h𝔪_ne : 𝔪 ≠ ⊥ := fun h0 => hε₀_ne (Ideal.mem_bot.mp (h0 ▸ hε_mem))
    have hdvd_pow : 𝔪 ∣ 𝔭₀.asIdeal ^ h_K := by
      rw [← hε₀_span, Ideal.dvd_iff_le]; exact le_trans le_sup_left hle
    have h𝔪_prime : Prime 𝔪 := Ideal.prime_of_isPrime h𝔪_ne h𝔪_max.isPrime
    have heq : 𝔭₀.asIdeal = 𝔪 :=
      𝔭₀.isMaximal.eq_of_le h𝔪_max.ne_top (Ideal.le_of_dvd (h𝔪_prime.dvd_of_dvd_pow hdvd_pow))
    exact hy_notMem (heq.symm ▸ hle (Ideal.mem_sup_right (Ideal.mem_span_singleton_self y)))
  let π := Ideal.Quotient.mk (Ideal.span {y})
  have hunit_mod : IsUnit (π ε₀) := by
    have h1 : (1 : 𝓞 K) ∈ Ideal.span {ε₀} ⊔ Ideal.span {y} := hcoprime ▸ Submodule.mem_top
    obtain ⟨a, ha, b, hb, hab⟩ := Submodule.mem_sup.mp h1
    obtain ⟨r, rfl⟩ := Ideal.mem_span_singleton.mp ha
    have hb0 : π b = 0 := Ideal.Quotient.eq_zero_iff_mem.mpr hb
    refine IsUnit.of_mul_eq_one (π r) ?_
    calc π ε₀ * π r = π (ε₀ * r) + π b := by rw [← map_mul, hb0, add_zero]
      _ = π 1 := by rw [← map_add, hab]
      _ = 1 := map_one π
  have hfin_quot : Finite (𝓞 K ⧸ Ideal.span {y}) :=
    Ring.HasFiniteQuotients.finiteQuotient (Ideal.span_singleton_eq_bot.not.mpr hy_ne)
  let _ : Fintype (𝓞 K ⧸ Ideal.span {y})ˣ := Fintype.ofFinite _
  let N := Fintype.card (𝓞 K ⧸ Ideal.span {y})ˣ
  have hN_pos : 0 < N := Fintype.card_pos
  have hy_dvd : y ∣ ε₀ ^ N - 1 := by
    rw [← Ideal.mem_span_singleton, ← Ideal.Quotient.eq_zero_iff_mem, map_sub, map_pow, map_one,
      sub_eq_zero]
    exact congrArg Units.val (pow_card_eq_one : hunit_mod.unit ^ N = 1)
  refine ⟨u₀ ^ N, ?_, ?_⟩
  · intro hfin
    obtain ⟨m, hm_pos, hm_eq⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
    have hpow1 : (ε₀ : K) ^ (N * m) = 1 := by
      have hK_val : ((((u₀ ^ N) ^ m : (S.integer K)ˣ) : S.integer K) : K) = 1 :=
        congrArg (fun z : (S.integer K)ˣ => ((z : S.integer K) : K)) hm_eq
      simpa [Units.val_pow_eq_pow_val, hu₀_coe, ← pow_mul] using hK_val
    have hord0 : ord 𝔭₀ ((ε₀ : K) ^ (N * m)) = 0 := by rw [hpow1, ord_one]
    rw [ord_pow 𝔭₀ (RingOfIntegers.coe_ne_zero_iff.mpr hε₀_ne) (N * m),
      ord_of_span_eq_pow_self 𝔭₀ hε₀_ne hε₀_span] at hord0
    have hpos_prod : 0 < ((N * m : ℕ) : ℤ) * (h_K : ℤ) :=
      mul_pos (Nat.cast_pos.mpr (Nat.mul_pos hN_pos hm_pos)) (Nat.cast_pos.mpr hh_pos)
    linarith
  · have hmap_eq : ((u₀ ^ N : (S.integer K)ˣ) : S.integer K) - 1 =
        algebraMap (𝓞 K) (S.integer K) (ε₀ ^ N - 1) := by
      ext; simp [Units.val_pow_eq_pow_val, hu₀_coe]
    rw [hmap_eq]
    exact hx_dvd_y.trans (map_dvd (algebraMap (𝓞 K) (S.integer K)) hy_dvd)

/-! ### Torsion subgroup of `(S.integer K)ˣ` -/

private theorem exists_torsion_eq_of_isOfFinOrder {S : Set (HeightOneSpectrum (𝓞 K))}
    {u : (S.integer K)ˣ} (hfin : IsOfFinOrder u) :
    ∃ w : NumberField.Units.torsion K,
      ((u : S.integer K) : K) = algebraMap (𝓞 K) K ((w : (𝓞 K)ˣ) : 𝓞 K) := by
  obtain ⟨n, hn_pos, hn_eq⟩ := isOfFinOrder_iff_pow_eq_one.mp hfin
  have hu_ne : ((u : S.integer K) : K) ≠ 0 := Subtype.coe_ne_coe.mpr u.ne_zero
  have hpowK : ((u : S.integer K) : K) ^ n = 1 := by
    have := congrArg (fun v : (S.integer K)ˣ => ((v : S.integer K) : K)) hn_eq
    simpa [Units.val_pow_eq_pow_val] using this
  have hu_empty : Units.mk0 ((u : S.integer K) : K) hu_ne ∈
      (∅ : Set (HeightOneSpectrum (𝓞 K))).unit K := by
    rw [mem_sUnit_iff_ord_eq_zero]
    intro 𝔭 _
    have hord_pow : ord 𝔭 (((u : S.integer K) : K) ^ n) = 0 := by rw [hpowK, ord_one]
    rw [ord_pow 𝔭 hu_ne n] at hord_pow
    exact (mul_eq_zero.mp hord_pow).resolve_left (Nat.cast_ne_zero.mpr hn_pos.ne')
  obtain ⟨w, hw⟩ := (Set.mem_unit_empty_iff K).mp hu_empty
  have hw_pow : w ^ n = 1 := by
    ext
    simpa [Units.val_pow_eq_pow_val, ← RingOfIntegers.coe_eq_algebraMap, hw] using hpowK
  have hw_tors : w ∈ NumberField.Units.torsion K := by
    rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨n, hn_pos, hw_pow⟩
  exact ⟨⟨w, hw_tors⟩, hw.symm⟩

/-- An `S`-unit of a number field has finite multiplicative order if and only if its
`torsionOrder K` power equals `1`. -/
theorem isOfFinOrder_sUnit_iff_pow_torsionOrder_eq_one {S : Set (HeightOneSpectrum (𝓞 K))}
    (u : (S.integer K)ˣ) :
    IsOfFinOrder u ↔ u ^ NumberField.Units.torsionOrder K = 1 := by
  constructor
  · intro hfin
    obtain ⟨w, hw⟩ := exists_torsion_eq_of_isOfFinOrder hfin
    have hw_eq1 : (w : (𝓞 K)ˣ) ^ NumberField.Units.torsionOrder K = 1 :=
      NumberField.Units.pow_torsionOrder_eq_one K w.property
    ext
    change (((u : S.integer K) : K) ^ NumberField.Units.torsionOrder K) = 1
    have hwK : (algebraMap (𝓞 K) K ((w : (𝓞 K)ˣ) : 𝓞 K)) ^
        NumberField.Units.torsionOrder K = 1 := by
      simpa [Units.val_pow_eq_pow_val] using
        congrArg (fun z : (𝓞 K)ˣ => algebraMap (𝓞 K) K (z : 𝓞 K)) hw_eq1
    simpa [hw] using hwK
  · intro hpow
    exact isOfFinOrder_iff_pow_eq_one.mpr
      ⟨NumberField.Units.torsionOrder K, NumberField.Units.torsionOrder_pos K, hpow⟩

/-- An `S`-unit `u` has infinite order if and only if
`(u : S.integer K) ^ (torsionOrder K) - 1 ≠ 0`. -/
theorem not_isOfFinOrder_sUnit_iff {S : Set (HeightOneSpectrum (𝓞 K))} (u : (S.integer K)ˣ) :
    ¬ IsOfFinOrder u ↔ (u : S.integer K) ^ NumberField.Units.torsionOrder K - 1 ≠ 0 := by
  rw [isOfFinOrder_sUnit_iff_pow_torsionOrder_eq_one, not_iff_not, sub_eq_zero, Units.ext_iff]
  simp [Units.val_pow_eq_pow_val]

/-- The set of torsion elements of `(S.integer K)ˣ` is finite. -/
theorem finite_setOf_isOfFinOrder_sUnit (S : Set (HeightOneSpectrum (𝓞 K))) :
    {u : (S.integer K)ˣ | IsOfFinOrder u}.Finite := by
  have hinj : Function.Injective (fun u : (S.integer K)ˣ => ((u : S.integer K) : K)) :=
    fun _ _ h => Units.ext (Subtype.ext h)
  refine Set.Finite.of_finite_image ?_ hinj.injOn
  refine (Set.finite_range (fun w : NumberField.Units.torsion K =>
    algebraMap (𝓞 K) K ((w : (𝓞 K)ˣ) : 𝓞 K))).subset ?_
  rintro _ ⟨u, hu, rfl⟩
  obtain ⟨w, hw⟩ := exists_torsion_eq_of_isOfFinOrder hu
  exact ⟨w, hw.symm⟩

/-! ### Bounded-pole clearing of denominators -/

/-- The explicit constant `C = √(∏_{𝔭 ∈ S} q_𝔭 ^ (-h_K))` controlling the archimedean lower bound
in the bounded-pole clearing lemma for `S`-integers. -/
@[expose] noncomputable def keyLemmaConst {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS : S.Finite) : ℝ :=
  Real.sqrt (∏ 𝔭 ∈ hS.toFinset,
    (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-(Fintype.card (ClassGroup (𝓞 K)) : ℤ)))

theorem keyLemmaConst_def {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    keyLemmaConst hS =
      Real.sqrt (∏ 𝔭 ∈ hS.toFinset,
        (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-(Fintype.card (ClassGroup (𝓞 K)) : ℤ))) := rfl

/-- `(keyLemmaConst hS) ^ 2 = ∏_{𝔭 ∈ S} q_𝔭 ^ (-h_K)`. -/
theorem keyLemmaConst_sq {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    (keyLemmaConst hS) ^ 2 =
      ∏ 𝔭 ∈ hS.toFinset,
        (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-(Fintype.card (ClassGroup (𝓞 K)) : ℤ)) := by
  rw [keyLemmaConst_def, Real.sq_sqrt]
  exact Finset.prod_nonneg fun 𝔭 _ => zpow_nonneg (Nat.cast_nonneg _) _

/-- `0 < keyLemmaConst hS`. -/
theorem keyLemmaConst_pos {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite) :
    0 < keyLemmaConst hS := by
  rw [keyLemmaConst_def, Real.sqrt_pos]
  exact Finset.prod_pos fun 𝔭 _ =>
    zpow_pos (zero_lt_one.trans (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭)) _

/-- When `S` is nonempty, `keyLemmaConst hS < 1`. -/
theorem keyLemmaConst_lt_one {S : Set (HeightOneSpectrum (𝓞 K))} (hS : S.Finite)
    (hS_ne : S.Nonempty) : keyLemmaConst hS < 1 := by
  rw [keyLemmaConst_def, Real.sqrt_lt' zero_lt_one, one_pow]
  have hlt : ∏ 𝔭 ∈ hS.toFinset,
      (Ideal.absNorm 𝔭.asIdeal : ℝ) ^ (-(Fintype.card (ClassGroup (𝓞 K)) : ℤ)) <
      ∏ _𝔭 ∈ hS.toFinset, (1 : ℝ) := by
    refine Finset.prod_lt_prod_of_nonempty₀ (fun 𝔭 _ => ?_) (fun 𝔭 _ => ?_)
      (hS.toFinset_nonempty.mpr hS_ne)
    · exact zpow_pos
        (zero_lt_one.trans (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭)) _
    · exact zpow_lt_one_of_neg₀ (mod_cast NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭)
        (neg_lt_zero.mpr (Nat.cast_pos.mpr Fintype.card_pos))
  rwa [Finset.prod_const_one] at hlt

/-- Any nonzero `S`-integer `a` on an imaginary quadratic field satisfying `ord 𝔭 a > -h_K` for all
`𝔭 ∈ S` (with `S` nonempty) has archimedean modulus strictly greater than `keyLemmaConst hS_fin`. -/
theorem archAbs_gt_keyLemmaConst [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite) (hS_ne : S.Nonempty)
    {a : K} (ha_mem : a ∈ S.integer K) (ha : a ≠ 0)
    (hm : ∀ 𝔭 ∈ S, -(Fintype.card (ClassGroup (𝓞 K)) : ℤ) < ord 𝔭 a) :
    keyLemmaConst hS_fin < archAbs a := by
  have hsq : (keyLemmaConst hS_fin) ^ 2 < (archAbs a) ^ 2 := by
    rw [keyLemmaConst_sq]
    exact archAbs_sq_gt_prod_of_mem_sInteger hK hS_fin hS_ne ha_mem ha hm
  exact lt_of_pow_lt_pow_left₀ 2 (archAbs_nonneg a) hsq

/-- Any nonzero `S`-integer `a` on an imaginary quadratic field satisfying `ord 𝔭 a ≥ -k * h_K` for
all `𝔭 ∈ S` satisfies `(keyLemmaConst hS_fin) ^ k ≤ archAbs a`. -/
theorem keyLemmaConst_pow_le_archAbs_of_mem_sInteger [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite)
    (k : ℕ) {a : K} (ha_mem : a ∈ S.integer K) (ha : a ≠ 0)
    (hm : ∀ 𝔭 ∈ S, -(k * Fintype.card (ClassGroup (𝓞 K)) : ℤ) ≤ ord 𝔭 a) :
    (keyLemmaConst hS_fin) ^ k ≤ archAbs a := by
  have hsq : ((keyLemmaConst hS_fin) ^ k) ^ 2 ≤ (archAbs a) ^ 2 := by
    rw [← pow_mul, mul_comm k 2, pow_mul, keyLemmaConst_sq, ← Finset.prod_pow]
    have hprod_eq :
        (∏ x ∈ hS_fin.toFinset,
          ((Ideal.absNorm x.asIdeal : ℝ) ^ (-(Fintype.card (ClassGroup (𝓞 K)) : ℤ))) ^ k) =
        ∏ x ∈ hS_fin.toFinset,
          (Ideal.absNorm x.asIdeal : ℝ) ^ (-(k * Fintype.card (ClassGroup (𝓞 K)) : ℤ)) := by
      refine Finset.prod_congr rfl fun 𝔭 _ => ?_
      rw [← zpow_natCast, ← zpow_mul]
      congr 1; ring
    rw [hprod_eq]
    exact archAbs_sq_ge_prod_of_mem_sInteger hK hS_fin ha_mem ha hm
  exact le_of_pow_le_pow_left₀ (by decide : 2 ≠ 0) (archAbs_nonneg a) hsq

/-- Predicate characterizing a bounded-pole fractional representation `x = a / b` of a nonzero
`S`-integer `x` with `a : S.integer K` and `b : 𝓞 K`:
1. `a` and `b` are nonzero;
2. `b * x = a` in `S.integer K` (equivalently `(x : K) = (a : K) / (b : K)`);
3. `b` maps to a unit of `S.integer K` (its prime factors all lie in `S`);
4. `-(h_K : ℤ) < ord 𝔭 a` for every `𝔭 ∈ S`;
5. `keyLemmaConst hS_fin < archAbs a`;
6. for every `𝔭 ∈ S`, `0 < ord 𝔭 a → ord 𝔭 b = 0` and `0 ≤ ord 𝔭 x → ord 𝔭 b = 0`. -/
structure IsKeyLemmaRepr {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite)
    (x a : S.integer K) (b : 𝓞 K) : Prop where
  num_ne_zero : (a : K) ≠ 0
  den_ne_zero : b ≠ 0
  mul_eq : algebraMap (𝓞 K) (S.integer K) b * x = a
  isUnit_den : IsUnit (algebraMap (𝓞 K) (S.integer K) b)
  ord_num_gt : ∀ 𝔭 ∈ S, -(Fintype.card (ClassGroup (𝓞 K)) : ℤ) < ord 𝔭 (a : K)
  archAbs_num_gt : keyLemmaConst hS_fin < archAbs (a : K)
  ord_den_eq_zero_of_ord_num_pos : ∀ 𝔭 ∈ S, 0 < ord 𝔭 (a : K) → ord 𝔭 (b : K) = 0
  ord_den_eq_zero_of_ord_nonneg : ∀ 𝔭 ∈ S, 0 ≤ ord 𝔭 (x : K) → ord 𝔭 (b : K) = 0

namespace IsKeyLemmaRepr

/-- In `IsKeyLemmaRepr hS_fin x a b`, `(b : K) ≠ 0`. -/
theorem coe_den_ne_zero {S : Set (HeightOneSpectrum (𝓞 K))} {hS_fin : S.Finite}
    {x a : S.integer K} {b : 𝓞 K} (h : IsKeyLemmaRepr hS_fin x a b) : (b : K) ≠ 0 :=
  RingOfIntegers.coe_ne_zero_iff.mpr h.den_ne_zero

/-- In `IsKeyLemmaRepr hS_fin x a b`, `(x : K) = (a : K) / (b : K)`. -/
theorem eq_div {S : Set (HeightOneSpectrum (𝓞 K))} {hS_fin : S.Finite}
    {x a : S.integer K} {b : 𝓞 K} (h : IsKeyLemmaRepr hS_fin x a b) :
    (x : K) = (a : K) / (b : K) := by
  have hmul : (b : K) * (x : K) = (a : K) := congrArg Subtype.val h.mul_eq
  rw [← hmul, mul_div_cancel_left₀ _ h.coe_den_ne_zero]

/-- In `IsKeyLemmaRepr hS_fin x a b`, `ord 𝔭 x = ord 𝔭 a - ord 𝔭 b` at every prime `𝔭`. -/
theorem ord_eq_sub {S : Set (HeightOneSpectrum (𝓞 K))} {hS_fin : S.Finite}
    {x a : S.integer K} {b : 𝓞 K} (h : IsKeyLemmaRepr hS_fin x a b)
    (𝔭 : HeightOneSpectrum (𝓞 K)) :
    ord 𝔭 (x : K) = ord 𝔭 (a : K) - ord 𝔭 (b : K) := by
  rw [h.eq_div, ord_div 𝔭 h.num_ne_zero h.coe_den_ne_zero]

/-- In `IsKeyLemmaRepr hS_fin x a b`, if `0 < ord 𝔭 b` for `𝔭 ∈ S`, then `ord 𝔭 a ≤ 0`. -/
theorem ord_num_nonpos_of_ord_den_pos {S : Set (HeightOneSpectrum (𝓞 K))} {hS_fin : S.Finite}
    {x a : S.integer K} {b : 𝓞 K} (h : IsKeyLemmaRepr hS_fin x a b)
    {𝔭 : HeightOneSpectrum (𝓞 K)} (h𝔭 : 𝔭 ∈ S) (hb : 0 < ord 𝔭 (b : K)) :
    ord 𝔭 (a : K) ≤ 0 := by
  by_contra hpos
  push Not at hpos
  have := h.ord_den_eq_zero_of_ord_num_pos 𝔭 h𝔭 hpos
  omega

end IsKeyLemmaRepr

/-- **Bounded-pole denominator clearing**: for an imaginary quadratic field `K`, a finite nonempty
set `S` of height-one primes of `𝓞 K`, and any nonzero `x : S.integer K`, there exist
`a : S.integer K` and `b : 𝓞 K` satisfying `IsKeyLemmaRepr hS_fin x a b`. -/
theorem exists_isKeyLemmaRepr [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite) (hS_ne : S.Nonempty)
    {x : S.integer K} (hx : x ≠ 0) :
    ∃ (a : S.integer K) (b : 𝓞 K), IsKeyLemmaRepr hS_fin x a b := by
  classical
  have hxK : (x : K) ≠ 0 := Subtype.coe_ne_coe.mpr hx
  let h_K := Fintype.card (ClassGroup (𝓞 K))
  have hh_pos : 0 < h_K := Fintype.card_pos
  have hlocal : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), ∃ (β : ℕ) (g : 𝓞 K),
      g ≠ 0 ∧ Ideal.span {g} = 𝔭.asIdeal ^ β ∧
      (0 ≤ ord 𝔭 (x : K) → β = 0) ∧
      (ord 𝔭 (x : K) < 0 → (β : ℤ) ≤ -ord 𝔭 (x : K)) ∧
      -(h_K : ℤ) < ord 𝔭 (x : K) + (β : ℤ) := by
    intro 𝔭
    by_cases hneg : ord 𝔭 (x : K) < 0
    · let B : Set ℕ := {β : ℕ | (β : ℤ) ≤ -ord 𝔭 (x : K) ∧ (𝔭.asIdeal ^ β).IsPrincipal}
      have hB_ne : B.Nonempty := ⟨0, ⟨by simp; omega, ⟨⟨1, by simp⟩⟩⟩⟩
      have hB_bdd : BddAbove B := ⟨(-ord 𝔭 (x : K)).toNat, fun β hβ => by have := hβ.1; omega⟩
      let β := sSup B
      have hβ_mem : β ∈ B := Nat.sSup_mem hB_ne hB_bdd
      obtain ⟨⟨g, hg⟩⟩ := hβ_mem.2
      rw [Ideal.submodule_span_eq] at hg
      have hg_ne : g ≠ 0 := by
        rintro rfl
        rw [Ideal.span_singleton_zero] at hg
        exact pow_ne_zero β 𝔭.ne_bot hg
      have hgt : -(h_K : ℤ) < ord 𝔭 (x : K) + (β : ℤ) := by
        by_contra hle
        push Not at hle
        have hmem_add : β + h_K ∈ B := by
          refine ⟨by push_cast; omega, ?_⟩
          rw [pow_add]
          obtain ⟨g₂, _, hg₂⟩ := exists_span_singleton_eq_pow_card_classGroup 𝔭.ne_bot
          rw [hg, ← hg₂, Ideal.span_singleton_mul_span_singleton]
          exact ⟨⟨g * g₂, rfl⟩⟩
        have hle_sup : β + h_K ≤ β := le_csSup hB_bdd hmem_add
        omega
      exact ⟨β, g, hg_ne, hg.symm, fun _ => by omega, fun _ => hβ_mem.1, hgt⟩
    · exact ⟨0, 1, one_ne_zero, by simp, fun _ => rfl, fun hlt => (hneg hlt).elim, by omega⟩
  choose β g hg_ne hg_span hβ_zero hβ_le hβ_gt using hlocal
  let b : 𝓞 K := ∏ 𝔭 ∈ hS_fin.toFinset, g 𝔭
  have hb_ne : b ≠ 0 := Finset.prod_ne_zero_iff.mpr fun 𝔭 _ => hg_ne 𝔭
  have hbK_ne : (b : K) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hb_ne
  have hord_b_mem : ∀ 𝔭 ∈ S, ord 𝔭 (b : K) = (β 𝔭 : ℤ) := by
    intro 𝔭 h𝔭
    have hcast : (b : K) = ∏ 𝔮 ∈ hS_fin.toFinset, (g 𝔮 : K) := by simp [b]
    rw [hcast, ord_finset_prod 𝔭 hS_fin.toFinset (fun 𝔮 => (g 𝔮 : K))
      (fun 𝔮 _ => RingOfIntegers.coe_ne_zero_iff.mpr (hg_ne 𝔮)),
      Finset.sum_eq_single 𝔭]
    · exact ord_of_span_eq_pow_self 𝔭 (hg_ne 𝔭) (hg_span 𝔭)
    · intro 𝔮 _ hne
      exact ord_of_span_eq_pow_of_ne hne.symm (hg_ne 𝔮) (hg_span 𝔮)
    · intro hnot; exact (hnot (hS_fin.mem_toFinset.mpr h𝔭)).elim
  have hord_b_notMem : ∀ 𝔮 ∉ S, ord 𝔮 (b : K) = 0 := by
    intro 𝔮 h𝔮
    have hcast : (b : K) = ∏ 𝔭 ∈ hS_fin.toFinset, (g 𝔭 : K) := by simp [b]
    rw [hcast, ord_finset_prod 𝔮 hS_fin.toFinset (fun 𝔭 => (g 𝔭 : K))
      (fun 𝔭 _ => RingOfIntegers.coe_ne_zero_iff.mpr (hg_ne 𝔭))]
    refine Finset.sum_eq_zero fun 𝔭 h𝔭 => ?_
    have hne : 𝔮 ≠ 𝔭 := fun heq => h𝔮 (heq ▸ hS_fin.mem_toFinset.mp h𝔭)
    exact ord_of_span_eq_pow_of_ne hne (hg_ne 𝔭) (hg_span 𝔭)
  let a : S.integer K := algebraMap (𝓞 K) (S.integer K) b * x
  have haK_eq : (a : K) = (b : K) * (x : K) := rfl
  have haK_ne : (a : K) ≠ 0 := mul_ne_zero hbK_ne hxK
  have hord_a_gt : ∀ 𝔭 ∈ S, -(h_K : ℤ) < ord 𝔭 (a : K) := by
    intro 𝔭 h𝔭
    rw [haK_eq, ord_mul 𝔭 hbK_ne hxK, hord_b_mem 𝔭 h𝔭]
    have := hβ_gt 𝔭; omega
  refine ⟨a, b, {
    num_ne_zero := haK_ne
    den_ne_zero := hb_ne
    mul_eq := rfl
    isUnit_den := (isUnit_sInteger_iff_ord_eq_zero S _).mpr ⟨hbK_ne, hord_b_notMem⟩
    ord_num_gt := hord_a_gt
    archAbs_num_gt := archAbs_gt_keyLemmaConst hK hS_fin hS_ne a.property haK_ne hord_a_gt
    ord_den_eq_zero_of_ord_num_pos := by
      intro 𝔭 h𝔭 ha_pos
      rw [hord_b_mem 𝔭 h𝔭]
      by_cases hx_nn : 0 ≤ ord 𝔭 (x : K)
      · simp [hβ_zero 𝔭 hx_nn]
      · push Not at hx_nn
        have hle := hβ_le 𝔭 hx_nn
        rw [haK_eq, ord_mul 𝔭 hbK_ne hxK, hord_b_mem 𝔭 h𝔭] at ha_pos; omega
    ord_den_eq_zero_of_ord_nonneg := by
      intro 𝔭 h𝔭 hx_nn
      rw [hord_b_mem 𝔭 h𝔭, hβ_zero 𝔭 hx_nn, Nat.cast_zero]
  }⟩

/-- Unbundled form of `exists_isKeyLemmaRepr` with the constant `C = keyLemmaConst hS_fin`
satisfying `0 < C < 1`. -/
theorem exists_keyLemma_repr [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite) (hS_ne : S.Nonempty) :
    ∃ C : ℝ, 0 < C ∧ C < 1 ∧
      ∀ x : S.integer K, x ≠ 0 →
        ∃ (a : S.integer K) (b : 𝓞 K),
          (a : K) ≠ 0 ∧ b ≠ 0 ∧ (x : K) = (a : K) / (b : K) ∧
          IsUnit (algebraMap (𝓞 K) (S.integer K) b) ∧
          (∀ 𝔭 ∈ S, -(Fintype.card (ClassGroup (𝓞 K)) : ℤ) < ord 𝔭 (a : K)) ∧
          C < archAbs (a : K) ∧
          (∀ 𝔭 ∈ S, 0 < ord 𝔭 (a : K) → ord 𝔭 (b : K) = 0) ∧
          (∀ 𝔭 ∈ S, 0 ≤ ord 𝔭 (x : K) → ord 𝔭 (b : K) = 0) := by
  refine ⟨keyLemmaConst hS_fin, keyLemmaConst_pos hS_fin, keyLemmaConst_lt_one hS_fin hS_ne, ?_⟩
  intro x hx
  obtain ⟨a, b, hab⟩ := exists_isKeyLemmaRepr hK hS_fin hS_ne hx
  exact ⟨a, b, hab.num_ne_zero, hab.den_ne_zero, hab.eq_div, hab.isUnit_den, hab.ord_num_gt,
    hab.archAbs_num_gt, hab.ord_den_eq_zero_of_ord_num_pos, hab.ord_den_eq_zero_of_ord_nonneg⟩

/-! ### Rational primes avoiding `S` and archimedean height domination -/

/-- Given any finite set `S` of height-one primes of `𝓞 K` and any real bound `B`, there exists a
rational prime `q` with `B < q` and `ord 𝔭 (q : K) = 0` for every `𝔭 ∈ S`. -/
theorem exists_prime_gt_and_ord_eq_zero {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite)
    (B : ℝ) : ∃ q : ℕ, Nat.Prime q ∧ B < (q : ℝ) ∧ ∀ 𝔭 ∈ S, ord 𝔭 (q : K) = 0 := by
  have hsubsingle : ∀ 𝔭 : HeightOneSpectrum (𝓞 K),
      {q : ℕ | Nat.Prime q ∧ (q : 𝓞 K) ∈ 𝔭.asIdeal}.Subsingleton := by
    intro 𝔭 q₁ hq₁ q₂ hq₂
    by_contra hne
    have hcop : Nat.Coprime q₁ q₂ := (Nat.coprime_primes hq₁.1 hq₂.1).mpr hne
    have hbez := Nat.gcd_eq_gcd_ab q₁ q₂
    rw [hcop] at hbez
    have h1 : (1 : 𝓞 K) ∈ 𝔭.asIdeal := by
      have hcast : ((1 : ℤ) : 𝓞 K) =
          (q₁ : 𝓞 K) * (Nat.gcdA q₁ q₂ : 𝓞 K) + (q₂ : 𝓞 K) * (Nat.gcdB q₁ q₂ : 𝓞 K) := by
        exact_mod_cast hbez
      rw [Int.cast_one] at hcast
      rw [hcast]
      exact 𝔭.asIdeal.add_mem (𝔭.asIdeal.mul_mem_right _ hq₁.2) (𝔭.asIdeal.mul_mem_right _ hq₂.2)
    exact 𝔭.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)
  have hbad_fin : {q : ℕ | Nat.Prime q ∧ ∃ 𝔭 ∈ S, (q : 𝓞 K) ∈ 𝔭.asIdeal}.Finite := by
    have heq : {q : ℕ | Nat.Prime q ∧ ∃ 𝔭 ∈ S, (q : 𝓞 K) ∈ 𝔭.asIdeal} =
        ⋃ 𝔭 ∈ S, {q : ℕ | Nat.Prime q ∧ (q : 𝓞 K) ∈ 𝔭.asIdeal} := by ext q; simp
    rw [heq]; exact hS_fin.biUnion fun 𝔭 _ => (hsubsingle 𝔭).finite
  obtain ⟨N₀, hN₀⟩ := hbad_fin.bddAbove
  let M : ℕ := max (Nat.floor B + 1) (N₀ + 1)
  obtain ⟨q, hMq, hq_prime⟩ := Nat.exists_infinite_primes M
  refine ⟨q, hq_prime, ?_, ?_⟩
  · have hfloor : B < (Nat.floor B : ℝ) + 1 := Nat.lt_floor_add_one B
    have hle : (Nat.floor B + 1 : ℕ) ≤ q := (le_max_left (Nat.floor B + 1) (N₀ + 1)).trans hMq
    have hleR : (Nat.floor B : ℝ) + 1 ≤ (q : ℝ) := by exact_mod_cast hle
    linarith
  · intro 𝔭 h𝔭
    rw [ord_natCast_eq_zero_iff 𝔭 hq_prime]
    intro hmem
    have hq_le : q ≤ N₀ := hN₀ ⟨hq_prime, 𝔭, h𝔭, hmem⟩
    have hN_lt : N₀ + 1 ≤ q := (le_max_right (Nat.floor B + 1) (N₀ + 1)).trans hMq
    omega

private theorem sq_max_of_nonneg {x y : ℝ} (hx : 0 ≤ x) (hy : 0 ≤ y) :
    (max x y) ^ 2 = max (x ^ 2) (y ^ 2) := by
  rcases le_total x y with hxy | hyx
  · rw [max_eq_right hxy, max_eq_right (pow_le_pow_left₀ hx hxy 2)]
  · rw [max_eq_left hyx, max_eq_left (pow_le_pow_left₀ hy hyx 2)]

/-- Intermediate archimedean lower bound on an infinite-order `S`-unit `ε = u / v`: if a rational
prime `q > 4 * C⁻²` lying below no prime in `S` divides `(ε : S.integer K) - 1`, then
`2 / C < max (archAbs u) (archAbs v)`. -/
theorem two_div_keyLemmaConst_lt_max_archAbs [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite) (hS_ne : S.Nonempty)
    {q : ℕ} (hq_prime : Nat.Prime q) (hq_gt : 4 * (keyLemmaConst hS_fin)⁻¹ ^ 2 < (q : ℝ))
    (hq_not_S : ∀ 𝔭 ∈ S, ord 𝔭 (q : K) = 0)
    {ε : (S.integer K)ˣ} (hε_inf : ¬ IsOfFinOrder ε)
    (hdvd_q : (q : S.integer K) ∣ (ε : S.integer K) - 1)
    {u : S.integer K} {v : 𝓞 K} (h_uv : IsKeyLemmaRepr hS_fin (ε : S.integer K) u v) :
    2 / keyLemmaConst hS_fin < max (archAbs (u : K)) (archAbs (v : K)) := by
  let C := keyLemmaConst hS_fin
  have hC_pos : 0 < C := keyLemmaConst_pos hS_fin
  let vS : S.integer K := algebraMap (𝓞 K) (S.integer K) v
  have hε_sub_ne : (ε : S.integer K) - 1 ≠ 0 := by
    intro h0
    have hε1 : ε = 1 := Units.ext (sub_eq_zero.mp h0)
    exact hε_inf (hε1 ▸ IsOfFinOrder.one)
  have huv_eq : u - vS = vS * ((ε : S.integer K) - 1) := by
    calc u - vS = vS * (ε : S.integer K) - vS * 1 := by rw [h_uv.mul_eq, mul_one]
      _ = vS * ((ε : S.integer K) - 1) := (mul_sub vS _ _).symm
  have huv_ne : u - vS ≠ 0 := by
    rw [huv_eq]; exact mul_ne_zero (Subtype.coe_ne_coe.mp h_uv.coe_den_ne_zero) hε_sub_ne
  have huvK_ne : (u : K) - (v : K) ≠ 0 := Subtype.coe_ne_coe.mpr huv_ne
  obtain ⟨d₀, hd₀⟩ := hdvd_q
  let r : S.integer K := vS * d₀
  have hr_mul : u - vS = (q : S.integer K) * r := by rw [huv_eq, hd₀]; ring
  have hrK_ne : (r : K) ≠ 0 := Subtype.coe_ne_coe.mpr (right_ne_zero_of_mul (hr_mul ▸ huv_ne))
  have hqK_ne : (q : K) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
  have hrK_eq : (u : K) - (v : K) = (q : K) * (r : K) := congrArg Subtype.val hr_mul
  have hord_r : ∀ 𝔭 ∈ S, -(Fintype.card (ClassGroup (𝓞 K)) : ℤ) < ord 𝔭 (r : K) := by
    intro 𝔭 h𝔭
    have h1 : ord 𝔭 ((u : K) - (v : K)) = ord 𝔭 (q : K) + ord 𝔭 (r : K) := by
      rw [hrK_eq, ord_mul 𝔭 hqK_ne hrK_ne]
    rw [hq_not_S 𝔭 h𝔭, zero_add] at h1
    have hmin := ord_sub_ge_min 𝔭 h_uv.num_ne_zero h_uv.coe_den_ne_zero huvK_ne
    have hu_gt := h_uv.ord_num_gt 𝔭 h𝔭
    have hv_nn := ord_nonneg_of_mem_ringOfIntegers 𝔭 h_uv.den_ne_zero
    have hh_pos : 0 < (Fintype.card (ClassGroup (𝓞 K)) : ℤ) := Nat.cast_pos.mpr Fintype.card_pos
    omega
  have hr_abs : C < archAbs (r : K) :=
    archAbs_gt_keyLemmaConst hK hS_fin hS_ne r.property hrK_ne hord_r
  have huv_abs_eq : archAbs ((u : K) - (v : K)) = (q : ℝ) * archAbs (r : K) := by
    rw [hrK_eq, archAbs_mul hK, archAbs_natCast]
  have hq_pos : (0 : ℝ) < (q : ℝ) := Nat.cast_pos.mpr hq_prime.pos
  have h4divC : 4 / C < (q : ℝ) * archAbs (r : K) := by
    have h1 : 4 / C = 4 * C⁻¹ ^ 2 * C := by field_simp [hC_pos.ne']
    have h2 : 4 * C⁻¹ ^ 2 * C < (q : ℝ) * C := mul_lt_mul_of_pos_right hq_gt hC_pos
    have h3 : (q : ℝ) * C < (q : ℝ) * archAbs (r : K) := mul_lt_mul_of_pos_left hr_abs hq_pos
    linarith
  have htri : archAbs ((u : K) - (v : K)) ≤ 2 * max (archAbs (u : K)) (archAbs (v : K)) := by
    have hsub := archAbs_sub_le (u : K) (v : K)
    have hlu : archAbs (u : K) ≤ max (archAbs (u : K)) (archAbs (v : K)) := le_max_left _ _
    have hlv : archAbs (v : K) ≤ max (archAbs (u : K)) (archAbs (v : K)) := le_max_right _ _
    linarith
  have hhalf : 4 / C = 2 * (2 / C) := by ring
  change 2 / C < max (archAbs (u : K)) (archAbs (v : K))
  linarith

private theorem keyLemmaConst_mul_archAbs_add_int_lt [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS_fin : S.Finite) (hS_ne : S.Nonempty)
    {x : S.integer K} (hx : x ≠ 0) (hx_ord : ∀ 𝔭 ∈ S, ord 𝔭 (x : K) ≠ 0)
    {ε : (S.integer K)ˣ} (hε_inf : ¬ IsOfFinOrder ε) {η : ℤ} (hη : η = 1 ∨ η = -1)
    (hdvd : x + (η : S.integer K) ∣ (ε : S.integer K) - 1)
    {a u : S.integer K} {b v : 𝓞 K}
    (h_ab : IsKeyLemmaRepr hS_fin x a b)
    (h_uv : IsKeyLemmaRepr hS_fin (ε : S.integer K) u v) :
    keyLemmaConst hS_fin * archAbs ((a : K) + (η : K) * (b : K)) <
      archAbs ((u : K) - (v : K)) := by
  let bS : S.integer K := algebraMap (𝓞 K) (S.integer K) b
  let vS : S.integer K := algebraMap (𝓞 K) (S.integer K) v
  have hε_sub_ne : (ε : S.integer K) - 1 ≠ 0 := by
    intro h0
    have hε1 : ε = 1 := Units.ext (sub_eq_zero.mp h0)
    exact hε_inf (hε1 ▸ IsOfFinOrder.one)
  have huv_eq : u - vS = vS * ((ε : S.integer K) - 1) := by
    calc u - vS = vS * (ε : S.integer K) - vS * 1 := by rw [h_uv.mul_eq, mul_one]
      _ = vS * ((ε : S.integer K) - 1) := (mul_sub vS _ _).symm
  have huv_ne : u - vS ≠ 0 := by
    rw [huv_eq]; exact mul_ne_zero (Subtype.coe_ne_coe.mp h_uv.coe_den_ne_zero) hε_sub_ne
  have huvK_ne : (u : K) - (v : K) ≠ 0 := Subtype.coe_ne_coe.mpr huv_ne
  obtain ⟨d₀, hd₀⟩ := hdvd
  let bu : (S.integer K)ˣ := h_ab.isUnit_den.unit
  have hbu_coe : (bu : S.integer K) = bS := rfl
  have hb_inv_mul : ((bu⁻¹ : (S.integer K)ˣ) : S.integer K) * bS = 1 := by
    rw [← hbu_coe]; exact bu.inv_val
  let c : S.integer K := ((bu⁻¹ : (S.integer K)ˣ) : S.integer K) * vS * d₀
  have hc_mul : u - vS = (a + (η : S.integer K) * bS) * c := by
    have hbx : bS * (x + (η : S.integer K)) = a + (η : S.integer K) * bS := by
      calc bS * (x + (η : S.integer K)) = bS * x + bS * (η : S.integer K) := mul_add _ _ _
        _ = a + (η : S.integer K) * bS := by rw [h_ab.mul_eq, mul_comm bS]
    calc u - vS = (1 : S.integer K) * (vS * ((ε : S.integer K) - 1)) := by rw [one_mul, huv_eq]
      _ = (((bu⁻¹ : (S.integer K)ˣ) : S.integer K) * bS) *
            (vS * ((x + (η : S.integer K)) * d₀)) := by rw [hb_inv_mul, hd₀]
      _ = (bS * (x + (η : S.integer K))) * c := by simp [c]; ring
      _ = (a + (η : S.integer K) * bS) * c := by rw [hbx]
  have hab_ne : a + (η : S.integer K) * bS ≠ 0 := left_ne_zero_of_mul (hc_mul ▸ huv_ne)
  have hc_ne : c ≠ 0 := right_ne_zero_of_mul (hc_mul ▸ huv_ne)
  have habK_ne : (a : K) + (η : K) * (b : K) ≠ 0 := Subtype.coe_ne_coe.mpr hab_ne
  have hcK_ne : (c : K) ≠ 0 := Subtype.coe_ne_coe.mpr hc_ne
  have hcK_eq : (u : K) - (v : K) = ((a : K) + (η : K) * (b : K)) * (c : K) :=
    congrArg Subtype.val hc_mul
  have hη_ne : (η : K) ≠ 0 := by rcases hη with rfl | rfl <;> norm_num
  have hη_ord : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), ord 𝔭 (η : K) = 0 := fun 𝔭 => by
    rcases hη with rfl | rfl <;> simp
  have hxK_ne : (x : K) ≠ 0 := Subtype.coe_ne_coe.mpr hx
  have hbxK : (b : K) * (x : K) = (a : K) := congrArg Subtype.val h_ab.mul_eq
  have hord_c : ∀ 𝔭 ∈ S, -(Fintype.card (ClassGroup (𝓞 K)) : ℤ) < ord 𝔭 (c : K) := by
    intro 𝔭 h𝔭
    have hmul_ord : ord 𝔭 ((u : K) - (v : K)) =
        ord 𝔭 ((a : K) + (η : K) * (b : K)) + ord 𝔭 (c : K) := by
      rw [hcK_eq, ord_mul 𝔭 habK_ne hcK_ne]
    have huv_min := ord_sub_ge_min 𝔭 h_uv.num_ne_zero h_uv.coe_den_ne_zero huvK_ne
    have hu_gt := h_uv.ord_num_gt 𝔭 h𝔭
    have hv_nn := ord_nonneg_of_mem_ringOfIntegers 𝔭 h_uv.den_ne_zero
    have hh_pos : 0 < (Fintype.card (ClassGroup (𝓞 K)) : ℤ) := Nat.cast_pos.mpr Fintype.card_pos
    have hηb_ord : ord 𝔭 ((η : K) * (b : K)) = ord 𝔭 (b : K) := by
      rw [ord_mul 𝔭 hη_ne h_ab.coe_den_ne_zero, hη_ord 𝔭, zero_add]
    have hab_ord_ne : ord 𝔭 (a : K) ≠ ord 𝔭 ((η : K) * (b : K)) := by
      rw [hηb_ord, ← hbxK, ord_mul 𝔭 h_ab.coe_den_ne_zero hxK_ne]
      have hx0 := hx_ord 𝔭 h𝔭; omega
    have hab_eq_min := (ord_add_eq_min_of_ne 𝔭 h_ab.num_ne_zero
      (mul_ne_zero hη_ne h_ab.coe_den_ne_zero) hab_ord_ne).2
    rw [hηb_ord] at hab_eq_min
    have hab_nonpos : ord 𝔭 ((a : K) + (η : K) * (b : K)) ≤ 0 := by
      rw [hab_eq_min]
      by_cases ha_pos : 0 < ord 𝔭 (a : K)
      · have hb0 := h_ab.ord_den_eq_zero_of_ord_num_pos 𝔭 h𝔭 ha_pos; omega
      · omega
    omega
  have hc_abs : keyLemmaConst hS_fin < archAbs (c : K) :=
    archAbs_gt_keyLemmaConst hK hS_fin hS_ne c.property hcK_ne hord_c
  have hab_pos : 0 < archAbs ((a : K) + (η : K) * (b : K)) := (archAbs_pos_iff hK).mpr habK_ne
  calc keyLemmaConst hS_fin * archAbs ((a : K) + (η : K) * (b : K))
      < archAbs (c : K) * archAbs ((a : K) + (η : K) * (b : K)) :=
        mul_lt_mul_of_pos_right hc_abs hab_pos
    _ = archAbs ((a : K) + (η : K) * (b : K)) * archAbs (c : K) := mul_comm _ _
    _ = archAbs ((u : K) - (v : K)) := by rw [hcK_eq, archAbs_mul hK]

/-- **Archimedean height domination by congruent `S`-units**: let `K` be an imaginary quadratic
field, `S` a finite nonempty set of height-one primes of `𝓞 K`, and `q` a rational prime with
`4 * C⁻² < q` lying below no prime in `S`, where `C = keyLemmaConst hS_fin`. If `x` is a nonzero
`S`-integer with `ord 𝔭 x ≠ 0` for all `𝔭 ∈ S` and `ε` is an `S`-unit of infinite order such that
`x + 1 ∣ ε - 1`, `x - 1 ∣ ε - 1`, and `q ∣ ε - 1` in `S.integer K`, then for any bounded-pole
representations `x = a / b` and `ε = u / v` (`IsKeyLemmaRepr`),
`max (max (2 / C) (archAbs a)) (archAbs b) ≤ max ((archAbs u) ^ 2) ((archAbs v) ^ 2)`. -/
theorem max_le_max_sq_of_dvd_sub_one [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite) (hS_ne : S.Nonempty)
    {q : ℕ} (hq_prime : Nat.Prime q) (hq_gt : 4 * (keyLemmaConst hS_fin)⁻¹ ^ 2 < (q : ℝ))
    (hq_not_S : ∀ 𝔭 ∈ S, ord 𝔭 (q : K) = 0)
    {x : S.integer K} (hx : x ≠ 0) (hx_ord : ∀ 𝔭 ∈ S, ord 𝔭 (x : K) ≠ 0)
    {ε : (S.integer K)ˣ} (hε_inf : ¬ IsOfFinOrder ε)
    (hdvd_add : x + 1 ∣ (ε : S.integer K) - 1)
    (hdvd_sub : x - 1 ∣ (ε : S.integer K) - 1)
    (hdvd_q : (q : S.integer K) ∣ (ε : S.integer K) - 1)
    {a u : S.integer K} {b v : 𝓞 K}
    (h_ab : IsKeyLemmaRepr hS_fin x a b)
    (h_uv : IsKeyLemmaRepr hS_fin (ε : S.integer K) u v) :
    max (max (2 / keyLemmaConst hS_fin) (archAbs (a : K))) (archAbs (b : K)) ≤
      max ((archAbs (u : K)) ^ 2) ((archAbs (v : K)) ^ 2) := by
  let C := keyLemmaConst hS_fin
  have hC_pos : 0 < C := keyLemmaConst_pos hS_fin
  have hC_lt_one : C < 1 := keyLemmaConst_lt_one hS_fin hS_ne
  let M := max (archAbs (u : K)) (archAbs (v : K))
  have hM_gt : 2 / C < M :=
    two_div_keyLemmaConst_lt_max_archAbs hK hS_fin hS_ne hq_prime hq_gt hq_not_S hε_inf hdvd_q h_uv
  have h2C_gt_two : 2 < 2 / C := by rw [lt_div_iff₀ hC_pos]; linarith
  have hM_gt_one : 1 < M := by linarith
  have hM_pos : 0 < M := by linarith
  have hsq_eq : M ^ 2 = max ((archAbs (u : K)) ^ 2) ((archAbs (v : K)) ^ 2) :=
    sq_max_of_nonneg (archAbs_nonneg _) (archAbs_nonneg _)
  have h2C_le : 2 / C ≤ M ^ 2 := by nlinarith
  have h_plus : C * archAbs ((a : K) + (b : K)) < archAbs ((u : K) - (v : K)) := by
    simpa using keyLemmaConst_mul_archAbs_add_int_lt hK hS_fin hS_ne hx hx_ord hε_inf
      (Or.inl rfl) (by simpa using hdvd_add) h_ab h_uv
  have h_minus : C * archAbs ((a : K) - (b : K)) < archAbs ((u : K) - (v : K)) := by
    have hdvd_neg : x + ((-1 : ℤ) : S.integer K) ∣ (ε : S.integer K) - 1 := by
      simpa [sub_eq_add_neg] using hdvd_sub
    simpa [sub_eq_add_neg] using keyLemmaConst_mul_archAbs_add_int_lt hK hS_fin hS_ne hx hx_ord
      hε_inf (Or.inr rfl) hdvd_neg h_ab h_uv
  have huv_le_2M : archAbs ((u : K) - (v : K)) ≤ 2 * M := by
    have hsub := archAbs_sub_le (u : K) (v : K)
    have h1 : archAbs (u : K) ≤ M := le_max_left _ _
    have h2 : archAbs (v : K) ≤ M := le_max_right _ _
    linarith
  have h2a_le : 2 * archAbs (a : K) ≤
      archAbs ((a : K) + (b : K)) + archAbs ((a : K) - (b : K)) := by
    have heq : (2 : K) * (a : K) = ((a : K) + (b : K)) + ((a : K) - (b : K)) := by ring
    have h1 := archAbs_add_le ((a : K) + (b : K)) ((a : K) - (b : K))
    rw [← heq, archAbs_mul hK, show ((2 : K) = ((2 : ℕ) : K)) by norm_num, archAbs_natCast,
      Nat.cast_ofNat] at h1
    exact h1
  have h2b_le : 2 * archAbs (b : K) ≤
      archAbs ((a : K) + (b : K)) + archAbs ((a : K) - (b : K)) := by
    have heq : (2 : K) * (b : K) = ((a : K) + (b : K)) - ((a : K) - (b : K)) := by ring
    have h1 := archAbs_sub_le ((a : K) + (b : K)) ((a : K) - (b : K))
    rw [← heq, archAbs_mul hK, show ((2 : K) = ((2 : ℕ) : K)) by norm_num, archAbs_natCast,
      Nat.cast_ofNat] at h1
    exact h1
  have hrew : (4 * M) / (2 * C) = (2 / C) * M := by field_simp [hC_pos.ne']; ring
  have hmul_sq : (2 / C) * M < M * M := mul_lt_mul_of_pos_right hM_gt hM_pos
  have ha_lt_sq : archAbs (a : K) < M ^ 2 := by
    have hdiv : archAbs (a : K) * (2 * C) < 4 * M := by nlinarith
    have ha_lt : archAbs (a : K) < (4 * M) / (2 * C) :=
      (lt_div_iff₀ (mul_pos zero_lt_two hC_pos)).mpr hdiv
    nlinarith
  have hb_lt_sq : archAbs (b : K) < M ^ 2 := by
    have hdiv : archAbs (b : K) * (2 * C) < 4 * M := by nlinarith
    have hb_lt : archAbs (b : K) < (4 * M) / (2 * C) :=
      (lt_div_iff₀ (mul_pos zero_lt_two hC_pos)).mpr hdiv
    nlinarith
  rw [← hsq_eq]
  exact max_le (max_le h2C_le ha_lt_sq.le) hb_lt_sq.le

/-- Joint hypothesis non-vacuity and existence companion for `max_le_max_sq_of_dvd_sub_one`:
for any nonzero `S`-integer `x` with `ord 𝔭 x ≠ 0` on `S` and any rational prime `q`, there
exists an infinite-order `S`-unit `ε` satisfying `x + 1 ∣ ε - 1`, `x - 1 ∣ ε - 1`, and
`q ∣ ε - 1`. -/
theorem exists_infiniteOrder_unit_for_height_bound {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS_ne : S.Nonempty) {q : ℕ} (hq_prime : Nat.Prime q)
    {x : S.integer K} (hx_ord : ∀ 𝔭 ∈ S, ord 𝔭 (x : K) ≠ 0) :
    ∃ ε : (S.integer K)ˣ, ¬ IsOfFinOrder ε ∧
      x + 1 ∣ (ε : S.integer K) - 1 ∧
      x - 1 ∣ (ε : S.integer K) - 1 ∧
      (q : S.integer K) ∣ (ε : S.integer K) - 1 := by
  obtain ⟨𝔭₀, h𝔭₀⟩ := hS_ne
  have hx1 : x + 1 ≠ 0 := by
    intro h0
    have hxeq : (x : K) = -1 := eq_neg_of_add_eq_zero_left (congrArg Subtype.val h0)
    have := hx_ord 𝔭₀ h𝔭₀
    rw [hxeq, ord_neg, ord_one] at this; exact this rfl
  have hx2 : x - 1 ≠ 0 := by
    intro h0
    have hxeq : (x : K) = 1 := sub_eq_zero.mp (congrArg Subtype.val h0)
    have := hx_ord 𝔭₀ h𝔭₀
    rw [hxeq, ord_one] at this; exact this rfl
  have hq0 : (q : S.integer K) ≠ 0 := Nat.cast_ne_zero.mpr hq_prime.ne_zero
  have hprod_ne : (x + 1) * (x - 1) * (q : S.integer K) ≠ 0 :=
    mul_ne_zero (mul_ne_zero hx1 hx2) hq0
  obtain ⟨ε, hε_inf, hdvd⟩ := exists_infiniteOrder_unit_dvd_sub_one ⟨𝔭₀, h𝔭₀⟩ hprod_ne
  refine ⟨ε, hε_inf, ?_, ?_, ?_⟩
  · exact ((dvd_mul_right (x + 1) (x - 1)).trans (dvd_mul_right _ _)).trans hdvd
  · exact ((dvd_mul_left (x - 1) (x + 1)).trans (dvd_mul_right _ _)).trans hdvd
  · exact (dvd_mul_left (q : S.integer K) ((x + 1) * (x - 1))).trans hdvd

end ValuationAPI

/-! ### Counterexample on `ℚ(i)` to the literal `v_𝔭(a) ≥ 0 → v_𝔭(b) = 0` condition -/

/-- The Gaussian rational field `ℚ(i) = QuadraticAlgebra ℚ (-1) 0`. -/
abbrev GaussianField : Type :=
  QuadraticAlgebra ℚ ((-(1 : ℕ) : ℤ) : ℚ) 0

private noncomputable def gaussianGen : 𝓞 GaussianField :=
  integralSqrt (QuadraticAlgebra.omega_sq_eq_algebraMap_int (d := (-(1 : ℕ) : ℤ)))

private theorem gaussianGen_minpoly : minpoly ℤ gaussianGen = X ^ 2 + 1 := by
  rw [gaussianGen, QuadraticAlgebra.minpoly_integralSqrt_omega]
  simp [sub_eq_add_neg]

private theorem gaussianGen_adjoin : Algebra.adjoin ℚ {(gaussianGen : GaussianField)} = ⊤ :=
  QuadraticAlgebra.adjoin_integralSqrt_omega (d := (-(1 : ℕ) : ℤ))

/-- `GaussianField` is a totally complex number field. -/
theorem gaussianField_isTotallyComplex : IsTotallyComplex GaussianField :=
  TauCeti.NumberField.GaussianRationals.isTotallyComplex gaussianGen_minpoly

/-- `GaussianField` has degree `2` over `ℚ`. -/
theorem gaussianField_finrank_eq_two : Module.finrank ℚ GaussianField = 2 :=
  TauCeti.NumberField.GaussianRationals.finrank_eq_two gaussianGen_minpoly gaussianGen_adjoin

/-- `GaussianField` has class number `1`. -/
theorem gaussianField_card_classGroup_eq_one : Fintype.card (ClassGroup (𝓞 GaussianField)) = 1 :=
  TauCeti.NumberField.GaussianRationals.classNumber_eq_one gaussianGen_minpoly gaussianGen_adjoin

/-- The unique prime `(1 + i)` of `𝓞 GaussianField` above `2`. -/
noncomputable def gaussianDyadicPrime : HeightOneSpectrum (𝓞 GaussianField) :=
  let hnorm : Ideal.absNorm (Ideal.span {1 + gaussianGen}) = 2 :=
    TauCeti.NumberField.GaussianRationals.absNorm_span_one_add
      gaussianGen_minpoly gaussianGen_adjoin
  let hirr : Irreducible (2 : ℕ) := (Nat.irreducible_iff_nat_prime 2).mpr Nat.prime_two
  ⟨Ideal.span {1 + gaussianGen},
    Ideal.isPrime_of_irreducible_absNorm (hnorm ▸ hirr),
    fun h => by simp [h] at hnorm⟩

private theorem gaussianDyadicPrime_asIdeal :
    gaussianDyadicPrime.asIdeal = Ideal.span {1 + gaussianGen} := rfl

/-- **Counterexample to the literal `v_𝔭(a) ≥ 0 → v_𝔭(b) = 0` boundary condition**:
on `K = ℚ(i)` (`GaussianField`, which is totally complex of degree `2` over `ℚ` with `h_K = 1`)
and the finite nonempty set `S = {gaussianDyadicPrime}`, there is no constant `0 < C < 1` such
that every nonzero `x ∈ S.integer K` admits `a ∈ S.integer K \ {0}` and `b ∈ 𝓞 K \ {0}` with
`x = a / b`, `-(h_K : ℤ) < ord 𝔭 a` for all `𝔭 ∈ S`, `C < archAbs a`, and
`0 ≤ ord 𝔭 a → ord 𝔭 b = 0` for all `𝔭 ∈ S`. Specifically, `x = (1 + i)⁻¹` has `ord 𝔭 x = -1`,
so `-1 < ord 𝔭 a` forces `0 ≤ ord 𝔭 a` and hence `ord 𝔭 b = 0`, contradicting
`ord 𝔭 a - ord 𝔭 b = -1`. -/
theorem not_exists_literal_keyLemma_gaussian :
    let S : Set (HeightOneSpectrum (𝓞 GaussianField)) := {gaussianDyadicPrime}
    S.Finite ∧ S.Nonempty ∧
    ¬ ∃ C : ℝ, 0 < C ∧ C < 1 ∧
      ∀ x : S.integer GaussianField, x ≠ 0 →
        ∃ (a : S.integer GaussianField) (b : 𝓞 GaussianField),
          (a : GaussianField) ≠ 0 ∧ b ≠ 0 ∧
          (x : GaussianField) = (a : GaussianField) / (b : GaussianField) ∧
          (∀ 𝔭 ∈ S, -(Fintype.card (ClassGroup (𝓞 GaussianField)) : ℤ) <
            ord 𝔭 (a : GaussianField)) ∧
          C < archAbs (a : GaussianField) ∧
          (∀ 𝔭 ∈ S, 0 ≤ ord 𝔭 (a : GaussianField) → ord 𝔭 (b : GaussianField) = 0) := by
  intro S
  refine ⟨Set.finite_singleton _, Set.singleton_nonempty _, ?_⟩
  rintro ⟨C, _, _, hforall⟩
  let π : 𝓞 GaussianField := 1 + gaussianGen
  have hspan : Ideal.span {π} = gaussianDyadicPrime.asIdeal ^ 1 := by
    rw [pow_one, gaussianDyadicPrime_asIdeal]
  have hπ_ne : π ≠ 0 := by
    intro h0
    have : gaussianDyadicPrime.asIdeal = ⊥ := by
      have hs : gaussianDyadicPrime.asIdeal = Ideal.span {π} := gaussianDyadicPrime_asIdeal
      rw [hs, h0, Ideal.span_singleton_zero]
    exact gaussianDyadicPrime.ne_bot this
  have hπK_ne : (π : GaussianField) ≠ 0 := RingOfIntegers.coe_ne_zero_iff.mpr hπ_ne
  have hx_mem : (π : GaussianField)⁻¹ ∈ S.integer GaussianField := by
    rw [mem_sInteger_iff_ord_nonneg S (inv_ne_zero hπK_ne)]
    intro 𝔮 h𝔮
    have hne : 𝔮 ≠ gaussianDyadicPrime := Set.notMem_singleton_iff.mp h𝔮
    rw [ord_inv 𝔮 hπK_ne, ord_of_span_eq_pow_of_ne hne hπ_ne hspan, neg_zero]
  let x : S.integer GaussianField := ⟨(π : GaussianField)⁻¹, hx_mem⟩
  have hx_ne : x ≠ 0 := Subtype.coe_ne_coe.mp (inv_ne_zero hπK_ne)
  obtain ⟨a, b, ha_ne, hb_ne, hdiv, hord_gt, _, hzero⟩ := hforall x hx_ne
  have hgt := hord_gt gaussianDyadicPrime (Set.mem_singleton _)
  have hcard := gaussianField_card_classGroup_eq_one
  have ha_nn : 0 ≤ ord gaussianDyadicPrime (a : GaussianField) := by omega
  have hb_zero : ord gaussianDyadicPrime (b : GaussianField) = 0 :=
    hzero gaussianDyadicPrime (Set.mem_singleton _) ha_nn
  have hx_ord : ord gaussianDyadicPrime (x : GaussianField) = -1 := by
    change ord gaussianDyadicPrime (π : GaussianField)⁻¹ = -1
    rw [ord_inv _ hπK_ne, ord_of_span_eq_pow_self gaussianDyadicPrime hπ_ne hspan]
    norm_num
  rw [hdiv, ord_div _ ha_ne (RingOfIntegers.coe_ne_zero_iff.mpr hb_ne), hb_zero] at hx_ord
  omega

end Papers.arxiv_2510_15758

end
