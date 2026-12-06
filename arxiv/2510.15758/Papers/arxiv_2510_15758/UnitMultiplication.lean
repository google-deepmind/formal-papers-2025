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

public import Mathlib.Algebra.GroupWithZero.Associated
public import Papers.arxiv_2510_15758.LargeUnits

import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.NumberTheory.NumberField.ProductFormula
import TauCeti.NumberTheory.NumberField.PrimeIdeal
import TauCeti.NumberTheory.NumberField.Quadratic.Model
import TauCeti.NumberTheory.NumberField.Quadratic.Units

/-!
# Unit Multiplication and Multi-Index Valuation Pigeonhole

For a quadratic imaginary extension `K` of `ℚ` and a finite nonempty set `S` of height-one prime
ideals of `𝓞 K`, this module formalizes the algebraic characterization of multiplication restricted
to `S`-units in terms of addition and divisibility in `S.integer K`, together with the multi-index
valuation-avoidance lemmas, unit-power chains, and torsion-free `S`-unit criteria, proved under
standard Lean axioms.

## Main declarations

* `Papers.arxiv_2510_15758.primeBelow`, `Papers.arxiv_2510_15758.primesBelow`: the unique
  rational prime below a height-one prime of `𝓞 K` and the finite set of rational primes below a
  finite set `S` of height-one primes.
* `Papers.arxiv_2510_15758.primeMultiPow` and
  `Papers.arxiv_2510_15758.ord_primeMultiPow_of_mem`: multi-index monomials `∏ p_i ^ α_i` over
  the rational primes below `S` and their exact `𝔭`-adic valuation formula on `S`.
* `Papers.arxiv_2510_15758.finite_units_ringOfIntegers` and
  `Papers.arxiv_2510_15758.exists_primes_avoiding_S`: finiteness of `(𝓞 K)ˣ` on imaginary
  quadratic fields and existence of arbitrary-length injective tuples of rational primes avoiding
  `S`.
* `Papers.arxiv_2510_15758.ncard_heightOneSpectrum_natCast_mem_le_two`,
  `Papers.arxiv_2510_15758.exists_multiIndex_fin5_ord_ne`, and
  `Papers.arxiv_2510_15758.exists_multiIndex_fin7_ord_ne`: the quadratic fibre bound `≤ 2` over
  each rational prime and the multi-index valuation-avoidance lemmas over `Fin 5` and `Fin 7`.
* `Papers.arxiv_2510_15758.IsAssociatePair` and
  `Papers.arxiv_2510_15758.unitMulCond_iff`: mutual divisibility and the algebraic
  characterization of `(x, y, z)` with `x, y ∈ (S.integer K)ˣ` and `z = x * y` via `x ∣ 1`,
  `y ∣ 1`, `z ∣ 1`, and associate conditions on `p^α * x + q_i` and `p^α * z + q_i * y`.
* `Papers.arxiv_2510_15758.isUnit_and_eq_pow_iff_chain` and
  `Papers.arxiv_2510_15758.exists_isUnit_not_isOfFinOrder_iff_divCond`: iterated unit-power
  chains and the divisibility-based characterization of `S`-units of infinite multiplicative order.

## Source correspondence

* Section 3, notation (`main.tex` lines 198–205): `primesBelow`, `primeMultiPow`,
  `finite_units_ringOfIntegers`, `exists_primes_avoiding_S`, `IsAssociatePair` (note `main.tex`
  line 200 writes `u_K = #𝓞_{K,S}^×` as a typographical slip for `u_K = #𝓞_K^×`, as used on
  line 240).
* Section 3, Lemma 3.1 (`main.tex` lines 208–217):
  `ncard_heightOneSpectrum_natCast_mem_le_two`, `exists_multiIndex_fin5_ord_ne`,
  `exists_multiIndex_fin5_sUnit` (including the universally quantified variable `z` omitted from
  the prefix on `main.tex` line 209).
* Section 3, Proposition 3.2 (`main.tex` lines 219–243): `unitMulCond_iff`.
* Section 4, Remark 4.2 (`main.tex` lines 259–261): `isUnit_and_eq_pow_iff_chain`,
  `exists_isUnit_not_isOfFinOrder_iff`, `exists_isUnit_not_isOfFinOrder_iff_chain`,
  `exists_isUnit_not_isOfFinOrder_iff_divCond`.
* Section 5, Claim A (`main.tex` lines 385–394): `exists_multiIndex_fin7_ord_ne`,
  `exists_multiIndex_fin7_sInteger` (proving the Claim A statement on line 385 directly; line 390
  writes `-v_𝔭(ε_1) / e(𝔭 : p_i)` in place of `(v_𝔭(ε_1) - v_𝔭(x)) / e(𝔭 : p_i)`).
-/

public section

open IsDedekindDomain NumberField
open scoped NumberField

namespace Papers.arxiv_2510_15758

section PrimesBelowAndMultiPow

variable {K : Type*} [Field K] [NumberField K]

/-! ### Rational primes below `S` and multi-index prime monomials -/

/-- The unique rational prime `p : ℕ` lying below a height-one prime `𝔭` of `𝓞 K`, defined as the
minimal prime factor of `Ideal.absNorm 𝔭.asIdeal`. -/
@[expose] noncomputable def primeBelow (𝔭 : HeightOneSpectrum (𝓞 K)) : ℕ :=
  (Ideal.absNorm 𝔭.asIdeal).minFac

/-- Unfolding equation for `primeBelow`. -/
theorem primeBelow_def (𝔭 : HeightOneSpectrum (𝓞 K)) :
    primeBelow 𝔭 = (Ideal.absNorm 𝔭.asIdeal).minFac := rfl

/-- `primeBelow 𝔭` is a prime natural number. -/
theorem primeBelow_prime (𝔭 : HeightOneSpectrum (𝓞 K)) : (primeBelow 𝔭).Prime :=
  Nat.minFac_prime (ne_of_gt (NumberField.HeightOneSpectrum.one_lt_absNorm 𝔭))

/-- The natural cast of `primeBelow 𝔭` into `𝓞 K` belongs to `𝔭.asIdeal`. -/
theorem natCast_primeBelow_mem (𝔭 : HeightOneSpectrum (𝓞 K)) :
    ((primeBelow 𝔭 : ℕ) : 𝓞 K) ∈ 𝔭.asIdeal := by
  have _ : 𝔭.asIdeal.IsMaximal := 𝔭.isMaximal
  obtain ⟨p, n, _, hp_mem, hp_prime, hnorm⟩ := Ideal.exists_prime_and_absNorm_eq_pow 𝔭.asIdeal
  have hdvd_pow : primeBelow 𝔭 ∣ p ^ n := hnorm ▸ Nat.minFac_dvd (Ideal.absNorm 𝔭.asIdeal)
  have hdvd : primeBelow 𝔭 ∣ p := (primeBelow_prime 𝔭).dvd_of_dvd_pow hdvd_pow
  have heq : primeBelow 𝔭 = p :=
    ((Nat.dvd_prime hp_prime).mp hdvd).resolve_left (primeBelow_prime 𝔭).ne_one
  rwa [heq]

/-- Any rational prime `p` whose cast into `𝓞 K` belongs to `𝔭.asIdeal` equals `primeBelow 𝔭`. -/
theorem eq_primeBelow_of_natCast_mem {𝔭 : HeightOneSpectrum (𝓞 K)} {p : ℕ} (hp : p.Prime)
    (hmem : (p : 𝓞 K) ∈ 𝔭.asIdeal) : p = primeBelow 𝔭 := by
  by_contra hne
  have hcop : Nat.Coprime p (primeBelow 𝔭) := (Nat.coprime_primes hp (primeBelow_prime 𝔭)).mpr hne
  have hbez := Nat.gcd_eq_gcd_ab p (primeBelow 𝔭)
  rw [hcop] at hbez
  have h1 : (1 : 𝓞 K) ∈ 𝔭.asIdeal := by
    have hcast : ((1 : ℤ) : 𝓞 K) =
        (p : 𝓞 K) * (Nat.gcdA p (primeBelow 𝔭) : 𝓞 K) +
          (primeBelow 𝔭 : 𝓞 K) * (Nat.gcdB p (primeBelow 𝔭) : 𝓞 K) := by
      exact_mod_cast hbez
    rw [Int.cast_one] at hcast
    rw [hcast]
    exact 𝔭.asIdeal.add_mem (𝔭.asIdeal.mul_mem_right _ hmem)
      (𝔭.asIdeal.mul_mem_right _ (natCast_primeBelow_mem 𝔭))
  exact 𝔭.isPrime.ne_top ((Ideal.eq_top_iff_one _).mpr h1)

/-- For a rational prime `p`, `(p : 𝓞 K) ∈ 𝔭.asIdeal` holds if and only if `p = primeBelow 𝔭`. -/
theorem natCast_mem_iff_eq_primeBelow {𝔭 : HeightOneSpectrum (𝓞 K)} {p : ℕ} (hp : p.Prime) :
    (p : 𝓞 K) ∈ 𝔭.asIdeal ↔ p = primeBelow 𝔭 :=
  ⟨eq_primeBelow_of_natCast_mem hp, fun h => h ▸ natCast_primeBelow_mem 𝔭⟩

/-- The finite set of rational primes `p : ℕ` lying below at least one prime `𝔭 ∈ S`. -/
@[expose] noncomputable def primesBelow {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS_fin : S.Finite) : Finset ℕ :=
  hS_fin.toFinset.image primeBelow

/-- Unfolding equation for `primesBelow`. -/
theorem primesBelow_def {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite) :
    primesBelow hS_fin = hS_fin.toFinset.image primeBelow := rfl

/-- Membership in `primesBelow hS_fin` holds if and only if `p` is a rational prime lying below
some `𝔭 ∈ S`. -/
@[simp, grind =]
theorem mem_primesBelow_iff {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite) {p : ℕ} :
    p ∈ primesBelow hS_fin ↔ p.Prime ∧ ∃ 𝔭 ∈ S, (p : 𝓞 K) ∈ 𝔭.asIdeal := by
  rw [primesBelow_def, Finset.mem_image]
  constructor
  · rintro ⟨𝔭, h𝔭, rfl⟩
    exact ⟨primeBelow_prime 𝔭, 𝔭, hS_fin.mem_toFinset.mp h𝔭, natCast_primeBelow_mem 𝔭⟩
  · rintro ⟨hp, 𝔭, h𝔭S, hmem⟩
    exact ⟨𝔭, hS_fin.mem_toFinset.mpr h𝔭S, (eq_primeBelow_of_natCast_mem hp hmem).symm⟩

/-- For every `𝔭 ∈ S`, `primeBelow 𝔭` belongs to `primesBelow hS_fin`. -/
theorem primeBelow_mem_primesBelow {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite)
    {𝔭 : HeightOneSpectrum (𝓞 K)} (h𝔭 : 𝔭 ∈ S) :
    primeBelow 𝔭 ∈ primesBelow hS_fin :=
  Finset.mem_image_of_mem primeBelow (hS_fin.mem_toFinset.mpr h𝔭)

/-- Multi-index prime monomial `∏ p : primesBelow hS_fin, p ^ (α p)` formed from the rational
primes lying below `S`. -/
@[expose] noncomputable def primeMultiPow {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS_fin : S.Finite) (α : primesBelow hS_fin → ℕ) : ℕ :=
  ∏ p : primesBelow hS_fin, (p : ℕ) ^ (α p)

/-- Unfolding equation for `primeMultiPow`. -/
theorem primeMultiPow_def {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite)
    (α : primesBelow hS_fin → ℕ) :
    primeMultiPow hS_fin α = ∏ p : primesBelow hS_fin, (p : ℕ) ^ (α p) := rfl

/-- Every multi-index prime monomial `primeMultiPow hS_fin α` is strictly positive. -/
theorem primeMultiPow_pos {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite)
    (α : primesBelow hS_fin → ℕ) : 0 < primeMultiPow hS_fin α := by
  rw [primeMultiPow_def]
  exact Finset.prod_pos fun p _ =>
    Nat.pos_of_ne_zero (pow_ne_zero (α p) ((mem_primesBelow_iff hS_fin).mp p.2).1.ne_zero)

/-- Every multi-index prime monomial `primeMultiPow hS_fin α` is nonzero. -/
theorem primeMultiPow_ne_zero {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite)
    (α : primesBelow hS_fin → ℕ) : primeMultiPow hS_fin α ≠ 0 :=
  (primeMultiPow_pos hS_fin α).ne'

/-- At the zero multi-index, `primeMultiPow hS_fin 0 = 1`. -/
@[simp, grind =]
theorem primeMultiPow_zero {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite) :
    primeMultiPow hS_fin 0 = 1 := by
  simp [primeMultiPow_def]

/-- `primeMultiPow` converts pointwise addition of multi-indices into multiplication. -/
theorem primeMultiPow_add {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite)
    (α β : primesBelow hS_fin → ℕ) :
    primeMultiPow hS_fin (fun p => α p + β p) =
      primeMultiPow hS_fin α * primeMultiPow hS_fin β := by
  simp_rw [primeMultiPow_def, pow_add, Finset.prod_mul_distrib]

/-- Doubling the multi-index squares `primeMultiPow`. -/
theorem primeMultiPow_two_mul {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite)
    (α : primesBelow hS_fin → ℕ) :
    primeMultiPow hS_fin (fun p => 2 * α p) = (primeMultiPow hS_fin α) ^ 2 := by
  have h2 : (fun p : primesBelow hS_fin => 2 * α p) = fun p => α p + α p :=
    funext fun p => two_mul (α p)
  rw [h2, primeMultiPow_add, sq]

/-- Exact `𝔭`-adic valuation of `primeMultiPow hS_fin α` when `𝔭` lies over a prime `p` in
`primesBelow hS_fin`. -/
theorem ord_primeMultiPow_of_natCast_mem {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite)
    (α : primesBelow hS_fin → ℕ) {𝔭 : HeightOneSpectrum (𝓞 K)} {p : ℕ}
    (hp : p ∈ primesBelow hS_fin) (hmem : (p : 𝓞 K) ∈ 𝔭.asIdeal) :
    ord 𝔭 (primeMultiPow hS_fin α : K) =
      (α ⟨p, hp⟩ : ℤ) * (𝔭.asIdeal.ramificationIdx ℤ : ℤ) := by
  have hp_prime : p.Prime := ((mem_primesBelow_iff hS_fin).mp hp).1
  have hcast : (primeMultiPow hS_fin α : K) =
      ∏ q : primesBelow hS_fin, ((q : ℕ) : K) ^ (α q) := by
    simp [primeMultiPow_def]
  rw [hcast, ord_finset_prod 𝔭 Finset.univ (fun q : primesBelow hS_fin => ((q : ℕ) : K) ^ (α q))
    (fun q _ => pow_ne_zero _
      (Nat.cast_ne_zero.mpr ((mem_primesBelow_iff hS_fin).mp q.2).1.ne_zero))]
  rw [Finset.sum_eq_single ⟨p, hp⟩]
  · have _ : 𝔭.asIdeal.LiesOver (Ideal.span {(p : ℤ)}) :=
      (liesOver_span_iff_natCast_mem 𝔭 hp_prime).mpr hmem
    rw [ord_pow 𝔭 (Nat.cast_ne_zero.mpr hp_prime.ne_zero) (α ⟨p, hp⟩),
      ord_natCast_of_liesOver 𝔭 hp_prime]
  · intro q _ hq_ne
    have hq_prime : (q : ℕ).Prime := ((mem_primesBelow_iff hS_fin).mp q.2).1
    have hq_notMem : ((q : ℕ) : 𝓞 K) ∉ 𝔭.asIdeal := by
      intro hq_mem
      apply hq_ne
      ext
      exact (eq_primeBelow_of_natCast_mem hq_prime hq_mem).trans
        (eq_primeBelow_of_natCast_mem hp_prime hmem).symm
    rw [ord_pow 𝔭 (Nat.cast_ne_zero.mpr hq_prime.ne_zero) (α q),
      (ord_natCast_eq_zero_iff 𝔭 hq_prime).mpr hq_notMem, mul_zero]
  · intro hnot
    exact (hnot (Finset.mem_univ _)).elim

/-- Exact `𝔭`-adic valuation of `primeMultiPow hS_fin α` at any prime `𝔭 ∈ S`: it equals the
exponent at `primeBelow 𝔭` multiplied by the ramification index `𝔭.asIdeal.ramificationIdx ℤ`. -/
theorem ord_primeMultiPow_of_mem {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite)
    (α : primesBelow hS_fin → ℕ) {𝔭 : HeightOneSpectrum (𝓞 K)} (h𝔭 : 𝔭 ∈ S) :
    ord 𝔭 (primeMultiPow hS_fin α : K) =
      (α ⟨primeBelow 𝔭, primeBelow_mem_primesBelow hS_fin h𝔭⟩ : ℤ) *
        (𝔭.asIdeal.ramificationIdx ℤ : ℤ) :=
  ord_primeMultiPow_of_natCast_mem hS_fin α (primeBelow_mem_primesBelow hS_fin h𝔭)
    (natCast_primeBelow_mem 𝔭)

/-- At any prime `𝔭` whose underlying rational prime `primeBelow 𝔭` does not belong to
`primesBelow hS_fin`, `ord 𝔭 (primeMultiPow hS_fin α : K) = 0`. -/
theorem ord_primeMultiPow_eq_zero_of_notMem {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS_fin : S.Finite) (α : primesBelow hS_fin → ℕ) {𝔭 : HeightOneSpectrum (𝓞 K)}
    (hnot : primeBelow 𝔭 ∉ primesBelow hS_fin) :
    ord 𝔭 (primeMultiPow hS_fin α : K) = 0 := by
  have hcast : (primeMultiPow hS_fin α : K) =
      ∏ q : primesBelow hS_fin, ((q : ℕ) : K) ^ (α q) := by
    simp [primeMultiPow_def]
  rw [hcast, ord_finset_prod 𝔭 Finset.univ (fun q : primesBelow hS_fin => ((q : ℕ) : K) ^ (α q))
    (fun q _ => pow_ne_zero _
      (Nat.cast_ne_zero.mpr ((mem_primesBelow_iff hS_fin).mp q.2).1.ne_zero))]
  refine Finset.sum_eq_zero fun q _ => ?_
  have hq_prime : (q : ℕ).Prime := ((mem_primesBelow_iff hS_fin).mp q.2).1
  have hq_notMem : ((q : ℕ) : 𝓞 K) ∉ 𝔭.asIdeal := fun hmem =>
    hnot (eq_primeBelow_of_natCast_mem hq_prime hmem ▸ q.2)
  rw [ord_pow 𝔭 (Nat.cast_ne_zero.mpr hq_prime.ne_zero) (α q),
    (ord_natCast_eq_zero_iff 𝔭 hq_prime).mpr hq_notMem, mul_zero]

/-! ### Finiteness of `(𝓞 K)ˣ` on imaginary quadratic fields and primes avoiding `S` -/

/-- Every unit of `𝓞 K` in an imaginary quadratic field has archimedean modulus `1`. -/
theorem archAbs_coe_ringOfIntegers_unit [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    (u : (𝓞 K)ˣ) : archAbs (u : K) = 1 := by
  have hu_ne : (u : K) ≠ 0 := NumberField.Units.coe_ne_zero u
  have hord0 : ∀ 𝔭 : HeightOneSpectrum (𝓞 K), ord 𝔭 (u : K) = 0 := fun 𝔭 =>
    (ord_eq_zero_iff_notMem_asIdeal 𝔭 u.ne_zero).mpr
      (fun hmem => 𝔭.isPrime.ne_top (𝔭.asIdeal.eq_top_of_isUnit_mem hmem u.isUnit))
  have hsq : (archAbs (u : K)) ^ 2 = 1 := by
    rw [archAbs_sq_eq_finprod hK hu_ne]
    simp [hord0]
  nlinarith [archAbs_nonneg (u : K)]

/-- On an imaginary quadratic field, every unit of `𝓞 K` belongs to `NumberField.Units.torsion K`.
-/
private theorem mem_torsion_of_isTotallyComplex [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) (u : (𝓞 K)ˣ) : u ∈ NumberField.Units.torsion K := by
  rw [NumberField.Units.mem_torsion]
  intro w
  rw [← archAbs_eq_apply hK w (u : K)]
  exact archAbs_coe_ringOfIntegers_unit hK u

/-- On an imaginary quadratic field, the unit group `(𝓞 K)ˣ` is finite. -/
theorem finite_units_ringOfIntegers [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) :
    Finite (𝓞 K)ˣ :=
  Finite.of_surjective (Subtype.val : NumberField.Units.torsion K → (𝓞 K)ˣ)
    fun u => ⟨⟨u, mem_torsion_of_isTotallyComplex hK u⟩, rfl⟩

/-- On an imaginary quadratic field, `Nat.card (𝓞 K)ˣ` coincides with
`NumberField.Units.torsionOrder K`. -/
theorem card_units_ringOfIntegers_eq_torsionOrder [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) :
    Nat.card (𝓞 K)ˣ = NumberField.Units.torsionOrder K := by
  rw [NumberField.Units.torsionOrder]
  exact (Nat.card_congr
    (Equiv.ofBijective (Subtype.val : NumberField.Units.torsion K → (𝓞 K)ˣ)
      ⟨Subtype.val_injective, fun u => ⟨⟨u, mem_torsion_of_isTotallyComplex hK u⟩, rfl⟩⟩)).symm

/-- On an imaginary quadratic field, `0 < Nat.card (𝓞 K)ˣ`. -/
theorem card_units_ringOfIntegers_pos [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2) :
    0 < Nat.card (𝓞 K)ˣ := by
  have _ := finite_units_ringOfIntegers hK
  exact Nat.card_pos

/-- For any finite set `S` of height-one primes of `𝓞 K` and any length `m : ℕ`, there exist `m`
pairwise distinct rational primes `q : Fin m → ℕ` each having `𝔭`-adic valuation `0` on `S`. -/
theorem exists_primes_avoiding_S {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite)
    (m : ℕ) :
    ∃ q : Fin m → ℕ,
      Function.Injective q ∧ (∀ i, (q i).Prime) ∧ ∀ i, ∀ 𝔭 ∈ S, ord 𝔭 (q i : K) = 0 := by
  induction m with
  | zero =>
    exact ⟨Fin.elim0, fun i => Fin.elim0 i, fun i => Fin.elim0 i, fun i => Fin.elim0 i⟩
  | succ m ih =>
    obtain ⟨q, hq_inj, hq_prime, hq_ord⟩ := ih
    let B : ℝ := ∑ i : Fin m, (q i : ℝ)
    obtain ⟨q_new, hq_new_prime, hB_lt, hq_new_ord⟩ := exists_prime_gt_and_ord_eq_zero hS_fin B
    refine ⟨Fin.snoc q q_new, ?_, ?_, ?_⟩
    · intro i j
      have hlt_new : ∀ k : Fin m, q k < q_new := fun k => by
        have hle : (q k : ℝ) ≤ B :=
          Finset.single_le_sum (fun idx _ => Nat.cast_nonneg (q idx)) (Finset.mem_univ k)
        exact_mod_cast hle.trans_lt hB_lt
      refine Fin.lastCases ?_ (fun i₀ => ?_) i
      · refine Fin.lastCases ?_ (fun j₀ => ?_) j
        · intro _
          rfl
        · intro hij
          rw [Fin.snoc_last, Fin.snoc_castSucc] at hij
          exact ((hlt_new j₀).ne hij.symm).elim
      · refine Fin.lastCases ?_ (fun j₀ => ?_) j
        · intro hij
          rw [Fin.snoc_castSucc, Fin.snoc_last] at hij
          exact ((hlt_new i₀).ne hij).elim
        · intro hij
          rw [Fin.snoc_castSucc, Fin.snoc_castSucc] at hij
          exact congrArg Fin.castSucc (hq_inj hij)
    · intro i
      exact Fin.lastCases (by simpa using hq_new_prime) (fun i₀ => by simpa using hq_prime i₀) i
    · intro i
      exact Fin.lastCases (by simpa using hq_new_ord) (fun i₀ => by simpa using hq_ord i₀) i

/-! ### Fibre bound above rational primes and multi-index valuation avoidance -/

/-- The set of height-one primes of `𝓞 K` containing a given rational prime `p` is finite. -/
theorem finite_heightOneSpectrum_natCast_mem {p : ℕ} (hp : p.Prime) :
    {𝔭 : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ 𝔭.asIdeal}.Finite := by
  have hpZ_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let I₀ : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hI₀_ne : I₀ ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hpZ_ne
  have _ : I₀.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  let F : Finset (Ideal (𝓞 K)) := IsDedekindDomain.primesOverFinset I₀ (𝓞 K)
  have hinj : Function.Injective (HeightOneSpectrum.asIdeal : HeightOneSpectrum (𝓞 K) → _) :=
    fun _ _ => HeightOneSpectrum.ext
  refine Set.Finite.of_finite_image (F.finite_toSet.subset ?_) hinj.injOn
  rintro _ ⟨𝔭, hmem, rfl⟩
  rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hI₀_ne (𝓞 K)]
  exact ⟨𝔭.isPrime, (liesOver_span_iff_natCast_mem 𝔭 hp).mpr hmem⟩

/-- At most `Module.finrank ℚ K` height-one primes of `𝓞 K` contain a given rational prime `p`. -/
theorem ncard_heightOneSpectrum_natCast_mem_le_finrank {p : ℕ} (hp : p.Prime) :
    {𝔭 : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ 𝔭.asIdeal}.ncard ≤ Module.finrank ℚ K := by
  have hpZ_ne : (p : ℤ) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  let I₀ : Ideal ℤ := Ideal.span {(p : ℤ)}
  have hI₀_ne : I₀ ≠ ⊥ := Ideal.span_singleton_eq_bot.not.mpr hpZ_ne
  have _ : I₀.IsMaximal :=
    PrincipalIdealRing.isMaximal_of_irreducible (Nat.prime_iff_prime_int.mp hp).irreducible
  let F : Finset (Ideal (𝓞 K)) := IsDedekindDomain.primesOverFinset I₀ (𝓞 K)
  have hinj : Function.Injective (HeightOneSpectrum.asIdeal : HeightOneSpectrum (𝓞 K) → _) :=
    fun _ _ => HeightOneSpectrum.ext
  have hsub : HeightOneSpectrum.asIdeal '' {𝔭 | (p : 𝓞 K) ∈ 𝔭.asIdeal} ⊆
      (F : Set (Ideal (𝓞 K))) := by
    rintro _ ⟨𝔭, hmem, rfl⟩
    rw [Finset.mem_coe, IsDedekindDomain.mem_primesOverFinset_iff hI₀_ne (𝓞 K)]
    exact ⟨𝔭.isPrime, (liesOver_span_iff_natCast_mem 𝔭 hp).mpr hmem⟩
  calc {𝔭 : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ 𝔭.asIdeal}.ncard
      = (HeightOneSpectrum.asIdeal '' {𝔭 | (p : 𝓞 K) ∈ 𝔭.asIdeal}).ncard :=
        (Set.ncard_image_of_injective _ hinj).symm
    _ ≤ (F : Set (Ideal (𝓞 K))).ncard := Set.ncard_le_ncard hsub F.finite_toSet
    _ = F.card := Set.ncard_coe_finset F
    _ ≤ Module.finrank ℚ K := TauCeti.NumberField.card_primesOverFinset_le_finrank

/-- In a quadratic number field, at most two height-one primes of `𝓞 K` lie above any rational
prime `p`. -/
theorem ncard_heightOneSpectrum_natCast_mem_le_two (hK : Module.finrank ℚ K = 2) {p : ℕ}
    (hp : p.Prime) :
    {𝔭 : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ 𝔭.asIdeal}.ncard ≤ 2 :=
  hK ▸ ncard_heightOneSpectrum_natCast_mem_le_finrank hp

/-- In `Fin N`, at most one element `a` solves `(a : ℤ) * c + t = 0` when `0 < c`. -/
private theorem card_filter_mul_add_eq_zero_le_one (N : ℕ) {c : ℤ} (hc : 0 < c) (t : ℤ) :
    ({a : Fin N | ((a : ℕ) : ℤ) * c + t = 0} : Finset (Fin N)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun a₁ ha₁ a₂ ha₂ => ?_
  rw [Finset.mem_filter] at ha₁ ha₂
  have hmul : ((a₁ : ℕ) : ℤ) * c = ((a₂ : ℕ) : ℤ) * c := by linarith [ha₁.2, ha₂.2]
  have heqZ : ((a₁ : ℕ) : ℤ) = ((a₂ : ℕ) : ℤ) := mul_right_cancel₀ hc.ne' hmul
  exact Fin.ext (Int.ofNat.inj heqZ)

/-- Local fibre cardinality bound on `S`: in a quadratic field, the Finset of primes in `S` lying
over `p` has cardinality at most `2`. -/
private theorem card_primesInSOver_le_two (hK : Module.finrank ℚ K = 2)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite) {p : ℕ} (hp : p.Prime)
    [DecidablePred fun 𝔭 : HeightOneSpectrum (𝓞 K) => (p : 𝓞 K) ∈ 𝔭.asIdeal] :
    (hS_fin.toFinset.filter fun 𝔭 => (p : 𝓞 K) ∈ 𝔭.asIdeal).card ≤ 2 := by
  let P := hS_fin.toFinset.filter fun 𝔭 => (p : 𝓞 K) ∈ 𝔭.asIdeal
  have hsub : (P : Set (HeightOneSpectrum (𝓞 K))) ⊆ {𝔭 | (p : 𝓞 K) ∈ 𝔭.asIdeal} := by
    intro 𝔭 h𝔭
    exact (Finset.mem_filter.mp (Finset.mem_coe.mp h𝔭)).2
  calc P.card = (P : Set (HeightOneSpectrum (𝓞 K))).ncard := (Set.ncard_coe_finset P).symm
    _ ≤ {𝔭 : HeightOneSpectrum (𝓞 K) | (p : 𝓞 K) ∈ 𝔭.asIdeal}.ncard :=
      Set.ncard_le_ncard hsub (finite_heightOneSpectrum_natCast_mem hp)
    _ ≤ 2 := ncard_heightOneSpectrum_natCast_mem_le_two hK hp

/-- **Multi-index valuation avoidance over `Fin 5`**: in a quadratic field `K`, for any finite set
`S` of height-one primes of `𝓞 K` and any nonzero `x y z : K`, there exists a multi-index
`β : primesBelow hS_fin → Fin 5` such that for every `𝔭 ∈ S`,
`ord 𝔭 ((primeMultiPow hS_fin (fun i ↦ (β i).1) : K) * x) ≠ 0` and
`ord 𝔭 ((primeMultiPow hS_fin (fun i ↦ (β i).1) : K) * z) ≠ ord 𝔭 y`. -/
theorem exists_multiIndex_fin5_ord_ne (hK : Module.finrank ℚ K = 2)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite)
    {x y z : K} (hx : x ≠ 0) (hy : y ≠ 0) (hz : z ≠ 0) :
    ∃ β : primesBelow hS_fin → Fin 5, ∀ 𝔭 ∈ S,
      ord 𝔭 ((primeMultiPow hS_fin (fun i ↦ (β i).1) : K) * x) ≠ 0 ∧
      ord 𝔭 ((primeMultiPow hS_fin (fun i ↦ (β i).1) : K) * z) ≠ ord 𝔭 y := by
  classical
  let w : K := z / y
  have hw : w ≠ 0 := div_ne_zero hz hy
  have hlocal : ∀ p : primesBelow hS_fin, ∃ b : Fin 5,
      ∀ 𝔭 ∈ S, ((p : ℕ) : 𝓞 K) ∈ 𝔭.asIdeal →
        ((b : ℕ) : ℤ) * (𝔭.asIdeal.ramificationIdx ℤ : ℤ) + ord 𝔭 x ≠ 0 ∧
        ((b : ℕ) : ℤ) * (𝔭.asIdeal.ramificationIdx ℤ : ℤ) + ord 𝔭 w ≠ 0 := by
    intro p
    have hp_prime : (p : ℕ).Prime := ((mem_primesBelow_iff hS_fin).mp p.2).1
    let P := hS_fin.toFinset.filter fun 𝔭 => ((p : ℕ) : 𝓞 K) ∈ 𝔭.asIdeal
    let F₁ : HeightOneSpectrum (𝓞 K) → Finset (Fin 5) := fun 𝔭 =>
      {b : Fin 5 | ((b : ℕ) : ℤ) * (𝔭.asIdeal.ramificationIdx ℤ : ℤ) + ord 𝔭 x = 0}
    let F₂ : HeightOneSpectrum (𝓞 K) → Finset (Fin 5) := fun 𝔭 =>
      {b : Fin 5 | ((b : ℕ) : ℤ) * (𝔭.asIdeal.ramificationIdx ℤ : ℤ) + ord 𝔭 w = 0}
    let bad : Finset (Fin 5) := P.biUnion fun 𝔭 => F₁ 𝔭 ∪ F₂ 𝔭
    have hcard_bad : bad.card ≤ 4 := by
      calc bad.card ≤ ∑ 𝔭 ∈ P, (F₁ 𝔭 ∪ F₂ 𝔭).card := Finset.card_biUnion_le
        _ ≤ ∑ _𝔭 ∈ P, 2 := by
          refine Finset.sum_le_sum fun 𝔭 _ => ?_
          have _ : 𝔭.asIdeal.IsPrime := 𝔭.isPrime
          have he_pos : 0 < (𝔭.asIdeal.ramificationIdx ℤ : ℤ) :=
            Nat.cast_pos.mpr (Ideal.ramificationIdx_pos ℤ 𝔭.asIdeal)
          have h1 : (F₁ 𝔭).card ≤ 1 := card_filter_mul_add_eq_zero_le_one 5 he_pos (ord 𝔭 x)
          have h2 : (F₂ 𝔭).card ≤ 1 := card_filter_mul_add_eq_zero_le_one 5 he_pos (ord 𝔭 w)
          have hu := Finset.card_union_le (F₁ 𝔭) (F₂ 𝔭)
          omega
        _ = P.card * 2 := by simp
        _ ≤ 2 * 2 := Nat.mul_le_mul_right 2 (card_primesInSOver_le_two hK hS_fin hp_prime)
    have hlt_univ : bad.card < (Finset.univ : Finset (Fin 5)).card := by simp; omega
    obtain ⟨b, _, hb_notMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    refine ⟨b, fun 𝔭 h𝔭S hmem => ?_⟩
    have h𝔭P : 𝔭 ∈ P := Finset.mem_filter.mpr ⟨hS_fin.mem_toFinset.mpr h𝔭S, hmem⟩
    refine ⟨fun h0 => hb_notMem ?_, fun h0 => hb_notMem ?_⟩
    · exact Finset.mem_biUnion.mpr ⟨𝔭, h𝔭P, Finset.mem_union_left _ (by simpa [F₁] using h0)⟩
    · exact Finset.mem_biUnion.mpr ⟨𝔭, h𝔭P, Finset.mem_union_right _ (by simpa [F₂] using h0)⟩
  choose β hβ using hlocal
  refine ⟨β, fun 𝔭 h𝔭S => ?_⟩
  let p₀ : primesBelow hS_fin := ⟨primeBelow 𝔭, primeBelow_mem_primesBelow hS_fin h𝔭S⟩
  have hp_ne : (primeMultiPow hS_fin (fun i => (β i).1) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (primeMultiPow_ne_zero hS_fin _)
  obtain ⟨hne1, hne2⟩ := hβ p₀ 𝔭 h𝔭S (natCast_primeBelow_mem 𝔭)
  refine ⟨?_, ?_⟩
  · rw [ord_mul 𝔭 hp_ne hx, ord_primeMultiPow_of_mem hS_fin _ h𝔭S]
    exact hne1
  · intro heq
    apply hne2
    have hdiv : ord 𝔭 (((primeMultiPow hS_fin (fun i => (β i).1) : K) * z) / y) = 0 := by
      rw [ord_div 𝔭 (mul_ne_zero hp_ne hz) hy, heq, sub_self]
    have hmul_div : ((primeMultiPow hS_fin (fun i => (β i).1) : K) * z) / y =
        (primeMultiPow hS_fin (fun i => (β i).1) : K) * w := mul_div_assoc _ z y
    rw [hmul_div, ord_mul 𝔭 hp_ne hw, ord_primeMultiPow_of_mem hS_fin _ h𝔭S] at hdiv
    exact hdiv

/-- Specialization of `exists_multiIndex_fin5_ord_ne` to `S`-units `x y z : (S.integer K)ˣ`. -/
theorem exists_multiIndex_fin5_sUnit (hK : Module.finrank ℚ K = 2)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite)
    (x y z : (S.integer K)ˣ) :
    ∃ β : primesBelow hS_fin → Fin 5, ∀ 𝔭 ∈ S,
      ord 𝔭 ((primeMultiPow hS_fin (fun i ↦ (β i).1) : K) * ((x : S.integer K) : K)) ≠ 0 ∧
      ord 𝔭 ((primeMultiPow hS_fin (fun i ↦ (β i).1) : K) * ((z : S.integer K) : K)) ≠
        ord 𝔭 ((y : S.integer K) : K) :=
  exists_multiIndex_fin5_ord_ne hK hS_fin
    (Subtype.coe_ne_coe.mpr x.ne_zero)
    (Subtype.coe_ne_coe.mpr y.ne_zero)
    (Subtype.coe_ne_coe.mpr z.ne_zero)

/-- **Multi-index valuation avoidance over `Fin 7`**: in a quadratic field `K`, for any finite set
`S` of height-one primes of `𝓞 K` and any nonzero `x y w : K`, there exists a multi-index
`α : primesBelow hS_fin → Fin 7` such that for every `𝔭 ∈ S`,
`ord 𝔭 ((primeMultiPow hS_fin (fun i ↦ (α i).1) : K) * x) ≠ 0`,
`ord 𝔭 (((primeMultiPow hS_fin (fun i ↦ (α i).1) : K) ^ 2) * y) ≠ 0`, and
`ord 𝔭 ((primeMultiPow hS_fin (fun i ↦ (α i).1) : K) * x) ≠ ord 𝔭 w`. -/
theorem exists_multiIndex_fin7_ord_ne (hK : Module.finrank ℚ K = 2)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite)
    {x y w : K} (hx : x ≠ 0) (hy : y ≠ 0) (hw : w ≠ 0) :
    ∃ α : primesBelow hS_fin → Fin 7, ∀ 𝔭 ∈ S,
      ord 𝔭 ((primeMultiPow hS_fin (fun i ↦ (α i).1) : K) * x) ≠ 0 ∧
      ord 𝔭 (((primeMultiPow hS_fin (fun i ↦ (α i).1) : K) ^ 2) * y) ≠ 0 ∧
      ord 𝔭 ((primeMultiPow hS_fin (fun i ↦ (α i).1) : K) * x) ≠ ord 𝔭 w := by
  classical
  let r : K := x / w
  have hr : r ≠ 0 := div_ne_zero hx hw
  have hlocal : ∀ p : primesBelow hS_fin, ∃ a : Fin 7,
      ∀ 𝔭 ∈ S, ((p : ℕ) : 𝓞 K) ∈ 𝔭.asIdeal →
        ((a : ℕ) : ℤ) * (𝔭.asIdeal.ramificationIdx ℤ : ℤ) + ord 𝔭 x ≠ 0 ∧
        ((a : ℕ) : ℤ) * (2 * (𝔭.asIdeal.ramificationIdx ℤ : ℤ)) + ord 𝔭 y ≠ 0 ∧
        ((a : ℕ) : ℤ) * (𝔭.asIdeal.ramificationIdx ℤ : ℤ) + ord 𝔭 r ≠ 0 := by
    intro p
    have hp_prime : (p : ℕ).Prime := ((mem_primesBelow_iff hS_fin).mp p.2).1
    let P := hS_fin.toFinset.filter fun 𝔭 => ((p : ℕ) : 𝓞 K) ∈ 𝔭.asIdeal
    let F₁ : HeightOneSpectrum (𝓞 K) → Finset (Fin 7) := fun 𝔭 =>
      {a : Fin 7 | ((a : ℕ) : ℤ) * (𝔭.asIdeal.ramificationIdx ℤ : ℤ) + ord 𝔭 x = 0}
    let F₂ : HeightOneSpectrum (𝓞 K) → Finset (Fin 7) := fun 𝔭 =>
      {a : Fin 7 | ((a : ℕ) : ℤ) * (2 * (𝔭.asIdeal.ramificationIdx ℤ : ℤ)) + ord 𝔭 y = 0}
    let F₃ : HeightOneSpectrum (𝓞 K) → Finset (Fin 7) := fun 𝔭 =>
      {a : Fin 7 | ((a : ℕ) : ℤ) * (𝔭.asIdeal.ramificationIdx ℤ : ℤ) + ord 𝔭 r = 0}
    let bad : Finset (Fin 7) := P.biUnion fun 𝔭 => (F₁ 𝔭 ∪ F₂ 𝔭) ∪ F₃ 𝔭
    have hcard_bad : bad.card ≤ 6 := by
      calc bad.card ≤ ∑ 𝔭 ∈ P, ((F₁ 𝔭 ∪ F₂ 𝔭) ∪ F₃ 𝔭).card := Finset.card_biUnion_le
        _ ≤ ∑ _𝔭 ∈ P, 3 := by
          refine Finset.sum_le_sum fun 𝔭 _ => ?_
          have _ : 𝔭.asIdeal.IsPrime := 𝔭.isPrime
          have he_pos : 0 < (𝔭.asIdeal.ramificationIdx ℤ : ℤ) :=
            Nat.cast_pos.mpr (Ideal.ramificationIdx_pos ℤ 𝔭.asIdeal)
          have h2e_pos : 0 < 2 * (𝔭.asIdeal.ramificationIdx ℤ : ℤ) := by omega
          have h1 : (F₁ 𝔭).card ≤ 1 := card_filter_mul_add_eq_zero_le_one 7 he_pos (ord 𝔭 x)
          have h2 : (F₂ 𝔭).card ≤ 1 := card_filter_mul_add_eq_zero_le_one 7 h2e_pos (ord 𝔭 y)
          have h3 : (F₃ 𝔭).card ≤ 1 := card_filter_mul_add_eq_zero_le_one 7 he_pos (ord 𝔭 r)
          have hu1 := Finset.card_union_le (F₁ 𝔭 ∪ F₂ 𝔭) (F₃ 𝔭)
          have hu2 := Finset.card_union_le (F₁ 𝔭) (F₂ 𝔭)
          omega
        _ = P.card * 3 := by simp
        _ ≤ 2 * 3 := Nat.mul_le_mul_right 3 (card_primesInSOver_le_two hK hS_fin hp_prime)
    have hlt_univ : bad.card < (Finset.univ : Finset (Fin 7)).card := by simp; omega
    obtain ⟨a, _, ha_notMem⟩ := Finset.exists_mem_notMem_of_card_lt_card hlt_univ
    refine ⟨a, fun 𝔭 h𝔭S hmem => ?_⟩
    have h𝔭P : 𝔭 ∈ P := Finset.mem_filter.mpr ⟨hS_fin.mem_toFinset.mpr h𝔭S, hmem⟩
    refine ⟨fun h0 => ha_notMem ?_, fun h0 => ha_notMem ?_, fun h0 => ha_notMem ?_⟩
    · exact Finset.mem_biUnion.mpr
        ⟨𝔭, h𝔭P, Finset.mem_union_left _ (Finset.mem_union_left _ (by simpa [F₁] using h0))⟩
    · exact Finset.mem_biUnion.mpr
        ⟨𝔭, h𝔭P, Finset.mem_union_left _ (Finset.mem_union_right _ (by simpa [F₂] using h0))⟩
    · exact Finset.mem_biUnion.mpr
        ⟨𝔭, h𝔭P, Finset.mem_union_right _ (by simpa [F₃] using h0)⟩
  choose α hα using hlocal
  refine ⟨α, fun 𝔭 h𝔭S => ?_⟩
  let p₀ : primesBelow hS_fin := ⟨primeBelow 𝔭, primeBelow_mem_primesBelow hS_fin h𝔭S⟩
  have hp_ne : (primeMultiPow hS_fin (fun i => (α i).1) : K) ≠ 0 :=
    Nat.cast_ne_zero.mpr (primeMultiPow_ne_zero hS_fin _)
  obtain ⟨hne1, hne2, hne3⟩ := hα p₀ 𝔭 h𝔭S (natCast_primeBelow_mem 𝔭)
  refine ⟨?_, ?_, ?_⟩
  · rw [ord_mul 𝔭 hp_ne hx, ord_primeMultiPow_of_mem hS_fin _ h𝔭S]
    exact hne1
  · rw [ord_mul 𝔭 (pow_ne_zero 2 hp_ne) hy, ord_pow 𝔭 hp_ne 2,
      ord_primeMultiPow_of_mem hS_fin _ h𝔭S]
    intro h0
    apply hne2
    have h0' : (2 : ℤ) * (((α p₀ : ℕ) : ℤ) * (𝔭.asIdeal.ramificationIdx ℤ : ℤ)) +
        ord 𝔭 y = 0 := by
      simpa [p₀] using h0
    linarith
  · intro heq
    apply hne3
    have hdiv : ord 𝔭 (((primeMultiPow hS_fin (fun i => (α i).1) : K) * x) / w) = 0 := by
      rw [ord_div 𝔭 (mul_ne_zero hp_ne hx) hw, heq, sub_self]
    have hmul_div : ((primeMultiPow hS_fin (fun i => (α i).1) : K) * x) / w =
        (primeMultiPow hS_fin (fun i => (α i).1) : K) * r := mul_div_assoc _ x w
    rw [hmul_div, ord_mul 𝔭 hp_ne hr, ord_primeMultiPow_of_mem hS_fin _ h𝔭S] at hdiv
    exact hdiv

/-- Specialization of `exists_multiIndex_fin7_ord_ne` to nonzero `S`-integers `x, y` and an
`S`-unit `w`. -/
theorem exists_multiIndex_fin7_sInteger (hK : Module.finrank ℚ K = 2)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite)
    {x y : S.integer K} (hx : x ≠ 0) (hy : y ≠ 0) (w : (S.integer K)ˣ) :
    ∃ α : primesBelow hS_fin → Fin 7, ∀ 𝔭 ∈ S,
      ord 𝔭 ((primeMultiPow hS_fin (fun i ↦ (α i).1) : K) * (x : K)) ≠ 0 ∧
      ord 𝔭 (((primeMultiPow hS_fin (fun i ↦ (α i).1) : K) ^ 2) * (y : K)) ≠ 0 ∧
      ord 𝔭 ((primeMultiPow hS_fin (fun i ↦ (α i).1) : K) * (x : K)) ≠
        ord 𝔭 ((w : S.integer K) : K) :=
  exists_multiIndex_fin7_ord_ne hK hS_fin
    (Subtype.coe_ne_coe.mpr hx)
    (Subtype.coe_ne_coe.mpr hy)
    (Subtype.coe_ne_coe.mpr w.ne_zero)

end PrimesBelowAndMultiPow

/-! ### Mutual divisibility and characterization of `S`-unit multiplication -/

section UnitMultiplication

/-- Mutual divisibility predicate `a ∣ b ∧ b ∣ a` in a monoid. -/
@[expose] def IsAssociatePair {R : Type*} [Monoid R] (a b : R) : Prop :=
  a ∣ b ∧ b ∣ a

/-- Unfolding equation for `IsAssociatePair`. -/
theorem isAssociatePair_def {R : Type*} [Monoid R] (a b : R) :
    IsAssociatePair a b = (a ∣ b ∧ b ∣ a) := rfl

/-- `IsAssociatePair a b` holds if and only if `a ∣ b ∧ b ∣ a`. -/
@[simp, grind =]
theorem isAssociatePair_iff {R : Type*} [Monoid R] {a b : R} :
    IsAssociatePair a b ↔ a ∣ b ∧ b ∣ a := Iff.rfl

/-- Reflexivity of `IsAssociatePair`. -/
theorem isAssociatePair_refl {R : Type*} [Monoid R] (a : R) : IsAssociatePair a a :=
  ⟨dvd_rfl, dvd_rfl⟩

/-- Symmetry of `IsAssociatePair`. -/
theorem IsAssociatePair.symm {R : Type*} [Monoid R] {a b : R} (h : IsAssociatePair a b) :
    IsAssociatePair b a :=
  ⟨h.2, h.1⟩

/-- Transitivity of `IsAssociatePair`. -/
theorem IsAssociatePair.trans {R : Type*} [Monoid R] {a b c : R}
    (hab : IsAssociatePair a b) (hbc : IsAssociatePair b c) : IsAssociatePair a c :=
  ⟨hab.1.trans hbc.1, hbc.2.trans hab.2⟩

/-- Over a left-cancellative monoid with zero, `IsAssociatePair a b` is equivalent to
`Associated a b`. -/
theorem isAssociatePair_iff_associated {R : Type*} [MonoidWithZero R] [IsLeftCancelMulZero R]
    {a b : R} :
    IsAssociatePair a b ↔ Associated a b :=
  dvd_dvd_iff_associated

variable {K : Type*} [Field K] [NumberField K]

/-- **Algebraic characterization of multiplication on `S`-units**: over an imaginary quadratic
field `K` with a finite set `S` of height-one primes of `𝓞 K` and `Nat.card (𝓞 K)ˣ + 1` pairwise
distinct rational primes `q_i` avoiding `S`, three `S`-integers `x, y, z` satisfy
`IsUnit x ∧ IsUnit y ∧ z = x * y` if and only if `x ∣ 1`, `y ∣ 1`, `z ∣ 1`, and for all
`α : primesBelow hS_fin → Fin 5` and `i : Fin (Nat.card (𝓞 K)ˣ + 1)`, the sums
`p^α * x + q_i` and `p^α * z + q_i * y` are mutually divisible in `S.integer K`. -/
theorem unitMulCond_iff [IsTotallyComplex K] (hK : Module.finrank ℚ K = 2)
    {S : Set (HeightOneSpectrum (𝓞 K))} (hS_fin : S.Finite)
    {q : Fin (Nat.card (𝓞 K)ˣ + 1) → ℕ} (hq_inj : Function.Injective q)
    (hq_prime : ∀ i, (q i).Prime) (hq_ord : ∀ i, ∀ 𝔭 ∈ S, ord 𝔭 (q i : K) = 0)
    {x y z : S.integer K} :
    (IsUnit x ∧ IsUnit y ∧ z = x * y) ↔
      (x ∣ 1 ∧ y ∣ 1 ∧ z ∣ 1 ∧
        ∀ (α : primesBelow hS_fin → Fin 5) (i : Fin (Nat.card (𝓞 K)ˣ + 1)),
          IsAssociatePair
            ((primeMultiPow hS_fin (fun j ↦ (α j).1) : S.integer K) * x + (q i : S.integer K))
            ((primeMultiPow hS_fin (fun j ↦ (α j).1) : S.integer K) * z +
              (q i : S.integer K) * y)) := by
  constructor
  · rintro ⟨hx, hy, rfl⟩
    refine ⟨isUnit_iff_dvd_one.mp hx, isUnit_iff_dvd_one.mp hy,
      isUnit_iff_dvd_one.mp (hx.mul hy), fun α i => ?_⟩
    let uy : (S.integer K)ˣ := hy.unit
    have huy : (uy : S.integer K) = y := hy.unit_spec
    let A : S.integer K :=
      (primeMultiPow hS_fin (fun j => (α j).1) : S.integer K) * x + (q i : S.integer K)
    have hB : (primeMultiPow hS_fin (fun j => (α j).1) : S.integer K) * (x * y) +
        (q i : S.integer K) * y = A * y := by
      simp only [A]; ring
    rw [hB, isAssociatePair_iff_associated]
    exact ⟨uy, by rw [huy]⟩
  · rintro ⟨hx_dvd, hy_dvd, hz_dvd, hassoc⟩
    have hx : IsUnit x := isUnit_iff_dvd_one.mpr hx_dvd
    have hy : IsUnit y := isUnit_iff_dvd_one.mpr hy_dvd
    have hz : IsUnit z := isUnit_iff_dvd_one.mpr hz_dvd
    refine ⟨hx, hy, ?_⟩
    let ux : (S.integer K)ˣ := hx.unit
    let uy : (S.integer K)ˣ := hy.unit
    let uz : (S.integer K)ˣ := hz.unit
    obtain ⟨β, hβ⟩ := exists_multiIndex_fin5_sUnit hK hS_fin ux uy uz
    have hx_coe : ((ux : S.integer K) : K) = (x : K) := congrArg Subtype.val hx.unit_spec
    have hy_coe : ((uy : S.integer K) : K) = (y : K) := congrArg Subtype.val hy.unit_spec
    have hz_coe : ((uz : S.integer K) : K) = (z : K) := congrArg Subtype.val hz.unit_spec
    let Pβ : ℕ := primeMultiPow hS_fin (fun j => (β j).1)
    have hPβ_ne_K : (Pβ : K) ≠ 0 := Nat.cast_ne_zero.mpr (primeMultiPow_ne_zero hS_fin _)
    have hPβ_ne_S : (Pβ : S.integer K) ≠ 0 := Subtype.coe_ne_coe.mp hPβ_ne_K
    have hxK_ne : (x : K) ≠ 0 := Subtype.coe_ne_coe.mpr hx.ne_zero
    have hyK_ne : (y : K) ≠ 0 := Subtype.coe_ne_coe.mpr hy.ne_zero
    have hzK_ne : (z : K) ≠ 0 := Subtype.coe_ne_coe.mpr hz.ne_zero
    let A : Fin (Nat.card (𝓞 K)ˣ + 1) → S.integer K := fun i =>
      (Pβ : S.integer K) * x + (q i : S.integer K)
    let B : Fin (Nat.card (𝓞 K)ˣ + 1) → S.integer K := fun i =>
      (Pβ : S.integer K) * z + (q i : S.integer K) * y
    have hAB_assoc : ∀ i, Associated (B i) (A i) := fun i =>
      (isAssociatePair_iff_associated.mp (hassoc β i)).symm
    choose u hu_eq using hAB_assoc
    have hA_ord : ∀ (i : Fin (Nat.card (𝓞 K)ˣ + 1)), ∀ 𝔭 ∈ S,
        (A i : K) ≠ 0 ∧ ord 𝔭 (A i : K) = min (ord 𝔭 ((Pβ : K) * (x : K))) 0 := by
      intro i 𝔭 h𝔭
      have hqK_ne : (q i : K) ≠ 0 := Nat.cast_ne_zero.mpr (hq_prime i).ne_zero
      have hne_ord : ord 𝔭 ((Pβ : K) * (x : K)) ≠ ord 𝔭 (q i : K) := by
        rw [hq_ord i 𝔭 h𝔭]
        simpa [Pβ, hx_coe] using (hβ 𝔭 h𝔭).1
      have hmin := ord_add_eq_min_of_ne 𝔭 (mul_ne_zero hPβ_ne_K hxK_ne) hqK_ne hne_ord
      rw [hq_ord i 𝔭 h𝔭] at hmin
      exact hmin
    have hB_ord : ∀ (i : Fin (Nat.card (𝓞 K)ˣ + 1)), ∀ 𝔭 ∈ S,
        (B i : K) ≠ 0 ∧ ord 𝔭 (B i : K) = min (ord 𝔭 ((Pβ : K) * (z : K))) (ord 𝔭 (y : K)) := by
      intro i 𝔭 h𝔭
      have hqK_ne : (q i : K) ≠ 0 := Nat.cast_ne_zero.mpr (hq_prime i).ne_zero
      have hqy_ord : ord 𝔭 ((q i : K) * (y : K)) = ord 𝔭 (y : K) := by
        rw [ord_mul 𝔭 hqK_ne hyK_ne, hq_ord i 𝔭 h𝔭, zero_add]
      have hne_ord : ord 𝔭 ((Pβ : K) * (z : K)) ≠ ord 𝔭 ((q i : K) * (y : K)) := by
        rw [hqy_ord]
        simpa [Pβ, hy_coe, hz_coe] using (hβ 𝔭 h𝔭).2
      have hmin := ord_add_eq_min_of_ne 𝔭 (mul_ne_zero hPβ_ne_K hzK_ne)
        (mul_ne_zero hqK_ne hyK_ne) hne_ord
      rw [hqy_ord] at hmin
      exact hmin
    have hu_ord_indep : ∀ (i : Fin (Nat.card (𝓞 K)ˣ + 1)), ∀ 𝔭 ∈ S,
        ord 𝔭 ((u i : S.integer K) : K) =
          min (ord 𝔭 ((Pβ : K) * (x : K))) 0 -
            min (ord 𝔭 ((Pβ : K) * (z : K))) (ord 𝔭 (y : K)) := by
      intro i 𝔭 h𝔭
      have hBi_ne : (B i : K) ≠ 0 := (hB_ord i 𝔭 h𝔭).1
      have hui_ne : ((u i : S.integer K) : K) ≠ 0 := Subtype.coe_ne_coe.mpr (u i).ne_zero
      have hmulK : (B i : K) * ((u i : S.integer K) : K) = (A i : K) :=
        congrArg Subtype.val (hu_eq i)
      have hord_mul : ord 𝔭 (B i : K) + ord 𝔭 ((u i : S.integer K) : K) = ord 𝔭 (A i : K) := by
        rw [← ord_mul 𝔭 hBi_ne hui_ne, hmulK]
      rw [(hA_ord i 𝔭 h𝔭).2, (hB_ord i 𝔭 h𝔭).2] at hord_mul
      omega
    have hdiff_unit : ∀ i : Fin (Nat.card (𝓞 K)ˣ + 1), ∃ w : (𝓞 K)ˣ,
        (u i : S.integer K) = algebraMap (𝓞 K) (S.integer K) (w : 𝓞 K) * (u 0 : S.integer K) := by
      intro i
      refine exists_ringOfIntegers_unit_mul_eq_of_ord_eq fun 𝔭 h𝔭 => ?_
      rw [hu_ord_indep i 𝔭 h𝔭, hu_ord_indep 0 𝔭 h𝔭]
    choose w hw_eq using hdiff_unit
    classical
    have _ : Finite (𝓞 K)ˣ := finite_units_ringOfIntegers hK
    let _ : Fintype (𝓞 K)ˣ := Fintype.ofFinite (𝓞 K)ˣ
    have hcard_lt : Fintype.card (𝓞 K)ˣ < Fintype.card (Fin (Nat.card (𝓞 K)ˣ + 1)) := by
      rw [Fintype.card_fin, ← Nat.card_eq_fintype_card]
      omega
    obtain ⟨i, j, hij_ne, hwij⟩ := Fintype.exists_ne_map_eq_of_card_lt w hcard_lt
    have hu_ij : (u i : S.integer K) = (u j : S.integer K) := by
      rw [hw_eq i, hw_eq j, hwij]
    have hsub_eq : ((q i : S.integer K) - (q j : S.integer K)) * 1 =
        ((q i : S.integer K) - (q j : S.integer K)) * (y * (u i : S.integer K)) := by
      have hi_eq : B i * (u i : S.integer K) = A i := hu_eq i
      have hj_eq : B j * (u i : S.integer K) = A j := by rw [hu_ij]; exact hu_eq j
      calc ((q i : S.integer K) - (q j : S.integer K)) * 1
          = A i - A j := by simp only [A]; ring
        _ = B i * (u i : S.integer K) - B j * (u i : S.integer K) := by rw [hi_eq, hj_eq]
        _ = ((q i : S.integer K) - (q j : S.integer K)) * (y * (u i : S.integer K)) := by
          simp only [B]; ring
    have hq_sub_ne : (q i : S.integer K) - (q j : S.integer K) ≠ 0 := by
      intro h0
      have heqK : ((q i : ℕ) : K) = ((q j : ℕ) : K) :=
        sub_eq_zero.mp (congrArg Subtype.val h0)
      exact hij_ne (hq_inj (Nat.cast_injective heqK))
    have hyu_one : y * (u i : S.integer K) = 1 :=
      (mul_left_cancel₀ hq_sub_ne hsub_eq).symm
    have hPz_eq : (Pβ : S.integer K) * z = (Pβ : S.integer K) * (x * y) := by
      have hi_mul : (B i * (u i : S.integer K)) * y = A i * y :=
        congrArg (· * y) (hu_eq i)
      have hB_simp : (B i * (u i : S.integer K)) * y = B i := by
        calc (B i * (u i : S.integer K)) * y
            = B i * ((u i : S.integer K) * y) := mul_assoc _ _ _
          _ = B i * (y * (u i : S.integer K)) := by rw [mul_comm (u i : S.integer K) y]
          _ = B i * 1 := by rw [hyu_one]
          _ = B i := mul_one _
      rw [hB_simp] at hi_mul
      linear_combination hi_mul
    exact mul_left_cancel₀ hPβ_ne_S hPz_eq

/-! ### Iterated unit-power chains and infinite-order `S`-unit characterization -/

/-- For `0 < n` in any monoid `R`, `IsUnit x ∧ z = x ^ (n + 1)` holds if and only if there is a
chain `w : Fin (n + 1) → R` starting at `x`, ending at `z`, and satisfying the unit-multiplication
step `IsUnit (w j.castSucc) ∧ IsUnit x ∧ w j.succ = w j.castSucc * x` at every `j : Fin n`. -/
theorem isUnit_and_eq_pow_iff_chain {R : Type*} [Monoid R] {n : ℕ} (hn : 0 < n) (x z : R) :
    (IsUnit x ∧ z = x ^ (n + 1)) ↔
      ∃ w : Fin (n + 1) → R, w 0 = x ∧ w (Fin.last n) = z ∧
        ∀ j : Fin n, IsUnit (w j.castSucc) ∧ IsUnit x ∧ w j.succ = w j.castSucc * x := by
  constructor
  · rintro ⟨hx, rfl⟩
    refine ⟨fun k => x ^ ((k : ℕ) + 1), pow_one x, rfl, fun j => ?_⟩
    refine ⟨hx.pow _, hx, ?_⟩
    dsimp only
    rw [Fin.val_succ, Fin.val_castSucc, pow_succ]
  · rintro ⟨w, hw0, hwn, hstep⟩
    have hx : IsUnit x := (hstep ⟨0, hn⟩).2.1
    have hw_pow : ∀ (k : ℕ) (hk : k < n + 1), w ⟨k, hk⟩ = x ^ (k + 1) := by
      intro k
      induction k with
      | zero =>
        intro hk
        have h0 : (⟨0, hk⟩ : Fin (n + 1)) = 0 := rfl
        rw [h0, hw0, pow_one]
      | succ k ih =>
        intro hk1
        have hk : k < n := Nat.lt_of_succ_lt_succ hk1
        let j : Fin n := ⟨k, hk⟩
        have hjsucc : j.succ = ⟨k + 1, hk1⟩ := rfl
        have hjcast : j.castSucc = ⟨k, Nat.lt_succ_of_lt hk⟩ := rfl
        rw [← hjsucc, (hstep j).2.2, hjcast, ih (Nat.lt_succ_of_lt hk), ← pow_succ]
    refine ⟨hx, ?_⟩
    rw [← hwn]
    exact hw_pow n (Nat.lt_succ_self n)

/-- Unconditional form of `isUnit_and_eq_pow_iff_chain` valid for every `n : ℕ` (including `n = 0`)
over a commutative monoid by including `x ∣ 1`. -/
theorem isUnit_and_eq_pow_iff_dvd_one_and_chain {R : Type*} [CommMonoid R] (n : ℕ) (x z : R) :
    (IsUnit x ∧ z = x ^ (n + 1)) ↔
      (x ∣ 1 ∧ ∃ w : Fin (n + 1) → R, w 0 = x ∧ w (Fin.last n) = z ∧
        ∀ j : Fin n, IsUnit (w j.castSucc) ∧ IsUnit x ∧ w j.succ = w j.castSucc * x) := by
  rcases Nat.eq_zero_or_pos n with rfl | hn
  · constructor
    · rintro ⟨hx, rfl⟩
      exact ⟨isUnit_iff_dvd_one.mp hx, fun _ => x, rfl, (pow_one x).symm, fun j => Fin.elim0 j⟩
    · rintro ⟨hx_dvd, w, hw0, hw_last, _⟩
      have hlast0 : (Fin.last 0 : Fin 1) = 0 := rfl
      rw [hlast0, hw0] at hw_last
      exact ⟨isUnit_iff_dvd_one.mpr hx_dvd, hw_last.symm.trans (pow_one x).symm⟩
  · rw [isUnit_and_eq_pow_iff_chain hn]
    constructor
    · rintro ⟨w, hw0, hwn, hstep⟩
      exact ⟨isUnit_iff_dvd_one.mp (hstep ⟨0, hn⟩).2.1, w, hw0, hwn, hstep⟩
    · exact And.right

/-- Every number field `K` has `2 ≤ NumberField.Units.torsionOrder K`, since `1` and `-1` are
distinct torsion units of `𝓞 K`. -/
theorem two_le_torsionOrder : 2 ≤ NumberField.Units.torsionOrder K := by
  have hneg_mem : (-1 : (𝓞 K)ˣ) ∈ NumberField.Units.torsion K := by
    rw [NumberField.Units.torsion, CommGroup.mem_torsion, isOfFinOrder_iff_pow_eq_one]
    exact ⟨2, zero_lt_two, by ext; simp⟩
  let t₁ : NumberField.Units.torsion K := 1
  let t₂ : NumberField.Units.torsion K := ⟨-1, hneg_mem⟩
  have hne : t₁ ≠ t₂ := by
    intro heq
    have hK_eq : ((1 : (𝓞 K)ˣ) : K) = ((-1 : (𝓞 K)ˣ) : K) :=
      congrArg (fun t : NumberField.Units.torsion K => ((t.1 : (𝓞 K)ˣ) : K)) heq
    rw [NumberField.Units.coe_one, NumberField.Units.coe_neg_one] at hK_eq
    norm_num at hK_eq
  let _ : Fintype (NumberField.Units.torsion K) := Fintype.ofFinite _
  rw [NumberField.Units.torsionOrder, Nat.card_eq_fintype_card]
  exact Fintype.one_lt_card_iff.mpr ⟨t₁, t₂, hne⟩

/-- An `S`-integer `u` is an `S`-unit of infinite multiplicative order if and only if `IsUnit u`
and `u ^ (NumberField.Units.torsionOrder K) - 1 ≠ 0`. -/
theorem exists_isUnit_not_isOfFinOrder_iff {S : Set (HeightOneSpectrum (𝓞 K))}
    (u : S.integer K) :
    (∃ hu : IsUnit u, ¬ IsOfFinOrder hu.unit) ↔
      (IsUnit u ∧ u ^ NumberField.Units.torsionOrder K - 1 ≠ 0) := by
  constructor
  · rintro ⟨hu, hinf⟩
    refine ⟨hu, ?_⟩
    have h := (not_isOfFinOrder_sUnit_iff hu.unit).mp hinf
    rwa [hu.unit_spec] at h
  · rintro ⟨hu, hne⟩
    refine ⟨hu, (not_isOfFinOrder_sUnit_iff hu.unit).mpr ?_⟩
    rwa [hu.unit_spec]

/-- Characterization of `{u : S.integer K | ∃ hu : IsUnit u, ¬ IsOfFinOrder hu.unit}` via an
iterated unit-multiplication chain of length `NumberField.Units.torsionOrder K - 1` and a nonzero
witness `d = u ^ (torsionOrder K) - 1`. -/
theorem exists_isUnit_not_isOfFinOrder_iff_chain {S : Set (HeightOneSpectrum (𝓞 K))}
    (u : S.integer K) :
    (∃ hu : IsUnit u, ¬ IsOfFinOrder hu.unit) ↔
      ∃ (w : Fin (NumberField.Units.torsionOrder K - 1 + 1) → S.integer K) (d : S.integer K),
        w 0 = u ∧ w (Fin.last (NumberField.Units.torsionOrder K - 1)) = d + 1 ∧ d ≠ 0 ∧
        ∀ j : Fin (NumberField.Units.torsionOrder K - 1),
          IsUnit (w j.castSucc) ∧ IsUnit u ∧ w j.succ = w j.castSucc * u := by
  have h2 := two_le_torsionOrder (K := K)
  let n : ℕ := NumberField.Units.torsionOrder K - 1
  have hn_pos : 0 < n := by omega
  have hn_eq : n + 1 = NumberField.Units.torsionOrder K := by omega
  rw [exists_isUnit_not_isOfFinOrder_iff]
  change (IsUnit u ∧ u ^ (NumberField.Units.torsionOrder K) - 1 ≠ 0) ↔
    ∃ (w : Fin (n + 1) → S.integer K) (d : S.integer K),
      w 0 = u ∧ w (Fin.last n) = d + 1 ∧ d ≠ 0 ∧
      ∀ j : Fin n, IsUnit (w j.castSucc) ∧ IsUnit u ∧ w j.succ = w j.castSucc * u
  rw [← hn_eq]
  constructor
  · rintro ⟨hu, hne⟩
    obtain ⟨w, hw0, hwn, hstep⟩ := (isUnit_and_eq_pow_iff_chain hn_pos u (u ^ (n + 1))).mp ⟨hu, rfl⟩
    refine ⟨w, u ^ (n + 1) - 1, hw0, ?_, hne, hstep⟩
    rw [hwn, sub_add_cancel]
  · rintro ⟨w, d, hw0, hwn, hd_ne, hstep⟩
    obtain ⟨hu, hd_eq⟩ := (isUnit_and_eq_pow_iff_chain hn_pos u (d + 1)).mpr ⟨w, hw0, hwn, hstep⟩
    refine ⟨hu, ?_⟩
    rw [← hd_eq, add_sub_cancel_right]
    exact hd_ne

/-- Combined divisibility and addition characterization of infinite-order `S`-units on an
imaginary quadratic field, eliminating all multiplication steps via `unitMulCond_iff`. -/
theorem exists_isUnit_not_isOfFinOrder_iff_divCond [IsTotallyComplex K]
    (hK : Module.finrank ℚ K = 2) {S : Set (HeightOneSpectrum (𝓞 K))}
    (hS_fin : S.Finite)
    {q : Fin (Nat.card (𝓞 K)ˣ + 1) → ℕ} (hq_inj : Function.Injective q)
    (hq_prime : ∀ i, (q i).Prime) (hq_ord : ∀ i, ∀ 𝔭 ∈ S, ord 𝔭 (q i : K) = 0)
    (u : S.integer K) :
    (∃ hu : IsUnit u, ¬ IsOfFinOrder hu.unit) ↔
      ∃ (w : Fin (NumberField.Units.torsionOrder K - 1 + 1) → S.integer K) (d : S.integer K),
        w 0 = u ∧ w (Fin.last (NumberField.Units.torsionOrder K - 1)) = d + 1 ∧ d ≠ 0 ∧
        ∀ j : Fin (NumberField.Units.torsionOrder K - 1),
          w j.castSucc ∣ 1 ∧ u ∣ 1 ∧ w j.succ ∣ 1 ∧
          ∀ (α : primesBelow hS_fin → Fin 5) (i : Fin (Nat.card (𝓞 K)ˣ + 1)),
            IsAssociatePair
              ((primeMultiPow hS_fin (fun l ↦ (α l).1) : S.integer K) * w j.castSucc +
                (q i : S.integer K))
              ((primeMultiPow hS_fin (fun l ↦ (α l).1) : S.integer K) * w j.succ +
                (q i : S.integer K) * u) := by
  rw [exists_isUnit_not_isOfFinOrder_iff_chain]
  refine exists_congr fun w => exists_congr fun d => and_congr_right fun _ =>
    and_congr_right fun _ => and_congr_right fun _ => forall_congr' fun j => ?_
  exact unitMulCond_iff hK hS_fin hq_inj hq_prime hq_ord

end UnitMultiplication

/-! ### Canonical benchmark verification on `ℚ(i)` -/

section GaussianBenchmark

/-- On `ℚ(i)` (`GaussianField`), the unit group `(𝓞 GaussianField)ˣ` has cardinality `4`. -/
theorem card_units_ringOfIntegers_gaussianField :
    Nat.card (𝓞 GaussianField)ˣ = 4 := by
  have _ : IsTotallyComplex GaussianField := gaussianField_isTotallyComplex
  have hsf : Squarefree (-(1 : ℕ) : ℤ) := fun x hx =>
    isUnit_of_mul_isUnit_left (isUnit_of_dvd_unit hx isUnit_one.neg)
  simpa using TauCeti.NumberField.Units.card_units_of_isTotallyComplex
    gaussianField_finrank_eq_two
    (QuadraticAlgebra.minpoly_integralSqrt_omega (d := (-(1 : ℕ) : ℤ)))
    hsf

/-- Joint hypothesis non-vacuity for `unitMulCond_iff` on `ℚ(i)` at `S = {gaussianDyadicPrime}`. -/
theorem exists_unitMulCond_params_gaussian :
    let S : Set (HeightOneSpectrum (𝓞 GaussianField)) := {gaussianDyadicPrime}
    S.Finite ∧ S.Nonempty ∧
    ∃ q : Fin (Nat.card (𝓞 GaussianField)ˣ + 1) → ℕ,
      IsTotallyComplex GaussianField ∧
      Module.finrank ℚ GaussianField = 2 ∧
      Function.Injective q ∧
      (∀ i, (q i).Prime) ∧
      ∀ i, ∀ 𝔭 ∈ S, ord 𝔭 (q i : GaussianField) = 0 := by
  intro S
  have hS_fin : S.Finite := Set.finite_singleton gaussianDyadicPrime
  obtain ⟨q, hq_inj, hq_prime, hq_ord⟩ := exists_primes_avoiding_S hS_fin
    (Nat.card (𝓞 GaussianField)ˣ + 1)
  exact ⟨hS_fin, Set.singleton_nonempty _, q, gaussianField_isTotallyComplex,
    gaussianField_finrank_eq_two, hq_inj, hq_prime, hq_ord⟩

end GaussianBenchmark

end Papers.arxiv_2510_15758

end
