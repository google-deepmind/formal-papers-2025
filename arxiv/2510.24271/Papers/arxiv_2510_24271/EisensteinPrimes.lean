module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: P. L. Krapivsky, J. M. Luck, "Regularized
   products of Gauss and Eisenstein integers and primes", arXiv:2510.24271,
   https://arxiv.org/abs/2510.24271. Original paper copyright (c) 2025 the author(s), licensed
   under CC BY 4.0 (https://creativecommons.org/licenses/by/4.0/), provided without warranties
   (see https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.Zsqrtd.EisensteinPrimes
public import Papers.arxiv_2510_24271.Natural
public import Papers.arxiv_2510_24271.EisensteinZeta

import Mathlib.NumberTheory.EulerProduct.DirichletLSeries
import Mathlib.NumberTheory.LSeries.Deriv
import Mathlib.NumberTheory.LSeries.DirichletContinuation
import Mathlib.NumberTheory.LSeries.Nonvanishing

/-!
# Regularized Product of Eisenstein Primes

Formalization of Section 4.2 (and Equation (7) in Section 1) of P. L. Krapivsky and
J. M. Luck, "Regularized products of Gauss and Eisenstein integers and primes",
`arXiv:2510.24271` (`1.tex`), proved under standard Lean
axioms (`propext`, `Classical.choice`, `Quot.sound`):

1. **Eisenstein prime classification and multiplicities** (`1.tex` lines 568–584):
   infinitude of Eisenstein primes (`infinite_eisensteinPrimes`), canonical projection
   `eisensteinPrimeBase` to `Nat.Primes`, ramified correspondence (`1 - ω_tex` vs. `1 + ω`,
   multiplicity `6`), inert primes `q ≡ 2 (mod 3)` (multiplicity `6`), and split primes
   `p ≡ 1 (mod 3)` (`orbitFinset ρ ∪ orbitFinset (star ρ)`, multiplicity `12`).
2. **Eisenstein prime zeta `Z3`, typographical erratum, and sharp Euler product `boldZ3`**
   (`1.tex` lines 555–593): convergence and partial prime decomposition of `Z3`, divergence of
   the literal sum printed in `1.tex:565` (`not_summable_boldZ3_literal_sum`), and convergence
   and factorization `boldZ3 s = riemannZeta s ^ 6 * L3 s ^ 6 = (zeta3 s / 6) ^ 6`.
3. **Artin–Hasse / Möbius–Euler bridge** (`1.tex` line 563): exponential, real-power, and
   logarithmic-derivative Möbius identities relating `Z3` and `boldZ3`.
4. **Analytic continuation and `|Π_3| = |P_3|^{12}`** (`1.tex` lines 103–107, 592–608):
   analytic continuation `boldZ3Cont`, evaluation at `s = 0`,
   `eisensteinPrimeLogDerivReg = 12 * deriv zeta3 0`, and
   `eisensteinPrimeRegProdAbs = eisensteinIntRegProdAbs ^ 12`.

## Source correspondence

- `1.tex` (§1 eq. (7), lines 103–107; §4.2, lines 541–609).
- `1.tex` line 565 prints `\sum` instead of `\prod` in `\mathbf{Z}_3(s)`;
  `not_summable_boldZ3_literal_sum` records the divergence of the literal sum for `0 < s.re`,
  while `boldZ3` gives the intended Euler product.
-/

public section

namespace Papers.arxiv_2510_24271

open Complex Filter Topology
open QuadraticAlgebra (EisensteinInt)
open scoped QuadraticAlgebra LSeries.notation

/-! ### 1. Eisenstein prime classification and fiber multiplicities -/

private def pThree : Nat.Primes := ⟨3, Nat.prime_three⟩

private lemma two_le_natNorm_of_prime {z : EisensteinInt} (hz : Prime z) : 2 ≤ z.natNorm := by
  have h0 : z.natNorm ≠ 0 := mt EisensteinInt.natNorm_eq_zero_iff.mp hz.ne_zero
  have h1 : z.natNorm ≠ 1 := mt EisensteinInt.natNorm_eq_one_iff.mp hz.not_isUnit
  omega

private lemma natNorm_eq_of_associated {z w : EisensteinInt} (h : Associated z w) :
    z.natNorm = w.natNorm := by
  rcases h with ⟨u, rfl⟩
  rw [map_mul, EisensteinInt.natNorm_eq_one_iff.mpr u.isUnit, mul_one]

private lemma primes_mod_three_cases (p : Nat.Primes) :
    (p : ℕ) = 3 ∨ (p : ℕ) % 3 = 1 ∨ (p : ℕ) % 3 = 2 := by
  have hlt : (p : ℕ) % 3 = 0 ∨ (p : ℕ) % 3 = 1 ∨ (p : ℕ) % 3 = 2 := by omega
  rcases hlt with h0 | h1 | h2
  · exact Or.inl ((p.2.eq_one_or_self_of_dvd 3 (Nat.dvd_of_mod_eq_zero h0)).resolve_left
      (by decide)).symm
  · exact Or.inr (Or.inl h1)
  · exact Or.inr (Or.inr h2)

private lemma not_prime_sq {q : ℕ} (hq : q.Prime) : ¬ (q ^ 2).Prime := by
  intro hpr
  rcases (Nat.dvd_prime hpr).mp ⟨q, sq q⟩ with h1 | _
  · exact hq.ne_one h1
  · nlinarith [hq.two_le]

/-- There are infinitely many prime elements in `QuadraticAlgebra.EisensteinInt`. -/
theorem infinite_eisensteinPrimes : Infinite {z : EisensteinInt // Prime z} := by
  rw [← not_finite_iff_infinite]; intro _
  let : Fintype {z : EisensteinInt // Prime z} := Fintype.ofFinite _
  let N : ℕ := Finset.univ.sup fun z : {z : EisensteinInt // Prime z} ↦ z.1.natNorm
  obtain ⟨p, hpN, hp⟩ := Nat.exists_infinite_primes (N + 1)
  let := EisensteinInt.isDomain; let := EisensteinInt.uniqueFactorizationMonoid
  have hp0 : (p : EisensteinInt) ≠ 0 := Nat.cast_ne_zero.mpr hp.ne_zero
  have hpu : ¬ IsUnit (p : EisensteinInt) := by
    rw [← EisensteinInt.natNorm_eq_one_iff, EisensteinInt.natNorm_natCast]; nlinarith [hp.two_le]
  obtain ⟨z, hz_fac⟩ := UniqueFactorizationMonoid.exists_mem_factors hp0 hpu
  have hz_prime : Prime z := UniqueFactorizationMonoid.prime_of_factor z hz_fac
  obtain ⟨w, hw⟩ := UniqueFactorizationMonoid.dvd_of_mem_factors hz_fac
  obtain ⟨k, _, hzk⟩ := (Nat.dvd_prime_pow hp).mp
    (⟨w.natNorm, by rw [← map_mul, ← hw, EisensteinInt.natNorm_natCast]⟩ : z.natNorm ∣ p ^ 2)
  have hk_pos : 1 ≤ k := Nat.pos_of_ne_zero fun hk0 ↦ by
    rw [hk0, pow_zero] at hzk
    exact absurd hzk (mt EisensteinInt.natNorm_eq_one_iff.mp hz_prime.not_isUnit)
  have hp_le : p ≤ z.natNorm := hzk ▸ Nat.le_self_pow (by omega) p
  have hz_le_N : z.natNorm ≤ N :=
    Finset.le_sup (f := fun z : {z : EisensteinInt // Prime z} ↦ z.1.natNorm)
      (Finset.mem_univ (⟨z, hz_prime⟩ : {z : EisensteinInt // Prime z}))
  omega

/-- The element `1 - ω_tex = eisensteinCoordEquiv (1, -1)` is associated to `1 + ω`. -/
theorem associated_one_sub_omega_tex_one_add_omega :
    Associated (eisensteinCoordEquiv (1, -1)) (1 + (ω : EisensteinInt)) := by
  have hu : IsUnit (ω : EisensteinInt) := by
    rw [← EisensteinInt.mem_unitFinset_iff_isUnit]; decide
  refine ⟨hu.unit, ?_⟩
  rw [IsUnit.unit_spec, eisensteinCoordEquiv_apply]; ext <;> decide

/-- An Eisenstein integer has natural norm `3` iff it is associated to `1 + ω`. -/
theorem natNorm_eq_three_iff_associated_one_add_omega {z : EisensteinInt} :
    z.natNorm = 3 ↔ Associated z (1 + (ω : EisensteinInt)) := by
  refine ⟨fun hz ↦ EisensteinInt.associated_one_add_omega_of_norm_eq_three
      (by rw [← EisensteinInt.coe_natNorm, hz]; rfl),
    fun h ↦ (natNorm_eq_of_associated h).trans (by decide :
      EisensteinInt.natNorm (1 + (ω : EisensteinInt)) = 3)⟩

private lemma prime_of_natNorm_eq_three {z : EisensteinInt} (hz : z.natNorm = 3) : Prime z :=
  EisensteinInt.prime_of_prime_natNorm (hz ▸ Nat.prime_three)

/-- If `z : EisensteinInt` is prime and `z.natNorm` is not prime, then `z.natNorm.sqrt` is
prime. -/
theorem prime_sqrt_natNorm_of_prime {z : EisensteinInt} (hz : Prime z)
    (hnp : ¬ z.natNorm.Prime) : z.natNorm.sqrt.Prime := by
  rcases EisensteinInt.prime_classification hz with
    hram | ⟨q, hq, _, hassoc⟩ | ⟨p, hp, _, hnorm⟩
  · exact absurd (natNorm_eq_three_iff_associated_one_add_omega.mpr hram ▸ Nat.prime_three) hnp
  · rw [show z.natNorm = q ^ 2 by
      rw [natNorm_eq_of_associated hassoc, EisensteinInt.natNorm_natCast], sq, Nat.sqrt_eq]
    exact hq
  · exact absurd ((by rw [← Int.ofNat_inj, EisensteinInt.coe_natNorm, hnorm] : z.natNorm = p) ▸ hp)
      hnp

/-- Canonical projection sending each Eisenstein prime to the unique underlying rational prime
lying beneath it. -/
def eisensteinPrimeBase (z : {z : EisensteinInt // Prime z}) : Nat.Primes :=
  if h : z.1.natNorm.Prime then ⟨z.1.natNorm, h⟩
  else ⟨z.1.natNorm.sqrt, prime_sqrt_natNorm_of_prime z.2 h⟩

/-- Definitional formula for `eisensteinPrimeBase`. -/
theorem eisensteinPrimeBase_def :
    eisensteinPrimeBase = fun z : {z : EisensteinInt // Prime z} ↦
      if h : z.1.natNorm.Prime then ⟨z.1.natNorm, h⟩
      else ⟨z.1.natNorm.sqrt, prime_sqrt_natNorm_of_prime z.2 h⟩ := by rfl

/-- Underlying natural number value of `eisensteinPrimeBase z`. -/
@[simp] theorem coe_eisensteinPrimeBase (z : {z : EisensteinInt // Prime z}) :
    (eisensteinPrimeBase z : ℕ) =
      if z.1.natNorm.Prime then z.1.natNorm else z.1.natNorm.sqrt := by
  rw [eisensteinPrimeBase_def]; dsimp only
  by_cases h : z.1.natNorm.Prime <;> simp [h]

/-- Mutual exclusivity and norm formula in terms of `eisensteinPrimeBase`. -/
theorem natNorm_eisensteinPrimeBase (z : {z : EisensteinInt // Prime z}) :
    z.1.natNorm =
      if (eisensteinPrimeBase z : ℕ) % 3 = 2 then (eisensteinPrimeBase z : ℕ) ^ 2
      else (eisensteinPrimeBase z : ℕ) := by
  rcases EisensteinInt.prime_classification z.2 with
    hram | ⟨q, hq, hq3, hassoc⟩ | ⟨p, hp, _, hnorm⟩
  · have h3 := natNorm_eq_three_iff_associated_one_add_omega.mpr hram
    have hbase : (eisensteinPrimeBase z : ℕ) = 3 := by
      rw [coe_eisensteinPrimeBase, h3, ite_eq_left Nat.prime_three]
    rw [hbase, h3]; norm_num
  · have hq2 : z.1.natNorm = q ^ 2 := by
      rw [natNorm_eq_of_associated hassoc, EisensteinInt.natNorm_natCast]
    have hbase : (eisensteinPrimeBase z : ℕ) = q := by
      rw [coe_eisensteinPrimeBase, hq2, ite_eq_right (not_prime_sq hq), sq, Nat.sqrt_eq]
    rw [hbase, ite_eq_left hq3, hq2]
  · have hp_nat : z.1.natNorm = p := by rw [← Int.ofNat_inj, EisensteinInt.coe_natNorm, hnorm]
    have hbase : (eisensteinPrimeBase z : ℕ) = p := by
      rw [coe_eisensteinPrimeBase, hp_nat, ite_eq_left hp]
    rw [hbase, ite_eq_right (by omega : p % 3 ≠ 2), hp_nat]

/-- Characterization of the ramified fiber `eisensteinPrimeBase z = 3`. -/
theorem eisensteinPrimeBase_eq_three_iff (z : {z : EisensteinInt // Prime z}) :
    eisensteinPrimeBase z = ⟨3, Nat.prime_three⟩ ↔ z.1.natNorm = 3 := by
  refine ⟨fun h ↦ ?_, fun h ↦
    Subtype.ext (by rw [coe_eisensteinPrimeBase, h, ite_eq_left Nat.prime_three])⟩
  have hn := natNorm_eisensteinPrimeBase z
  have hc : (eisensteinPrimeBase z : ℕ) = 3 := congrArg Subtype.val h
  rw [hc] at hn; norm_num at hn; exact hn

/-- Characterization of a split fiber `eisensteinPrimeBase z = p` (`p % 3 = 1`). -/
theorem eisensteinPrimeBase_eq_split_iff {p : Nat.Primes} (hp3 : (p : ℕ) % 3 = 1)
    (z : {z : EisensteinInt // Prime z}) :
    eisensteinPrimeBase z = p ↔ z.1.natNorm = p := by
  refine ⟨fun h ↦ ?_, fun h ↦ Subtype.ext (by rw [coe_eisensteinPrimeBase, h, ite_eq_left p.2])⟩
  have hn := natNorm_eisensteinPrimeBase z
  have hc : (eisensteinPrimeBase z : ℕ) = p := congrArg Subtype.val h
  simp only [hc, ite_eq_right (by omega : (p : ℕ) % 3 ≠ 2)] at hn; exact hn

/-- Characterization of an inert fiber `eisensteinPrimeBase z = q` (`q % 3 = 2`). -/
theorem eisensteinPrimeBase_eq_inert_iff {q : Nat.Primes} (hq3 : (q : ℕ) % 3 = 2)
    (z : {z : EisensteinInt // Prime z}) :
    eisensteinPrimeBase z = q ↔ Associated z.1 (q : EisensteinInt) := by
  constructor
  · intro h
    have hn := natNorm_eisensteinPrimeBase z
    have hc : (eisensteinPrimeBase z : ℕ) = q := congrArg Subtype.val h
    simp only [hc, ite_eq_left hq3] at hn
    rcases EisensteinInt.prime_classification z.2 with
      hram | ⟨r, _, _, hassoc⟩ | ⟨p, hp, _, hnorm⟩
    · have := natNorm_eq_three_iff_associated_one_add_omega.mpr hram; nlinarith [q.2.two_le]
    · have hr2 : z.1.natNorm = r ^ 2 := by
        rw [natNorm_eq_of_associated hassoc, EisensteinInt.natNorm_natCast]
      have hrq : r = q := by nlinarith [hr2.symm.trans hn]
      subst hrq; exact hassoc
    · have hp_nat : z.1.natNorm = p := by rw [← Int.ofNat_inj, EisensteinInt.coe_natNorm, hnorm]
      exact absurd ((hp_nat.symm.trans hn) ▸ hp) (not_prime_sq q.2)
  · intro hassoc
    have hq2 : z.1.natNorm = (q : ℕ) ^ 2 := by
      rw [natNorm_eq_of_associated hassoc, EisensteinInt.natNorm_natCast]
    exact Subtype.ext (by
      rw [coe_eisensteinPrimeBase, hq2, ite_eq_right (not_prime_sq q.2), sq, Nat.sqrt_eq])

/-- Equivalence between the ramified prime fiber over `3` and `orbitFinset (1 + ω)`. -/
def ramifiedPrimeFiberEquiv :
    {z : {z : EisensteinInt // Prime z} // eisensteinPrimeBase z = ⟨3, Nat.prime_three⟩} ≃
      EisensteinInt.orbitFinset (1 + (ω : EisensteinInt)) where
  toFun z := ⟨z.1.1, EisensteinInt.mem_orbitFinset_iff_associated.mpr
    ((natNorm_eq_three_iff_associated_one_add_omega.mp
      ((eisensteinPrimeBase_eq_three_iff z.1).mp z.2)).symm)⟩
  invFun w := ⟨⟨w.1, prime_of_natNorm_eq_three
    (natNorm_eq_three_iff_associated_one_add_omega.mpr
      (EisensteinInt.mem_orbitFinset_iff_associated.mp w.2).symm)⟩,
    (eisensteinPrimeBase_eq_three_iff _).mpr
      (natNorm_eq_three_iff_associated_one_add_omega.mpr
        (EisensteinInt.mem_orbitFinset_iff_associated.mp w.2).symm)⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional formula for `ramifiedPrimeFiberEquiv`. -/
theorem ramifiedPrimeFiberEquiv_def :
    (ramifiedPrimeFiberEquiv :
      {z : {z : EisensteinInt // Prime z} // eisensteinPrimeBase z = ⟨3, Nat.prime_three⟩} →
        EisensteinInt.orbitFinset (1 + (ω : EisensteinInt))) = fun z ↦
      ⟨z.1.1, EisensteinInt.mem_orbitFinset_iff_associated.mpr
        ((natNorm_eq_three_iff_associated_one_add_omega.mp
          ((eisensteinPrimeBase_eq_three_iff z.1).mp z.2)).symm)⟩ := by rfl

/-- There are exactly `6` Eisenstein primes lying over `3`. -/
theorem card_eisensteinPrimeFiber_three :
    Finite {z : {z : EisensteinInt // Prime z} //
      eisensteinPrimeBase z = ⟨3, Nat.prime_three⟩} ∧
      Nat.card {z : {z : EisensteinInt // Prime z} //
        eisensteinPrimeBase z = ⟨3, Nat.prime_three⟩} = 6 := by
  refine ⟨Finite.of_equiv _ ramifiedPrimeFiberEquiv.symm, ?_⟩
  rw [Nat.card_congr ramifiedPrimeFiberEquiv, Nat.card_eq_fintype_card, Fintype.card_coe]
  exact EisensteinInt.card_orbitFinset_of_ne_zero (by decide)

/-- Equivalence between an inert prime fiber over `q ≡ 2 (mod 3)` and
`EisensteinInt.orbitFinset (q : EisensteinInt)`. -/
def inertPrimeFiberEquiv {q : Nat.Primes} (hq3 : (q : ℕ) % 3 = 2) :
    {z : {z : EisensteinInt // Prime z} // eisensteinPrimeBase z = q} ≃
      EisensteinInt.orbitFinset (q : EisensteinInt) where
  toFun z := ⟨z.1.1, EisensteinInt.mem_orbitFinset_iff_associated.mpr
    (((eisensteinPrimeBase_eq_inert_iff hq3 z.1).mp z.2).symm)⟩
  invFun w := ⟨⟨w.1,
    ((EisensteinInt.mem_orbitFinset_iff_associated.mp w.2).prime_iff).mp
      (EisensteinInt.prime_intCast_of_mod_three_eq_two q.2 hq3)⟩,
    (eisensteinPrimeBase_eq_inert_iff hq3 _).mpr
      (EisensteinInt.mem_orbitFinset_iff_associated.mp w.2).symm⟩
  left_inv _ := rfl
  right_inv _ := rfl

/-- Definitional formula for `inertPrimeFiberEquiv`. -/
theorem inertPrimeFiberEquiv_def {q : Nat.Primes} (hq3 : (q : ℕ) % 3 = 2) :
    (inertPrimeFiberEquiv hq3 :
      {z : {z : EisensteinInt // Prime z} // eisensteinPrimeBase z = q} →
        EisensteinInt.orbitFinset (q : EisensteinInt)) = fun z ↦
      ⟨z.1.1, EisensteinInt.mem_orbitFinset_iff_associated.mpr
        (((eisensteinPrimeBase_eq_inert_iff hq3 z.1).mp z.2).symm)⟩ := by rfl

/-- Every inert rational prime `q ≡ 2 (mod 3)` corresponds to exactly `6` Eisenstein primes. -/
theorem card_eisensteinPrimeFiber_inert {q : Nat.Primes} (hq3 : (q : ℕ) % 3 = 2) :
    Finite {z : {z : EisensteinInt // Prime z} // eisensteinPrimeBase z = q} ∧
      Nat.card {z : {z : EisensteinInt // Prime z} // eisensteinPrimeBase z = q} = 6 := by
  refine ⟨Finite.of_equiv _ (inertPrimeFiberEquiv hq3).symm, ?_⟩
  rw [Nat.card_congr (inertPrimeFiberEquiv hq3), Nat.card_eq_fintype_card, Fintype.card_coe]
  exact EisensteinInt.card_orbitFinset_of_ne_zero (Nat.cast_ne_zero.mpr q.2.ne_zero)

/-- Every split rational prime `p ≡ 1 (mod 3)` has prime-norm fiber equal to the disjoint
union `orbitFinset ρ ∪ orbitFinset (star ρ)` of cardinality `12`. -/
theorem split_fiber_eq_orbitFinset_union {p : ℕ} (hp : p.Prime) (hp3 : p % 3 = 1) :
    ∃ ρ : EisensteinInt, Prime ρ ∧ ρ.norm = p ∧
      Disjoint (EisensteinInt.orbitFinset ρ) (EisensteinInt.orbitFinset (star ρ)) ∧
      (EisensteinInt.orbitFinset ρ ∪ EisensteinInt.orbitFinset (star ρ)).card = 12 ∧
      ∀ z : EisensteinInt,
        (Prime z ∧ z.natNorm = p) ↔
          z ∈ EisensteinInt.orbitFinset ρ ∪ EisensteinInt.orbitFinset (star ρ) := by
  obtain ⟨ρ, hρ_prime, hρ_norm, hp_eq, hnot_assoc⟩ :=
    EisensteinInt.exists_prime_splitting_of_mod_three_eq_one hp hp3
  have hρ_ne : ρ ≠ 0 := hρ_prime.ne_zero
  have hstar_ne : star ρ ≠ 0 := fun h ↦ hρ_ne (by simpa using congrArg star h)
  have hdisj : Disjoint (EisensteinInt.orbitFinset ρ) (EisensteinInt.orbitFinset (star ρ)) := by
    rw [Finset.disjoint_left]; intro w hw1 hw2
    rw [EisensteinInt.mem_orbitFinset_iff_associated] at hw1 hw2
    exact hnot_assoc (hw1.trans hw2.symm)
  have hcard : (EisensteinInt.orbitFinset ρ ∪ EisensteinInt.orbitFinset (star ρ)).card = 12 := by
    rw [Finset.card_union_of_disjoint hdisj,
      EisensteinInt.card_orbitFinset_of_ne_zero hρ_ne,
      EisensteinInt.card_orbitFinset_of_ne_zero hstar_ne]
  have hρ_nat : ρ.natNorm = p := by rw [← Int.ofNat_inj, EisensteinInt.coe_natNorm, hρ_norm]
  have hstar_nat : (star ρ).natNorm = p := by
    rw [← Int.ofNat_inj, EisensteinInt.coe_natNorm, QuadraticAlgebra.norm_star, hρ_norm]
  refine ⟨ρ, hρ_prime, hρ_norm, hdisj, hcard, fun z ↦ ?_⟩
  constructor
  · rintro ⟨hz_prime, hz_norm⟩
    have hdvd : z ∣ ρ * star ρ := ⟨star z, by
      rw [← hp_eq, EisensteinInt.mul_star_eq_norm, ← EisensteinInt.coe_natNorm, hz_norm]; rfl⟩
    have hunit_of_dvd : ∀ {a b : EisensteinInt}, a.natNorm = p → b.natNorm = p → a ∣ b →
        Associated a b := fun {a b} ha hb ⟨c, hc⟩ ↦ by
      have hmul : a.natNorm * c.natNorm = b.natNorm := by rw [← map_mul, ← hc]
      rw [ha, hb] at hmul
      have hcu : IsUnit c :=
        EisensteinInt.natNorm_eq_one_iff.mp (Nat.mul_left_cancel hp.pos (by simpa using hmul))
      exact ⟨hcu.unit, by rw [IsUnit.unit_spec, ← hc]⟩
    rw [Finset.mem_union, EisensteinInt.mem_orbitFinset_iff_associated,
      EisensteinInt.mem_orbitFinset_iff_associated]
    rcases hz_prime.dvd_or_dvd hdvd with h1 | h2
    · exact Or.inl (hunit_of_dvd hz_norm hρ_nat h1).symm
    · exact Or.inr (hunit_of_dvd hz_norm hstar_nat h2).symm
  · intro hz_mem
    rw [Finset.mem_union, EisensteinInt.mem_orbitFinset_iff_associated,
      EisensteinInt.mem_orbitFinset_iff_associated] at hz_mem
    have hnat : z.natNorm = p := by
      rcases hz_mem with h | h
      · exact (natNorm_eq_of_associated h.symm).trans hρ_nat
      · exact (natNorm_eq_of_associated h.symm).trans hstar_nat
    exact ⟨EisensteinInt.prime_of_prime_natNorm (hnat ▸ hp), hnat⟩

/-- Every split rational prime `p ≡ 1 (mod 3)` corresponds to exactly `12` Eisenstein primes. -/
theorem card_eisensteinPrimeFiber_split {p : Nat.Primes} (hp3 : (p : ℕ) % 3 = 1) :
    Finite {z : {z : EisensteinInt // Prime z} // eisensteinPrimeBase z = p} ∧
      Nat.card {z : {z : EisensteinInt // Prime z} // eisensteinPrimeBase z = p} = 12 := by
  obtain ⟨ρ, _, _, _, hcard, hmem⟩ := split_fiber_eq_orbitFinset_union p.2 hp3
  let S := EisensteinInt.orbitFinset ρ ∪ EisensteinInt.orbitFinset (star ρ)
  let e : {z : {z : EisensteinInt // Prime z} // eisensteinPrimeBase z = p} ≃ S :=
    ⟨fun z ↦ ⟨z.1.1, (hmem z.1.1).mp ⟨z.1.2, (eisensteinPrimeBase_eq_split_iff hp3 z.1).mp z.2⟩⟩,
      fun w ↦ ⟨⟨w.1, ((hmem w.1).mpr w.2).1⟩,
        (eisensteinPrimeBase_eq_split_iff hp3 _).mpr ((hmem w.1).mpr w.2).2⟩,
      fun _ ↦ rfl, fun _ ↦ rfl⟩
  refine ⟨Finite.of_equiv _ e.symm, ?_⟩
  rw [Nat.card_congr e, Nat.card_eq_fintype_card, Fintype.card_coe]; exact hcard

/-- Every fiber of `eisensteinPrimeBase` over `p : Nat.Primes` is finite. -/
theorem eisensteinPrimeFiber_finite (p : Nat.Primes) :
    Finite {z : {z : EisensteinInt // Prime z} // eisensteinPrimeBase z = p} := by
  rcases primes_mod_three_cases p with h3 | h1 | h2
  · have hp3 : p = pThree := Subtype.ext h3; subst hp3; exact card_eisensteinPrimeFiber_three.1
  · exact (card_eisensteinPrimeFiber_split h1).1
  · exact (card_eisensteinPrimeFiber_inert h2).1

/-! ### 2. Eisenstein prime zeta `Z3`, typographical erratum, and sharp Euler product `boldZ3` -/

/-- Prime zeta function over all prime Eisenstein integers:
`Z_3(s) = ∑' (z prime), N(z) ^ (-s)`. -/
noncomputable def Z3 (s : ℂ) : ℂ :=
  ∑' z : {z : EisensteinInt // Prime z}, (z.1.natNorm : ℂ) ^ (-s)

/-- Definitional formula for `Z3`. -/
theorem Z3_def :
    Z3 = fun s ↦ ∑' z : {z : EisensteinInt // Prime z}, (z.1.natNorm : ℂ) ^ (-s) := by rfl

/-- Pointwise evaluation formula for `Z3`. -/
@[simp] theorem Z3_apply (s : ℂ) :
    Z3 s = ∑' z : {z : EisensteinInt // Prime z}, (z.1.natNorm : ℂ) ^ (-s) := by rfl

/-- Lattice-coordinate form of `Z3`: summing `(a ^ 2 - a * b + b ^ 2) ^ (-s)` over
`(a, b) ∈ ℤ × ℤ` such that `eisensteinCoordEquiv (a, b)` is prime. -/
theorem Z3_eq_coord (s : ℂ) :
    Z3 s =
      ∑' p : {p : ℤ × ℤ // Prime (eisensteinCoordEquiv p)},
        ((p.1.1 ^ 2 - p.1.1 * p.1.2 + p.1.2 ^ 2 : ℤ) : ℂ) ^ (-s) := by
  let e : {p : ℤ × ℤ // Prime (eisensteinCoordEquiv p)} ≃ {z : EisensteinInt // Prime z} :=
    { toFun p := ⟨eisensteinCoordEquiv p.1, p.2⟩
      invFun z := ⟨eisensteinCoordEquiv.symm z.1, by
        simpa only [eisensteinCoordEquiv.apply_symm_apply] using z.2⟩
      left_inv p := Subtype.ext (eisensteinCoordEquiv.left_inv p.1)
      right_inv z := Subtype.ext (eisensteinCoordEquiv.right_inv z.1) }
  rw [Z3_apply, ← e.tsum_eq]
  refine tsum_congr fun p ↦ ?_
  dsimp [e]; rw [← Int.cast_natCast, natNorm_eisensteinCoordEquiv]

/-- The Eisenstein prime zeta series `Z3` is summable for `1 < s.re`. -/
theorem summable_Z3 {s : ℂ} (hs : 1 < s.re) :
    Summable (fun z : {z : EisensteinInt // Prime z} ↦ (z.1.natNorm : ℂ) ^ (-s)) := by
  let emb : {z : EisensteinInt // Prime z} → {z : EisensteinInt // z ≠ 0} :=
    fun z ↦ ⟨z.1, z.2.ne_zero⟩
  have hemb : Function.Injective emb :=
    fun _ _ h ↦ Subtype.ext (congrArg (fun u : {z : EisensteinInt // z ≠ 0} ↦ u.1) h)
  change Summable ((fun z : {z : EisensteinInt // z ≠ 0} ↦ (z.1.natNorm : ℂ) ^ (-s)) ∘ emb)
  exact (summable_zeta3Sum hs).comp_injective hemb

private def baseNorm (p : Nat.Primes) : ℕ :=
  if (p : ℕ) % 3 = 2 then (p : ℕ) ^ 2 else (p : ℕ)

private lemma baseNorm_injective : Function.Injective baseNorm := by
  intro p q hpq
  dsimp [baseNorm] at hpq
  split_ifs at hpq with hp hq
  · exact Subtype.ext (by nlinarith)
  · exact absurd (hpq ▸ q.2) (not_prime_sq p.2)
  · exact absurd (hpq.symm ▸ p.2) (not_prime_sq q.2)
  · exact Subtype.ext hpq

private lemma summable_primes_cpow_neg {s : ℂ} (hs : 1 < s.re) :
    Summable (fun p : Nat.Primes ↦ (p : ℂ) ^ (-s)) := by
  have hnorm : Summable (fun n : ℕ ↦ ‖(n : ℂ) ^ (-s)‖) := by
    convert (Real.summable_nat_rpow_inv.mpr hs) with n
    rcases eq_or_ne n 0 with rfl | hn
    · rw [Nat.cast_zero, Complex.zero_cpow (neg_ne_zero.mpr (Complex.ne_zero_of_one_lt_re hs)),
        norm_zero, Nat.cast_zero, Real.zero_rpow (by linarith), inv_zero]
    · rw [← Complex.ofReal_natCast,
        Complex.norm_cpow_eq_rpow_re_of_pos (Nat.cast_pos.mpr (Nat.pos_of_ne_zero hn)),
        Complex.neg_re, Real.rpow_neg (Nat.cast_nonneg n)]
  exact (hnorm.of_norm).comp_injective Nat.Primes.coe_nat_injective

private def primesNeThreeEquiv :
    {p : Nat.Primes // (p : ℕ) ≠ 3} ≃
      {p : Nat.Primes // (p : ℕ) % 3 = 1} ⊕ {p : Nat.Primes // (p : ℕ) % 3 = 2} where
  toFun p := if h : (p.1 : ℕ) % 3 = 1 then Sum.inl ⟨p.1, h⟩ else Sum.inr ⟨p.1, by
    rcases primes_mod_three_cases p.1 with h3 | h1 | h2
    · exact absurd h3 p.2
    · exact absurd h1 h
    · exact h2⟩
  invFun | Sum.inl p => ⟨p.1, fun h ↦ by omega⟩ | Sum.inr p => ⟨p.1, fun h ↦ by omega⟩
  left_inv p := by dsimp only; split_ifs <;> rfl
  right_inv | Sum.inl p => by simp [p.2] | Sum.inr p => by simp [show (p.1 : ℕ) % 3 ≠ 1 by omega]

private lemma tsum_primes_split {f : Nat.Primes → ℂ} (hf : Summable f) :
    ∑' p : Nat.Primes, f p = f pThree +
      ((∑' p : {p : Nat.Primes // (p : ℕ) % 3 = 1}, f p.1) +
        ∑' p : {p : Nat.Primes // (p : ℕ) % 3 = 2}, f p.1) := by
  let S : Set Nat.Primes := {pThree}
  have hS : Summable (f ∘ (↑) : S → ℂ) := Set.finite_singleton _ |>.summable f
  let eCompl : {p : Nat.Primes // (p : ℕ) ≠ 3} ≃ ↑Sᶜ := Equiv.subtypeEquivRight fun p ↦
    not_congr ⟨fun h ↦ Set.mem_singleton_iff.mpr (Subtype.ext h),
      fun h ↦ congrArg Subtype.val (Set.mem_singleton_iff.mp h)⟩
  have hSc : Summable (f ∘ (↑) : ↑Sᶜ → ℂ) := hf.comp_injective Subtype.val_injective
  have h1 : Summable (fun p : {p : Nat.Primes // (p : ℕ) % 3 = 1} ↦ f p.1) :=
    hf.comp_injective Subtype.val_injective
  have h2 : Summable (fun p : {p : Nat.Primes // (p : ℕ) % 3 = 2} ↦ f p.1) :=
    hf.comp_injective Subtype.val_injective
  rw [← hS.tsum_add_tsum_compl hSc, tsum_singleton, ← eCompl.tsum_eq,
    ← primesNeThreeEquiv.symm.tsum_eq]
  exact congrArg (f pThree + ·) (h1.tsum_sum h2)

private lemma card_preimage_eisensteinPrimeBase (p : Nat.Primes) :
    Nat.card (eisensteinPrimeBase ⁻¹' {p}) = if (p : ℕ) % 3 = 1 then 12 else 6 := by
  change Nat.card {z : {z : EisensteinInt // Prime z} // eisensteinPrimeBase z = p} = _
  rcases primes_mod_three_cases p with h3 | h1 | h2
  · have hp3 : p = ⟨3, Nat.prime_three⟩ := Subtype.ext h3
    subst hp3; rw [card_eisensteinPrimeFiber_three.2]; simp
  · rw [(card_eisensteinPrimeFiber_split h1).2]; simp [h1]
  · rw [(card_eisensteinPrimeFiber_inert h2).2]; simp [show (p : ℕ) % 3 ≠ 1 by omega]

private lemma eisensteinPrimeFiber_tsum {β : Type*} [Semiring β] [TopologicalSpace β]
    (g : ℕ → β) (p : Nat.Primes) :
    (∑' z : eisensteinPrimeBase ⁻¹' {p}, g z.1.1.natNorm) =
      (if (p : ℕ) % 3 = 1 then 12 else 6) * g (baseNorm p) := by
  have : Finite (eisensteinPrimeBase ⁻¹' {p}) := eisensteinPrimeFiber_finite p
  let : Fintype (eisensteinPrimeBase ⁻¹' {p}) := Fintype.ofFinite _
  have hterm : ∀ z : eisensteinPrimeBase ⁻¹' {p}, g z.1.1.natNorm = g (baseNorm p) := fun z ↦ by
    dsimp [baseNorm]; rw [natNorm_eisensteinPrimeBase z.1, z.2]
  simp_rw [hterm, tsum_fintype, Finset.sum_const, Finset.card_univ, nsmul_eq_mul,
    ← Nat.card_eq_fintype_card, card_preimage_eisensteinPrimeBase p]
  split_ifs <;> norm_num

private lemma cpow_sq_neg_eq {p : ℕ} (s : ℂ) :
    (((p ^ 2 : ℕ) : ℂ) ^ (-s)) = (p : ℂ) ^ (-(2 * s)) := by
  rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul p 2 (-s)]
  congr 1; push_cast; ring

private lemma tsum_eisensteinPrime_of_natNorm {g : ℕ → ℂ}
    (hg : Summable (fun z : {z : EisensteinInt // Prime z} ↦ g z.1.natNorm)) :
    (∑' z : {z : EisensteinInt // Prime z}, g z.1.natNorm) =
      6 * g 3 + 12 * (∑' p : {p : Nat.Primes // (p : ℕ) % 3 = 1}, g p.1) +
        6 * (∑' p : {p : Nat.Primes // (p : ℕ) % 3 = 2}, g ((p.1 : ℕ) ^ 2)) := by
  have hfib := hg.hasSum.tsum_fiberwise eisensteinPrimeBase
  rw [← hfib.tsum_eq, tsum_primes_split hfib.summable]
  simp_rw [eisensteinPrimeFiber_tsum g]
  have h3 : (if (pThree : ℕ) % 3 = 1 then (12 : ℂ) else 6) * g (baseNorm pThree) = 6 * g 3 := by
    simp [pThree, baseNorm]
  have h1 : (∑' p : {p : Nat.Primes // (p : ℕ) % 3 = 1},
      (if (p.1 : ℕ) % 3 = 1 then (12 : ℂ) else 6) * g (baseNorm p.1)) =
      12 * ∑' p : {p : Nat.Primes // (p : ℕ) % 3 = 1}, g p.1 := by
    rw [← tsum_mul_left]; refine tsum_congr fun p ↦ ?_; simp [baseNorm, p.2]
  have h2 : (∑' p : {p : Nat.Primes // (p : ℕ) % 3 = 2},
      (if (p.1 : ℕ) % 3 = 1 then (12 : ℂ) else 6) * g (baseNorm p.1)) =
      6 * ∑' p : {p : Nat.Primes // (p : ℕ) % 3 = 2}, g ((p.1 : ℕ) ^ 2) := by
    rw [← tsum_mul_left]; refine tsum_congr fun p ↦ ?_; simp [baseNorm, p.2]
  rw [h3, h1, h2]; ring

/-- Partial prime zeta decomposition of `Z3` (`1 < s.re`):
`Z3 s = 6 * 3 ^ (-s) + 12 * ∑' (p ≡ 1 (3)), p ^ (-s) + 6 * ∑' (p ≡ 2 (3)), p ^ (-(2 * s))`. -/
theorem Z3_eq_partial_sum {s : ℂ} (hs : 1 < s.re) :
    Z3 s =
      6 * (3 : ℂ) ^ (-s) +
        12 * ∑' p : {p : Nat.Primes // (p : ℕ) % 3 = 1}, (p.1 : ℂ) ^ (-s) +
        6 * ∑' p : {p : Nat.Primes // (p : ℕ) % 3 = 2}, (p.1 : ℂ) ^ (-(2 * s)) := by
  rw [Z3_apply, tsum_eisensteinPrime_of_natNorm (g := fun n ↦ (n : ℂ) ^ (-s)) (summable_Z3 hs)]
  simp only [Nat.cast_ofNat, cpow_sq_neg_eq]

/-- The literal infinite series `∑' z, (1 - N(z)^(-s))⁻¹` diverges for all `0 < s.re`,
since its terms have modulus at least `1 / 2`. -/
theorem not_summable_boldZ3_literal_sum {s : ℂ} (hs : 0 < s.re) :
    ¬ Summable (fun z : {z : EisensteinInt // Prime z} ↦
      (1 - (z.1.natNorm : ℂ) ^ (-s))⁻¹) := by
  intro hsum
  have : Infinite {z : EisensteinInt // Prime z} := infinite_eisensteinPrimes
  have hev := Metric.tendsto_nhds.mp hsum.tendsto_cofinite_zero (1 / 2) (by norm_num)
  obtain ⟨z, hz⟩ := hev.exists
  have h2n := two_le_natNorm_of_prime z.2
  have h2 : (2 : ℝ) ≤ z.1.natNorm := by exact_mod_cast h2n
  have hlt1 : ‖(z.1.natNorm : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  have hnorm_sub : ‖1 - (z.1.natNorm : ℂ) ^ (-s)‖ ≤ 2 :=
    (norm_sub_le _ _).trans (by rw [norm_one]; linarith)
  have hsub_ne : 1 - (z.1.natNorm : ℂ) ^ (-s) ≠ 0 :=
    sub_ne_zero.mpr fun h0 ↦ hlt1.ne (by rw [← h0, norm_one])
  have hinv_ge : (1 / 2 : ℝ) ≤ ‖(1 - (z.1.natNorm : ℂ) ^ (-s))⁻¹‖ := by
    rw [norm_inv, one_div]; exact inv_anti₀ (norm_pos_iff.mpr hsub_ne) hnorm_sub
  rw [dist_zero_right] at hz; linarith

/-- Sharp Euler product `boldZ3(s) = ∏' (z prime), (1 - N(z)^(-s))⁻¹` over Eisenstein primes. -/
noncomputable def boldZ3 (s : ℂ) : ℂ :=
  ∏' z : {z : EisensteinInt // Prime z}, (1 - (z.1.natNorm : ℂ) ^ (-s))⁻¹

/-- Definitional formula for `boldZ3`. -/
theorem boldZ3_def :
    boldZ3 = fun s ↦ ∏' z : {z : EisensteinInt // Prime z},
      (1 - (z.1.natNorm : ℂ) ^ (-s))⁻¹ := by rfl

/-- Pointwise evaluation formula for `boldZ3`. -/
@[simp] theorem boldZ3_apply (s : ℂ) :
    boldZ3 s = ∏' z : {z : EisensteinInt // Prime z},
      (1 - (z.1.natNorm : ℂ) ^ (-s))⁻¹ := by rfl

private lemma one_sub_natPrime_cpow_ne_zero (p : Nat.Primes) {s : ℂ} (hs : 0 < s.re) :
    1 - ((p : ℕ) : ℂ) ^ (-s) ≠ 0 := by
  intro h0
  have h2 : (2 : ℝ) ≤ p := by exact_mod_cast p.2.two_le
  have hlt : ‖((p : ℕ) : ℂ) ^ (-s)‖ < 1 := by
    rw [Complex.norm_natCast_cpow_of_pos p.2.pos, Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by linarith) (by linarith)
  exact hlt.ne (by rw [← sub_eq_zero.mp h0, norm_one])

private lemma hasProd_boldZ3_exp {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun z : {z : EisensteinInt // Prime z} ↦ (1 - (z.1.natNorm : ℂ) ^ (-s))⁻¹)
      (Complex.exp (∑' z : {z : EisensteinInt // Prime z},
        -Complex.log (1 - (z.1.natNorm : ℂ) ^ (-s)))) := by
  have hlt : ∀ z : {z : EisensteinInt // Prime z}, ‖(z.1.natNorm : ℂ) ^ (-s)‖ < 1 := fun z ↦ by
    have h2 := two_le_natNorm_of_prime z.2
    rw [Complex.norm_natCast_cpow_of_pos (by omega), Complex.neg_re]
    exact Real.rpow_lt_one_of_one_lt_of_neg (by exact_mod_cast h2) (by linarith)
  have hne : ∀ z : {z : EisensteinInt // Prime z}, 1 - (z.1.natNorm : ℂ) ^ (-s) ≠ 0 :=
    fun z h0 ↦ (hlt z).ne (by rw [← sub_eq_zero.mp h0, norm_one])
  exact (summable_Z3 hs).clog_one_sub.neg.hasSum.cexp.congr_fun fun z ↦ by
    dsimp only [Function.comp_apply]; rw [Complex.exp_neg, Complex.exp_log (hne z)]

/-- `boldZ3 s` is represented as `exp (∑' z, -log (1 - N(z)^(-s)))` for `1 < s.re`. -/
theorem boldZ3_eq_exp_tsum_neg_log {s : ℂ} (hs : 1 < s.re) :
    boldZ3 s = Complex.exp (∑' z : {z : EisensteinInt // Prime z},
      -Complex.log (1 - (z.1.natNorm : ℂ) ^ (-s))) := by
  rw [boldZ3_apply, (hasProd_boldZ3_exp hs).tprod_eq]

/-- Convergence of the Euler product `boldZ3` for `1 < s.re`. -/
theorem multipliable_boldZ3 {s : ℂ} (hs : 1 < s.re) :
    Multipliable (fun z : {z : EisensteinInt // Prime z} ↦
      (1 - (z.1.natNorm : ℂ) ^ (-s))⁻¹) :=
  (hasProd_boldZ3_exp hs).multipliable

/-- `HasProd` witness for `boldZ3 s` when `1 < s.re`. -/
theorem hasProd_boldZ3 {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun z : {z : EisensteinInt // Prime z} ↦
      (1 - (z.1.natNorm : ℂ) ^ (-s))⁻¹) (boldZ3 s) := by
  rw [boldZ3_apply]; exact (multipliable_boldZ3 hs).hasProd

/-- Nonvanishing of `boldZ3 s` for `1 < s.re`. -/
theorem boldZ3_ne_zero {s : ℂ} (hs : 1 < s.re) : boldZ3 s ≠ 0 := by
  rw [boldZ3_eq_exp_tsum_neg_log hs]; exact Complex.exp_ne_zero _

private lemma exp_tsum_neg_log_primes_sub {P : Nat.Primes → Prop} {w : ℂ} (hw : 1 < w.re)
    (hm : Multipliable fun p : {p : Nat.Primes // P p} ↦ (1 - (p.1 : ℂ) ^ (-w))⁻¹) :
    Complex.exp (∑' p : {p : Nat.Primes // P p}, -Complex.log (1 - (p.1 : ℂ) ^ (-w))) =
      ∏' p : {p : Nat.Primes // P p}, (1 - (p.1 : ℂ) ^ (-w))⁻¹ := by
  have hsum : Summable (fun p : {p : Nat.Primes // P p} ↦
      -Complex.log (1 - (p.1 : ℂ) ^ (-w))) :=
    ((summable_primes_cpow_neg hw).comp_injective Subtype.val_injective).clog_one_sub.neg
  have hexp : HasProd (fun p : {p : Nat.Primes // P p} ↦ (1 - (p.1 : ℂ) ^ (-w))⁻¹)
      (Complex.exp (∑' p : {p : Nat.Primes // P p},
        -Complex.log (1 - (p.1 : ℂ) ^ (-w)))) :=
    hsum.hasSum.cexp.congr_fun fun p ↦ by
      dsimp only [Function.comp_apply]
      rw [Complex.exp_neg,
        Complex.exp_log (one_sub_natPrime_cpow_ne_zero p.1 (zero_lt_one.trans hw))]
  exact hexp.unique hm.hasProd

/-- Partial prime zeta factorization of `boldZ3` (`1 < s.re`):
`boldZ3 s = zeta32 (2 * s) ^ 6 * zeta31 s ^ 12 * ((1 - 3 ^ (-s))⁻¹) ^ 6`. -/
theorem boldZ3_eq_partial {s : ℂ} (hs : 1 < s.re) :
    boldZ3 s = zeta32 (2 * s) ^ 6 * zeta31 s ^ 12 * ((1 - (3 : ℂ) ^ (-s))⁻¹) ^ 6 := by
  have hs0 : 0 < s.re := zero_lt_one.trans hs
  have hs2 : 1 < (2 * s).re := by simp; linarith
  have hpart := tsum_eisensteinPrime_of_natNorm
    (g := fun n ↦ -Complex.log (1 - (n : ℂ) ^ (-s))) ((summable_Z3 hs).clog_one_sub.neg)
  have hz31 := exp_tsum_neg_log_primes_sub hs (multipliable_zeta31 hs)
  have hz32 := exp_tsum_neg_log_primes_sub hs2 (multipliable_zeta32 hs2)
  rw [← zeta31_apply] at hz31; rw [← zeta32_apply] at hz32
  have h2_rew : (∑' p : {p : Nat.Primes // (p : ℕ) % 3 = 2},
      -Complex.log (1 - (((p.1 : ℕ) ^ 2 : ℕ) : ℂ) ^ (-s))) =
      ∑' p : {p : Nat.Primes // (p : ℕ) % 3 = 2},
        -Complex.log (1 - (p.1 : ℂ) ^ (-(2 * s))) :=
    tsum_congr fun p ↦ by rw [cpow_sq_neg_eq]
  have h3_eq : Complex.exp (6 * -Complex.log (1 - (3 : ℂ) ^ (-s))) =
      ((1 - (3 : ℂ) ^ (-s))⁻¹) ^ 6 := by
    rw [show (6 : ℂ) = ((6 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul, Complex.exp_neg,
      Complex.exp_log (by simpa [pThree] using one_sub_natPrime_cpow_ne_zero pThree hs0)]
  rw [boldZ3_eq_exp_tsum_neg_log hs, hpart, Complex.exp_add, Complex.exp_add]
  simp only [Nat.cast_ofNat]
  rw [h3_eq, show (12 : ℂ) = ((12 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul, hz31,
    show (6 : ℂ) = ((6 : ℕ) : ℂ) by norm_num, Complex.exp_nat_mul, h2_rew, hz32]
  ring

/-- Factorization of `boldZ3` in terms of `riemannZeta` and `L3` (`1 < s.re`). -/
theorem boldZ3_eq_riemannZeta_mul_L3 {s : ℂ} (hs : 1 < s.re) :
    boldZ3 s = riemannZeta s ^ 6 * L3 s ^ 6 := by
  have h3_ne : 1 - (3 : ℂ) ^ (-s) ≠ 0 := by
    simpa [pThree] using one_sub_natPrime_cpow_ne_zero pThree (zero_lt_one.trans hs)
  have hz32_ne : zeta32 s ≠ 0 := zeta32_ne_zero hs
  have hriem : riemannZeta s = zeta31 s * zeta32 s * (1 - (3 : ℂ) ^ (-s))⁻¹ := by
    rw [zeta31_mul_zeta32 hs]; field_simp [h3_ne]
  have hbase : riemannZeta s * L3 s =
      zeta32 (2 * s) * zeta31 s ^ 2 * (1 - (3 : ℂ) ^ (-s))⁻¹ := by
    rw [hriem, L3_eq_partial hs]; field_simp [hz32_ne, h3_ne]
  rw [boldZ3_eq_partial hs, show zeta32 (2 * s) ^ 6 * zeta31 s ^ 12 *
      ((1 - (3 : ℂ) ^ (-s))⁻¹) ^ 6 =
      (zeta32 (2 * s) * zeta31 s ^ 2 * (1 - (3 : ℂ) ^ (-s))⁻¹) ^ 6 by ring,
    ← hbase, mul_pow]

/-- Relation between `boldZ3` and `zeta3` for `1 < s.re`:
`boldZ3 s = (zeta3 s / 6) ^ 6`. -/
theorem boldZ3_eq_zeta3_div_six_pow {s : ℂ} (hs : 1 < s.re) :
    boldZ3 s = (zeta3 s / 6) ^ 6 := by
  rw [boldZ3_eq_riemannZeta_mul_L3 hs, zeta3_apply]; ring

/-! ### 3. Artin–Hasse / Möbius–Euler bridge -/

/-- Product over Eisenstein primes of `exp (N(z)^(-s))` equals `exp (Z3 s)` for `1 < s.re`. -/
theorem hasProd_exp_Z3 {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun z : {z : EisensteinInt // Prime z} ↦
      Complex.exp ((z.1.natNorm : ℂ) ^ (-s))) (Complex.exp (Z3 s)) := by
  rw [Z3_apply]; exact (summable_Z3 hs).hasSum.cexp

private lemma norm_neg_log_one_sub_le_of {w : ℂ} {r : ℝ} (hr : r < 1) (hw : ‖w‖ ≤ r) :
    ‖-Complex.log (1 - w)‖ ≤ ‖w‖ / (1 - r) := by
  have hw1 : ‖w‖ < 1 := hw.trans_lt hr
  have hs := Complex.hasSum_taylorSeries_neg_log' hw1
  have hgeom : Summable (fun k : ℕ ↦ ‖w‖ * ‖w‖ ^ k) :=
    (summable_geometric_of_lt_one (norm_nonneg w) hw1).mul_left _
  have hterm : Summable (fun k : ℕ ↦ ‖w ^ (k + 1) / ((k + 1 : ℕ) : ℂ)‖) := by
    simpa [Nat.cast_add, Nat.cast_one] using hs.summable.norm
  rw [← hs.tsum_eq]
  calc ‖∑' k : ℕ, w ^ (k + 1) / (k + 1 : ℂ)‖
    _ ≤ ∑' k : ℕ, ‖w ^ (k + 1) / ((k + 1 : ℕ) : ℂ)‖ := by
      simpa [Nat.cast_add, Nat.cast_one] using norm_tsum_le_tsum_norm hterm
    _ ≤ ∑' k : ℕ, ‖w‖ * ‖w‖ ^ k := hterm.tsum_le_tsum (fun k ↦ by
      have hk1 : (1 : ℝ) ≤ ((k + 1 : ℕ) : ℝ) := by exact_mod_cast Nat.succ_pos k
      rw [norm_div, norm_pow, Complex.norm_natCast, pow_succ']
      exact div_le_self (by positivity) hk1) hgeom
    _ = ‖w‖ / (1 - ‖w‖) := by
      rw [tsum_mul_left, tsum_geometric_of_lt_one (norm_nonneg w) hw1, div_eq_mul_inv]
    _ ≤ ‖w‖ / (1 - r) :=
      div_le_div_of_nonneg_left (norm_nonneg w) (sub_pos.mpr hr) (sub_le_sub_left hw 1)

private lemma summable_geom_pnat_sub_one_r {r : ℝ} (hr0 : 0 ≤ r) (hr1 : r < 1) :
    Summable (fun n : ℕ+ ↦ r ^ ((n : ℕ) - 1)) :=
  (summable_geometric_of_lt_one hr0 hr1).comp_injective fun a b hab ↦
    PNat.coe_inj.mp (by have := a.pos; have := b.pos; omega)

private lemma rpow_neg_mul_le {x : ℝ} (hx2 : 2 ≤ x) {t : ℝ} (ht : 0 < t) (m : ℕ) (hm : 1 ≤ m) :
    x ^ (-(m : ℝ) * t) ≤ x ^ (-t) * ((2 : ℝ) ^ (-t)) ^ (m - 1) := by
  have hx_pos : 0 < x := by linarith
  have h2le : x ^ (-t) ≤ (2 : ℝ) ^ (-t) :=
    Real.rpow_le_rpow_of_nonpos zero_lt_two hx2 (neg_nonpos.mpr ht.le)
  have hsplit : -(m : ℝ) * t = -t + ((m - 1 : ℕ) : ℝ) * (-t) := by
    have : (m : ℝ) = 1 + ((m - 1 : ℕ) : ℝ) := by exact_mod_cast (Nat.add_sub_of_le hm).symm
    rw [this]; ring
  rw [hsplit, Real.rpow_add hx_pos, mul_comm ((m - 1 : ℕ) : ℝ) (-t),
    Real.rpow_mul hx_pos.le, Real.rpow_natCast]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) h2le _) (by positivity)

private lemma summable_eisensteinPrime_moebius_log {s : ℂ} (hs : 1 < s.re) :
    Summable (fun zn : {z : EisensteinInt // Prime z} × ℕ+ ↦
      ((ArithmeticFunction.moebius zn.2 : ℂ) / zn.2) *
        (-Complex.log (1 - (zn.1.1.natNorm : ℂ) ^ (-((zn.2 : ℂ) * s))))) := by
  have hs_pos : 0 < s.re := zero_lt_one.trans hs
  have hr_lt : (2 : ℝ) ^ (-s.re) < 1 :=
    Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs_pos)
  have h1r : 0 < 1 - (2 : ℝ) ^ (-s.re) := sub_pos.mpr hr_lt
  have hz_sum : Summable (fun z : {z : EisensteinInt // Prime z} ↦
      (z.1.natNorm : ℝ) ^ (-s.re) / (1 - (2 : ℝ) ^ (-s.re))) := by
    refine ((summable_Z3 hs).norm.div_const (1 - (2 : ℝ) ^ (-s.re))).congr fun z ↦ ?_
    have hz_pos := Nat.lt_of_lt_of_le zero_lt_two (two_le_natNorm_of_prime z.2)
    rw [Complex.norm_natCast_cpow_of_pos hz_pos, Complex.neg_re]
  rw [← summable_norm_iff]
  refine (hz_sum.mul_of_nonneg (summable_geom_pnat_sub_one_r (Real.rpow_nonneg zero_le_two _) hr_lt)
    (fun _ ↦ by positivity) (fun _ ↦ by positivity)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun ⟨z, n⟩ ↦ ?_
  have hz2_n := two_le_natNorm_of_prime z.2
  have hz_pos : 0 < z.1.natNorm := Nat.lt_of_lt_of_le zero_lt_two hz2_n
  have hz2 : (2 : ℝ) ≤ z.1.natNorm := by exact_mod_cast hz2_n
  have hmu : ‖(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
    simpa [Complex.norm_intCast] using
      (Int.cast_le (R := ℝ)).mpr (ArithmeticFunction.abs_moebius_le_one (n := n))
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hnorm_w : ‖(z.1.natNorm : ℂ) ^ (-((n : ℂ) * s))‖ =
      (z.1.natNorm : ℝ) ^ (-((n : ℕ) : ℝ) * s.re) := by
    rw [Complex.norm_natCast_cpow_of_pos hz_pos]; simp
  have hw_le : ‖(z.1.natNorm : ℂ) ^ (-((n : ℂ) * s))‖ ≤ (2 : ℝ) ^ (-s.re) := by
    rw [hnorm_w]
    exact (Real.rpow_le_rpow_of_exponent_le (by linarith) (by nlinarith)).trans
      (Real.rpow_le_rpow_of_nonpos zero_lt_two hz2 (neg_nonpos.mpr hs_pos.le))
  calc ‖((ArithmeticFunction.moebius n : ℂ) / n) *
        (-Complex.log (1 - (z.1.natNorm : ℂ) ^ (-((n : ℂ) * s))))‖
    _ = (‖(ArithmeticFunction.moebius n : ℂ)‖ / (n : ℝ)) *
        ‖-Complex.log (1 - (z.1.natNorm : ℂ) ^ (-((n : ℂ) * s)))‖ := by
      rw [norm_mul, norm_div, Complex.norm_natCast]
    _ ≤ 1 * (‖(z.1.natNorm : ℂ) ^ (-((n : ℂ) * s))‖ / (1 - (2 : ℝ) ^ (-s.re))) :=
      mul_le_mul ((div_le_one (by linarith)).mpr (hmu.trans hn1))
        (norm_neg_log_one_sub_le_of hr_lt hw_le) (norm_nonneg _) zero_le_one
    _ ≤ (z.1.natNorm : ℝ) ^ (-s.re) / (1 - (2 : ℝ) ^ (-s.re)) *
        ((2 : ℝ) ^ (-s.re)) ^ ((n : ℕ) - 1) := by
      rw [one_mul, hnorm_w, div_mul_eq_mul_div, div_le_div_iff_of_pos_right h1r]
      exact rpow_neg_mul_le hz2 hs_pos n n.pos

/-- Joint Artin–Hasse expansion of `Z3 s` over Eisenstein primes and `n : ℕ+` (`1 < s.re`). -/
theorem hasSum_moebius_div_mul_neg_log_eisensteinPrime {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun zn : {z : EisensteinInt // Prime z} × ℕ+ ↦
      ((ArithmeticFunction.moebius zn.2 : ℂ) / zn.2) *
        (-Complex.log (1 - (zn.1.1.natNorm : ℂ) ^ (-((zn.2 : ℂ) * s))))) (Z3 s) := by
  have hs_pos : 0 < s.re := zero_lt_one.trans hs
  have h_row : ∀ z : {z : EisensteinInt // Prime z}, HasSum (fun n : ℕ+ ↦
      ((ArithmeticFunction.moebius n : ℂ) / n) *
        (-Complex.log (1 - (z.1.natNorm : ℂ) ^ (-((n : ℂ) * s)))))
      ((z.1.natNorm : ℂ) ^ (-s)) := fun z ↦ by
    have hz2n := two_le_natNorm_of_prime z.2
    have hz2 : (2 : ℝ) ≤ z.1.natNorm := by exact_mod_cast hz2n
    have hnorm : ‖(z.1.natNorm : ℂ) ^ (-s)‖ < 1 := by
      rw [Complex.norm_natCast_cpow_of_pos (Nat.lt_of_lt_of_le zero_lt_two hz2n), Complex.neg_re]
      exact (Real.rpow_le_rpow_of_nonpos zero_lt_two hz2 (neg_nonpos.mpr hs_pos.le)).trans_lt
        (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs_pos))
    refine (hasSum_moebius_div_mul_neg_log hnorm).congr_fun fun n ↦ ?_
    rw [show ((z.1.natNorm : ℂ) ^ (-s)) ^ (n : ℕ) = (z.1.natNorm : ℂ) ^ (-((n : ℂ) * s)) by
      rw [← Complex.cpow_nat_mul]; congr 1; ring]
  have h_outer : HasSum (fun z : {z : EisensteinInt // Prime z} ↦
      (z.1.natNorm : ℂ) ^ (-s)) (Z3 s) := by rw [Z3_apply]; exact (summable_Z3 hs).hasSum
  exact (Equiv.sigmaEquivProd {z : EisensteinInt // Prime z} ℕ+).hasSum_iff.mp
    (HasSum.sigma_of_hasSum h_outer h_row
      ((Equiv.sigmaEquivProd {z : EisensteinInt // Prime z} ℕ+).summable_iff.mpr
        (summable_eisensteinPrime_moebius_log hs)))

private lemma hasSum_moebius_div_tsum_neg_log_boldZ3 {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ+ ↦ ((ArithmeticFunction.moebius n : ℂ) / n) *
      (∑' z : {z : EisensteinInt // Prime z},
        -Complex.log (1 - (z.1.natNorm : ℂ) ^ (-((n : ℂ) * s))))) (Z3 s) := by
  have hjoint := ((Equiv.prodComm ℕ+ {z : EisensteinInt // Prime z}).hasSum_iff).mpr
    (hasSum_moebius_div_mul_neg_log_eisensteinPrime hs)
  refine hjoint.prod_fiberwise fun n ↦ ?_
  have hns : 1 < ((n : ℂ) * s).re := by
    have hre : ((n : ℂ) * s).re = (n : ℝ) * s.re := by simp
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
    rw [hre]; nlinarith
  exact ((summable_Z3 hns).clog_one_sub.neg).hasSum.mul_left
    ((ArithmeticFunction.moebius n : ℂ) / n)

/-- Exponential Möbius–Euler product for `exp (Z3 s)` (`1 < s.re`). -/
theorem hasProd_exp_moebius_div_log_boldZ3 {s : ℂ} (hs : 1 < s.re) :
    HasProd (fun n : ℕ+ ↦ Complex.exp (((ArithmeticFunction.moebius n : ℂ) / n) *
      (∑' z : {z : EisensteinInt // Prime z},
        -Complex.log (1 - (z.1.natNorm : ℂ) ^ (-((n : ℂ) * s))))))
      (Complex.exp (Z3 s)) :=
  (hasSum_moebius_div_tsum_neg_log_boldZ3 hs).cexp

private lemma boldZ3_ofReal_re_eq_exp {r : ℝ} (hr : 1 < r) :
    (boldZ3 (r : ℂ)).re = Real.exp (∑' z : {z : EisensteinInt // Prime z},
      -Complex.log (1 - (z.1.natNorm : ℂ) ^ (-(r : ℂ)))).re ∧
      (∑' z : {z : EisensteinInt // Prime z},
        -Complex.log (1 - (z.1.natNorm : ℂ) ^ (-(r : ℂ)))).im = 0 := by
  have hreal : ∀ z : {z : EisensteinInt // Prime z},
      -Complex.log (1 - (z.1.natNorm : ℂ) ^ (-(r : ℂ))) =
        ((-Real.log (1 - (z.1.natNorm : ℝ) ^ (-r)) : ℝ) : ℂ) := fun z ↦ by
    have hpos : 0 < 1 - (z.1.natNorm : ℝ) ^ (-r) := sub_pos.mpr
      (Real.rpow_lt_one_of_one_lt_of_neg
        (by exact_mod_cast two_le_natNorm_of_prime z.2) (by linarith))
    have hcp : (z.1.natNorm : ℂ) ^ (-(r : ℂ)) = (((z.1.natNorm : ℝ) ^ (-r) : ℝ) : ℂ) := by
      rw [← Complex.ofReal_natCast, ← Complex.ofReal_neg, ← Complex.ofReal_cpow (by positivity)]
    rw [hcp, ← Complex.ofReal_one, ← Complex.ofReal_sub, ← Complex.ofReal_log hpos.le,
      ← Complex.ofReal_neg]
  have him : (∑' z : {z : EisensteinInt // Prime z},
      -Complex.log (1 - (z.1.natNorm : ℂ) ^ (-(r : ℂ)))).im = 0 := by
    simp_rw [hreal, ← Complex.ofReal_tsum, Complex.ofReal_im]
  refine ⟨?_, him⟩
  rw [boldZ3_eq_exp_tsum_neg_log (by simpa using hr), Complex.exp_re, him, Real.cos_zero, mul_one]

/-- Real Möbius–Euler product formula for `boldZ3` (`s > 1`):
`∏' n : ℕ+, (boldZ3 (n * s)).re ^ (μ(n) / n) = exp (Z3 s).re`. -/
theorem hasProd_rpow_moebius_div_boldZ3_re {s : ℝ} (hs : 1 < s) :
    HasProd (fun n : ℕ+ ↦
      (boldZ3 ((n * s : ℝ) : ℂ)).re ^ ((ArithmeticFunction.moebius n : ℝ) / n))
      (Real.exp (Z3 (s : ℂ)).re) := by
  have hsC : 1 < (s : ℂ).re := by simpa using hs
  have hsumR : HasSum (fun n : ℕ+ ↦ ((ArithmeticFunction.moebius n : ℝ) / n) *
      Real.log (boldZ3 ((n * s : ℝ) : ℂ)).re) (Z3 (s : ℂ)).re := by
    refine (hasSum_re (hasSum_moebius_div_tsum_neg_log_boldZ3 hsC)).congr_fun fun n ↦ ?_
    have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
    have hb := boldZ3_ofReal_re_eq_exp (show 1 < (n : ℝ) * s by nlinarith)
    have hrew : (∑' z : {z : EisensteinInt // Prime z},
        -Complex.log (1 - (z.1.natNorm : ℂ) ^ (-((n : ℂ) * (s : ℂ))))) =
        ∑' z : {z : EisensteinInt // Prime z},
          -Complex.log (1 - (z.1.natNorm : ℂ) ^ (-((n * s : ℝ) : ℂ))) :=
      tsum_congr fun z ↦ by congr 3; push_cast; rfl
    rw [hrew, hb.1, Real.log_exp,
      show ((ArithmeticFunction.moebius n : ℂ) / n) =
        (((ArithmeticFunction.moebius n : ℝ) / n : ℝ) : ℂ) by push_cast; rfl,
      Complex.mul_re, Complex.ofReal_re, Complex.ofReal_im, hb.2, zero_mul, sub_zero]
  refine hsumR.rexp.congr_fun fun n ↦ ?_
  have hn1 : (1 : ℝ) ≤ (n : ℝ) := by exact_mod_cast n.pos
  have hpos : 0 < (boldZ3 ((n * s : ℝ) : ℂ)).re := by
    rw [(boldZ3_ofReal_re_eq_exp (by nlinarith)).1]; exact Real.exp_pos _
  dsimp only [Function.comp_apply]; rw [Real.rpow_def_of_pos hpos, mul_comm]

private def eisensteinPrimeCoeff (n : ℕ) : ℂ :=
  if n = 3 then 6
  else if n.Prime ∧ n % 3 = 1 then 12
  else if n.sqrt.Prime ∧ n.sqrt % 3 = 2 ∧ n = n.sqrt ^ 2 then 6
  else 0

private lemma abscissa_eisensteinPrimeCoeff_lt {s : ℂ} (hs : 1 < s.re) :
    LSeries.abscissaOfAbsConv eisensteinPrimeCoeff < s.re := by
  have habsc : LSeries.abscissaOfAbsConv eisensteinPrimeCoeff ≤ 1 :=
    LSeries.abscissaOfAbsConv_le_of_le_const ⟨12, fun n _ ↦ by
      dsimp [eisensteinPrimeCoeff]; split_ifs <;> norm_num⟩
  exact habsc.trans_lt (by simpa using EReal.coe_lt_coe_iff.mpr hs)

private lemma eisensteinPrimeCoeff_baseNorm (p : Nat.Primes) :
    eisensteinPrimeCoeff (baseNorm p) = if (p : ℕ) % 3 = 1 then 12 else 6 := by
  dsimp [eisensteinPrimeCoeff, baseNorm]
  rcases primes_mod_three_cases p with h3 | h1 | h2
  · simp [h3]
  · simp [h1, show (p : ℕ) ≠ 3 by omega, p.2]
  · have hnp : ¬ ((p : ℕ) ^ 2).Prime := not_prime_sq p.2
    have hne3 : (p : ℕ) ^ 2 ≠ 3 := by have := p.2.two_le; nlinarith
    have hsq : ((p : ℕ) ^ 2).sqrt = p := by rw [sq, Nat.sqrt_eq]
    simp [h2, hnp, hne3, hsq, p.2]

private lemma eisensteinPrimeCoeff_eq_zero_of_not_mem_range {n : ℕ}
    (hn : n ∉ Set.range baseNorm) : eisensteinPrimeCoeff n = 0 := by
  dsimp [eisensteinPrimeCoeff]
  split_ifs with h3 h1 h2
  · exact absurd ⟨pThree, by simp [pThree, baseNorm, h3]⟩ hn
  · exact absurd ⟨⟨n, h1.1⟩, by simp [baseNorm, show n % 3 ≠ 2 by omega]⟩ hn
  · exact absurd ⟨⟨n.sqrt, h2.1⟩, by simp [baseNorm, h2.2.1, ← h2.2.2]⟩ hn
  · rfl

private lemma tsum_eisensteinPrime_eq_tsum_coeff {g : ℕ → ℂ}
    (hg : Summable (fun n : ℕ ↦ eisensteinPrimeCoeff n * g n)) :
    Summable (fun z : {z : EisensteinInt // Prime z} ↦ g z.1.natNorm) ∧
      ∑' z : {z : EisensteinInt // Prime z}, g z.1.natNorm =
        ∑' n : ℕ, eisensteinPrimeCoeff n * g n := by
  have hg_norm : Summable (fun p : Nat.Primes ↦
      ‖eisensteinPrimeCoeff (baseNorm p) * g (baseNorm p)‖) :=
    (baseNorm_injective.summable_iff fun n hn ↦ by
      rw [eisensteinPrimeCoeff_eq_zero_of_not_mem_range hn, zero_mul, norm_zero]).mpr hg.norm
  have hnorm_sig : Summable (fun p : Σ q : Nat.Primes, eisensteinPrimeBase ⁻¹' {q} ↦
      ‖g p.2.1.1.natNorm‖) := by
    refine (summable_sigma_of_nonneg fun _ ↦ norm_nonneg _).mpr ⟨fun q ↦ by
      have : Finite (eisensteinPrimeBase ⁻¹' {q}) := eisensteinPrimeFiber_finite q
      exact Summable.of_finite, hg_norm.congr fun q ↦ ?_⟩
    rw [eisensteinPrimeFiber_tsum (fun n ↦ ‖g n‖) q, norm_mul, eisensteinPrimeCoeff_baseNorm]
    congr 1; split_ifs <;> norm_num
  let eSig : (Σ q : Nat.Primes, eisensteinPrimeBase ⁻¹' {q}) ≃ {z : EisensteinInt // Prime z} :=
    ⟨fun p ↦ p.2.1, fun z ↦ ⟨eisensteinPrimeBase z, z, rfl⟩,
      fun ⟨q, z, hz⟩ ↦ by subst hz; rfl, fun _ ↦ rfl⟩
  have hz_sum : Summable (fun z : {z : EisensteinInt // Prime z} ↦ g z.1.natNorm) :=
    eSig.summable_iff.mp (Summable.of_norm hnorm_sig)
  refine ⟨hz_sum, ?_⟩
  have hsupp : Function.support (fun n : ℕ ↦ eisensteinPrimeCoeff n * g n) ⊆
      Set.range baseNorm := fun n hn ↦ by
    by_contra hnr
    exact hn (by dsimp only; rw [eisensteinPrimeCoeff_eq_zero_of_not_mem_range hnr, zero_mul])
  rw [← (hz_sum.hasSum.tsum_fiberwise eisensteinPrimeBase).tsum_eq]
  simp_rw [eisensteinPrimeFiber_tsum g, ← eisensteinPrimeCoeff_baseNorm]
  exact baseNorm_injective.tsum_eq hsupp

private lemma Z3_eq_LSeries {w : ℂ} (hw : 1 < w.re) :
    Z3 w = LSeries eisensteinPrimeCoeff w := by
  have hls : LSeriesSummable eisensteinPrimeCoeff w :=
    LSeriesSummable_of_abscissaOfAbsConv_lt_re (abscissa_eisensteinPrimeCoeff_lt hw)
  have hg := (tsum_eisensteinPrime_eq_tsum_coeff
    (g := fun n : ℕ ↦ if n = 0 then 0 else (n : ℂ) ^ (-w)) (hls.congr fun n ↦ by
      rcases eq_or_ne n 0 with rfl | hn <;>
        simp [LSeries.term_of_ne_zero, *, div_eq_mul_inv, Complex.cpow_neg])).2
  have h1 : (∑' z : {z : EisensteinInt // Prime z}, (z.1.natNorm : ℂ) ^ (-w)) =
      ∑' z : {z : EisensteinInt // Prime z},
        if z.1.natNorm = 0 then (0 : ℂ) else (z.1.natNorm : ℂ) ^ (-w) :=
    tsum_congr fun z ↦ by
      have := two_le_natNorm_of_prime z.2
      exact (ite_eq_right (by omega : z.1.natNorm ≠ 0)).symm
  rw [Z3_apply, h1, hg, LSeries]
  refine tsum_congr fun n ↦ ?_
  rcases eq_or_ne n 0 with rfl | hn <;>
    simp [LSeries.term_of_ne_zero, *, div_eq_mul_inv, Complex.cpow_neg]

private lemma summable_eisensteinPrime_log_cpow_and_deriv {s : ℂ} (hs : 1 < s.re) :
    Summable (fun z : {z : EisensteinInt // Prime z} ↦
      (Real.log z.1.natNorm : ℂ) * (z.1.natNorm : ℂ) ^ (-s)) ∧
      deriv Z3 s = -∑' z : {z : EisensteinInt // Prime z},
        (Real.log z.1.natNorm : ℂ) * (z.1.natNorm : ℂ) ^ (-s) := by
  have hlt := abscissa_eisensteinPrimeCoeff_lt hs
  have hterm : ∀ n : ℕ, LSeries.term (LSeries.logMul eisensteinPrimeCoeff) s n =
      eisensteinPrimeCoeff n *
        (if n = 0 then (0 : ℂ) else (Real.log n : ℂ) * (n : ℂ) ^ (-s)) := fun n ↦ by
    rcases eq_or_ne n 0 with rfl | hn
    · simp
    · rw [ite_eq_right hn, LSeries.term_of_ne_zero hn, LSeries.logMul,
        ← Complex.ofReal_natCast, Complex.ofReal_log (Nat.cast_nonneg n),
        div_eq_mul_inv, ← Complex.cpow_neg]; ring
  have hg := tsum_eisensteinPrime_eq_tsum_coeff
    (g := fun n ↦ if n = 0 then 0 else (Real.log n : ℂ) * (n : ℂ) ^ (-s))
    ((LSeriesSummable_logMul_of_lt_re hlt).congr hterm)
  have hcongr_z : (fun z : {z : EisensteinInt // Prime z} ↦
      if z.1.natNorm = 0 then (0 : ℂ)
      else (Real.log z.1.natNorm : ℂ) * (z.1.natNorm : ℂ) ^ (-s)) =
      fun z ↦ (Real.log z.1.natNorm : ℂ) * (z.1.natNorm : ℂ) ^ (-s) := funext fun z ↦ by
    have := two_le_natNorm_of_prime z.2; exact ite_eq_right (by omega : z.1.natNorm ≠ 0)
  have hev : Z3 =ᶠ[𝓝 s] LSeries eisensteinPrimeCoeff :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{w | 1 < w.re}, (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hs,
        fun _ hw ↦ Z3_eq_LSeries hw⟩
  refine ⟨hg.1.congr fun z ↦ congrFun hcongr_z z, ?_⟩
  rw [hev.deriv_eq, LSeries_deriv hlt, LSeries]; congr 1; simp_rw [hterm, ← hg.2, hcongr_z]

/-- Derivative of `Z3` on `1 < s.re`:
`deriv Z3 s = -∑' (z prime), (log N(z)) * N(z)^(-s)`. -/
theorem deriv_Z3_eq_neg_tsum {s : ℂ} (hs : 1 < s.re) :
    deriv Z3 s = -∑' z : {z : EisensteinInt // Prime z},
      (Real.log z.1.natNorm : ℂ) * (z.1.natNorm : ℂ) ^ (-s) :=
  (summable_eisensteinPrime_log_cpow_and_deriv hs).2

private lemma boldZ3_logDeriv_eq_tsum_primes {w : ℂ} (hw : 1 < w.re) :
    Summable (fun p : Nat.Primes ↦ ∑' k : ℕ, 6 * (1 + chi3 (p : ℕ) ^ (k + 1)) *
      (Real.log p : ℂ) * (p : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * w)) ∧
      -(deriv boldZ3 w / boldZ3 w) = ∑' p : Nat.Primes, ∑' k : ℕ,
        6 * (1 + chi3 (p : ℕ) ^ (k + 1)) * (Real.log p : ℂ) *
          (p : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * w) := by
  have hw1 : w ≠ 1 := fun h ↦ by rw [h, Complex.one_re] at hw; linarith
  have hbold_eq : boldZ3 =ᶠ[𝓝 w] fun u ↦ riemannZeta u ^ 6 * L3 u ^ 6 :=
    Filter.eventuallyEq_iff_exists_mem.mpr
      ⟨{u | 1 < u.re}, (isOpen_lt continuous_const Complex.continuous_re).mem_nhds hw,
        fun _ hu ↦ boldZ3_eq_riemannZeta_mul_L3 hu⟩
  have hdiff_L : DifferentiableAt ℂ L3 w := by
    rw [L3_def]; exact (DirichletCharacter.differentiable_LFunction chi3_ne_one) w
  have hz_ne := riemannZeta_ne_zero_of_one_le_re hw.le
  have hL_ne : L3 w ≠ 0 := by
    rw [L3_apply]
    exact DirichletCharacter.LFunction_ne_zero_of_one_le_re chi3 (Or.inl chi3_ne_one) hw.le
  have hd_prod : HasDerivAt (fun u ↦ riemannZeta u ^ 6 * L3 u ^ 6)
      (6 * riemannZeta w ^ 5 * deriv riemannZeta w * L3 w ^ 6 +
        riemannZeta w ^ 6 * (6 * L3 w ^ 5 * deriv L3 w)) w := by
    refine (((differentiableAt_riemannZeta hw1).hasDerivAt.pow 6).mul
      (hdiff_L.hasDerivAt.pow 6)).congr_deriv ?_
    norm_num
  have hlog_deriv : -(deriv boldZ3 w / boldZ3 w) =
      6 * (-deriv riemannZeta w / riemannZeta w + -deriv L3 w / L3 w) := by
    rw [hbold_eq.deriv_eq, hd_prod.deriv, boldZ3_eq_riemannZeta_mul_L3 hw]
    field_simp [hz_ne, hL_ne]; ring
  have hχΛ : -deriv L3 w / L3 w = LSeries (↗chi3 * ↗ArithmeticFunction.vonMangoldt) w := by
    have hL_eq : L3 = DirichletCharacter.LFunction chi3 := L3_def
    rw [hL_eq, DirichletCharacter.deriv_LFunction_eq_deriv_LSeries chi3 hw,
      DirichletCharacter.LFunction_eq_LSeries chi3 hw,
      DirichletCharacter.LSeries_twist_vonMangoldt_eq chi3 hw]
  have hΛ_sum := ArithmeticFunction.LSeriesSummable_vonMangoldt hw
  have hχΛ_sum := DirichletCharacter.LSeriesSummable_twist_vonMangoldt chi3 hw
  let F : ℕ → ℂ := fun m ↦ (6 * (1 + chi3 m)) *
    LSeries.term (↗ArithmeticFunction.vonMangoldt) w m
  have hF_term : ∀ m : ℕ, F m = 6 * (LSeries.term (↗ArithmeticFunction.vonMangoldt) w m +
      LSeries.term (↗chi3 * ↗ArithmeticFunction.vonMangoldt) w m) := fun m ↦ by
    rcases eq_or_ne m 0 with rfl | hm <;>
      simp [F, LSeries.term_of_ne_zero, *, Pi.mul_apply]; ring
  have h_sum_m : Summable F :=
    ((hΛ_sum.add hχΛ_sum).mul_left 6).congr fun m ↦ (hF_term m).symm
  have hsupp : Function.support F ⊆ Set.range (fun q : {m : ℕ // IsPrimePow m} ↦ q.1) := by
    intro m hm; by_contra hnr; apply hm
    have hnp : ¬ IsPrimePow m := fun hm' ↦ hnr ⟨⟨m, hm'⟩, rfl⟩
    rcases eq_or_ne m 0 with rfl | hm0
    · simp [F]
    · simp [F, LSeries.term_of_ne_zero hm0, ArithmeticFunction.vonMangoldt_eq_zero_iff.mpr hnp]
  have hK_sum : Summable (fun q : Nat.Primes × ℕ ↦ F (Nat.Primes.prodNatEquiv q).1) :=
    (Nat.Primes.prodNatEquiv.summable_iff).mpr (h_sum_m.comp_injective Subtype.val_injective)
  have hP_eq : ∀ p : Nat.Primes, ∀ k : ℕ, F (Nat.Primes.prodNatEquiv (p, k)).1 =
      6 * (1 + chi3 (p : ℕ) ^ (k + 1)) * (Real.log p : ℂ) *
        (p : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * w) := fun p k ↦ by
    have hΛ_pow : ArithmeticFunction.vonMangoldt ((p : ℕ) ^ (k + 1)) = Real.log p := by
      rw [ArithmeticFunction.vonMangoldt_apply_pow (Nat.succ_ne_zero k),
        ArithmeticFunction.vonMangoldt_apply_prime p.2]
    have hcpow : (((p : ℕ) ^ (k + 1) : ℕ) : ℂ) ^ w = (p : ℂ) ^ (((k + 1 : ℕ) : ℂ) * w) := by
      rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul (p : ℕ) (k + 1) w]
    change F ((p : ℕ) ^ (k + 1)) = _; dsimp only [F]
    rw [LSeries.term_of_ne_zero (pow_ne_zero _ p.2.ne_zero), hΛ_pow, hcpow, div_eq_mul_inv,
      ← Complex.cpow_neg, ← neg_mul, Nat.cast_pow, map_pow]; ring
  refine ⟨(hK_sum.prod).congr fun p ↦ tsum_congr (hP_eq p), ?_⟩
  rw [hlog_deriv, ← ArithmeticFunction.LSeries_vonMangoldt_eq_deriv_riemannZeta_div hw, hχΛ,
    LSeries, LSeries, ← hΛ_sum.tsum_add hχΛ_sum, ← tsum_mul_left,
    tsum_congr fun m ↦ (hF_term m).symm, ← Subtype.val_injective.tsum_eq hsupp,
    ← Nat.Primes.prodNatEquiv.tsum_eq, hK_sum.tsum_prod' fun p ↦ hK_sum.prod_factor p]
  exact tsum_congr fun p ↦ tsum_congr (hP_eq p)

private lemma summable_eisensteinPrime_log_cpow_mul_nat {w : ℂ} (hw : 1 < w.re) :
    Summable (fun zk : {z : EisensteinInt // Prime z} × ℕ ↦
      (Real.log zk.1.1.natNorm : ℂ) *
        (zk.1.1.natNorm : ℂ) ^ (-((zk.2 + 1 : ℕ) : ℂ) * w)) := by
  have hw_pos : 0 < w.re := zero_lt_one.trans hw
  have hgeom : Summable (fun k : ℕ ↦ ((2 : ℝ) ^ (-w.re)) ^ k) :=
    summable_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _)
      (Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hw_pos))
  rw [← summable_norm_iff]
  refine (((summable_eisensteinPrime_log_cpow_and_deriv hw).1.norm).mul_of_nonneg hgeom
    (fun _ ↦ norm_nonneg _) (fun _ ↦ by positivity)).of_nonneg_of_le
      (fun _ ↦ norm_nonneg _) fun ⟨z, k⟩ ↦ ?_
  have hz2n := two_le_natNorm_of_prime z.2
  have hz_pos : 0 < z.1.natNorm := Nat.lt_of_lt_of_le zero_lt_two hz2n
  have hz2 : (2 : ℝ) ≤ z.1.natNorm := by exact_mod_cast hz2n
  have hsplit : (z.1.natNorm : ℝ) ^ (-((k + 1 : ℕ) : ℝ) * w.re) ≤
      (z.1.natNorm : ℝ) ^ (-w.re) * ((2 : ℝ) ^ (-w.re)) ^ k := by
    simpa using rpow_neg_mul_le hz2 hw_pos (k + 1) (Nat.succ_pos k)
  rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
    Complex.norm_natCast_cpow_of_pos hz_pos, Complex.norm_natCast_cpow_of_pos hz_pos,
    Complex.neg_re, mul_assoc]
  rw [show (-((k + 1 : ℕ) : ℂ) * w).re = -((k + 1 : ℕ) : ℝ) * w.re by simp]
  exact mul_le_mul_of_nonneg_left hsplit (abs_nonneg _)

private lemma summable_log_cpow_geom (q : Nat.Primes) {w : ℂ} (hw : 1 < w.re) :
    Summable (fun k : ℕ ↦ (Real.log q : ℂ) * (q : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * w)) := by
  have hw_pos : 0 < w.re := zero_lt_one.trans hw
  have hq2 : (2 : ℝ) ≤ q := by exact_mod_cast q.2.two_le
  have hgeom := (summable_geometric_of_lt_one (Real.rpow_nonneg (by positivity) _)
    (Real.rpow_lt_one_of_one_lt_of_neg (by linarith : (1 : ℝ) < q)
      (neg_lt_zero.mpr hw_pos))).mul_left (|Real.log q| * (q : ℝ) ^ (-w.re))
  rw [← summable_norm_iff]
  refine hgeom.congr fun k ↦ ?_
  have hq_pos : (0 : ℝ) < q := by positivity
  rw [norm_mul, Complex.norm_real, Real.norm_eq_abs, Complex.norm_natCast_cpow_of_pos q.2.pos,
    show (-((k + 1 : ℕ) : ℂ) * w).re = -w.re + (k : ℝ) * (-w.re) by simp; ring,
    Real.rpow_add hq_pos, mul_comm (k : ℝ) (-w.re), Real.rpow_mul hq_pos.le, Real.rpow_natCast]
  ring

private lemma tsum_log_cpow_mul_nat_inert (q : Nat.Primes) (hq2 : (q : ℕ) % 3 = 2)
    {w : ℂ} (hw : 1 < w.re) :
    (∑' k : ℕ, 6 * (1 + chi3 (q : ℕ) ^ (k + 1)) * (Real.log q : ℂ) *
        (q : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * w)) =
      6 * ∑' j : ℕ, (Real.log ((q : ℕ) ^ 2 : ℕ) : ℂ) *
        (((q : ℕ) ^ 2 : ℕ) : ℂ) ^ (-((j + 1 : ℕ) : ℂ) * w) := by
  have hchip : chi3 (q : ℕ) = -1 := by
    rw [show ((q : ℕ) : ZMod 3) = 2 by rw [← ZMod.natCast_mod, hq2]; rfl, chi3_two]
  have hlog2 : (Real.log ((q : ℕ) ^ 2 : ℕ) : ℂ) = 2 * (Real.log q : ℂ) := by
    rw [Nat.cast_pow, Real.log_pow, Complex.ofReal_mul, Complex.ofReal_natCast]; norm_num
  have hcp : ∀ j : ℕ, (((q : ℕ) ^ 2 : ℕ) : ℂ) ^ (-((j + 1 : ℕ) : ℂ) * w) =
      (q : ℂ) ^ (-((2 * j + 1 + 1 : ℕ) : ℂ) * w) := fun j ↦ by
    rw [Nat.cast_pow, ← Complex.natCast_cpow_natCast_mul (q : ℕ) 2]; congr 1; push_cast; ring
  have hsum_j : Summable (fun j : ℕ ↦ (Real.log ((q : ℕ) ^ 2 : ℕ) : ℂ) *
      (((q : ℕ) ^ 2 : ℕ) : ℂ) ^ (-((j + 1 : ℕ) : ℂ) * w)) := by
    have hcomp : Summable (fun j : ℕ ↦
        (Real.log q : ℂ) * (q : ℂ) ^ (-((2 * j + 1 + 1 : ℕ) : ℂ) * w)) :=
      (summable_log_cpow_geom q hw).comp_injective
        (fun a b (hab : 2 * a + 1 = 2 * b + 1) ↦ by omega)
    exact (hcomp.mul_left 2).congr fun j ↦ by rw [hlog2, hcp]; ring
  simp_rw [hchip]
  let f : ℕ → ℂ := fun k ↦ 6 * (1 + (-1 : ℂ) ^ (k + 1)) * (Real.log q : ℂ) *
    (q : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * w)
  have hodd : HasSum (fun j : ℕ ↦ f (2 * j + 1))
      (6 * ∑' j : ℕ, (Real.log ((q : ℕ) ^ 2 : ℕ) : ℂ) *
        (((q : ℕ) ^ 2 : ℕ) : ℂ) ^ (-((j + 1 : ℕ) : ℂ) * w)) := by
    refine (hsum_j.hasSum.mul_left 6).congr_fun fun j ↦ ?_
    have hneg1 : (-1 : ℂ) ^ (2 * j + 1 + 1) = 1 := by
      rw [show 2 * j + 1 + 1 = 2 * (j + 1) by omega]; exact Even.neg_one_pow (even_two_mul _)
    dsimp only [f]; rw [hneg1, hlog2, hcp]; ring
  have heven : HasSum (fun j : ℕ ↦ f (2 * j)) 0 := by
    have hz : (fun j : ℕ ↦ f (2 * j)) = fun _ ↦ 0 := funext fun j ↦ by
      dsimp only [f]; rw [Odd.neg_one_pow ⟨j, rfl⟩]; ring
    rw [hz]; exact hasSum_zero
  have hcomb := HasSum.even_add_odd (f := f) heven hodd
  rw [zero_add] at hcomb; exact hcomb.tsum_eq

private lemma hasSum_neg_logDeriv_boldZ3 {w : ℂ} (hw : 1 < w.re) :
    HasSum (fun zk : {z : EisensteinInt // Prime z} × ℕ ↦
      (Real.log zk.1.1.natNorm : ℂ) *
        (zk.1.1.natNorm : ℂ) ^ (-((zk.2 + 1 : ℕ) : ℂ) * w))
      (-(deriv boldZ3 w / boldZ3 w)) := by
  have hprimes := boldZ3_logDeriv_eq_tsum_primes hw
  have hzk_sum := summable_eisensteinPrime_log_cpow_mul_nat hw
  let g : ℕ → ℂ := fun n ↦ ∑' k : ℕ, (Real.log n : ℂ) * (n : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * w)
  have h_eq3 : (∑' k : ℕ, 6 * (1 + chi3 (pThree : ℕ) ^ (k + 1)) *
      (Real.log (pThree : ℕ) : ℂ) * ((pThree : ℕ) : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * w)) =
      6 * g 3 := by
    have hchi3 : chi3 (3 : ℕ) = 0 := by rw [show ((3 : ℕ) : ZMod 3) = 0 by decide, chi3_zero]
    rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_
    rw [show (pThree : ℕ) = 3 from rfl, hchi3, zero_pow (Nat.succ_ne_zero k)]; ring
  have h_eq1 : (∑' p : {p : Nat.Primes // (p : ℕ) % 3 = 1},
      ∑' k : ℕ, 6 * (1 + chi3 (p.1 : ℕ) ^ (k + 1)) * (Real.log (p.1 : ℕ) : ℂ) *
        ((p.1 : ℕ) : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * w)) =
      12 * ∑' p : {p : Nat.Primes // (p : ℕ) % 3 = 1}, g (p.1 : ℕ) := by
    rw [← tsum_mul_left]; refine tsum_congr fun p ↦ ?_
    have hchip : chi3 (p.1 : ℕ) = 1 := by
      rw [show ((p.1 : ℕ) : ZMod 3) = 1 by rw [← ZMod.natCast_mod, p.2]; rfl, chi3_one]
    rw [← tsum_mul_left]; refine tsum_congr fun k ↦ ?_; rw [hchip, one_pow]; ring
  have h_eq2 : (∑' p : {p : Nat.Primes // (p : ℕ) % 3 = 2},
      ∑' k : ℕ, 6 * (1 + chi3 (p.1 : ℕ) ^ (k + 1)) * (Real.log (p.1 : ℕ) : ℂ) *
        ((p.1 : ℕ) : ℂ) ^ (-((k + 1 : ℕ) : ℂ) * w)) =
      6 * ∑' p : {p : Nat.Primes // (p : ℕ) % 3 = 2}, g ((p.1 : ℕ) ^ 2) := by
    rw [← tsum_mul_left]; exact tsum_congr fun p ↦ tsum_log_cpow_mul_nat_inert p.1 p.2 hw
  have h_ep := tsum_eisensteinPrime_of_natNorm (g := g) hzk_sum.prod
  have hz_eq : -(deriv boldZ3 w / boldZ3 w) =
      ∑' zk : {z : EisensteinInt // Prime z} × ℕ,
        (Real.log zk.1.1.natNorm : ℂ) * (zk.1.1.natNorm : ℂ) ^ (-((zk.2 + 1 : ℕ) : ℂ) * w) := by
    rw [hprimes.2, tsum_primes_split hprimes.1, h_eq3, h_eq1, h_eq2, ← add_assoc, ← h_ep,
      ← hzk_sum.tsum_prod' fun z ↦ hzk_sum.prod_factor z]
  exact hz_eq ▸ hzk_sum.hasSum

private def pnatProdMapE (p : ℕ+ × ℕ) : ℕ+ :=
  ⟨(p.1 : ℕ) * (p.2 + 1), mul_pos p.1.pos (Nat.succ_pos _)⟩

private def divisorFiberEquivE (m : ℕ+) :
    {p : ℕ+ × ℕ // pnatProdMapE p = m} ≃ (m : ℕ).divisors where
  toFun p := ⟨p.1.1, Nat.mem_divisors.mpr ⟨⟨p.1.2 + 1, by
    simpa [pnatProdMapE] using congrArg PNat.val p.2.symm⟩, m.pos.ne'⟩⟩
  invFun d :=
    ⟨(⟨d.1, Nat.pos_of_mem_divisors d.2⟩, (m : ℕ) / d.1 - 1), by
      have hd_dvd := Nat.dvd_of_mem_divisors d.2
      have hq_pos := Nat.div_pos (Nat.le_of_dvd m.pos hd_dvd) (Nat.pos_of_mem_divisors d.2)
      refine PNat.coe_inj.mp ?_; change d.1 * ((m : ℕ) / d.1 - 1 + 1) = (m : ℕ)
      rw [Nat.sub_add_cancel hq_pos, Nat.mul_div_cancel' hd_dvd]⟩
  left_inv p := by
    rcases p with ⟨⟨n, k⟩, hp⟩
    have hp_val : (n : ℕ) * (k + 1) = (m : ℕ) := by
      simpa [pnatProdMapE] using congrArg PNat.val hp
    exact Subtype.ext (Prod.ext (Subtype.ext rfl) (by simp [← hp_val]))
  right_inv _ := rfl

private lemma hasSum_moebius_mul_pnatProdMapE {g : ℕ+ → ℂ}
    (hg : Summable (fun nk : ℕ+ × ℕ ↦
      (ArithmeticFunction.moebius nk.1 : ℂ) * g (pnatProdMapE nk))) :
    HasSum (fun nk : ℕ+ × ℕ ↦
      (ArithmeticFunction.moebius nk.1 : ℂ) * g (pnatProdMapE nk)) (g 1) := by
  have h_sum_mu : ∀ m : ℕ+, (∑ d ∈ (m : ℕ).divisors, (ArithmeticFunction.moebius d : ℂ)) =
      if m = 1 then 1 else 0 := fun m ↦ by
    have hm := congrArg (fun f : ArithmeticFunction ℤ ↦ f (m : ℕ))
      ArithmeticFunction.moebius_mul_coe_zeta
    rw [ArithmeticFunction.coe_mul_zeta_apply, ArithmeticFunction.one_apply] at hm
    have hcast := congrArg (Int.cast : ℤ → ℂ) hm; push_cast at hcast
    simpa [show (m : ℕ) = 1 ↔ m = 1 by simp] using hcast
  have h_fib_val : ∀ m : ℕ+,
      (∑' nk : {nk : ℕ+ × ℕ // pnatProdMapE nk = m},
        (ArithmeticFunction.moebius nk.1.1 : ℂ) * g (pnatProdMapE nk.1)) =
        if m = 1 then g 1 else 0 := fun m ↦ by
    rw [← (divisorFiberEquivE m).symm.tsum_eq, tsum_fintype, Finset.univ_eq_attach]
    have hsum : (∑ d ∈ (m : ℕ).divisors.attach,
        (ArithmeticFunction.moebius ((divisorFiberEquivE m).symm d).1.1 : ℂ) *
          g (pnatProdMapE ((divisorFiberEquivE m).symm d).1)) =
        (∑ d ∈ (m : ℕ).divisors, (ArithmeticFunction.moebius d : ℂ)) * g m := by
      rw [Finset.sum_mul, ← Finset.sum_attach (m : ℕ).divisors]
      refine Finset.sum_congr rfl fun d _ ↦ ?_
      change (ArithmeticFunction.moebius d.1 : ℂ) *
        g (pnatProdMapE ((divisorFiberEquivE m).symm d).1) = _
      rw [((divisorFiberEquivE m).symm d).2]
    rw [hsum, h_sum_mu m]; split_ifs with hm1 <;> simp [hm1]
  exact (HasSum.unique ((hg.hasSum.tsum_fiberwise pnatProdMapE).congr_fun
    fun m ↦ (h_fib_val m).symm) (hasSum_ite_eq 1 (g 1))) ▸ hg.hasSum

/-- Logarithmic-derivative Möbius identity for `boldZ3` and `Z3` (`1 < s.re`):
`∑' (n : ℕ+), μ(n) * (deriv boldZ3 (n * s) / boldZ3 (n * s)) = deriv Z3 s`. -/
theorem hasSum_moebius_mul_logDeriv_boldZ3 {s : ℂ} (hs : 1 < s.re) :
    HasSum (fun n : ℕ+ ↦ (ArithmeticFunction.moebius n : ℂ) *
      (deriv boldZ3 ((n : ℂ) * s) / boldZ3 ((n : ℂ) * s))) (deriv Z3 s) := by
  have hs_pos : 0 < s.re := zero_lt_one.trans hs
  let H : ℕ+ × ({z : EisensteinInt // Prime z} × ℕ) → ℂ := fun p ↦
    -(ArithmeticFunction.moebius p.1 : ℂ) * ((Real.log p.2.1.1.natNorm : ℂ) *
      (p.2.1.1.natNorm : ℂ) ^ (-((pnatProdMapE (p.1, p.2.2) : ℕ) : ℂ) * s))
  have hH_sum : Summable H := by
    have hr_lt : (2 : ℝ) ^ (-s.re) < 1 :=
      Real.rpow_lt_one_of_one_lt_of_neg one_lt_two (neg_lt_zero.mpr hs_pos)
    have hzk := ((summable_eisensteinPrime_log_cpow_and_deriv hs).1.norm).mul_of_nonneg
      (summable_geometric_of_lt_one (Real.rpow_nonneg zero_le_two _) hr_lt)
      (fun _ ↦ norm_nonneg _) (fun _ ↦ by positivity)
    rw [← summable_norm_iff]
    refine ((summable_geom_pnat_sub_one_r (Real.rpow_nonneg zero_le_two _) hr_lt).mul_of_nonneg
      hzk (fun _ ↦ by positivity) (fun _ ↦ by positivity)).of_nonneg_of_le
        (fun _ ↦ norm_nonneg _) fun ⟨n, z, k⟩ ↦ ?_
    have hz2n := two_le_natNorm_of_prime z.2
    have hz_pos : 0 < z.1.natNorm := Nat.lt_of_lt_of_le zero_lt_two hz2n
    have hz2 : (2 : ℝ) ≤ z.1.natNorm := by exact_mod_cast hz2n
    have hmu : ‖-(ArithmeticFunction.moebius n : ℂ)‖ ≤ 1 := by
      simpa [Complex.norm_intCast] using
        (Int.cast_le (R := ℝ)).mpr (ArithmeticFunction.abs_moebius_le_one (n := n))
    have hexp_ge : 1 + ((n : ℕ) - 1) + k ≤ (pnatProdMapE (n, k) : ℕ) := by
      have hn1 : 1 + ((n : ℕ) - 1) = (n : ℕ) := by have := n.pos; omega
      dsimp [pnatProdMapE]; nlinarith [n.pos, hn1]
    have hle1 : (z.1.natNorm : ℝ) ^ (-((pnatProdMapE (n, k) : ℕ) : ℝ) * s.re) ≤
        (z.1.natNorm : ℝ) ^ (-((1 + ((n : ℕ) - 1) + k : ℕ) : ℝ) * s.re) :=
      Real.rpow_le_rpow_of_exponent_le (by linarith) (by
        have : ((1 + ((n : ℕ) - 1) + k : ℕ) : ℝ) ≤ (pnatProdMapE (n, k) : ℕ) := by
          exact_mod_cast hexp_ge
        nlinarith)
    have hm1 := rpow_neg_mul_le hz2 hs_pos (1 + ((n : ℕ) - 1) + k) (by omega)
    rw [show 1 + ((n : ℕ) - 1) + k - 1 = ((n : ℕ) - 1) + k by omega, pow_add] at hm1
    dsimp only; dsimp only [H]
    rw [norm_mul, norm_mul, Complex.norm_real, Real.norm_eq_abs,
      Complex.norm_natCast_cpow_of_pos hz_pos,
      show (-((pnatProdMapE (n, k) : ℕ) : ℂ) * s).re =
        -((pnatProdMapE (n, k) : ℕ) : ℝ) * s.re by simp]
    have hlog_eq : ‖(Real.log z.1.natNorm : ℂ) * (z.1.natNorm : ℂ) ^ (-s)‖ =
        |Real.log z.1.natNorm| * (z.1.natNorm : ℝ) ^ (-s.re) := by
      rw [norm_mul, Complex.norm_real, Real.norm_eq_abs,
        Complex.norm_natCast_cpow_of_pos hz_pos, Complex.neg_re]
    exact (mul_le_mul hmu (mul_le_mul_of_nonneg_left (hle1.trans hm1) (abs_nonneg _))
      (by positivity) zero_le_one).trans_eq (by rw [hlog_eq]; ring)
  have h_row : ∀ n : ℕ+, HasSum (fun zk : {z : EisensteinInt // Prime z} × ℕ ↦ H (n, zk))
      ((ArithmeticFunction.moebius n : ℂ) *
        (deriv boldZ3 ((n : ℂ) * s) / boldZ3 ((n : ℂ) * s))) := fun n ↦ by
    have hns : 1 < ((n : ℂ) * s).re := by
      have : (1 : ℝ) ≤ n := by exact_mod_cast n.pos
      rw [show ((n : ℂ) * s).re = (n : ℝ) * s.re by simp]; nlinarith
    have hbold := (hasSum_neg_logDeriv_boldZ3 hns).mul_left (-(ArithmeticFunction.moebius n : ℂ))
    rw [show -(ArithmeticFunction.moebius n : ℂ) *
        (-(deriv boldZ3 ((n : ℂ) * s) / boldZ3 ((n : ℂ) * s))) =
        (ArithmeticFunction.moebius n : ℂ) *
          (deriv boldZ3 ((n : ℂ) * s) / boldZ3 ((n : ℂ) * s)) by ring] at hbold
    refine hbold.congr_fun fun ⟨z, k⟩ ↦ ?_
    dsimp only [H]
    rw [show ((pnatProdMapE (n, k) : ℕ) : ℂ) = (n : ℂ) * ((k + 1 : ℕ) : ℂ) by
      dsimp [pnatProdMapE]; push_cast; rfl,
      show -((k + 1 : ℕ) : ℂ) * ((n : ℂ) * s) = -((n : ℂ) * ((k + 1 : ℕ) : ℂ)) * s by ring]
  let e : {z : EisensteinInt // Prime z} × (ℕ+ × ℕ) ≃
      ℕ+ × ({z : EisensteinInt // Prime z} × ℕ) :=
    ⟨fun ⟨z, n, k⟩ ↦ (n, z, k), fun ⟨n, z, k⟩ ↦ (z, n, k), fun ⟨_, _, _⟩ ↦ rfl,
      fun ⟨_, _, _⟩ ↦ rfl⟩
  have he_sum : Summable (H ∘ e) := e.summable_iff.mpr hH_sum
  have h_col : ∀ z : {z : EisensteinInt // Prime z},
      HasSum (fun nk : ℕ+ × ℕ ↦ H (e (z, nk)))
        (-(Real.log z.1.natNorm : ℂ) * (z.1.natNorm : ℂ) ^ (-s)) := fun z ↦ by
    have h := hasSum_moebius_mul_pnatProdMapE
      (g := fun m : ℕ+ ↦ -(Real.log z.1.natNorm : ℂ) *
        (z.1.natNorm : ℂ) ^ (-((m : ℕ) : ℂ) * s))
      ((he_sum.prod_factor z).congr fun ⟨n, k⟩ ↦ by dsimp [H, e]; ring)
    rw [show (-(Real.log z.1.natNorm : ℂ) *
        (z.1.natNorm : ℂ) ^ (-(((1 : ℕ+) : ℕ) : ℂ) * s)) =
        -(Real.log z.1.natNorm : ℂ) * (z.1.natNorm : ℂ) ^ (-s) by simp] at h
    exact h.congr_fun fun ⟨n, k⟩ ↦ by dsimp [H, e]; ring
  have h_outer : HasSum (fun z : {z : EisensteinInt // Prime z} ↦
      -(Real.log z.1.natNorm : ℂ) * (z.1.natNorm : ℂ) ^ (-s)) (deriv Z3 s) := by
    rw [deriv_Z3_eq_neg_tsum hs, ← tsum_neg]
    convert (summable_eisensteinPrime_log_cpow_and_deriv hs).1.neg.hasSum using 2 with z; ring
  have hsig_has : HasSum
      (fun p : Σ z : {z : EisensteinInt // Prime z}, ℕ+ × ℕ ↦ (H ∘ e) (p.1, p.2))
      (deriv Z3 s) :=
    HasSum.sigma_of_hasSum h_outer h_col
      ((Equiv.sigmaEquivProd {z : EisensteinInt // Prime z} (ℕ+ × ℕ)).summable_iff.mpr he_sum)
  have he_has : HasSum (H ∘ e) (deriv Z3 s) :=
    (Equiv.sigmaEquivProd {z : EisensteinInt // Prime z} (ℕ+ × ℕ)).hasSum_iff.mp hsig_has
  exact (e.hasSum_iff.mp he_has).prod_fiberwise h_row

/-! ### 4. Analytic continuation and `|Π_3| = |P_3|^{12}` -/

/-- Analytic continuation of `boldZ3` to `ℂ \ {1}` via `boldZ3Cont s = (zeta3 s / 6) ^ 6`. -/
noncomputable def boldZ3Cont (s : ℂ) : ℂ := (zeta3 s / 6) ^ 6

/-- Definitional formula for `boldZ3Cont`. -/
theorem boldZ3Cont_def : boldZ3Cont = fun s ↦ (zeta3 s / 6) ^ 6 := by rfl

/-- Pointwise evaluation formula for `boldZ3Cont`. -/
@[simp] theorem boldZ3Cont_apply (s : ℂ) : boldZ3Cont s = (zeta3 s / 6) ^ 6 := by rfl

/-- `boldZ3Cont` agrees with `boldZ3` on the half-plane `1 < s.re`. -/
theorem boldZ3Cont_eq_boldZ3 {s : ℂ} (hs : 1 < s.re) : boldZ3Cont s = boldZ3 s := by
  rw [boldZ3Cont_apply, boldZ3_eq_zeta3_div_six_pow hs]

/-- Value at `s = 0`: `boldZ3Cont 0 = 1 / 46656`. -/
theorem boldZ3Cont_zero_eq : boldZ3Cont 0 = 1 / 46656 := by
  rw [boldZ3Cont_apply, zeta3_zero_eq]; norm_num

/-- `HasDerivAt` for `boldZ3Cont` at `s = 0`. -/
theorem hasDerivAt_boldZ3Cont_zero :
    HasDerivAt boldZ3Cont (-deriv zeta3 0 / 7776) 0 := by
  rw [boldZ3Cont_def]
  have hd_zeta : HasDerivAt zeta3 (deriv zeta3 0) 0 :=
    hasDerivAt_zeta3_zero.deriv ▸ hasDerivAt_zeta3_zero
  refine ((hd_zeta.div_const (6 : ℂ)).pow 6).congr_deriv ?_
  rw [zeta3_zero_eq]; norm_num; ring

/-- Derivative of `boldZ3Cont` at `s = 0`. -/
theorem deriv_boldZ3Cont_zero : deriv boldZ3Cont 0 = -deriv zeta3 0 / 7776 :=
  hasDerivAt_boldZ3Cont_zero.deriv

/-- Logarithmic derivative of `boldZ3Cont` at `s = 0`:
`deriv boldZ3Cont 0 / boldZ3Cont 0 = -6 * deriv zeta3 0`. -/
theorem logDeriv_boldZ3Cont_zero :
    deriv boldZ3Cont 0 / boldZ3Cont 0 = -6 * deriv zeta3 0 := by
  rw [deriv_boldZ3Cont_zero, boldZ3Cont_zero_eq]; ring

/-- Zeta-regularized logarithmic derivative `Z_3'(0)` via `boldZ3Cont`:
`Z_3'(0) = boldZ3Cont'(0) / (ζ(0) * boldZ3Cont(0))`. -/
noncomputable def eisensteinPrimeLogDerivReg : ℂ :=
  deriv boldZ3Cont 0 / (riemannZeta 0 * boldZ3Cont 0)

/-- Definitional formula for `eisensteinPrimeLogDerivReg`. -/
theorem eisensteinPrimeLogDerivReg_def :
    eisensteinPrimeLogDerivReg = deriv boldZ3Cont 0 / (riemannZeta 0 * boldZ3Cont 0) := by rfl

/-- Reduction of `Z_3'(0)` to `zeta3`:
`eisensteinPrimeLogDerivReg = 6 * deriv zeta3 0 / (riemannZeta 0 * zeta3 0)`. -/
theorem eisensteinPrimeLogDerivReg_eq_div_zeta3 :
    eisensteinPrimeLogDerivReg = 6 * deriv zeta3 0 / (riemannZeta 0 * zeta3 0) := by
  rw [eisensteinPrimeLogDerivReg_def, mul_comm (riemannZeta 0) (boldZ3Cont 0),
    div_mul_eq_div_div, logDeriv_boldZ3Cont_zero, zeta3_zero_eq]
  ring

/-- Exact evaluation `Z_3'(0) = 12 * deriv zeta3 0`. -/
theorem eisensteinPrimeLogDerivReg_eq :
    eisensteinPrimeLogDerivReg = 12 * deriv zeta3 0 := by
  rw [eisensteinPrimeLogDerivReg_eq_div_zeta3, riemannZeta_zero_eq, zeta3_zero_eq]; ring

/-- Zeta-regularized squared product `|Π_3|^2 = exp (-Re Z_3'(0))` over Eisenstein primes. -/
noncomputable def eisensteinPrimeRegProdSq : ℝ :=
  Real.exp (-eisensteinPrimeLogDerivReg.re)

/-- Definitional formula for `eisensteinPrimeRegProdSq`. -/
theorem eisensteinPrimeRegProdSq_def :
    eisensteinPrimeRegProdSq = Real.exp (-eisensteinPrimeLogDerivReg.re) := by rfl

/-- Zeta-regularized modulus `|Π_3| = √(exp (-Re Z_3'(0)))` over Eisenstein primes. -/
noncomputable def eisensteinPrimeRegProdAbs : ℝ :=
  Real.sqrt eisensteinPrimeRegProdSq

/-- Definitional formula for `eisensteinPrimeRegProdAbs`. -/
theorem eisensteinPrimeRegProdAbs_def :
    eisensteinPrimeRegProdAbs = Real.sqrt eisensteinPrimeRegProdSq := by rfl

/-- Power relation for the squared regularized products: `|Π_3|^2 = |P_3|^{24}`. -/
theorem eisensteinPrimeRegProdSq_eq :
    eisensteinPrimeRegProdSq = eisensteinIntRegProdSq ^ 12 := by
  rw [eisensteinPrimeRegProdSq_def, eisensteinIntRegProdSq_def, eisensteinPrimeLogDerivReg_eq]
  have hre : -(12 * deriv zeta3 0).re = (12 : ℕ) * -(deriv zeta3 0).re := by simp
  rw [hre, Real.exp_nat_mul]

/-- Main power relation for Eisenstein primes: `|Π_3| = |P_3|^{12}`. -/
theorem eisensteinPrimeRegProdAbs_eq :
    eisensteinPrimeRegProdAbs = eisensteinIntRegProdAbs ^ 12 := by
  rw [eisensteinPrimeRegProdAbs_def, eisensteinPrimeRegProdSq_eq, eisensteinIntRegProdAbs_def]
  have hsq_nonneg : 0 ≤ eisensteinIntRegProdSq := by
    rw [eisensteinIntRegProdSq_def]; exact (Real.exp_pos _).le
  rw [show eisensteinIntRegProdSq ^ 12 = (eisensteinIntRegProdSq ^ 6) ^ 2 by ring,
    Real.sqrt_sq (pow_nonneg hsq_nonneg 6),
    show Real.sqrt eisensteinIntRegProdSq ^ 12 = (Real.sqrt eisensteinIntRegProdSq ^ 2) ^ 6 by ring,
    Real.sq_sqrt hsq_nonneg]

/-- Closed-form Gamma evaluation of `|Π_3|`:
`|Π_3| = 27 * Γ(1 / 3) ^ 36 / (4096 * π ^ 12)`. -/
theorem eisensteinPrimeRegProdAbs_eq_gamma :
    eisensteinPrimeRegProdAbs = 27 * Real.Gamma (1 / 3) ^ 36 / (4096 * Real.pi ^ 12) := by
  rw [eisensteinPrimeRegProdAbs_eq, eisensteinIntRegProdAbs_eq, div_pow, mul_pow, mul_pow]
  have h3pow : ((3 : ℝ) ^ (1 / 4 : ℝ)) ^ 12 = 27 := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (by norm_num)]; norm_num
  rw [h3pow]; ring

end Papers.arxiv_2510_24271
