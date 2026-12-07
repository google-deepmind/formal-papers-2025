module

/- Source paper attribution (adapted work):
   Adapted (AI-generated Lean 4 formalization) from: Rishu Garg, Jitender Singh, "Some
   factorization results for formal power series", arXiv:2501.05375,
   https://arxiv.org/abs/2501.05375, DOI: https://doi.org/10.1080/00927872.2025.2561963.
   Original paper copyright (c) 2025 the author(s), licensed under CC BY 4.0
   (https://creativecommons.org/licenses/by/4.0/), provided without warranties (see
   https://creativecommons.org/licenses/by/4.0/legalcode). Modifications: mathematical
   statements and proofs translated and formalized in Lean 4; no endorsement by the original
   authors is implied. See README.md.
-/

public import PaperLib.NumberTheory.NewtonPolygon.HoffmannProduct
public import Mathlib.NumberTheory.Padics.PadicIntegers
public import Mathlib.RingTheory.DedekindDomain.Dvr
public import Mathlib.RingTheory.PowerSeries.Ideal
public import Mathlib.RingTheory.UniqueFactorizationDomain.FactorSet

import Mathlib.Algebra.Squarefree.Basic
import Mathlib.NumberTheory.Padics.RingHoms
import Mathlib.RingTheory.DedekindDomain.Basic

/-!
# Shared Definitions and Valuation Bridges for `arXiv:2501.05375v2`

Shared definitions and canonical carrier bridges for the formalization of *Some factorization
results for formal power series* (`arXiv:2501.05375v2`, Rishu Garg and Jitender Singh).

## Main declarations

* `Papers.arxiv_2501_05375.omegaCount`: number of pairwise nonassociate prime divisors `ω(a)`
  of an element `a` in a unique factorization monoid.
* `Papers.arxiv_2501_05375.bigOmegaCount`: number of prime divisors counted with multiplicity
  `Ω(a)` of an element `a` in a unique factorization monoid.
* `Papers.arxiv_2501_05375.seriesFactorCount`: number of irreducible factors counted with
  multiplicity `Ω_f` of a power series `f ∈ R⟦X⟧` over a PID `R`.
* `Papers.arxiv_2501_05375.dvrRealVal`: `WithTop ℝ`-valued additive valuation on a discrete
  valuation ring `R`, induced by `IsDiscreteValuationRing.addVal R`.
* `Papers.arxiv_2501_05375.isDiscreteValuationRing_atPrime`,
  `Papers.arxiv_2501_05375.pidAtPrimeAddVal`,
  `Papers.arxiv_2501_05375.pidAtPrimeRealVal`: DVR structure and additive valuations on the
  localization `R_{\mathfrak{p}}` of a PID `R` at a prime ideal `\mathfrak{p} = (p)`.

## Source correspondence

* `POWERSERIES2025v4.tex`:
  - Section 2 (`sec:2`, line 136): definitions of `ω(n)`, `Ω(n)`, and `Ω_f`.
  - Section 2 (`th:2G`, `th:6`, `L:1`, `th:8`): discrete valuation ring additive valuation `v` and
    localization valuation `(R_{\mathfrak{p}}, v_p)` for a PID `R` and prime `p`.
  - Section 1 (`th:A2`): `p`-adic valuation bridge on `ℤ_[p]`.
-/

public section

open scoped PowerSeries

namespace Papers.arxiv_2501_05375

section PrimeCounting

variable {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]

/-- Number of pairwise nonassociate prime divisors `ω(a)` of `a` in a unique factorization
monoid. -/
noncomputable def omegaCount (a : R) : ℕ := by
  classical
  exact (Associates.factors' a).toFinset.card

/-- Number of irreducible/prime divisors counted with multiplicity `Ω(a)` of `a` in a unique
factorization monoid. -/
noncomputable def bigOmegaCount (a : R) : ℕ :=
  (UniqueFactorizationMonoid.factors a).card

/-- Definitional unfolding of `omegaCount`. -/
theorem omegaCount_def (a : R) :
    omegaCount a = @Finset.card _ (@Multiset.toFinset _ (Classical.decEq _)
      (Associates.factors' a)) := by
  classical
  rw [omegaCount]
  congr 1
  ext x
  simp

/-- Definitional unfolding of `bigOmegaCount`. -/
theorem bigOmegaCount_def (a : R) :
    bigOmegaCount a = (UniqueFactorizationMonoid.factors a).card := by
  rw [bigOmegaCount]

/-- `ω(0) = 0`. -/
@[simp]
theorem omegaCount_zero : omegaCount (0 : R) = 0 := by
  classical
  rw [omegaCount]
  simp [Associates.factors']

/-- `Ω(0) = 0`. -/
@[simp]
theorem bigOmegaCount_zero : bigOmegaCount (0 : R) = 0 := by
  rw [bigOmegaCount, UniqueFactorizationMonoid.factors_zero, Multiset.card_zero]

/-- `ω(1) = 0`. -/
@[simp]
theorem omegaCount_one : omegaCount (1 : R) = 0 := by
  classical
  rw [omegaCount]
  simp [Associates.factors']

/-- `Ω(1) = 0`. -/
@[simp]
theorem bigOmegaCount_one : bigOmegaCount (1 : R) = 0 := by
  rw [bigOmegaCount, UniqueFactorizationMonoid.factors_one, Multiset.card_zero]

/-- `ω(u) = 0` for any unit `u`. -/
theorem omegaCount_of_isUnit {u : R} (hu : IsUnit u) : omegaCount u = 0 := by
  classical
  rw [omegaCount]
  have hf : UniqueFactorizationMonoid.factors u = 0 :=
    UniqueFactorizationMonoid.factors_of_isUnit hu
  simp [Associates.factors', hf]

/-- `Ω(u) = 0` for any unit `u`. -/
theorem bigOmegaCount_of_isUnit {u : R} (hu : IsUnit u) : bigOmegaCount u = 0 := by
  rw [bigOmegaCount, UniqueFactorizationMonoid.factors_of_isUnit hu, Multiset.card_zero]

/-- `bigOmegaCount a` equals `(Associates.factors' a).card`. -/
theorem bigOmegaCount_eq_card_factors' (a : R) :
    bigOmegaCount a = (Associates.factors' a).card := by
  rw [bigOmegaCount, Associates.factors', Multiset.card_pmap]

/-- `ω(a) ≤ Ω(a)` for every `a`. -/
theorem omegaCount_le_bigOmegaCount (a : R) : omegaCount a ≤ bigOmegaCount a := by
  classical
  rw [omegaCount, bigOmegaCount_eq_card_factors']
  exact Multiset.toFinset_card_le _

/-- For `a ≠ 0`, `ω(a) = 0 ↔ IsUnit a`. -/
theorem omegaCount_eq_zero_iff {a : R} (ha : a ≠ 0) : omegaCount a = 0 ↔ IsUnit a := by
  classical
  constructor
  · intro h
    rw [omegaCount, Finset.card_eq_zero, Multiset.toFinset_eq_empty] at h
    have hc : (Associates.factors' a).card = 0 := by rw [h, Multiset.card_zero]
    rw [Associates.factors', Multiset.card_pmap] at hc
    exact (UniqueFactorizationMonoid.factors_eq_zero ha).mp
      (Multiset.card_eq_zero.mp hc)
  · exact omegaCount_of_isUnit

/-- For `a ≠ 0`, `Ω(a) = 0 ↔ IsUnit a`. -/
theorem bigOmegaCount_eq_zero_iff {a : R} (ha : a ≠ 0) : bigOmegaCount a = 0 ↔ IsUnit a := by
  rw [bigOmegaCount, Multiset.card_eq_zero, UniqueFactorizationMonoid.factors_eq_zero ha]

/-- `Ω(a) = 1 ↔ Irreducible a`. -/
theorem bigOmegaCount_eq_one_iff {a : R} : bigOmegaCount a = 1 ↔ Irreducible a := by
  constructor
  · intro h
    have ha0 : a ≠ 0 := by
      rintro rfl
      simp at h
    rw [bigOmegaCount, Multiset.card_eq_one] at h
    obtain ⟨b, hb⟩ := h
    have hirr : Irreducible b :=
      UniqueFactorizationMonoid.irreducible_of_factor b (hb ▸ Multiset.mem_singleton_self b)
    have hass : Associated b a := by
      have hprod := UniqueFactorizationMonoid.factors_prod ha0
      rwa [hb, Multiset.prod_singleton] at hprod
    exact hass.irreducible hirr
  · intro h
    obtain ⟨b, _, hb⟩ := UniqueFactorizationMonoid.factors_eq_singleton_of_irreducible h
    rw [bigOmegaCount, hb, Multiset.card_singleton]

/-- `Ω` is preserved under associates. -/
theorem bigOmegaCount_eq_of_associated {a b : R} (h : Associated a b) :
    bigOmegaCount a = bigOmegaCount b := by
  rw [bigOmegaCount, bigOmegaCount]
  exact h.card_factors_eq

/-- `ω` is preserved under associates. -/
theorem omegaCount_eq_of_associated {a b : R} (h : Associated a b) :
    omegaCount a = omegaCount b := by
  classical
  rw [omegaCount, omegaCount, Associates.factors'_cong h]

/-- `Ω(a * b) = Ω(a) + Ω(b)` for nonzero `a, b`. -/
theorem bigOmegaCount_mul {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    bigOmegaCount (a * b) = bigOmegaCount a + bigOmegaCount b := by
  have : Nontrivial R := ⟨⟨a, 0, ha⟩⟩
  have hab : a * b ≠ 0 := mul_ne_zero ha hb
  rw [bigOmegaCount_eq_card_factors', bigOmegaCount_eq_card_factors',
    bigOmegaCount_eq_card_factors']
  have hfac : (Associates.factors' (a * b) : Associates.FactorSet R) =
      ↑(Associates.factors' a + Associates.factors' b) := by
    rw [WithTop.coe_add, ← Associates.factors_mk a ha, ← Associates.factors_mk b hb,
      ← Associates.factors_mk (a * b) hab, ← Associates.mk_mul_mk, Associates.factors_mul]
  rw [WithTop.coe_eq_coe.mp hfac, Multiset.card_add]

/-- `Ω(a ^ k) = k * Ω(a)` for `a ≠ 0` (and also for `k = 0`). -/
theorem bigOmegaCount_pow {a : R} (ha : a ≠ 0) (k : ℕ) :
    bigOmegaCount (a ^ k) = k * bigOmegaCount a := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [pow_succ, bigOmegaCount_mul (pow_ne_zero k ha) ha, ih]
    ring

/-- Additivity of `Ω` over multisets of nonzero elements. -/
theorem bigOmegaCount_prod (s : Multiset R) (hs : ∀ x ∈ s, x ≠ 0) :
    bigOmegaCount s.prod = (s.map bigOmegaCount).sum := by
  classical
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, x ≠ 0 := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    have : Nontrivial R := ⟨⟨a, 0, ha⟩⟩
    have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 ↦ hs' 0 h0 rfl)
    rw [Multiset.prod_cons, bigOmegaCount_mul ha hprod, ih hs', Multiset.map_cons,
      Multiset.sum_cons]

/-- Any factorization into irreducibles up to associates has cardinality `Ω(a)`. -/
theorem bigOmegaCount_eq_card_of_prod_associated {a : R} {s : Multiset R}
    (hs : ∀ x ∈ s, Irreducible x) (hprod : Associated s.prod a) :
    bigOmegaCount a = s.card := by
  have hs0 : ∀ x ∈ s, x ≠ 0 := fun x hx ↦ (hs x hx).ne_zero
  rw [← bigOmegaCount_eq_of_associated hprod, bigOmegaCount_prod s hs0]
  have hmap : s.map bigOmegaCount = Multiset.replicate s.card 1 := by
    refine Multiset.eq_replicate.mpr ⟨by simp, fun n hn ↦ ?_⟩
    obtain ⟨x, hx, rfl⟩ := Multiset.mem_map.mp hn
    exact bigOmegaCount_eq_one_iff.mpr (hs x hx)
  rw [hmap, Multiset.sum_replicate, smul_eq_mul, mul_one]

/-- Every nonzero element `a` with `0 < Ω(a)` is an exact product of `Ω(a)` irreducibles. -/
theorem exists_factors_prod_eq_of_bigOmegaCount_pos {a : R} (ha : a ≠ 0)
    (hpos : 0 < bigOmegaCount a) :
    ∃ s : Multiset R, (∀ x ∈ s, Irreducible x) ∧ s.prod = a ∧ s.card = bigOmegaCount a := by
  classical
  have hne : UniqueFactorizationMonoid.factors a ≠ 0 := by
    intro h0
    rw [bigOmegaCount, h0, Multiset.card_zero] at hpos
    exact (lt_irrefl 0) hpos
  obtain ⟨q, hq⟩ := Multiset.exists_mem_of_ne_zero hne
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod ha
  refine ⟨((u : R) * q) ::ₘ (UniqueFactorizationMonoid.factors a).erase q, ?_, ?_, ?_⟩
  · intro x hx
    rcases Multiset.mem_cons.mp hx with rfl | hx'
    · have hass : Associated q ((u : R) * q) :=
        ⟨u, by rw [mul_comm (u : R) q]⟩
      exact hass.irreducible (UniqueFactorizationMonoid.irreducible_of_factor q hq)
    · exact UniqueFactorizationMonoid.irreducible_of_factor x (Multiset.mem_of_mem_erase hx')
  · rw [Multiset.prod_cons, mul_assoc (u : R) q, mul_comm (u : R),
      Multiset.prod_erase hq, hu]
  · rw [Multiset.card_cons, Multiset.card_erase_of_mem hq, bigOmegaCount]
    exact Nat.succ_pred_eq_of_pos hpos

/-- For a nonzero squarefree element `a`, `ω(a) = Ω(a)`. -/
theorem omegaCount_eq_bigOmegaCount_of_squarefree {a : R} (ha : a ≠ 0) (hsq : Squarefree a) :
    omegaCount a = bigOmegaCount a := by
  classical
  rw [omegaCount, bigOmegaCount_eq_card_factors']
  refine Multiset.toFinset_card_eq_card_iff_nodup.mpr ?_
  rw [Multiset.nodup_iff_count_le_one]
  intro p
  by_contra hgt
  have h2 : 2 ≤ (Associates.factors' a).count p := by omega
  rcases p with ⟨q, hq⟩
  obtain ⟨r, rfl⟩ := Associates.mk_surjective q
  have hrr_irr : Irreducible r := Associates.irreducible_mk.mp hq
  have hle_bcount : 2 ≤ Associates.bcount ⟨Associates.mk r, hq⟩ (Associates.mk a).factors := by
    rw [Associates.factors_mk a ha, Associates.bcount.eq_def]
    exact h2
  have hle_ass : Associates.mk r ^ 2 ≤ Associates.mk a :=
    (Associates.prime_pow_le_iff_le_bcount (Associates.mk_ne_zero.mpr ha) hq).mpr hle_bcount
  have hdvd : r * r ∣ a := by
    rw [← Associates.mk_le_mk_iff_dvd, ← sq, Associates.mk_pow]
    exact hle_ass
  exact hrr_irr.not_isUnit (hsq r hdvd)

/-- Monotonicity of `ω` under divisibility for nonzero multiples. -/
theorem omegaCount_le_of_dvd {a b : R} (hb : b ≠ 0) (hab : a ∣ b) :
    omegaCount a ≤ omegaCount b := by
  classical
  rw [omegaCount, omegaCount]
  refine Finset.card_le_card ?_
  intro p hp
  rw [Multiset.mem_toFinset] at hp ⊢
  rcases p with ⟨q, hq⟩
  obtain ⟨r, rfl⟩ := Associates.mk_surjective q
  have ha0 : a ≠ 0 := ne_zero_of_dvd_ne_zero hb hab
  have hr_irr : Irreducible r := Associates.irreducible_mk.mp hq
  have hra : r ∣ a := (Associates.mem_factors'_iff_dvd ha0 hr_irr).mp hp
  exact (Associates.mem_factors'_iff_dvd hb hr_irr).mpr (hra.trans hab)

/-- If `ω(a) = 1` for a nonzero nonunit `a`, then `a` is associate to a positive prime power. -/
theorem exists_associated_prime_pow_of_omegaCount_eq_one {a : R} (ha : a ≠ 0)
    (hnu : ¬ IsUnit a) (hω : omegaCount a = 1) :
    ∃ (p : R) (k : ℕ), Prime p ∧ 0 < k ∧ Associated a (p ^ k) := by
  classical
  have : Nontrivial R := ⟨⟨a, 0, ha⟩⟩
  rw [omegaCount, Finset.card_eq_one] at hω
  obtain ⟨⟨q, hq⟩, hsingleton⟩ := hω
  obtain ⟨p, rfl⟩ := Associates.mk_surjective q
  have hpirr : Irreducible p := Associates.irreducible_mk.mp hq
  have hp : Prime p := UniqueFactorizationMonoid.irreducible_iff_prime.mp hpirr
  set s := Associates.factors' a
  have hcard : 0 < s.card := by
    by_contra hc
    have h0 : s.card = 0 := by omega
    rw [← bigOmegaCount_eq_card_factors', bigOmegaCount_eq_zero_iff ha] at h0
    exact hnu h0
  have heq_rep : s = Multiset.replicate s.card ⟨Associates.mk p, hq⟩ := by
    refine Multiset.eq_replicate.mpr ⟨rfl, fun x hx ↦ ?_⟩
    have hmem : x ∈ s.toFinset := Multiset.mem_toFinset.mpr hx
    rw [hsingleton, Finset.mem_singleton] at hmem
    exact hmem
  have hfac_eq : (Associates.mk a).factors =
      WithTop.some (Multiset.replicate s.card ⟨Associates.mk p, hq⟩) := by
    rw [Associates.factors_mk a ha, ← heq_rep]
  have hprod : Associates.mk a = Associates.mk (p ^ s.card) := by
    have h1 := Associates.factors_prod (Associates.mk a)
    have h2 := Associates.factors_prod (Associates.mk p ^ s.card)
    rw [Associates.factors_prime_pow hq s.card] at h2
    rw [← h1, hfac_eq, h2, Associates.mk_pow]
  exact ⟨p, s.card, hp, hcard, Associates.mk_eq_mk_iff_associated.mp hprod⟩

/-- For a prime `p` and `k > 0`, any associate of `p ^ k` has `ω(a) = 1`. -/
theorem omegaCount_eq_one_of_associated_prime_pow {a p : R} {k : ℕ}
    (hp : Prime p) (hk : 0 < k) (hap : Associated a (p ^ k)) : omegaCount a = 1 := by
  classical
  have ha0 : a ≠ 0 := by
    intro h0
    rw [h0] at hap
    exact pow_ne_zero k hp.ne_zero ((associated_zero_iff_eq_zero _).mp hap.symm)
  rw [omegaCount_eq_of_associated hap, omegaCount, Finset.card_eq_one]
  refine ⟨⟨Associates.mk p, Associates.irreducible_mk.mpr hp.irreducible⟩, ?_⟩
  ext ⟨q, hq⟩
  simp only [Multiset.mem_toFinset, Finset.mem_singleton, Subtype.mk.injEq]
  obtain ⟨r, rfl⟩ := Associates.mk_surjective q
  have hrirr : Irreducible r := Associates.irreducible_mk.mp hq
  have hrprime : Prime r := UniqueFactorizationMonoid.irreducible_iff_prime.mp hrirr
  rw [Associates.mem_factors'_iff_dvd (pow_ne_zero k hp.ne_zero) hrirr]
  constructor
  · intro hr
    exact Associates.mk_eq_mk_iff_associated.mpr
      (hrirr.associated_of_dvd hp.irreducible (hrprime.dvd_of_dvd_pow hr))
  · intro hmk
    have hass : Associated r p := Associates.mk_eq_mk_iff_associated.mp hmk
    exact hass.dvd.trans (dvd_pow_self p hk.ne')

/-- For a finite family of pairwise nonassociate primes `pᵢ` with exponents `kᵢ > 0`,
`ω(u ∏ pᵢ^{kᵢ}) = |ι|` and `Ω(u ∏ pᵢ^{kᵢ}) = ∑ kᵢ`. -/
theorem omegaCount_and_bigOmegaCount_prod_prime_pow {ι : Type*} [Fintype ι]
    {u : R} (hu : IsUnit u) (p : ι → R) (k : ι → ℕ)
    (hp : ∀ i, Prime (p i)) (hpair : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
    (hk : ∀ i, 0 < k i) :
    omegaCount (u * ∏ i, p i ^ k i) = Fintype.card ι ∧
      bigOmegaCount (u * ∏ i, p i ^ k i) = ∑ i, k i := by
  classical
  rcases isEmpty_or_nonempty ι with hEmpty | ⟨⟨i₀⟩⟩
  · simp [Fintype.card_eq_zero, Finset.univ_eq_empty, omegaCount_of_isUnit hu,
      bigOmegaCount_of_isUnit hu]
  have : Nontrivial R := ⟨⟨p i₀, 0, (hp i₀).ne_zero⟩⟩
  set P : R := ∏ i, p i ^ k i
  have hP0 : P ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (k i) (hp i).ne_zero
  obtain ⟨u', rfl⟩ := hu
  have hassoc : Associated ((u' : R) * P) P :=
    ⟨u'⁻¹, by rw [mul_comm (u' : R) P, mul_assoc]; simp⟩
  refine ⟨?_, ?_⟩
  · rw [omegaCount_eq_of_associated hassoc, omegaCount]
    let f : ι → { q : Associates R // Irreducible q } :=
      fun i ↦ ⟨Associates.mk (p i), Associates.irreducible_mk.mpr (hp i).irreducible⟩
    have hinj : Function.Injective f := by
      intro i j hij
      by_contra hne
      have hmk : Associates.mk (p i) = Associates.mk (p j) := congrArg Subtype.val hij
      exact hpair i j hne (Associates.mk_eq_mk_iff_associated.mp hmk)
    have hset : (Associates.factors' P).toFinset = Finset.univ.image f := by
      ext ⟨q, hq⟩
      simp only [Multiset.mem_toFinset, Finset.mem_image, Finset.mem_univ, true_and]
      obtain ⟨r, rfl⟩ := Associates.mk_surjective q
      have hrirr : Irreducible r := Associates.irreducible_mk.mp hq
      rw [Associates.mem_factors'_iff_dvd hP0 hrirr]
      constructor
      · intro hr
        have hprime : Prime r := UniqueFactorizationMonoid.irreducible_iff_prime.mp hrirr
        obtain ⟨i, _, hi⟩ := (Prime.dvd_finsetProd_iff hprime _).mp hr
        have hri : r ∣ p i := hprime.dvd_of_dvd_pow hi
        have hass : Associated (p i) r :=
          (hrirr.associated_of_dvd (hp i).irreducible hri).symm
        exact ⟨i, Subtype.ext (Associates.mk_eq_mk_iff_associated.mpr hass)⟩
      · rintro ⟨i, hi⟩
        have hmk : Associates.mk (p i) = Associates.mk r := congrArg Subtype.val hi
        have hass : Associated r (p i) := (Associates.mk_eq_mk_iff_associated.mp hmk).symm
        exact hass.dvd.trans ((dvd_pow_self (p i) (hk i).ne').trans
          (Finset.dvd_prod_of_mem _ (Finset.mem_univ i)))
    rw [hset, Finset.card_image_of_injective _ hinj, Finset.card_univ]
  · rw [bigOmegaCount_eq_of_associated hassoc]
    have hmul : ∀ s : Finset ι,
        bigOmegaCount (∏ i ∈ s, p i ^ k i) = ∑ i ∈ s, bigOmegaCount (p i ^ k i) := by
      intro s
      induction s using Finset.induction_on with
      | empty => simp
      | @insert i s his ih =>
        rcases s.eq_empty_or_nonempty with rfl | hne
        · simp
        · have hi0 : p i ^ k i ≠ 0 := pow_ne_zero (k i) (hp i).ne_zero
          have hs0 : (∏ j ∈ s, p j ^ k j) ≠ 0 :=
            Finset.prod_ne_zero_iff.mpr fun j _ ↦ pow_ne_zero (k j) (hp j).ne_zero
          rw [Finset.prod_insert his, bigOmegaCount_mul hi0 hs0, Finset.sum_insert his, ih]
    rw [show P = ∏ i ∈ Finset.univ, p i ^ k i from rfl, hmul]
    refine Finset.sum_congr rfl fun i _ ↦ ?_
    rw [bigOmegaCount_pow (hp i).ne_zero, bigOmegaCount_eq_one_iff.mpr (hp i).irreducible,
      mul_one]

/-- Number of irreducible factors counted with multiplicity `Ω_f` of a power series `f ∈ R⟦X⟧`
over a principal ideal domain `R`. -/
noncomputable def seriesFactorCount {R : Type*} [CommRing R] [IsDomain R]
    [IsPrincipalIdealRing R] (f : R⟦X⟧) : ℕ :=
  bigOmegaCount f

section PowerSeriesCounting

variable {P : Type*} [CommRing P] [IsDomain P] [IsPrincipalIdealRing P]

/-- Definitional unfolding of `seriesFactorCount`. -/
theorem seriesFactorCount_def (f : P⟦X⟧) :
    seriesFactorCount f = bigOmegaCount f := by
  rw [seriesFactorCount]

/-- `Ω_0 = 0`. -/
@[simp]
theorem seriesFactorCount_zero : seriesFactorCount (0 : P⟦X⟧) = 0 := by
  rw [seriesFactorCount, bigOmegaCount_zero]

/-- `Ω_1 = 0`. -/
@[simp]
theorem seriesFactorCount_one : seriesFactorCount (1 : P⟦X⟧) = 0 := by
  rw [seriesFactorCount, bigOmegaCount_one]

/-- `Ω_u = 0` for any unit `u : P⟦X⟧`. -/
theorem seriesFactorCount_of_isUnit {f : P⟦X⟧} (hf : IsUnit f) : seriesFactorCount f = 0 := by
  rw [seriesFactorCount, bigOmegaCount_of_isUnit hf]

/-- `Ω_f = 0 ↔ IsUnit f` for `f ≠ 0`. -/
theorem seriesFactorCount_eq_zero_iff {f : P⟦X⟧} (hf : f ≠ 0) :
    seriesFactorCount f = 0 ↔ IsUnit f := by
  rw [seriesFactorCount, bigOmegaCount_eq_zero_iff hf]

/-- For a nonzero nonunit `f : P⟦X⟧`, `0 < Ω_f`. -/
theorem seriesFactorCount_pos_of_ne_zero_of_not_isUnit {f : P⟦X⟧} (hf : f ≠ 0)
    (hnu : ¬ IsUnit f) : 0 < seriesFactorCount f := by
  by_contra hc
  have h0 : seriesFactorCount f = 0 := by omega
  exact hnu ((seriesFactorCount_eq_zero_iff hf).mp h0)

/-- `Ω_f = 1 ↔ Irreducible f`. -/
theorem seriesFactorCount_eq_one_iff {f : P⟦X⟧} :
    seriesFactorCount f = 1 ↔ Irreducible f := by
  rw [seriesFactorCount, bigOmegaCount_eq_one_iff]

/-- `Ω_{f * g} = Ω_f + Ω_g` for nonzero `f, g ∈ P⟦X⟧`. -/
theorem seriesFactorCount_mul {f g : P⟦X⟧} (hf : f ≠ 0) (hg : g ≠ 0) :
    seriesFactorCount (f * g) = seriesFactorCount f + seriesFactorCount g := by
  rw [seriesFactorCount, seriesFactorCount, seriesFactorCount, bigOmegaCount_mul hf hg]

/-- Any factorization into irreducibles up to associates has cardinality `Ω_f`. -/
theorem seriesFactorCount_eq_card_of_prod_associated {f : P⟦X⟧} {s : Multiset P⟦X⟧}
    (hs : ∀ g ∈ s, Irreducible g) (hprod : Associated s.prod f) :
    seriesFactorCount f = s.card := by
  rw [seriesFactorCount]
  exact bigOmegaCount_eq_card_of_prod_associated hs hprod

/-- Every nonzero nonunit power series `f` factors as an exact product of `Ω_f` irreducibles. -/
theorem exists_factors_prod_eq_of_seriesFactorCount_pos {f : P⟦X⟧} (hf : f ≠ 0)
    (hpos : 0 < seriesFactorCount f) :
    ∃ s : Multiset P⟦X⟧, (∀ g ∈ s, Irreducible g) ∧ s.prod = f ∧
      s.card = seriesFactorCount f := by
  rw [seriesFactorCount] at hpos ⊢
  exact exists_factors_prod_eq_of_bigOmegaCount_pos hf hpos

omit [IsDomain P] [IsPrincipalIdealRing P] in
/-- Mapping a factorization `f = ∏ g ∈ s, g` along `φ : P →+* Q` where each `φ (g(0))` remains
a nonunit in `Q` gives `s.card ≤ seriesFactorCount (f.map φ)`. -/
theorem card_le_seriesFactorCount_map {Q : Type*} [CommRing Q] [IsDomain Q]
    [IsPrincipalIdealRing Q] (φ : P →+* Q) {f : P⟦X⟧} {s : Multiset P⟦X⟧}
    (hs_prod : s.prod = f) (hmap0 : PowerSeries.map φ f ≠ 0)
    (hnu : ∀ g ∈ s, ¬ IsUnit (φ (PowerSeries.constantCoeff g))) :
    s.card ≤ seriesFactorCount (PowerSeries.map φ f) := by
  have hprod_map : (s.map (PowerSeries.map φ)).prod = PowerSeries.map φ f := by
    rw [← hs_prod]
    clear hs_prod hmap0 hnu
    induction s using Multiset.induction_on with
    | empty => simp
    | @cons g s ih => simp [Multiset.prod_cons, map_mul, ih]
  have hs_ne : ∀ g ∈ s, PowerSeries.map φ g ≠ 0 := by
    intro g hg hg0
    apply hmap0
    rw [← hprod_map, Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨g, hg, hg0⟩)]
  have hpos : ∀ g ∈ s, 1 ≤ seriesFactorCount (PowerSeries.map φ g) := by
    intro g hg
    have hg0 : PowerSeries.map φ g ≠ 0 := hs_ne g hg
    have hgn : ¬ IsUnit (PowerSeries.map φ g) := by
      rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
        PowerSeries.coeff_map, PowerSeries.coeff_zero_eq_constantCoeff]
      exact hnu g hg
    by_contra hlt
    have h0 : seriesFactorCount (PowerSeries.map φ g) = 0 := by omega
    exact hgn ((seriesFactorCount_eq_zero_iff hg0).mp h0)
  have hsum : seriesFactorCount (PowerSeries.map φ f) =
      (s.map (fun g ↦ seriesFactorCount (PowerSeries.map φ g))).sum := by
    rw [← hprod_map, seriesFactorCount, bigOmegaCount_prod _ ?_]
    · simp only [Multiset.map_map, Function.comp_def, seriesFactorCount]
    · intro q hq
      obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hq
      exact hs_ne g hg
  rw [hsum]
  clear hprod_map hs_prod hmap0 hnu hs_ne hsum
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons g s ih =>
    have h1 := hpos g (Multiset.mem_cons_self g s)
    have h2 := ih (fun x hx ↦ hpos x (Multiset.mem_cons_of_mem hx))
    simp only [Multiset.card_cons, Multiset.map_cons, Multiset.sum_cons]
    omega

end PowerSeriesCounting

end PrimeCounting

section DVRValuation

/-- Order-preserving additive monoid homomorphism `ℕ∞ →+o WithTop ℝ`. -/
private noncomputable def enatToWithTopReal : ℕ∞ →+o WithTop ℝ where
  toFun := ENat.map ((↑) : ℕ → ℝ)
  map_zero' := by rw [ENat.map_zero, Nat.cast_zero, WithTop.coe_zero]
  map_add' a b := ENat.map_add (Nat.castAddMonoidHom ℝ) a b
  monotone' _ _ h := ENat.monotone_map_iff.mpr (fun _ _ hab ↦ by exact_mod_cast hab) h

/-- Real-extended additive valuation `dvrRealVal R : AddValuation R (WithTop ℝ)` obtained by
lifting `IsDiscreteValuationRing.addVal R : AddValuation R ℕ∞` along `ℕ∞ → WithTop ℝ`. -/
noncomputable def dvrRealVal (R : Type*) [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] : AddValuation R (WithTop ℝ) :=
  (IsDiscreteValuationRing.addVal R).map enatToWithTopReal
    (by change ENat.map ((↑) : ℕ → ℝ) ⊤ = ⊤; exact ENat.map_top _)

/-- Definitional evaluation of `dvrRealVal`. -/
theorem dvrRealVal_apply {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (x : R) :
    dvrRealVal R x = (IsDiscreteValuationRing.addVal R x).map ((↑) : ℕ → ℝ) := by
  rw [dvrRealVal, AddValuation.map_apply]
  rfl

/-- `dvrRealVal R x = ⊤ ↔ x = 0`. -/
@[simp]
theorem dvrRealVal_eq_top_iff {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {x : R} :
    dvrRealVal R x = ⊤ ↔ x = 0 := by
  rw [dvrRealVal_apply, ENat.map_eq_top_iff, IsDiscreteValuationRing.addVal_eq_top_iff]

/-- `0 ≤ dvrRealVal R x` for every `x : R`. -/
theorem dvrRealVal_nonneg {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] (x : R) :
    (0 : WithTop ℝ) ≤ dvrRealVal R x := by
  rw [dvrRealVal_apply]
  exact ENat.map_natCast_nonneg

/-- For a uniformizer `π` (`Irreducible π`), `dvrRealVal R π = 1`. -/
@[simp]
theorem dvrRealVal_uniformizer {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {π : R} (hπ : Irreducible π) :
    dvrRealVal R π = 1 := by
  rw [dvrRealVal_apply, IsDiscreteValuationRing.addVal_uniformizer hπ, ENat.map_one,
    Nat.cast_one, WithTop.coe_one]

/-- `dvrRealVal R x = 0 ↔ IsUnit x`. -/
@[simp]
theorem dvrRealVal_eq_zero_iff {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {x : R} :
    dvrRealVal R x = 0 ↔ IsUnit x := by
  rw [dvrRealVal_apply, ENat.map_natCast_eq_zero, IsDiscreteValuationRing.addVal_eq_zero_iff]

/-- If `Nat.Coprime k n`, `1 ≤ t < n`, and `(k : ℝ) - (k : ℝ) / n * t ≤ m`, then strictly
`(k : ℝ) / n < m / (n - t)` (with gap at least `1 / n`). -/
theorem div_lt_div_of_coprime {k n t m : ℕ} (ht1 : 1 ≤ t) (htn : t < n)
    (hcop : Nat.Coprime k n) (hle : (k : ℝ) - (k : ℝ) / n * t ≤ m) :
    (k : ℝ) / n < (m : ℝ) / (n - t : ℝ) := by
  have hn_pos_nat : 0 < n := Nat.pos_of_ne_zero (by omega)
  have hn_pos : (0 : ℝ) < n := by exact_mod_cast hn_pos_nat
  have hnt_pos : (0 : ℝ) < (n - t : ℝ) := by
    have : (t : ℝ) < n := by exact_mod_cast htn
    linarith
  have hmul_le : (k : ℝ) * (n - t : ℝ) ≤ (m : ℝ) * n := by
    have h1 : (k : ℝ) * (n - t : ℝ) = ((k : ℝ) - (k : ℝ) / n * t) * n := by
      field_simp
    rw [h1]
    exact mul_le_mul_of_nonneg_right hle hn_pos.le
  have hnat_le : k * (n - t) ≤ m * n := by
    have hcast : ((k * (n - t) : ℕ) : ℝ) ≤ (m * n : ℕ) := by
      push_cast [Nat.cast_sub htn.le]
      exact hmul_le
    exact_mod_cast hcast
  have hne : k * (n - t) ≠ m * n := by
    intro heq
    have hdvd : n ∣ k * (n - t) := ⟨m, by rw [heq, mul_comm]⟩
    have hdvd' : n ∣ n - t := hcop.symm.dvd_of_dvd_mul_left hdvd
    have hpos : 0 < n - t := by omega
    have hle' : n ≤ n - t := Nat.le_of_dvd hpos hdvd'
    omega
  have hnat_lt : k * (n - t) < m * n := lt_of_le_of_ne hnat_le hne
  have hreal_lt : (k : ℝ) * (n - t : ℝ) < (m * n : ℝ) := by
    have hcast : ((k * (n - t) : ℕ) : ℝ) < (m * n : ℕ) := by exact_mod_cast hnat_lt
    push_cast [Nat.cast_sub htn.le] at hcast
    exact hcast
  rw [div_lt_div_iff₀ hn_pos hnt_pos]
  exact hreal_lt

/-- If `dvrRealVal R x = (k : ℝ)` then `IsDiscreteValuationRing.addVal R x = k`. -/
theorem dvrRealVal_eq_natCast_iff {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {x : R} {k : ℕ} :
    dvrRealVal R x = ((k : ℝ) : WithTop ℝ) ↔ IsDiscreteValuationRing.addVal R x = k := by
  rw [dvrRealVal_apply]
  rcases eq_or_ne (IsDiscreteValuationRing.addVal R x) ⊤ with htop | hnt
  · simp [htop]
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnt
    rw [← hn, ENat.map_natCast, WithTop.coe_inj, Nat.cast_inj, ENat.natCast_inj]

/-- `((k : ℝ) : WithTop ℝ) ≤ dvrRealVal R x ↔ (k : ℕ∞) ≤ IsDiscreteValuationRing.addVal R x`. -/
theorem natCast_le_dvrRealVal_iff {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {x : R} {k : ℕ} :
    ((k : ℝ) : WithTop ℝ) ≤ dvrRealVal R x ↔
      (k : ℕ∞) ≤ IsDiscreteValuationRing.addVal R x := by
  rw [dvrRealVal_apply]
  rcases eq_or_ne (IsDiscreteValuationRing.addVal R x) ⊤ with htop | hnt
  · simp [htop]
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnt
    rw [← hn, ENat.map_natCast, WithTop.coe_le_coe, Nat.cast_le, ENat.natCast_le_natCast]

/-- For a unit `u` and uniformizer `π`, `dvrRealVal R (u * π ^ k) = (k : ℝ)`. -/
theorem dvrRealVal_unit_mul_uniformizer_pow {R : Type*} [CommRing R] [IsDomain R]
    [IsDiscreteValuationRing R] {u π : R} (hu : IsUnit u) (hπ : Irreducible π) (k : ℕ) :
    dvrRealVal R (u * π ^ k) = ((k : ℝ) : WithTop ℝ) := by
  rw [(dvrRealVal R).map_mul, (dvrRealVal R).map_pow, dvrRealVal_eq_zero_iff.mpr hu,
    zero_add, dvrRealVal_uniformizer hπ, nsmul_one, WithTop.coe_natCast]

end DVRValuation

section PIDLocalization

variable {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]

omit [IsDomain R] [IsPrincipalIdealRing R] in
/-- A principal ideal `(p)` generated by a prime element `p` in a PID is nonzero and prime. -/
theorem isPrime_span_singleton_prime {p : R} (hp : Prime p) :
    (Ideal.span ({p} : Set R)).IsPrime ∧ Ideal.span ({p} : Set R) ≠ ⊥ := by
  refine ⟨(Ideal.span_singleton_prime hp.ne_zero).mpr hp, ?_⟩
  exact Ideal.span_singleton_eq_bot.not.mpr hp.ne_zero

/-- The localization of a PID `R` at the prime ideal `(p)` is a discrete valuation ring. -/
theorem isDiscreteValuationRing_atPrime {p : R} (hp : Prime p) :
    IsDiscreteValuationRing
      (@Localization.AtPrime R _ (Ideal.span ({p} : Set R))
        (isPrime_span_singleton_prime hp).1) := by
  have hP := isPrime_span_singleton_prime hp
  have : (Ideal.span ({p} : Set R)).IsPrime := hP.1
  exact @IsLocalization.AtPrime.isDiscreteValuationRing_of_dedekind_domain R _ _
    (Ideal.span ({p} : Set R)) hP.2 hP.1
    (@Localization.AtPrime R _ (Ideal.span ({p} : Set R)) hP.1) _ _ _ _

/-- In `R_{(p)}`, the image of `p` is irreducible (a uniformizing parameter). -/
theorem irreducible_algebraMap_atPrime {p : R} (hp : Prime p) :
    Irreducible (algebraMap R
      (@Localization.AtPrime R _ (Ideal.span ({p} : Set R))
        (isPrime_span_singleton_prime hp).1) p) := by
  have hP := isPrime_span_singleton_prime hp
  have : (Ideal.span ({p} : Set R)).IsPrime := hP.1
  let : IsDiscreteValuationRing (Localization.AtPrime (Ideal.span ({p} : Set R))) :=
    isDiscreteValuationRing_atPrime hp
  have hmax : IsLocalRing.maximalIdeal (Localization.AtPrime (Ideal.span ({p} : Set R))) =
      Ideal.span {algebraMap R (Localization.AtPrime (Ideal.span ({p} : Set R))) p} := by
    rw [← Localization.AtPrime.map_eq_maximalIdeal, Ideal.map_span, Set.image_singleton]
  have hne0 : algebraMap R (Localization.AtPrime (Ideal.span ({p} : Set R))) p ≠ 0 := by
    intro h0
    have hinj := IsLocalization.injective
      (Localization.AtPrime (Ideal.span ({p} : Set R)))
      (Ideal.span ({p} : Set R)).primeCompl_le_nonZeroDivisors
    exact hp.ne_zero (hinj (by simpa using h0))
  exact IsDiscreteValuationRing.irreducible_of_span_eq_maximalIdeal
    (algebraMap R (Localization.AtPrime (Ideal.span ({p} : Set R))) p) hne0 hmax

/-- Canonical `ℕ∞`-valued additive valuation on `R_{(p)}`. -/
noncomputable def pidAtPrimeAddVal {p : R} (hp : Prime p) :
    AddValuation
      (@Localization.AtPrime R _ (Ideal.span ({p} : Set R))
        (isPrime_span_singleton_prime hp).1)
      ℕ∞ :=
  @IsDiscreteValuationRing.addVal
    (@Localization.AtPrime R _ (Ideal.span ({p} : Set R))
      (isPrime_span_singleton_prime hp).1)
    _ _ (isDiscreteValuationRing_atPrime hp)

/-- Canonical `WithTop ℝ`-valued additive valuation on `R_{(p)}`. -/
noncomputable def pidAtPrimeRealVal {p : R} (hp : Prime p) :
    AddValuation
      (@Localization.AtPrime R _ (Ideal.span ({p} : Set R))
        (isPrime_span_singleton_prime hp).1)
      (WithTop ℝ) :=
  @dvrRealVal
    (@Localization.AtPrime R _ (Ideal.span ({p} : Set R))
      (isPrime_span_singleton_prime hp).1)
    _ _ (isDiscreteValuationRing_atPrime hp)

/-- Evaluation of `pidAtPrimeRealVal` in terms of `pidAtPrimeAddVal`. -/
theorem pidAtPrimeRealVal_apply {p : R} (hp : Prime p)
    (x : @Localization.AtPrime R _ (Ideal.span ({p} : Set R))
      (isPrime_span_singleton_prime hp).1) :
    pidAtPrimeRealVal hp x = (pidAtPrimeAddVal hp x).map ((↑) : ℕ → ℝ) := by
  have : (Ideal.span ({p} : Set R)).IsPrime := (isPrime_span_singleton_prime hp).1
  let : IsDiscreteValuationRing (Localization.AtPrime (Ideal.span ({p} : Set R))) :=
    isDiscreteValuationRing_atPrime hp
  rw [pidAtPrimeRealVal, pidAtPrimeAddVal]
  exact dvrRealVal_apply x

/-- `pidAtPrimeRealVal` vanishes at `⊤` iff the element is `0`. -/
@[simp]
theorem pidAtPrimeRealVal_eq_top_iff {p : R} (hp : Prime p)
    {x : @Localization.AtPrime R _ (Ideal.span ({p} : Set R))
      (isPrime_span_singleton_prime hp).1} :
    pidAtPrimeRealVal hp x = ⊤ ↔ x = 0 := by
  have : (Ideal.span ({p} : Set R)).IsPrime := (isPrime_span_singleton_prime hp).1
  let : IsDiscreteValuationRing (Localization.AtPrime (Ideal.span ({p} : Set R))) :=
    isDiscreteValuationRing_atPrime hp
  rw [pidAtPrimeRealVal]
  exact dvrRealVal_eq_top_iff

/-- `pidAtPrimeAddVal` on `algebraMap p ^ k` equals `k`. -/
theorem pidAtPrimeAddVal_algebraMap_pow {p : R} (hp : Prime p) (k : ℕ) :
    pidAtPrimeAddVal hp (algebraMap R _ (p ^ k)) = k := by
  have : (Ideal.span ({p} : Set R)).IsPrime := (isPrime_span_singleton_prime hp).1
  let : IsDiscreteValuationRing (Localization.AtPrime (Ideal.span ({p} : Set R))) :=
    isDiscreteValuationRing_atPrime hp
  rw [pidAtPrimeAddVal, map_pow]
  exact (irreducible_algebraMap_atPrime hp).addVal_pow k

/-- `pidAtPrimeAddVal` on `algebraMap p` equals `1`. -/
@[simp]
theorem pidAtPrimeAddVal_algebraMap {p : R} (hp : Prime p) :
    pidAtPrimeAddVal hp (algebraMap R _ p) = 1 := by
  simpa using pidAtPrimeAddVal_algebraMap_pow hp 1

/-- Divisibility of `a : R` by `p ^ k` corresponds to `k ≤ pidAtPrimeAddVal hp (algebraMap a)`. -/
theorem natCast_le_pidAtPrimeAddVal_iff {p : R} (hp : Prime p) (a : R) (k : ℕ) :
    (k : ℕ∞) ≤ pidAtPrimeAddVal hp (algebraMap R _ a) ↔ p ^ k ∣ a := by
  have hP := isPrime_span_singleton_prime hp
  have : (Ideal.span ({p} : Set R)).IsPrime := hP.1
  let : IsDiscreteValuationRing (Localization.AtPrime (Ideal.span ({p} : Set R))) :=
    isDiscreteValuationRing_atPrime hp
  rw [← pidAtPrimeAddVal_algebraMap_pow hp k]
  change IsDiscreteValuationRing.addVal (Localization.AtPrime (Ideal.span ({p} : Set R)))
      (algebraMap R _ (p ^ k)) ≤
    IsDiscreteValuationRing.addVal (Localization.AtPrime (Ideal.span ({p} : Set R)))
      (algebraMap R _ a) ↔ p ^ k ∣ a
  rw [IsDiscreteValuationRing.addVal_le_iff_dvd]
  constructor
  · rintro ⟨q, hq⟩
    obtain ⟨⟨b, s⟩, rfl⟩ := IsLocalization.mk'_surjective (Ideal.span ({p} : Set R)).primeCompl q
    have hmul : algebraMap R (Localization.AtPrime (Ideal.span ({p} : Set R))) (a * s.1) =
        algebraMap R _ (p ^ k * b) := by
      have hs_eq : (IsLocalization.mk'
          (Localization.AtPrime (Ideal.span ({p} : Set R))) b s) *
          algebraMap R _ s.1 = algebraMap R _ b := by
        rw [IsLocalization.mk'_spec]
      calc algebraMap R _ (a * s.1)
          = algebraMap R _ a * algebraMap R _ s.1 := by rw [map_mul]
        _ = (algebraMap R _ (p ^ k) * IsLocalization.mk' _ b s) * algebraMap R _ s.1 := by
            rw [hq]
        _ = algebraMap R _ (p ^ k) * (IsLocalization.mk' _ b s * algebraMap R _ s.1) := by
            ring
        _ = algebraMap R _ (p ^ k * b) := by rw [hs_eq, map_mul]
    have hinj := IsLocalization.injective
      (Localization.AtPrime (Ideal.span ({p} : Set R)))
      (Ideal.span ({p} : Set R)).primeCompl_le_nonZeroDivisors
    have heq : a * s.1 = p ^ k * b := hinj hmul
    have hs_ndvd : ¬ p ∣ s.1 := by
      intro hdvd
      exact s.2 (Ideal.mem_span_singleton.mpr hdvd)
    clear hq hmul hinj
    induction k generalizing a b with
    | zero => simp
    | succ k ih =>
      have hpa : p ∣ a * s.1 := ⟨p ^ k * b, by rw [heq, pow_succ']; ring⟩
      obtain ⟨a', rfl⟩ := (hp.dvd_or_dvd hpa).resolve_right hs_ndvd
      have heq' : a' * s.1 = p ^ k * b := by
        apply mul_left_cancel₀ hp.ne_zero
        calc p * (a' * s.1) = p * a' * s.1 := by ring
          _ = p ^ (k + 1) * b := heq
          _ = p * (p ^ k * b) := by rw [pow_succ']; ring
      obtain ⟨c, rfl⟩ := ih a' b heq'
      exact ⟨c, by rw [pow_succ']; ring⟩
  · intro h
    exact map_dvd _ h

/-- Exact `p`-adic valuation equality `pidAtPrimeAddVal hp (algebraMap a) = k` in terms of
divisibility by `p ^ k` and non-divisibility by `p ^ (k + 1)`. -/
theorem pidAtPrimeAddVal_algebraMap_eq_iff {p : R} (hp : Prime p) (a : R) (k : ℕ) :
    pidAtPrimeAddVal hp (algebraMap R _ a) = k ↔ p ^ k ∣ a ∧ ¬ p ^ (k + 1) ∣ a := by
  rw [← natCast_le_pidAtPrimeAddVal_iff hp a k, ← natCast_le_pidAtPrimeAddVal_iff hp a (k + 1)]
  rcases eq_or_ne (pidAtPrimeAddVal hp (algebraMap R _ a)) ⊤ with htop | hnt
  · simp [htop]
  · obtain ⟨n, hn⟩ := ENat.ne_top_iff_exists.mp hnt
    rw [← hn]
    simp only [ENat.natCast_le_natCast, ENat.natCast_inj]
    omega

/-- In `R_{(p)}`, `pidAtPrimeAddVal hp (algebraMap a) = 0 ↔ ¬ p ∣ a`. -/
theorem pidAtPrimeAddVal_algebraMap_eq_zero_iff {p : R} (hp : Prime p) (a : R) :
    pidAtPrimeAddVal hp (algebraMap R _ a) = 0 ↔ ¬ p ∣ a := by
  simpa using pidAtPrimeAddVal_algebraMap_eq_iff hp a 0

/-- `((k : ℝ) : WithTop ℝ) ≤ pidAtPrimeRealVal hp (algebraMap R _ a) ↔ p ^ k ∣ a`. -/
theorem natCast_le_pidAtPrimeRealVal_iff {p : R} (hp : Prime p) (a : R) (k : ℕ) :
    ((k : ℝ) : WithTop ℝ) ≤ pidAtPrimeRealVal hp (algebraMap R _ a) ↔ p ^ k ∣ a := by
  have : (Ideal.span ({p} : Set R)).IsPrime := (isPrime_span_singleton_prime hp).1
  let : IsDiscreteValuationRing (Localization.AtPrime (Ideal.span ({p} : Set R))) :=
    isDiscreteValuationRing_atPrime hp
  rw [pidAtPrimeRealVal, natCast_le_dvrRealVal_iff]
  exact natCast_le_pidAtPrimeAddVal_iff hp a k

/-- `pidAtPrimeRealVal hp (algebraMap R _ a) = (k : ℝ) ↔ p ^ k ∣ a ∧ ¬ p ^ (k + 1) ∣ a`. -/
theorem pidAtPrimeRealVal_algebraMap_eq_iff {p : R} (hp : Prime p) (a : R) (k : ℕ) :
    pidAtPrimeRealVal hp (algebraMap R _ a) = ((k : ℝ) : WithTop ℝ) ↔
      p ^ k ∣ a ∧ ¬ p ^ (k + 1) ∣ a := by
  have : (Ideal.span ({p} : Set R)).IsPrime := (isPrime_span_singleton_prime hp).1
  let : IsDiscreteValuationRing (Localization.AtPrime (Ideal.span ({p} : Set R))) :=
    isDiscreteValuationRing_atPrime hp
  rw [pidAtPrimeRealVal, dvrRealVal_eq_natCast_iff]
  exact pidAtPrimeAddVal_algebraMap_eq_iff hp a k

/-- `pidAtPrimeRealVal hp (algebraMap R _ a) = 0 ↔ ¬ p ∣ a`. -/
theorem pidAtPrimeRealVal_algebraMap_eq_zero_iff {p : R} (hp : Prime p) (a : R) :
    pidAtPrimeRealVal hp (algebraMap R _ a) = 0 ↔ ¬ p ∣ a := by
  simpa using pidAtPrimeRealVal_algebraMap_eq_iff hp a 0

/-- `pidAtPrimeRealVal` on `algebraMap p ^ k` equals `(k : ℝ)`. -/
theorem pidAtPrimeRealVal_algebraMap_pow {p : R} (hp : Prime p) (k : ℕ) :
    pidAtPrimeRealVal hp (algebraMap R _ (p ^ k)) = ((k : ℝ) : WithTop ℝ) := by
  rw [pidAtPrimeRealVal_apply, pidAtPrimeAddVal_algebraMap_pow hp k, ENat.map_natCast]

/-- `pidAtPrimeRealVal` on `algebraMap p` equals `1`. -/
@[simp]
theorem pidAtPrimeRealVal_algebraMap {p : R} (hp : Prime p) :
    pidAtPrimeRealVal hp (algebraMap R _ p) = 1 := by
  simpa using pidAtPrimeRealVal_algebraMap_pow hp 1

/-- `0 ≤ pidAtPrimeRealVal hp x` for every `x` in `R_{(p)}`. -/
theorem pidAtPrimeRealVal_nonneg {p : R} (hp : Prime p)
    (x : @Localization.AtPrime R _ (Ideal.span ({p} : Set R))
      (isPrime_span_singleton_prime hp).1) :
    (0 : WithTop ℝ) ≤ pidAtPrimeRealVal hp x := by
  have : (Ideal.span ({p} : Set R)).IsPrime := (isPrime_span_singleton_prime hp).1
  let : IsDiscreteValuationRing (Localization.AtPrime (Ideal.span ({p} : Set R))) :=
    isDiscreteValuationRing_atPrime hp
  rw [pidAtPrimeRealVal]
  exact dvrRealVal_nonneg x

end PIDLocalization

section PadicHelpers

/-- Real-valued additive valuation on `ℤ_[p]` induced by `IsDiscreteValuationRing.addVal`. -/
noncomputable def padicIntRealVal (p : ℕ) [Fact p.Prime] : AddValuation ℤ_[p] (WithTop ℝ) :=
  dvrRealVal ℤ_[p]

/-- Definitional evaluation of `padicIntRealVal`. -/
theorem padicIntRealVal_apply (p : ℕ) [Fact p.Prime] (x : ℤ_[p]) :
    padicIntRealVal p x = (IsDiscreteValuationRing.addVal ℤ_[p] x).map ((↑) : ℕ → ℝ) := by
  rw [padicIntRealVal, dvrRealVal_apply]

/-- On nonzero `x : ℤ_[p]`, `IsDiscreteValuationRing.addVal ℤ_[p] x = x.valuation`. -/
theorem padicInt_addVal_eq_valuation {p : ℕ} [Fact p.Prime] {x : ℤ_[p]} (hx : x ≠ 0) :
    IsDiscreteValuationRing.addVal ℤ_[p] x = x.valuation := by
  conv_lhs => rw [PadicInt.unitCoeff_spec hx]
  exact IsDiscreteValuationRing.addVal_def' (PadicInt.unitCoeff hx) PadicInt.irreducible_p
    x.valuation

/-- For `x : ℤ_[p]` and `n : ℕ`, there exists `m : ℤ` with `(p : ℤ_[p]) ^ n ∣ x - m`. -/
theorem exists_int_sub_dvd_pow {p : ℕ} [Fact p.Prime] (x : ℤ_[p]) (n : ℕ) :
    ∃ m : ℤ, (p : ℤ_[p]) ^ n ∣ x - m := by
  refine ⟨(x.appr n : ℤ), ?_⟩
  have hs := PadicInt.appr_spec n x
  rw [Ideal.mem_span_singleton] at hs
  simpa using hs

end PadicHelpers

end Papers.arxiv_2501_05375
