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

public import Papers.arxiv_2501_05375.Defs

import Mathlib.Algebra.Squarefree.Basic
import Mathlib.Data.Nat.Prime.Int
import Mathlib.RingTheory.Coprime.Lemmas
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.RingTheory.PrincipalIdealDomain

/-!
# Factorization and Irreducibility over PIDs for `arXiv:2501.05375v2`

Formalization of the PID factorization results, irreducibility criteria, and prime-counting
bounds from Sections 1 and 2 of *Some factorization results for formal power series*
(`arXiv:2501.05375v2`, Rishu Garg and Jitender Singh), proved under standard Lean axioms.

## Main declarations

* `Papers.arxiv_2501_05375.theoremA_nonassociate_counterexample`: counterexample `8 + X` over
  `ℤ` (`m = 2`, `n = 4`) refuting the unguarded "nonassociate" hypothesis of Theorem A.
* `Papers.arxiv_2501_05375.theoremA_factorization`: constructive power series factorization
  into two nonunits when the constant term factors as two coprime nonunits.
* `Papers.arxiv_2501_05375.theoremA_finset_factorization`: multi-factor lift of
  `theoremA_factorization` for finite nonempty families of pairwise coprime nonunits.
* `Papers.arxiv_2501_05375.theoremA`: repaired irreducibility obstruction.
* `Papers.arxiv_2501_05375.theoremB`: irreducibility criterion for prime-power constant term
  with `k = 1` or `p ∤ a₁`.
* `Papers.arxiv_2501_05375.theorem1b_nonassociate_counterexample`: counterexample
  `(2 + X)(2 + 3X)(3 + X)` over `ℤ` showing `¬ Associated a₀ a₁` is insufficient for Theorem 1b.
* `Papers.arxiv_2501_05375.theorem1b`: repaired exact `r`-factorization theorem over a PID.
* `Papers.arxiv_2501_05375.theorem1`: sharp prime-counting bounds `ω(a₀) ≤ Ω_f ≤ Ω(a₀)` and
  prime-constant-term irreducibility over a PID.
* `Papers.arxiv_2501_05375.corollary1`: exact factor count `Ω_f = ω(a₀)` for squarefree `a₀`.

## Source correspondence

* `POWERSERIES2025v4.tex`:
  - Section 1 (`th:A`, lines 92–101; `th:B`, lines 104–106; `th:1b`, lines 108–120).
  - Section 2 (`th:1`, lines 137–148; `c:1`, lines 150–155).

## Formalization Notes

* Theorem A (`th:A`, line 93) assumes `m` and `n` are nonassociates rather than coprime;
  `8 + X ∈ ℤ⟦X⟧` with `8 = 2 * 4` is a counterexample (`theoremA_nonassociate_counterexample`),
  repaired via `IsCoprime m n` in `theoremA` and `theoremA_factorization`.
* Theorem 1b (`th:1b`, line 109) assumes `a₀` and `a₁` are nonassociates rather than
  `∀ i, k i = 1 ∨ ¬ p i ∣ a₁`; `(2 + X)(2 + 3X)(3 + X) = 12 + 28X + 17X^2 + 3X^3` is a
  counterexample with `r = 2` and `Ω_f = 3` (`theorem1b_nonassociate_counterexample`), repaired
  in `theorem1b`.
-/

public section

open scoped PowerSeries

namespace Papers.arxiv_2501_05375

section Helpers

/-- Recursive coefficient step for the constructive factorization in Theorem A:
`b₀ = 0` and `b_{i+1} = a_{i+1} - u * v * ∑ t ∈ Ico 1 (i + 1), b_t * b_{i + 1 - t}`. -/
private noncomputable def thACoeffStep {R : Type*} [CommRing R] (f : R⟦X⟧) (u v : R) :
    (i : ℕ) → (∀ t < i, R) → R
  | 0, _ => 0
  | i + 1, IH =>
    PowerSeries.coeff (i + 1) f -
      u * v * ∑ t ∈ Finset.Ico 1 (i + 1),
        if h : t ∈ Finset.Ico 1 (i + 1) then
          IH t (Finset.mem_Ico.mp h).2 *
            IH (i + 1 - t) (by have := (Finset.mem_Ico.mp h).1; omega)
        else 0

/-- Recursive sequence of coefficients `b_i` constructed in the proof of Theorem A. -/
private noncomputable def thACoeff {R : Type*} [CommRing R] (f : R⟦X⟧) (u v : R) : ℕ → R :=
  WellFounded.fix Nat.lt_wfRel.wf (thACoeffStep f u v)

private theorem thACoeff_zero {R : Type*} [CommRing R] (f : R⟦X⟧) (u v : R) :
    thACoeff f u v 0 = 0 := by
  rw [thACoeff, WellFounded.fix_eq, thACoeffStep]

private theorem thACoeff_succ {R : Type*} [CommRing R] (f : R⟦X⟧) (u v : R) (i : ℕ) :
    thACoeff f u v (i + 1) = PowerSeries.coeff (i + 1) f -
      u * v * ∑ t ∈ Finset.Ico 1 (i + 1),
        thACoeff f u v t * thACoeff f u v (i + 1 - t) := by
  rw [thACoeff, WellFounded.fix_eq, thACoeffStep]
  congr 2
  refine Finset.sum_congr rfl fun t ht ↦ ?_
  simp [ht]

/-- First-degree coefficient of a binary product of power series. -/
private theorem coeff_one_mul {R : Type*} [CommRing R] (a b : R⟦X⟧) :
    PowerSeries.coeff 1 (a * b) =
      PowerSeries.constantCoeff a * PowerSeries.coeff 1 b +
        PowerSeries.coeff 1 a * PowerSeries.constantCoeff b := by
  rw [PowerSeries.coeff_mul,
    Finset.Nat.sum_antidiagonal_eq_sum_range_succ
      (fun i j ↦ PowerSeries.coeff i a * PowerSeries.coeff j b)]
  simp [Finset.sum_range_succ, PowerSeries.coeff_zero_eq_constantCoeff]

/-- Any nonunit divisor `x` of a prime power `p ^ k` in a domain is divisible by `p`. -/
private theorem prime_dvd_of_dvd_prime_pow_of_not_isUnit {R : Type*} [CommRing R] [IsDomain R]
    {p x : R} (k : ℕ) (hp : Prime p) (hnu : ¬ IsUnit x) (hx : x ∣ p ^ k) : p ∣ x := by
  obtain ⟨i, _, hi⟩ := (dvd_prime_pow hp k).mp hx
  have hi0 : i ≠ 0 := by
    rintro rfl
    rw [pow_zero] at hi
    exact hnu (hi.symm.isUnit isUnit_one)
  exact (dvd_pow_self p hi0).trans hi.symm.dvd

/-- First-degree coefficient of a finite product of power series. -/
private theorem coeff_one_finset_prod {R ι : Type*} [CommRing R] [DecidableEq ι]
    (s : Finset ι) (g : ι → R⟦X⟧) :
    PowerSeries.coeff 1 (∏ i ∈ s, g i) =
      ∑ i ∈ s, PowerSeries.coeff 1 (g i) *
        ∏ j ∈ s.erase i, PowerSeries.constantCoeff (g j) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
    rw [Finset.prod_insert ha, coeff_one_mul, ih, Finset.mul_sum, Finset.sum_insert ha,
      Finset.erase_insert ha, map_prod, add_comm]
    congr 1
    refine Finset.sum_congr rfl fun i hi ↦ ?_
    have hne : i ≠ a := by rintro rfl; exact ha hi
    have has : a ∉ s.erase i := fun hmem ↦ ha (Finset.erase_subset i s hmem)
    rw [Finset.erase_insert_of_ne hne.symm, Finset.prod_insert has]
    ring

/-- Rewriting `omegaCount` using any `DecidableEq` instance on irreducible associates. -/
private theorem omegaCount_eq_card_toFinset {R : Type*} [CommMonoidWithZero R]
    [UniqueFactorizationMonoid R] [DecidableEq { q : Associates R // Irreducible q }]
    (a : R) :
    omegaCount a = (Associates.factors' a).toFinset.card := by
  rw [omegaCount_def]
  congr 1
  ext x
  simp only [Multiset.mem_toFinset]

/-- Subadditivity of `ω` for nonzero elements in a UFD. -/
private theorem omegaCount_mul_le {R : Type*} [CommMonoidWithZero R] [UniqueFactorizationMonoid R]
    {a b : R} (ha : a ≠ 0) (hb : b ≠ 0) :
    omegaCount (a * b) ≤ omegaCount a + omegaCount b := by
  classical
  let sa := (Associates.factors' a).toFinset
  let sb := (Associates.factors' b).toFinset
  let sab := (Associates.factors' (a * b)).toFinset
  rw [omegaCount_eq_card_toFinset, omegaCount_eq_card_toFinset, omegaCount_eq_card_toFinset]
  refine le_trans (Finset.card_le_card (s := sab) (t := sa ∪ sb) ?_) (Finset.card_union_le sa sb)
  intro x hx
  simp only [sab, sa, sb, Finset.mem_union, Multiset.mem_toFinset] at hx ⊢
  rcases x with ⟨q, hq⟩
  obtain ⟨r, rfl⟩ := Associates.mk_surjective q
  have hrirr : Irreducible r := Associates.irreducible_mk.mp hq
  have hrp : Prime r := UniqueFactorizationMonoid.irreducible_iff_prime.mp hrirr
  have hab : r ∣ a * b := (Associates.mem_factors'_iff_dvd (mul_ne_zero ha hb) hrirr).mp hx
  rcases hrp.dvd_or_dvd hab with hra | hrb
  · exact Or.inl ((Associates.mem_factors'_iff_dvd ha hrirr).mpr hra)
  · exact Or.inr ((Associates.mem_factors'_iff_dvd hb hrirr).mpr hrb)

/-- Subadditivity of `ω` over multisets of nonzero elements. -/
private theorem omegaCount_prod_le {R : Type*} [CommMonoidWithZero R]
    [UniqueFactorizationMonoid R] (s : Multiset R) (hs : ∀ x ∈ s, x ≠ 0) :
    omegaCount s.prod ≤ (s.map omegaCount).sum := by
  induction s using Multiset.induction_on with
  | empty => simp
  | @cons a s ih =>
    have ha : a ≠ 0 := hs a (Multiset.mem_cons_self a s)
    have hs' : ∀ x ∈ s, x ≠ 0 := fun x hx ↦ hs x (Multiset.mem_cons_of_mem hx)
    have : Nontrivial R := ⟨⟨a, 0, ha⟩⟩
    have hprod : s.prod ≠ 0 := Multiset.prod_ne_zero (fun h0 ↦ hs' 0 h0 rfl)
    rw [Multiset.prod_cons, Multiset.map_cons, Multiset.sum_cons]
    exact le_trans (omegaCount_mul_le ha hprod) (Nat.add_le_add_left (ih hs') _)

/-- If a prime `z` divides a multiset product, then `z` divides some element of the multiset. -/
private theorem exists_mem_dvd_of_prime_dvd_multiset_prod {R : Type*} [CommMonoidWithZero R]
    {z : R} (hz : Prime z) {s : Multiset R} (hs : z ∣ s.prod) : ∃ q ∈ s, z ∣ q := by
  induction s using Multiset.induction_on with
  | empty =>
    exfalso
    rw [Multiset.prod_zero] at hs
    exact hz.not_isUnit (isUnit_of_dvd_one hs)
  | @cons c t ih =>
    rw [Multiset.prod_cons] at hs
    rcases hz.dvd_or_dvd hs with hzc | hzt
    · exact ⟨c, Multiset.mem_cons_self c t, hzc⟩
    · obtain ⟨q, hqt, hqd⟩ := ih hzt
      exact ⟨q, Multiset.mem_cons_of_mem hqt, hqd⟩

/-- If a nonzero element `a` of a PID has `1 < ω(a)`, then `a = m * n` for two coprime
nonunits `m, n`. -/
private theorem exists_coprime_factorization_of_one_lt_omegaCount {R : Type*} [CommRing R]
    [IsDomain R] [IsPrincipalIdealRing R] {a : R} (ha : a ≠ 0) (hω : 1 < omegaCount a) :
    ∃ m n : R, ¬ IsUnit m ∧ ¬ IsUnit n ∧ a = m * n ∧ IsCoprime m n := by
  classical
  have hnu : ¬ IsUnit a := by
    intro hu
    rw [omegaCount_of_isUnit hu] at hω
    omega
  have hne : UniqueFactorizationMonoid.factors a ≠ 0 := by
    intro h0
    exact hnu ((UniqueFactorizationMonoid.factors_eq_zero ha).mp h0)
  obtain ⟨p, hp_mem⟩ := Multiset.exists_mem_of_ne_zero hne
  have hp_irr : Irreducible p := UniqueFactorizationMonoid.irreducible_of_factor p hp_mem
  set s := UniqueFactorizationMonoid.factors a
  set s₁ := s.filter (fun q ↦ Associated q p)
  set s₂ := s.filter (fun q ↦ ¬ Associated q p)
  have hs_split : s₁ + s₂ = s := Multiset.filter_add_not (fun q ↦ Associated q p) s
  obtain ⟨u, hu⟩ := UniqueFactorizationMonoid.factors_prod ha
  refine ⟨s₁.prod, (u : R) * s₂.prod, ?_, ?_, ?_, ?_⟩
  · have hp_mem1 : p ∈ s₁ := Multiset.mem_filter.mpr ⟨hp_mem, Associated.rfl⟩
    intro hum
    exact hp_irr.not_isUnit (isUnit_of_dvd_unit (Multiset.dvd_prod hp_mem1) hum)
  · have hs2_ne : s₂ ≠ 0 := by
      intro hs2_empty
      have hle : omegaCount a ≤ 1 := by
        rw [omegaCount_eq_card_toFinset]
        have hsub : (Associates.factors' a).toFinset ⊆
            {⟨Associates.mk p, Associates.irreducible_mk.mpr hp_irr⟩} := by
          intro ⟨q, hq⟩ hx
          rw [Multiset.mem_toFinset] at hx
          rw [Finset.mem_singleton]
          obtain ⟨r, rfl⟩ := Associates.mk_surjective q
          have hrirr : Irreducible r := Associates.irreducible_mk.mp hq
          have hrprime : Prime r := UniqueFactorizationMonoid.irreducible_iff_prime.mp hrirr
          have hra : r ∣ a := (Associates.mem_factors'_iff_dvd ha hrirr).mp hx
          have ha_dvd_s : a ∣ s.prod := ⟨(u⁻¹ : Rˣ), by
            dsimp [s]
            calc (UniqueFactorizationMonoid.factors a).prod
                = (UniqueFactorizationMonoid.factors a).prod * (u : R) * (u⁻¹ : Rˣ) := by simp
              _ = a * (u⁻¹ : Rˣ) := by rw [hu]⟩
          have hrs : r ∣ s.prod := hra.trans ha_dvd_s
          obtain ⟨q', hq's, hrq'⟩ := exists_mem_dvd_of_prime_dvd_multiset_prod hrprime hrs
          have hq'irr : Irreducible q' := UniqueFactorizationMonoid.irreducible_of_factor q' hq's
          have hq'ass : Associated q' p := by
            by_contra hnot
            have hq'mem2 : q' ∈ s₂ := Multiset.mem_filter.mpr ⟨hq's, hnot⟩
            rw [hs2_empty] at hq'mem2
            exact Multiset.notMem_zero q' hq'mem2
          have hrass : Associated r p := (hrirr.associated_of_dvd hq'irr hrq').trans hq'ass
          exact Subtype.ext (Associates.mk_eq_mk_iff_associated.mpr hrass)
        exact le_trans (Finset.card_le_card hsub) (by simp)
      omega
    obtain ⟨q, hq_mem2⟩ := Multiset.exists_mem_of_ne_zero hs2_ne
    have hq_mem : q ∈ s := (Multiset.mem_filter.mp hq_mem2).1
    have hq_irr : Irreducible q := UniqueFactorizationMonoid.irreducible_of_factor q hq_mem
    intro hun
    exact hq_irr.not_isUnit
      (isUnit_of_dvd_unit ((Multiset.dvd_prod hq_mem2).trans (dvd_mul_left _ _)) hun)
  · calc a = s.prod * (u : R) := hu.symm
      _ = (s₁ + s₂).prod * (u : R) := by rw [hs_split]
      _ = s₁.prod * ((u : R) * s₂.prod) := by rw [Multiset.prod_add]; ring
  · have hm0 : s₁.prod ≠ 0 := by
      refine Multiset.prod_ne_zero fun h0 ↦ ?_
      have h0s : (0 : R) ∈ s := (Multiset.mem_filter.mp h0).1
      exact (UniqueFactorizationMonoid.irreducible_of_factor 0 h0s).ne_zero rfl
    refine isCoprime_of_irreducible_dvd (fun h ↦ hm0 h.1) fun z hz hzm hzn ↦ ?_
    have hzp : Prime z := UniqueFactorizationMonoid.irreducible_iff_prime.mp hz
    have hzn' : z ∣ s₂.prod :=
      (hzp.dvd_or_dvd hzn).resolve_left fun hzu ↦ hz.not_isUnit (isUnit_of_dvd_unit hzu u.isUnit)
    obtain ⟨q₁, hq₁, hzq₁⟩ := exists_mem_dvd_of_prime_dvd_multiset_prod hzp hzm
    obtain ⟨q₂, hq₂, hzq₂⟩ := exists_mem_dvd_of_prime_dvd_multiset_prod hzp hzn'
    have hq₁irr : Irreducible q₁ :=
      UniqueFactorizationMonoid.irreducible_of_factor q₁ (Multiset.mem_filter.mp hq₁).1
    have hq₂irr : Irreducible q₂ :=
      UniqueFactorizationMonoid.irreducible_of_factor q₂ (Multiset.mem_filter.mp hq₂).1
    have hq₁p : Associated q₁ p := (Multiset.mem_filter.mp hq₁).2
    have hq₂np : ¬ Associated q₂ p := (Multiset.mem_filter.mp hq₂).2
    have hz1 : Associated z q₁ := hz.associated_of_dvd hq₁irr hzq₁
    have hz2 : Associated z q₂ := hz.associated_of_dvd hq₂irr hzq₂
    exact hq₂np ((hz2.symm.trans hz1).trans hq₁p)

end Helpers

section MainResults

/-- **Theorem A (constructive factorization, repaired)**: over a commutative ring `R` (in
particular any PID), if `constantCoeff f = m * n` for two coprime nonunits `m, n : R`, then `f`
factors explicitly as `f = g * h` with `constantCoeff g = m`, `constantCoeff h = n`, and neither
`g` nor `h` a unit. -/
theorem theoremA_factorization {R : Type*} [CommRing R] (f : R⟦X⟧) (m n : R)
    (hm : ¬ IsUnit m) (hn : ¬ IsUnit n)
    (h0 : PowerSeries.constantCoeff f = m * n) (hcop : IsCoprime m n) :
    ∃ g h : R⟦X⟧, f = g * h ∧ PowerSeries.constantCoeff g = m ∧
      PowerSeries.constantCoeff h = n ∧ ¬ IsUnit g ∧ ¬ IsUnit h := by
  obtain ⟨u, v, huv⟩ := hcop
  let bSeries : R⟦X⟧ := PowerSeries.mk (thACoeff f u v)
  let g : R⟦X⟧ := PowerSeries.C m + PowerSeries.C v * bSeries
  let h : R⟦X⟧ := PowerSeries.C n + PowerSeries.C u * bSeries
  have hg0 : PowerSeries.constantCoeff g = m := by simp [g, bSeries, thACoeff_zero]
  have hh0 : PowerSeries.constantCoeff h = n := by simp [h, bSeries, thACoeff_zero]
  have hgn : ¬ IsUnit g := by
    rwa [PowerSeries.isUnit_iff_constantCoeff, hg0]
  have hhn : ¬ IsUnit h := by
    rwa [PowerSeries.isUnit_iff_constantCoeff, hh0]
  refine ⟨g, h, ?_, hg0, hh0, hgn, hhn⟩
  have hprod_eq : g * h =
      PowerSeries.C (PowerSeries.constantCoeff f) + bSeries +
        PowerSeries.C (u * v) * (bSeries * bSeries) := by
    have huv' : m * u + n * v = 1 := by linear_combination huv
    calc g * h
        = PowerSeries.C (m * n) + PowerSeries.C (m * u + n * v) * bSeries +
            PowerSeries.C (u * v) * (bSeries * bSeries) := by
          simp only [g, h, map_mul, map_add]
          ring
      _ = PowerSeries.C (PowerSeries.constantCoeff f) + bSeries +
            PowerSeries.C (u * v) * (bSeries * bSeries) := by
          rw [h0, huv', map_one, one_mul]
  rw [hprod_eq]
  ext k
  cases k with
  | zero => simp [bSeries, thACoeff_zero]
  | succ i =>
    rw [map_add, map_add, PowerSeries.coeff_C_of_ne_zero (Nat.succ_ne_zero i), zero_add,
      PowerSeries.coeff_mk, PowerSeries.coeff_C_mul, PowerSeries.coeff_mul,
      Finset.Nat.sum_antidiagonal_eq_sum_range_succ
        (fun s t ↦ PowerSeries.coeff s bSeries * PowerSeries.coeff t bSeries)]
    simp only [PowerSeries.coeff_mk, bSeries]
    have hsum :
        (∑ t ∈ Finset.range (i + 2), thACoeff f u v t * thACoeff f u v (i + 1 - t)) =
          ∑ t ∈ Finset.Ico 1 (i + 1), thACoeff f u v t * thACoeff f u v (i + 1 - t) := by
      rw [Finset.sum_range_succ, Nat.sub_self, thACoeff_zero, mul_zero, add_zero]
      have hIco : Finset.range (i + 1) = insert 0 (Finset.Ico 1 (i + 1)) := by
        ext t
        simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
        omega
      rw [hIco, Finset.sum_insert (by simp), thACoeff_zero, zero_mul, zero_add]
    rw [hsum, thACoeff_succ]
    ring

/-- **Theorem A (repaired)**: over a commutative ring `R` (in particular any PID), if
`constantCoeff f = m * n` for two coprime nonunits `m, n : R`, then `f` is not irreducible in
`R⟦X⟧`. -/
theorem theoremA {R : Type*} [CommRing R] (f : R⟦X⟧) (m n : R)
    (hm : ¬ IsUnit m) (hn : ¬ IsUnit n)
    (h0 : PowerSeries.constantCoeff f = m * n) (hcop : IsCoprime m n) :
    ¬ Irreducible f := by
  obtain ⟨g, h, hmul, _, _, hgn, hhn⟩ := theoremA_factorization f m n hm hn h0 hcop
  intro hirr
  rcases hirr.isUnit_or_isUnit hmul with hg | hh
  · exact hgn hg
  · exact hhn hh

private theorem theoremA_finset_factorization_aux {R ι : Type*} [CommRing R]
    (s : Finset ι) (hs : s.Nonempty) (f : R⟦X⟧) (c : ι → R)
    (hprod : PowerSeries.constantCoeff f = ∏ i ∈ s, c i)
    (hpair : Pairwise (fun i j ↦ IsCoprime (c i) (c j)))
    (hnu : ∀ i ∈ s, ¬ IsUnit (c i)) :
    ∃ g : ι → R⟦X⟧, f = ∏ i ∈ s, g i ∧ ∀ i ∈ s, PowerSeries.constantCoeff (g i) = c i := by
  classical
  induction s using Finset.induction_on generalizing f with
  | empty => exact absurd hs Finset.not_nonempty_empty
  | @insert a s ha ih =>
    rcases s.eq_empty_or_nonempty with rfl | hs'
    · refine ⟨fun _ ↦ f, by rw [Finset.prod_insert ha, Finset.prod_empty, mul_one], fun i hi ↦ ?_⟩
      rcases Finset.mem_insert.mp hi with rfl | hemp
      · rw [Finset.prod_insert ha, Finset.prod_empty, mul_one] at hprod
        exact hprod
      · exact False.elim (Finset.notMem_empty i hemp)
    · have hm : ¬ IsUnit (c a) := hnu a (Finset.mem_insert_self a s)
      have hn : ¬ IsUnit (∏ i ∈ s, c i) := by
        obtain ⟨j, hj⟩ := hs'
        intro hu
        exact hnu j (Finset.mem_insert_of_mem hj)
          (isUnit_of_dvd_unit (Finset.dvd_prod_of_mem c hj) hu)
      have h0 : PowerSeries.constantCoeff f = c a * ∏ i ∈ s, c i := by
        rw [hprod, Finset.prod_insert ha]
      have hcop : IsCoprime (c a) (∏ i ∈ s, c i) :=
        IsCoprime.prod_right fun i hi ↦ hpair (by rintro rfl; exact ha hi)
      obtain ⟨ga, hsSeries, hmul, hga0, hhs0, _, _⟩ :=
        theoremA_factorization f (c a) (∏ i ∈ s, c i) hm hn h0 hcop
      obtain ⟨g', hprod', hcoeff'⟩ :=
        ih hs' hsSeries hhs0 (fun i hi ↦ hnu i (Finset.mem_insert_of_mem hi))
      refine ⟨fun i ↦ if i = a then ga else g' i, ?_, ?_⟩
      · rw [hmul, Finset.prod_insert ha, ite_eq_left_iff.mpr (fun h ↦ absurd rfl h), hprod']
        congr 1
        refine Finset.prod_congr rfl fun i hi ↦ ?_
        have hne : i ≠ a := by rintro rfl; exact ha hi
        exact (ite_eq_right_iff.mpr fun h ↦ absurd h hne).symm
      · intro i hi
        rcases Finset.mem_insert.mp hi with rfl | his
        · simp [hga0]
        · have hne : i ≠ a := by rintro rfl; exact ha his
          dsimp only
          rw [ite_eq_right_iff.mpr fun h ↦ absurd h hne, hcoeff' i his]

/-- Multi-factor lift of `theoremA_factorization`: over a commutative ring `R` (in particular
any PID), if `constantCoeff f` is a finite nonempty product `∏ i, c i` of pairwise coprime
nonunits, then `f = ∏ i, g i` with `constantCoeff (g i) = c i`. -/
theorem theoremA_finset_factorization {R : Type*} [CommRing R]
    {ι : Type*} [Fintype ι] [Nonempty ι] (f : R⟦X⟧) (c : ι → R)
    (hprod : PowerSeries.constantCoeff f = ∏ i, c i)
    (hpair : Pairwise (fun i j ↦ IsCoprime (c i) (c j)))
    (hnu : ∀ i, ¬ IsUnit (c i)) :
    ∃ g : ι → R⟦X⟧, f = ∏ i, g i ∧ ∀ i, PowerSeries.constantCoeff (g i) = c i := by
  obtain ⟨g, hfg, hgc⟩ := theoremA_finset_factorization_aux Finset.univ Finset.univ_nonempty
    f c hprod hpair (fun i _ ↦ hnu i)
  exact ⟨g, hfg, fun i ↦ hgc i (Finset.mem_univ i)⟩

/-- **Theorem B**: over an integral domain `R` (in particular any PID), if `constantCoeff f` is
associate to `p ^ k` for a prime `p` and `k > 0`, and either `k = 1` or `p ∤ coeff 1 f`, then `f`
is irreducible in `R⟦X⟧`. -/
theorem theoremB {R : Type*} [CommRing R] [IsDomain R]
    (f : R⟦X⟧) (p : R) (k : ℕ) (hp : Prime p) (hk : 0 < k)
    (ha0 : Associated (PowerSeries.constantCoeff f) (p ^ k))
    (hcond : k = 1 ∨ ¬ p ∣ PowerSeries.coeff 1 f) : Irreducible f := by
  refine irreducible_iff.mpr ⟨?_, ?_⟩
  · rw [PowerSeries.isUnit_iff_constantCoeff]
    intro hu
    have hpk : IsUnit (p ^ k) := ha0.isUnit hu
    exact hp.not_isUnit (isUnit_of_dvd_unit (dvd_pow_self p hk.ne') hpk)
  · intro g h hmul
    by_contra hnot
    rw [not_or] at hnot
    rcases hnot with ⟨hg_nu, hh_nu⟩
    rw [PowerSeries.isUnit_iff_constantCoeff] at hg_nu hh_nu
    have hmul0 : PowerSeries.constantCoeff g * PowerSeries.constantCoeff h =
        PowerSeries.constantCoeff f := by
      rw [hmul, map_mul]
    have hgp : p ∣ PowerSeries.constantCoeff g := by
      refine prime_dvd_of_dvd_prime_pow_of_not_isUnit k hp hg_nu ?_
      exact (dvd_mul_right _ _).trans (hmul0.symm ▸ ha0.dvd)
    have hhp : p ∣ PowerSeries.constantCoeff h := by
      refine prime_dvd_of_dvd_prime_pow_of_not_isUnit k hp hh_nu ?_
      exact (dvd_mul_left _ _).trans (hmul0.symm ▸ ha0.dvd)
    rcases hcond with rfl | hndvd
    · have hp2 : p * p ∣ p ^ 1 :=
        (mul_dvd_mul hgp hhp).trans (hmul0.symm ▸ ha0.dvd)
      rw [pow_one] at hp2
      have hdvd1 : p ∣ 1 := by
        simpa using (mul_dvd_mul_iff_left hp.ne_zero).mp (by simpa using hp2)
      exact hp.not_isUnit (isUnit_of_dvd_one hdvd1)
    · have hc1 : PowerSeries.coeff 1 f =
          PowerSeries.constantCoeff g * PowerSeries.coeff 1 h +
            PowerSeries.coeff 1 g * PowerSeries.constantCoeff h := by
        rw [hmul, coeff_one_mul]
      apply hndvd
      rw [hc1]
      exact dvd_add (dvd_mul_of_dvd_left hgp _) (dvd_mul_of_dvd_right hhp _)

/-- Counterexample refuting the unguarded "nonassociate" hypothesis of Theorem A in
`arXiv:2501.05375v2`: over `ℤ`, `f = 8 + X` has `a₀ = 2 * 4` where `2` and `4` are
nonassociate nonzero nonunits, yet `f` is irreducible by `theoremB`. -/
theorem theoremA_nonassociate_counterexample :
    let f : ℤ⟦X⟧ := (8 : ℤ⟦X⟧) + PowerSeries.X
    let m : ℤ := 2
    let n : ℤ := 4
    PowerSeries.constantCoeff f = m * n ∧ m * n ≠ 0 ∧ ¬ IsUnit (m * n) ∧
      ¬ IsUnit m ∧ ¬ IsUnit n ∧ ¬ Associated m n ∧ Irreducible f := by
  intro f m n
  have hc0_8 : PowerSeries.constantCoeff (8 : ℤ⟦X⟧) = 8 :=
    map_ofNat PowerSeries.constantCoeff 8
  have hc1_8 : PowerSeries.coeff 1 (8 : ℤ⟦X⟧) = 0 := by
    rw [← map_ofNat (PowerSeries.C (R := ℤ)) 8, PowerSeries.coeff_C_of_ne_zero one_ne_zero]
  have ha0 : PowerSeries.constantCoeff f = 8 := by simp [f, hc0_8]
  have hc1 : PowerSeries.coeff 1 f = 1 := by simp [f, hc1_8]
  refine ⟨by rw [ha0]; norm_num [m, n], by norm_num [m, n], ?_, ?_, ?_, ?_, ?_⟩
  · simp only [m, n, Int.isUnit_iff]; omega
  · simp only [m, Int.isUnit_iff]; omega
  · simp only [n, Int.isUnit_iff]; omega
  · simp only [m, n, Int.associated_iff]; omega
  · refine theoremB f 2 3 Int.prime_two (by norm_num) ?_ (Or.inr ?_)
    · rw [ha0]
      norm_num
    · rw [hc1]
      omega

/-- **Theorem 1b (repaired)**: over a PID `R`, if `constantCoeff f = u * ∏ i, p i ^ k i` for a
unit `u`, pairwise nonassociate primes `p i`, positive exponents `k i`, and for every `i`
either `k i = 1` or `p i ∤ coeff 1 f`, then `f` factors into `|ι|` irreducibles and
`seriesFactorCount f = Fintype.card ι`. -/
theorem theorem1b {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    {ι : Type*} [Fintype ι] [Nonempty ι] (f : R⟦X⟧) (u : R) (hu : IsUnit u)
    (p : ι → R) (k : ι → ℕ) (hp : ∀ i, Prime (p i))
    (hpair : ∀ i j, i ≠ j → ¬ Associated (p i) (p j))
    (hk : ∀ i, 0 < k i)
    (ha0 : PowerSeries.constantCoeff f = u * ∏ i, p i ^ k i)
    (hdiv : ∀ i, k i = 1 ∨ ¬ p i ∣ PowerSeries.coeff 1 f) :
    f ≠ 0 ∧ ¬ IsUnit f ∧ seriesFactorCount f = Fintype.card ι ∧
      ∃ g : ι → R⟦X⟧, (∀ i, Irreducible (g i)) ∧ f = ∏ i, g i := by
  classical
  have hP0 : (∏ i, p i ^ k i) ≠ 0 :=
    Finset.prod_ne_zero_iff.mpr fun i _ ↦ pow_ne_zero (k i) (hp i).ne_zero
  have ha0_ne : PowerSeries.constantCoeff f ≠ 0 := by
    rw [ha0]
    exact mul_ne_zero hu.ne_zero hP0
  have hf0 : f ≠ 0 := by
    intro h0
    apply ha0_ne
    rw [h0, map_zero]
  have hfnu : ¬ IsUnit f := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ha0]
    intro hu_prod
    let i₀ : ι := Classical.arbitrary ι
    have hdvd : p i₀ ∣ u * ∏ i, p i ^ k i :=
      (dvd_pow_self (p i₀) (hk i₀).ne').trans
        ((Finset.dvd_prod_of_mem (fun i ↦ p i ^ k i) (Finset.mem_univ i₀)).trans
          (dvd_mul_left _ _))
    exact (hp i₀).not_isUnit (isUnit_of_dvd_unit hdvd hu_prod)
  let i₀ : ι := Classical.arbitrary ι
  let c : ι → R := fun i ↦ if i = i₀ then u * p i ^ k i else p i ^ k i
  have hprod_c : PowerSeries.constantCoeff f = ∏ i, c i := by
    rw [ha0, ← Finset.mul_prod_erase Finset.univ c (Finset.mem_univ i₀),
      ← Finset.mul_prod_erase Finset.univ (fun i ↦ p i ^ k i) (Finset.mem_univ i₀)]
    have hc_i0 : c i₀ = u * p i₀ ^ k i₀ := by simp [c]
    have hc_rest : ∏ i ∈ Finset.univ.erase i₀, c i =
        ∏ i ∈ Finset.univ.erase i₀, p i ^ k i := by
      refine Finset.prod_congr rfl fun i hi ↦ ?_
      simp [c, Finset.ne_of_mem_erase hi]
    rw [hc_i0, hc_rest, mul_assoc]
  have hcop_p : ∀ {i j}, i ≠ j → IsCoprime (p i) (p j) := by
    intro i j hij
    refine isCoprime_of_irreducible_dvd (fun h ↦ (hp i).ne_zero h.1) fun z hz hzi hzj ↦ ?_
    exact hpair i j hij ((hz.associated_of_dvd (hp i).irreducible hzi).symm.trans
      (hz.associated_of_dvd (hp j).irreducible hzj))
  have hpair_c : Pairwise (fun i j ↦ IsCoprime (c i) (c j)) := by
    intro i j hij
    have hcop_pow : IsCoprime (p i ^ k i) (p j ^ k j) := (hcop_p hij).pow
    obtain ⟨u_unit, rfl⟩ := hu
    dsimp only [c]
    split_ifs with hi hj hj
    · exact absurd (hi.trans hj.symm) hij
    · obtain ⟨a, b, hab⟩ := hcop_pow
      refine ⟨a * (u_unit⁻¹ : Rˣ), b, ?_⟩
      calc a * (u_unit⁻¹ : Rˣ) * ((u_unit : R) * p i ^ k i) + b * p j ^ k j
          = a * ((u_unit⁻¹ : Rˣ) * (u_unit : R)) * p i ^ k i + b * p j ^ k j := by ring
        _ = a * p i ^ k i + b * p j ^ k j := by simp
        _ = 1 := hab
    · obtain ⟨a, b, hab⟩ := hcop_pow
      refine ⟨a, b * (u_unit⁻¹ : Rˣ), ?_⟩
      calc a * p i ^ k i + b * (u_unit⁻¹ : Rˣ) * ((u_unit : R) * p j ^ k j)
          = a * p i ^ k i + b * ((u_unit⁻¹ : Rˣ) * (u_unit : R)) * p j ^ k j := by ring
        _ = a * p i ^ k i + b * p j ^ k j := by simp
        _ = 1 := hab
    · exact hcop_pow
  have hnu_c : ∀ i, ¬ IsUnit (c i) := by
    intro i huc
    have hdvd : p i ∣ c i := by
      dsimp only [c]
      split_ifs
      · exact (dvd_pow_self (p i) (hk i).ne').trans (dvd_mul_left _ _)
      · exact dvd_pow_self (p i) (hk i).ne'
    exact (hp i).not_isUnit (isUnit_of_dvd_unit hdvd huc)
  obtain ⟨g, hfg, hgc⟩ := theoremA_finset_factorization f c hprod_c hpair_c hnu_c
  have hirr : ∀ t, Irreducible (g t) := by
    intro t
    have hass_t : Associated (PowerSeries.constantCoeff (g t)) (p t ^ k t) := by
      rw [hgc t]
      dsimp only [c]
      split_ifs
      · obtain ⟨u_unit, rfl⟩ := hu
        exact ⟨u_unit⁻¹, by rw [mul_comm, ← mul_assoc, Units.inv_mul, one_mul]⟩
      · exact Associated.rfl
    refine theoremB (g t) (p t) (k t) (hp t) (hk t) hass_t ?_
    rcases hdiv t with hkt | hndvd
    · exact Or.inl hkt
    · refine Or.inr fun hdvd_gt ↦ hndvd ?_
      have hc1 : PowerSeries.coeff 1 f =
          ∑ i ∈ Finset.univ, PowerSeries.coeff 1 (g i) *
            ∏ j ∈ Finset.univ.erase i, c j := by
        rw [hfg, coeff_one_finset_prod]
        refine Finset.sum_congr rfl fun i _ ↦ ?_
        congr 1
        refine Finset.prod_congr rfl fun j _ ↦ hgc j
      rw [hc1]
      refine Finset.dvd_sum fun i _ ↦ ?_
      by_cases hit : i = t
      · rw [hit]
        exact dvd_mul_of_dvd_left hdvd_gt _
      · have ht_mem : t ∈ Finset.univ.erase i :=
          Finset.mem_erase.mpr ⟨Ne.symm hit, Finset.mem_univ t⟩
        have hpt_c : p t ∣ c t := by
          dsimp only [c]
          split_ifs
          · exact (dvd_pow_self (p t) (hk t).ne').trans (dvd_mul_left _ _)
          · exact dvd_pow_self (p t) (hk t).ne'
        have hpt_prod : p t ∣ ∏ j ∈ Finset.univ.erase i, c j :=
          hpt_c.trans (Finset.dvd_prod_of_mem c ht_mem)
        exact dvd_mul_of_dvd_right hpt_prod _
  have hcount : seriesFactorCount f = Fintype.card ι := by
    let s : Multiset R⟦X⟧ := Finset.univ.val.map g
    have hs_irr : ∀ q ∈ s, Irreducible q := by
      intro q hq
      obtain ⟨t, _, rfl⟩ := Multiset.mem_map.mp hq
      exact hirr t
    have hs_prod : s.prod = f := by
      rw [hfg]
      rfl
    rw [seriesFactorCount_eq_card_of_prod_associated hs_irr (hs_prod ▸ Associated.rfl)]
    simp [s]
  exact ⟨hf0, hfnu, hcount, g, hirr, hfg⟩

/-- Counterexample refuting the unguarded `¬ Associated a₀ a₁` hypothesis of Theorem 1b in
`arXiv:2501.05375v2`: over `ℤ`, `f = (2 + X)(2 + 3X)(3 + X) = 12 + 28X + 17X^2 + 3X^3` has
`a₀ = 2^2 * 3^1` (`r = 2`), `¬ Associated 12 28`, yet `Ω_f = 3 ≠ 2`. -/
theorem theorem1b_nonassociate_counterexample :
    let f : ℤ⟦X⟧ := ((2 : ℤ⟦X⟧) + PowerSeries.X) *
      ((2 : ℤ⟦X⟧) + 3 • PowerSeries.X) * ((3 : ℤ⟦X⟧) + PowerSeries.X)
    let p : Fin 2 → ℤ := ![2, 3]
    let k : Fin 2 → ℕ := ![2, 1]
    (∀ i, Prime (p i)) ∧
      (∀ i j, i ≠ j → ¬ Associated (p i) (p j)) ∧
      (∀ i, 0 < k i) ∧
      PowerSeries.constantCoeff f = 1 * ∏ i, p i ^ k i ∧
      ¬ Associated (PowerSeries.constantCoeff f) (PowerSeries.coeff 1 f) ∧
      seriesFactorCount f = 3 ∧ seriesFactorCount f ≠ Fintype.card (Fin 2) := by
  intro f p k
  let g₁ : ℤ⟦X⟧ := (2 : ℤ⟦X⟧) + PowerSeries.X
  let g₂ : ℤ⟦X⟧ := (2 : ℤ⟦X⟧) + 3 • PowerSeries.X
  let g₃ : ℤ⟦X⟧ := (3 : ℤ⟦X⟧) + PowerSeries.X
  have hc0_2 : PowerSeries.constantCoeff (2 : ℤ⟦X⟧) = 2 :=
    map_ofNat PowerSeries.constantCoeff 2
  have hc0_3 : PowerSeries.constantCoeff (3 : ℤ⟦X⟧) = 3 :=
    map_ofNat PowerSeries.constantCoeff 3
  have hc1_2 : PowerSeries.coeff 1 (2 : ℤ⟦X⟧) = 0 := by
    rw [← map_ofNat (PowerSeries.C (R := ℤ)) 2, PowerSeries.coeff_C_of_ne_zero one_ne_zero]
  have hc1_3 : PowerSeries.coeff 1 (3 : ℤ⟦X⟧) = 0 := by
    rw [← map_ofNat (PowerSeries.C (R := ℤ)) 3, PowerSeries.coeff_C_of_ne_zero one_ne_zero]
  have hp3 : Prime (3 : ℤ) := Nat.prime_iff_prime_int.mp (by decide)
  have hg₁_irr : Irreducible g₁ :=
    theoremB g₁ 2 1 Int.prime_two one_pos (by simp [g₁, hc0_2]) (Or.inl rfl)
  have hg₂_irr : Irreducible g₂ :=
    theoremB g₂ 2 1 Int.prime_two one_pos (by simp [g₂, hc0_2]) (Or.inl rfl)
  have hg₃_irr : Irreducible g₃ :=
    theoremB g₃ 3 1 hp3 one_pos (by simp [g₃, hc0_3]) (Or.inl rfl)
  have ha0 : PowerSeries.constantCoeff f = 12 := by
    simp [f, hc0_2, hc0_3]
  have hc1 : PowerSeries.coeff 1 f = 28 := by
    have hf_eq : f = g₁ * g₂ * g₃ := rfl
    have hc1_g12 : PowerSeries.coeff 1 (g₁ * g₂) = 8 := by
      rw [coeff_one_mul]
      simp [g₁, g₂, hc0_2, hc1_2]
    have ha0_g12 : PowerSeries.constantCoeff (g₁ * g₂) = 4 := by
      simp [g₁, g₂, hc0_2]
    rw [hf_eq, coeff_one_mul, ha0_g12, hc1_g12]
    have hg3_0 : PowerSeries.constantCoeff g₃ = 3 := by simp [g₃, hc0_3]
    have hg3_1 : PowerSeries.coeff 1 g₃ = 1 := by simp [g₃, hc1_3]
    rw [hg3_0, hg3_1]
    norm_num
  have hcount : seriesFactorCount f = 3 := by
    have hf_eq : f = g₁ * g₂ * g₃ := rfl
    rw [hf_eq, seriesFactorCount_mul (mul_ne_zero hg₁_irr.ne_zero hg₂_irr.ne_zero)
      hg₃_irr.ne_zero, seriesFactorCount_mul hg₁_irr.ne_zero hg₂_irr.ne_zero,
      seriesFactorCount_eq_one_iff.mpr hg₁_irr, seriesFactorCount_eq_one_iff.mpr hg₂_irr,
      seriesFactorCount_eq_one_iff.mpr hg₃_irr]
  refine ⟨?_, ?_, ?_, ?_, ?_, hcount, ?_⟩
  · intro i
    fin_cases i
    · exact Int.prime_two
    · exact hp3
  · intro i j hij
    fin_cases i <;> fin_cases j <;> simp [p, Int.associated_iff] at hij ⊢
  · intro i
    fin_cases i <;> norm_num [k]
  · rw [ha0, Fin.prod_univ_two]
    norm_num [p, k]
  · rw [ha0, hc1, Int.associated_iff]
    omega
  · rw [hcount, Fintype.card_fin]
    omega

/-- **Theorem 1**: over a PID `R`, for any `f : R⟦X⟧` whose constant term `a₀` is a nonzero
nonunit, `ω(a₀) ≤ Ω_f ≤ Ω(a₀)`, and if `a₀` is prime or associate to a prime then `f` is
irreducible. -/
theorem theorem1 {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (f : R⟦X⟧) (ha0 : PowerSeries.constantCoeff f ≠ 0)
    (hnu : ¬ IsUnit (PowerSeries.constantCoeff f)) :
    (omegaCount (PowerSeries.constantCoeff f) ≤ seriesFactorCount f ∧
      seriesFactorCount f ≤ bigOmegaCount (PowerSeries.constantCoeff f)) ∧
      ((Prime (PowerSeries.constantCoeff f) ∨
        ∃ p, Prime p ∧ Associated (PowerSeries.constantCoeff f) p) → Irreducible f) := by
  have hf0 : f ≠ 0 := by
    intro h0
    apply ha0
    rw [h0, map_zero]
  have hfnu : ¬ IsUnit f := by
    rwa [PowerSeries.isUnit_iff_constantCoeff]
  have hpos : 0 < seriesFactorCount f := seriesFactorCount_pos_of_ne_zero_of_not_isUnit hf0 hfnu
  obtain ⟨s, hs_irr, hs_prod, hs_card⟩ :=
    exists_factors_prod_eq_of_seriesFactorCount_pos hf0 hpos
  have ha0_prod : (s.map PowerSeries.constantCoeff).prod = PowerSeries.constantCoeff f := by
    rw [← hs_prod, map_multiset_prod]
  have hs0 : ∀ g ∈ s, PowerSeries.constantCoeff g ≠ 0 := by
    intro g hg hg0
    apply ha0
    rw [← ha0_prod, Multiset.prod_eq_zero (Multiset.mem_map.mpr ⟨g, hg, hg0⟩)]
  have hsnu : ∀ g ∈ s, ¬ IsUnit (PowerSeries.constantCoeff g) := by
    intro g hg
    rw [← PowerSeries.isUnit_iff_constantCoeff]
    exact (hs_irr g hg).not_isUnit
  have hlow : omegaCount (PowerSeries.constantCoeff f) ≤ seriesFactorCount f := by
    have hω_le1 : ∀ g ∈ s, omegaCount (PowerSeries.constantCoeff g) ≤ 1 := by
      intro g hg
      by_contra hgt
      have h1 : 1 < omegaCount (PowerSeries.constantCoeff g) := by omega
      obtain ⟨m, n, hm, hn, hmn, hcop⟩ :=
        exists_coprime_factorization_of_one_lt_omegaCount (hs0 g hg) h1
      exact theoremA g m n hm hn hmn hcop (hs_irr g hg)
    have hle_sum : omegaCount (PowerSeries.constantCoeff f) ≤
        (s.map (fun g ↦ omegaCount (PowerSeries.constantCoeff g))).sum := by
      rw [← ha0_prod]
      have hmem0 : ∀ x ∈ s.map PowerSeries.constantCoeff, x ≠ 0 := by
        intro x hx
        obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hx
        exact hs0 g hg
      simpa [Multiset.map_map, Function.comp_def] using
        omegaCount_prod_le (s.map PowerSeries.constantCoeff) hmem0
    have hsum_le_card :
        (s.map (fun g ↦ omegaCount (PowerSeries.constantCoeff g))).sum ≤ s.card := by
      clear hs_prod hs_card ha0_prod hs0 hsnu hle_sum hs_irr
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons g s ih =>
        have h1 := hω_le1 g (Multiset.mem_cons_self g s)
        have h2 := ih (fun x hx ↦ hω_le1 x (Multiset.mem_cons_of_mem hx))
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
        omega
    omega
  have hup : seriesFactorCount f ≤ bigOmegaCount (PowerSeries.constantCoeff f) := by
    have hΩ_pos : ∀ g ∈ s, 1 ≤ bigOmegaCount (PowerSeries.constantCoeff g) := by
      intro g hg
      by_contra hlt
      have h0 : bigOmegaCount (PowerSeries.constantCoeff g) = 0 := by omega
      exact hsnu g hg ((bigOmegaCount_eq_zero_iff (hs0 g hg)).mp h0)
    have hΩ_sum : bigOmegaCount (PowerSeries.constantCoeff f) =
        (s.map (fun g ↦ bigOmegaCount (PowerSeries.constantCoeff g))).sum := by
      rw [← ha0_prod, bigOmegaCount_prod _ ?_]
      · simp [Multiset.map_map]
      · intro x hx
        obtain ⟨g, hg, rfl⟩ := Multiset.mem_map.mp hx
        exact hs0 g hg
    have hcard_le_sum :
        s.card ≤ (s.map (fun g ↦ bigOmegaCount (PowerSeries.constantCoeff g))).sum := by
      clear hs_prod hs_card ha0_prod hs0 hsnu hlow hΩ_sum hs_irr
      induction s using Multiset.induction_on with
      | empty => simp
      | @cons g s ih =>
        have h1 := hΩ_pos g (Multiset.mem_cons_self g s)
        have h2 := ih (fun x hx ↦ hΩ_pos x (Multiset.mem_cons_of_mem hx))
        simp only [Multiset.map_cons, Multiset.sum_cons, Multiset.card_cons]
        omega
    omega
  refine ⟨⟨hlow, hup⟩, fun hprime ↦ ?_⟩
  have hΩ1 : bigOmegaCount (PowerSeries.constantCoeff f) = 1 := by
    rcases hprime with hp | ⟨p, hp, hass⟩
    · exact bigOmegaCount_eq_one_iff.mpr hp.irreducible
    · rw [bigOmegaCount_eq_of_associated hass]
      exact bigOmegaCount_eq_one_iff.mpr hp.irreducible
  have hω1 : omegaCount (PowerSeries.constantCoeff f) = 1 := by
    rcases hprime with hp | ⟨p, hp, hass⟩
    · exact omegaCount_eq_one_of_associated_prime_pow hp one_pos (by simp [Associated.rfl])
    · exact omegaCount_eq_one_of_associated_prime_pow hp one_pos (by simpa using hass)
  have hsf1 : seriesFactorCount f = 1 := by omega
  exact seriesFactorCount_eq_one_iff.mp hsf1

/-- **Corollary 1**: over a PID `R`, if `constantCoeff f` is a nonzero nonunit and squarefree,
then `f` is a product of exactly `ω(a₀)` irreducibles (`Ω_f = ω(a₀)`). -/
theorem corollary1 {R : Type*} [CommRing R] [IsDomain R] [IsPrincipalIdealRing R]
    (f : R⟦X⟧) (ha0 : PowerSeries.constantCoeff f ≠ 0)
    (hnu : ¬ IsUnit (PowerSeries.constantCoeff f))
    (hsq : Squarefree (PowerSeries.constantCoeff f)) :
    seriesFactorCount f = omegaCount (PowerSeries.constantCoeff f) ∧
      ∃ s : Multiset R⟦X⟧, (∀ g ∈ s, Irreducible g) ∧ s.prod = f ∧
        s.card = omegaCount (PowerSeries.constantCoeff f) := by
  have hth1 := (theorem1 f ha0 hnu).1
  have hsq_eq : omegaCount (PowerSeries.constantCoeff f) =
      bigOmegaCount (PowerSeries.constantCoeff f) :=
    omegaCount_eq_bigOmegaCount_of_squarefree ha0 hsq
  have hcount : seriesFactorCount f = omegaCount (PowerSeries.constantCoeff f) := by omega
  have hf0 : f ≠ 0 := fun h0 ↦ ha0 (by rw [h0, map_zero])
  have hfnu : ¬ IsUnit f := by rwa [PowerSeries.isUnit_iff_constantCoeff]
  have hpos : 0 < seriesFactorCount f := seriesFactorCount_pos_of_ne_zero_of_not_isUnit hf0 hfnu
  obtain ⟨s, hs_irr, hs_prod, hs_card⟩ :=
    exists_factors_prod_eq_of_seriesFactorCount_pos hf0 hpos
  exact ⟨hcount, s, hs_irr, hs_prod, hs_card.trans hcount⟩

end MainResults

end Papers.arxiv_2501_05375
